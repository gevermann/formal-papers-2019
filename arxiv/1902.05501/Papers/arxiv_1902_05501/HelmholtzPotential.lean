module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carley, "Closed-form evaluation of
   potential integrals in the Boundary Element Method", arXiv:1902.05501,
   https://arxiv.org/abs/1902.05501. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_05501.LegendreErrorAnalysis
public import Papers.arxiv_1902_05501.OriginSubtriangleDecomposition
public import Papers.arxiv_1902_05501.RadialKernelIntegrals

/-!
# Helmholtz Element Layer Potentials, Exponential Approximation, and Quadrature Criterion

This module completes the formalization of Michael Carley, *"Closed-form evaluation of potential
integrals in the Boundary Element Method"* (`arXiv:1902.05501v1`), assembling the results of
`LegendreErrorAnalysis`, `TriangleDecomposition`, `OriginSubtriangleDecomposition`,
`ReferenceTrianglePolar`, and `RadialKernelIntegrals` into the end-to-end 3D boundary element
method (BEM) potential evaluation pipeline:

* **Section 1 (Eqs. 1–3)**: The 3D Helmholtz Green's function $G(\mathbf{x}; \mathbf{x}_1) =
  \frac{e^{i k R}}{4\pi R}$ (`helmholtzGreens`), its factorization into the phase factor
  $e^{i k |z|}/(4\pi)$ and the desingularized kernel $e^{i k (R - |z|)}/R$, the element
  single-layer potential `elementSingleLayerIntegral`, its signed decomposition into three
  origin-anchored subtriangles (`elementSingleLayerIntegral_eq_sum_originSubtriangle`), and
  its polar reduction for constant shape functions (`elementSingleLayerIntegral_const_eq_polar`).
* **Section 3.1 (Eqs. (8a)–(10c))**: The reference-triangle basic Helmholtz integrals $I_0', I_x',
  I_y'$ and $I_0, I_x, I_y$, their normal derivatives $\partial I_0 / \partial z$ via the product
  rule, and their polynomial series approximations `polyApproxI0'`, `polyApproxIx'`,
  `polyApproxIy'` together with exact term-by-term $z$-derivatives (Eqs. (17)–(20)).
* **Sections 3.1 & 3.3 (Eqs. (9)–(10c))**: Quantitative error bounds on $I_0', I_x', I_y'$
  under arbitrary polynomial approximations $\sum_{q=0}^Q e_q x^q \approx e^{i x}$ (covering both
  truncated Taylor series via `Complex.norm_exp_sub_sum_le_exp_norm_sub_sum` and Acton's economized
  Chebyshev polynomials on $0 \le x < \Delta x$), plus convergence as $Q \to \infty$.
* **Sections 3.4 & 4**: The hybrid quadrature selection criterion
  `useAnalyticalQuadrature` comparing `requiredLegendreOrder` against a threshold
  $Q_{\text{limit}}$, its $t = 1$ reduction when the field point projects onto the element, and a
  concrete non-vacuity witness (`section4_benchmark_nonvacuous`) on a 3D BEM triangle.
-/

@[expose] public section

namespace Papers.arxiv_1902_05501

open EuclideanGeometry MeasureTheory Set Filter Module
open scoped Real InnerProductSpace Topology

private lemma continuous_RDist_fst (z : ℝ) : Continuous (fun r : ℝ ↦ RDist r z) :=
  Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)

private lemma fieldPlaneHeight_ne_zero_iff_notMem_affineSpan
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    fieldPlaneHeight T x ≠ 0 ↔ x ∉ affineSpan ℝ (Set.range T.points) := by
  constructor
  · intro hz hx
    exact hz (elementNormal_inner_sub_eq_zero T hx)
  · intro hx hz
    have hproj : fieldPlaneProj T x = x := by
      rw [fieldPlaneProj_def, hz, zero_smul, sub_zero]
    exact hx (hproj ▸ fieldPlaneProj_mem_affineSpan T x)

/-! ### 1. Helmholtz Green's function and element single-layer potential (Section 1) -/

/-- The 3D Helmholtz free-space Green's function $G(\mathbf{x}; \mathbf{x}_1) =
\frac{e^{i k R}}{4\pi R}$ with $R = \|\mathbf{x} - \mathbf{x}_1\|$ (Eq. 2, line 134). -/
noncomputable def helmholtzGreens (k : ℝ) (x x₁ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖x - x₁‖ : ℂ)) /
    (4 * (Real.pi : ℂ) * (‖x - x₁‖ : ℂ))

lemma helmholtzGreens_def (k : ℝ) (x x₁ : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreens k x x₁ =
      Complex.exp (Complex.I * (k : ℂ) * (‖x - x₁‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖x - x₁‖ : ℂ)) := rfl

/-- Symmetry of the free-space Helmholtz Green's function $G(\mathbf{x}; \mathbf{x}_1) =
G(\mathbf{x}_1; \mathbf{x})$. -/
theorem helmholtzGreens_symm (k : ℝ) (x x₁ : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreens k x x₁ = helmholtzGreens k x₁ x := by
  simp only [helmholtzGreens_def, norm_sub_rev]

/-- Factorization of the Helmholtz Green's function in element-plane coordinates: for an
off-plane field point $x$ ($z = \text{fieldPlaneHeight } T\, x \neq 0$) and an in-plane point
$\mathbf{x}_1 = \psi_{T,x}^{-1}(\text{embedXY } y)$,
$G(\mathbf{x}; \mathbf{x}_1) = \frac{e^{i k |z|}}{4\pi} \cdot \frac{e^{i k (R - |z|)}}{R}$
with $R = \sqrt{\|y\|^2 + z^2}$ (cf. line 520). -/
theorem helmholtzGreens_eq_exp_abs_z_mul (k : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ affineSpan ℝ (Set.range T.points))
    (y : EuclideanSpace ℝ (Fin 2)) :
    let z := fieldPlaneHeight T x
    let R := RDist ‖y‖ z
    helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y)) =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * ((R - |z| : ℝ) : ℂ)) / (R : ℂ)) := by
  intro z R
  have hz : z ≠ 0 :=
    (fieldPlaneHeight_ne_zero_iff_notMem_affineSpan T x).mpr hx
  have hR_pos : 0 < R := RDist_pos_of_ne_zero (Or.inr hz)
  have hdist : ‖x - (elementPlaneIsometry T x).symm (embedXY y)‖ = R := by
    rw [norm_sub_rev, ← dist_eq_norm, ← (elementPlaneIsometry T x).isometry.dist_eq,
      AffineIsometryEquiv.apply_symm_apply, elementPlaneIsometry_fieldPoint, dist_eq_norm]
    exact norm_embedXY_sub_zAxis y z
  rw [helmholtzGreens_def, hdist]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hpi_ne : (4 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * ((R - |z| : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_sub]
    ring
  rw [hexp]
  field_simp [hR_ne, hpi_ne]

/-- The element single-layer Helmholtz potential
$I = \iint_{A_e} f(\mathbf{x}_1) G(\mathbf{x}; \mathbf{x}_1)\,dA_e$ (Eq. 3, line 155),
evaluated in the isometric element-plane coordinate system `projectedTriangle2D T x`. -/
noncomputable def elementSingleLayerIntegral (k : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y in convexHull ℝ (Set.range (projectedTriangle2D T x).points),
    f ((elementPlaneIsometry T x).symm (embedXY y)) *
      helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y))

lemma elementSingleLayerIntegral_def (k : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    elementSingleLayerIntegral k f T x =
      ∫ y in convexHull ℝ (Set.range (projectedTriangle2D T x).points),
        f ((elementPlaneIsometry T x).symm (embedXY y)) *
          helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y)) := rfl

/-- **3D element signed subtriangle decomposition**: for any 3D triangular element `T`, any
off-plane field point `x`, and any continuous surface density `f`, the element single-layer
potential decomposes into the signed sum over the three origin-anchored subtriangles of
`projectedTriangle2D T x` (Section 3, line 449 & line 874). -/
theorem elementSingleLayerIntegral_eq_sum_originSubtriangle (k : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Continuous f)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ affineSpan ℝ (Set.range T.points)) :
    let T₂ := projectedTriangle2D T x
    let z := fieldPlaneHeight T x
    elementSingleLayerIntegral k f T x =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        ∑ i : Fin 3, (triangleOrientSign (originSubtriangle T₂.points i) : ℂ) *
          ∫ y in convexHull ℝ (Set.range (originSubtriangle T₂.points i)),
            f ((elementPlaneIsometry T x).symm (embedXY y)) *
              (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
                (RDist ‖y‖ z : ℂ)) := by
  intro T₂ z
  have hz : z ≠ 0 :=
    (fieldPlaneHeight_ne_zero_iff_notMem_affineSpan T x).mpr hx
  have hR_pos : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < RDist ‖y‖ z :=
    fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hcont_g : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      f ((elementPlaneIsometry T x).symm (embedXY y)) *
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
          (RDist ‖y‖ z : ℂ))) := by
    have hmap : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (elementPlaneIsometry T x).symm (embedXY y)) :=
      (elementPlaneIsometry T x).symm.continuous.comp embedXY.continuous
    have hR_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ RDist ‖y‖ z) :=
      (continuous_RDist_fst z).comp continuous_norm
    refine (hf.comp hmap).mul ?_
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp hR_cont)
      (fun y ↦ Complex.ofReal_ne_zero.mpr (hR_pos y).ne')
    refine Complex.continuous_exp.comp ?_
    exact continuous_const.mul (Complex.continuous_ofReal.comp (hR_cont.sub continuous_const))
  have hdecomp := signed_setIntegral_convexHull_eq_sum_originSubtriangle_of_continuousOn T₂
    hcont_g.continuousOn
  have hpos_area : 0 < stdPlaneOrientation.areaForm
      (T₂.points 1 - T₂.points 0) (T₂.points 2 - T₂.points 0) :=
    projectedTriangle2D_areaForm_pos T x
  have hsign_T : triangleOrientSign T₂.points = 1 := by
    rw [triangleOrientSign_def, Real.sign_of_pos hpos_area]
  rw [hsign_T, one_smul] at hdecomp
  rw [elementSingleLayerIntegral_def]
  have hcongr : ∫ y in convexHull ℝ (Set.range T₂.points),
      f ((elementPlaneIsometry T x).symm (embedXY y)) *
        helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y)) =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        ∫ y in convexHull ℝ (Set.range T₂.points),
          f ((elementPlaneIsometry T x).symm (embedXY y)) *
            (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
              (RDist ‖y‖ z : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun
      ((Set.finite_range T₂.points).isCompact_convexHull ℝ).measurableSet fun y _ ↦ ?_
    rw [helmholtzGreens_eq_exp_abs_z_mul k T hx y]
    dsimp only [z]
    ring
  rw [hcongr, hdecomp]
  congr 1

/-! ### 2. Reference-triangle basic integrals I_0', I_x', I_y', I_0, I_x, I_y (Section 3.1) -/

/-- Desingularized zeroth-order basic Helmholtz integral $I_0'$ on a reference triangle
(Eq. (8a)). -/
noncomputable def basicHelmholtzI0' (k s z a b : ℝ) : ℂ :=
  ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
    (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
      (RDist r z : ℂ)) * (r : ℂ)

/-- Desingularized $x$-moment basic Helmholtz integral $I_x'$ on a reference triangle
(Eq. (8b)). -/
noncomputable def basicHelmholtzIx' (k s z a b : ℝ) : ℂ :=
  ∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
    (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
      (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) * (Real.cos θ : ℂ)

/-- Desingularized $y$-moment basic Helmholtz integral $I_y'$ on a reference triangle
(Eq. (8c)). -/
noncomputable def basicHelmholtzIy' (k s z a b : ℝ) : ℂ :=
  ∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
    (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
      (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) * (Real.sin θ : ℂ)

/-- Zeroth-order basic Helmholtz integral $I_0 = e^{i k |z|} I_0'$ (line 520). -/
noncomputable def basicHelmholtzI0 (k s z a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzI0' k s z a b

/-- First-order $x$-moment basic Helmholtz integral $I_x = e^{i k |z|} I_x'$ (line 521). -/
noncomputable def basicHelmholtzIx (k s z a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzIx' k s z a b

/-- First-order $y$-moment basic Helmholtz integral $I_y = e^{i k |z|} I_y'$ (line 522). -/
noncomputable def basicHelmholtzIy (k s z a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzIy' k s z a b

/-- **Polar evaluation of a positively oriented origin subtriangle** for the zeroth-order
desingularized Helmholtz kernel: the 2D planar integral over `(0, P₁, P₂)` equals
`basicHelmholtzI0' k s z (-φ) (Θ - φ)` (lines 503–533). -/
theorem originSubtriangle_helmholtz_eq_basicHelmholtzI0' (k z : ℝ) (hz : z ≠ 0)
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    let r₁ := ‖P₁‖
    let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫_ℝ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ
    let s := refTriPerpDist r₁ r₂ Θ
    ∫ y in convexHull ℝ (Set.range ![0, P₁, P₂]),
      (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
        (RDist ‖y‖ z : ℂ)) =
      basicHelmholtzI0' k s z (-φ) (Θ - φ) := by
  intro r₁ r₂ Θ φ s
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hcont : Continuous (fun r : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
        (RDist r z : ℂ)) := by
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp (continuous_RDist_fst z))
      (fun r ↦ Complex.ofReal_ne_zero.mpr (hR_pos r).ne')
    refine Complex.continuous_exp.comp ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_RDist_fst z).sub continuous_const))
  rw [integral_convexHull_radial_eq_polar hpos hcont.continuousOn, basicHelmholtzI0']
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [Complex.real_smul]
  ring

/-- **Normal derivative product rule** for $I_0(z) = e^{i k |z|} I_0'(z)$ when $z > 0$
(line 553, upper sign): $\frac{\partial I_0}{\partial z} = i k e^{i k |z|} I_0' +
e^{i k |z|} \frac{\partial I_0'}{\partial z}$. -/
theorem hasDerivAt_basicHelmholtzI0_of_pos {k s z a b : ℝ} {dI0' : ℂ} (hz : 0 < z)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzI0' k s w a b) dI0' z) :
    HasDerivAt (fun w ↦ basicHelmholtzI0 k s w a b)
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzI0' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dI0') z := by
  have hev : (fun w ↦ basicHelmholtzI0 k s w a b) =ᶠ[𝓝 z]
      fun w ↦ Complex.exp (Complex.I * (k : ℂ) * (w : ℂ)) * basicHelmholtzI0' k s w a b := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    rw [basicHelmholtzI0, abs_of_pos hw]
  have hd_lin : HasDerivAt (fun w : ℝ ↦ Complex.I * (k : ℂ) * (w : ℂ))
      (Complex.I * (k : ℂ)) z := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (Complex.I * (k : ℂ))
  have hd_prod := (hd_lin.cexp).mul hd
  refine (hd_prod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [abs_of_pos hz]
  ring

/-- **Normal derivative product rule** for $I_0(z) = e^{i k |z|} I_0'(z)$ when $z < 0$
(line 553, lower sign): $\frac{\partial I_0}{\partial z} = -i k e^{i k |z|} I_0' +
e^{i k |z|} \frac{\partial I_0'}{\partial z}$. -/
theorem hasDerivAt_basicHelmholtzI0_of_neg {k s z a b : ℝ} {dI0' : ℂ} (hz : z < 0)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzI0' k s w a b) dI0' z) :
    HasDerivAt (fun w ↦ basicHelmholtzI0 k s w a b)
      (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzI0' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dI0') z := by
  have hev : (fun w ↦ basicHelmholtzI0 k s w a b) =ᶠ[𝓝 z]
      fun w ↦ Complex.exp (Complex.I * (k : ℂ) * ((-w : ℝ) : ℂ)) *
        basicHelmholtzI0' k s w a b := by
    filter_upwards [eventually_lt_nhds hz] with w hw
    rw [basicHelmholtzI0, abs_of_neg hw]
  have hd_lin : HasDerivAt (fun w : ℝ ↦ Complex.I * (k : ℂ) * ((-w : ℝ) : ℂ))
      (-Complex.I * (k : ℂ)) z := by
    have hneg : HasDerivAt (fun w : ℝ ↦ ((-w : ℝ) : ℂ)) (-1 : ℂ) z := by
      simpa using (hasDerivAt_neg z).ofReal_comp
    simpa [mul_neg, neg_mul] using hneg.const_mul (Complex.I * (k : ℂ))
  have hd_prod := (hd_lin.cexp).mul hd
  refine (hd_prod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [abs_of_neg hz]
  ring

/-! ### 3. Polynomial series approximations and exact z-derivatives (Eqs. (10a)–(10c)) -/

/-- $Q$-term polynomial approximation $\sum_{q=0}^Q e_q K_{q,0}$ to $I_0'$ (Eq. (10a)). -/
noncomputable def polyApproxI0' (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (Q + 1), e q * (kernelK0 k s z a b q : ℂ)

/-- $Q$-term polynomial approximation $\sum_{q=0}^Q e_q K_{q,x}$ to $I_x'$ (Eq. (10b)). -/
noncomputable def polyApproxIx' (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (Q + 1), e q * (kernelKx k s z a b q : ℂ)

/-- $Q$-term polynomial approximation $\sum_{q=0}^Q e_q K_{q,y}$ to $I_y'$ (Eq. (10c)). -/
noncomputable def polyApproxIy' (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (Q + 1), e q * (kernelKy k s z a b q : ℂ)

/-- Exact $z$-derivative of `polyApproxI0'` for $z > 0$ via Eq. (17)
(`hasDerivAt_kernelK0_of_pos`). -/
theorem hasDerivAt_polyApproxI0'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxI0' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((-(k * slantHeightS s z) ^ q *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ) : ℝ) : ℂ)) z := by
  unfold polyApproxI0'
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact (hasDerivAt_kernelK0_of_pos hs hz ha hb k q).ofReal_comp.const_mul (e q)

/-- Exact $z$-derivative of `polyApproxI0'` for $z < 0$ via Eq. (17)
(`hasDerivAt_kernelK0_of_neg`). -/
theorem hasDerivAt_polyApproxI0'_of_neg (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxI0' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        (((k * slantHeightS s z) ^ q *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ) : ℝ) : ℂ)) z := by
  unfold polyApproxI0'
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact (hasDerivAt_kernelK0_of_neg hs hz ha hb k q).ofReal_comp.const_mul (e q)

/-- Exact $z$-derivative of `polyApproxIx'` for $z > 0$ via Eq. (18)
(`hasDerivAt_kernelKx_of_pos`). -/
theorem hasDerivAt_polyApproxIx'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxIx' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((-s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) +
          (2 / (q + 2 : ℝ)) * angularICos k s z a b q +
          (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularICos k s w a b q) z : ℝ) : ℂ)) z := by
  unfold polyApproxIx'
  rw [abs_of_pos hz]
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact ((hasDerivAt_kernelKx_of_pos hs hz ha hb k q).ofReal_comp.const_mul (e q)).congr_deriv
    (by congr 1; exact congrArg Complex.ofReal (by ring))

/-- Exact $z$-derivative of `polyApproxIy'` for $z > 0$ via Eq. (19)
(`hasDerivAt_kernelKy_of_pos`). -/
theorem hasDerivAt_polyApproxIy'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxIy' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((-s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / deltaFactor (alphaParam s z) θ)) +
          (2 / (q + 2 : ℝ)) * angularISin k s z a b q +
          (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularISin k s w a b q) z : ℝ) : ℂ)) z := by
  unfold polyApproxIy'
  rw [abs_of_pos hz]
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact ((hasDerivAt_kernelKy_of_pos hs hz ha hb k q).ofReal_comp.const_mul (e q)).congr_deriv
    (by congr 1; exact congrArg Complex.ofReal (by ring))

/-- Exact second $z$-derivative (Burton–Miller hypersingular kernel, Eq. (20)) of
`polyApproxI0'` for $z > 0$ via `hasDerivAt_deriv_kernelK0_of_pos`. -/
theorem hasDerivAt_deriv_polyApproxI0'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ polyApproxI0' e k s u a b Q) w)
      (∑ q ∈ Finset.range (Q + 1), e q *
        (((k * slantHeightS s z) ^ q / slantHeightS s z *
          (alphaParam s z *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) +
            (q + 1 : ℝ) *
              (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
                (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2)) : ℝ) : ℂ)) z := by
  have hev : (fun w ↦ deriv (fun u ↦ polyApproxI0' e k s u a b Q) w) =ᶠ[𝓝 z]
      fun w ↦ ∑ q ∈ Finset.range (Q + 1), e q *
        ((deriv (fun u ↦ kernelK0 k s u a b q) w : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    unfold polyApproxI0'
    rw [deriv_fun_sum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hd_real := hasDerivAt_kernelK0_of_pos hs hw ha hb k q
      rw [((hd_real.ofReal_comp).const_mul (e q)).deriv, hd_real.deriv]
    · intro q _
      exact
        ((hasDerivAt_kernelK0_of_pos hs hw ha hb k q).ofReal_comp.const_mul (e q)).differentiableAt
  have hsum_d : HasDerivAt
      (fun w ↦ ∑ q ∈ Finset.range (Q + 1), e q *
        ((deriv (fun u ↦ kernelK0 k s u a b q) w : ℝ) : ℂ))
      (∑ q ∈ Finset.range (Q + 1), e q *
        (((k * slantHeightS s z) ^ q / slantHeightS s z *
          (alphaParam s z *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) +
            (q + 1 : ℝ) *
              (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
                (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2)) : ℝ) : ℂ)) z := by
    refine HasDerivAt.fun_sum fun q _ ↦ ?_
    exact (hasDerivAt_deriv_kernelK0_of_pos hs hz ha hb k q).ofReal_comp.const_mul (e q)
  exact hsum_d.congr_of_eventuallyEq hev

/-! ### 4. Exponential polynomial approximation & quadrature error bounds (Section 3.3) -/

/-- Taylor polynomial coefficients $e_q = i^q / q!$ of $\exp(i x)$ (Eq. (9)). -/
noncomputable def taylorExpCoeff (q : ℕ) : ℂ :=
  Complex.I ^ q / (Nat.factorial q : ℂ)

lemma taylorExpCoeff_def (q : ℕ) :
    taylorExpCoeff q = Complex.I ^ q / (Nat.factorial q : ℂ) := rfl

private lemma continuous_taylor_real_sum :
    ∀ (n : ℕ), Continuous (fun y : ℝ ↦ ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ))
  | 0 => by simp [continuous_const]
  | n + 1 =>
      ((continuous_taylor_real_sum n).add ((continuous_id.pow n).div_const _)).congr
        fun y ↦ (Finset.sum_range_succ (fun m ↦ y ^ m / (Nat.factorial m : ℝ)) n).symm

private lemma hasDerivAt_taylor_real_sum :
    ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (fun t : ℝ ↦ ∑ m ∈ Finset.range (n + 1), t ^ m / (Nat.factorial m : ℝ))
        (∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) y
  | 0, y => by simpa using hasDerivAt_const y (1 : ℝ)
  | n + 1, y => by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (((n + 1 : ℕ) : ℝ) * y ^ n / (Nat.factorial (n + 1) : ℝ)) y :=
        (hasDerivAt_pow (n + 1) y).div_const _
      have hfac : (((n + 1 : ℕ) : ℝ) * y ^ n / (Nat.factorial (n + 1) : ℝ)) =
          y ^ n / (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hn1]
      rw [hfac] at hp
      exact (((hasDerivAt_taylor_real_sum n y).add hp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦
          Finset.sum_range_succ (fun m ↦ t ^ m / (Nat.factorial m : ℝ)) (n + 1))).congr_deriv
        (Finset.sum_range_succ (fun m ↦ y ^ m / (Nat.factorial m : ℝ)) n).symm

private lemma real_exp_sub_sum_le :
    ∀ (n : ℕ) {x : ℝ}, 0 ≤ x →
      Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (Nat.factorial m : ℝ) ≤
        x ^ n / (Nat.factorial n : ℝ) * Real.exp x
  | 0, x, _ => by simp
  | n + 1, x, hx0 => by
    have hcont_lhs : Continuous (fun y : ℝ ↦
        Real.exp y - ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) :=
      Real.continuous_exp.sub (continuous_taylor_real_sum n)
    have hftc :
        ∫ y in (0 : ℝ)..x, (Real.exp y - ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) =
          Real.exp x - ∑ m ∈ Finset.range (n + 1), x ^ m / (Nat.factorial m : ℝ) := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) x,
          HasDerivAt
            (fun t : ℝ ↦ Real.exp t - ∑ m ∈ Finset.range (n + 1), t ^ m / (Nat.factorial m : ℝ))
            (Real.exp y - ∑ m ∈ Finset.range n, y ^ m / (Nat.factorial m : ℝ)) y := fun y _ ↦
        (Real.hasDerivAt_exp y).sub (hasDerivAt_taylor_real_sum n y)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_lhs.intervalIntegrable 0 x)]
      simp [Finset.sum_range_succ']
    have hrhs :
        ∫ y in (0 : ℝ)..x, y ^ n / (Nat.factorial n : ℝ) * Real.exp x =
          x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) * Real.exp x := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1]
      push_cast
      ring
    rw [← hftc, ← hrhs]
    refine intervalIntegral.integral_mono_on hx0
      (hcont_lhs.intervalIntegrable 0 x)
      ((((continuous_id.pow n).div_const _).mul continuous_const).intervalIntegrable 0 x)
      fun y hy ↦ ?_
    exact (real_exp_sub_sum_le n hy.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy.2)
        (div_nonneg (pow_nonneg hy.1 _) (Nat.cast_nonneg _)))

/-- Uniform remainder bound for the $Q$-th Taylor polynomial of $e^{i x}$ on $[0, M]$
(Section 3.3, line 829):
$\|e^{i x} - \sum_{q=0}^Q \frac{i^q}{q!} x^q\| \le \frac{M^{Q+1}}{(Q+1)!} e^M$. -/
theorem norm_cexp_sub_taylorExp_le {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (Q : ℕ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
      ∑ q ∈ Finset.range (Q + 1), taylorExpCoeff q * (x : ℂ) ^ q‖ ≤
      M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M := by
  have hsum : ∑ q ∈ Finset.range (Q + 1), taylorExpCoeff q * (x : ℂ) ^ q =
      ∑ q ∈ Finset.range (Q + 1), (Complex.I * (x : ℂ)) ^ q / (Nat.factorial q : ℂ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [taylorExpCoeff_def, mul_pow]
    ring
  rw [hsum]
  have hbound := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (Complex.I * (x : ℂ)) (Q + 1)
  have hnorm : ‖Complex.I * (x : ℂ)‖ = x := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  rw [hnorm] at hbound
  have hM : 0 ≤ M := le_trans hx0 hxM
  calc ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ m ∈ Finset.range (Q + 1), (Complex.I * (x : ℂ)) ^ m / (Nat.factorial m : ℂ)‖
      ≤ Real.exp x - ∑ m ∈ Finset.range (Q + 1), x ^ m / (Nat.factorial m : ℝ) := hbound
    _ ≤ x ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp x :=
        real_exp_sub_sum_le (Q + 1) hx0
    _ ≤ M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M := by
        gcongr

/-- Convergence of the Taylor exponential remainder bound to $0$ as $Q \to \infty$. -/
theorem tendsto_taylorExp_bound_atTop (M : ℝ) :
    Tendsto (fun Q : ℕ ↦ M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M)
      atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ M ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) :=
    (Real.summable_pow_div_factorial M).tendsto_atTop_zero
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).mul_const (Real.exp M)
  simpa using h2

private lemma continuous_polyApprox_term (e : ℕ → ℂ) (k z : ℝ) (q : ℕ) (hz : z ≠ 0) :
    Continuous (fun r : ℝ ↦
      e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r / RDist r z : ℝ) : ℂ)) := by
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  exact (continuous_const.mul
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_RDist_fst z).sub continuous_const))).pow q)).mul
    (Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_RDist_fst z) fun r ↦ (hR_pos r).ne'))

private lemma continuous_polyApprox_sum (e : ℕ → ℂ) (k z : ℝ) (Q : ℕ) (hz : z ≠ 0) :
    Continuous (fun r : ℝ ↦
      ∑ q ∈ Finset.range Q,
        e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r / RDist r z : ℝ) : ℂ)) := by
  induction Q with
  | zero => simp [continuous_const]
  | succ Q ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuous_polyApprox_term e k z Q hz)

/-- **Uniform error bound for $I_0'$ under any polynomial exponential approximation**
$\sum_{q=0}^Q e_q x^q$ (covering both truncated Taylor series and Acton's economized
Chebyshev polynomials of Section 3.3): if $\|e^{i x} - \sum_{q=0}^Q e_q x^q\| \le
\varepsilon_{\exp}$ on $[0, M]$ and $k(\overline{R}(\theta) - |z|) \le M$ for all
$\theta \in [a, b]$, then $\|I_0' - \sum_{q=0}^Q e_q K_{q,0}\| \le \varepsilon_{\exp}
\int_a^b (\overline{R}(\theta) - |z|)\,d\theta$. -/
theorem norm_basicHelmholtzI0'_sub_polyApprox_le
    {e : ℕ → ℂ} {k s z a b M ε_exp : ℝ} {Q : ℕ}
    (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2))
    (hexp : ∀ x ∈ Icc (0 : ℝ) M,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ q ∈ Finset.range (Q + 1), e q * (x : ℂ) ^ q‖ ≤ ε_exp)
    (hM : ∀ θ ∈ Icc a b, k * (RBarPolar s z θ - |z|) ≤ M) :
    ‖basicHelmholtzI0' k s z a b - polyApproxI0' e k s z a b Q‖ ≤
      ε_exp * ∫ θ in a..b, (RBarPolar s z θ - |z|) := by
  have hsub : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦
    ⟨lt_of_lt_of_le ha.1 hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hcos_pos : ∀ θ ∈ Icc a b, 0 < Real.cos θ := fun θ hθ ↦
    Real.cos_pos_of_mem_Ioo (hsub hθ)
  have hrbar_nn : ∀ θ ∈ Icc a b, 0 ≤ rBarPolar s θ := fun θ hθ ↦
    div_nonneg hs.le (hcos_pos θ hθ).le
  have hcos_ne_on : ∀ θ ∈ Icc a b, Real.cos θ ≠ 0 := fun θ hθ ↦ (hcos_pos θ hθ).ne'
  have hrbar_contOn : ContinuousOn (rBarPolar s) (Icc a b) :=
    continuousOn_const.div Real.continuous_cos.continuousOn hcos_ne_on
  have hcont_lhs : Continuous (fun r : ℝ ↦
      (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
        (RDist r z : ℂ)) * (r : ℂ)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((continuous_RDist_fst z).sub continuous_const)))).div
      (Complex.continuous_ofReal.comp (continuous_RDist_fst z))
      fun r ↦ Complex.ofReal_ne_zero.mpr (hR_pos r).ne').mul Complex.continuous_ofReal
  have hcont_rhs : Continuous (fun r : ℝ ↦
      (∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
        ((r / RDist r z : ℝ) : ℂ)) := by
    simpa [Finset.sum_mul] using continuous_polyApprox_sum e k z (Q + 1) hz
  have hexp_diff : basicHelmholtzI0' k s z a b - polyApproxI0' e k s z a b Q =
      ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
          ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
          ((r / RDist r z : ℝ) : ℂ) := by
    rw [basicHelmholtzI0', polyApproxI0']
    simp only [kernelK0_def, innerRadialK0_def]
    have hsum_int :
        ∑ q ∈ Finset.range (Q + 1), e q *
          ((∫ θ in a..b, k ^ q * ∫ r in (0 : ℝ)..(rBarPolar s θ),
            (RDist r z - |z|) ^ q * (r / RDist r z) : ℝ) : ℂ) =
        ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
          (∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
            ((r / RDist r z : ℝ) : ℂ) := by
      have hterm : ∀ q ∈ Finset.range (Q + 1),
          e q * ((∫ θ in a..b, k ^ q * ∫ r in (0 : ℝ)..(rBarPolar s θ),
            (RDist r z - |z|) ^ q * (r / RDist r z) : ℝ) : ℂ) =
          ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
            e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r / RDist r z : ℝ) : ℂ) := by
        intro q _
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]
        ring
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [← intervalIntegral.integral_finsetSum]
        · refine intervalIntegral.integral_congr fun r _ ↦ ?_
          rw [Finset.sum_mul]
        · intro q _
          exact (continuous_polyApprox_term e k z q hz).intervalIntegrable 0 (rBarPolar s θ)
      · intro q _
        exact (Continuous.comp_continuousOn
          (intervalIntegral.continuous_primitive (μ := volume)
            (fun a₀ b₀ ↦ (continuous_polyApprox_term e k z q hz).intervalIntegrable a₀ b₀) 0)
          hrbar_contOn).intervalIntegrable_of_Icc hab
    rw [hsum_int, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp only [Complex.ofReal_div]
        ring
      · exact hcont_lhs.intervalIntegrable 0 (rBarPolar s θ)
      · exact hcont_rhs.intervalIntegrable 0 (rBarPolar s θ)
    · exact (Continuous.comp_continuousOn
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a₀ b₀ ↦ hcont_lhs.intervalIntegrable a₀ b₀) 0)
        hrbar_contOn).intervalIntegrable_of_Icc hab
    · exact (Continuous.comp_continuousOn
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a₀ b₀ ↦ hcont_rhs.intervalIntegrable a₀ b₀) 0)
        hrbar_contOn).intervalIntegrable_of_Icc hab
  rw [hexp_diff]
  have hinner_bound : ∀ θ ∈ Icc a b,
      ‖∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
          ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
          ((r / RDist r z : ℝ) : ℂ)‖ ≤
      ε_exp * (RBarPolar s z θ - |z|) := by
    intro θ hθ
    have hrad_val : ∫ r in (0 : ℝ)..(rBarPolar s θ), r / RDist r z = RBarPolar s z θ - |z| := by
      have h0 := innerRadialK0_eq hz k (rBarPolar s θ) 0
      rw [innerRadialK0_def] at h0
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, div_one, pow_one] at h0
      rw [h0, RBarPolar_eq_RDist hs z (hsub hθ)]
    rw [← hrad_val, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (hrbar_nn θ hθ) ?_ ?_
    · filter_upwards with r hr
      have hr0 : 0 ≤ r := hr.1.le
      have hR_ge : |z| ≤ RDist r z := by
        rw [RDist_def, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hR_le : RDist r z ≤ RBarPolar s z θ := by
        rw [RBarPolar_eq_RDist hs z (hsub hθ), RDist_def, RDist_def]
        exact Real.sqrt_le_sqrt (by nlinarith [hr.2])
      have hx_mem : k * (RDist r z - |z|) ∈ Icc (0 : ℝ) M :=
        ⟨mul_nonneg hk (sub_nonneg.mpr hR_ge),
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hR_le |z|) hk).trans (hM θ hθ)⟩
      have hexp_r := hexp (k * (RDist r z - |z|)) hx_mem
      have harg_eq : Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ) =
          Complex.I * ((k * (RDist r z - |z|) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr0 (hR_pos r).le)]
      exact mul_le_mul_of_nonneg_right hexp_r (div_nonneg hr0 (hR_pos r).le)
    · exact ((continuous_id.div (continuous_RDist_fst z)
        fun r ↦ (hR_pos r).ne').const_mul ε_exp).intervalIntegrable 0 (rBarPolar s θ)
  have hRBar_cont0 : ContinuousOn (fun θ : ℝ ↦ RBarPolar s z θ) (Icc a b) := by
    intro θ hθ
    have heq : EqOn (fun ψ : ℝ ↦ RBarPolar s z ψ) (fun ψ : ℝ ↦ RDist (rBarPolar s ψ) z) (Icc a b) :=
      fun ψ hψ ↦ RBarPolar_eq_RDist hs z (hsub hψ)
    exact ((continuous_RDist_fst z).continuousOn.comp hrbar_contOn (Set.mapsTo_univ _ _) θ hθ).congr
      heq (heq hθ)
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all _ fun θ hθ ↦ hinner_bound θ (Ioc_subset_Icc_self hθ))
    ?_).trans_eq ?_
  · exact
      (continuousOn_const.mul (hRBar_cont0.sub continuousOn_const)).intervalIntegrable_of_Icc hab
  · rw [intervalIntegral.integral_const_mul]

/-- Convergence of the Taylor-series polynomial approximation `polyApproxI0' taylorExpCoeff`
to `basicHelmholtzI0'` as $Q \to \infty$ (Section 3.1 & Section 3.3). -/
theorem tendsto_polyApproxI0'_taylor
    {k s z a b : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    Tendsto (fun Q : ℕ ↦ polyApproxI0' taylorExpCoeff k s z a b Q)
      atTop (nhds (basicHelmholtzI0' k s z a b)) := by
  have hsub : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦
    ⟨lt_of_lt_of_le ha.1 hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩
  have hcos_pos : ∀ θ ∈ Icc a b, 0 < Real.cos θ := fun θ hθ ↦
    Real.cos_pos_of_mem_Ioo (hsub hθ)
  have hrbar_contOn : ContinuousOn (rBarPolar s) (Icc a b) :=
    continuousOn_const.div Real.continuous_cos.continuousOn fun θ hθ ↦ (hcos_pos θ hθ).ne'
  have hRBar_cont0 : ContinuousOn (fun θ : ℝ ↦ RBarPolar s z θ) (Icc a b) := by
    intro θ hθ
    have heq : EqOn (fun ψ : ℝ ↦ RBarPolar s z ψ) (fun ψ : ℝ ↦ RDist (rBarPolar s ψ) z) (Icc a b) :=
      fun ψ hψ ↦ RBarPolar_eq_RDist hs z (hsub hψ)
    exact ((continuous_RDist_fst z).continuousOn.comp hrbar_contOn (Set.mapsTo_univ _ _) θ hθ).congr
      heq (heq hθ)
  have hRBar_cont : ContinuousOn (fun θ : ℝ ↦ RBarPolar s z θ - |z|) (Icc a b) :=
    hRBar_cont0.sub continuousOn_const
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hRBar_cont
  set M : ℝ := max 0 (k * B)
  have hM : ∀ θ ∈ Icc a b, k * (RBarPolar s z θ - |z|) ≤ M := fun θ hθ ↦
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB θ hθ)) hk).trans (le_max_right _ _)
  set C_int : ℝ := ∫ θ in a..b, (RBarPolar s z θ - |z|)
  have hC_nn : 0 ≤ C_int := by
    refine intervalIntegral.integral_nonneg hab fun θ hθ ↦ ?_
    rw [RBarPolar_eq_RDist hs z (hsub hθ), RDist_def, ← Real.sqrt_sq_eq_abs]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
  have hbound : ∀ Q : ℕ,
      ‖polyApproxI0' taylorExpCoeff k s z a b Q - basicHelmholtzI0' k s z a b‖ ≤
        (M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M) * C_int := fun Q ↦ by
    rw [norm_sub_rev]
    exact norm_basicHelmholtzI0'_sub_polyApprox_le hk hs hz hab ha hb
      (fun _ hx ↦ norm_cexp_sub_taylorExp_le hx.1 hx.2 Q) hM
  have ht0 : Tendsto
      (fun Q : ℕ ↦ (M ^ (Q + 1) / (Nat.factorial (Q + 1) : ℝ) * Real.exp M) * C_int)
      atTop (nhds 0) := by
    simpa using (tendsto_taylorExp_bound_atTop M).mul_const C_int
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ht0)

/-! ### 5. End-to-end 3D polar reduction & adaptive quadrature rule criterion (Section 3.4 & 4) -/

/-- **End-to-end 3D element single-layer reduction for constant shape functions**: for any 3D
triangular element `T` and off-plane field point `x` whose origin-anchored subtriangles
$P_i = \text{originSubtriangle}(\text{projectedTriangle2D } T\, x)\ i$ are non-degenerate
($0 < \lvert\text{areaForm}(P_{i,1}, P_{i,2})\rvert$), the 3D element single-layer potential
`elementSingleLayerIntegral k (fun _ ↦ 1) T x` reduces to the signed sum of the three
reference-triangle polar integrals `basicHelmholtzI0'`. -/
theorem elementSingleLayerIntegral_const_eq_polar (k : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ affineSpan ℝ (Set.range T.points))
    (hnondeg : ∀ i : Fin 3,
      let P := originSubtriangle (projectedTriangle2D T x).points i
      stdPlaneOrientation.areaForm (P 1) (P 2) ≠ 0) :
    let T₂ := projectedTriangle2D T x
    let z := fieldPlaneHeight T x
    elementSingleLayerIntegral k (fun _ ↦ (1 : ℂ)) T x =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        ∑ i : Fin 3,
          let P := originSubtriangle T₂.points i
          let Q₁ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 1 else P 2
          let Q₂ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 2 else P 1
          let r₁ := ‖Q₁‖
          let r₂ := ‖Q₂‖
          let theta := Real.arccos (⟪Q₁, Q₂⟫_ℝ / (r₁ * r₂))
          let φ := refTriPhi r₁ r₂ theta
          let s := refTriPerpDist r₁ r₂ theta
          (triangleOrientSign P : ℂ) * basicHelmholtzI0' k s z (-φ) (theta - φ) := by
  intro T₂ z
  have hz : z ≠ 0 := (fieldPlaneHeight_ne_zero_iff_notMem_affineSpan T x).mpr hx
  rw [elementSingleLayerIntegral_eq_sum_originSubtriangle k continuous_const T hx]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  set P := originSubtriangle T₂.points i
  have hP0 : P 0 = 0 := rfl
  have harea_ne : stdPlaneOrientation.areaForm (P 1) (P 2) ≠ 0 := hnondeg i
  by_cases hpos : 0 < stdPlaneOrientation.areaForm (P 1) (P 2)
  · simp only [hpos, ↓reduceIte, one_mul]
    have hrange : Set.range P = Set.range ![0, P 1, P 2] := by
      ext y; simp only [Set.mem_range]; constructor
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact ⟨0, hP0⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact ⟨0, hP0⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [hrange, originSubtriangle_helmholtz_eq_basicHelmholtzI0' k z hz hpos]
  · have hneg : stdPlaneOrientation.areaForm (P 1) (P 2) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) harea_ne
    have hpos_swap : 0 < stdPlaneOrientation.areaForm (P 2) (P 1) := by
      rw [stdPlaneOrientation.areaForm_swap]; linarith
    simp only [hpos, ↓reduceIte, one_mul]
    have hrange : Set.range P = Set.range ![0, P 2, P 1] := by
      ext y; simp only [Set.mem_range]; constructor
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact ⟨0, hP0⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact ⟨0, hP0⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hrange, originSubtriangle_helmholtz_eq_basicHelmholtzI0' k z hz hpos_swap]

/-- Quadrature selection criterion (Section 2 lines 266–268 & Section 3.4 step 3 lines 867–879):
select the analytical series method over numerical polar Gaussian quadrature when the required
polynomial order `requiredLegendreOrder Rmid_val φ t ε` meets or exceeds the threshold
`Q_limit`. -/
def useAnalyticalQuadrature (Q_limit : ℕ) (Rmid_val φ t ε : ℝ) : Prop :=
  Q_limit ≤ requiredLegendreOrder Rmid_val φ t ε

lemma useAnalyticalQuadrature_def (Q_limit : ℕ) (Rmid_val φ t ε : ℝ) :
    useAnalyticalQuadrature Q_limit Rmid_val φ t ε =
      (Q_limit ≤ requiredLegendreOrder Rmid_val φ t ε) := rfl

/-- Characterization of `useAnalyticalQuadrature`: analytical integration is selected iff no
polynomial order `Q < Q_limit` achieves `errorEnvelope Rmid_val φ t Q < ε`. -/
theorem useAnalyticalQuadrature_iff (Q_limit : ℕ)
    (Rmid_val φ : ℝ) {t ε : ℝ} (ht : |t * Real.cos φ| < 1) (hε : 0 < ε) :
    useAnalyticalQuadrature Q_limit Rmid_val φ t ε ↔
      ∀ Q < Q_limit, ε ≤ errorEnvelope Rmid_val φ t Q := by
  rw [useAnalyticalQuadrature_def]
  constructor
  · intro hle Q hlt
    exact requiredLegendreOrder_min Rmid_val φ ht hε Q (lt_of_lt_of_le hlt hle)
  · intro hall
    by_contra hlt
    push Not at hlt
    have hspec := requiredLegendreOrder_spec Rmid_val φ ht hε
    linarith [hall (requiredLegendreOrder Rmid_val φ t ε) hlt]

/-- When the field point projects onto the element (`0 ∈ convexHull ℝ (Set.range T₂.points)`),
$r_{\min} = 0$, so $t = (r_{\mathrm{mid}} - r_{\min}) / r_{\mathrm{mid}} = 1$ (Section 2,
Eq. (7) and lines 372–383, 414–417). -/
theorem rParamAtMin_of_zero_mem_convexHull {T₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range T₂))
    {rmid : ℝ} (hrmid : rmid ≠ 0) :
    rParamAtMin rmid (triangleMinDist T₂) = 1 := by
  rw [(triangleMinDist_eq_zero_iff T₂).mpr h0, rParamAtMin_def, sub_zero, div_self hrmid]

/-- **End-to-end non-vacuity witness (Section 4)**: on a concrete 3D BEM triangle
`T = ((1, 0, 0), (0, 1, 0), (-1, -1, 0))` and off-plane field point `x = (0, 0, 1/10)` enclosing
the projected origin, all geometric, subtriangle decomposition, polar reduction, and quadrature
criterion hypotheses hold jointly. -/
theorem section4_benchmark_nonvacuous :
    let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let v₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let v₂ : EuclideanSpace ℝ (Fin 3) := !₂[-1, -1, 0]
    let x : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, (1 / 10 : ℝ)]
    AffineIndependent ℝ ![v₀, v₁, v₂] ∧
      ∀ (haff : AffineIndependent ℝ ![v₀, v₁, v₂]),
        let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) :=
          ⟨![v₀, v₁, v₂], haff⟩
        let T₂ := projectedTriangle2D T x
        x ∉ affineSpan ℝ (Set.range T.points) ∧
          fieldPlaneHeight T x = 1 / 10 ∧
          (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range T₂.points) ∧
          rParamAtMin (triangleMaxDist T₂.points / 2) (triangleMinDist T₂.points) = 1 := by
  intro v₀ v₁ v₂ x
  have haff : AffineIndependent ℝ ![v₀, v₁, v₂] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg
    have huniv :
        (Finset.univ : Finset { i : Fin 3 // i ≠ 0 }) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    simp only [vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecTail, Matrix.vecHead, Fin.succ_zero_eq_one, Function.comp_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, v₀, v₁, v₂] at h0 h1
    intro ⟨i, hne⟩
    fin_cases i
    · exact absurd rfl hne
    · change g ⟨1, by decide⟩ = 0; linarith
    · change g ⟨2, by decide⟩ = 0; linarith
  refine ⟨haff, fun haff' ↦ ?_⟩
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) := ⟨![v₀, v₁, v₂], haff'⟩
  let T₂ := projectedTriangle2D T x
  have hcross : cross3 (T.points 1 - T.points 0) (T.points 2 - T.points 0) = !₂[0, 0, 3] := by
    ext i; fin_cases i <;>
      simp [cross3_apply, T, v₀, v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num
  have hnorm3 : ‖(!₂[0, 0, 3] : EuclideanSpace ℝ (Fin 3))‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he1 : ‖T.points 1 - T.points 0‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [T, v₀, v₁]
    norm_num
  have hz : fieldPlaneHeight T x = 1 / 10 := by
    rw [fieldPlaneHeight_def, elementNormal_def, hcross, hnorm3, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, T, v₀, v₁, v₂, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, RCLike.inner_apply,
      conj_trivial]
    norm_num
  have hx : x ∉ affineSpan ℝ (Set.range T.points) := by
    rw [← fieldPlaneHeight_ne_zero_iff_notMem_affineSpan, hz]
    norm_num
  have hfp : fieldPlaneProj T x = 0 := by
    rw [fieldPlaneProj_def, hz, elementNormal_def, hcross, hnorm3]
    ext i; fin_cases i <;>
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
  have hp0 : T₂.points 0 = projXY (elementPlaneIsometry T x (T.points 0)) :=
    projectedTriangle2D_points T x 0
  have hp1 : T₂.points 1 = projXY (elementPlaneIsometry T x (T.points 1)) :=
    projectedTriangle2D_points T x 1
  have hp2 : T₂.points 2 = projXY (elementPlaneIsometry T x (T.points 2)) :=
    projectedTriangle2D_points T x 2
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range T₂.points) := by
    have havg : (1 / 3 : ℝ) • T.points 0 + (1 / 3 : ℝ) • T.points 1 +
        (1 / 3 : ℝ) • T.points 2 = fieldPlaneProj T x := by
      rw [hfp]
      ext i; fin_cases i <;>
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, T, v₀, v₁, v₂,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hcomb : (1 / 3 : ℝ) • T₂.points 0 + (1 / 3 : ℝ) • T₂.points 1 +
        (1 / 3 : ℝ) • T₂.points 2 = 0 := by
      rw [hp0, hp1, hp2, ← map_smul projXY, ← map_smul projXY, ← map_smul projXY,
        ← map_add projXY, ← map_add projXY,
        elementPlaneIsometry_apply, elementPlaneIsometry_apply, elementPlaneIsometry_apply,
        ← LinearIsometryEquiv.map_smul, ← LinearIsometryEquiv.map_smul,
        ← LinearIsometryEquiv.map_smul, ← LinearIsometryEquiv.map_add,
        ← LinearIsometryEquiv.map_add]
      have hsum_sub :
          (1 / 3 : ℝ) • (T.points 0 - fieldPlaneProj T x) +
            (1 / 3 : ℝ) • (T.points 1 - fieldPlaneProj T x) +
            (1 / 3 : ℝ) • (T.points 2 - fieldPlaneProj T x) = 0 := by
        calc (1 / 3 : ℝ) • (T.points 0 - fieldPlaneProj T x) +
              (1 / 3 : ℝ) • (T.points 1 - fieldPlaneProj T x) +
              (1 / 3 : ℝ) • (T.points 2 - fieldPlaneProj T x)
            = ((1 / 3 : ℝ) • T.points 0 + (1 / 3 : ℝ) • T.points 1 +
                (1 / 3 : ℝ) • T.points 2) -
              ((1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ)) • fieldPlaneProj T x := by
              module
          _ = fieldPlaneProj T x - (1 : ℝ) • fieldPlaneProj T x := by rw [havg]; norm_num
          _ = 0 := by simp
      rw [hsum_sub, map_zero, map_zero]
    exact mem_convexHull_of_exists_fintype
      (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) T₂.points
      (fun _ ↦ by norm_num)
      (by norm_num)
      (fun i ↦ Set.mem_range_self i)
      (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
  have hmax_pos : 0 < triangleMaxDist T₂.points / 2 := by
    have hnorm0 : 0 < ‖T₂.points 0‖ := by
      by_contra h0
      have h0eq : T₂.points 0 = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
      have hu := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h0eq.symm.trans hp0)
      rw [PiLp.zero_apply, projXY_zero, elementPlaneIsometry_apply, hfp, sub_zero,
        OrthonormalBasis.repr_apply_apply, elementFrameBasis_apply,
        Matrix.cons_val_zero, elementTangentU_def, he1] at hu
      simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul,
        T, v₀, v₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, RCLike.inner_apply, conj_trivial] at hu
      norm_num at hu
    linarith [norm_le_triangleMaxDist T₂.points (subset_convexHull ℝ _ (Set.mem_range_self 0))]
  exact ⟨hx, hz, h0_mem, rParamAtMin_of_zero_mem_convexHull h0_mem hmax_pos.ne'⟩

end Papers.arxiv_1902_05501
