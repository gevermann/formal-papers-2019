module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Mohamd Saleem Lone,
   Pinaki Ranjan Ghosh, "Conformal image of an osculating curve on a smooth immersed surface",
   arXiv:1907.03597 (v1), https://arxiv.org/abs/1907.03597, DOI:
   https://doi.org/10.1016/j.geomphys.2020.103625. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_03597.Defs

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Darboux Curvatures, Parallel Vector Fields, and Geodesics on Parametric Surfaces

Normal curvature, geodesic curvature, asymptotic curves, Darboux frame decomposition, covariant
differentiation along surface curves, parallel vector fields, and geodesic differential equations
on parametric surfaces $\Phi : \mathbb{R}^2 \to \mathbb{R}^3$.

## Main declarations

- `normalCurvature`, `geodesicCurvature`, `IsAsymptoticAt`: reparametrization-invariant normal and
  geodesic curvatures of a surface curve $\sigma = \Phi \circ \gamma$, and asymptotic curves.
- `inner_deriv_deriv_unitNormal`, `normalCurvature_eq_secondFundForm`,
  `normalCurvature_eq_secondFundForm_div`, `normalCurvature_eq_frenetCurvature_mul_inner`,
  `deriv_deriv_surfaceCurve_eq_darboux`: second fundamental form formulas for normal curvature and
  Darboux frame decomposition of unit-speed curves.
- `covariantDerivAlong`, `IsParallelAlongAt`, `IsParallelAlongOn`, `IsGeodesicAt`, `IsGeodesicOn`:
  covariant derivative along a surface curve, parallel transport condition, and geodesics.
- `covariantDerivAlong_velocity_eq`, `deriv_deriv_surfaceCurve_eq_covariant_add_normal`,
  `isGeodesicAt_iff_ode`, `isGeodesicAt_iff_accel_orthogonal`: equivalence of the geodesic
  condition with the coordinate geodesic ODE system and normal acceleration.

## Source correspondence

Corresponds to Definition 2.5 (`\label{se1}`, `main.tex:152-164`) and Section 4 definitions
(`main.tex:437-443`, `main.tex:455-473`) of `arXiv:1907.03597v1`:
- Definition 2.5: `normalCurvature`, `geodesicCurvature`, `IsAsymptoticAt`,
  `deriv_deriv_surfaceCurve_eq_darboux`, `normalCurvature_eq_secondFundForm`.
- Definition 4.1 (`main.tex:439-440`): `covariantDerivAlong`, `IsParallelAlongAt`,
  `IsParallelAlongOn`.
- Definition 4.2 (`main.tex:441-443`): `IsGeodesicAt`, `IsGeodesicOn`,
  `covariantDerivAlong_velocity_eq`, `isGeodesicAt_iff_ode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_03597

open InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Normal curvature, geodesic curvature, and Darboux decomposition -/

section DarbouxCurvatures

/-- The normal curvature $\kappa_n(s) = \langle \sigma''(s), \mathbf{N}(\gamma(s)) \rangle /
\|\sigma'(s)\|^2$ of a surface curve $\sigma = \Phi \circ \gamma$ at $s$. -/
def normalCurvature (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) : ℝ :=
  inner ℝ (deriv (deriv (surfaceCurve Φ γ)) s) (unitNormal Φ (γ s)) /
    ‖deriv (surfaceCurve Φ γ) s‖ ^ 2

/-- Definitional unfolding of `normalCurvature`. -/
theorem normalCurvature_def (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    normalCurvature Φ γ s =
      inner ℝ (deriv (deriv (surfaceCurve Φ γ)) s) (unitNormal Φ (γ s)) /
        ‖deriv (surfaceCurve Φ γ) s‖ ^ 2 := by rfl

/-- The geodesic curvature $\kappa_g(s) = \langle \sigma''(s), \mathbf{N}(\gamma(s)) \times
\sigma'(s) \rangle / \|\sigma'(s)\|^3$ of a surface curve $\sigma = \Phi \circ \gamma$ at $s$. -/
def geodesicCurvature (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) : ℝ :=
  inner ℝ (deriv (deriv (surfaceCurve Φ γ)) s)
      (toLp 2 (ofLp (unitNormal Φ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Φ γ) s))) /
    ‖deriv (surfaceCurve Φ γ) s‖ ^ 3

/-- Definitional unfolding of `geodesicCurvature`. -/
theorem geodesicCurvature_def (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    geodesicCurvature Φ γ s =
      inner ℝ (deriv (deriv (surfaceCurve Φ γ)) s)
          (toLp 2 (ofLp (unitNormal Φ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Φ γ) s))) /
        ‖deriv (surfaceCurve Φ γ) s‖ ^ 3 := by rfl

/-- A surface curve $\sigma = \Phi \circ \gamma$ is asymptotic at $s$ if its normal curvature
vanishes at $s$ (Definition 2.5). -/
def IsAsymptoticAt (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) : Prop :=
  normalCurvature Φ γ s = 0

/-- Definitional unfolding of `IsAsymptoticAt`. -/
@[simp]
theorem isAsymptoticAt_iff (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    IsAsymptoticAt Φ γ s ↔ normalCurvature Φ γ s = 0 := by rfl

/-- Second fundamental form formula for the normal component of acceleration:
$\langle \sigma''(s), \mathbf{N} \rangle = L u'^2 + 2 M u' v' + N v'^2$. -/
theorem inner_deriv_deriv_unitNormal {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) :
    inner ℝ (deriv (deriv (surfaceCurve Φ γ)) s) (unitNormal Φ (γ s)) =
      secondFundFormMat Φ (γ s) 0 0 * deriv γ s 0 ^ 2 +
        2 * secondFundFormMat Φ (γ s) 0 1 * deriv γ s 0 * deriv γ s 1 +
        secondFundFormMat Φ (γ s) 1 1 * deriv γ s 1 ^ 2 := by
  rw [deriv_deriv_surfaceCurve hΦ hγ]
  simp only [inner_add_left, real_inner_smul_left, inner_paramTangent_unitNormal, mul_zero,
    zero_add, ← secondFundFormMat_apply]
  ring

/-- For a unit-speed surface curve, $\kappa_n = L u'^2 + 2 M u' v' + N v'^2$
(`main.tex:161`). -/
theorem normalCurvature_eq_secondFundForm {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    normalCurvature Φ γ s =
      secondFundFormMat Φ (γ s) 0 0 * deriv γ s 0 ^ 2 +
        2 * secondFundFormMat Φ (γ s) 0 1 * deriv γ s 0 * deriv γ s 1 +
        secondFundFormMat Φ (γ s) 1 1 * deriv γ s 1 ^ 2 := by
  rw [normalCurvature_def, hunit, one_pow, div_one, inner_deriv_deriv_unitNormal hΦ hγ]

/-- Arbitrary-speed second fundamental form formula for normal curvature:
$\kappa_n(s) = (L u'^2 + 2 M u' v' + N v'^2) / \|\sigma'(s)\|^2$. -/
theorem normalCurvature_eq_secondFundForm_div {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) :
    normalCurvature Φ γ s =
      (secondFundFormMat Φ (γ s) 0 0 * deriv γ s 0 ^ 2 +
        2 * secondFundFormMat Φ (γ s) 0 1 * deriv γ s 0 * deriv γ s 1 +
        secondFundFormMat Φ (γ s) 1 1 * deriv γ s 1 ^ 2) /
      ‖deriv (surfaceCurve Φ γ) s‖ ^ 2 := by
  rw [normalCurvature_def, inner_deriv_deriv_unitNormal hΦ hγ]

/-- For a unit-speed surface curve, $\kappa_n(s) = \kappa(s) \langle \vec{n}(s), \mathbf{N}
\rangle$ (`main.tex:157`). -/
theorem normalCurvature_eq_frenetCurvature_mul_inner {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1) :
    normalCurvature Φ γ s =
      frenetCurvature (surfaceCurve Φ γ) s *
        inner ℝ (principalNormal (surfaceCurve Φ γ) s) (unitNormal Φ (γ s)) := by
  have hσ2 : ContDiffAt ℝ 2 (surfaceCurve Φ γ) s := contDiffAt_surfaceCurve hΦ hγ
  have hnorm1 : ‖deriv (surfaceCurve Φ γ) s‖ = 1 := hunit.self_of_nhds
  have hna := curveNormalAccel_of_unitSpeed hσ2 hunit
  have hfc := frenetCurvature_of_unitSpeed hσ2 hunit
  rw [normalCurvature_def, hnorm1, one_pow, div_one, principalNormal_def, hna, hfc,
    real_inner_smul_left]
  by_cases hdd : deriv (deriv (surfaceCurve Φ γ)) s = 0
  · simp [hdd]
  · have hne : ‖deriv (deriv (surfaceCurve Φ γ)) s‖ ≠ 0 := norm_ne_zero_iff.mpr hdd
    field_simp

/-- Darboux frame decomposition of a unit-speed surface curve (`main.tex:154`):
$\sigma''(s) = \kappa_g(s) (\mathbf{N} \times \sigma'(s)) + \kappa_n(s) \mathbf{N}$. -/
theorem deriv_deriv_surfaceCurve_eq_darboux {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1) :
    deriv (deriv (surfaceCurve Φ γ)) s =
      geodesicCurvature Φ γ s •
        toLp 2 (ofLp (unitNormal Φ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Φ γ) s)) +
      normalCurvature Φ γ s • unitNormal Φ (γ s) := by
  set tvec : ℝ³ := deriv (surfaceCurve Φ γ) s
  set nvec : ℝ³ := unitNormal Φ (γ s)
  set gvec : ℝ³ := toLp 2 (ofLp nvec ⨯₃ ofLp tvec)
  have hσ2 : ContDiffAt ℝ 2 (surfaceCurve Φ γ) s := contDiffAt_surfaceCurve hΦ hγ
  have ht_norm : ‖tvec‖ = 1 := hunit.self_of_nhds
  have hn_norm : ‖nvec‖ = 1 := norm_unitNormal_of_ne_zero hnc
  have htn : inner ℝ tvec nvec = 0 := by
    rw [show tvec = deriv γ s 0 • paramTangent Φ (γ s) 0 + deriv γ s 1 • paramTangent Φ (γ s) 1
      from deriv_surfaceCurve (hΦ.differentiableAt (by norm_num))
        (hγ.differentiableAt (by norm_num))]
    simp [nvec, inner_add_left, real_inner_smul_left]
  have hnt : inner ℝ nvec tvec = 0 := by rw [real_inner_comm, htn]
  have hgn : inner ℝ gvec nvec = 0 := by
    simp [gvec, EuclideanSpace.inner_eq_star_dotProduct, dot_self_cross]
  have hng : inner ℝ nvec gvec = 0 := by rw [real_inner_comm, hgn]
  have hgt : inner ℝ gvec tvec = 0 := by
    simp [gvec, EuclideanSpace.inner_eq_star_dotProduct, dot_cross_self]
  have htg : inner ℝ tvec gvec = 0 := by rw [real_inner_comm, hgt]
  have hdot_sq (v : ℝ³) : ofLp v ⬝ᵥ ofLp v = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hg_norm : ‖gvec‖ = 1 := by
    have hsq : ‖gvec‖ ^ 2 = 1 := by
      rw [← hdot_sq gvec, show ofLp gvec = ofLp nvec ⨯₃ ofLp tvec from rfl, cross_dot_cross,
        hdot_sq nvec, hdot_sq tvec, hn_norm, ht_norm]
      have hnt2 : ofLp nvec ⬝ᵥ ofLp tvec = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct] using htn
      have htn2 : ofLp tvec ⬝ᵥ ofLp nvec = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct] using hnt
      rw [hnt2, htn2]
      norm_num
    nlinarith [norm_nonneg gvec]
  have horth : Orthonormal ℝ ![tvec, gvec, nvec] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ht_norm, hg_norm, hn_norm, htn, hnt, hgn, hng, hgt, htg]
  let b := OrthonormalBasis.mkOfOrthogonalEqBot horth (by
    have hcard : Module.finrank ℝ ℝ³ = Fintype.card (Fin 3) := by simp
    have htop : Submodule.span ℝ (Set.range ![tvec, gvec, nvec]) = ⊤ :=
      horth.linearIndependent.span_eq_top_of_card_eq_finrank hcard.symm
    rw [htop]
    exact Submodule.top_orthogonal_eq_bot)
  have hsum := b.sum_repr' (deriv (deriv (surfaceCurve Φ γ)) s)
  rw [Fin.sum_univ_three] at hsum
  have hb0 : b 0 = tvec := by simp [b]
  have hb1 : b 1 = gvec := by simp [b]
  have hb2 : b 2 = nvec := by simp [b]
  rw [hb0, hb1, hb2] at hsum
  have hdd_t : inner ℝ tvec (deriv (deriv (surfaceCurve Φ γ)) s) = 0 := by
    rw [real_inner_comm]
    exact inner_deriv_deriv_of_unitSpeed hσ2 hunit
  have hkg : inner ℝ gvec (deriv (deriv (surfaceCurve Φ γ)) s) = geodesicCurvature Φ γ s := by
    rw [real_inner_comm, geodesicCurvature_def, show deriv (surfaceCurve Φ γ) s = tvec from rfl,
      ht_norm, one_pow, div_one]
  have hkn : inner ℝ nvec (deriv (deriv (surfaceCurve Φ γ)) s) = normalCurvature Φ γ s := by
    rw [real_inner_comm, normalCurvature_def, show deriv (surfaceCurve Φ γ) s = tvec from rfl,
      ht_norm, one_pow, div_one]
  rw [hdd_t, zero_smul, zero_add, hkg, hkn] at hsum
  exact hsum.symm

end DarbouxCurvatures

/-! ### Covariant derivative along a surface curve and geodesics (Section 4 definitions) -/

section ParallelAndGeodesic

/-- Covariant derivative $\frac{DX}{ds}(s)$ of a tangential vector field
$X(t) = X_0(t)\Phi_u(\gamma(t)) + X_1(t)\Phi_v(\gamma(t))$ along the curve $\sigma = \Phi \circ
\gamma$ on $\Phi$ (`main.tex:439,462`). -/
def covariantDerivAlong (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (X : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ³ :=
  ∑ k : Fin 2,
    (deriv (X k) s +
      ∑ i : Fin 2, ∑ j : Fin 2,
        christoffelSecond Φ (γ s) k i j * X i s * deriv γ s j) •
    paramTangent Φ (γ s) k

/-- Definitional unfolding of `covariantDerivAlong`. -/
theorem covariantDerivAlong_def (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (X : Fin 2 → ℝ → ℝ) (s : ℝ) :
    covariantDerivAlong Φ γ X s =
      ∑ k : Fin 2,
        (deriv (X k) s +
          ∑ i : Fin 2, ∑ j : Fin 2,
            christoffelSecond Φ (γ s) k i j * X i s * deriv γ s j) •
        paramTangent Φ (γ s) k := by rfl

/-- Expanded two-coordinate formula for `covariantDerivAlong`. -/
theorem covariantDerivAlong_eq_fin_two (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (X : Fin 2 → ℝ → ℝ) (s : ℝ) :
    covariantDerivAlong Φ γ X s =
      (deriv (X 0) s +
        christoffelSecond Φ (γ s) 0 0 0 * X 0 s * deriv γ s 0 +
        christoffelSecond Φ (γ s) 0 0 1 * X 0 s * deriv γ s 1 +
        christoffelSecond Φ (γ s) 0 1 0 * X 1 s * deriv γ s 0 +
        christoffelSecond Φ (γ s) 0 1 1 * X 1 s * deriv γ s 1) • paramTangent Φ (γ s) 0 +
      (deriv (X 1) s +
        christoffelSecond Φ (γ s) 1 0 0 * X 0 s * deriv γ s 0 +
        christoffelSecond Φ (γ s) 1 0 1 * X 0 s * deriv γ s 1 +
        christoffelSecond Φ (γ s) 1 1 0 * X 1 s * deriv γ s 0 +
        christoffelSecond Φ (γ s) 1 1 1 * X 1 s * deriv γ s 1) • paramTangent Φ (γ s) 1 := by
  simp only [covariantDerivAlong_def, Fin.sum_univ_two, add_assoc]

/-- A tangential vector field $X$ is parallel along $\sigma = \Phi \circ \gamma$ at $s$ if
$\frac{DX}{ds}(s) = 0$ (Definition 4.1). -/
def IsParallelAlongAt (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (X : Fin 2 → ℝ → ℝ) (s : ℝ) : Prop :=
  covariantDerivAlong Φ γ X s = 0

/-- Definitional unfolding of `IsParallelAlongAt`. -/
@[simp]
theorem isParallelAlongAt_iff (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (X : Fin 2 → ℝ → ℝ) (s : ℝ) :
    IsParallelAlongAt Φ γ X s ↔ covariantDerivAlong Φ γ X s = 0 := by rfl

/-- A tangential vector field $X$ is parallel along $\sigma = \Phi \circ \gamma$ on $I$ if it is
parallel at every $s \in I$ (Definition 4.1). -/
def IsParallelAlongOn (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (X : Fin 2 → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, IsParallelAlongAt Φ γ X s

/-- Definitional unfolding of `IsParallelAlongOn`. -/
@[simp]
theorem isParallelAlongOn_iff (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (X : Fin 2 → ℝ → ℝ) (I : Set ℝ) :
    IsParallelAlongOn Φ γ X I ↔ ∀ s ∈ I, IsParallelAlongAt Φ γ X s := by rfl

/-- A curve $\sigma = \Phi \circ \gamma$ satisfies the geodesic condition at $s$ if its velocity
vector field is parallel along $\sigma$ at $s$: $\frac{D\sigma'}{ds}(s) = 0$ (Definition 4.2). -/
def IsGeodesicAt (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) : Prop :=
  IsParallelAlongAt Φ γ (fun i t ↦ deriv γ t i) s

/-- Definitional unfolding of `IsGeodesicAt`. -/
@[simp]
theorem isGeodesicAt_iff (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    IsGeodesicAt Φ γ s ↔ covariantDerivAlong Φ γ (fun i t ↦ deriv γ t i) s = 0 := by rfl

/-- A curve $\sigma = \Phi \circ \gamma$ is a geodesic on $I$ if it is non-constant on $I$ and
satisfies the geodesic condition at every $s \in I$ (Definition 4.2). -/
def IsGeodesicOn (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (I : Set ℝ) : Prop :=
  (¬ ∃ c : ℝ³, ∀ s ∈ I, surfaceCurve Φ γ s = c) ∧ ∀ s ∈ I, IsGeodesicAt Φ γ s

/-- Definitional unfolding of `IsGeodesicOn`. -/
@[simp]
theorem isGeodesicOn_iff (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (I : Set ℝ) :
    IsGeodesicOn Φ γ I ↔
      (¬ ∃ c : ℝ³, ∀ s ∈ I, surfaceCurve Φ γ s = c) ∧ ∀ s ∈ I, IsGeodesicAt Φ γ s := by rfl

/-- Covariant acceleration along $\sigma = \Phi \circ \gamma$ in explicit coordinate form
(`main.tex:462`). -/
theorem covariantDerivAlong_velocity_eq {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) :
    covariantDerivAlong Φ γ (fun i t ↦ deriv γ t i) s =
      (deriv (deriv γ) s 0 +
        christoffelSecond Φ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
        2 * christoffelSecond Φ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
        christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 2) • paramTangent Φ (γ s) 0 +
      (deriv (deriv γ) s 1 +
        christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
        2 * christoffelSecond Φ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
        christoffelSecond Φ (γ s) 1 1 1 * deriv γ s 1 ^ 2) • paramTangent Φ (γ s) 1 := by
  rw [covariantDerivAlong_eq_fin_two, (hasDerivAt_deriv_coord hγ 0).deriv,
    (hasDerivAt_deriv_coord hγ 1).deriv, christoffelSecond_comm hΦ 0 1 0,
    christoffelSecond_comm hΦ 1 1 0]
  congr 1 <;> congr 1 <;> ring

/-- The ambient acceleration $\sigma''(s)$ decomposes as the covariant acceleration plus the
normal second-fundamental-form component. -/
theorem deriv_deriv_surfaceCurve_eq_covariant_add_normal {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) (hnc : normalCross Φ (γ s) ≠ 0) :
    deriv (deriv (surfaceCurve Φ γ)) s =
      covariantDerivAlong Φ γ (fun i t ↦ deriv γ t i) s +
        (secondFundFormMat Φ (γ s) 0 0 * deriv γ s 0 ^ 2 +
          2 * secondFundFormMat Φ (γ s) 0 1 * deriv γ s 0 * deriv γ s 1 +
          secondFundFormMat Φ (γ s) 1 1 * deriv γ s 1 ^ 2) • unitNormal Φ (γ s) := by
  rw [deriv_deriv_surfaceCurve hΦ hγ, covariantDerivAlong_velocity_eq hΦ hγ]
  rw [paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc 0 0,
    paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc 0 1,
    paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc 1 1]
  simp only [Fin.sum_univ_two, smul_add, smul_smul]
  module

/-- Equivalence of the geodesic condition at $s$ with the coordinate geodesic differential equation
system (`main.tex:466-473`). -/
theorem isGeodesicAt_iff_ode {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) (hnc : normalCross Φ (γ s) ≠ 0) :
    IsGeodesicAt Φ γ s ↔
      (deriv (deriv γ) s 0 +
        christoffelSecond Φ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
        2 * christoffelSecond Φ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
        christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 2 = 0) ∧
      (deriv (deriv γ) s 1 +
        christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
        2 * christoffelSecond Φ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
        christoffelSecond Φ (γ s) 1 1 1 * deriv γ s 1 ^ 2 = 0) := by
  rw [isGeodesicAt_iff, covariantDerivAlong_velocity_eq hΦ hγ]
  have hli : LinearIndependent ℝ (paramTangent Φ (γ s)) :=
    (normalCross_ne_zero_iff_linearIndependent Φ (γ s)).mp hnc
  constructor
  · intro h0
    set a0 := deriv (deriv γ) s 0 +
      christoffelSecond Φ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
      2 * christoffelSecond Φ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
      christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 2
    set a1 := deriv (deriv γ) s 1 +
      christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
      2 * christoffelSecond Φ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
      christoffelSecond Φ (γ s) 1 1 1 * deriv γ s 1 ^ 2
    have hsum : ∑ i : Fin 2, ![a0, a1] i • paramTangent Φ (γ s) i = 0 := by
      simpa [Fin.sum_univ_two] using h0
    have hzero := Fintype.linearIndependent_iff.mp hli ![a0, a1] hsum
    exact ⟨hzero 0, hzero 1⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1, zero_smul, zero_smul, add_zero]

/-- At a regular $C^2$ point, a curve is geodesic at $s$ if and only if its ambient acceleration is
orthogonal to the surface tangent plane. -/
theorem isGeodesicAt_iff_accel_orthogonal {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) (hnc : normalCross Φ (γ s) ≠ 0) :
    IsGeodesicAt Φ γ s ↔
      ∀ i : Fin 2, inner ℝ (deriv (deriv (surfaceCurve Φ γ)) s) (paramTangent Φ (γ s) i) = 0 := by
  rw [deriv_deriv_surfaceCurve_eq_covariant_add_normal hΦ hγ hnc]
  constructor
  · intro hgeo i
    rw [(isGeodesicAt_iff Φ γ s).mp hgeo, zero_add, real_inner_smul_left,
      inner_unitNormal_paramTangent, mul_zero]
  · intro horth
    have hcov_mem : covariantDerivAlong Φ γ (fun i t ↦ deriv γ t i) s ∈
        (fderiv ℝ Φ (γ s)).range := by
      rw [covariantDerivAlong_velocity_eq hΦ hγ, mem_range_fderiv_iff]
      exact ⟨_, _, rfl⟩
    have hcov_orth : ∀ i : Fin 2,
        inner ℝ (covariantDerivAlong Φ γ (fun i t ↦ deriv γ t i) s)
          (paramTangent Φ (γ s) i) = 0 := by
      intro i
      have hi := horth i
      rw [inner_add_left, real_inner_smul_left, inner_unitNormal_paramTangent, mul_zero,
        add_zero] at hi
      exact hi
    have hself : inner ℝ (covariantDerivAlong Φ γ (fun i t ↦ deriv γ t i) s)
        (covariantDerivAlong Φ γ (fun i t ↦ deriv γ t i) s) = 0 := by
      rcases (mem_range_fderiv_iff Φ (γ s) _).mp hcov_mem with ⟨c0, c1, hc⟩
      conv_rhs => rw [← zero_add (0 : ℝ)]
      rw [hc]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hc, hcov_orth 0,
        hcov_orth 1, mul_zero, mul_zero]
    exact (isGeodesicAt_iff Φ γ s).mpr (inner_self_eq_zero.mp hself)

end ParallelAndGeodesic

end

end Papers.arxiv_1907_03597
