module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Geometry.Euclidean.PlanarCurve

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fractional Calculus Preliminaries, Planar Curve Geometry, and Introductory Observations

Formalizes Section 2 (Preliminaries: Definitions 2.1–2.2, 2.4–2.7, and Theorem 2.2) and
Section 3 (Observations (1) and (2), equations `(3.11)`–`(3.12)`) of Madhuri Patil and
Sachin Bhalekar, *Analysis of solution trajectories of linear fractional order systems*
(`arXiv:1904.08715`, `1.tex`).

## Main declarations

- **Fractional integral and piecewise Caputo derivative** (`MeasureTheory`):
  - Reuses `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.caputoDeriv`, and
    `MeasureTheory.caputoDerivOrder`.
  - `riemannLiouvilleIntegral_zero_left_real`, `caputoDerivAt`,
    `caputoDerivAt_def`, `caputoDerivAt_of_mem_Ioo`,
    `caputoDerivAt_natCast`, `caputoDerivAt_of_Ioo_nat`,
    `caputoDerivAt_const`.
- **Curve speed, orthogonal maps, congruent curves, and planar Frenet apparatus**
  (`EuclideanGeometry`):
  - `curveSpeed`, `curveSpeed_def`,
    `curveSpeed_nonneg`, `curveSpeed_const`,
    `curveSpeed_fin_two_eq_sqrt`.
  - `IsOrthogonalMap`, `isOrthogonalMap_iff`,
    `IsOrthogonalMap.isometry`,
    `isOrthogonalMap_linearIsometryEquiv`,
    `isOrthogonalMap_of_mem_orthogonalGroup`,
    `isometry_mulVec_of_mem_orthogonalGroup`,
    `isOrthogonalMap_rot90LI`,
    `not_isOrthogonalMap_two_smul`.
  - `CurvesCongruentOn`, `curvesCongruentOn_iff`,
    `curvesCongruentOn_refl`, `CurvesCongruentOn.symm`,
    `CurvesCongruentOn.trans`,
    `curvesCongruentOn_comp_isometry`,
    `curvesCongruentOn_comp_orthogonal`,
    `curvesCongruentOn_rot90`,
    `not_curvesCongruentOn_line_scale`.
  - `deriv_fin_two_apply_zero`, `deriv_fin_two_apply_one`,
    `deriv_deriv_fin_two_apply_zero`,
    `deriv_deriv_fin_two_apply_one`,
    `planarUnitTangent_apply_zero`,
    `planarUnitTangent_apply_one`,
    `planarUnitNormal_apply_zero`,
    `planarUnitNormal_apply_one`,
    `planarSignedCurvature_eq_det_div_rpow`,
    `planarCurvature_eq_abs_det_div_cube`,
    `deriv_mulVec_curve`, `deriv_deriv_mulVec_curve`,
    `planarCross_mulVec`,
    `curveSpeed_mulVec_of_mem_orthogonalGroup`,
    `planarSignedCurvature_mulVec_curve`,
    `planarCurvature_mulVec_curve`.
- **Section 3 Observations (1) and (2)** (`EuclideanGeometry`):
  - `obs1Mat`, `obs1Mat_def`,
    `obs1Sol`, `obs1Sol_def`,
    `hasDerivAt_obs1Sol`, `obs1Sol_zero`,
    `obs1Sol_half`, `hasDerivAt_obs1Sol_add`,
    `obs1Sol_shifted`.
  - `obs2Sol`, `obs2Sol_def`,
    `obs2Sol_zero`, `hasDerivAt_obs2Sol`,
    `obs2Sol_eq_iff`, `obs2Sol_self_intersection`,
    `obs2Sol_injOn_Ici`, `obs2Sol_injOn_Ioi_neg_sqrt`.

## Source correspondence

- `1.tex`:
  - `\label{Def 3,2.1}`, eq. `(3.1)` (lines 43–49):
    `MeasureTheory.riemannLiouvilleIntegral`,
    `riemannLiouvilleIntegral_zero_left_real`.
  - `\label{Def 3,2.2}`, eq. `(3.2)` (lines 50–60): `caputoDerivAt`,
    `caputoDerivAt_of_mem_Ioo`, `caputoDerivAt_natCast`,
    `caputoDerivAt_of_Ioo_nat`, `caputoDerivAt_const`.
  - `\label{def 3,2.4}`, eq. `(3.5)` (lines 71–75): `curveSpeed`,
    `curveSpeed_fin_two_eq_sqrt`.
  - `\label{def 3,2.5}`, eq. `(3.6)` (lines 76–82): `Isometry`.
  - `\label{def 3,2.6}` (lines 83–85): `CurvesCongruentOn`.
  - `\label{def 3,2.7}`, eq. `(3.7)` (lines 86–92): `IsOrthogonalMap`,
    `IsOrthogonalMap.isometry`,
    `isOrthogonalMap_of_mem_orthogonalGroup`.
  - `\label{Thm 3,2.2}`, eq. `(3.10)` (lines 105–117):
    `planarUnitTangent_apply_zero`,
    `planarUnitTangent_apply_one`,
    `planarUnitNormal_apply_zero`,
    `planarUnitNormal_apply_one`,
    `planarSignedCurvature_eq_det_div_rpow`,
    `planarCurvature_eq_abs_det_div_cube`.
  - Observation `(1)`, eq. `(3.11)` (lines 121–132): `obs1Mat`,
    `obs1Sol`, `hasDerivAt_obs1Sol`,
    `obs1Sol_zero`, `obs1Sol_half`,
    `obs1Sol_shifted`.
  - Observation `(2)`, eq. `(3.12)` (lines 141–147): `obs2Sol`,
    `hasDerivAt_obs2Sol`, `obs2Sol_self_intersection`,
    `obs2Sol_injOn_Ici`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix Real Topology

/-! ### Section 1: Fractional Integral and Piecewise Caputo Derivative -/

namespace Papers.arxiv_1904_08715

open MeasureTheory

/-- Left-sided Riemann–Liouville fractional integral on $\mathbb{R}$ anchored at $0$:
$(I_{0^+}^\alpha f)(t) = \frac{1}{\Gamma(\alpha)} \int_{(0, t)} (t - \tau)^{\alpha - 1} f(\tau)
\,\mathrm{d}\tau$. -/
theorem riemannLiouvilleIntegral_zero_left_real (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleIntegral α 0 f t =
      (Real.Gamma α)⁻¹ * ∫ τ in Ioo 0 t, (t - τ) ^ (α - 1) * f τ := by
  rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [smul_eq_mul]
  ring

section CaputoPiecewise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise Caputo fractional derivative anchored at $0$ for order $\alpha > 0$: equals
`iteratedDeriv n f t` when $\alpha = n \in \mathbb{N}$ and `caputoDerivOrder ⌈α⌉₊ α 0 f t`
otherwise. -/
noncomputable def caputoDerivAt (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if α = (Nat.ceil α : ℝ) then iteratedDeriv (Nat.ceil α) f t
  else caputoDerivOrder (Nat.ceil α) α 0 f t

/-- Definitional unfolding of `caputoDerivAt`. -/
theorem caputoDerivAt_def (α : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivAt α f t =
      if α = (Nat.ceil α : ℝ) then iteratedDeriv (Nat.ceil α) f t
      else caputoDerivOrder (Nat.ceil α) α 0 f t := rfl

/-- For an integer $n \ge 1$ and real order $n - 1 < \alpha < n$, `caputoDerivAt α f t`
reduces to `caputoDerivOrder n α 0 f t`. -/
theorem caputoDerivAt_of_Ioo_nat {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hlo : (n : ℝ) - 1 < α) (hhi : α < n) (f : ℝ → E) (t : ℝ) :
    caputoDerivAt α f t = caputoDerivOrder n α 0 f t := by
  have hceil : Nat.ceil α = n :=
    (Nat.ceil_eq_iff (Nat.pos_iff_ne_zero.mp hn)).mpr
      ⟨by rw [Nat.cast_sub hn, Nat.cast_one]; exact hlo, hhi.le⟩
  rw [caputoDerivAt_def, hceil, ite_eq_right_iff.mpr fun h ↦ absurd h hhi.ne]

/-- For $0 < \alpha < 1$, `caputoDerivAt α f t` reduces to `caputoDeriv α 0 f t`. -/
theorem caputoDerivAt_of_mem_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : ℝ → E) (t : ℝ) : caputoDerivAt α f t = caputoDeriv α 0 f t := by
  rw [caputoDerivAt_of_Ioo_nat le_rfl (by simpa using hα0) (by simpa using hα1),
    caputoDerivOrder_one]

/-- At an integer order $n \ge 1$, `caputoDerivAt (n : ℝ) f t` reduces to
`iteratedDeriv n f t`. -/
theorem caputoDerivAt_natCast {n : ℕ} (hn : 1 ≤ n) (f : ℝ → E) (t : ℝ) :
    caputoDerivAt (n : ℝ) f t = iteratedDeriv n f t := by
  have hceil : Nat.ceil (n : ℝ) = n :=
    (Nat.ceil_eq_iff (Nat.pos_iff_ne_zero.mp hn)).mpr
      ⟨by rw [Nat.cast_sub hn, Nat.cast_one]; linarith, le_rfl⟩
  rw [caputoDerivAt_def, hceil, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For every order $\alpha > 0$, the piecewise Caputo derivative of a constant function vanishes
identically. -/
theorem caputoDerivAt_const {α : ℝ} (hα : 0 < α) (c : E) (t : ℝ) :
    caputoDerivAt α (fun _ ↦ c) t = 0 := by
  rw [caputoDerivAt_def]
  have hpos : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα
  split_ifs
  · rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.pos_iff_ne_zero.mp hpos)]
  · exact caputoDerivOrder_const hpos α 0 c t

end CaputoPiecewise

/-! ### Section 2: Curve Speed, Orthogonal Maps, Congruence, and Planar Frenet Apparatus -/

open EuclideanGeometry

section CurveSpeed

/-- Speed $\nu(t) = \lVert \gamma'(t) \rVert$ of a curve
$\gamma : \mathbb{R} \to \mathbb{R}^n$ at parameter $t$. -/
noncomputable def curveSpeed {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ‖deriv γ t‖

/-- Definitional unfolding of `curveSpeed`. -/
theorem curveSpeed_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    curveSpeed γ t = ‖deriv γ t‖ := rfl

/-- Curve speed is nonnegative everywhere. -/
theorem curveSpeed_nonneg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 ≤ curveSpeed γ t := norm_nonneg _

/-- A constant curve has zero speed everywhere. -/
@[simp]
theorem curveSpeed_const {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    curveSpeed (fun _ ↦ p) t = 0 := by
  rw [curveSpeed_def, deriv_const, norm_zero]

end CurveSpeed

section CoordinateDeriv

private lemma deriv_euclidean_apply {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (i : Fin n) :
    deriv γ t i = deriv (fun s ↦ γ s i) t := by
  have hp := ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    hγ.hasDerivAt).deriv
  simpa [Function.comp_def, PiLp.proj_apply] using hp.symm

/-- First coordinate of the derivative of a differentiable planar curve equals the derivative of
its first coordinate. -/
theorem deriv_fin_two_apply_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv γ t 0 = deriv (fun s ↦ γ s 0) t :=
  deriv_euclidean_apply hγ 0

/-- Second coordinate of the derivative of a differentiable planar curve equals the derivative of
its second coordinate. -/
theorem deriv_fin_two_apply_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv γ t 1 = deriv (fun s ↦ γ s 1) t :=
  deriv_euclidean_apply hγ 1

private lemma deriv_deriv_euclidean_apply {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (i : Fin n) :
    deriv (deriv γ) t i = deriv (deriv (fun s ↦ γ s i)) t := by
  have hd2 : DifferentiableAt ℝ (deriv γ) t :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun s ↦ deriv γ s i) =ᶠ[𝓝 t] deriv (fun s ↦ γ s i) := by
    filter_upwards [hγ.eventually (by norm_num)] with s hs
    exact deriv_euclidean_apply (hs.differentiableAt (by norm_num)) i
  rw [deriv_euclidean_apply hd2 i, hev.deriv_eq]

/-- First coordinate of the second derivative of a $C^2$ planar curve equals the second
derivative of its first coordinate. -/
theorem deriv_deriv_fin_two_apply_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv γ) t 0 = deriv (deriv (fun s ↦ γ s 0)) t :=
  deriv_deriv_euclidean_apply hγ 0

/-- Second coordinate of the second derivative of a $C^2$ planar curve equals the second
derivative of its second coordinate. -/
theorem deriv_deriv_fin_two_apply_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv γ) t 1 = deriv (deriv (fun s ↦ γ s 1)) t :=
  deriv_deriv_euclidean_apply hγ 1

/-- Speed of a differentiable planar curve in terms of its coordinate derivatives:
$\nu(t) = \sqrt{\dot{x}(t)^2 + \dot{y}(t)^2}$. -/
theorem curveSpeed_fin_two_eq_sqrt {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    curveSpeed γ t =
      Real.sqrt (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) := by
  rw [curveSpeed_def, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    deriv_fin_two_apply_zero hγ, deriv_fin_two_apply_one hγ]

end CoordinateDeriv

section OrthogonalAndCongruence

/-- A transformation $C : \mathbb{R}^n \to \mathbb{R}^n$ is orthogonal if it preserves inner
products: $\langle C(p), C(q) \rangle = \langle p, q \rangle$ for all
$p, q \in \mathbb{R}^n$. -/
def IsOrthogonalMap {n : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p q : EuclideanSpace ℝ (Fin n), ⟪C p, C q⟫_ℝ = ⟪p, q⟫_ℝ

/-- Unfolding characterization of `IsOrthogonalMap`. -/
@[simp, grind =]
theorem isOrthogonalMap_iff {n : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsOrthogonalMap C ↔ ∀ p q : EuclideanSpace ℝ (Fin n), ⟪C p, C q⟫_ℝ = ⟪p, q⟫_ℝ :=
  Iff.rfl

/-- Every orthogonal transformation of $\mathbb{R}^n$ is an isometry. -/
theorem IsOrthogonalMap.isometry {n : ℕ}
    {C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hC : IsOrthogonalMap C) :
    Isometry C := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  have hsq : dist (C p) (C q) ^ 2 = dist p q ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      hC p p, hC p q, hC q p, hC q q]
  nlinarith [dist_nonneg (x := C p) (y := C q), dist_nonneg (x := p) (y := q)]

/-- Every linear isometry equivalence of $\mathbb{R}^n$ is an orthogonal transformation. -/
theorem isOrthogonalMap_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsOrthogonalMap L := fun p q ↦ L.inner_map_map p q

/-- Multiplication by an orthogonal matrix $Q \in O(n)$ defines an orthogonal transformation of
$\mathbb{R}^n$. -/
theorem isOrthogonalMap_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsOrthogonalMap (fun x ↦ WithLp.toLp 2 (Q.mulVec (WithLp.ofLp x))) := by
  intro p q
  have hQTQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQTQ,
    Matrix.vecMul_one]

/-- Multiplication by an orthogonal matrix $Q \in O(n)$ is an isometry of $\mathbb{R}^n$. -/
theorem isometry_mulVec_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Isometry (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Q.mulVec (WithLp.ofLp x))) :=
  (isOrthogonalMap_of_mem_orthogonalGroup hQ).isometry

/-- Positive witness: the $90^\circ$ counterclockwise planar rotation `rot90LI` is an
orthogonal transformation. -/
theorem isOrthogonalMap_rot90LI : IsOrthogonalMap rot90LI :=
  isOrthogonalMap_linearIsometryEquiv rot90LI

/-- Negative witness: scalar dilation $x \mapsto 2 x$ fails to be an orthogonal transformation
when $n \ge 1$. -/
theorem not_isOrthogonalMap_two_smul {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsOrthogonalMap (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • x) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
  have he : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _,
      one_pow]
  have h4 := h e₀ e₀
  rw [real_inner_smul_left, real_inner_smul_right, he] at h4
  norm_num at h4

/-- Two curves $\alpha, \beta : \mathbb{R} \to \mathbb{R}^n$ are congruent on $I \subseteq
\mathbb{R}$ if there exists an isometry $F$ of $\mathbb{R}^n$ such that $\beta(t) = F(\alpha(t))$
for all $t \in I$. -/
def CurvesCongruentOn {n : ℕ} (I : Set ℝ)
    (α β : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    Isometry F ∧ ∀ t ∈ I, β t = F (α t)

/-- Unfolding characterization of `CurvesCongruentOn`. -/
@[simp, grind =]
theorem curvesCongruentOn_iff {n : ℕ} (I : Set ℝ)
    (α β : ℝ → EuclideanSpace ℝ (Fin n)) :
    CurvesCongruentOn I α β ↔
      ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Isometry F ∧ ∀ t ∈ I, β t = F (α t) :=
  Iff.rfl

/-- Every curve is congruent to itself on any set $I$. -/
theorem curvesCongruentOn_refl {n : ℕ} (I : Set ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin n)) : CurvesCongruentOn I α α :=
  ⟨id, isometry_id, fun _ _ ↦ rfl⟩

private lemma isometry_toLinearIsometryEquiv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : Isometry F) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x, F x = e x + F 0 := by
  let F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ F x - F 0
  have hF₀_iso : Isometry F₀ := Isometry.of_dist_eq fun x y ↦ by
    simpa [F₀, dist_eq_norm] using hF.dist_eq x y
  have hF₀_norm : ∀ x, ‖F₀ x‖ = ‖x‖ := fun x ↦ by
    simpa [F₀, dist_zero_right] using hF₀_iso.dist_eq x 0
  have hF₀_inner : ∀ x y, ⟪F₀ x, F₀ y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    have h1 := norm_sub_sq_real (F₀ x) (F₀ y)
    have h2 := norm_sub_sq_real x y
    rw [hF₀_norm x, hF₀_norm y, ← dist_eq_norm, hF₀_iso.dist_eq x y, dist_eq_norm] at h1
    linarith
  have hF₀_add : ∀ x y, F₀ (x + y) = F₀ x + F₀ y := fun x y ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have hexp : ∀ u v w : EuclideanSpace ℝ (Fin n),
        ⟪u - (v + w), u - (v + w)⟫_ℝ =
          ⟪u, u⟫_ℝ - 2 * ⟪u, v⟫_ℝ - 2 * ⟪u, w⟫_ℝ +
            ⟪v, v⟫_ℝ + 2 * ⟪v, w⟫_ℝ + ⟪w, w⟫_ℝ := fun u v w ↦ by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
      rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
      ring
    rw [hexp, hF₀_inner, hF₀_inner, hF₀_inner, hF₀_inner, hF₀_inner, hF₀_inner, ← hexp,
      sub_self, inner_zero_left]
  have hF₀_smul : ∀ (c : ℝ) x, F₀ (c • x) = c • F₀ x := fun c x ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have hlin : ⟪F₀ (c • x) - c • F₀ x, F₀ (c • x) - c • F₀ x⟫_ℝ =
        ⟪F₀ (c • x), F₀ (c • x)⟫_ℝ - 2 * c * ⟪F₀ (c • x), F₀ x⟫_ℝ + c ^ 2 * ⟪F₀ x, F₀ x⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (F₀ x) (F₀ (c • x))]
      ring
    rw [hlin, hF₀_inner, hF₀_inner, hF₀_inner, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left]
    ring
  let L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := F₀
      map_add' := hF₀_add
      map_smul' := hF₀_smul
      norm_map' := hF₀_norm }
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp L.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L hsurj, fun x ↦ ?_⟩
  change F x = L x + F 0
  simp [L, F₀]

/-- Curve congruence is symmetric on $\mathbb{R}^n$. -/
theorem CurvesCongruentOn.symm {n : ℕ} {I : Set ℝ}
    {α β : ℝ → EuclideanSpace ℝ (Fin n)} (h : CurvesCongruentOn I α β) :
    CurvesCongruentOn I β α := by
  rcases h with ⟨F, hF, hβ⟩
  obtain ⟨e, he⟩ := isometry_toLinearIsometryEquiv hF
  refine ⟨fun y ↦ e.symm (y - F 0), Isometry.of_dist_eq fun y₁ y₂ ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [dist_eq_norm] using e.symm.isometry.dist_eq (y₁ - F 0) (y₂ - F 0)
  · dsimp only
    rw [hβ t ht, he (α t), add_sub_cancel_right, e.symm_apply_apply]

/-- Curve congruence is transitive on $\mathbb{R}^n$. -/
theorem CurvesCongruentOn.trans {n : ℕ} {I : Set ℝ}
    {α β γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h₁ : CurvesCongruentOn I α β) (h₂ : CurvesCongruentOn I β γ) :
    CurvesCongruentOn I α γ := by
  rcases h₁ with ⟨F₁, hF₁, hβ⟩
  rcases h₂ with ⟨F₂, hF₂, hγ⟩
  refine ⟨F₂ ∘ F₁, hF₂.comp hF₁, fun t ht ↦ ?_⟩
  rw [hγ t ht, hβ t ht, Function.comp_apply]

/-- Composing a curve with any isometry yields a congruent curve on any set $I$. -/
theorem curvesCongruentOn_comp_isometry {n : ℕ} (I : Set ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : Isometry F) :
    CurvesCongruentOn I α (fun t ↦ F (α t)) :=
  ⟨F, hF, fun _ _ ↦ rfl⟩

/-- Transforming a curve by an orthogonal matrix $Q \in O(n)$ yields a congruent curve. -/
theorem curvesCongruentOn_comp_orthogonal {n : ℕ} (I : Set ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    CurvesCongruentOn I α (fun t ↦ WithLp.toLp 2 (Q.mulVec (WithLp.ofLp (α t)))) :=
  curvesCongruentOn_comp_isometry I α (isometry_mulVec_of_mem_orthogonalGroup hQ)

/-- Positive witness: rotating the unit segment $t \mapsto (t, 0)$ by $90^\circ$ gives the
congruent segment $t \mapsto (0, t)$ on $[0, 1]$. -/
theorem curvesCongruentOn_rot90 :
    CurvesCongruentOn (Icc (0 : ℝ) 1)
      (fun t ↦ WithLp.toLp 2 ![t, 0]) (fun t ↦ WithLp.toLp 2 ![0, t]) := by
  refine ⟨rot90LI, rot90LI.isometry, fun t _ ↦ ?_⟩
  ext i
  fin_cases i <;> simp [rot90LI_apply]

/-- Negative witness: $t \mapsto (t, 0)$ and $t \mapsto (2t, 0)$ are not congruent on $[0, 1]$. -/
theorem not_curvesCongruentOn_line_scale :
    ¬ CurvesCongruentOn (Icc (0 : ℝ) 1)
      (fun t ↦ WithLp.toLp 2 ![t, 0]) (fun t ↦ WithLp.toLp 2 ![2 * t, 0]) := by
  rintro ⟨F, hF, hβ⟩
  have h0 : WithLp.toLp 2 ![2 * (0 : ℝ), 0] = F (WithLp.toLp 2 ![0, 0]) :=
    hβ 0 ⟨le_rfl, zero_le_one⟩
  have h1 : WithLp.toLp 2 ![2 * (1 : ℝ), 0] = F (WithLp.toLp 2 ![1, 0]) :=
    hβ 1 ⟨zero_le_one, le_rfl⟩
  have hdist := hF.dist_eq (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0])
  rw [← h0, ← h1] at hdist
  have hlhs : dist (WithLp.toLp 2 ![2 * (0 : ℝ), 0]) (WithLp.toLp 2 ![2 * (1 : ℝ), 0]) = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrhs : dist (WithLp.toLp 2 ![(0 : ℝ), 0]) (WithLp.toLp 2 ![1, 0]) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num
  linarith

end OrthogonalAndCongruence

section PlanarFrenetCoords

/-- First coordinate of the planar unit tangent vector:
$T_0(t) = \dot{x}(t) / \sqrt{\dot{x}(t)^2 + \dot{y}(t)^2}$. -/
theorem planarUnitTangent_apply_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    planarUnitTangent γ t 0 =
      deriv (fun s ↦ γ s 0) t /
        Real.sqrt (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) := by
  rw [planarUnitTangent_def, PiLp.smul_apply, smul_eq_mul, ← curveSpeed_def,
    curveSpeed_fin_two_eq_sqrt hγ, deriv_fin_two_apply_zero hγ, inv_mul_eq_div]

/-- Second coordinate of the planar unit tangent vector:
$T_1(t) = \dot{y}(t) / \sqrt{\dot{x}(t)^2 + \dot{y}(t)^2}$. -/
theorem planarUnitTangent_apply_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    planarUnitTangent γ t 1 =
      deriv (fun s ↦ γ s 1) t /
        Real.sqrt (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) := by
  rw [planarUnitTangent_def, PiLp.smul_apply, smul_eq_mul, ← curveSpeed_def,
    curveSpeed_fin_two_eq_sqrt hγ, deriv_fin_two_apply_one hγ, inv_mul_eq_div]

/-- First coordinate of the planar unit normal vector:
$N_0(t) = -\dot{y}(t) / \sqrt{\dot{x}(t)^2 + \dot{y}(t)^2}$. -/
theorem planarUnitNormal_apply_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    planarUnitNormal γ t 0 =
      -deriv (fun s ↦ γ s 1) t /
        Real.sqrt (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) := by
  rw [planarUnitNormal_def, rot90_apply_zero, planarUnitTangent_apply_one hγ, neg_div]

/-- Second coordinate of the planar unit normal vector:
$N_1(t) = \dot{x}(t) / \sqrt{\dot{x}(t)^2 + \dot{y}(t)^2}$. -/
theorem planarUnitNormal_apply_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    planarUnitNormal γ t 1 =
      deriv (fun s ↦ γ s 0) t /
        Real.sqrt (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) := by
  rw [planarUnitNormal_def, rot90_apply_one, planarUnitTangent_apply_zero hγ]

/-- Coordinate determinant formula `(3.10)` for the signed curvature of a $C^2$ planar curve:
$k(t) = (\dot{x}(t)\ddot{y}(t) - \dot{y}(t)\ddot{x}(t)) / (\dot{x}(t)^2 + \dot{y}(t)^2)^{3/2}$. -/
theorem planarSignedCurvature_eq_det_div_rpow {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    planarSignedCurvature γ t =
      (deriv (fun s ↦ γ s 0) t * deriv (deriv (fun s ↦ γ s 1)) t -
          deriv (fun s ↦ γ s 1) t * deriv (deriv (fun s ↦ γ s 0)) t) /
        (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) ^ ((3 : ℝ) / 2) := by
  have hdiff : DifferentiableAt ℝ γ t := hγ.differentiableAt (by norm_num)
  have hden : (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) ^ ((3 : ℝ) / 2) =
      ‖deriv γ t‖ ^ 3 := by
    have hsq : deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2 = ‖deriv γ t‖ ^ 2 := by
      rw [← deriv_fin_two_apply_zero hdiff, ← deriv_fin_two_apply_one hdiff,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_two]
      ring
    rw [hsq, ← Real.rpow_natCast (‖deriv γ t‖) 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [planarSignedCurvature_def, planarCross_def, hden,
    deriv_fin_two_apply_zero hdiff, deriv_fin_two_apply_one hdiff,
    deriv_deriv_fin_two_apply_zero hγ, deriv_deriv_fin_two_apply_one hγ]

/-- Coordinate determinant formula for the unsigned curvature of a $C^2$ planar curve:
$|k(t)| = |\dot{x}(t)\ddot{y}(t) - \dot{y}(t)\ddot{x}(t)| / \nu(t)^3$. -/
theorem planarCurvature_eq_abs_det_div_cube {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    planarCurvature γ t =
      |deriv (fun s ↦ γ s 0) t * deriv (deriv (fun s ↦ γ s 1)) t -
          deriv (fun s ↦ γ s 1) t * deriv (deriv (fun s ↦ γ s 0)) t| /
        curveSpeed γ t ^ 3 := by
  have hdiff : DifferentiableAt ℝ γ t := hγ.differentiableAt (by norm_num)
  rw [planarCurvature_def, planarSignedCurvature_def, planarCross_def,
    deriv_fin_two_apply_zero hdiff, deriv_fin_two_apply_one hdiff,
    deriv_deriv_fin_two_apply_zero hγ, deriv_deriv_fin_two_apply_one hγ,
    abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3), curveSpeed_def]

end PlanarFrenetCoords

section LinearTransformLaws

/-- Derivative of a differentiable curve in $\mathbb{R}^n$ transformed by a matrix $M$. -/
theorem deriv_mulVec_curve {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hX : DifferentiableAt ℝ X t) :
    deriv (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))) t =
      WithLp.toLp 2 (M.mulVec (WithLp.ofLp (deriv X t))) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hfun : (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))) = fun s ↦ L (X s) := by
    ext s i
    simp [L, Matrix.toLpLin_apply]
  have hval : WithLp.toLp 2 (M.mulVec (WithLp.ofLp (deriv X t))) = L (deriv X t) := by
    ext i
    simp [L, Matrix.toLpLin_apply]
  rw [hfun, hval]
  exact (L.hasFDerivAt.comp_hasDerivAt t hX.hasDerivAt).deriv

/-- Second derivative of a $C^2$ curve in $\mathbb{R}^n$ transformed by a matrix $M$. -/
theorem deriv_deriv_mulVec_curve {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hX : ContDiffAt ℝ 2 X t) :
    deriv (deriv (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s))))) t =
      WithLp.toLp 2 (M.mulVec (WithLp.ofLp (deriv (deriv X) t))) := by
  have hd2 : DifferentiableAt ℝ (deriv X) t :=
    (hX.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : deriv (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))) =ᶠ[𝓝 t]
      fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (deriv X s))) := by
    filter_upwards [hX.eventually (by norm_num)] with s hs
    exact deriv_mulVec_curve M (hs.differentiableAt (by norm_num))
  rw [hev.deriv_eq, deriv_mulVec_curve M hd2]

/-- The planar cross product scales by $\det M$ under any $2 \times 2$ matrix $M$. -/
theorem planarCross_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (WithLp.toLp 2 (M.mulVec (WithLp.ofLp u)))
        (WithLp.toLp 2 (M.mulVec (WithLp.ofLp v))) =
      M.det * planarCross u v := by
  rw [planarCross_def, planarCross_def, Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Speed is invariant under any orthogonal matrix $Q \in O(n)$ acting on a differentiable
curve in $\mathbb{R}^n$. -/
theorem curveSpeed_mulVec_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hX : DifferentiableAt ℝ X t) :
    curveSpeed (fun s ↦ WithLp.toLp 2 (Q.mulVec (WithLp.ofLp (X s)))) t = curveSpeed X t := by
  rw [curveSpeed_def, curveSpeed_def, deriv_mulVec_curve Q hX]
  have hnorm : ‖WithLp.toLp 2 (Q.mulVec (WithLp.ofLp (deriv X t)))‖ ^ 2 = ‖deriv X t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      isOrthogonalMap_of_mem_orthogonalGroup hQ (deriv X t) (deriv X t)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Q.mulVec (WithLp.ofLp (deriv X t)))),
    norm_nonneg (deriv X t)]

/-- Signed curvature transformation law for a $C^2$ planar curve under a $2 \times 2$ matrix
$M$: $k_{M X}(t) = \det(M) (\nu_X(t)^3 / \nu_{M X}(t)^3)\, k_X(t)$. -/
theorem planarSignedCurvature_mulVec_curve (M : Matrix (Fin 2) (Fin 2) ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hX : ContDiffAt ℝ 2 X t) :
    planarSignedCurvature (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))) t =
      M.det *
        (curveSpeed X t ^ 3 /
          curveSpeed (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))) t ^ 3) *
        planarSignedCurvature X t := by
  let Y : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))
  have hdiff : DifferentiableAt ℝ X t := hX.differentiableAt (by norm_num)
  have hd1 : deriv Y t = WithLp.toLp 2 (M.mulVec (WithLp.ofLp (deriv X t))) :=
    deriv_mulVec_curve M hdiff
  have hd2 : deriv (deriv Y) t = WithLp.toLp 2 (M.mulVec (WithLp.ofLp (deriv (deriv X) t))) :=
    deriv_deriv_mulVec_curve M hX
  change planarSignedCurvature Y t =
    M.det * (curveSpeed X t ^ 3 / curveSpeed Y t ^ 3) * planarSignedCurvature X t
  by_cases hX0 : curveSpeed X t = 0
  · have hdX : deriv X t = 0 := norm_eq_zero.mp (by rwa [curveSpeed_def] at hX0)
    have hdY : deriv Y t = 0 := by simp [hd1, hdX]
    simp [planarSignedCurvature_def, hdX, hdY, hX0]
  · by_cases hY0 : curveSpeed Y t = 0
    · have hny : ‖deriv Y t‖ = 0 := by rwa [curveSpeed_def] at hY0
      simp [planarSignedCurvature_def, hY0, hny]
    · rw [planarSignedCurvature_def, planarSignedCurvature_def, hd1, hd2, planarCross_mulVec,
        ← curveSpeed_def, ← hd1, ← curveSpeed_def]
      field_simp

/-- Unsigned curvature transformation law for a $C^2$ planar curve under a $2 \times 2$
matrix $M$: $|k_{M X}(t)| = |\det M| (\nu_X(t)^3 / \nu_{M X}(t)^3)\, |k_X(t)|$. -/
theorem planarCurvature_mulVec_curve (M : Matrix (Fin 2) (Fin 2) ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hX : ContDiffAt ℝ 2 X t) :
    planarCurvature (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))) t =
      |M.det| *
        (curveSpeed X t ^ 3 /
          curveSpeed (fun s ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp (X s)))) t ^ 3) *
        planarCurvature X t := by
  rw [planarCurvature_def, planarCurvature_def, planarSignedCurvature_mulVec_curve M hX,
    abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (pow_nonneg (curveSpeed_nonneg _ _) 3)
      (pow_nonneg (curveSpeed_nonneg _ _) 3))]

end LinearTransformLaws

/-! ### Section 3: Observations `(1)` and `(2)` (`(3.11)`–`(3.12)`) -/

section Observations

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hf.smul_const _).add (hg.smul_const _)

/-- Coefficient matrix $\begin{bmatrix} -2 & 4 \\ -4 & -2 \end{bmatrix}$ of the linear planar
system in Observation `(1)`, equation `(3.11)`. -/
def obs1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2, 4], ![-4, -2]]

/-- Definitional unfolding of `obs1Mat`. -/
theorem obs1Mat_def : obs1Mat = Matrix.of ![![-2, 4], ![-4, -2]] := rfl

@[simp] theorem obs1Mat_zero_zero : obs1Mat 0 0 = -2 := rfl
@[simp] theorem obs1Mat_zero_one : obs1Mat 0 1 = 4 := rfl
@[simp] theorem obs1Mat_one_zero : obs1Mat 1 0 = -4 := rfl
@[simp] theorem obs1Mat_one_one : obs1Mat 1 1 = -2 := rfl

/-- Analytic solution $X(t) = e^{-2t}(\cos 4t + \sin 4t,\, -\sin 4t + \cos 4t)$ to system
`(3.11)` with initial condition $X(0) = [1, 1]^T$. -/
noncomputable def obs1Sol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.exp (-2 * t) * (Real.cos (4 * t) + Real.sin (4 * t)),
      Real.exp (-2 * t) * (-Real.sin (4 * t) + Real.cos (4 * t))]

/-- Definitional unfolding of `obs1Sol`. -/
theorem obs1Sol_def (t : ℝ) :
    obs1Sol t = WithLp.toLp 2
      ![Real.exp (-2 * t) * (Real.cos (4 * t) + Real.sin (4 * t)),
        Real.exp (-2 * t) * (-Real.sin (4 * t) + Real.cos (4 * t))] := rfl

/-- `obs1Sol` solves the linear ODE system $\dot{X}(t) = \mathrm{obs1Mat}\, X(t)$ everywhere on
$\mathbb{R}$. -/
theorem hasDerivAt_obs1Sol (t : ℝ) :
    HasDerivAt obs1Sol (WithLp.toLp 2 (obs1Mat.mulVec (WithLp.ofLp (obs1Sol t)))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (4 * s)) (-4 * Real.sin (4 * t)) t := by
    simpa [mul_comm, mul_neg] using ((hasDerivAt_id t).const_mul (4 : ℝ)).cos
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (4 * s)) (4 * Real.cos (4 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (4 : ℝ)).sin
  have hx : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-2 * s) * (Real.cos (4 * s) + Real.sin (4 * s)))
      (-2 * (Real.exp (-2 * t) * (Real.cos (4 * t) + Real.sin (4 * t))) +
        4 * (Real.exp (-2 * t) * (-Real.sin (4 * t) + Real.cos (4 * t)))) t := by
    refine (hexp.mul (hcos.add hsin)).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  have hy : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-2 * s) * (-Real.sin (4 * s) + Real.cos (4 * s)))
      (-4 * (Real.exp (-2 * t) * (Real.cos (4 * t) + Real.sin (4 * t))) +
        -2 * (Real.exp (-2 * t) * (-Real.sin (4 * t) + Real.cos (4 * t)))) t := by
    refine (hexp.mul (hsin.neg.add hcos)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply]; ring
  have hvec : WithLp.toLp 2 (obs1Mat.mulVec (WithLp.ofLp (obs1Sol t))) =
      WithLp.toLp 2
        ![-2 * (Real.exp (-2 * t) * (Real.cos (4 * t) + Real.sin (4 * t))) +
            4 * (Real.exp (-2 * t) * (-Real.sin (4 * t) + Real.cos (4 * t))),
          -4 * (Real.exp (-2 * t) * (Real.cos (4 * t) + Real.sin (4 * t))) +
            -2 * (Real.exp (-2 * t) * (-Real.sin (4 * t) + Real.cos (4 * t)))] := by
    ext i
    fin_cases i <;>
      simp [obs1Sol_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hvec]
  exact hasDerivAt_toLp_fin2 hx hy

/-- Initial condition $X(0) = [1, 1]^T$ for `obs1Sol`. -/
@[simp]
theorem obs1Sol_zero : obs1Sol 0 = WithLp.toLp 2 ![1, 1] := by
  simp [obs1Sol_def]

/-- Value at $t = 1/2$:
$X(1/2) = [e^{-1}(\cos 2 + \sin 2),\, e^{-1}(-\sin 2 + \cos 2)]^T$. -/
theorem obs1Sol_half :
    obs1Sol (1 / 2) =
      WithLp.toLp 2
        ![Real.exp (-1) * (Real.cos 2 + Real.sin 2),
          Real.exp (-1) * (-Real.sin 2 + Real.cos 2)] := by
  simp only [obs1Sol_def]
  norm_num

/-- Any time-shifted trajectory $t \mapsto X(t + s)$ also solves system `(3.11)`. -/
theorem hasDerivAt_obs1Sol_add (s t : ℝ) :
    HasDerivAt (fun u ↦ obs1Sol (u + s))
      (WithLp.toLp 2 (obs1Mat.mulVec (WithLp.ofLp (obs1Sol (t + s))))) t := by
  have hshift : HasDerivAt (fun u : ℝ ↦ u + s) 1 t := (hasDerivAt_id' t).add_const s
  simpa [Function.comp_def] using (hasDerivAt_obs1Sol (t + s)).scomp t hshift

/-- Observation `(1)`: every differentiable solution $Y$ to system `(3.11)` with initial
condition $Y(0) = X(1/2)$ satisfies $Y(t) = X(t + 1/2)$ for all $t \in \mathbb{R}$; hence its
forward trajectory $Y([0, \infty))$ lies inside $X([0, \infty))$ and its full orbit coincides
with the range of $X$. -/
theorem obs1Sol_shifted {Y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ t, HasDerivAt Y (WithLp.toLp 2 (obs1Mat.mulVec (WithLp.ofLp (Y t)))) t)
    (hY0 : Y 0 = obs1Sol (1 / 2)) :
    (∀ t, Y t = obs1Sol (t + 1 / 2)) ∧
      Y '' Ici 0 ⊆ obs1Sol '' Ici 0 ∧ Set.range Y = Set.range obs1Sol := by
  let Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Y t - obs1Sol (t + 1 / 2)
  have hZ0 : Z 0 = 0 := by simp [Z, hY0]
  have hZ : ∀ t, HasDerivAt Z (WithLp.toLp 2 (obs1Mat.mulVec (WithLp.ofLp (Z t)))) t := by
    intro t
    have hsub := (hY t).sub (hasDerivAt_obs1Sol_add (1 / 2) t)
    convert hsub using 1
    ext i
    fin_cases i <;>
      simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_add] <;> ring
  have hinner_mat : ∀ t, ⟪Z t, WithLp.toLp 2 (obs1Mat.mulVec (WithLp.ofLp (Z t)))⟫_ℝ =
      -2 * ‖Z t‖ ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      obs1Mat_zero_zero, obs1Mat_zero_one, obs1Mat_one_zero, obs1Mat_one_one]
    ring
  have hg : ∀ t, HasDerivAt (fun s ↦ Real.exp (4 * s) * ‖Z s‖ ^ 2) 0 t := by
    intro t
    have hnormsq : HasDerivAt (fun s ↦ ‖Z s‖ ^ 2) (-4 * ‖Z t‖ ^ 2) t := by
      have h1 : HasDerivAt (fun s ↦ ⟪Z s, Z s⟫_ℝ)
          (2 * ⟪Z t, WithLp.toLp 2 (obs1Mat.mulVec (WithLp.ofLp (Z t)))⟫_ℝ) t := by
        convert (hZ t).inner ℝ (hZ t) using 1
        rw [real_inner_comm]
        ring
      simp_rw [real_inner_self_eq_norm_sq] at h1
      rw [hinner_mat t] at h1
      convert h1 using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (4 * s)) (4 * Real.exp (4 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (4 : ℝ)).exp
    convert hexp.mul hnormsq using 1
    ring
  have hconst : ∀ t, Real.exp (4 * t) * ‖Z t‖ ^ 2 = Real.exp (4 * 0) * ‖Z 0‖ ^ 2 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ (hg s).deriv) t 0
  have hYeq : ∀ t, Y t = obs1Sol (t + 1 / 2) := by
    intro t
    have ht := hconst t
    rw [hZ0, norm_zero, zero_pow two_ne_zero, mul_zero] at ht
    have hnsq : ‖Z t‖ ^ 2 = 0 := (mul_eq_zero.mp ht).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
  refine ⟨hYeq, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t + 1 / 2, mem_Ici.mpr (by linarith [mem_Ici.mp ht]), (hYeq t).symm⟩
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + 1 / 2, (hYeq t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t - 1 / 2, ?_⟩
      rw [hYeq (t - 1 / 2), sub_add_cancel]

/-- Analytic solution $X(t) = (x_0 + 3t^2,\, y_0 + t^3 - 3t)$ to the non-autonomous system
`(3.12)` with initial condition $X(0) = [x_0, y_0]^T$. -/
noncomputable def obs2Sol (x₀ y₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀ + 3 * t ^ 2, y₀ + t ^ 3 - 3 * t]

/-- Definitional unfolding of `obs2Sol`. -/
theorem obs2Sol_def (x₀ y₀ t : ℝ) :
    obs2Sol x₀ y₀ t = WithLp.toLp 2 ![x₀ + 3 * t ^ 2, y₀ + t ^ 3 - 3 * t] := rfl

/-- Initial condition $X(0) = [x_0, y_0]^T$ for `obs2Sol`. -/
@[simp]
theorem obs2Sol_zero (x₀ y₀ : ℝ) : obs2Sol x₀ y₀ 0 = WithLp.toLp 2 ![x₀, y₀] := by
  simp [obs2Sol_def]

/-- `obs2Sol x₀ y₀` solves the non-autonomous planar system
$\dot{X}(t) = [6t,\, 3t^2 - 3]^T$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_obs2Sol (x₀ y₀ t : ℝ) :
    HasDerivAt (obs2Sol x₀ y₀) (WithLp.toLp 2 ![6 * t, 3 * t ^ 2 - 3]) t := by
  have hx : HasDerivAt (fun s : ℝ ↦ x₀ + 3 * s ^ 2) (6 * t) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).const_add x₀).congr_deriv ?_
    ring
  have hy : HasDerivAt (fun s : ℝ ↦ y₀ + s ^ 3 - 3 * s) (3 * t ^ 2 - 3) t := by
    refine (((hasDerivAt_pow 3 t).const_add y₀).sub
      ((hasDerivAt_id' t).const_mul (3 : ℝ))).congr_deriv ?_
    ring
  exact hasDerivAt_toLp_fin2 hx hy

/-- Exact characterization of parameter collisions on `obs2Sol`:
`obs2Sol x₀ y₀ s = obs2Sol x₀ y₀ t` if and only if $s = t$ or $s = -t$ with $t^2 = 3$. -/
theorem obs2Sol_eq_iff (x₀ y₀ s t : ℝ) :
    obs2Sol x₀ y₀ s = obs2Sol x₀ y₀ t ↔ s = t ∨ (s = -t ∧ t ^ 2 = 3) := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [obs2Sol_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsq : s ^ 2 = t ^ 2 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq s t hsq with rfl | rfl
    · exact Or.inl rfl
    · have hcube : t * (t ^ 2 - 3) = 0 := by linarith
      rcases mul_eq_zero.mp hcube with rfl | ht2
      · exact Or.inl (by simp)
      · exact Or.inr ⟨rfl, sub_eq_zero.mp ht2⟩
  · rintro (rfl | ⟨rfl, ht2⟩)
    · rfl
    · ext i
      fin_cases i
      · simp [obs2Sol_def]
      · simp only [obs2Sol_def, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination -2 * t * ht2

/-- Self-intersection of `obs2Sol` at the distinct times $t = -\sqrt{3}$ and $t = \sqrt{3}$. -/
theorem obs2Sol_self_intersection (x₀ y₀ : ℝ) :
    obs2Sol x₀ y₀ (-Real.sqrt 3) = obs2Sol x₀ y₀ (Real.sqrt 3) :=
  (obs2Sol_eq_iff x₀ y₀ (-Real.sqrt 3) (Real.sqrt 3)).mpr
    (Or.inr ⟨rfl, Real.sq_sqrt (by norm_num)⟩)

/-- Restriction to $[0, \infty)$ eliminates the self-intersection loop of `obs2Sol`. -/
theorem obs2Sol_injOn_Ici (x₀ y₀ : ℝ) : Set.InjOn (obs2Sol x₀ y₀) (Ici 0) := by
  intro s hs t ht hst
  rcases (obs2Sol_eq_iff x₀ y₀ s t).mp hst with rfl | ⟨rfl, ht2⟩
  · rfl
  · have h0 : t = 0 := by linarith [mem_Ici.mp hs, mem_Ici.mp ht]
    subst h0
    norm_num at ht2

/-- More generally, `obs2Sol x₀ y₀` is injective on $(-\sqrt{3}, \infty)$ after the initial
self-intersection time $-\sqrt{3}$. -/
theorem obs2Sol_injOn_Ioi_neg_sqrt (x₀ y₀ : ℝ) :
    Set.InjOn (obs2Sol x₀ y₀) (Ioi (-Real.sqrt 3)) := by
  intro s hs t ht hst
  rcases (obs2Sol_eq_iff x₀ y₀ s t).mp hst with rfl | ⟨rfl, ht2⟩
  · rfl
  · have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hts : t = Real.sqrt 3 ∨ t = -Real.sqrt 3 := by
      have : t ^ 2 = (Real.sqrt 3) ^ 2 := by rw [ht2, Real.sq_sqrt (by norm_num)]
      exact eq_or_eq_neg_of_sq_eq_sq t (Real.sqrt 3) this
    rcases hts with rfl | rfl
    · exact absurd (mem_Ioi.mp hs) (lt_irrefl _)
    · linarith [mem_Ioi.mp ht]

end Observations

end Papers.arxiv_1904_08715
