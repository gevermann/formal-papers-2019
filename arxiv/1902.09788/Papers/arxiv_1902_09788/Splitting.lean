module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernest K. Ryu, Robert Hannah, Wotao Yin,
   "Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry", arXiv:1902.09788v4,
   https://arxiv.org/abs/1902.09788, DOI: https://doi.org/10.1007/s10107-021-01639-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ScaledRelativeGraph.Subdifferential
public import Papers.arxiv_1902_09788.SplittingCore

/-!
# Splitting Methods & Alternating Projections: Lower Bounds, Subdifferentials, & `ℓ²` Witnesses

Tight planar lower-bound constructions, composite subdifferential Douglas--Rachford theory,
alternating projections on closed convex sets, and infinite-dimensional `ℓ²` witnesses, proved
under standard Lean axioms:

- **Tight Planar Lower-Bound Construction and Zero-Partner Sub-Optimality**:
  planar complex-multiplication operator `A` attaining `reflSmCocoRate` on `ℳ_μ ∩ 𝒞_β`, strict
  sub-optimality of the zero partner `B = 0` (whose contraction factor is strictly smaller because
  `0 < z.im`), and a skew-symmetric maximally monotone partner `B` attaining the exact worst-case
  contraction factor.
- **Douglas--Rachford for Strongly Convex Smooth Subdifferentials**:
  `reflCvxRate`, tight Lipschitz rate on `∂ℱ_{μ, L}`, three-step `proximalOp` update for `f + g`,
  and exponential convergence of Douglas--Rachford for `f + g`.
- **Alternating Projections**:
  `altProjStep`, `altProjIter`, `(2 / 3)`-averagedness from
  `MonotoneOperator.classComp_averagedClass_half_ssubset_two_thirds`, fixed-point characterization
  `C ∩ D`, and weak convergence to `C ∩ D`.
- **Infinite-Dimensional Intended-Domain Non-Vacuity**:
  concrete witnesses on `lp (fun _ : ℕ ↦ ℝ) 2` jointly instantiating proximal point, monotone
  Douglas--Rachford (with multi-valued normal cone `convexNormalCone {0}`), subdifferential
  Douglas--Rachford, and alternating projections on two non-orthogonal closed hyperplanes with
  infinite-dimensional intersection.

## Main declarations

- `extremeOpComplex`, `appendixA5_extreme_operator_spec`,
  `appendixA5_erratum_zero_partner_strictly_faster`, `appendixA5_sharp_repaired_partner`
- `reflCvxRate`,
  `reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass`,
  `not_reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_of_lt`,
  `douglasRachfordStep_subdifferential_eq_proximalOp`,
  `existsUnique_fixedPoints_douglasRachfordStep_subdiff`
- `altProjStep`, `altProjIter`, `isAveraged_two_thirds_altProjStep`,
  `fixedPoints_altProjStep_eq_inter`, `exists_mem_inter_tendsto_toWeakSpace_altProjIter`
- `infinite_dim_l2_splitting_and_altProj_witness`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`):
- Section 4.3.3 (three-step proximal form, Fact 13, Fact 14, lines 3222–3383):
  `reflCvxRate`,
  `reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass`,
  `not_reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_of_lt`,
  `douglasRachfordStep_subdifferential_eq_proximalOp`,
  `existsUnique_fixedPoints_douglasRachfordStep_subdiff`.
- Section 4.5.1 (Equation (AP), Fact 15, lines 3809–3854):
  `altProjStep`, `altProjIter`, `isAveraged_two_thirds_altProjStep`,
  `fixedPoints_altProjStep_eq_inter`, `exists_mem_inter_tendsto_toWeakSpace_altProjIter`.
- Section 4.6 (tight 2D lower-bound construction and `B = 0` sub-optimality, lines 4514–4710):
  `extremeOpComplex`, `appendixA5_extreme_operator_spec`,
  `appendixA5_erratum_zero_partner_strictly_faster`, `appendixA5_sharp_repaired_partner`,
  `infinite_dim_l2_splitting_and_altProj_witness`.

## Formalization Notes

In Section 4.6 (`arXiv:1902.09788v4`, `main.tex`, lines 4702–4706), the paper states that taking
`B = 0` together with the extreme reverted operator `A` in
`stronglyMonotoneClass μ ∩ cocoerciveClass β` achieves the exact Douglas--Rachford contraction rate
`1 / 2 + 1 / 2 * reflSmCocoRate μ β α` of Fact 11. Because `0 < z.im` for all `0 < β`,
`0 < μ < 1 / β`, and `0 < α`, the step `douglasRachfordStep α A (ofFun 0)` has exact contraction
factor `‖(1 + z) / 2‖ < 1 / 2 + 1 / 2 * reflSmCocoRate μ β α`, so `B = 0` strictly underestimates
the worst-case rate. The sharp rate is attained by the skew-symmetric maximal monotone linear
partner `B = complexMulOp ((1 - w) / (α * (1 + w)))` where `w = starRingEnd ℂ z / ‖z‖`.
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal Real

universe u

/-! ### 4. Tight Planar Lower-Bound Construction and Zero-Partner Sub-Optimality -/

section AppendixA5

/-- Complex parameter `μ - i √((1 - μ β) μ / β)` whose planar multiplication operator realizes
`extremeReflComplex μ β α` under `reflectedResolvent · α`. -/
noncomputable def extremeOpComplex (μ β : ℝ) : ℂ :=
  (μ : ℂ) - ((Real.sqrt ((1 - μ * β) * μ / β) : ℝ) : ℂ) * Complex.I

/-- Definitional unfolding of `extremeOpComplex`. -/
theorem extremeOpComplex_def (μ β : ℝ) :
    extremeOpComplex μ β = (μ : ℂ) - ((Real.sqrt ((1 - μ * β) * μ / β) : ℝ) : ℂ) * Complex.I :=
  rfl

@[simp] theorem extremeOpComplex_re (μ β : ℝ) : (extremeOpComplex μ β).re = μ := by
  simp [extremeOpComplex_def]

@[simp] theorem extremeOpComplex_im (μ β : ℝ) :
    (extremeOpComplex μ β).im = -Real.sqrt ((1 - μ * β) * μ / β) := by
  simp [extremeOpComplex_def]

private lemma complexMulOp_resolvent {z : ℂ} (hz : 0 ≤ z.re) {α : ℝ} (hα : 0 < α) :
    IsMaximalMonotone (complexMulOp z) ∧
      ofFun (resolvent (complexMulOp z) α) = complexMulOp ((1 + (α : ℂ) * z)⁻¹) := by
  have hmax : IsMaximalMonotone (complexMulOp z) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
          else z.im * x.ofLp 0 + z.re * x.ofLp 1 := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
            if (0 : Fin 2) = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
            else z.im * x.ofLp 0 + z.re * x.ofLp 1
        simp only [↓reduceIte]
        exact (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
          (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
      · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
            if (1 : Fin 2) = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
            else z.im * x.ofLp 0 + z.re * x.ofLp 1
        simp only [Fin.one_eq_zero_iff]
        change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
            z.im * x.ofLp 0 + z.re * x.ofLp 1
        exact (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
          (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
    refine isMaximalMonotone_ofFun_of_continuous ?_ hcont
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    have h0 : ((WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
        else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
        (WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
        else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 0 =
        z.re * (x.ofLp 0 - y.ofLp 0) - z.im * (x.ofLp 1 - y.ofLp 1) := by
      simp; ring
    have h1 : ((WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
        else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
        (WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
        else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 1 =
        z.im * (x.ofLp 0 - y.ofLp 0) + z.re * (x.ofLp 1 - y.ofLp 1) := by
      simp; ring
    change 0 ≤ (x - y).ofLp 0 * _ + (x - y).ofLp 1 * _
    rw [h0, h1]
    have hsimp : (x - y).ofLp 0 * (z.re * (x.ofLp 0 - y.ofLp 0) - z.im * (x.ofLp 1 - y.ofLp 1)) +
        (x - y).ofLp 1 * (z.im * (x.ofLp 0 - y.ofLp 0) + z.re * (x.ofLp 1 - y.ofLp 1)) =
        z.re * ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by
      simp; ring
    rw [hsimp]
    exact mul_nonneg hz (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨hmax, ?_⟩
  have h1αz : 1 + (α : ℂ) * z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [mul_nonneg hα.le hz]
  let w : ℂ := (1 + (α : ℂ) * z)⁻¹
  have hw_eq : (1 + (α : ℂ) * z) * w = 1 := mul_inv_cancel₀ h1αz
  funext y; ext u
  simp only [mem_ofFun_iff, mem_complexMulOp_iff]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then w.re * y.ofLp 0 - w.im * y.ofLp 1
    else w.im * y.ofLp 0 + w.re * y.ofLp 1
  have hv_res : v = resolvent (complexMulOp z) α y := by
    rw [hmax.eq_resolvent_iff hα]
    refine ⟨WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then z.re * v.ofLp 0 - z.im * v.ofLp 1
      else z.im * v.ofLp 0 + z.re * v.ofLp 1, rfl, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    have hre_id : (1 + α * z.re) * w.re - (α * z.im) * w.im = 1 := by
      have := congrArg Complex.re hw_eq
      simpa [Complex.mul_re] using this
    have him_id : (1 + α * z.re) * w.im + (α * z.im) * w.re = 0 := by
      have := congrArg Complex.im hw_eq
      simpa [Complex.mul_im] using this
    have hv0 : v.ofLp 0 = w.re * y.ofLp 0 - w.im * y.ofLp 1 := rfl
    have hv1 : v.ofLp 1 = w.im * y.ofLp 0 + w.re * y.ofLp 1 := rfl
    fin_cases i
    · change v.ofLp 0 + α * (z.re * v.ofLp 0 - z.im * v.ofLp 1) = y.ofLp 0
      rw [hv0, hv1]
      linear_combination (y.ofLp 0) * hre_id - (y.ofLp 1) * him_id
    · change v.ofLp 1 + α * (z.im * v.ofLp 0 + z.re * v.ofLp 1) = y.ofLp 1
      rw [hv0, hv1]
      linear_combination (y.ofLp 0) * him_id + (y.ofLp 1) * hre_id
  rw [← hv_res]

private lemma complexMulOp_reflectedResolvent {z : ℂ} (hz : 0 ≤ z.re) {α : ℝ} (hα : 0 < α) :
    ofFun (reflectedResolvent (complexMulOp z) α) =
      complexMulOp ((1 - (α : ℂ) * z) / (1 + (α : ℂ) * z)) := by
  have ⟨_, hres⟩ := complexMulOp_resolvent hz hα
  have h1αz : 1 + (α : ℂ) * z ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith [mul_nonneg hα.le hz]
  let r : ℂ := (1 + (α : ℂ) * z)⁻¹
  let q : ℂ := (1 - (α : ℂ) * z) / (1 + (α : ℂ) * z)
  have hq : q = 2 * r - 1 := by
    dsimp only [q, r]; field_simp [h1αz]; ring
  have hres_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      resolvent (complexMulOp z) α x = WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then r.re * x.ofLp 0 - r.im * x.ofLp 1
        else r.im * x.ofLp 0 + r.re * x.ofLp 1 := fun x ↦ by
    have hx := congrFun hres x
    have hmem : resolvent (complexMulOp z) α x ∈ ofFun (resolvent (complexMulOp z) α) x := rfl
    rw [hx, mem_complexMulOp_iff] at hmem
    exact hmem
  funext x; ext u
  simp only [mem_ofFun_iff, reflectedResolvent_apply, mem_complexMulOp_iff, hres_apply x]
  have hrew : (2 : ℝ) • (WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then r.re * x.ofLp 0 - r.im * x.ofLp 1
      else r.im * x.ofLp 0 + r.re * x.ofLp 1) - x =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then q.re * x.ofLp 0 - q.im * x.ofLp 1
        else q.im * x.ofLp 0 + q.re * x.ofLp 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    have hq_re : q.re = 2 * r.re - 1 := by
      have := congrArg Complex.re hq; simpa using this
    have hq_im : q.im = 2 * r.im := by
      have := congrArg Complex.im hq; simpa using this
    fin_cases i <;> simp [hq_re, hq_im] <;> ring
  rw [hrew]

private lemma complexMulOp_douglasRachfordStep {zA zB : ℂ} (hzA : 0 ≤ zA.re) (hzB : 0 ≤ zB.re)
    {α : ℝ} (hα : 0 < α) :
    ofFun (douglasRachfordStep α (complexMulOp zA) (complexMulOp zB)) =
      complexMulOp ((1 + ((1 - (α : ℂ) * zA) / (1 + (α : ℂ) * zA)) *
        ((1 - (α : ℂ) * zB) / (1 + (α : ℂ) * zB))) / 2) := by
  have hRA := complexMulOp_reflectedResolvent hzA hα
  have hRB := complexMulOp_reflectedResolvent hzB hα
  let qA : ℂ := (1 - (α : ℂ) * zA) / (1 + (α : ℂ) * zA)
  let qB : ℂ := (1 - (α : ℂ) * zB) / (1 + (α : ℂ) * zB)
  have hRA_apply : ∀ x, reflectedResolvent (complexMulOp zA) α x =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then qA.re * x.ofLp 0 - qA.im * x.ofLp 1
        else qA.im * x.ofLp 0 + qA.re * x.ofLp 1 := fun x ↦ by
    have hmem : reflectedResolvent (complexMulOp zA) α x ∈
        ofFun (reflectedResolvent (complexMulOp zA) α) x := rfl
    rw [hRA, mem_complexMulOp_iff] at hmem
    exact hmem
  have hRB_apply : ∀ x, reflectedResolvent (complexMulOp zB) α x =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then qB.re * x.ofLp 0 - qB.im * x.ofLp 1
        else qB.im * x.ofLp 0 + qB.re * x.ofLp 1 := fun x ↦ by
    have hmem : reflectedResolvent (complexMulOp zB) α x ∈
        ofFun (reflectedResolvent (complexMulOp zB) α) x := rfl
    rw [hRB, mem_complexMulOp_iff] at hmem
    exact hmem
  funext x; ext u
  simp only [mem_ofFun_iff, douglasRachfordStep_apply, mem_complexMulOp_iff]
  have hrew : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • reflectedResolvent (complexMulOp zA) α
      (reflectedResolvent (complexMulOp zB) α x) =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then
          ((1 + qA * qB) / 2).re * x.ofLp 0 - ((1 + qA * qB) / 2).im * x.ofLp 1
        else
          ((1 + qA * qB) / 2).im * x.ofLp 0 + ((1 + qA * qB) / 2).re * x.ofLp 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    have hre : ((1 + qA * qB) / 2).re = (1 + (qA.re * qB.re - qA.im * qB.im)) / 2 := by
      simp [Complex.mul_re]
    have him : ((1 + qA * qB) / 2).im = (qA.re * qB.im + qA.im * qB.re) / 2 := by
      simp [Complex.mul_im]
    have hB0 : (reflectedResolvent (complexMulOp zB) α x).ofLp 0 =
        qB.re * x.ofLp 0 - qB.im * x.ofLp 1 := by rw [hRB_apply x]; rfl
    have hB1 : (reflectedResolvent (complexMulOp zB) α x).ofLp 1 =
        qB.im * x.ofLp 0 + qB.re * x.ofLp 1 := by rw [hRB_apply x]; rfl
    have hA0 : (reflectedResolvent (complexMulOp zA) α
          (reflectedResolvent (complexMulOp zB) α x)).ofLp 0 =
        qA.re * (qB.re * x.ofLp 0 - qB.im * x.ofLp 1) -
          qA.im * (qB.im * x.ofLp 0 + qB.re * x.ofLp 1) := by
      rw [hRA_apply, ← hB0, ← hB1]; rfl
    have hA1 : (reflectedResolvent (complexMulOp zA) α
          (reflectedResolvent (complexMulOp zB) α x)).ofLp 1 =
        qA.im * (qB.re * x.ofLp 0 - qB.im * x.ofLp 1) +
          qA.re * (qB.im * x.ofLp 0 + qB.re * x.ofLp 1) := by
      rw [hRA_apply, ← hB0, ← hB1]; rfl
    fin_cases i
    · change (1 / 2 : ℝ) * x.ofLp 0 + (1 / 2 : ℝ) * (reflectedResolvent (complexMulOp zA) α
          (reflectedResolvent (complexMulOp zB) α x)).ofLp 0 =
        ((1 + qA * qB) / 2).re * x.ofLp 0 - ((1 + qA * qB) / 2).im * x.ofLp 1
      rw [hA0, hre, him]; ring
    · change (1 / 2 : ℝ) * x.ofLp 1 + (1 / 2 : ℝ) * (reflectedResolvent (complexMulOp zA) α
          (reflectedResolvent (complexMulOp zB) α x)).ofLp 1 =
        ((1 + qA * qB) / 2).im * x.ofLp 0 + ((1 + qA * qB) / 2).re * x.ofLp 1
      rw [hA1, hre, him]; ring
  rw [hrew]

private lemma norm_complexMulOp_sub {z : ℂ} (x y : EuclideanSpace ℝ (Fin 2))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ complexMulOp z x) (hv : v ∈ complexMulOp z y) :
    ‖u - v‖ = ‖z‖ * ‖x - y‖ := by
  rw [mem_complexMulOp_iff] at hu hv
  subst hu; subst hv
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hx0 : ((WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
      else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
      else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 0 =
      z.re * (x.ofLp 0 - y.ofLp 0) - z.im * (x.ofLp 1 - y.ofLp 1) := by simp; ring
  have hx1 : ((WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
      else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
      else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 1 =
      z.im * (x.ofLp 0 - y.ofLp 0) + z.re * (x.ofLp 1 - y.ofLp 1) := by simp; ring
  change (_ : ℝ) ^ 2 + (_ : ℝ) ^ 2 = _
  rw [hx0, hx1]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  ring

private lemma complexMulOp_inner_sub {z : ℂ} (x y : EuclideanSpace ℝ (Fin 2))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ complexMulOp z x) (hv : v ∈ complexMulOp z y) :
    ⟪x - y, u - v⟫_ℝ = z.re * ‖x - y‖ ^ 2 := by
  rw [mem_complexMulOp_iff] at hu hv
  subst hu; subst hv
  rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  have hx0 : ((WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
      else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
      else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 0 =
      z.re * (x.ofLp 0 - y.ofLp 0) - z.im * (x.ofLp 1 - y.ofLp 1) := by simp; ring
  have hx1 : ((WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
      else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
      else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 1 =
      z.im * (x.ofLp 0 - y.ofLp 0) + z.re * (x.ofLp 1 - y.ofLp 1) := by simp; ring
  rw [show ((WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
      else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
      else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 0 =
      z.re * (x.ofLp 0 - y.ofLp 0) - z.im * (x.ofLp 1 - y.ofLp 1) from by simpa using hx0]
  rw [show ((WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
      else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
      else z.im * y.ofLp 0 + z.re * y.ofLp 1)).ofLp 1 =
      z.im * (x.ofLp 0 - y.ofLp 0) + z.re * (x.ofLp 1 - y.ofLp 1) from by simpa using hx1]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  ring

private lemma extremeReflComplex_eq_cayley {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hμβ : μ < 1 / β) (hα : 0 < α) :
    (1 - (α : ℂ) * extremeOpComplex μ β) / (1 + (α : ℂ) * extremeOpComplex μ β) =
      extremeReflComplex μ β α := by
  have h1μβ : 0 ≤ (1 - μ * β) * μ / β := by
    have : μ * β < 1 := (lt_div_iff₀ hβ).mp hμβ
    positivity
  set s : ℝ := Real.sqrt ((1 - μ * β) * μ / β)
  have hs_sq : s ^ 2 = (1 - μ * β) * μ / β := Real.sq_sqrt h1μβ
  have hden_re : (1 + α * μ) ^ 2 + α ^ 2 * s ^ 2 = 1 + 2 * α * μ + α ^ 2 * μ / β := by
    rw [hs_sq]; field_simp [hβ.ne']; ring
  have hden_ne : (1 + (α : ℂ) * extremeOpComplex μ β) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith [mul_pos hα hμ]
  have hden_real_ne : 1 + 2 * α * μ + α ^ 2 * μ / β ≠ 0 := by positivity
  rw [div_eq_iff hden_ne]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, extremeOpComplex_re,
      extremeOpComplex_im, extremeReflComplex_re, extremeReflComplex_im]
    have hmul2 : (1 - α * μ) * ((1 + α * μ) ^ 2 + α ^ 2 * s ^ 2) =
        (1 - α ^ 2 * μ / β) * (1 + α * μ) + 2 * α ^ 2 * s ^ 2 := by
      have hid : (1 - α * μ) * (1 + 2 * α * μ + α ^ 2 * μ / β) =
          (1 - α ^ 2 * μ / β) * (1 + α * μ) + 2 * α ^ 2 * ((1 - μ * β) * μ / β) := by
        field_simp [hβ.ne']; ring
      rw [hden_re, hs_sq]; exact hid
    rw [hden_re] at hmul2
    have hdiv := (eq_div_iff hden_real_ne).mpr hmul2
    dsimp only [s] at hdiv
    have him1 : (1 + (α : ℂ) * extremeOpComplex μ β).im =
        -(α * Real.sqrt ((1 - μ * β) * μ / β)) := by
      simp
    rw [him1]
    calc 1 - α * μ
        = ((1 - α ^ 2 * μ / β) * (1 + α * μ) + 2 * α ^ 2 * Real.sqrt ((1 - μ * β) * μ / β) ^ 2) /
            (1 + 2 * α * μ + α ^ 2 * μ / β) := hdiv
      _ = (1 - α ^ 2 * μ / β) / (1 + 2 * α * μ + α ^ 2 * μ / β) * (1 + α * μ) -
            2 * α * Real.sqrt ((1 - μ * β) * μ / β) / (1 + 2 * α * μ + α ^ 2 * μ / β) *
              -(α * Real.sqrt ((1 - μ * β) * μ / β)) := by
            rw [sq]; ring
  · simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, extremeOpComplex_re,
      extremeOpComplex_im, extremeReflComplex_re, extremeReflComplex_im]
    have hmul2 : α * s * ((1 + α * μ) ^ 2 + α ^ 2 * s ^ 2) =
        -(1 - α ^ 2 * μ / β) * (α * s) + 2 * α * s * (1 + α * μ) := by
      have hid : α * s * (1 + 2 * α * μ + α ^ 2 * μ / β) =
          -(1 - α ^ 2 * μ / β) * (α * s) + 2 * α * s * (1 + α * μ) := by
        field_simp [hβ.ne']; ring
      rw [hden_re]; exact hid
    rw [hden_re] at hmul2
    have hdiv := (eq_div_iff hden_real_ne).mpr hmul2
    dsimp only [s] at hdiv
    have hre1 : (1 + (α : ℂ) * extremeOpComplex μ β).re = 1 + α * μ := by simp
    rw [hre1]
    calc -(α * -Real.sqrt ((1 - μ * β) * μ / β))
        = α * Real.sqrt ((1 - μ * β) * μ / β) := by ring
      _ = (-(1 - α ^ 2 * μ / β) * (α * Real.sqrt ((1 - μ * β) * μ / β)) +
            2 * α * Real.sqrt ((1 - μ * β) * μ / β) * (1 + α * μ)) /
            (1 + 2 * α * μ + α ^ 2 * μ / β) := hdiv
      _ = (1 - α ^ 2 * μ / β) / (1 + 2 * α * μ + α ^ 2 * μ / β) *
              (0 + α * -Real.sqrt ((1 - μ * β) * μ / β)) +
            2 * α * Real.sqrt ((1 - μ * β) * μ / β) / (1 + 2 * α * μ + α ^ 2 * μ / β) *
              (1 + α * μ) := by ring

/-- For `0 < β`, `0 < μ < 1 / β`, and `0 < α`, `A = complexMulOp (extremeOpComplex μ β)` and
`z = extremeReflComplex μ β α` satisfy:
1) `extremeOpComplex μ β = (2 / (1 + z) - 1) / α`,
2) `A` is maximally monotone, `μ`-strongly monotone, and `β`-cocoercive,
3) `ofFun (resolvent A α) = complexMulOp ((1 + z) / 2)` and
   `ofFun (reflectedResolvent A α) = complexMulOp z`, and
4) `‖z‖ = reflSmCocoRate μ β α`. -/
theorem appendixA5_extreme_operator_spec {μ β α : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : 0 < α) :
    let z := extremeReflComplex μ β α
    let A := complexMulOp (extremeOpComplex μ β)
    extremeOpComplex μ β = ((2 / (1 + z) - 1) / (α : ℂ)) ∧
      IsMaximalMonotone A ∧
      IsSetStronglyMonotone μ A ∧
      IsSetCocoercive β A ∧
      ofFun (resolvent A α) = complexMulOp ((1 + z) / 2) ∧
      ofFun (reflectedResolvent A α) = complexMulOp z ∧
      ‖z‖ = reflSmCocoRate μ β α := by
  intro z A
  have hcay := extremeReflComplex_eq_cayley hβ hμ hμβ hα
  have h1αA : 1 + (α : ℂ) * extremeOpComplex μ β ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith [mul_pos hα hμ]
  have hz1 : 1 + z ≠ 0 := by
    dsimp only [z]; rw [← hcay]
    have hsum : 1 + (1 - (α : ℂ) * extremeOpComplex μ β) /
        (1 + (α : ℂ) * extremeOpComplex μ β) =
        2 / (1 + (α : ℂ) * extremeOpComplex μ β) := by
      field_simp [h1αA]; ring
    rw [hsum]
    exact div_ne_zero two_ne_zero h1αA
  have hrev_complex : extremeOpComplex μ β = (2 / (1 + z) - 1) / (α : ℂ) := by
    dsimp only [z] at hz1 ⊢
    rw [← hcay]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have h1z : 1 + (1 - (α : ℂ) * extremeOpComplex μ β) /
        (1 + (α : ℂ) * extremeOpComplex μ β) =
        2 / (1 + (α : ℂ) * extremeOpComplex μ β) := by
      field_simp [h1αA]; ring
    rw [h1z]
    field_simp [h1αA, hαc]
    ring
  have hres_inv : (1 + (α : ℂ) * extremeOpComplex μ β)⁻¹ = (1 + z) / 2 := by
    dsimp only [z]
    rw [← hcay]
    field_simp [h1αA]
    ring
  have hmax_res := complexMulOp_resolvent (z := extremeOpComplex μ β) (by simp [hμ.le]) hα
  have hrefl := complexMulOp_reflectedResolvent (z := extremeOpComplex μ β) (by simp [hμ.le]) hα
  have hsm : IsSetStronglyMonotone μ A := fun x y u v hu hv ↦ by
    rw [complexMulOp_inner_sub x y hu hv, extremeOpComplex_re]
  have hcoc : IsSetCocoercive β A := fun x y u v hu hv ↦ by
    have h1μβ : 0 ≤ (1 - μ * β) * μ / β := by
      have : μ * β < 1 := (lt_div_iff₀ hβ).mp hμβ
      positivity
    have hnsq : ‖extremeOpComplex μ β‖ ^ 2 = μ / β := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, extremeOpComplex_re,
        extremeOpComplex_im]
      calc μ * μ + (-Real.sqrt ((1 - μ * β) * μ / β)) * (-Real.sqrt ((1 - μ * β) * μ / β))
          = μ ^ 2 + Real.sqrt ((1 - μ * β) * μ / β) ^ 2 := by ring
        _ = μ ^ 2 + (1 - μ * β) * μ / β := by rw [Real.sq_sqrt h1μβ]
        _ = μ / β := by field_simp [hβ.ne']; ring
    rw [complexMulOp_inner_sub x y hu hv, norm_complexMulOp_sub x y hu hv, mul_pow, hnsq,
      extremeOpComplex_re]
    field_simp [hβ.ne']
    exact le_rfl
  refine ⟨hrev_complex, hmax_res.1, hsm, hcoc, ?_, ?_, norm_extremeReflComplex hβ hμ hμβ hα⟩
  · simpa only [hres_inv] using hmax_res.2
  · simpa only [hcay] using hrefl

/-- Strict sub-optimality of the zero partner `B₀ = ofFun 0` paired with
`A = complexMulOp (extremeOpComplex μ β)`: for all `0 < β`, `0 < μ < 1 / β`, and `0 < α`,
`ofFun (douglasRachfordStep α A B₀) = complexMulOp ((1 + z) / 2)` where
`z = extremeReflComplex μ β α`, `‖(1 + z) / 2‖ < 1 / 2 + 1 / 2 * reflSmCocoRate μ β α`, and every
iterate trajectory satisfies `‖douglasRachfordIter α A B₀ z₀ k - 0‖ =
‖(1 + z) / 2‖ ^ k * ‖z₀ - 0‖`. -/
theorem appendixA5_erratum_zero_partner_strictly_faster {μ β α : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : 0 < α) :
    let z := extremeReflComplex μ β α
    let A := complexMulOp (extremeOpComplex μ β)
    let B₀ := ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    ofFun (douglasRachfordStep α A B₀) = complexMulOp ((1 + z) / 2) ∧
      ‖(1 + z) / 2‖ < 1 / 2 + 1 / 2 * reflSmCocoRate μ β α ∧
      ∀ (z₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        ‖douglasRachfordIter α A B₀ z₀ k - 0‖ = ‖(1 + z) / 2‖ ^ k * ‖z₀ - 0‖ := by
  intro z A B₀
  have hB₀_eq : B₀ = complexMulOp 0 := by
    funext x; ext u
    simp only [B₀, mem_ofFun_iff, Pi.zero_apply, mem_complexMulOp_iff]
    constructor <;> intro h
    · rw [h]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    · rw [h]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  have hDR : ofFun (douglasRachfordStep α A B₀) = complexMulOp ((1 + z) / 2) := by
    rw [hB₀_eq]
    have hraw := complexMulOp_douglasRachfordStep (zA := extremeOpComplex μ β) (zB := 0)
      (by simp [hμ.le]) le_rfl hα
    rw [extremeReflComplex_eq_cayley hβ hμ hμβ hα] at hraw
    simpa using hraw
  have hlt : ‖(1 + z) / 2‖ < 1 / 2 + 1 / 2 * reflSmCocoRate μ β α := by
    have hz_norm : ‖z‖ = reflSmCocoRate μ β α := norm_extremeReflComplex hβ hμ hμβ hα
    have him_pos : 0 < z.im := extremeReflComplex_im_pos hβ hμ hμβ hα
    have hre_lt_norm : z.re < ‖z‖ := by
      refine lt_of_le_of_lt (le_abs_self z.re) ?_
      have hsq : |z.re| ^ 2 < ‖z‖ ^ 2 := by
        rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linarith [sq_pos_of_pos him_pos]
      exact (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    have hsq_lt : ‖(1 + z) / 2‖ ^ 2 < (1 / 2 + 1 / 2 * reflSmCocoRate μ β α) ^ 2 := by
      rw [norm_div, Complex.norm_ofNat, div_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      have hz_sq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
        simpa [Complex.normSq_apply] using Complex.normSq_eq_norm_sq z
      rw [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      have hexp : (1 + z.re) * (1 + z.re) + z.im * z.im = 1 + 2 * z.re + ‖z‖ ^ 2 := by
        linarith [hz_sq]
      rw [hexp, hz_norm]
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity [reflSmCocoRate_pos hβ hμ hμβ hα])).mp hsq_lt
  refine ⟨hDR, hlt, fun z₀ k ↦ ?_⟩
  rw [sub_zero, sub_zero, douglasRachfordIter_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hstep : douglasRachfordStep α A B₀ ((douglasRachfordStep α A B₀)^[k] z₀) ∈
        complexMulOp ((1 + z) / 2) ((douglasRachfordStep α A B₀)^[k] z₀) := by
      rw [← hDR]; rfl
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ complexMulOp ((1 + z) / 2) 0 := by
      rw [mem_complexMulOp_iff]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    have hn := norm_complexMulOp_sub ((douglasRachfordStep α A B₀)^[k] z₀) 0 hstep h0
    rw [sub_zero, sub_zero] at hn
    rw [hn, ih]
    ring

/-- Sharp skew-symmetric partner attaining the worst-case Douglas--Rachford contraction factor:
for `0 < β`, `0 < μ < 1 / β`, and `0 < α`, setting `z = extremeReflComplex μ β α`,
`w = starRingEnd ℂ z / ‖z‖`, and `zB = (1 - w) / (α * (1 + w))` yields a skew-symmetric
(`zB.re = 0`) maximally monotone planar operator `B = complexMulOp zB` whose reflected resolvent is
`complexMulOp w`, attaining exact contraction factor `1 / 2 + 1 / 2 * reflSmCocoRate μ β α` at
every iteration. -/
theorem appendixA5_sharp_repaired_partner {μ β α : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : 0 < α) :
    let z := extremeReflComplex μ β α
    let A := complexMulOp (extremeOpComplex μ β)
    let w : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
    let zB : ℂ := (1 - w) / ((α : ℂ) * (1 + w))
    let B := complexMulOp zB
    zB.re = 0 ∧
      IsMaximalMonotone B ∧
      ofFun (reflectedResolvent B α) = complexMulOp w ∧
      ofFun (douglasRachfordStep α A B) =
        complexMulOp (((1 / 2 + 1 / 2 * reflSmCocoRate μ β α : ℝ) : ℂ)) ∧
      ∀ (z₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        ‖douglasRachfordIter α A B z₀ k - 0‖ =
          (1 / 2 + 1 / 2 * reflSmCocoRate μ β α) ^ k * ‖z₀ - 0‖ := by
  intro z A w zB B
  have hz_pos : 0 < ‖z‖ := by
    rw [norm_extremeReflComplex hβ hμ hμβ hα]
    exact reflSmCocoRate_pos hβ hμ hμβ hα
  have him_pos : 0 < z.im := extremeReflComplex_im_pos hβ hμ hμβ hα
  have hw_im : w.im ≠ 0 := by
    dsimp only [w]
    rw [Complex.div_ofReal_im, Complex.conj_im, neg_div]
    exact neg_ne_zero.mpr (div_ne_zero him_pos.ne' hz_pos.ne')
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
      div_self hz_pos.ne']
  have hw_nsq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow]
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    rw [Complex.add_im, Complex.one_im, zero_add] at him
    exact hw_im him
  have hzB_re : zB.re = 0 := by
    dsimp only [zB]
    have hrew : (1 - w) / ((α : ℂ) * (1 + w)) =
        ((1 - w) * starRingEnd ℂ (1 + w)) / ((α * Complex.normSq (1 + w) : ℝ) : ℂ) := by
      have hdiv : (1 + w)⁻¹ = starRingEnd ℂ (1 + w) / (Complex.normSq (1 + w) : ℂ) := by
        rw [Complex.inv_def, div_eq_mul_inv, Complex.ofReal_inv]
      calc (1 - w) / ((α : ℂ) * (1 + w)) = (1 - w) * (1 + w)⁻¹ / (α : ℂ) := by
            rw [div_mul_eq_div_mul_one_div]; ring
        _ = (1 - w) * (starRingEnd ℂ (1 + w) / (Complex.normSq (1 + w) : ℂ)) / (α : ℂ) := by
            rw [hdiv]
        _ = ((1 - w) * starRingEnd ℂ (1 + w)) / ((α * Complex.normSq (1 + w) : ℝ) : ℂ) := by
            push_cast; ring
    rw [hrew, Complex.div_ofReal_re]
    have hnum_re : ((1 - w) * starRingEnd ℂ (1 + w)).re = 0 := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        zero_sub, Complex.conj_re, Complex.add_re, Complex.conj_im, Complex.add_im]
      have hsq : w.re * w.re + w.im * w.im = 1 := by
        simpa [Complex.normSq_apply] using hw_nsq
      linarith
    rw [hnum_re, zero_div]
  have hmaxB := (complexMulOp_resolvent hzB_re.ge hα).1
  have hcayB : (1 - (α : ℂ) * zB) / (1 + (α : ℂ) * zB) = w := by
    have hαzB : (α : ℂ) * zB = (1 - w) / (1 + w) := by
      dsimp only [zB]
      field_simp [Complex.ofReal_ne_zero.mpr hα.ne', h1w]
    have hden : 1 + (α : ℂ) * zB ≠ 0 := by
      rw [hαzB]
      have : 1 + (1 - w) / (1 + w) = 2 / (1 + w) := by field_simp [h1w]; ring
      rw [this]
      exact div_ne_zero two_ne_zero h1w
    rw [hαzB]
    field_simp [h1w]
    ring
  have hRB : ofFun (reflectedResolvent B α) = complexMulOp w := by
    simpa only [hcayB] using complexMulOp_reflectedResolvent hzB_re.ge hα
  have hzw : z * w = (reflSmCocoRate μ β α : ℂ) := by
    dsimp only [w]
    have hconj : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
    rw [mul_div_assoc', hconj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
    have hz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    rw [mul_div_cancel_right₀ _ hz_c, norm_extremeReflComplex hβ hμ hμβ hα]
  have hDR : ofFun (douglasRachfordStep α A B) =
      complexMulOp (((1 / 2 + 1 / 2 * reflSmCocoRate μ β α : ℝ) : ℂ)) := by
    have hraw := complexMulOp_douglasRachfordStep (zA := extremeOpComplex μ β) (zB := zB)
      (by simp [hμ.le]) hzB_re.ge hα
    rw [extremeReflComplex_eq_cayley hβ hμ hμβ hα, hcayB, hzw] at hraw
    convert hraw using 2
    push_cast; ring
  refine ⟨hzB_re, hmaxB, hRB, hDR, fun z₀ k ↦ ?_⟩
  rw [sub_zero, sub_zero, douglasRachfordIter_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hstep : douglasRachfordStep α A B ((douglasRachfordStep α A B)^[k] z₀) ∈
        complexMulOp (((1 / 2 + 1 / 2 * reflSmCocoRate μ β α : ℝ) : ℂ))
          ((douglasRachfordStep α A B)^[k] z₀) := by
      rw [← hDR]; rfl
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        complexMulOp (((1 / 2 + 1 / 2 * reflSmCocoRate μ β α : ℝ) : ℂ)) 0 := by
      rw [mem_complexMulOp_iff]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    have hn := norm_complexMulOp_sub ((douglasRachfordStep α A B)^[k] z₀) 0 hstep h0
    rw [sub_zero, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [reflSmCocoRate_pos hβ hμ hμβ hα])] at hn
    rw [hn, ih]
    ring

end AppendixA5

/-! ### 5. Reflected Resolvent Bound on `∂ℱ_{μ, L}` and Three-Step Proximal Update -/

section ReflCvx

/-- Tight Lipschitz constant of the reflected resolvent on `stronglyConvexSmoothSubdiffClass μ L`:
`reflCvxRate μ L α = max |(1 - α μ) / (1 + α μ)| |(1 - α L) / (1 + α L)|`. -/
noncomputable def reflCvxRate (μ L α : ℝ) : ℝ :=
  max |(1 - α * μ) / (1 + α * μ)| |(1 - α * L) / (1 + α * L)|

/-- Definitional unfolding of `reflCvxRate`. -/
theorem reflCvxRate_def (μ L α : ℝ) :
    reflCvxRate μ L α = max |(1 - α * μ) / (1 + α * μ)| |(1 - α * L) / (1 + α * L)| := rfl

/-- Nonnegativity of `reflCvxRate μ L α`. -/
theorem reflCvxRate_nonneg (μ L α : ℝ) : 0 ≤ reflCvxRate μ L α :=
  le_max_of_le_left (abs_nonneg _)

/-- Strict contraction `reflCvxRate μ L α < 1` for `0 < μ`, `μ < L`, `0 < α`. -/
theorem reflCvxRate_lt_one {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) :
    reflCvxRate μ L α < 1 := by
  have h1 : |(1 - α * μ) / (1 + α * μ)| < 1 := by
    have hden : 0 < 1 + α * μ := by positivity
    rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
    constructor <;> linarith [mul_pos hα hμ]
  have h2 : |(1 - α * L) / (1 + α * L)| < 1 := by
    have hL : 0 < L := hμ.trans hμL
    have hden : 0 < 1 + α * L := by positivity
    rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
    constructor <;> linarith [mul_pos hα hL]
  exact max_lt h1 h2

private lemma cayley_subdiff_closedBall_iff {μ L α : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    (hα : 0 < α) {w : ℂ} (hw : w ≠ -1) :
    ((1 - w) / (w + 1)) / (α : ℂ) ∈
        Metric.closedBall (((μ + L) / 2 : ℝ) : ℂ) ((L - μ) / 2) ↔
      w ∈ Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) : ℂ))
        ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) := by
  have h1αμ : 0 < 1 + α * μ := by positivity
  have hL : 0 ≤ L := hμ.trans hμL
  have h1αL : 0 < 1 + α * L := by positivity
  have hle_inv : (1 + α * L)⁻¹ ≤ (1 + α * μ)⁻¹ :=
    inv_anti₀ h1αμ (by linarith [mul_le_mul_of_nonneg_left hμL hα.le])
  have hw1 : w + 1 ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
  rw [Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hμL) zero_le_two),
    ← Complex.normSq_eq_norm_sq]
  rw [Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr hle_inv),
    ← Complex.normSq_eq_norm_sq]
  have h1_calc :
      Complex.normSq (((1 - w) / (w + 1)) / (α : ℂ) - (((μ + L) / 2 : ℝ) : ℂ)) -
        ((L - μ) / 2) ^ 2 =
      (((1 + α * μ) * (1 + α * L)) / (α ^ 2 * Complex.normSq (w + 1))) *
        (Complex.normSq (w - ((((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) : ℂ))) -
          ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) ^ 2) := by
    have hrew : ((1 - w) / (w + 1)) / (α : ℂ) - (((μ + L) / 2 : ℝ) : ℂ) =
        ((1 - w - ((α * (μ + L) / 2 : ℝ) : ℂ) * (w + 1)) / ((α : ℂ) * (w + 1))) := by
      field_simp [Complex.ofReal_ne_zero.mpr hα.ne', hw1]; push_cast; ring
    rw [hrew, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    set nsq : ℝ := (w.re + 1) * (w.re + 1) + w.im * w.im
    have hnsq_ne : nsq ≠ 0 := by
      have : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.mpr hw1
      simpa [nsq, Complex.normSq_apply] using this.ne'
    have h1αμL : 1 + α * μ ≠ 0 := h1αμ.ne'
    have h1αLL : 1 + α * L ≠ 0 := h1αL.ne'
    have hnum_id :
        ((1 - w.re - α * (μ + L) / 2 * (w.re + 1)) * (1 - w.re - α * (μ + L) / 2 * (w.re + 1)) +
          (0 - w.im - α * (μ + L) / 2 * w.im) * (0 - w.im - α * (μ + L) / 2 * w.im)) -
          α ^ 2 * nsq * ((L - μ) / 2) ^ 2 =
        ((1 + α * μ) * (1 + α * L)) *
          (((w.re - ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1)) *
              (w.re - ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1)) +
            w.im * w.im) - ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) ^ 2) := by
      dsimp [nsq]
      field_simp [h1αμL, h1αLL]
      ring
    calc ((1 - w.re - α * (μ + L) / 2 * (w.re + 1)) *
              (1 - w.re - α * (μ + L) / 2 * (w.re + 1)) +
            (0 - w.im - α * (μ + L) / 2 * w.im) * (0 - w.im - α * (μ + L) / 2 * w.im)) /
          (α * α * nsq) - ((L - μ) / 2) ^ 2
        = (((1 - w.re - α * (μ + L) / 2 * (w.re + 1)) *
              (1 - w.re - α * (μ + L) / 2 * (w.re + 1)) +
            (0 - w.im - α * (μ + L) / 2 * w.im) * (0 - w.im - α * (μ + L) / 2 * w.im)) -
            α ^ 2 * nsq * ((L - μ) / 2) ^ 2) / (α ^ 2 * nsq) := by
          field_simp [hα.ne', hnsq_ne]
      _ = (((1 + α * μ) * (1 + α * L)) *
            (((w.re - ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1)) *
                (w.re - ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1)) +
              w.im * w.im) - ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) ^ 2)) / (α ^ 2 * nsq) := by
          rw [hnum_id]
      _ = ((1 + α * μ) * (1 + α * L)) / (α ^ 2 * nsq) *
            ((w.re - ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1)) *
                (w.re - ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1)) +
              w.im * w.im - ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) ^ 2) := by
          ring
  have hpos_fac : 0 < ((1 + α * μ) * (1 + α * L)) / (α ^ 2 * Complex.normSq (w + 1)) :=
    div_pos (mul_pos h1αμ h1αL) (mul_pos (sq_pos_of_pos hα) (Complex.normSq_pos.mpr hw1))
  constructor <;> intro h
  · have hle : Complex.normSq (w - ((((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) : ℂ))) -
        ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) ^ 2 ≤ 0 := by
      have := sub_nonpos.mpr h
      rw [h1_calc] at this
      exact nonpos_of_mul_nonpos_right this hpos_fac
    linarith
  · have hle := mul_nonpos_of_nonneg_of_nonpos hpos_fac.le (sub_nonpos.mpr h)
    rw [← h1_calc] at hle
    linarith

private lemma classSRG_reflectedResolvent_subdiff {μ L α : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    (hα : 0 < α) :
    classSRG (reflectedResolventClass.{u} α (stronglyConvexSmoothSubdiffClass.{u} μ L)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) : ℂ))
          ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) := by
  have h1αμ : 0 < 1 + α * μ := by positivity
  have hL : 0 ≤ L := hμ.trans hμL
  have h1αL : 0 < 1 + α * L := by positivity
  have hsrgr : classSRG (reflectedResolventClass.{u} α
      (stronglyConvexSmoothSubdiffClass.{u} μ L)) =
      OnePoint.addComplexSet (-1) (OnePoint.smulRealSet 2
        (OnePoint.invSet (OnePoint.addComplexSet 1 (OnePoint.smulRealSet α
          (classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L)))))) := by
    rw [reflectedResolventClass_def, classSRG_classShiftId, classSRG_classSmul two_ne_zero,
      classSRG_classResolvent hα.ne', Complex.ofReal_neg, Complex.ofReal_one]
  rw [hsrgr, classSRG_stronglyConvexSmoothSubdiffClass hμ hμL]
  ext ζ; induction ζ using OnePoint.rec with
  | infty =>
    simp only [OnePoint.mem_addComplexSet_iff, OnePoint.mem_smulRealSet_iff,
      OnePoint.mem_invSet_iff, Set.mem_image, OnePoint.coe_ne_infty, and_false, exists_false,
      iff_false]
    rintro ⟨y, ⟨z, hz, hzy⟩, hy⟩
    induction z using OnePoint.rec with
    | coe c =>
      rw [OnePoint.extSmulReal_coe] at hzy
      rw [← hzy, OnePoint.extAddComplex_coe] at hy
      exact OnePoint.coe_ne_infty _ hy
    | infty =>
      rw [OnePoint.extInv_infty] at hz
      obtain ⟨u, ⟨v, hv, huv⟩, hu⟩ := hz
      obtain ⟨v', hv', rfl⟩ := hv
      rw [← huv, OnePoint.extSmulReal_coe, OnePoint.extAddComplex_coe, OnePoint.coe_eq_coe] at hu
      have hre := congrArg Complex.re hu
      rw [Metric.mem_closedBall, dist_eq_norm,
        ← sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hμL) zero_le_two),
        ← Complex.normSq_eq_norm_sq] at hv'
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero] at hv'
      have hv_re : μ ≤ v'.re := by
        have hdiff : (v'.re - (μ + L) / 2) ^ 2 ≤ ((L - μ) / 2) ^ 2 := by
          nlinarith [sq_nonneg v'.im]
        have habs : |v'.re - (μ + L) / 2| ≤ (L - μ) / 2 :=
          (sq_le_sq₀ (abs_nonneg _) (by linarith)).mp (by rwa [sq_abs])
        linarith [(abs_le.mp habs).1]
      simp only [Complex.add_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
      linarith [mul_nonneg hα.le (le_trans hμ hv_re)]
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff, OnePoint.coe_mem_smulRealSet_iff two_ne_zero,
      OnePoint.mem_invSet_iff]
    have hval : ((2⁻¹ : ℝ) • (w - (-1 : ℂ))) = (w + 1) / 2 := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hval]
    have hcoe_iff : ((w : ℂ) : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall
          ((((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) : ℂ))
          ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) ↔
        w ∈ Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) : ℂ))
          ((1 + α * μ)⁻¹ - (1 + α * L)⁻¹) := by
      simp
    rw [hcoe_iff]
    rcases eq_or_ne w (-1) with rfl | hw
    · simp only [neg_add_cancel, zero_div, OnePoint.extInv_zero, OnePoint.mem_addComplexSet_iff,
        OnePoint.mem_smulRealSet_iff, Set.mem_image]
      refine ⟨fun ⟨_, ⟨_, ⟨z, _, rfl⟩, h1⟩, h2⟩ ↦ by
          rw [OnePoint.extSmulReal_coe] at h1
          rw [← h1, OnePoint.extAddComplex_coe] at h2
          exact False.elim (OnePoint.coe_ne_infty _ h2),
        fun h ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at h
          have hsub : (-1 : ℂ) - (((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) : ℂ) =
              (((-((1 + α * μ)⁻¹ + (1 + α * L)⁻¹) : ℝ) : ℂ)) := by push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_neg (by linarith [inv_pos.mpr h1αμ, inv_pos.mpr h1αL])] at h
          linarith [inv_pos.mpr h1αL]⟩
    · have hne0 : (w + 1) / 2 ≠ 0 :=
        div_ne_zero (fun h ↦ hw (eq_neg_of_add_eq_zero_left h)) two_ne_zero
      rw [OnePoint.extInv_coe_of_ne_zero hne0, OnePoint.coe_mem_addComplexSet_iff,
        OnePoint.coe_mem_smulRealSet_iff hα.ne']
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right]
      have hw1 : w + 1 ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
      have hq_eq : (α⁻¹ : ℝ) • (((w + 1) / 2)⁻¹ - ((1 : ℝ) : ℂ)) =
          ((1 - w) / (w + 1)) / (α : ℂ) := by
        rw [Complex.real_smul, inv_div]; push_cast
        field_simp [hw1, Complex.ofReal_ne_zero.mpr hα.ne']; ring
      rw [Complex.ofReal_one] at hq_eq
      rw [hq_eq]
      exact cayley_subdiff_closedBall_iff hμ hμL hα hw

/-- For `0 < μ`, `μ < L`, and `0 < α`,
`reflectedResolventClass α (stronglyConvexSmoothSubdiffClass μ L)` is contained in
`lipschitzClass (reflCvxRate μ L α)`. -/
theorem reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass
    {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) :
    reflectedResolventClass.{u} α (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊆
      lipschitzClass.{u} (reflCvxRate μ L α) := by
  have h1αμ : 0 < 1 + α * μ := by positivity
  have hL : 0 < L := hμ.trans hμL
  have h1αL : 0 < 1 + α * L := by positivity
  intro T hT
  refine (isSRGFull_lipschitzClass (reflCvxRate_nonneg μ L α) T).mpr ?_
  have hsrg := srg_subset_classSRG hT
  rw [classSRG_reflectedResolvent_subdiff hμ.le hμL.le hα] at hsrg
  rw [classSRG_lipschitzClass (reflCvxRate_nonneg μ L α)]
  intro ζ hζ
  obtain ⟨w, hw, rfl⟩ := hsrg hζ
  refine ⟨w, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hrew : ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) =
      ((1 - α * μ) / (1 + α * μ) + (1 - α * L) / (1 + α * L)) / 2 := by
    field_simp [h1αμ.ne', h1αL.ne']; ring
  have hrad : (1 + α * μ)⁻¹ - (1 + α * L)⁻¹ =
      ((1 - α * μ) / (1 + α * μ) - (1 - α * L) / (1 + α * L)) / 2 := by
    field_simp [h1αμ.ne', h1αL.ne']; ring
  set a := (1 - α * μ) / (1 + α * μ)
  set b := (1 - α * L) / (1 + α * L)
  have htri := norm_le_norm_sub_add w (((a + b) / 2 : ℝ) : ℂ)
  rw [hrew, hrad] at hw
  have hc_norm : ‖(((a + b) / 2 : ℝ) : ℂ)‖ = |a + b| / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  calc ‖w‖ ≤ ‖w - (((a + b) / 2 : ℝ) : ℂ)‖ + ‖(((a + b) / 2 : ℝ) : ℂ)‖ := htri
    _ ≤ (a - b) / 2 + |a + b| / 2 := add_le_add hw (le_of_eq hc_norm)
    _ ≤ max |a| |b| := by
        rcases le_total 0 (a + b) with hab | hab
        · rw [abs_of_nonneg hab]
          calc (a - b) / 2 + (a + b) / 2 = a := by ring
            _ ≤ |a| := le_abs_self a
            _ ≤ max |a| |b| := le_max_left _ _
        · rw [abs_of_nonpos hab]
          calc (a - b) / 2 + -(a + b) / 2 = -b := by ring
            _ ≤ |b| := neg_le_abs b
            _ ≤ max |a| |b| := le_max_right _ _

/-- Sharpness of `reflCvxRate μ L α`: for `0 < μ`, `μ < L`, `0 < α`, and any
`R' < reflCvxRate μ L α`, `reflectedResolventClass α (stronglyConvexSmoothSubdiffClass μ L)` is
not contained in `lipschitzClass R'`. -/
theorem not_reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_of_lt
    {μ L α R' : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) (hR' : R' < reflCvxRate μ L α) :
    ¬ (reflectedResolventClass.{u} α (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊆
      lipschitzClass.{u} R') := by
  intro hsub
  have hL : 0 < L := hμ.trans hμL
  have h1αμ : 0 < 1 + α * μ := by positivity
  have h1αL : 0 < 1 + α * L := by positivity
  have hle_inv : (1 + α * L)⁻¹ ≤ (1 + α * μ)⁻¹ :=
    inv_anti₀ h1αμ (by linarith [mul_le_mul_of_nonneg_left hμL.le hα.le])
  set a := (1 - α * μ) / (1 + α * μ)
  set b := (1 - α * L) / (1 + α * L)
  have hcen : ((1 + α * μ)⁻¹ + (1 + α * L)⁻¹ - 1 : ℝ) = (a + b) / 2 := by
    dsimp only [a, b]; field_simp [h1αμ.ne', h1αL.ne']; ring
  have hrad : (1 + α * μ)⁻¹ - (1 + α * L)⁻¹ = (a - b) / 2 := by
    dsimp only [a, b]; field_simp [h1αμ.ne', h1αL.ne']; ring
  have hba : b ≤ a := by
    have : 0 ≤ (1 + α * μ)⁻¹ - (1 + α * L)⁻¹ := sub_nonneg.mpr hle_inv
    linarith
  have check_pt : ∀ (p : ℝ), b ≤ p → p ≤ a →
      (p : ℂ) ∈ finiteClassSRG
        (reflectedResolventClass.{u} α (stronglyConvexSmoothSubdiffClass.{u} μ L)) := by
    intro p hbp hpa
    change ((p : ℂ) : OnePoint ℂ) ∈
      classSRG (reflectedResolventClass.{u} α (stronglyConvexSmoothSubdiffClass.{u} μ L))
    rw [classSRG_reflectedResolvent_subdiff hμ.le hμL.le hα]
    refine ⟨(p : ℂ), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hcen, hrad, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hex_pt : ∃ p : ℝ, (p : ℂ) ∈ finiteClassSRG
      (reflectedResolventClass.{u} α (stronglyConvexSmoothSubdiffClass.{u} μ L)) ∧
      |p| = reflCvxRate μ L α := by
    rcases le_max_iff.mp (le_refl (reflCvxRate μ L α)) with ha_max | hb_max
    · refine ⟨a, check_pt a hba le_rfl, ?_⟩
      rw [reflCvxRate_def]; exact le_antisymm (le_max_left _ _) ha_max
    · refine ⟨b, check_pt b le_rfl hba, ?_⟩
      rw [reflCvxRate_def]; exact le_antisymm (le_max_right _ _) hb_max
  obtain ⟨p, hp_mem, hp_abs⟩ := hex_pt
  obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hp_mem
  have hT_lip := hsub hT
  rw [mem_lipschitzClass_iff] at hT_lip
  obtain ⟨x, y, u, v, sgn, hu, hv, hxy, heq⟩ := mem_finiteSRG_iff.mp hzT
  have hdx : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hnorm_uv : ‖u - v‖ = |p| * ‖x - y‖ := by
    have := congrArg norm heq
    rw [norm_srgPoint, Complex.norm_real, Real.norm_eq_abs] at this
    exact (div_eq_iff hdx.ne').mp this.symm
  have hle := hT_lip hu hv
  rw [hnorm_uv, hp_abs] at hle
  linarith [mul_lt_mul_of_pos_right hR' hdx]

/-- Three-step proximal representation of the Douglas--Rachford step for subdifferentials:
for `f, g ∈ Γ₀(H)` on a real Hilbert space and `0 < α`, `douglasRachfordStep α (∂f) (∂g) z` equals
`z + xNext - xHalf` where `xHalf = VariationalAnalysis.proximalOp g ⟨α, hα.le⟩ z` and
`xNext = VariationalAnalysis.proximalOp f ⟨α, hα.le⟩ ((2 : ℝ) • xHalf - z)`. -/
theorem douglasRachfordStep_subdifferential_eq_proximalOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f g : H → EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {α : ℝ} (hα : 0 < α) (z : H) :
    let τ : ℝ≥0 := ⟨α, hα.le⟩
    let xHalf := VariationalAnalysis.proximalOp g τ z
    let xNext := VariationalAnalysis.proximalOp f τ ((2 : ℝ) • xHalf - z)
    douglasRachfordStep α (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g) z =
      z + xNext - xHalf := by
  intro τ xHalf xNext
  have hτ : (0 : ℝ≥0) < τ := hα
  have hg_res : resolvent (TauCeti.subdifferential (innerₗ H) g) α z = xHalf :=
    resolvent_subdifferential_eq_proximalOp hg.isProperPotential hg.convex_epigraph
      hg.lowerSemicontinuous hτ z
  have hf_res : resolvent (TauCeti.subdifferential (innerₗ H) f) α ((2 : ℝ) • xHalf - z) = xNext :=
    resolvent_subdifferential_eq_proximalOp hf.isProperPotential hf.convex_epigraph
      hf.lowerSemicontinuous hτ ((2 : ℝ) • xHalf - z)
  rw [douglasRachfordStep_eq_add_sub, hg_res, hf_res]

private lemma dist_iterate_le_pow_of_contractingWith' {H : Type*} [MetricSpace H]
    {K : ℝ≥0} {T : H → H} (hcon : ContractingWith K T) (x₀ : H) {zStar : H}
    (hz : Function.IsFixedPt T zStar) (k : ℕ) :
    dist (T^[k] x₀) zStar ≤ (K : ℝ) ^ k * dist x₀ zStar := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc dist (T (T^[k] x₀)) zStar
        = dist (T (T^[k] x₀)) (T zStar) := by rw [hz.eq]
      _ ≤ (K : ℝ) * dist (T^[k] x₀) zStar := hcon.dist_le_mul _ _
      _ ≤ (K : ℝ) * ((K : ℝ) ^ k * dist x₀ zStar) :=
          mul_le_mul_of_nonneg_left ih K.coe_nonneg
      _ = (K : ℝ) ^ k * (K : ℝ) * dist x₀ zStar := by ring

/-- Exponential convergence of Douglas--Rachford splitting for composite convex minimization:
for `0 < μ`, `μ < L`, `0 < α`, `f ∈ Γ₀(H)` `μ`-strongly convex and `L`-smooth, and `g ∈ Γ₀(H)` on
a real Hilbert space, `douglasRachfordStep α (∂f) (∂g)` has a unique fixed point `zStar`,
`VariationalAnalysis.proximalOp g ⟨α, hα.le⟩ zStar` is a global minimizer of `f + g`, and for
every initial point `z₀ : H`, the iterates converge strongly at rate
`(1 / 2 + 1 / 2 * reflCvxRate μ L α) ^ k`. -/
theorem existsUnique_fixedPoints_douglasRachfordStep_subdiff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α)
    {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μ f)
    (hf_sm : VariationalAnalysis.IsStronglySmoothWith L f)
    (hg : VariationalAnalysis.InGamma0 g) :
    (∃! zStar : H, zStar ∈ Function.fixedPoints (douglasRachfordStep α
        (TauCeti.subdifferential (innerₗ H) f) (TauCeti.subdifferential (innerₗ H) g))) ∧
      ∃! zStar : H,
        zStar ∈ Function.fixedPoints (douglasRachfordStep α
          (TauCeti.subdifferential (innerₗ H) f) (TauCeti.subdifferential (innerₗ H) g)) ∧
        IsMinOn (fun x ↦ f x + g x) Set.univ
          (VariationalAnalysis.proximalOp g ⟨α, hα.le⟩ zStar) ∧
        ∀ z₀ : H,
          (∀ k : ℕ, ‖douglasRachfordIter α
            (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ k - zStar‖ ≤
            (1 / 2 + 1 / 2 * reflCvxRate μ L α) ^ k * ‖z₀ - zStar‖) ∧
          Tendsto (douglasRachfordIter α
            (TauCeti.subdifferential (innerₗ H) f) (TauCeti.subdifferential (innerₗ H) g) z₀)
            atTop (𝓝 zStar) := by
  let A := TauCeti.subdifferential (innerₗ H) f
  let B := TauCeti.subdifferential (innerₗ H) g
  have hAmax : IsMaximalMonotone A :=
    isMaximalMonotone_subdifferential hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous
  have hBmax : IsMaximalMonotone B :=
    isMaximalMonotone_subdifferential hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous
  have hA_in : A ∈ onSpace H (stronglyConvexSmoothSubdiffClass.{u} μ L) := by
    rw [mem_onSpace_iff, mem_stronglyConvexSmoothSubdiffClass_iff]
    exact ⟨f, hf, hf_sc, hf_sm, rfl⟩
  have hmemA : ofFun (reflectedResolvent A α) ∈
      onSpace H (reflectedResolventClass.{u} α (stronglyConvexSmoothSubdiffClass.{u} μ L)) :=
    ofFun_reflectedResolvent_mem_onSpace_of_isMaximalMonotone hAmax hA_in hα
  have hsubA := reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass.{u}
    hμ hμL hα hmemA
  change ofFun (reflectedResolvent A α) ∈ onSpace H (lipschitzClass.{u} (reflCvxRate μ L α))
    at hsubA
  rw [mem_onSpace_iff, mem_lipschitzClass_iff] at hsubA
  have hRA : LipschitzWith ⟨reflCvxRate μ L α, reflCvxRate_nonneg μ L α⟩
      (reflectedResolvent A α) := isSetLipschitz_ofFun_iff.mp hsubA
  have hRB : LipschitzWith 1 (reflectedResolvent B α) :=
    lipschitzWith_one_reflectedResolvent hBmax hα
  have hcomp_lip : LipschitzWith ⟨reflCvxRate μ L α, reflCvxRate_nonneg μ L α⟩
      (fun z ↦ reflectedResolvent A α (reflectedResolvent B α z)) := by
    let R : ℝ≥0 := ⟨reflCvxRate μ L α, reflCvxRate_nonneg μ L α⟩
    have hRA' : LipschitzWith R (reflectedResolvent A α) := hRA
    have hcomp := hRA'.comp hRB
    rw [show R * 1 = R from mul_one R] at hcomp
    exact hcomp
  let K : ℝ≥0 := ⟨1 / 2 + 1 / 2 * reflCvxRate μ L α,
    by positivity [reflCvxRate_nonneg μ L α]⟩
  have hK_lt : K < 1 := by
    change (1 / 2 + 1 / 2 * reflCvxRate μ L α : ℝ) < 1
    linarith [reflCvxRate_lt_one hμ hμL hα]
  have hDR_lip : LipschitzWith K (douglasRachfordStep α A B) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, douglasRachfordStep_apply, douglasRachfordStep_apply]
    have hrew :
        ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • reflectedResolvent A α (reflectedResolvent B α x)) -
        ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • reflectedResolvent A α (reflectedResolvent B α y)) =
        (1 / 2 : ℝ) • (x - y) + (1 / 2 : ℝ) •
          (reflectedResolvent A α (reflectedResolvent B α x) -
            reflectedResolvent A α (reflectedResolvent B α y)) := by
      rw [smul_sub, smul_sub]; abel
    have hcomp := hcomp_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hcomp
    calc ‖_‖ ≤ ‖(1 / 2 : ℝ) • (x - y)‖ +
          ‖(1 / 2 : ℝ) • (reflectedResolvent A α (reflectedResolvent B α x) -
            reflectedResolvent A α (reflectedResolvent B α y))‖ := by
              rw [hrew]; exact norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x - y‖ + (1 / 2 : ℝ) *
          ‖reflectedResolvent A α (reflectedResolvent B α x) -
            reflectedResolvent A α (reflectedResolvent B α y)‖ := by
          simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ + (1 / 2 : ℝ) * (reflCvxRate μ L α * ‖x - y‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hcomp (by norm_num)) _
      _ = (K : ℝ) * ‖x - y‖ := by
          change _ = (1 / 2 + 1 / 2 * reflCvxRate μ L α) * ‖x - y‖; ring
  have hcon : ContractingWith K (douglasRachfordStep α A B) := ⟨hK_lt, hDR_lip⟩
  let zStar := hcon.fixedPoint (douglasRachfordStep α A B)
  have hz_fix : zStar ∈ Function.fixedPoints (douglasRachfordStep α A B) :=
    hcon.fixedPoint_isFixedPt
  have hzer : resolvent B α zStar ∈ zeroSet (opAdd A B) :=
    resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_douglasRachfordStep hα hAmax hBmax hz_fix
  have hprox_eq : resolvent B α zStar = VariationalAnalysis.proximalOp g ⟨α, hα.le⟩ zStar :=
    resolvent_subdifferential_eq_proximalOp hg.isProperPotential hg.convex_epigraph
      hg.lowerSemicontinuous (show (0 : ℝ≥0) < ⟨α, hα.le⟩ from hα) zStar
  have hmin : IsMinOn (fun x ↦ f x + g x) Set.univ
      (VariationalAnalysis.proximalOp g ⟨α, hα.le⟩ zStar) := by
    rw [← hprox_eq]
    obtain ⟨uA, huA, uB, huB, hsum⟩ := hzer
    rw [isMinOn_univ_iff]
    intro y
    rcases eq_or_ne (g y) ⊤ with hgy | hgy
    · rw [hgy, EReal.add_top_of_ne_bot (hf.ne_bot y)]; exact le_top
    · have hf_fin : ∀ w, f w ≠ ⊥ ∧ f w ≠ ⊤ := hf_sm.1
      have hgx_top : g (resolvent B α zStar) ≠ ⊤ :=
        TauCeti.ne_top_of_mem_subdifferential (innerₗ H) huB
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) huA (hf_fin y).2
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) huB hgy
      rw [innerₗ_apply_apply] at h1 h2
      have hsum_inner : ⟪y - resolvent B α zStar, uA⟫_ℝ + ⟪y - resolvent B α zStar, uB⟫_ℝ = 0 := by
        rw [← inner_add_right, hsum, inner_zero_right]
      have hreal_le : (f (resolvent B α zStar)).toReal + (g (resolvent B α zStar)).toReal ≤
          (f y).toReal + (g y).toReal := by linarith
      rw [← EReal.coe_toReal (hf_fin _).2 (hf.ne_bot _),
        ← EReal.coe_toReal hgx_top (hg.ne_bot _),
        ← EReal.coe_toReal (hf_fin y).2 (hf.ne_bot y),
        ← EReal.coe_toReal hgy (hg.ne_bot y),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hreal_le
  have huniq : ∀ y : H, y ∈ Function.fixedPoints (douglasRachfordStep α A B) → y = zStar :=
    fun _ hy ↦ hcon.fixedPoint_unique hy
  have hconv : ∀ z₀ : H,
      (∀ k : ℕ, ‖douglasRachfordIter α A B z₀ k - zStar‖ ≤
        (1 / 2 + 1 / 2 * reflCvxRate μ L α) ^ k * ‖z₀ - zStar‖) ∧
      Tendsto (douglasRachfordIter α A B z₀) atTop (𝓝 zStar) := fun z₀ ↦
    ⟨fun k ↦ by
      rw [douglasRachfordIter_def, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_iterate_le_pow_of_contractingWith' hcon z₀ hz_fix k,
     by
      change Tendsto (fun k ↦ (douglasRachfordStep α A B)^[k] z₀) atTop (𝓝 zStar)
      exact hcon.tendsto_iterate_fixedPoint z₀⟩
  exact ⟨⟨zStar, hz_fix, huniq⟩,
    ⟨zStar, ⟨hz_fix, hmin, hconv⟩, fun y ⟨hy_fix, _⟩ ↦ huniq y hy_fix⟩⟩

end ReflCvx

/-! ### 6. Alternating Projections -/

section AlternatingProjections

/-- Alternating projections step `P_C (P_D x)` onto sets `C, D`. -/
noncomputable def altProjStep {H : Type*} [PseudoMetricSpace H] (C D : Set H) (x : H) : H :=
  Metric.nearestPointProj C (Metric.nearestPointProj D x)

/-- Definitional unfolding of `altProjStep`. -/
theorem altProjStep_def {H : Type*} [PseudoMetricSpace H] (C D : Set H) :
    altProjStep C D = fun x ↦ Metric.nearestPointProj C (Metric.nearestPointProj D x) := rfl

/-- Pointwise evaluation formula for `altProjStep`. -/
@[simp, grind =] theorem altProjStep_apply {H : Type*} [PseudoMetricSpace H]
    (C D : Set H) (x : H) :
    altProjStep C D x = Metric.nearestPointProj C (Metric.nearestPointProj D x) := rfl

/-- Alternating projections iterate sequence `x^{k+1} = P_C (P_D x^k)` starting from `x₀`. -/
noncomputable def altProjIter {H : Type*} [PseudoMetricSpace H]
    (C D : Set H) (x₀ : H) (k : ℕ) : H :=
  (altProjStep C D)^[k] x₀

/-- Definitional unfolding of `altProjIter`. -/
theorem altProjIter_def {H : Type*} [PseudoMetricSpace H]
    (C D : Set H) (x₀ : H) (k : ℕ) :
    altProjIter C D x₀ k = (altProjStep C D)^[k] x₀ := rfl

/-- Initial iterate `altProjIter C D x₀ 0 = x₀`. -/
@[simp, grind =] theorem altProjIter_zero {H : Type*} [PseudoMetricSpace H]
    (C D : Set H) (x₀ : H) : altProjIter C D x₀ 0 = x₀ := rfl

/-- Recurrence step `altProjIter C D x₀ (k + 1) = altProjStep C D (altProjIter C D x₀ k)`. -/
@[simp, grind =] theorem altProjIter_succ {H : Type*} [PseudoMetricSpace H]
    (C D : Set H) (x₀ : H) (k : ℕ) :
    altProjIter C D x₀ (k + 1) = altProjStep C D (altProjIter C D x₀ k) := by
  rw [altProjIter_def, Function.iterate_succ_apply', altProjIter_def]

private lemma isFirmlyNonexpansive_nearestPointProj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansive (Metric.nearestPointProj C) := by
  have hmax := isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hres : Metric.nearestPointProj C = resolvent (VariationalAnalysis.convexNormalCone C) 1 := by
    funext x
    exact (resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv
      zero_lt_one x).symm
  rw [hres]
  exact hmax.isFirmlyNonexpansive_resolvent zero_lt_one

/-- For nonempty closed convex `C, D` in a real Hilbert space, `altProjStep C D` is
`(2 / 3)`-averaged via `classComp_averagedClass_half_ssubset_two_thirds`. -/
theorem isAveraged_two_thirds_altProjStep {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C D : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) :
    IsAveraged (2 / 3) (altProjStep C D) := by
  have hPC_half : IsAveraged (1 / 2) (Metric.nearestPointProj C) :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mp
      (isFirmlyNonexpansive_nearestPointProj hC_ne hC_closed hC_conv)
  have hPD_half : IsAveraged (1 / 2) (Metric.nearestPointProj D) :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mp
      (isFirmlyNonexpansive_nearestPointProj hD_ne hD_closed hD_conv)
  have hPC_mem : ofFun (Metric.nearestPointProj C) ∈ onSpace H (averagedClass.{u} (1 / 2)) := by
    rw [mem_onSpace_iff, mem_averagedClass_iff]
    exact isSetAveraged_ofFun_iff.mpr hPC_half
  have hPD_mem : ofFun (Metric.nearestPointProj D) ∈ onSpace H (averagedClass.{u} (1 / 2)) := by
    rw [mem_onSpace_iff, mem_averagedClass_iff]
    exact isSetAveraged_ofFun_iff.mpr hPD_half
  have hcomp_mem : HilbertOperator.of (ofFun (altProjStep C D)) ∈
      classComp (averagedClass.{u} (1 / 2)) (averagedClass.{u} (1 / 2)) := by
    rw [mem_classComp_iff]
    refine ⟨ofFun (Metric.nearestPointProj C), ofFun (Metric.nearestPointProj D), hPC_mem,
      hPD_mem, ?_⟩
    rw [opComp_ofFun]; rfl
  have htwo_thirds := classComp_averagedClass_half_ssubset_two_thirds.subset hcomp_mem
  rw [mem_averagedClass_iff, HilbertOperator.of_op] at htwo_thirds
  exact isSetAveraged_ofFun_iff.mp htwo_thirds

/-- When `(C ∩ D).Nonempty` for nonempty closed convex sets `C, D`, the fixed points of
`altProjStep C D` coincide with `C ∩ D`. -/
theorem fixedPoints_altProjStep_eq_inter {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C D : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hCD : (C ∩ D).Nonempty) :
    Function.fixedPoints (altProjStep C D) = C ∩ D := by
  have hunpC : Metric.unpSet C = Set.univ :=
    Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv
  have hunpD : Metric.unpSet D = Set.univ :=
    Metric.unpSet_eq_univ_of_isClosed_convex hD_ne hD_closed hD_conv
  have hPC_firm := isFirmlyNonexpansive_nearestPointProj hC_ne hC_closed hC_conv
  have hPD_firm := isFirmlyNonexpansive_nearestPointProj hD_ne hD_closed hD_conv
  ext x
  rw [Function.mem_fixedPoints_iff, altProjStep_apply, Set.mem_inter_iff]
  constructor
  · intro hx
    have hxC : x ∈ C := by
      rw [← hx]
      exact Metric.nearestPointProj_mem_of_mem_unpSet (hunpC ▸ trivial)
    obtain ⟨y, hyC, hyD⟩ := hCD
    have hPD_y : Metric.nearestPointProj D y = y := Metric.nearestPointProj_of_mem hyD
    have hPC_y : Metric.nearestPointProj C y = y := Metric.nearestPointProj_of_mem hyC
    have h1 := hPC_firm (Metric.nearestPointProj D x) y
    have h2 := hPD_firm x y
    rw [hx, hPC_y] at h1
    rw [hPD_y] at h2
    have hnorm0 : ‖x - Metric.nearestPointProj D x‖ ^ 2 ≤ 0 := by
      have h_sq1 : ‖x - y‖ ^ 2 ≤ ‖Metric.nearestPointProj D x - y‖ ^ 2 := by
        linarith [sq_nonneg ‖(Metric.nearestPointProj D x - x) - (y - y)‖]
      have hrew2 : (x - Metric.nearestPointProj D x) - (y - y) =
          x - Metric.nearestPointProj D x := by abel
      rw [hrew2] at h2
      linarith
    have hPD_eq : Metric.nearestPointProj D x = x := by
      have h0 : ‖x - Metric.nearestPointProj D x‖ = 0 := by
        nlinarith [norm_nonneg (x - Metric.nearestPointProj D x)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    have hxD : x ∈ D := by
      rw [← hPD_eq]
      exact Metric.nearestPointProj_mem_of_mem_unpSet (hunpD ▸ trivial)
    exact ⟨hxC, hxD⟩
  · rintro ⟨hxC, hxD⟩
    rw [Metric.nearestPointProj_of_mem hxD, Metric.nearestPointProj_of_mem hxC]

private lemma krasnoselskiiMann_const_one_eq_iterate' {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (x₀ : F) (k : ℕ) : krasnoselskiiMann T (fun _ ↦ 1) x₀ k = T^[k] x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [krasnoselskiiMann_succ, sub_self, zero_smul, zero_add, one_smul, ih,
      Function.iterate_succ_apply']

/-- Weak convergence of alternating projections: for nonempty closed convex subsets `C, D` of a
real Hilbert space with `(C ∩ D).Nonempty`, the iterates `altProjIter C D x₀ k` converge weakly to
a point `xStar ∈ C ∩ D`. -/
theorem exists_mem_inter_tendsto_toWeakSpace_altProjIter {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C D : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hCD : (C ∩ D).Nonempty) (x₀ : H) :
    ∃ xStar ∈ C ∩ D,
      Tendsto (fun k ↦ toWeakSpace ℝ H (altProjIter C D x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have havg := isAveraged_two_thirds_altProjStep hC_ne hC_closed hC_conv hD_ne hD_closed hD_conv
  have hsqne := havg.isStronglyQuasiNonexpansive
  have hdemi := havg.isWeaklyDemiclosedAtZero
  have hfix_eq :=
    fixedPoints_altProjStep_eq_inter hC_ne hC_closed hC_conv hD_ne hD_closed hD_conv hCD
  have hfix_ne : (Function.fixedPoints (altProjStep C D)).Nonempty := hfix_eq.symm ▸ hCD
  obtain ⟨xStar, ⟨hx_fix, hx_tend⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      hsqne hfix_ne hdemi (γ := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, by norm_num⟩)
      ⟨1 / 2, by norm_num, fun _ ↦ by norm_num⟩ x₀
  rw [hfix_eq] at hx_fix
  refine ⟨xStar, hx_fix, hx_tend.congr fun k ↦ ?_⟩
  rw [krasnoselskiiMann_const_one_eq_iterate', altProjIter_def]

end AlternatingProjections

/-! ### 7. Infinite-Dimensional Intended-Domain Non-Vacuity (`lp (fun _ : ℕ ↦ ℝ) 2`) -/

section InfiniteDimWitnesses

/-- Concrete infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2` jointly showing that:
1) `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional,
2) `ofFun id` satisfies `existsUnique_zeroSet_and_tendsto_proxPointIter` with unique zero `0`,
3) `ofFun id` and the multi-valued normal cone `convexNormalCone {0}` satisfy
   `existsUnique_fixedPoints_douglasRachfordStep_of_sm_coco`,
4) `f(x) = (1/2)‖x‖²` (`μ = 1, L = 2`) and `g = indicatorEReal {0}` satisfy
   `existsUnique_fixedPoints_douglasRachfordStep_subdiff`, and
5) the two non-orthogonal closed hyperplanes `C = {x | x 0 = 0}` and `D = {x | x 0 = x 1}` have
   infinite-dimensional intersection and satisfy `exists_mem_inter_tendsto_toWeakSpace_altProjIter`.
-/
theorem infinite_dim_l2_splitting_and_altProj_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let x₀ : E := lp.single 2 0 (1 : ℝ)
    ¬ FiniteDimensional ℝ E ∧
      ((∃! xStar : E, xStar ∈ zeroSet (ofFun id)) ∧
        ∃! xStar : E, xStar ∈ zeroSet (ofFun id) ∧
          ∀ y₀ : E,
            (∀ k : ℕ, ‖proxPointIter 1 (ofFun id) y₀ k - xStar‖ ≤
              (1 / (1 + 1 * (1 : ℝ))) ^ k * ‖y₀ - xStar‖) ∧
            Tendsto (proxPointIter 1 (ofFun id) y₀) atTop (𝓝 xStar)) ∧
      ((∃! zStar : E, zStar ∈ Function.fixedPoints
          (douglasRachfordStep 1 (ofFun id) (VariationalAnalysis.convexNormalCone {0}))) ∧
        ∃! zStar : E,
          zStar ∈ Function.fixedPoints
            (douglasRachfordStep 1 (ofFun id) (VariationalAnalysis.convexNormalCone {0})) ∧
          resolvent (VariationalAnalysis.convexNormalCone {0}) 1 zStar ∈
            zeroSet (opAdd (ofFun id) (VariationalAnalysis.convexNormalCone {0})) ∧
          ∀ z₀ : E,
            (∀ k : ℕ, ‖douglasRachfordIter 1 (ofFun id)
                (VariationalAnalysis.convexNormalCone {0}) z₀ k - zStar‖ ≤
              (1 / 2 + 1 / 2 * reflSmCocoRate 1 (1 / 2) 1) ^ k * ‖z₀ - zStar‖) ∧
            Tendsto (douglasRachfordIter 1 (ofFun id)
              (VariationalAnalysis.convexNormalCone {0}) z₀) atTop (𝓝 zStar)) ∧
      ((∃! zStar : E, zStar ∈ Function.fixedPoints (douglasRachfordStep 1
          (TauCeti.subdifferential (innerₗ E) VariationalAnalysis.halfNormSq)
          (TauCeti.subdifferential (innerₗ E) (indicatorEReal {0})))) ∧
        ∃! zStar : E,
          zStar ∈ Function.fixedPoints (douglasRachfordStep 1
            (TauCeti.subdifferential (innerₗ E) VariationalAnalysis.halfNormSq)
            (TauCeti.subdifferential (innerₗ E) (indicatorEReal {0}))) ∧
          IsMinOn (fun x ↦ VariationalAnalysis.halfNormSq x + indicatorEReal {0} x) Set.univ
            (VariationalAnalysis.proximalOp (indicatorEReal {0}) ⟨1, zero_le_one⟩ zStar) ∧
          ∀ z₀ : E,
            (∀ k : ℕ, ‖douglasRachfordIter 1
                (TauCeti.subdifferential (innerₗ E) VariationalAnalysis.halfNormSq)
                (TauCeti.subdifferential (innerₗ E) (indicatorEReal {0})) z₀ k - zStar‖ ≤
              (1 / 2 + 1 / 2 * reflCvxRate 1 2 1) ^ k * ‖z₀ - zStar‖) ∧
            Tendsto (douglasRachfordIter 1
              (TauCeti.subdifferential (innerₗ E) VariationalAnalysis.halfNormSq)
              (TauCeti.subdifferential (innerₗ E) (indicatorEReal {0})) z₀)
              atTop (𝓝 zStar)) ∧
      (∃ (C D : Set E),
        C = {x : E | x 0 = 0} ∧
        D = {x : E | x 0 = x 1} ∧
        ¬ FiniteDimensional ℝ (Submodule.span ℝ (C ∩ D)) ∧
        (∃ xStar ∈ C ∩ D,
          Tendsto (fun k ↦ toWeakSpace ℝ E (altProjIter C D x₀ k))
            atTop (𝓝 (toWeakSpace ℝ E xStar)))) := by
  intro E x₀
  have hnot_fin : ¬ FiniteDimensional ℝ E := by
    intro hfin
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
      · intro n hn
        have h0 := congrArg (fun x : E ↦ x n) hn
        rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h0
        exact one_ne_zero h0
      · intro m n hmn
        rw [lp.inner_single_left, lp.single_apply_ne 2 n 1 hmn, inner_zero_right]
    have : Finite ℕ := hli.finite
    exact False.elim (not_finite (α := ℕ))
  have hfact8 := existsUnique_zeroSet_and_tendsto_proxPointIter
    (H := E) isMaximalMonotone_ofFun_id zero_lt_one isSetStronglyMonotone_ofFun_id
    zero_lt_one
  have h0_ne : ({(0 : E)} : Set E).Nonempty := ⟨0, rfl⟩
  have h0_cl : IsClosed ({(0 : E)} : Set E) := isClosed_singleton
  have h0_cv : Convex ℝ ({(0 : E)} : Set E) := convex_singleton 0
  have hBmax := isMaximalMonotone_convexNormalCone h0_ne h0_cl h0_cv
  have hA_coc : IsSetCocoercive (1 / 2 : ℝ) (ofFun (id : E → E)) := by
    rw [isSetCocoercive_ofFun_iff, isCocoercive_iff]
    intro x y; dsimp only [id_eq]; rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x - y‖]
  have hfact11 := existsUnique_fixedPoints_douglasRachfordStep_of_sm_coco
    (H := E) (μ := 1) (β := 1 / 2) (α := 1) (by norm_num) one_pos (by norm_num) one_pos
    isMaximalMonotone_ofFun_id hBmax (Or.inl ⟨isSetStronglyMonotone_ofFun_id, hA_coc⟩)
  have hf_g0 : VariationalAnalysis.InGamma0 (VariationalAnalysis.halfNormSq (E := E)) :=
    VariationalAnalysis.inGamma0_halfNormSq
  have hf_sc : VariationalAnalysis.IsStronglyConvexWith 1
      (VariationalAnalysis.halfNormSq (E := E)) := by
    convert VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := E) 1 using 2 with x
    simp [VariationalAnalysis.halfNormSq_apply]
  have hf_sm : VariationalAnalysis.IsStronglySmoothWith 2
      (VariationalAnalysis.halfNormSq (E := E)) := by
    refine ⟨fun x ↦ ⟨VariationalAnalysis.halfNormSq_ne_bot x,
      VariationalAnalysis.halfNormSq_ne_top x⟩, ?_⟩
    have heq : (fun x : E ↦ (2 / 2 : ℝ) * ‖x‖ ^ 2 -
        (VariationalAnalysis.halfNormSq x).toReal) = fun x : E ↦ ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      ext x
      rw [VariationalAnalysis.halfNormSq_apply, EReal.toReal_coe]
      ring
    rw [heq]
    have hsc := (VariationalAnalysis.isStronglyConvexWith_coe_iff.mp
      (VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := E) 1))
    convert hsc.convexOn (fun _ ↦ by positivity) using 1
  have hg_g0 : VariationalAnalysis.InGamma0 (indicatorEReal ({(0 : E)} : Set E)) := by
    have heq : indicatorEReal ({(0 : E)} : Set E) =
        VariationalAnalysis.charIndicator ({(0 : E)} : Set E) := by
      funext x
      by_cases hx : x ∈ ({(0 : E)} : Set E) <;> simp [hx]
    rw [heq]
    exact VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨h0_ne, h0_cl, h0_cv⟩
  have hfact13 := existsUnique_fixedPoints_douglasRachfordStep_subdiff
    (H := E) (μ := 1) (L := 2) (α := 1) one_pos (by norm_num) one_pos
    hf_g0 hf_sc hf_sm hg_g0
  let C : Set E := {x : E | x 0 = 0}
  let D : Set E := {x : E | x 0 = x 1}
  have hC_ne : C.Nonempty := ⟨0, rfl⟩
  have hD_ne : D.Nonempty := ⟨0, rfl⟩
  have hCD_ne : (C ∩ D).Nonempty := ⟨0, rfl, rfl⟩
  have hC_cl : IsClosed C :=
    isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous continuous_const
  have hD_cl : IsClosed D :=
    isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 1).continuous
  have hC_cv : Convex ℝ C := fun x hx y hy a b _ _ _ ↦ by
    change (a • x + b • y) 0 = 0
    change x 0 = 0 at hx; change y 0 = 0 at hy
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hx, hy]
    ring
  have hD_cv : Convex ℝ D := fun x hx y hy a b _ _ _ ↦ by
    change (a • x + b • y) 0 = (a • x + b • y) 1
    change x 0 = x 1 at hx; change y 0 = y 1 at hy
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hx, hy]
  have hCD_inf : ¬ FiniteDimensional ℝ (Submodule.span ℝ (C ∩ D)) := by
    intro hfin
    let v : ℕ → Submodule.span ℝ (C ∩ D) := fun n ↦
      ⟨lp.single 2 (n + 2) 1, Submodule.subset_span ⟨by
        change lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 2) 1 0 = 0
        exact lp.single_apply_ne 2 (n + 2) 1 (by omega), by
        change lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 2) 1 0 =
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 2) 1 1
        rw [lp.single_apply_ne 2 (n + 2) 1 (by omega),
          lp.single_apply_ne 2 (n + 2) 1 (by omega)]⟩⟩
    have hli_ambient : LinearIndependent ℝ
        (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 2) (1 : ℝ)) := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
      · intro n hn
        have h0 := congrArg (fun x : E ↦ x (n + 2)) hn
        rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h0
        exact one_ne_zero h0
      · intro m n hmn
        rw [lp.inner_single_left, lp.single_apply_ne 2 (n + 2) 1 (by omega), inner_zero_right]
    have hli : LinearIndependent ℝ v := by
      refine LinearIndependent.of_comp (Submodule.subtype (Submodule.span ℝ (C ∩ D))) ?_
      exact hli_ambient
    have : Finite ℕ := hli.finite
    exact False.elim (not_finite (α := ℕ))
  have hfact15 := exists_mem_inter_tendsto_toWeakSpace_altProjIter
    hC_ne hC_cl hC_cv hD_ne hD_cl hD_cv hCD_ne x₀
  exact ⟨hnot_fin, hfact8, hfact11, hfact13, ⟨C, D, rfl, rfl, hCD_inf, hfact15⟩⟩

end InfiniteDimWitnesses

end Papers.arxiv_1902_09788
