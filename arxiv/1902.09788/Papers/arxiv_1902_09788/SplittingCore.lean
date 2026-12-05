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

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.ScaledRelativeGraph.Composition
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Splitting Methods and Alternating Projections: Core Theory, Proximal Point, and Douglas--Rachford

Core operator definitions and Scaled Relative Graph (SRG) convergence theory for proximal point
and Douglas--Rachford splitting on real Hilbert spaces, proved under standard Lean axioms:

- **Proximal Point Method**: `proxPointIter`, sharp Lipschitz bound `1 / (1 + α * μ)` for
  `J_{α ℳ_μ}`, weak convergence via Krasnosel'skiĭ--Mann, and exponential convergence via Banach
  contraction without assuming nonemptiness of `zeroSet A`.
- **Douglas--Rachford Splitting**: `reflectedResolvent`, `reflectedResolventClass`,
  `douglasRachfordStep`, `douglasRachfordIter`, fixed-point / zero-set correspondence,
  nonexpansiveness of reflected resolvents, Lions--Mercier weak convergence via SRG, tight
  Lipschitz rate `reflSmCocoRate` on `ℳ_μ ∩ 𝒞_β`, and exponential convergence of Douglas--Rachford
  when either operator is strongly monotone and cocoercive.

## Main declarations

- `proxPointIter`, `classResolvent_stronglyMonotoneClass_subset_lipschitzClass`,
  `not_classResolvent_stronglyMonotoneClass_subset_lipschitzClass_of_lt`,
  `exists_mem_zeroSet_tendsto_toWeakSpace_proxPointIter`,
  `existsUnique_zeroSet_and_tendsto_proxPointIter`
- `reflectedResolvent`, `reflectedResolventClass`,
  `ofFun_reflectedResolvent_mem_onSpace_of_isMaximalMonotone`,
  `douglasRachfordStep`, `douglasRachfordIter`, `douglasRachfordStep_eq_add_sub`,
  `mem_fixedPoints_douglasRachfordStep_iff`,
  `resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_douglasRachfordStep`,
  `nonempty_zeroSet_opAdd_iff_nonempty_fixedPoints_douglasRachfordStep`,
  `classSRG_reflectedResolventClass_monotoneClass`,
  `reflectedResolventClass_monotoneClass_subset_lipschitzClass`,
  `lipschitzWith_one_reflectedResolvent`, `isAveraged_half_douglasRachfordStep`,
  `exists_mem_fixedPoints_tendsto_toWeakSpace_douglasRachfordIter`
- `reflSmCocoRate`, `extremeReflComplex`,
  `reflectedResolventClass_inter_subset_lipschitzClass`,
  `not_reflectedResolventClass_inter_subset_lipschitzClass_of_lt`,
  `existsUnique_fixedPoints_douglasRachfordStep_of_sm_coco`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`):
- Section 4.3.2 (Equation (PP), Fact 8, Fact 9, lines 2856–2954):
  `proxPointIter`, `classResolvent_stronglyMonotoneClass_subset_lipschitzClass`,
  `not_classResolvent_stronglyMonotoneClass_subset_lipschitzClass_of_lt`,
  `exists_mem_zeroSet_tendsto_toWeakSpace_proxPointIter`,
  `existsUnique_zeroSet_and_tendsto_proxPointIter`.
- Section 4.3.3 (Equation (DR), Fact 10, Fact 11, Fact 12, lines 2958–3219; Appendix C,
  lines 6649–6998):
  `reflectedResolvent`, `reflectedResolventClass`,
  `ofFun_reflectedResolvent_mem_onSpace_of_isMaximalMonotone`,
  `douglasRachfordStep`, `douglasRachfordIter`, `douglasRachfordStep_eq_add_sub`,
  `mem_fixedPoints_douglasRachfordStep_iff`,
  `resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_douglasRachfordStep`,
  `nonempty_zeroSet_opAdd_iff_nonempty_fixedPoints_douglasRachfordStep`,
  `classSRG_reflectedResolventClass_monotoneClass`,
  `reflectedResolventClass_monotoneClass_subset_lipschitzClass`,
  `lipschitzWith_one_reflectedResolvent`, `isAveraged_half_douglasRachfordStep`,
  `exists_mem_fixedPoints_tendsto_toWeakSpace_douglasRachfordIter`,
  `reflSmCocoRate`, `extremeReflComplex`,
  `reflectedResolventClass_inter_subset_lipschitzClass`,
  `not_reflectedResolventClass_inter_subset_lipschitzClass_of_lt`,
  `existsUnique_fixedPoints_douglasRachfordStep_of_sm_coco`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal Real

universe u

/-! ### 1. Proximal Point Method -/

section ProximalPoint

/-- Proximal point iterate sequence $x^{k+1} = J_{\alpha A}(x^k)$ starting from `x₀`. -/
noncomputable def proxPointIter {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (α : ℝ) (A : H → Set H) (x₀ : H) (k : ℕ) : H :=
  (resolvent A α)^[k] x₀

/-- Definitional unfolding of `proxPointIter`. -/
theorem proxPointIter_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (α : ℝ) (A : H → Set H) (x₀ : H) (k : ℕ) :
    proxPointIter α A x₀ k = (resolvent A α)^[k] x₀ := rfl

/-- Initial iterate `proxPointIter α A x₀ 0 = x₀`. -/
@[simp, grind =] theorem proxPointIter_zero {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (α : ℝ) (A : H → Set H) (x₀ : H) : proxPointIter α A x₀ 0 = x₀ := rfl

/-- Recurrence step `proxPointIter α A x₀ (k + 1) = resolvent A α (proxPointIter α A x₀ k)`. -/
@[simp, grind =] theorem proxPointIter_succ {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (α : ℝ) (A : H → Set H) (x₀ : H) (k : ℕ) :
    proxPointIter α A x₀ (k + 1) = resolvent A α (proxPointIter α A x₀ k) := by
  rw [proxPointIter_def, Function.iterate_succ_apply', proxPointIter_def]

/-- For `0 < μ` and `0 < α`, the resolvent class `classResolvent α (stronglyMonotoneClass μ)` is
contained in `lipschitzClass (1 / (1 + α * μ))`. -/
theorem classResolvent_stronglyMonotoneClass_subset_lipschitzClass {μ α : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) :
    classResolvent α (stronglyMonotoneClass.{u} μ) ⊆ lipschitzClass.{u} (1 / (1 + α * μ)) := by
  have hpos : 0 < 1 + α * μ := by positivity
  rw [classResolvent_stronglyMonotoneClass hα]
  intro A hA
  rw [mem_cocoerciveClass_iff] at hA
  rw [mem_lipschitzClass_iff]
  simpa only [one_div] using hA.isSetLipschitz hpos

/-- Sharpness of `1 / (1 + α * μ)` on `classResolvent α (stronglyMonotoneClass μ)`: for `0 < μ`,
`0 < α`, and any `R' < 1 / (1 + α * μ)`, `classResolvent α (stronglyMonotoneClass μ)` is not
contained in `lipschitzClass R'`. -/
theorem not_classResolvent_stronglyMonotoneClass_subset_lipschitzClass_of_lt {μ α R' : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hR' : R' < 1 / (1 + α * μ)) :
    ¬ (classResolvent α (stronglyMonotoneClass.{u} μ) ⊆ lipschitzClass.{u} R') := by
  intro hsub
  have hpos : 0 < 1 + α * μ := by positivity
  have hmem_coc : ((1 / (1 + α * μ) : ℝ) : ℂ) ∈
      finiteClassSRG (cocoerciveClass.{u} (1 + α * μ)) := by
    rw [finiteClassSRG_cocoerciveClass hpos, Metric.mem_closedBall, dist_eq_norm]
    have hsub_eq : (((1 / (1 + α * μ) : ℝ) : ℂ) - ((2 * (1 + α * μ))⁻¹ : ℝ)) =
        (((2 * (1 + α * μ))⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp [hpos.ne']; ring
    rw [hsub_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmem_res : ((1 / (1 + α * μ) : ℝ) : ℂ) ∈
      finiteClassSRG (classResolvent α (stronglyMonotoneClass.{u} μ)) := by
    rwa [classResolvent_stronglyMonotoneClass hα]
  obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hmem_res
  obtain ⟨x, y, u, v, sgn, hu, hv, hxy, heq⟩ := mem_finiteSRG_iff.mp hzT
  have hdx : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hnorm_uv : ‖u - v‖ = (1 / (1 + α * μ)) * ‖x - y‖ := by
    have hn := congrArg norm heq
    rw [norm_srgPoint, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
    exact (div_eq_iff hdx.ne').mp hn.symm
  have hT_lip : T ∈ lipschitzClass.{u} R' := hsub hT
  rw [mem_lipschitzClass_iff] at hT_lip
  have hle := hT_lip hu hv
  rw [hnorm_uv] at hle
  linarith [mul_lt_mul_of_pos_right hR' hdx]

private lemma krasnoselskiiMann_const_one_eq_iterate {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (x₀ : F) (k : ℕ) : krasnoselskiiMann T (fun _ ↦ 1) x₀ k = T^[k] x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [krasnoselskiiMann_succ, sub_self, zero_smul, zero_add, one_smul, ih,
      Function.iterate_succ_apply']

/-- Weak convergence of the proximal point method: for a maximally monotone operator `A` on a real
Hilbert space with `(zeroSet A).Nonempty` and `0 < α`, the iterates `proxPointIter α A x₀ k`
converge weakly to a zero of `A`. -/
theorem exists_mem_zeroSet_tendsto_toWeakSpace_proxPointIter {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty)
    {α : ℝ} (hα : 0 < α) (x₀ : H) :
    ∃ xStar ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (proxPointIter α A x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hfirm := hA.isFirmlyNonexpansive_resolvent hα
  have hsqne := hfirm.isStronglyQuasiNonexpansive_one
  have hdemi := hfirm.isWeaklyDemiclosedAtZero
  have hfix_ne : (Function.fixedPoints (resolvent A α)).Nonempty := by
    rwa [hA.fixedPoints_resolvent hα]
  obtain ⟨xStar, ⟨hx_fix, hx_tend⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      hsqne hfix_ne hdemi (γ := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, by norm_num⟩)
      ⟨1, one_pos, fun _ ↦ by norm_num⟩ x₀
  rw [hA.fixedPoints_resolvent hα] at hx_fix
  refine ⟨xStar, hx_fix, hx_tend.congr fun k ↦ ?_⟩
  rw [krasnoselskiiMann_const_one_eq_iterate, proxPointIter_def]

private lemma dist_iterate_le_pow_of_contractingWith {H : Type*} [MetricSpace H]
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

/-- Exponential convergence of the proximal point method under strong monotonicity: if `A` is
maximally monotone and `μ`-strongly monotone (`0 < μ`) on a real Hilbert space and `0 < α`, then
`A` has a unique zero `xStar` and for every initial point `x₀ : H`, `proxPointIter α A x₀ k`
converges strongly to `xStar` at rate `(1 / (1 + α * μ)) ^ k`. -/
theorem existsUnique_zeroSet_and_tendsto_proxPointIter {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {μ : ℝ} (hμ : 0 < μ)
    (hstrong : IsSetStronglyMonotone μ A) {α : ℝ} (hα : 0 < α) :
    (∃! xStar : H, xStar ∈ zeroSet A) ∧
      ∃! xStar : H, xStar ∈ zeroSet A ∧
        ∀ x₀ : H,
          (∀ k : ℕ, ‖proxPointIter α A x₀ k - xStar‖ ≤ (1 / (1 + α * μ)) ^ k * ‖x₀ - xStar‖) ∧
          Tendsto (proxPointIter α A x₀) atTop (𝓝 xStar) := by
  have hcon := hA.contractingWith_resolvent_of_isSetStronglyMonotone hα hμ hstrong
  let xStar : H := hcon.fixedPoint (resolvent A α)
  have hx_fix : Function.IsFixedPt (resolvent A α) xStar := hcon.fixedPoint_isFixedPt
  have hx_zer : xStar ∈ zeroSet A := (hA.isFixedPt_resolvent_iff hα).mp hx_fix.eq
  have huniq : ∀ y : H, y ∈ zeroSet A → y = xStar := fun y hy ↦
    hcon.fixedPoint_unique ((hA.isFixedPt_resolvent_iff hα).mpr hy)
  have hconv : ∀ x₀ : H,
      (∀ k : ℕ, ‖proxPointIter α A x₀ k - xStar‖ ≤ (1 / (1 + α * μ)) ^ k * ‖x₀ - xStar‖) ∧
      Tendsto (proxPointIter α A x₀) atTop (𝓝 xStar) := fun x₀ ↦ by
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [proxPointIter_def, ← dist_eq_norm, ← dist_eq_norm]
      have h := dist_iterate_le_pow_of_contractingWith hcon x₀ hx_fix k
      have hK_eq : ((⟨(1 + α * μ)⁻¹, inv_nonneg.mpr (by positivity)⟩ : ℝ≥0) : ℝ) ^ k =
          (1 / (1 + α * μ)) ^ k := by simp [one_div]
      change dist ((resolvent A α)^[k] x₀) xStar ≤ _ at h
      rwa [← hK_eq]
    · change Tendsto (fun k ↦ (resolvent A α)^[k] x₀) atTop (𝓝 xStar)
      exact hcon.tendsto_iterate_fixedPoint x₀
  exact ⟨⟨xStar, hx_zer, huniq⟩, ⟨xStar, ⟨hx_zer, hconv⟩, fun y ⟨hy_zer, _⟩ ↦ huniq y hy_zer⟩⟩

end ProximalPoint

/-! ### 2. Douglas--Rachford Splitting and Reflected Resolvents -/

section DouglasRachfordDefs

/-- Reflected resolvent `R_{α A}(x) = 2 J_{α A}(x) - x`. -/
noncomputable def reflectedResolvent {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A : H → Set H) (α : ℝ) (x : H) : H :=
  (2 : ℝ) • resolvent A α x - x

/-- Definitional unfolding of `reflectedResolvent`. -/
theorem reflectedResolvent_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A : H → Set H) (α : ℝ) :
    reflectedResolvent A α = fun x ↦ (2 : ℝ) • resolvent A α x - x := rfl

/-- Pointwise evaluation formula for `reflectedResolvent`. -/
@[simp, grind =] theorem reflectedResolvent_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A : H → Set H) (α : ℝ) (x : H) :
    reflectedResolvent A α x = (2 : ℝ) • resolvent A α x - x := rfl

/-- Operator class of reflected resolvents `2 J_{α 𝒜} - I` for an operator class `𝒜`. -/
def reflectedResolventClass (α : ℝ) (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  classShiftId (-1) (classSmul 2 (classResolvent α 𝒜))

/-- Definitional unfolding of `reflectedResolventClass`. -/
theorem reflectedResolventClass_def (α : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    reflectedResolventClass α 𝒜 = classShiftId (-1) (classSmul 2 (classResolvent α 𝒜)) := rfl

/-- Fiber characterization of `reflectedResolventClass`. -/
theorem mem_onSpace_reflectedResolventClass_iff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α : ℝ} {𝒜 : Set HilbertOperator.{u}} {T : H → Set H} :
    T ∈ onSpace H (reflectedResolventClass α 𝒜) ↔
      ∃ A ∈ onSpace H 𝒜,
        opAdd (opSmul (-1 : ℝ) (ofFun id)) (opSmul 2 (setResolvent A α)) = T := by
  rw [reflectedResolventClass_def, mem_onSpace_classShiftId_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [mem_onSpace_classSmul_iff] at hB
    obtain ⟨C, hC, rfl⟩ := hB
    rw [mem_onSpace_classResolvent_iff] at hC
    obtain ⟨A, hA, rfl⟩ := hC
    exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    refine ⟨opSmul 2 (setResolvent A α), ?_, rfl⟩
    rw [mem_onSpace_classSmul_iff]
    refine ⟨setResolvent A α, ?_, rfl⟩
    rw [mem_onSpace_classResolvent_iff]
    exact ⟨A, hA, rfl⟩

/-- Single-valued reflected resolvent membership in `onSpace H (reflectedResolventClass α 𝒜)` when
`A ∈ onSpace H 𝒜` is maximally monotone and `0 < α`. -/
theorem ofFun_reflectedResolvent_mem_onSpace_of_isMaximalMonotone {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {𝒜 : Set HilbertOperator.{u}} {A : H → Set H} (hAmax : IsMaximalMonotone A)
    (hA : A ∈ onSpace H 𝒜) {α : ℝ} (hα : 0 < α) :
    ofFun (reflectedResolvent A α) ∈ onSpace H (reflectedResolventClass α 𝒜) := by
  rw [mem_onSpace_reflectedResolventClass_iff]
  refine ⟨A, hA, ?_⟩
  rw [hAmax.setResolvent_eq_ofFun_resolvent hα, opSmul_ofFun, opSmul_ofFun, opAdd_ofFun]
  congr 1; funext x
  simp only [id_eq, neg_one_smul, reflectedResolvent_apply]
  abel

/-- Douglas--Rachford splitting step
`T_{DR}(z) = (1 / 2) z + (1 / 2) R_{α A}(R_{α B}(z))`. -/
noncomputable def douglasRachfordStep {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) (z : H) : H :=
  (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • reflectedResolvent A α (reflectedResolvent B α z)

/-- Definitional unfolding of `douglasRachfordStep`. -/
theorem douglasRachfordStep_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) :
    douglasRachfordStep α A B =
      fun z ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • reflectedResolvent A α (reflectedResolvent B α z) :=
  rfl

/-- Pointwise evaluation formula for `douglasRachfordStep`. -/
@[simp, grind =] theorem douglasRachfordStep_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) (z : H) :
    douglasRachfordStep α A B z =
      (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • reflectedResolvent A α (reflectedResolvent B α z) := rfl

/-- Douglas--Rachford iterate sequence $z^{k+1} = T_{DR}(z^k)$ starting from `z₀`. -/
noncomputable def douglasRachfordIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) (z₀ : H) (k : ℕ) : H :=
  (douglasRachfordStep α A B)^[k] z₀

/-- Definitional unfolding of `douglasRachfordIter`. -/
theorem douglasRachfordIter_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) (z₀ : H) (k : ℕ) :
    douglasRachfordIter α A B z₀ k = (douglasRachfordStep α A B)^[k] z₀ := rfl

/-- Initial iterate `douglasRachfordIter α A B z₀ 0 = z₀`. -/
@[simp, grind =] theorem douglasRachfordIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) (z₀ : H) : douglasRachfordIter α A B z₀ 0 = z₀ := rfl

/-- Recurrence step `douglasRachfordIter α A B z₀ (k + 1) = douglasRachfordStep α A B (...)`. -/
@[simp, grind =] theorem douglasRachfordIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) (z₀ : H) (k : ℕ) :
    douglasRachfordIter α A B z₀ (k + 1) =
      douglasRachfordStep α A B (douglasRachfordIter α A B z₀ k) := by
  rw [douglasRachfordIter_def, Function.iterate_succ_apply', douglasRachfordIter_def]

end DouglasRachfordDefs

section DouglasRachfordFixedPoints

/-- Alternative three-step algebraic formula for `douglasRachfordStep α A B z`:
setting `xB = resolvent B α z` and `xA = resolvent A α (2 • xB - z)`,
`douglasRachfordStep α A B z = z + xA - xB`. -/
theorem douglasRachfordStep_eq_add_sub {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : ℝ) (A B : H → Set H) (z : H) :
    douglasRachfordStep α A B z =
      z + resolvent A α ((2 : ℝ) • resolvent B α z - z) - resolvent B α z := by
  rw [douglasRachfordStep_apply, reflectedResolvent_apply, reflectedResolvent_apply]
  module

/-- Fixed points of `douglasRachfordStep α A B` coincide with points `z` where
`resolvent A α (2 • resolvent B α z - z) = resolvent B α z`. -/
theorem mem_fixedPoints_douglasRachfordStep_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {α : ℝ} {A B : H → Set H} {z : H} :
    z ∈ Function.fixedPoints (douglasRachfordStep α A B) ↔
      resolvent A α ((2 : ℝ) • resolvent B α z - z) = resolvent B α z := by
  rw [Function.mem_fixedPoints_iff, douglasRachfordStep_eq_add_sub]
  constructor
  · intro hz
    have hdiff : resolvent A α ((2 : ℝ) • resolvent B α z - z) - resolvent B α z = 0 := by
      calc resolvent A α ((2 : ℝ) • resolvent B α z - z) - resolvent B α z
          = (z + resolvent A α ((2 : ℝ) • resolvent B α z - z) - resolvent B α z) - z := by abel
        _ = 0 := by rw [hz, sub_self]
    exact sub_eq_zero.mp hdiff
  · intro h
    rw [h, add_sub_cancel_right]

/-- Fixed-point to zero-set correspondence for Douglas--Rachford: if `zStar` is a fixed point of
`douglasRachfordStep α A B` (`0 < α`, maximally monotone `A`, `B`), then
`resolvent B α zStar ∈ zeroSet (opAdd A B)`. -/
theorem resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_douglasRachfordStep {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α : ℝ} (hα : 0 < α) {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    {zStar : H} (hz : zStar ∈ Function.fixedPoints (douglasRachfordStep α A B)) :
    resolvent B α zStar ∈ zeroSet (opAdd A B) := by
  have heq := mem_fixedPoints_douglasRachfordStep_iff.mp hz
  set x := resolvent B α zStar
  have huB : α⁻¹ • (zStar - x) ∈ B x := hB.sub_resolvent_mem hα zStar
  have huA : α⁻¹ • (((2 : ℝ) • x - zStar) - x) ∈ A x := by
    have hmem := hA.sub_resolvent_mem hα ((2 : ℝ) • x - zStar)
    rwa [heq] at hmem
  have hneg : ((2 : ℝ) • x - zStar) - x = -(zStar - x) := by module
  rw [hneg, smul_neg] at huA
  exact ⟨-(α⁻¹ • (zStar - x)), huA, α⁻¹ • (zStar - x), huB, neg_add_cancel _⟩

/-- Existence of a zero of `A + B` is equivalent to existence of a fixed point of
`douglasRachfordStep α A B`. -/
theorem nonempty_zeroSet_opAdd_iff_nonempty_fixedPoints_douglasRachfordStep {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α : ℝ} (hα : 0 < α) {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    (zeroSet (opAdd A B)).Nonempty ↔
      (Function.fixedPoints (douglasRachfordStep α A B)).Nonempty := by
  refine ⟨?_, fun ⟨zStar, hz⟩ ↦
    ⟨resolvent B α zStar,
      resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_douglasRachfordStep hα hA hB hz⟩⟩
  rintro ⟨x, uA, huA, uB, huB, hsum⟩
  have huA_neg : uA = -uB := eq_neg_of_add_eq_zero_left hsum
  let z := x + α • uB
  have hBx : resolvent B α z = x := ((hB.eq_resolvent_iff hα).mpr ⟨uB, huB, rfl⟩).symm
  have hAx : resolvent A α ((2 : ℝ) • x - z) = x := by
    refine ((hA.eq_resolvent_iff hα).mpr ⟨uA, huA, ?_⟩).symm
    dsimp only [z]; rw [huA_neg]; module
  refine ⟨z, mem_fixedPoints_douglasRachfordStep_iff.mpr ?_⟩
  rw [hBx, hAx]

end DouglasRachfordFixedPoints

section ReflectedClassTheory

/-- Exact SRG of `reflectedResolventClass α monotoneClass` is the closed unit disk `Disk(0, 1)`. -/
theorem classSRG_reflectedResolventClass_monotoneClass {α : ℝ} (hα : 0 < α) :
    classSRG (reflectedResolventClass.{u} α monotoneClass.{u}) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) 1 := by
  rw [reflectedResolventClass_def, classSRG_classShiftId, classSRG_classSmul two_ne_zero,
    classSRG_classResolvent_monotoneClass hα]
  ext z; induction z using OnePoint.rec with
  | infty =>
    simp only [OnePoint.mem_addComplexSet_iff, OnePoint.mem_smulRealSet_iff, Set.mem_image,
      OnePoint.coe_ne_infty, and_false, exists_false, iff_false]
    rintro ⟨w, ⟨y, ⟨c, _, hc⟩, hwy⟩, hzw⟩
    induction y using OnePoint.rec with
    | infty => exact OnePoint.coe_ne_infty c hc
    | coe c' =>
      rw [OnePoint.extSmulReal_coe] at hwy
      rw [← hwy, OnePoint.extAddComplex_coe] at hzw
      exact OnePoint.coe_ne_infty _ hzw
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff, OnePoint.coe_mem_smulRealSet_iff two_ne_zero]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_eq_norm, sub_zero, Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add]
    have heq : (2⁻¹ : ℝ) • (w + 1) - ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℝ) • w := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    constructor <;> intro h <;> linarith

/-- Containment `reflectedResolventClass α monotoneClass ⊆ lipschitzClass 1` via SRG-fullness. -/
theorem reflectedResolventClass_monotoneClass_subset_lipschitzClass {α : ℝ} (hα : 0 < α) :
    reflectedResolventClass.{u} α monotoneClass.{u} ⊆ lipschitzClass.{u} 1 := by
  intro T hT
  refine (isSRGFull_lipschitzClass zero_le_one T).mpr ?_
  rw [classSRG_lipschitzClass zero_le_one, ← classSRG_reflectedResolventClass_monotoneClass hα]
  exact srg_subset_classSRG hT

/-- For a maximally monotone operator `A` on a real Hilbert space and `0 < α`, the reflected
resolvent `reflectedResolvent A α` is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_reflectedResolvent {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {α : ℝ} (hα : 0 < α) :
    LipschitzWith 1 (reflectedResolvent A α) := by
  have hmem := ofFun_reflectedResolvent_mem_onSpace_of_isMaximalMonotone hA
    (mem_onSpace_iff.mpr (mem_monotoneClass_iff.mpr hA.isSetMonotone)) hα
  have hsub := reflectedResolventClass_monotoneClass_subset_lipschitzClass.{u} hα hmem
  change ofFun (reflectedResolvent A α) ∈ onSpace H (lipschitzClass.{u} 1) at hsub
  rw [mem_onSpace_iff, mem_lipschitzClass_iff] at hsub
  exact isSetLipschitz_ofFun_iff.mp hsub

/-- For maximally monotone operators `A, B` on a real Hilbert space and `0 < α`,
`douglasRachfordStep α A B` is `(1 / 2)`-averaged. -/
theorem isAveraged_half_douglasRachfordStep {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α : ℝ} (hα : 0 < α) {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    IsAveraged (1 / 2) (douglasRachfordStep α A B) := by
  refine ⟨by norm_num, fun z ↦ reflectedResolvent A α (reflectedResolvent B α z), ?_, fun z ↦ ?_⟩
  · have hcomp := (lipschitzWith_one_reflectedResolvent hA hα).comp
      (lipschitzWith_one_reflectedResolvent hB hα)
    rw [one_mul] at hcomp
    exact hcomp
  · rw [douglasRachfordStep_apply, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]

/-- Weak convergence of Douglas--Rachford splitting: for maximally monotone operators `A, B` on a
real Hilbert space with `(zeroSet (opAdd A B)).Nonempty` and `0 < α`, the iterates
`douglasRachfordIter α A B z₀ k` converge weakly to a fixed point `zStar` whose shadow
`resolvent B α zStar` lies in `zeroSet (opAdd A B)`. -/
theorem exists_mem_fixedPoints_tendsto_toWeakSpace_douglasRachfordIter {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α : ℝ} (hα : 0 < α) {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hzer : (zeroSet (opAdd A B)).Nonempty) (z₀ : H) :
    ∃ zStar ∈ Function.fixedPoints (douglasRachfordStep α A B),
      resolvent B α zStar ∈ zeroSet (opAdd A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (douglasRachfordIter α A B z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  have havg := isAveraged_half_douglasRachfordStep hα hA hB
  have hsqne := havg.isStronglyQuasiNonexpansive
  have hdemi := havg.isWeaklyDemiclosedAtZero
  have hfix : (Function.fixedPoints (douglasRachfordStep α A B)).Nonempty :=
    (nonempty_zeroSet_opAdd_iff_nonempty_fixedPoints_douglasRachfordStep hα hA hB).mp hzer
  obtain ⟨zStar, ⟨hz_fix, hz_tend⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      hsqne hfix hdemi (γ := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, by norm_num⟩)
      ⟨1, one_pos, fun _ ↦ by norm_num⟩ z₀
  refine ⟨zStar, hz_fix,
    resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_douglasRachfordStep hα hA hB hz_fix,
    hz_tend.congr fun k ↦ ?_⟩
  rw [krasnoselskiiMann_const_one_eq_iterate, douglasRachfordIter_def]

end ReflectedClassTheory

/-! ### 3. Tight Reflected Resolvent Bound on `ℳ_μ ∩ 𝒞_β` -/

section ReflSmCoco

/-- Tight Lipschitz constant of the reflected resolvent on
`stronglyMonotoneClass μ ∩ cocoerciveClass β`:
`reflSmCocoRate μ β α = √(1 - 4 α μ / (1 + 2 α μ + α² μ / β))`. -/
noncomputable def reflSmCocoRate (μ β α : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * α * μ / (1 + 2 * α * μ + α ^ 2 * μ / β))

/-- Definitional unfolding of `reflSmCocoRate`. -/
theorem reflSmCocoRate_def (μ β α : ℝ) :
    reflSmCocoRate μ β α =
      Real.sqrt (1 - 4 * α * μ / (1 + 2 * α * μ + α ^ 2 * μ / β)) := rfl

private lemma reflSmCocoRate_radicand_identity {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 ≤ μ)
    (hα : 0 ≤ α) :
    1 - 4 * α * μ / (1 + 2 * α * μ + α ^ 2 * μ / β) =
      ((1 - α ^ 2 * μ / β) ^ 2 + 4 * α ^ 2 * (1 - μ * β) * μ / β) /
        (1 + 2 * α * μ + α ^ 2 * μ / β) ^ 2 := by
  have hd : 1 + 2 * α * μ + α ^ 2 * μ / β ≠ 0 := by positivity
  field_simp [hβ.ne', hd]
  ring

/-- Positivity of `1 - 4 α μ / (1 + 2 α μ + α² μ / β)` for `0 < β`, `0 < μ < 1 / β`, `0 < α`. -/
theorem one_sub_reflSmCoco_pos {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β)
    (hα : 0 < α) :
    0 < 1 - 4 * α * μ / (1 + 2 * α * μ + α ^ 2 * μ / β) := by
  have hdenom : 0 < 1 + 2 * α * μ + α ^ 2 * μ / β := by positivity
  have h1μβ : 0 < 1 - μ * β := by
    have : μ * β < 1 := (lt_div_iff₀ hβ).mp hμβ
    linarith
  have hnum : 0 < (1 - α ^ 2 * μ / β) ^ 2 + 4 * α ^ 2 * (1 - μ * β) * μ / β := by
    have hterm2 : 0 < 4 * α ^ 2 * (1 - μ * β) * μ / β := by positivity
    linarith [sq_nonneg (1 - α ^ 2 * μ / β)]
  rw [reflSmCocoRate_radicand_identity hβ hμ.le hα.le]
  exact div_pos hnum (sq_pos_of_pos hdenom)

/-- Positivity of `reflSmCocoRate μ β α` for `0 < β`, `0 < μ < 1 / β`, `0 < α`. -/
theorem reflSmCocoRate_pos {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β)
    (hα : 0 < α) : 0 < reflSmCocoRate μ β α :=
  Real.sqrt_pos.mpr (one_sub_reflSmCoco_pos hβ hμ hμβ hα)

/-- Strict contraction `reflSmCocoRate μ β α < 1` for `0 < β`, `0 < μ < 1 / β`, `0 < α`. -/
theorem reflSmCocoRate_lt_one {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hα : 0 < α) :
    reflSmCocoRate μ β α < 1 := by
  have hdenom : 0 < 1 + 2 * α * μ + α ^ 2 * μ / β := by positivity
  have hpos_term : 0 < 4 * α * μ / (1 + 2 * α * μ + α ^ 2 * μ / β) := by positivity
  rw [reflSmCocoRate_def, Real.sqrt_lt' one_pos]
  linarith

private lemma mem_finiteClassSRG_reflectedResolvent_inter_iff {μ β α : ℝ}
    (hβ : 0 < β) (hα : 0 < α) {w : ℂ} :
    w ∈ finiteClassSRG (reflectedResolventClass.{u} α
        (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)) ↔
      w ≠ -1 ∧
        let q : ℂ := ((2 : ℂ) / (w + 1) - 1) / (α : ℂ)
        μ ≤ q.re ∧ β * ‖q‖ ^ 2 ≤ q.re := by
  have hsrgr : classSRG (reflectedResolventClass.{u} α
      (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)) =
      OnePoint.addComplexSet (-1) (OnePoint.smulRealSet 2
        (OnePoint.invSet (OnePoint.addComplexSet 1 (OnePoint.smulRealSet α
          (classSRG (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)))))) := by
    rw [reflectedResolventClass_def, classSRG_classShiftId, classSRG_classSmul two_ne_zero,
      classSRG_classResolvent hα.ne', Complex.ofReal_neg, Complex.ofReal_one]
  change ((w : ℂ) : OnePoint ℂ) ∈ classSRG _ ↔ _
  rw [hsrgr, OnePoint.coe_mem_addComplexSet_iff, OnePoint.coe_mem_smulRealSet_iff two_ne_zero,
    OnePoint.mem_invSet_iff]
  have hval : ((2⁻¹ : ℝ) • (w - (-1 : ℂ))) = (w + 1) / 2 := by
    rw [Complex.real_smul]; push_cast; ring
  rw [hval]
  rcases eq_or_ne w (-1) with rfl | hw
  · simp only [neg_add_cancel, zero_div, OnePoint.extInv_zero, OnePoint.mem_addComplexSet_iff,
      OnePoint.mem_smulRealSet_iff, ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨z, ⟨y, hy, rfl⟩, heq⟩
    have hinf : y = OnePoint.infty := by
      induction y using OnePoint.rec with
      | infty => rfl
      | coe c => simp at heq
    subst hinf
    rw [classSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
        (isSRGFull_cocoerciveClass hβ),
      classSRG_cocoerciveClass hβ, Set.mem_inter_iff] at hy
    obtain ⟨_, ⟨c, _, hc⟩⟩ := hy
    exact OnePoint.coe_ne_infty c hc
  · have hne0 : (w + 1) / 2 ≠ 0 :=
      div_ne_zero (fun h ↦ hw (eq_neg_of_add_eq_zero_left h)) two_ne_zero
    rw [OnePoint.extInv_coe_of_ne_zero hne0, OnePoint.coe_mem_addComplexSet_iff,
      OnePoint.coe_mem_smulRealSet_iff hα.ne']
    have hq_eq : (α⁻¹ : ℝ) • (((w + 1) / 2)⁻¹ - ((1 : ℝ) : ℂ)) =
        ((2 : ℂ) / (w + 1) - 1) / (α : ℂ) := by
      rw [Complex.real_smul, inv_div]; push_cast; ring
    change ((α⁻¹ • (((w + 1) / 2)⁻¹ - ((1 : ℝ) : ℂ)) : ℂ) : OnePoint ℂ) ∈ classSRG _ ↔ _
    rw [hq_eq]
    change (((2 : ℂ) / (w + 1) - 1) / (α : ℂ)) ∈ finiteClassSRG _ ↔ _
    rw [finiteClassSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
        (isSRGFull_cocoerciveClass hβ),
      Set.mem_inter_iff, finiteClassSRG_stronglyMonotoneClass, finiteClassSRG_cocoerciveClass hβ]
    have hball_iff : ∀ q : ℂ, q ∈ Metric.closedBall (((2 * β)⁻¹ : ℝ) : ℂ) (2 * β)⁻¹ ↔
        β * ‖q‖ ^ 2 ≤ q.re := fun q ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm,
        ← sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr (by positivity)),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero]
      have hid : (q.re - (2 * β)⁻¹) * (q.re - (2 * β)⁻¹) + q.im * q.im - ((2 * β)⁻¹) ^ 2 =
          (q.re * q.re + q.im * q.im) - β⁻¹ * q.re := by
        field_simp [hβ.ne']; ring
      constructor <;> intro h
      · have h1 : q.re * q.re + q.im * q.im ≤ β⁻¹ * q.re := by linarith [hid]
        have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h2
      · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
        rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h1
        linarith [hid]
    rw [Set.mem_ofPred_eq, hball_iff]
    exact ⟨fun h ↦ ⟨hw, h⟩, fun ⟨_, h⟩ ↦ h⟩

private lemma cayley_cocoercive_closedBall_iff {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    {w : ℂ} (hw : w ≠ -1) :
    β * ‖((2 : ℂ) / (w + 1) - 1) / (α : ℂ)‖ ^ 2 ≤
        (((2 : ℂ) / (w + 1) - 1) / (α : ℂ)).re ↔
      w ∈ Metric.closedBall (((β / (α + β) : ℝ) : ℂ)) (α / (α + β)) := by
  have hαβ : 0 < α + β := by positivity
  have hw1 : w + 1 ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
  have hw1_nsq : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.mpr hw1
  have hq_simp : ((2 : ℂ) / (w + 1) - 1) / (α : ℂ) = ((1 - w) / (w + 1)) / (α : ℂ) := by
    congr 1; field_simp [hw1]; ring
  have hnorm_sq : ‖((2 : ℂ) / (w + 1) - 1) / (α : ℂ)‖ ^ 2 =
      ((1 - w.re) ^ 2 + w.im ^ 2) / (α ^ 2 * Complex.normSq (w + 1)) := by
    rw [hq_simp, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le,
      div_pow, div_pow, ← Complex.normSq_eq_norm_sq (1 - w),
      ← Complex.normSq_eq_norm_sq (w + 1)]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub, neg_mul, sq]
    have hnsq_ne : Complex.normSq (w + 1) ≠ 0 := hw1_nsq.ne'
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, add_zero] at hnsq_ne ⊢
    field_simp [hα.ne', hnsq_ne]
  have hre_calc : (((2 : ℂ) / (w + 1) - 1) / (α : ℂ)).re =
      (1 - (w.re ^ 2 + w.im ^ 2)) / (α * Complex.normSq (w + 1)) := by
    have hdiv : (2 : ℂ) / (w + 1) =
        (2 * starRingEnd ℂ (w + 1)) / (Complex.normSq (w + 1) : ℂ) := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
      simp [Complex.ofReal_pow, div_eq_mul_inv, mul_assoc]
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, hdiv, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.conj_re, Complex.add_re, Complex.one_re,
      Complex.im_ofNat, Complex.conj_im, Complex.add_im, Complex.one_im, add_zero, zero_mul,
      sub_zero, Complex.normSq_apply, sq]
    set nsq : ℝ := (w.re + 1) * (w.re + 1) + w.im * w.im
    have hnsq_ne : nsq ≠ 0 := by simpa [nsq, Complex.normSq_apply] using hw1_nsq.ne'
    change (2 * (w.re + 1) / nsq - 1) / α = (1 - (w.re * w.re + w.im * w.im)) / (α * nsq)
    have hnum_eq : 2 * (w.re + 1) - nsq = 1 - (w.re * w.re + w.im * w.im) := by dsimp [nsq]; ring
    rw [← hnum_eq]
    field_simp [hα.ne', hnsq_ne]
  rw [hnorm_sq, hre_calc]
  have hdiv_iff : β * (((1 - w.re) ^ 2 + w.im ^ 2) / (α ^ 2 * Complex.normSq (w + 1))) ≤
      (1 - (w.re ^ 2 + w.im ^ 2)) / (α * Complex.normSq (w + 1)) ↔
      β * ((1 - w.re) ^ 2 + w.im ^ 2) ≤ α * (1 - (w.re ^ 2 + w.im ^ 2)) := by
    have hden1 : 0 < α ^ 2 * Complex.normSq (w + 1) := mul_pos (sq_pos_of_pos hα) hw1_nsq
    rw [mul_div_assoc', div_le_div_iff₀ hden1 (mul_pos hα hw1_nsq)]
    have hl : β * ((1 - w.re) ^ 2 + w.im ^ 2) * (α * Complex.normSq (w + 1)) =
        (α * Complex.normSq (w + 1)) * (β * ((1 - w.re) ^ 2 + w.im ^ 2)) := by ring
    have hr : (1 - (w.re ^ 2 + w.im ^ 2)) * (α ^ 2 * Complex.normSq (w + 1)) =
        (α * Complex.normSq (w + 1)) * (α * (1 - (w.re ^ 2 + w.im ^ 2))) := by ring
    rw [hl, hr, mul_le_mul_iff_right₀ (mul_pos hα hw1_nsq)]
  rw [hdiv_iff, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (div_nonneg hα.le hαβ.le),
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  have hid : (α + β) * ((w.re - β / (α + β)) * (w.re - β / (α + β)) +
      w.im * w.im - (α / (α + β)) ^ 2) =
      β * ((1 - w.re) ^ 2 + w.im ^ 2) - α * (1 - (w.re ^ 2 + w.im ^ 2)) := by
    field_simp [hαβ.ne']; ring
  constructor <;> intro h
  · have := nonpos_of_mul_nonpos_right (by rw [hid]; linarith) hαβ
    linarith
  · have : β * ((1 - w.re) ^ 2 + w.im ^ 2) - α * (1 - (w.re ^ 2 + w.im ^ 2)) ≤ 0 := by
      rw [← hid]; exact mul_nonpos_of_nonneg_of_nonpos hαβ.le (by linarith)
    linarith

private lemma mem_finiteClassSRG_reflectedResolvent_inter_disks_iff {μ β α : ℝ}
    (hβ : 0 < β) (hμ : 0 ≤ μ) (hα : 0 < α) {w : ℂ} :
    w ∈ finiteClassSRG (reflectedResolventClass.{u} α
        (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)) ↔
      w ∈ Metric.closedBall (((-α * μ / (1 + α * μ) : ℝ) : ℂ)) (1 / (1 + α * μ)) ∧
      w ∈ Metric.closedBall (((β / (α + β) : ℝ) : ℂ)) (α / (α + β)) := by
  rw [mem_finiteClassSRG_reflectedResolvent_inter_iff hβ hα]
  have h1αμ : 0 < 1 + α * μ := by positivity
  have hαβ : 0 < α + β := by positivity
  have hw_ball2_ne : w ∈ Metric.closedBall (((β / (α + β) : ℝ) : ℂ)) (α / (α + β)) → w ≠ -1 := by
    intro h hneg
    rw [hneg, Metric.mem_closedBall, dist_eq_norm] at h
    have hsub : (-1 : ℂ) - ((β / (α + β) : ℝ) : ℂ) =
        (((-(α + 2 * β) / (α + β) : ℝ) : ℂ)) := by
      have hreal : (-1 : ℝ) - β / (α + β) = -(α + 2 * β) / (α + β) := by
        field_simp [hαβ.ne']; ring
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_sub, hreal]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (div_neg_of_neg_of_pos (by linarith) hαβ)] at h
    have hneg_num : -(-(α + 2 * β) / (α + β)) = (α + 2 * β) / (α + β) := by ring
    rw [hneg_num, div_le_div_iff_of_pos_right hαβ] at h
    linarith
  have h_re_iff : ∀ (hw : w ≠ -1),
      (μ ≤ (((2 : ℂ) / (w + 1) - 1) / (α : ℂ)).re ↔
        w ∈ Metric.closedBall (((-α * μ / (1 + α * μ) : ℝ) : ℂ)) (1 / (1 + α * μ))) := by
    intro hw
    have hw1 : w + 1 ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
    have hw1_nsq : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.mpr hw1
    have hre_calc : (((2 : ℂ) / (w + 1) - 1) / (α : ℂ)).re =
        (2 * (w.re + 1) - ((w.re + 1) ^ 2 + w.im ^ 2)) / (α * Complex.normSq (w + 1)) := by
      have hdiv : (2 : ℂ) / (w + 1) =
          (2 * starRingEnd ℂ (w + 1)) / (Complex.normSq (w + 1) : ℂ) := by
        rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
        simp [Complex.ofReal_pow, div_eq_mul_inv, mul_assoc]
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, hdiv, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.conj_re, Complex.add_re, Complex.one_re,
        Complex.im_ofNat, Complex.conj_im, Complex.add_im, Complex.one_im, add_zero, zero_mul,
        sub_zero, Complex.normSq_apply, sq]
      set nsq : ℝ := (w.re + 1) * (w.re + 1) + w.im * w.im
      have hnsq_ne : nsq ≠ 0 := by simpa [nsq, Complex.normSq_apply] using hw1_nsq.ne'
      change (2 * (w.re + 1) / nsq - 1) / α = (2 * (w.re + 1) - nsq) / (α * nsq)
      field_simp [hα.ne', hnsq_ne]
    rw [hre_calc, le_div_iff₀ (mul_pos hα hw1_nsq), Metric.mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (div_nonneg zero_le_one h1αμ.le),
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, add_zero]
    have hid : (1 + α * μ) * ((w.re - -α * μ / (1 + α * μ)) * (w.re - -α * μ / (1 + α * μ)) +
        w.im * w.im - (1 / (1 + α * μ)) ^ 2) =
        α * μ * ((w.re + 1) * (w.re + 1) + w.im * w.im) -
          (2 * (w.re + 1) - ((w.re + 1) ^ 2 + w.im * w.im)) := by
      set d : ℝ := 1 + α * μ
      have hd : d ≠ 0 := h1αμ.ne'
      have hsub : w.re - -α * μ / d = (d * w.re + α * μ) / d := by
        field_simp [hd]; ring
      rw [hsub]
      calc d * (((d * w.re + α * μ) / d) * ((d * w.re + α * μ) / d) +
            w.im * w.im - (1 / d) ^ 2)
          = ((d * w.re + α * μ) ^ 2 + d ^ 2 * w.im ^ 2 - 1) / d := by
              field_simp [hd]
        _ = (d * (α * μ * ((w.re + 1) * (w.re + 1) + w.im * w.im) -
              (2 * (w.re + 1) - ((w.re + 1) ^ 2 + w.im * w.im)))) / d := by
              congr 1; dsimp [d]; ring
        _ = α * μ * ((w.re + 1) * (w.re + 1) + w.im * w.im) -
              (2 * (w.re + 1) - ((w.re + 1) ^ 2 + w.im * w.im)) :=
              mul_div_cancel_left₀ _ hd
    constructor <;> intro h
    · have hnonpos :
          (1 + α * μ) * ((w.re - -α * μ / (1 + α * μ)) * (w.re - -α * μ / (1 + α * μ)) +
            w.im * w.im - (1 / (1 + α * μ)) ^ 2) ≤ 0 := by
        rw [hid]; linarith
      have := nonpos_of_mul_nonpos_right hnonpos h1αμ
      linarith
    · have hnonpos : α * μ * ((w.re + 1) * (w.re + 1) + w.im * w.im) -
          (2 * (w.re + 1) - ((w.re + 1) ^ 2 + w.im * w.im)) ≤ 0 := by
        rw [← hid]
        exact mul_nonpos_of_nonneg_of_nonpos h1αμ.le (by linarith)
      linarith
  refine ⟨fun ⟨hw, h1, h2⟩ ↦ ⟨(h_re_iff hw).mp h1,
    (cayley_cocoercive_closedBall_iff hβ hα hw).mp h2⟩, ?_⟩
  rintro ⟨h1, h2⟩
  have hw := hw_ball2_ne h2
  exact ⟨hw, (h_re_iff hw).mpr h1, (cayley_cocoercive_closedBall_iff hβ hα hw).mpr h2⟩

/-- For `0 < β`, `0 < μ < 1 / β`, and `0 < α`,
`reflectedResolventClass α (stronglyMonotoneClass μ ∩ cocoerciveClass β)` is contained in
`lipschitzClass (reflSmCocoRate μ β α)`. -/
theorem reflectedResolventClass_inter_subset_lipschitzClass {μ β α : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : 0 < α) :
    reflectedResolventClass.{u} α (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) ⊆
      lipschitzClass.{u} (reflSmCocoRate μ β α) := by
  have h1αμ : 0 < 1 + α * μ := by positivity
  have hαβ : 0 < α + β := by positivity
  have hrate_nn : 0 ≤ reflSmCocoRate μ β α := Real.sqrt_nonneg _
  have hrate_sq : reflSmCocoRate μ β α ^ 2 = 1 - 4 * α * μ / (1 + 2 * α * μ + α ^ 2 * μ / β) :=
    Real.sq_sqrt (one_sub_reflSmCoco_pos hβ hμ hμβ hα).le
  intro T hT
  refine (isSRGFull_lipschitzClass hrate_nn T).mpr ?_
  intro ζ hζ
  induction ζ using OnePoint.rec with
  | infty =>
    exfalso
    have hinf_mem : OnePoint.infty ∈ classSRG (reflectedResolventClass.{u} α
        (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)) :=
      srg_subset_classSRG hT hζ
    have hmono_sub : stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β ⊆ monotoneClass.{u} :=
      fun A ⟨h1, _⟩ ↦ (mem_stronglyMonotoneClass_iff.mp h1).isSetMonotone hμ.le
    have hrefl_sub : reflectedResolventClass.{u} α
        (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) ⊆
        reflectedResolventClass.{u} α monotoneClass.{u} := by
      rintro X ⟨Y, ⟨Z, ⟨W, hW, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨W, hmono_sub hW, rfl⟩, rfl⟩, rfl⟩
    have hinf_mono := classSRG_mono hrefl_sub hinf_mem
    rw [classSRG_reflectedResolventClass_monotoneClass hα] at hinf_mono
    rcases hinf_mono with ⟨c, _, hc⟩
    exact OnePoint.coe_ne_infty c hc
  | coe w =>
    have hw_mem : w ∈ finiteClassSRG (reflectedResolventClass.{u} α
        (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)) :=
      srg_subset_classSRG hT hζ
    rw [mem_finiteClassSRG_reflectedResolvent_inter_disks_iff hβ hμ.le hα] at hw_mem
    obtain ⟨h1, h2⟩ := hw_mem
    rw [Metric.mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (div_nonneg zero_le_one h1αμ.le),
      ← Complex.normSq_eq_norm_sq] at h1
    rw [Metric.mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (div_nonneg hα.le hαβ.le),
      ← Complex.normSq_eq_norm_sq] at h2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero] at h1 h2
    have hnsq1 : w.re ^ 2 + w.im ^ 2 + 2 * (α * μ / (1 + α * μ)) * w.re +
        (α * μ / (1 + α * μ)) ^ 2 ≤ (1 / (1 + α * μ)) ^ 2 := by
      have heq : (w.re - -α * μ / (1 + α * μ)) * (w.re - -α * μ / (1 + α * μ)) + w.im * w.im =
          w.re ^ 2 + w.im ^ 2 + 2 * (α * μ / (1 + α * μ)) * w.re +
            (α * μ / (1 + α * μ)) ^ 2 := by ring
      linarith [h1, heq]
    have hnsq2 : w.re ^ 2 + w.im ^ 2 - 2 * (β / (α + β)) * w.re + (β / (α + β)) ^ 2 ≤
        (α / (α + β)) ^ 2 := by
      have heq : (w.re - β / (α + β)) * (w.re - β / (α + β)) + w.im * w.im =
          w.re ^ 2 + w.im ^ 2 - 2 * (β / (α + β)) * w.re + (β / (α + β)) ^ 2 := by ring
      linarith [h2, heq]
    have hcomb : (β / (α + β)) * (w.re ^ 2 + w.im ^ 2 + 2 * (α * μ / (1 + α * μ)) * w.re) +
        (α * μ / (1 + α * μ)) * (w.re ^ 2 + w.im ^ 2 - 2 * (β / (α + β)) * w.re) ≤
        (β / (α + β)) * ((1 / (1 + α * μ)) ^ 2 - (α * μ / (1 + α * μ)) ^ 2) +
          (α * μ / (1 + α * μ)) * ((α / (α + β)) ^ 2 - (β / (α + β)) ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hβ.le hαβ.le))
        (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg hα.le hμ.le) h1αμ.le))
    have hcoeff_pos : 0 < β / (α + β) + α * μ / (1 + α * μ) := by positivity
    have hlhs : (β / (α + β)) * (w.re ^ 2 + w.im ^ 2 + 2 * (α * μ / (1 + α * μ)) * w.re) +
        (α * μ / (1 + α * μ)) * (w.re ^ 2 + w.im ^ 2 - 2 * (β / (α + β)) * w.re) =
        (β / (α + β) + α * μ / (1 + α * μ)) * (w.re ^ 2 + w.im ^ 2) := by ring
    have hrhs : (β / (α + β)) * ((1 / (1 + α * μ)) ^ 2 - (α * μ / (1 + α * μ)) ^ 2) +
          (α * μ / (1 + α * μ)) * ((α / (α + β)) ^ 2 - (β / (α + β)) ^ 2) =
        (β / (α + β) + α * μ / (1 + α * μ)) *
          (1 - 4 * α * μ / (1 + 2 * α * μ + α ^ 2 * μ / β)) := by
      have hden : 1 + 2 * α * μ + α ^ 2 * μ / β ≠ 0 := by positivity
      field_simp [hβ.ne', hαβ.ne', h1αμ.ne', hden]
      ring
    rw [hlhs, hrhs] at hcomb
    have hle := le_of_mul_le_mul_left hcomb hcoeff_pos
    rw [classSRG_lipschitzClass hrate_nn]
    refine ⟨w, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) hrate_nn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      hrate_sq]
    linarith [show w.re * w.re + w.im * w.im = w.re ^ 2 + w.im ^ 2 by ring]

/-- Boundary complex point in the finite SRG of
`reflectedResolventClass α (stronglyMonotoneClass μ ∩ cocoerciveClass β)` attaining modulus
`reflSmCocoRate μ β α`. -/
noncomputable def extremeReflComplex (μ β α : ℝ) : ℂ :=
  ⟨(1 - α ^ 2 * μ / β) / (1 + 2 * α * μ + α ^ 2 * μ / β),
   (2 * α * Real.sqrt ((1 - μ * β) * μ / β)) / (1 + 2 * α * μ + α ^ 2 * μ / β)⟩

/-- Definitional unfolding of `extremeReflComplex`. -/
theorem extremeReflComplex_def (μ β α : ℝ) :
    extremeReflComplex μ β α =
      ⟨(1 - α ^ 2 * μ / β) / (1 + 2 * α * μ + α ^ 2 * μ / β),
       (2 * α * Real.sqrt ((1 - μ * β) * μ / β)) /
         (1 + 2 * α * μ + α ^ 2 * μ / β)⟩ := rfl

@[simp] theorem extremeReflComplex_re (μ β α : ℝ) :
    (extremeReflComplex μ β α).re =
      (1 - α ^ 2 * μ / β) / (1 + 2 * α * μ + α ^ 2 * μ / β) := rfl

@[simp] theorem extremeReflComplex_im (μ β α : ℝ) :
    (extremeReflComplex μ β α).im =
      (2 * α * Real.sqrt ((1 - μ * β) * μ / β)) / (1 + 2 * α * μ + α ^ 2 * μ / β) := rfl

/-- Positivity of the imaginary part of `extremeReflComplex μ β α` for `0 < β`, `0 < μ < 1 / β`,
`0 < α`. -/
theorem extremeReflComplex_im_pos {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β)
    (hα : 0 < α) : 0 < (extremeReflComplex μ β α).im := by
  rw [extremeReflComplex_im]
  have h1μβ : 0 < 1 - μ * β := by
    have : μ * β < 1 := (lt_div_iff₀ hβ).mp hμβ
    linarith
  have hsqrt : 0 < Real.sqrt ((1 - μ * β) * μ / β) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 1 + 2 * α * μ + α ^ 2 * μ / β := by positivity
  positivity

/-- Norm of `extremeReflComplex μ β α` equals `reflSmCocoRate μ β α`. -/
theorem norm_extremeReflComplex {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β)
    (hα : 0 < α) : ‖extremeReflComplex μ β α‖ = reflSmCocoRate μ β α := by
  have h1μβ : 0 ≤ (1 - μ * β) * μ / β := by
    have : μ * β < 1 := (lt_div_iff₀ hβ).mp hμβ
    positivity
  have hden : 0 < 1 + 2 * α * μ + α ^ 2 * μ / β := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  have hsq : Real.sqrt ((1 - μ * β) * μ / β) ^ 2 = (1 - μ * β) * μ / β :=
    Real.sq_sqrt h1μβ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, extremeReflComplex_re,
    extremeReflComplex_im, Real.sq_sqrt (one_sub_reflSmCoco_pos hβ hμ hμβ hα).le]
  set D : ℝ := 1 + 2 * α * μ + α ^ 2 * μ / β
  have hD : D ≠ 0 := hden.ne'
  set s : ℝ := Real.sqrt ((1 - μ * β) * μ / β)
  have hs_sq : s ^ 2 = (1 - μ * β) * μ / β := hsq
  change ((1 - α ^ 2 * μ / β) / D) * ((1 - α ^ 2 * μ / β) / D) +
      (2 * α * s / D) * (2 * α * s / D) = 1 - 4 * α * μ / D
  have hnum : (1 - α ^ 2 * μ / β) ^ 2 + 4 * α ^ 2 * s ^ 2 = D * (D - 4 * α * μ) := by
    rw [hs_sq]; dsimp [D]; field_simp [hβ.ne']; ring
  calc ((1 - α ^ 2 * μ / β) / D) * ((1 - α ^ 2 * μ / β) / D) +
        (2 * α * s / D) * (2 * α * s / D)
      = ((1 - α ^ 2 * μ / β) ^ 2 + 4 * α ^ 2 * s ^ 2) / D ^ 2 := by
        rw [div_mul_div_comm, div_mul_div_comm, ← sq D, ← add_div]
        congr 1; ring
    _ = (D * (D - 4 * α * μ)) / D ^ 2 := by rw [hnum]
    _ = (D - 4 * α * μ) / D := by rw [sq, mul_div_mul_left _ _ hD]
    _ = 1 - 4 * α * μ / D := by rw [sub_div, div_self hD]

/-- Sharpness of `reflSmCocoRate μ β α`: for `0 < β`, `0 < μ < 1 / β`, `0 < α`, and any
`R' < reflSmCocoRate μ β α`, `reflectedResolventClass α (stronglyMonotoneClass μ ∩
cocoerciveClass β)` is not contained in `lipschitzClass R'`. -/
theorem not_reflectedResolventClass_inter_subset_lipschitzClass_of_lt {μ β α R' : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : 0 < α)
    (hR' : R' < reflSmCocoRate μ β α) :
    ¬ (reflectedResolventClass.{u} α (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) ⊆
      lipschitzClass.{u} R') := by
  intro hsub
  let z := extremeReflComplex μ β α
  have hz_norm : ‖z‖ = reflSmCocoRate μ β α := norm_extremeReflComplex hβ hμ hμβ hα
  have hz_mem : z ∈ finiteClassSRG (reflectedResolventClass.{u} α
      (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)) := by
    rw [mem_finiteClassSRG_reflectedResolvent_inter_disks_iff hβ hμ.le hα]
    have h1αμ : 0 < 1 + α * μ := by positivity
    have hαβ : 0 < α + β := by positivity
    have hden : 0 < 1 + 2 * α * μ + α ^ 2 * μ / β := by positivity
    have h1μβ : 0 ≤ (1 - μ * β) * μ / β := by
      have : μ * β < 1 := (lt_div_iff₀ hβ).mp hμβ
      positivity
    have hsq : Real.sqrt ((1 - μ * β) * μ / β) ^ 2 = (1 - μ * β) * μ / β :=
      Real.sq_sqrt h1μβ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm,
        ← sq_le_sq₀ (norm_nonneg _) (div_nonneg zero_le_one h1αμ.le),
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero, z, extremeReflComplex_re, extremeReflComplex_im]
      set s : ℝ := Real.sqrt ((1 - μ * β) * μ / β)
      have hs_sq : s ^ 2 = (1 - μ * β) * μ / β := hsq
      set D : ℝ := 1 + 2 * α * μ + α ^ 2 * μ / β
      have hD : D ≠ 0 := hden.ne'
      set d1 : ℝ := 1 + α * μ
      have hd1 : d1 ≠ 0 := h1αμ.ne'
      change ((1 - α ^ 2 * μ / β) / D - -α * μ / d1) * ((1 - α ^ 2 * μ / β) / D - -α * μ / d1) +
          (2 * α * s / D) * (2 * α * s / D) ≤ (1 / d1) ^ 2
      have hnum : ((1 - α ^ 2 * μ / β) * d1 + α * μ * D) ^ 2 + (2 * α * s * d1) ^ 2 = D ^ 2 := by
        have hs' : (2 * α * s * d1) ^ 2 = 4 * α ^ 2 * d1 ^ 2 * s ^ 2 := by ring
        rw [hs', hs_sq]
        dsimp [D, d1]
        field_simp [hβ.ne']
        ring
      have hid :
          ((1 - α ^ 2 * μ / β) / D - -α * μ / d1) * ((1 - α ^ 2 * μ / β) / D - -α * μ / d1) +
          (2 * α * s / D) * (2 * α * s / D) = (1 / d1) ^ 2 := by
        calc _ = (((1 - α ^ 2 * μ / β) * d1 + α * μ * D) ^ 2 + (2 * α * s * d1) ^ 2) /
              (D ^ 2 * d1 ^ 2) := by field_simp [hD, hd1]; ring
          _ = D ^ 2 / (D ^ 2 * d1 ^ 2) := by rw [hnum]
          _ = (1 / d1) ^ 2 := by field_simp [hD, hd1]
      linarith [hid]
    · rw [Metric.mem_closedBall, dist_eq_norm,
        ← sq_le_sq₀ (norm_nonneg _) (div_nonneg hα.le hαβ.le),
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero, z, extremeReflComplex_re, extremeReflComplex_im]
      set s : ℝ := Real.sqrt ((1 - μ * β) * μ / β)
      have hs_sq : s ^ 2 = (1 - μ * β) * μ / β := hsq
      set D : ℝ := 1 + 2 * α * μ + α ^ 2 * μ / β
      have hD : D ≠ 0 := hden.ne'
      set d2 : ℝ := α + β
      have hd2 : d2 ≠ 0 := hαβ.ne'
      change ((1 - α ^ 2 * μ / β) / D - β / d2) * ((1 - α ^ 2 * μ / β) / D - β / d2) +
          (2 * α * s / D) * (2 * α * s / D) ≤ (α / d2) ^ 2
      have hnum : ((1 - α ^ 2 * μ / β) * d2 - β * D) ^ 2 + (2 * α * s * d2) ^ 2 =
          α ^ 2 * D ^ 2 := by
        have hs' : (2 * α * s * d2) ^ 2 = 4 * α ^ 2 * d2 ^ 2 * s ^ 2 := by ring
        rw [hs', hs_sq]
        dsimp [D, d2]
        field_simp [hβ.ne']
        ring
      have hid : ((1 - α ^ 2 * μ / β) / D - β / d2) * ((1 - α ^ 2 * μ / β) / D - β / d2) +
          (2 * α * s / D) * (2 * α * s / D) = (α / d2) ^ 2 := by
        calc _ = (((1 - α ^ 2 * μ / β) * d2 - β * D) ^ 2 + (2 * α * s * d2) ^ 2) /
              (D ^ 2 * d2 ^ 2) := by field_simp [hD, hd2]
          _ = (α ^ 2 * D ^ 2) / (D ^ 2 * d2 ^ 2) := by rw [hnum]
          _ = (α / d2) ^ 2 := by field_simp [hD, hd2]
      linarith [hid]
  obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hz_mem
  have hT_lip := hsub hT
  rw [mem_lipschitzClass_iff] at hT_lip
  obtain ⟨x, y, u, v, sgn, hu, hv, hxy, heq⟩ := mem_finiteSRG_iff.mp hzT
  have hdx : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hnorm_uv : ‖u - v‖ = ‖z‖ * ‖x - y‖ := by
    have := congrArg norm heq
    rw [norm_srgPoint] at this
    exact (div_eq_iff hdx.ne').mp this.symm
  have hle := hT_lip hu hv
  rw [hnorm_uv, hz_norm] at hle
  linarith [mul_lt_mul_of_pos_right hR' hdx]

/-- Exponential convergence of Douglas--Rachford splitting under strong monotonicity and
cocoercivity: for maximally monotone operators `A, B` on a real Hilbert space with `0 < β`,
`0 < μ < 1 / β`, `0 < α`, and `(IsSetStronglyMonotone μ A ∧ IsSetCocoercive β A) ∨
(IsSetStronglyMonotone μ B ∧ IsSetCocoercive β B)`, `douglasRachfordStep α A B` has a unique fixed
point `zStar`, its shadow `resolvent B α zStar` belongs to `zeroSet (opAdd A B)`, and for every
initial point `z₀ : H`, `douglasRachfordIter α A B z₀` converges strongly to `zStar` at rate
`(1 / 2 + 1 / 2 * reflSmCocoRate μ β α) ^ k`. -/
theorem existsUnique_fixedPoints_douglasRachfordStep_of_sm_coco {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ β α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : 0 < α)
    {A B : H → Set H} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hsm : (IsSetStronglyMonotone μ A ∧ IsSetCocoercive β A) ∨
      (IsSetStronglyMonotone μ B ∧ IsSetCocoercive β B)) :
    (∃! zStar : H, zStar ∈ Function.fixedPoints (douglasRachfordStep α A B)) ∧
      ∃! zStar : H, zStar ∈ Function.fixedPoints (douglasRachfordStep α A B) ∧
        resolvent B α zStar ∈ zeroSet (opAdd A B) ∧
        ∀ z₀ : H,
          (∀ k : ℕ, ‖douglasRachfordIter α A B z₀ k - zStar‖ ≤
            (1 / 2 + 1 / 2 * reflSmCocoRate μ β α) ^ k * ‖z₀ - zStar‖) ∧
          Tendsto (douglasRachfordIter α A B z₀) atTop (𝓝 zStar) := by
  have hrate_nn : 0 ≤ reflSmCocoRate μ β α := Real.sqrt_nonneg _
  have hrate_lt : reflSmCocoRate μ β α < 1 := reflSmCocoRate_lt_one hβ hμ hα
  have hlip_of_sm_coco : ∀ {C : H → Set H}, IsMaximalMonotone C →
      IsSetStronglyMonotone μ C → IsSetCocoercive β C →
      LipschitzWith ⟨reflSmCocoRate μ β α, hrate_nn⟩ (reflectedResolvent C α) := by
    intro C hCmax hCsm hCcoc
    have hCmem : C ∈ onSpace H (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) := by
      rw [mem_onSpace_iff, Set.mem_inter_iff]
      exact ⟨hCsm, hCcoc⟩
    have hmem : ofFun (reflectedResolvent C α) ∈
        onSpace H (reflectedResolventClass.{u} α
          (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β)) :=
      ofFun_reflectedResolvent_mem_onSpace_of_isMaximalMonotone hCmax hCmem hα
    have hsub := reflectedResolventClass_inter_subset_lipschitzClass.{u} hβ hμ hμβ hα hmem
    change ofFun (reflectedResolvent C α) ∈ onSpace H (lipschitzClass.{u} (reflSmCocoRate μ β α))
      at hsub
    rw [mem_onSpace_iff, mem_lipschitzClass_iff] at hsub
    exact isSetLipschitz_ofFun_iff.mp hsub
  have hcomp_lip : LipschitzWith ⟨reflSmCocoRate μ β α, hrate_nn⟩
      (fun z ↦ reflectedResolvent A α (reflectedResolvent B α z)) := by
    let R : ℝ≥0 := ⟨reflSmCocoRate μ β α, hrate_nn⟩
    rcases hsm with ⟨hAsm, hAcoc⟩ | ⟨hBsm, hBcoc⟩
    · have hRA : LipschitzWith R (reflectedResolvent A α) := hlip_of_sm_coco hA hAsm hAcoc
      have hRB := lipschitzWith_one_reflectedResolvent hB hα
      have hcomp := hRA.comp hRB
      rw [show R * 1 = R from mul_one R] at hcomp
      exact hcomp
    · have hRA := lipschitzWith_one_reflectedResolvent hA hα
      have hRB : LipschitzWith R (reflectedResolvent B α) := hlip_of_sm_coco hB hBsm hBcoc
      have hcomp := hRA.comp hRB
      rw [show 1 * R = R from one_mul R] at hcomp
      exact hcomp
  let K : ℝ≥0 := ⟨1 / 2 + 1 / 2 * reflSmCocoRate μ β α, by positivity⟩
  have hK_lt : K < 1 := by
    change (1 / 2 + 1 / 2 * reflSmCocoRate μ β α : ℝ) < 1
    linarith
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
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ + (1 / 2 : ℝ) * (reflSmCocoRate μ β α * ‖x - y‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hcomp (by norm_num)) _
      _ = (K : ℝ) * ‖x - y‖ := by
          change _ = (1 / 2 + 1 / 2 * reflSmCocoRate μ β α) * ‖x - y‖; ring
  have hcon : ContractingWith K (douglasRachfordStep α A B) := ⟨hK_lt, hDR_lip⟩
  let zStar := hcon.fixedPoint (douglasRachfordStep α A B)
  have hz_fix : zStar ∈ Function.fixedPoints (douglasRachfordStep α A B) :=
    hcon.fixedPoint_isFixedPt
  have huniq : ∀ y : H, y ∈ Function.fixedPoints (douglasRachfordStep α A B) → y = zStar :=
    fun _ hy ↦ hcon.fixedPoint_unique hy
  have hconv : ∀ z₀ : H,
      (∀ k : ℕ, ‖douglasRachfordIter α A B z₀ k - zStar‖ ≤
        (1 / 2 + 1 / 2 * reflSmCocoRate μ β α) ^ k * ‖z₀ - zStar‖) ∧
      Tendsto (douglasRachfordIter α A B z₀) atTop (𝓝 zStar) := fun z₀ ↦
    ⟨fun k ↦ by
      rw [douglasRachfordIter_def, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_iterate_le_pow_of_contractingWith hcon z₀ hz_fix k,
     by
      change Tendsto (fun k ↦ (douglasRachfordStep α A B)^[k] z₀) atTop (𝓝 zStar)
      exact hcon.tendsto_iterate_fixedPoint z₀⟩
  exact ⟨⟨zStar, hz_fix, huniq⟩,
    ⟨zStar, ⟨hz_fix,
      resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_douglasRachfordStep hα hA hB hz_fix,
      hconv⟩, fun y ⟨hy_fix, _⟩ ↦ huniq y hy_fix⟩⟩

end ReflSmCoco

end Papers.arxiv_1902_09788
