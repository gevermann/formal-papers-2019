/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
César A. Uribe, Hoi-To Wai, and Mahnoosh Alizadeh, "Resilient Distributed Optimization Algorithms
for Resource Allocation", arXiv:1904.02638v2, https://arxiv.org/abs/1904.02638v2. Original paper
copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1904_02638.ResilientPDA
public import Papers.arxiv_1904_02638.RobustMean

/-!
# Counterexample Witnesses for Source Statement Discrepancies

Concrete, compiling counterexamples on genuine carriers satisfying all standing assumptions of
Uribe, Wai, and Alizadeh, "Resilient Distributed Optimization Algorithms for Resource Allocation"
(`arXiv:1904.02638v2`, `cdc_final_arxiv.tex`), backing each entry in `README.md`
(`## Formalization Notes`):

1. `fact1_scaling_counterexample`: for `N = 2` agents, the primal regularizer
   `(υ / (2 * N)) * ∑ i, ‖θ i‖ ^ 2` in Eq. (3) yields strong-monotonicity modulus `υ / N` rather
   than `υ`, refuting the unscaled `1 - 2 * γ * υ + γ ^ 2 * L_Φ ^ 2` contraction bound in Fact 1
   (Section 2, Eq. (8)).
2. `prop1_median_radical_counterexample`: on `N = 6`, `d = 1`, `α = 1 / 3` (`k = 4`), the
   median-anchored trimmed mean deviates from the honest sample mean by `39 / 20`, strictly
   exceeding the unscaled `(α / (1 - α)) * (2 + √((1 - α)^2 / (1 - 2α))) * r * √d = 1 + 1 / √3`
   expression in Proposition 1 (Eq. (18)) and Appendix B (Eq. (34)).
3. `algo2_identity_feasibility_counterexample`: for `N ≥ 1`, `d ≥ 1`, and `α ∈ (0, 1)` satisfying
   `α * (2 + α) * N ≤ 4 - α` (in particular for `N = 1` and all `α ∈ (0, 1)` in
   `algo2_identity_feasibility_unit_size`, or for any `N ≥ 1` with `α ≤ 1 / (N + 1)`), the upper
   bound `W_{ij} ≤ (4 - α) / (α * (2 + α) * N)` in Algorithm 2 (Line 3) is at least `1`, so the
   identity matrix `W = 1` is feasible and zeroes the saddle-point objective for arbitrary
   outliers without triggering the down-weighting loop.
4. `thm1_card_scaling_counterexample`: for `|H| = 2`, the primal regularizer
   `(υ / (2 * |H|)) * ∑ i ∈ H, ‖θ i‖ ^ 2` in Eq. (13) makes `modPddraOp` strongly monotone with
   modulus `υ / |H| = υ / 2` rather than `υ` (Theorem 1, Eqs. (25)–(26)).

## Main declarations

- `Papers.arxiv_1904_02638.fact1_scaling_counterexample`
- `Papers.arxiv_1904_02638.prop1_median_radical_counterexample`
- `Papers.arxiv_1904_02638.algo2_identity_feasibility_counterexample`
- `Papers.arxiv_1904_02638.algo2_identity_feasibility_unit_size`
- `Papers.arxiv_1904_02638.thm1_card_scaling_counterexample`

## Source correspondence

Counterexample witnesses for discrepancies recorded in `README.md` (`## Formalization Notes`)
against `cdc_final_arxiv.tex` (`arXiv:1904.02638v2`: Fact 1, Proposition 1 / Appendix B,
Algorithm 2, and Theorem 1).

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1904_02638

/-- **Counterexample to unscaled `υ` in Fact 1 (`N = 2`):** with `N = 2`, `d = 1`, `T = 1`,
`C i = univ`, `U i x = 0`, `g 0 x = 0`, `υ = 1`, `L_Φ = 1`, `γ = 1`, `zStar = 0`, and initial point
`z₀ = ((1, 0), 0)`, `pddraOp` is `1`-Lipschitz and `zStar` is a saddle point, yet one step of
`pddraIter` gives `‖z₁ - zStar‖ ^ 2 = 1 / 4` while
`(1 - 2 * γ * υ + γ ^ 2 * L_Φ ^ 2) * ‖z₀ - zStar‖ ^ 2 = 0`. -/
theorem fact1_scaling_counterexample :
    let N := 2
    let d := 1
    let T := 1
    let C : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun _ ↦ univ
    let U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    let gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    let g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    let gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    let υ : ℝ := 1
    let L_Φ : ℝ := 1
    let γ : ℝ := 1
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)) := 0
    let z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)) :=
      WithLp.toLp 2 (WithLp.toLp 2 ![EuclideanSpace.single 0 1, 0], 0)
    IsSaddlePointOn (primalProductSet C) (dualNonnegSet T)
        (regResourceLagrangian U g υ) zStar.fst zStar.snd ∧
      (∀ z₁ z₂, ‖pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖) ∧
      (1 - 2 * γ * υ + γ ^ 2 * L_Φ ^ 2) * ‖z₀ - zStar‖ ^ 2 <
        ‖pddraIter C gradU g gradG υ γ z₀ 1 - zStar‖ ^ 2 := by
  intro N d T C U gradU g gradG υ L_Φ γ zStar z₀
  have hsp : IsSaddlePointOn (primalProductSet C) (dualNonnegSet T)
      (regResourceLagrangian U g υ) zStar.fst zStar.snd := by
    intro x _ y _
    have hz0f : zStar.fst = 0 := rfl
    have hz0s : zStar.snd = 0 := rfl
    simp only [regResourceLagrangian_def, resourceLagrangian_def, totalUtility_def, U, g, hz0f,
      hz0s, υ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, add_zero, zero_sub]
    have hx : 0 ≤ (1 / (2 * (N : ℝ))) * ‖x‖ ^ 2 := by positivity
    have hy : 0 ≤ (1 / (2 : ℝ)) * ‖y‖ ^ 2 := by positivity
    linarith
  have hlip : ∀ z₁ z₂, ‖pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂‖ ≤
      L_Φ * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hsq : ‖pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂‖ ^ 2 ≤
        (L_Φ * ‖z₁ - z₂‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      have hfst : ‖(pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂).fst‖ ^ 2 ≤
          ‖(z₁ - z₂).fst‖ ^ 2 := by
        rw [WithLp.sub_fst, pddraOp_fst, pddraOp_fst, PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [WithLp.sub_fst, PiLp.sub_apply, regResourceGradTheta_apply, gradU, gradG, υ,
          Finset.sum_const_zero, zero_add, add_zero, smul_zero, one_smul, N, Nat.cast_ofNat,
          ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
        nlinarith [sq_nonneg ‖z₁.fst i - z₂.fst i‖]
      have hsnd : ‖(pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂).snd‖ ^ 2 ≤
          ‖(z₁ - z₂).snd‖ ^ 2 := by
        rw [WithLp.sub_snd, pddraOp_snd, pddraOp_snd, PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        simp only [PiLp.sub_apply, PiLp.neg_apply, regResourceGradLambda_apply, g, υ, zero_sub,
          one_mul, neg_neg]
        exact le_rfl
      simp only [L_Φ, one_pow, one_mul]
      linarith
    nlinarith [norm_nonneg (pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂),
      norm_nonneg (z₁ - z₂), show (0 : ℝ) ≤ L_Φ by norm_num [L_Φ]]
  have hz₁_norm : ‖pddraIter C gradU g gradG υ γ z₀ 1 - zStar‖ ^ 2 = 1 / 4 := by
    have hproj : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
        Optimization.metricProj (C i) x = x := fun i x ↦
      ((Optimization.eq_metricProj_iff Set.univ_nonempty isClosed_univ convex_univ).mpr
        ⟨trivial, fun _ _ ↦ by simp⟩).symm
    have he0 : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by
      simp
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
    have hfst : ‖(pddraIter C gradU g gradG υ γ z₀ 1).fst‖ ^ 2 = 1 / 4 := by
      have h0 : (pddraIter C gradU g gradG υ γ z₀ 1).fst 0 =
          (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
        simp [pddraIter_succ, pddraIter_zero, pddraStep_fst_apply, pddraPrimalStep_def, hproj,
          regResourceGradTheta_apply, gradU, gradG, υ, γ, z₀, N]
        module
      have h1 : (pddraIter C gradU g gradG υ γ z₀ 1).fst 1 = 0 := by
        simp [pddraIter_succ, pddraIter_zero, pddraStep_fst_apply, pddraPrimalStep_def, hproj,
          regResourceGradTheta_apply, gradU, gradG, υ, γ, z₀, N]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h0, h1, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he0]
      norm_num
    have hsnd : ‖(pddraIter C gradU g gradG υ γ z₀ 1).snd‖ ^ 2 = 0 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [pddraIter_succ, pddraIter_zero, pddraStep_snd_apply, pddraDualStep_def,
        regResourceGradLambda_apply, g, υ, γ, z₀, T, Fin.sum_univ_one]
      norm_num
    linarith
  refine ⟨hsp, hlip, ?_⟩
  rw [hz₁_norm]
  norm_num [γ, υ, L_Φ]

/-- **Counterexample to the missing factor of `2` on the radical in Proposition 1 / Appendix B:**
for `N = 6`, `d = 1`, `α = 1 / 3` (`k = (1 - α) * N = 4`), `H = {0, 1, 2, 3}`, and
`r = (-1, -1, 1, 1, 29/10, 29/10)`, `|r i 0 - honestSampleMean r H 0| ≤ 1` for all `i ∈ H`, yet
`‖medianTrimmedEstimator r α - honestSampleMean r H‖ = 39 / 20 >`
`(α / (1 - α)) * (2 + √((1 - α)^2 / (1 - 2α))) * 1 * √1`. -/
theorem prop1_median_radical_counterexample :
    let N := 6
    let d := 1
    let α : ℝ := 1 / 3
    let H : Finset (Fin N) := {0, 1, 2, 3}
    let r : Fin N → EuclideanSpace ℝ (Fin d) :=
      ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1],
        WithLp.toLp 2 ![1], WithLp.toLp 2 ![29 / 10], WithLp.toLp 2 ![29 / 10]]
    (1 - α) * (N : ℝ) ≤ (H.card : ℝ) ∧
      (∀ i ∈ H, ∀ j : Fin d, |r i j - honestSampleMean r H j| ≤ 1) ∧
      (α / (1 - α)) * (2 + Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * 1 * Real.sqrt d <
        ‖medianTrimmedEstimator r α - honestSampleMean r H‖ := by
  intro N d α H r
  obtain ⟨_, _, _, _, hmed_val, _, _⟩ := ProbabilityTheory.medianTrimmedMean1D_sharpness_witness
  have hHcard : H.card = 4 := by decide
  have hceil : Nat.ceil ((1 - α) * (N : ℝ)) = 4 := by
    have heq : (1 - α) * (N : ℝ) = (4 : ℕ) := by norm_num [α, N]
    rw [heq, Nat.ceil_natCast]
  have hr0 : (fun i : Fin 6 ↦ r i 0) = ![-1, -1, 1, 1, 29 / 10, 29 / 10] := by
    ext i
    fin_cases i <;> rfl
  have hmean0 : honestSampleMean r H 0 = 0 := by
    rw [honestSampleMean_def, ProbabilityTheory.subsetVecMean_def, PiLp.smul_apply, hHcard]
    simp [H, r]
  have hest0 : medianTrimmedEstimator r α 0 = 39 / 20 := by
    rw [medianTrimmedEstimator_def, ProbabilityTheory.coordMedianTrimmedMean_apply, hceil, hr0]
    exact hmed_val
  refine ⟨by rw [hHcard]; norm_num [α, N], fun i hi j ↦ ?_, ?_⟩
  · fin_cases j
    change |r i 0 - honestSampleMean r H 0| ≤ 1
    rw [hmean0, sub_zero]
    fin_cases hi <;> simp [r]
  · have hnorm_eq : ‖medianTrimmedEstimator r α - honestSampleMean r H‖ = 39 / 20 := by
      rw [EuclideanSpace.norm_eq]
      simp only [d, Fin.sum_univ_one, PiLp.sub_apply, hest0, hmean0, sub_zero, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 39 / 20)]
      exact Real.sqrt_sq (by norm_num)
    rw [hnorm_eq]
    have hsqrt1 : Real.sqrt (d : ℝ) = 1 := by simp [d]
    rw [hsqrt1, mul_one]
    have hcoef : α / (1 - α) = 1 / 2 := by norm_num [α]
    have hrad : (1 - α) ^ 2 / (1 - 2 * α) = 4 / 3 := by norm_num [α]
    rw [hcoef, hrad]
    have hsqrt_lt : Real.sqrt (4 / 3) < 19 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- **Counterexample to the Algorithm 2 matrix upper bound `W_{ij} ≤ (4 - α) / (α * (2 + α) * N)`:**
whenever `0 < α < 1` and `α * (2 + α) * N ≤ 4 - α` (which holds for all `α ∈ (0, 1)` when `N = 1`,
and for all `α ∈ (0, 1 / (N + 1)]` for every `N ≥ 1`), the upper bound exceeds `1`, so the
identity matrix `W = 1` lies in `algo2WeightSet N α` and makes `algo2SaddleObj r c Y 1 = 0` for
every sample `r` (regardless of arbitrarily large outliers) and every matrix `Y`. -/
theorem algo2_identity_feasibility_counterexample {N d : ℕ} [NeZero N] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hα_bound : α * (2 + α) * (N : ℝ) ≤ 4 - α)
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    (1 : Matrix (Fin N) (Fin N) ℝ) ∈ algo2WeightSet N α ∧
      algo2SaddleObj r c Y 1 = 0 := by
  refine ⟨⟨fun i j ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩, algo2SaddleObj_one r c Y⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hden_pos : 0 < α * (2 + α) * (N : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    by_cases hij : i = j
    · simp only [Matrix.one_apply, hij, ↓reduceIte, one_mul]
      exact hα_bound
    · simp only [Matrix.one_apply, hij, ↓reduceIte]
      linarith
  · simp [Matrix.one_apply]

/-- For `N = 1` and every `α ∈ (0, 1)`, `α * (2 + α) * 1 < 4 - α`, so the identity matrix `1`
is always feasible in `algo2WeightSet 1 α` and zeroes `algo2SaddleObj`. -/
theorem algo2_identity_feasibility_unit_size {d : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (r : Fin 1 → EuclideanSpace ℝ (Fin d)) (c : Fin 1 → ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ algo2WeightSet 1 α ∧
      algo2SaddleObj r c Y 1 = 0 :=
  algo2_identity_feasibility_counterexample hα₀ hα₁ (by norm_num; nlinarith) r c Y

/-- **Counterexample to unscaled `υ` strong monotonicity in Theorem 1 (`|H| = 2`):** for
`N = 3`, `A = {2}` (`|H| = 2`), `d = 1`, `T = 1`, `U i x = 0`, `gBar t x = 0`, `υ = 1`,
`z₁ = ((1, 0), 0)`, and `z₂ = 0`, we have
`⟪modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂, z₁ - z₂⟫_ℝ = 1 / 2`
while `υ * ‖z₁ - z₂‖ ^ 2 = 1`. -/
theorem thm1_card_scaling_counterexample :
    let N := 3
    let d := 1
    let T := 1
    let A : Finset (Fin N) := {⟨2, by decide⟩}
    let H := honestSet A
    let gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    let gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    let gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    let υ : ℝ := 1
    let z₁ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)) :=
      WithLp.toLp 2 (WithLp.toLp 2 fun i : {i : Fin N // i ∈ H} ↦
        if i.val = 0 then EuclideanSpace.single 0 1 else 0, 0)
    let z₂ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)) := 0
    ⟪modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂, z₁ - z₂⟫_ℝ <
      υ * ‖z₁ - z₂‖ ^ 2 := by
  intro N d T A H gradU gBar gradG υ z₁ z₂
  have hHcard : H.card = 2 := by decide
  have he0_norm : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by
    simp
  have huniv : (Finset.univ : Finset {i : Fin N // i ∈ H}) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hnorm : ‖z₁ - z₂‖ ^ 2 = 1 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, huniv,
      Finset.sum_pair (by decide)]
    simp [z₁, he0_norm]
  have hinner : ⟪modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂,
      z₁ - z₂⟫_ℝ = 1 / 2 := by
    rw [sub_zero, WithLp.prod_inner_apply]
    change ⟪(modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂).fst,
        z₁.fst⟫_ℝ +
      ⟪(modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂).snd,
        z₁.snd⟫_ℝ = 1 / 2
    have hfst : ⟪(modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂).fst,
        z₁.fst⟫_ℝ = 1 / 2 := by
      rw [WithLp.sub_fst, modPddraOp_fst, modPddraOp_fst, PiLp.inner_apply, huniv,
        Finset.sum_pair (by decide)]
      simp [modRegGradTheta_apply, gradU, gradG, υ, z₁, z₂, hHcard, inner_smul_left]
    have hsnd : ⟪(modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂).snd,
        z₁.snd⟫_ℝ = 0 := by
      simp [z₁]
    linarith
  rw [hinner, hnorm]
  norm_num [υ]

end Papers.arxiv_1904_02638
