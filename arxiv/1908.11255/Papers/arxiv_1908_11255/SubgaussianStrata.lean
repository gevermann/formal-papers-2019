module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.AntiConcentration
public import Papers.arxiv_1908_11255.SmoothedDefs
public import Papers.arxiv_1908_11255.SphereNets
public import Papers.arxiv_1908_11255.SubgaussianTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card

/-!
# Subgaussian Operator Norm, Strata, Approximation, Union Bound, and Small-Ball Control

Operator-norm tail bound, poor/rich unit-vector stratification, poor-vector elimination,
pigeonhole scale extraction, Diophantine Gaussian-integer approximation, 7-disk covering,
row-Markov union bound, and small-ball probability control in the subgaussian warm-up setting of
Vishesh Jain, *Quantitative invertibility of random matrices: a combinatorial perspective*
(`arXiv:1908.11255v3`, Section 3).

## Main declarations

* `subgOpNormConst`, `subgOpNormConst_one_le`, `subgOpNormConst_spec`,
  `exists_subgaussian_opNorm_bound`: operator-norm tail bound for i.i.d. centered subgaussian
  complex random matrices.
* `subgBeta`, `subgF`, `subgJ`, `subgL`, `poorSubg`, `richSubg`, `richSubgJ`, `richSubgJL`,
  `approxRichSubgJL`, `approxRichSubgJL_finite`: subgaussian stratification parameters, poor/rich
  strata, and finite Gaussian-integer approximation sets.
* `eliminate_poor_subgaussian`: elimination of poor unit vectors via row exposure.
* `pigeonhole_subgaussian`, `exists_richSubgJL_of_mem_richSubg`: pigeonhole extraction of a
  bounded-growth scale and dyadic level for rich vectors.
* `exists_subgApprox_threshold`, `subgApproxN0`, `approximate_jl_subgaussian`:
  Diophantine approximation of scaled rich vectors by Gaussian-integer vectors.
* `complexLevyConc_two_mul_le`, `lawLevyConc_two_mul_le`, `lawLevyConc_le_add_exp_of_dist_le`:
  7-disk complex covering bound and safe Euclidean perturbation bound for Lévy concentration.
* `union_bound_subgaussian`, `union_bound_subgaussian_of_le`: reduction from rich vectors to
  Gaussian-integer approximations via operator-norm conditioning and row-wise Markov's inequality.
* `subgAntiConcConst`, `control_sbp_subgaussian`, `exists_control_sbp_subgaussian`: uniform
  upper bound on `lawLevyConc v' μ (3 * K)` for Gaussian-integer approximations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Section 3:
- Lemma 3.6: `subgOpNormConst_spec`,
  `exists_subgaussian_opNorm_bound`.
- Proposition 3.7: `eliminate_poor_subgaussian`.
- Lemma 3.9: `pigeonhole_subgaussian`.
- Lemma 3.13: `approximate_jl_subgaussian`.
- Proposition 3.14: `union_bound_subgaussian` (with the explicit binomial
  factor `Nat.choose n ⌊n^{1/10}⌋` for the choice of `n - ⌊n^{1/10}⌋` good rows).
- Lemma 3.17: `control_sbp_subgaussian` (with the sharp 2D 7-disk
  covering factor `8 * n^{1/100} * 2^{-ℓ}`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the binomial factor in Proposition 3.14
(`main.tex:704–707`, `715–719`) and the 2D covering factor in Lemma 3.17
(`main.tex:763–789`, `782–783`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Operator norm of i.i.d. centered subgaussian complex random matrices -/

section OperatorNormSubgaussian

/-- Canonical operator-norm constant `C_op := max 1 (200 * C)` for `C`-subgaussian complex laws. -/
def subgOpNormConst {C : ℝ} (_hC : 0 < C) : ℝ :=
  max 1 (200 * C)

/-- Definitional expansion of `subgOpNormConst`. -/
theorem subgOpNormConst_def {C : ℝ} (hC : 0 < C) :
    subgOpNormConst hC = max 1 (200 * C) := by rfl

/-- Lower bound `1 ≤ subgOpNormConst hC`. -/
theorem subgOpNormConst_one_le {C : ℝ} (hC : 0 < C) :
    1 ≤ subgOpNormConst hC :=
  le_max_left _ _

/-- Positivity of `subgOpNormConst hC`. -/
theorem subgOpNormConst_pos {C : ℝ} (hC : 0 < C) :
    0 < subgOpNormConst hC :=
  zero_lt_one.trans_le (subgOpNormConst_one_le hC)

/-- **Subgaussian operator-norm tail bound** with canonical constant `subgOpNormConst hC`:
every `n × n` i.i.d. centered `C`-subgaussian complex random matrix `N` satisfies
`P(‖N‖ ≥ subgOpNormConst hC * √n) ≤ 2 exp(-n)`. -/
theorem subgOpNormConst_spec {C : ℝ} (hC : 0 < C) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℂ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (hN : IsIIDComplexMatrix N μ P) :
    P.real {ω | subgOpNormConst hC * Real.sqrt (n : ℝ) ≤ ‖N ω‖} ≤ 2 * Real.exp (-(n : ℝ)) := by
  let C_op : ℝ := subgOpNormConst hC
  have hCop_ge1 : 1 ≤ C_op := subgOpNormConst_one_le hC
  have hCop_geC : 200 * C ≤ C_op := le_max_right _ _
  have hCop_pos : 0 < C_op := subgOpNormConst_pos hC
  rcases eq_or_ne n 0 with rfl | hn
  · have hle1 : P.real {ω | C_op * Real.sqrt (0 : ℝ) ≤ ‖N ω‖} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
    linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    obtain ⟨𝒩, h𝒩_unit, h𝒩_cov, h𝒩_card⟩ :=
      exists_net_unitSphere_complex n (by norm_num : (0 : ℝ) < 1 / 2)
    have hcard9 : (𝒩.card : ℝ) ≤ (9 : ℝ) ^ (2 * n) := by
      have h9 : (1 : ℝ) + 4 / (1 / 2 : ℝ) = 9 := by norm_num
      rwa [h9] at h𝒩_card
    let t : ℝ := (C_op / 5) * Real.sqrt (n : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have hcover : {ω | C_op * Real.sqrt (n : ℝ) ≤ ‖N ω‖} ⊆
        ⋃ p ∈ 𝒩 ×ˢ 𝒩, {ω | t ≤ ‖star p.1 ⬝ᵥ (N ω *ᵥ p.2)‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_product, Set.mem_ofPred_eq, not_exists,
        not_le] at hnot
      have hvec : ∀ v ∈ 𝒩, ‖WithLp.toLp 2 (N ω *ᵥ v)‖ ≤ 2 * t := fun v hv ↦
        norm_toLp_le_two_mul_of_net_inner_bound (N ω *ᵥ v) h𝒩_cov ht_nn fun u hu ↦
          (hnot (u, v) ⟨hu, hv⟩).le
      have hop : ‖N ω‖ ≤ 2 * (2 * t) :=
        l2_opNorm_le_two_mul_of_net_bound (N ω) h𝒩_cov (by positivity) hvec
      have hlt : 2 * (2 * t) < C_op * Real.sqrt (n : ℝ) := by
        dsimp [t]; nlinarith [mul_pos hCop_pos hsqrt_pos]
      linarith
    have hunion : P.real {ω | C_op * Real.sqrt (n : ℝ) ≤ ‖N ω‖} ≤
        ∑ p ∈ 𝒩 ×ˢ 𝒩, P.real {ω | t ≤ ‖star p.1 ⬝ᵥ (N ω *ᵥ p.2)‖} :=
      (measureReal_mono hcover (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
    have hsum_le :
        (∑ p ∈ 𝒩 ×ˢ 𝒩, P.real {ω | t ≤ ‖star p.1 ⬝ᵥ (N ω *ᵥ p.2)‖}) ≤
          (𝒩.card : ℝ) ^ 2 * (3 * Real.exp (-subgaussianConcConst C * t ^ 2)) := by
      calc ∑ p ∈ 𝒩 ×ˢ 𝒩, P.real {ω | t ≤ ‖star p.1 ⬝ᵥ (N ω *ᵥ p.2)‖}
          ≤ ∑ _p ∈ 𝒩 ×ˢ 𝒩, (3 * Real.exp (-subgaussianConcConst C * t ^ 2)) :=
            Finset.sum_le_sum fun p hp ↦ subgaussian_inner_mulVec_concentration hsub hmean hN
              (h𝒩_unit p.1 (Finset.mem_product.mp hp).1)
              (h𝒩_unit p.2 (Finset.mem_product.mp hp).2) ht_nn
        _ = (𝒩.card : ℝ) ^ 2 * (3 * Real.exp (-subgaussianConcConst C * t ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← sq]
    have hcard_sq : (𝒩.card : ℝ) ^ 2 ≤ Real.exp (32 * (n : ℝ)) := by
      have h1 : (𝒩.card : ℝ) ^ 2 ≤ ((9 : ℝ) ^ (2 * n)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard9 2
      have h2 : ((9 : ℝ) ^ (2 * n)) ^ 2 = Real.exp ((4 * (n : ℝ)) * Real.log 9) := by
        rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)]
        congr 1; push_cast; ring
      have hlog9 : Real.log 9 ≤ 8 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact h1.trans (h2.trans_le (Real.exp_le_exp.mpr (by nlinarith)))
    have hthree : (3 : ℝ) ≤ 2 * Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
    have hexp_decay : -subgaussianConcConst C * t ^ 2 ≤ -50 * (n : ℝ) := by
      have ht_sq : t ^ 2 = (C_op / 5) ^ 2 * (n : ℝ) := by
        dsimp [t]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hsq : 1600 * C ^ 2 ≤ (C_op / 5) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ 40 * C) (by linarith : 40 * C ≤ C_op / 5) 2
        linarith
      have hc : 50 ≤ subgaussianConcConst C * (C_op / 5) ^ 2 := by
        rw [subgaussianConcConst_def, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      rw [ht_sq, ← mul_assoc]; nlinarith
    calc P.real {ω | C_op * Real.sqrt (n : ℝ) ≤ ‖N ω‖}
        ≤ (𝒩.card : ℝ) ^ 2 * (3 * Real.exp (-subgaussianConcConst C * t ^ 2)) :=
          hunion.trans hsum_le
      _ ≤ Real.exp (32 * (n : ℝ)) * ((2 * Real.exp (n : ℝ)) * Real.exp (-50 * (n : ℝ))) := by
          gcongr
      _ = 2 * Real.exp (-17 * (n : ℝ)) := by
          have hmul : Real.exp (32 * (n : ℝ)) * (2 * Real.exp (n : ℝ) * Real.exp (-50 * (n : ℝ))) =
              2 * (Real.exp (32 * (n : ℝ)) * Real.exp (n : ℝ) * Real.exp (-50 * (n : ℝ))) := by
            ring
          rw [hmul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-(n : ℝ)) := by gcongr; linarith

/-- **Existential subgaussian operator-norm tail bound.** For every `C > 0`, there exists
`C_op ≥ 1` depending only on `C` such that every `n × n` i.i.d. centered `C`-subgaussian complex
random matrix `N` satisfies `P(‖N‖ ≥ C_op √n) ≤ 2 exp(-n)`. -/
theorem exists_subgaussian_opNorm_bound {C : ℝ} (hC : 0 < C) :
    ∃ C_op : ℝ, 1 ≤ C_op ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : Measure ℂ} [IsProbabilityMeasure μ]
        {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsSubgaussianComplexLaw μ C → (∫ z : ℂ, z ∂μ = 0) → IsIIDComplexMatrix N μ P →
        P.real {ω | C_op * Real.sqrt (n : ℝ) ≤ ‖N ω‖} ≤ 2 * Real.exp (-(n : ℝ)) :=
  ⟨subgOpNormConst hC, subgOpNormConst_one_le hC, fun n _ _ _ _ _ _ _ hsub hmean hN ↦
    subgOpNormConst_spec hC n hsub hmean hN⟩

end OperatorNormSubgaussian

/-! ### 2. Subgaussian stratification parameters and poor/rich strata -/

section SubgaussianStrataDefs

/-- Auxiliary probability parameter `β := α / n` in the subgaussian warm-up. -/
def subgBeta (α : ℝ) (n : ℕ) : ℝ := α / (n : ℝ)

/-- Definitional expansion of `subgBeta`. -/
theorem subgBeta_def (α : ℝ) (n : ℕ) : subgBeta α n = α / (n : ℝ) := by rfl

/-- Positivity of `subgBeta α n` when `0 < α` and `0 < n`. -/
theorem subgBeta_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) : 0 < subgBeta α n := by
  rw [subgBeta_def]; positivity

/-- Lower Diophantine scale `f(β) := β / (100 * C_dioph)` in the subgaussian warm-up. -/
def subgF {Cξ : ℝ} (hCξ : 1 ≤ Cξ) (β : ℝ) : ℝ := β / (100 * diophantineConstC hCξ)

/-- Definitional expansion of `subgF`. -/
theorem subgF_def {Cξ : ℝ} (hCξ : 1 ≤ Cξ) (β : ℝ) :
    subgF hCξ β = β / (100 * diophantineConstC hCξ) := by rfl

/-- Positivity of `subgF hCξ β` when `0 < β`. -/
theorem subgF_pos {Cξ : ℝ} (hCξ : 1 ≤ Cξ) {β : ℝ} (hβ : 0 < β) : 0 < subgF hCξ β := by
  rw [subgF_def]; have := one_le_diophantineConstC hCξ; positivity

/-- Upper bound `subgF hCξ β < 1` when `β ≤ 1`. -/
theorem subgF_lt_one {Cξ : ℝ} (hCξ : 1 ≤ Cξ) {β : ℝ} (hβ1 : β ≤ 1) : subgF hCξ β < 1 := by
  rw [subgF_def, div_lt_one (by linarith [one_le_diophantineConstC hCξ])]
  linarith [one_le_diophantineConstC hCξ]

/-- Pigeonhole step cap `J(β, n) := ⌊100 * log(β⁻¹) / log n⌋`. -/
def subgJ (β : ℝ) (n : ℕ) : ℕ := Nat.floor (100 * Real.log β⁻¹ / Real.log (n : ℝ))

/-- Definitional expansion of `subgJ`. -/
theorem subgJ_def (β : ℝ) (n : ℕ) :
    subgJ β n = Nat.floor (100 * Real.log β⁻¹ / Real.log (n : ℝ)) := by rfl

/-- Dyadic level cap `L(β) := ⌊log_2(β⁻¹)⌋`. -/
def subgL (β : ℝ) : ℕ := Nat.floor (Real.log β⁻¹ / Real.log 2)

/-- Definitional expansion of `subgL`. -/
theorem subgL_def (β : ℝ) : subgL β = Nat.floor (Real.log β⁻¹ / Real.log 2) := by rfl

/-- Subgaussian **poor** unit vectors `P(β)`: `‖v‖₂ = 1` and
`lawLevyConc v μ (2 * η * √n) ≤ β`. -/
def poorSubg (n : ℕ) (μ : Measure ℂ) (β η : ℝ) : Set (Fin n → ℂ) :=
  {v | ‖WithLp.toLp 2 v‖ = 1 ∧ lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ)) ≤ β}

/-- Definitional expansion of `poorSubg`. -/
theorem poorSubg_def (n : ℕ) (μ : Measure ℂ) (β η : ℝ) :
    poorSubg n μ β η =
      {v | ‖WithLp.toLp 2 v‖ = 1 ∧ lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ)) ≤ β} := by rfl

@[simp, grind =]
theorem mem_poorSubg {n : ℕ} {μ : Measure ℂ} {β η : ℝ} {v : Fin n → ℂ} :
    v ∈ poorSubg n μ β η ↔
      ‖WithLp.toLp 2 v‖ = 1 ∧ lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ)) ≤ β := Iff.rfl

/-- Subgaussian **rich** unit vectors `R(β)`: `‖v‖₂ = 1` and
`β < lawLevyConc v μ (2 * η * √n)`. -/
def richSubg (n : ℕ) (μ : Measure ℂ) (β η : ℝ) : Set (Fin n → ℂ) :=
  {v | ‖WithLp.toLp 2 v‖ = 1 ∧ β < lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ))}

/-- Definitional expansion of `richSubg`. -/
theorem richSubg_def (n : ℕ) (μ : Measure ℂ) (β η : ℝ) :
    richSubg n μ β η =
      {v | ‖WithLp.toLp 2 v‖ = 1 ∧ β < lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ))} := by rfl

@[simp, grind =]
theorem mem_richSubg {n : ℕ} {μ : Measure ℂ} {β η : ℝ} {v : Fin n → ℂ} :
    v ∈ richSubg n μ β η ↔
      ‖WithLp.toLp 2 v‖ = 1 ∧ β < lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ)) := Iff.rfl

/-- Pigeonhole scale stratum `R_j(β)` in the subgaussian setting, parameterized by an
operator-norm upper scale `K`. -/
def richSubgJ (n : ℕ) (μ : Measure ℂ) (K β η f : ℝ) (j : ℕ) : Set (Fin n → ℂ) :=
  {v ∈ richSubg n μ β η |
    lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1)) ≤
      (n : ℝ) ^ ((1 : ℝ) / 100) *
        lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j)}

/-- Definitional expansion of `richSubgJ`. -/
theorem richSubgJ_def (n : ℕ) (μ : Measure ℂ) (K β η f : ℝ) (j : ℕ) :
    richSubgJ n μ K β η f j =
      {v ∈ richSubg n μ β η |
        lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1)) ≤
          (n : ℝ) ^ ((1 : ℝ) / 100) *
            lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j)} := by rfl

@[simp, grind =]
theorem mem_richSubgJ {n : ℕ} {μ : Measure ℂ} {K β η f : ℝ} {j : ℕ} {v : Fin n → ℂ} :
    v ∈ richSubgJ n μ K β η f j ↔
      v ∈ richSubg n μ β η ∧
        lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1)) ≤
          (n : ℝ) ^ ((1 : ℝ) / 100) *
            lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) := Iff.rfl

/-- Dyadic level refinement `R_{j, ℓ}(β)` in the subgaussian setting. -/
def richSubgJL (n : ℕ) (μ : Measure ℂ) (K β η f : ℝ) (j ℓ : ℕ) : Set (Fin n → ℂ) :=
  {v ∈ richSubgJ n μ K β η f j |
    (2 : ℝ) ^ (-(ℓ : ℝ) - 1) <
        lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) ∧
      lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) ≤
        (2 : ℝ) ^ (-(ℓ : ℝ))}

/-- Definitional expansion of `richSubgJL`. -/
theorem richSubgJL_def (n : ℕ) (μ : Measure ℂ) (K β η f : ℝ) (j ℓ : ℕ) :
    richSubgJL n μ K β η f j ℓ =
      {v ∈ richSubgJ n μ K β η f j |
        (2 : ℝ) ^ (-(ℓ : ℝ) - 1) <
            lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) ∧
          lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) ≤
            (2 : ℝ) ^ (-(ℓ : ℝ))} := by rfl

@[simp, grind =]
theorem mem_richSubgJL {n : ℕ} {μ : Measure ℂ} {K β η f : ℝ} {j ℓ : ℕ} {v : Fin n → ℂ} :
    v ∈ richSubgJL n μ K β η f j ℓ ↔
      v ∈ richSubgJ n μ K β η f j ∧
        (2 : ℝ) ^ (-(ℓ : ℝ) - 1) <
            lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) ∧
          lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) ≤
            (2 : ℝ) ^ (-(ℓ : ℝ)) := Iff.rfl

/-- Gaussian-integer approximations `widetilde{R_{j, ℓ}}(β)` in the subgaussian setting. -/
def approxRichSubgJL (n : ℕ) (μ : Measure ℂ) (K β η f : ℝ) (j ℓ : ℕ) :
    Set (Fin n → ℤ × ℤ) :=
  {w : Fin n → ℤ × ℤ |
    ∃ a ∈ richSubgJL n μ K β η f j ℓ, ∃ D : ℂ,
      f ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
      ‖WithLp.toLp 2
        ((((2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ)) : ℝ) : ℂ) • (D • a) -
          gaussianIntVecToComplex w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20)}

/-- Definitional expansion of `approxRichSubgJL`. -/
theorem approxRichSubgJL_def (n : ℕ) (μ : Measure ℂ) (K β η f : ℝ) (j ℓ : ℕ) :
    approxRichSubgJL n μ K β η f j ℓ =
      {w : Fin n → ℤ × ℤ |
        ∃ a ∈ richSubgJL n μ K β η f j ℓ, ∃ D : ℂ,
          f ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
          ‖WithLp.toLp 2
            ((((2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ)) : ℝ) : ℂ) • (D • a) -
              gaussianIntVecToComplex w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20)} := by rfl

@[simp, grind =]
theorem mem_approxRichSubgJL {n : ℕ} {μ : Measure ℂ} {K β η f : ℝ} {j ℓ : ℕ}
    {w : Fin n → ℤ × ℤ} :
    w ∈ approxRichSubgJL n μ K β η f j ℓ ↔
      ∃ a ∈ richSubgJL n μ K β η f j ℓ, ∃ D : ℂ,
        f ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
        ‖WithLp.toLp 2
          ((((2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ)) : ℝ) : ℂ) • (D • a) -
            gaussianIntVecToComplex w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := Iff.rfl

/-- Every vector in `approxRichSubgJL` has bounded Euclidean norm. -/
theorem norm_le_of_mem_approxRichSubgJL {n : ℕ} {μ : Measure ℂ} {K β η f : ℝ} {j ℓ : ℕ}
    (hη : 0 < η) (hKf : 1 ≤ 2 * K * f⁻¹)
    {w : Fin n → ℤ × ℤ} (hw : w ∈ approxRichSubgJL n μ K β η f j ℓ) :
    ‖WithLp.toLp 2 (gaussianIntVecToComplex w)‖ ≤
      (2 * η * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) + (n : ℝ) ^ ((1 : ℝ) / 20) := by
  obtain ⟨a, ha, D, _, hD_hi, hdist⟩ := mem_approxRichSubgJL.mp hw
  let s : ℝ := (2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ))
  have hs_nn : 0 ≤ s := by
    have : 0 ≤ (2 * K * f⁻¹) ^ (-(j : ℤ)) := zpow_nonneg (by linarith) _
    dsimp [s]; positivity
  have hs_le : s ≤ (2 * η * Real.sqrt (n : ℝ))⁻¹ := by
    have hpow_le : (2 * K * f⁻¹) ^ (-(j : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hKf)
    calc s ≤ (2 * η * Real.sqrt (n : ℝ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 * η * Real.sqrt (n : ℝ))⁻¹ := mul_one _
  let v : Fin n → ℂ := (s : ℂ) • (D • a)
  have hv_norm : ‖WithLp.toLp 2 v‖ = s * ‖D‖ := by
    have htoLp : WithLp.toLp 2 v = (s : ℂ) • (D • WithLp.toLp 2 a) := rfl
    rw [htoLp, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_nn,
      ha.1.1.1, mul_one]
  have htri : ‖WithLp.toLp 2 (gaussianIntVecToComplex w)‖ ≤
      ‖WithLp.toLp 2 v‖ + ‖WithLp.toLp 2 (v - gaussianIntVecToComplex w)‖ := by
    have heq : WithLp.toLp 2 (gaussianIntVecToComplex w) =
        WithLp.toLp 2 v - WithLp.toLp 2 (v - gaussianIntVecToComplex w) := by ext i; simp
    rw [heq]; exact norm_sub_le _ _
  have hmul_le : s * ‖D‖ ≤ (2 * η * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) :=
    mul_le_mul hs_le hD_hi (norm_nonneg D) (by positivity)
  linarith [hv_norm, hdist]

/-- `approxRichSubgJL` is always finite whenever `0 < η` and `1 ≤ 2 * K * f⁻¹`. -/
theorem approxRichSubgJL_finite {n : ℕ} {μ : Measure ℂ} {K β η f : ℝ} {j ℓ : ℕ}
    (hη : 0 < η) (hKf : 1 ≤ 2 * K * f⁻¹) :
    (approxRichSubgJL n μ K β η f j ℓ).Finite := by
  let R : ℝ :=
    (2 * η * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) + (n : ℝ) ^ ((1 : ℝ) / 20)
  let B : ℤ := Int.ceil R
  have hpi_fin : (Set.pi (Set.univ : Set (Fin n))
      fun _ : Fin n ↦ Set.Icc (-B) B ×ˢ Set.Icc (-B) B).Finite :=
    Set.Finite.pi fun _ ↦ (Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)
  refine hpi_fin.subset fun w hw i _ ↦ ?_
  have hcoord : ‖gaussianIntToComplex (w i)‖ ≤ R := by
    have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (gaussianIntVecToComplex w)) i
    rw [WithLp.ofLp_toLp, gaussianIntVecToComplex_apply] at h1
    exact h1.trans (norm_le_of_mem_approxRichSubgJL hη hKf hw)
  have hre : |(w i).1| ≤ B := by
    have h1 : |(gaussianIntToComplex (w i)).re| ≤ (B : ℝ) :=
      ((Complex.abs_re_le_norm (gaussianIntToComplex (w i))).trans hcoord).trans (Int.le_ceil R)
    rw [gaussianIntToComplex_re] at h1
    exact_mod_cast h1
  have him : |(w i).2| ≤ B := by
    have h1 : |(gaussianIntToComplex (w i)).im| ≤ (B : ℝ) :=
      ((Complex.abs_im_le_norm (gaussianIntToComplex (w i))).trans hcoord).trans (Int.le_ceil R)
    rw [gaussianIntToComplex_im] at h1
    exact_mod_cast h1
  exact ⟨abs_le.mp hre, abs_le.mp him⟩

end SubgaussianStrataDefs

/-! ### 3. Poor-vector elimination and pigeonhole stratification -/

section PoorAndPigeonhole

/-- **Poor-vector elimination in the subgaussian setting.** Direct corollary of the unconditional
row-exposure bound: `P(∃ v ∈ poorSubg n μ β η, ‖(M + N) v‖₂ ≤ η) ≤ n * β`. -/
theorem eliminate_poor_subgaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {μ : Measure ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : IsIIDComplexMatrix N μ P) {η β : ℝ} (hη : 0 < η) (hβ : 0 ≤ β) :
    P.real {ω | ∃ v ∈ poorSubg n μ β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤ (n : ℝ) * β :=
  eliminate_poor_unconditional M hN (fun _ hv ↦ (mem_poorSubg.mp hv).1) hη hβ
    (fun _ hv ↦ (mem_poorSubg.mp hv).2)

/-- **Pigeonhole scale extraction for subgaussian rich vectors.** Every `v ∈ richSubg n μ β η`
(`0 < β`, `2 ≤ n`, `1 ≤ 2 * K * f⁻¹`, `0 < η`) belongs to `richSubgJ n μ K β η f j` for some
`j ≤ subgJ β n`. -/
theorem pigeonhole_subgaussian {n : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {K β η f : ℝ} (hn : 2 ≤ n) (hβ0 : 0 < β) (hη : 0 < η) (hKf : 1 ≤ 2 * K * f⁻¹)
    {v : Fin n → ℂ} (hv : v ∈ richSubg n μ β η) :
    ∃ j : ℕ, j ≤ subgJ β n ∧ v ∈ richSubgJ n μ K β η f j := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  let g : ℕ → ℝ := fun j ↦ lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j)
  have hmono : ∀ j : ℕ, g j ≤ g (j + 1) := fun j ↦ by
    refine lawLevyConc_mono v μ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (by linarith) j) hKf
  have hpow_gt : 1 < β * ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ (subgJ β n + 1) := by
    have hmul : 100 * Real.log β⁻¹ < ((subgJ β n : ℝ) + 1) * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlogn_pos).mp (Nat.lt_floor_add_one _)
    have hexp_lt : β⁻¹ < Real.exp (((subgJ β n : ℝ) + 1) * ((1 : ℝ) / 100 * Real.log (n : ℝ))) := by
      rw [← Real.exp_log (inv_pos.mpr hβ0)]; exact Real.exp_lt_exp.mpr (by linarith)
    have hrpow_eq : ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ (subgJ β n + 1) =
        Real.exp (((subgJ β n : ℝ) + 1) * ((1 : ℝ) / 100 * Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hn_gt1), ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hrpow_eq]
    have h1 := mul_lt_mul_of_pos_left hexp_lt hβ0
    rwa [mul_inv_cancel₀ hβ0.ne'] at h1
  obtain ⟨j, hj_le, hj_step⟩ := exists_dyadic_step_le_of_increasing hβ0
    (Real.one_le_rpow hn_gt1.le (by norm_num)) hmono (by simpa [g] using hv.2)
    (lawLevyConc_le_one v μ _) hpow_gt
  exact ⟨j, hj_le, hv, hj_step⟩

/-- Every rich unit vector `v ∈ richSubg n μ β η` belongs to `richSubgJL n μ K β η f j ℓ` for some
`j ≤ subgJ β n` and `ℓ ≤ subgL β`. -/
theorem exists_richSubgJL_of_mem_richSubg {n : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {K β η f : ℝ} (hn : 2 ≤ n) (hβ0 : 0 < β) (hη : 0 < η) (hKf : 1 ≤ 2 * K * f⁻¹)
    {v : Fin n → ℂ} (hv : v ∈ richSubg n μ β η) :
    ∃ j : ℕ, j ≤ subgJ β n ∧ ∃ ℓ : ℕ, ℓ ≤ subgL β ∧ v ∈ richSubgJL n μ K β η f j ℓ := by
  obtain ⟨j, hj_le, hvJ⟩ := pigeonhole_subgaussian hn hβ0 hη hKf hv
  have hlo : β < lawLevyConc v μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) :=
    hv.2.trans_le (lawLevyConc_mono v μ
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hKf)))
  obtain ⟨ℓ, hℓ_le, hℓ_lo, hℓ_hi⟩ :=
    exists_dyadic_level_of_mem_Ioc hβ0 hlo (lawLevyConc_le_one v μ _)
  exact ⟨j, hj_le, ℓ, hℓ_le, hvJ, hℓ_lo, hℓ_hi⟩

end PoorAndPigeonhole

/-! ### 4. Diophantine approximation of scaled rich vectors -/

section DiophantineApproxSubgaussian

private lemma exists_nat_exp_rpow_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      A * Real.exp (-c * (n : ℝ) ^ ((k : ℝ) / 500)) ≤
        (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) := by
  let M : ℝ := max 2 (max (2 / c) (2 * Real.log A / c))
  refine ⟨max 2 (Nat.ceil (M ^ (500 : ℕ))), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_le_n : M ^ (500 : ℕ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 500)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hx_ge_M : M ≤ x := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_le_n (by norm_num : (0 : ℝ) ≤ 1 / 500)
    have h2 : (M ^ (500 : ℕ)) ^ ((1 : ℝ) / 500) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ M)]
      norm_num
    rwa [h2] at h1
  have hx_ge2 : 2 ≤ x := (le_max_left _ _).trans hx_ge_M
  have hxk : x ^ k = (n : ℝ) ^ ((k : ℝ) / 500) := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hsq_le : x ^ 2 ≤ x ^ k := pow_le_pow_right₀ (by linarith) hk
  have hx_le : x ≤ x ^ k := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ x) (by omega : 1 ≤ k)
  have h1 : x ≤ (c / 2) * (n : ℝ) ^ ((k : ℝ) / 500) := by
    have hM1 : 2 / c ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge_M
    have hprod : 2 ≤ c * x := by
      have := mul_le_mul_of_nonneg_left hM1 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [← hxk]; nlinarith
  have h2 : Real.log A ≤ (c / 2) * (n : ℝ) ^ ((k : ℝ) / 500) := by
    have hM2 : 2 * Real.log A / c ≤ x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge_M
    have hprod : 2 * Real.log A ≤ c * x := by
      have := mul_le_mul_of_nonneg_left hM2 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [← hxk]; nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : Real.exp (-x) ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    apply Real.exp_le_exp.mpr
    have hx_eq : (n : ℝ) ^ ((2 : ℝ) / 1000) = x := by dsimp [x]; norm_num
    rw [hx_eq]; nlinarith [Real.log_pos one_lt_two]
  have hprod : A * Real.exp (-c * (n : ℝ) ^ ((k : ℝ) / 500)) ≤ Real.exp (-x) := by
    rw [← Real.exp_log hA, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact hprod.trans h2pow

/-- Threshold-free Diophantine approximation for rich vectors: whenever the Diophantine tail term
is at most `β`, every `a ∈ richSubgJL` admits a Gaussian-integer approximation in
`approxRichSubgJL`. -/
theorem approximate_jl_subgaussian_of_tail_le {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) {n : ℕ} (hn : 1 ≤ n) {K β η : ℝ} {j ℓ : ℕ}
    {a : Fin n → ℂ} (hη : 0 < η) (hβ0 : 0 < β) (hKf : 1 ≤ 2 * K * (subgF hμ.one_le β)⁻¹)
    (htail : diophantineConstC hμ.one_le * Real.exp Real.pi *
      (2 * Real.exp (-diophantineConstSmall hμ.one_le * (n : ℝ) ^ ((1 : ℝ) / 10)) +
        subgF hμ.one_le β) ≤ β)
    (ha : a ∈ richSubgJL n μ K β η (subgF hμ.one_le β) j ℓ) :
    ∃ D : ℂ, subgF hμ.one_le β ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
      ∃ v' : Fin n → ℤ × ℤ,
        v' ∈ approxRichSubgJL n μ K β η (subgF hμ.one_le β) j ℓ ∧
        ‖WithLp.toLp 2
          ((((2 * η * Real.sqrt (n : ℝ))⁻¹ *
            (2 * K * (subgF hμ.one_le β)⁻¹) ^ (-(j : ℤ)) : ℝ) : ℂ) • (D • a) -
            gaussianIntVecToComplex v')‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  let f : ℝ := subgF hμ.one_le β
  let s : ℝ := (2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by
    have : 0 < (2 * K * f⁻¹) ^ (-(j : ℤ)) := zpow_pos (zero_lt_one.trans_le hKf) _
    dsimp [s]; positivity
  let w : Fin n → ℂ := (s : ℂ) • a
  by_contra hnone
  have hdist : ∀ t : ℂ, f ≤ ‖t‖ → ‖t‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) →
      (n : ℝ) ^ ((1 : ℝ) / 20) ≤ gaussianIntDist (t • w) := by
    intro t htf htg
    by_contra hlt
    push Not at hlt
    let v' : Fin n → ℤ × ℤ := fun i ↦ (round ((t • w) i).re, round ((t • w) i).im)
    have happrox_norm : ‖WithLp.toLp 2 (t • w - gaussianIntVecToComplex v')‖ ≤
        (n : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← (gaussianIntDist_eq_inf_norm (t • w)).1]; exact hlt.le
    rw [show t • w = (s : ℂ) • (t • a) from smul_comm t (s : ℂ) a] at happrox_norm
    exact hnone ⟨t, htf, htg, v', ⟨a, ha, t, htf, htg, happrox_norm⟩, happrox_norm⟩
  have hdioph := refined_diophantine_explicit hμ w (subgF_pos hμ.one_le hβ0).le
    (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _) hdist 1
  have hsq_exp : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hw_le : lawLevyConc w μ 1 ≤ β := by
    rw [show Real.exp (Real.pi * (1 : ℝ) ^ 2) = Real.exp Real.pi by ring_nf, hsq_exp] at hdioph
    linarith [hdioph, htail]
  have hw_eq : lawLevyConc w μ 1 =
      lawLevyConc a μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j) := by
    have hw_def : w = (s : ℂ) • a := rfl
    rw [hw_def, lawLevyConc_smul a μ (Complex.ofReal_ne_zero.mpr hs_pos.ne') 1,
      Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    congr 1; dsimp [s]; rw [one_div, mul_inv, inv_inv, zpow_neg, zpow_natCast, inv_inv]
  have hgt : β < lawLevyConc w μ 1 := by
    rw [hw_eq]
    exact ha.1.1.2.trans_le (lawLevyConc_mono a μ
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hKf)))
  linarith

private lemma exp_pi_lt_sixty : Real.exp Real.pi < 60 := by
  have h1 : Real.exp Real.pi < Real.exp 4 := Real.exp_lt_exp.mpr Real.pi_lt_four
  have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
  linarith [h1, h2, h4, show (2.72 : ℝ) ^ 4 < 60 by norm_num]

/-- Existence of a threshold `N₀(Cξ)` above which the Diophantine tail bound holds for all
`β ≥ 2 ^ (-n ^ (2 / 1000))`. -/
theorem exists_subgApprox_threshold {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {β : ℝ},
        (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β →
        diophantineConstC hCξ * Real.exp Real.pi *
          (2 * Real.exp (-diophantineConstSmall hCξ * (n : ℝ) ^ ((1 : ℝ) / 10)) +
            subgF hCξ β) ≤ β := by
  let Cd : ℝ := diophantineConstC hCξ
  let cd : ℝ := diophantineConstSmall hCξ
  have hCd1 : 1 ≤ Cd := one_le_diophantineConstC hCξ
  obtain ⟨N₀, hN₀2, hN₀⟩ := exists_nat_exp_rpow_le (A := 300 * Cd) (c := cd) (k := 50)
    (by positivity) (diophantineConstSmall_pos hCξ) (by omega)
  refine ⟨N₀, hN₀2, fun {n} hn {β} hβ_lb ↦ ?_⟩
  have hexp_bound : 300 * Cd * Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤
      (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) := by
    have h50 : ((50 : ℕ) : ℝ) / 500 = (1 : ℝ) / 10 := by norm_num
    have hraw := hN₀ n hn
    rwa [h50] at hraw
  have hpi := exp_pi_lt_sixty
  have hterm1 : Cd * Real.exp Real.pi * subgF hCξ β ≤ (3 / 5 : ℝ) * β := by
    rw [subgF_def]
    have hβ_pos : 0 < β := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hβ_lb
    have hcancel : Cd * Real.exp Real.pi * (β / (100 * Cd)) = (Real.exp Real.pi / 100) * β := by
      field_simp [(zero_lt_one.trans_le hCd1).ne']
    rw [hcancel]; nlinarith
  have hterm2 : Cd * Real.exp Real.pi * (2 * Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10))) ≤
      (2 / 5 : ℝ) * β := by
    have hpos : 0 < Cd * Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10)) := by positivity
    have hle1 : Cd * Real.exp Real.pi * (2 * Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10))) ≤
        (2 / 5 : ℝ) * (300 * Cd * Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10))) := by nlinarith
    exact hle1.trans (mul_le_mul_of_nonneg_left (hexp_bound.trans hβ_lb) (by norm_num))
  linarith

/-- Canonical dimension threshold `N₀(Cξ) ≥ 2` for Diophantine approximation of subgaussian rich
vectors. -/
def subgApproxN0 {Cξ : ℝ} (hCξ : 1 ≤ Cξ) : ℕ :=
  (exists_subgApprox_threshold hCξ).choose

/-- Definitional expansion of `subgApproxN0`. -/
theorem subgApproxN0_def {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    subgApproxN0 hCξ = (exists_subgApprox_threshold hCξ).choose := by rfl

/-- `2 ≤ subgApproxN0 hCξ`. -/
theorem two_le_subgApproxN0 {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    2 ≤ subgApproxN0 hCξ :=
  (exists_subgApprox_threshold hCξ).choose_spec.1

/-- **Diophantine approximation of scaled rich vectors.** For `n ≥ subgApproxN0 hμ.one_le`,
`β ≥ 2 ^ (-n ^ (2 / 1000))`, `0 < η`, and `1 ≤ 2 * K * f⁻¹`, every `a ∈ richSubgJL` admits a
complex scale `D` with `f ≤ ‖D‖ ≤ n ^ (1 / 20)` and a Gaussian-integer vector
`v' ∈ approxRichSubgJL` within Euclidean distance `n ^ (1 / 20)` of the scaled vector. -/
theorem approximate_jl_subgaussian {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) {n : ℕ} (hn : subgApproxN0 hμ.one_le ≤ n)
    {K β η : ℝ} {j ℓ : ℕ} {a : Fin n → ℂ}
    (hη : 0 < η) (hβ_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β)
    (hKf : 1 ≤ 2 * K * (subgF hμ.one_le β)⁻¹)
    (ha : a ∈ richSubgJL n μ K β η (subgF hμ.one_le β) j ℓ) :
    ∃ D : ℂ, subgF hμ.one_le β ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
      ∃ v' : Fin n → ℤ × ℤ,
        v' ∈ approxRichSubgJL n μ K β η (subgF hμ.one_le β) j ℓ ∧
        ‖WithLp.toLp 2
          ((((2 * η * Real.sqrt (n : ℝ))⁻¹ *
            (2 * K * (subgF hμ.one_le β)⁻¹) ^ (-(j : ℤ)) : ℝ) : ℂ) • (D • a) -
            gaussianIntVecToComplex v')‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) ((two_le_subgApproxN0 hμ.one_le).trans hn)
  have hβ0 : 0 < β := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hβ_lb
  exact approximate_jl_subgaussian_of_tail_le hμ hn1 hη hβ0 hKf
    ((exists_subgApprox_threshold hμ.one_le).choose_spec.2 hn hβ_lb) ha

end DiophantineApproxSubgaussian

/-! ### 5. 7-disk complex covering and safe Euclidean perturbation -/

section SevenDiskCovering

private def sevenDiskCenter (r : ℝ) : Fin 7 → ℂ
  | 0 => 0
  | 1 => ((Real.sqrt 3 * r : ℝ) : ℂ)
  | 2 => ((-Real.sqrt 3 * r : ℝ) : ℂ)
  | 3 => ((Real.sqrt 3 / 2 * r : ℝ) : ℂ) + ((3 / 2 * r : ℝ) : ℂ) * Complex.I
  | 4 => ((-Real.sqrt 3 / 2 * r : ℝ) : ℂ) + ((3 / 2 * r : ℝ) : ℂ) * Complex.I
  | 5 => ((Real.sqrt 3 / 2 * r : ℝ) : ℂ) + ((-3 / 2 * r : ℝ) : ℂ) * Complex.I
  | 6 => ((-Real.sqrt 3 / 2 * r : ℝ) : ℂ) + ((-3 / 2 * r : ℝ) : ℂ) * Complex.I

private lemma exists_sevenDiskCenter_dist_le {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ 2 * r) :
    ∃ k : Fin 7, ‖z - sevenDiskCenter r k‖ ≤ r := by
  by_cases hz1 : ‖z‖ ≤ r
  · exact ⟨0, by simpa [sevenDiskCenter] using hz1⟩
  · push Not at hz1
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hquad : ‖z‖ ^ 2 + 2 * r ^ 2 ≤ 3 * r * ‖z‖ := by nlinarith
    have hsq_check : ∀ k : Fin 7,
        (z.re - (sevenDiskCenter r k).re) ^ 2 + (z.im - (sevenDiskCenter r k).im) ^ 2 ≤ r ^ 2 →
        ‖z - sevenDiskCenter r k‖ ≤ r := fun k hk ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).mp ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]
      nlinarith
    have h9sq : (3 * r * ‖z‖) ^ 2 = 9 * r ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
      rw [mul_pow, mul_pow, ← hz_sq]; ring
    by_cases hcase : Real.sqrt 3 * |z.im| ≤ |z.re|
    · have hdom : 3 * r * ‖z‖ ≤ 2 * Real.sqrt 3 * r * |z.re| := by
        have h1 : 3 * z.im ^ 2 ≤ z.re ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hcase 2
          rwa [mul_pow, hsq3, sq_abs, sq_abs] at hsq
        have hsq_ge : (3 * r * ‖z‖) ^ 2 ≤ (2 * Real.sqrt 3 * r * |z.re|) ^ 2 := by
          have hr' : (2 * Real.sqrt 3 * r * |z.re|) ^ 2 = 12 * r ^ 2 * z.re ^ 2 := by
            have hstep : (2 * Real.sqrt 3 * r * |z.re|) ^ 2 =
                4 * (Real.sqrt 3) ^ 2 * r ^ 2 * |z.re| ^ 2 := by ring
            rw [hstep, hsq3, sq_abs]; ring
          rw [h9sq, hr']; nlinarith [sq_nonneg r]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq_ge
      by_cases hx : 0 ≤ z.re
      · refine ⟨1, hsq_check 1 ?_⟩
        rw [abs_of_nonneg hx] at hdom
        simp only [sevenDiskCenter, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        nlinarith [hsq3, hz_sq, hquad, hdom]
      · refine ⟨2, hsq_check 2 ?_⟩
        rw [abs_of_neg (lt_of_not_ge hx)] at hdom
        simp only [sevenDiskCenter, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        nlinarith [hsq3, hz_sq, hquad, hdom]
    · push Not at hcase
      have hdom : 3 * r * ‖z‖ ≤ r * (Real.sqrt 3 * |z.re| + 3 * |z.im|) := by
        have hsq_ge : (3 * r * ‖z‖) ^ 2 ≤ (r * (Real.sqrt 3 * |z.re| + 3 * |z.im|)) ^ 2 := by
          have hr' : (r * (Real.sqrt 3 * |z.re| + 3 * |z.im|)) ^ 2 =
              r ^ 2 * (3 * z.re ^ 2 + 6 * Real.sqrt 3 * |z.re| * |z.im| + 9 * z.im ^ 2) := by
            have hstep : (r * (Real.sqrt 3 * |z.re| + 3 * |z.im|)) ^ 2 =
                r ^ 2 * ((Real.sqrt 3) ^ 2 * |z.re| ^ 2 +
                  6 * Real.sqrt 3 * |z.re| * |z.im| + 9 * |z.im| ^ 2) := by ring
            rw [hstep, hsq3, sq_abs, sq_abs]
          have hcross : z.re ^ 2 ≤ Real.sqrt 3 * |z.re| * |z.im| := by
            rw [← sq_abs]; nlinarith [abs_nonneg z.re]
          rw [h9sq, hr']; nlinarith [sq_nonneg r]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq_ge
      have hquad_ok : ∀ sx sy : ℝ, sx ^ 2 = 1 → sy ^ 2 = 1 →
          sx * z.re = |z.re| → sy * z.im = |z.im| →
          (z.re - sx * Real.sqrt 3 / 2 * r) ^ 2 + (z.im - sy * (3 / 2) * r) ^ 2 ≤ r ^ 2 := by
        intro sx sy hsx hsy hzx hzy
        have hexp : (z.re - sx * Real.sqrt 3 / 2 * r) ^ 2 + (z.im - sy * (3 / 2) * r) ^ 2 =
            (z.re ^ 2 + z.im ^ 2) + ((sx ^ 2 * (Real.sqrt 3) ^ 2 / 4 + sy ^ 2 * (9 / 4)) * r ^ 2) -
              r * (Real.sqrt 3 * (sx * z.re) + 3 * (sy * z.im)) := by ring
        rw [hexp, hsx, hsy, hsq3, hzx, hzy]; nlinarith
      by_cases hx : 0 ≤ z.re <;> by_cases hy : 0 ≤ z.im
      · refine ⟨3, hsq_check 3 ?_⟩
        simpa [sevenDiskCenter] using hquad_ok 1 1 (by norm_num) (by norm_num)
          (by simpa using (abs_of_nonneg hx).symm) (by simpa using (abs_of_nonneg hy).symm)
      · refine ⟨5, hsq_check 5 ?_⟩
        have h5 := hquad_ok 1 (-1) (by norm_num) (by norm_num)
          (by simpa using (abs_of_nonneg hx).symm)
          (by simpa using (abs_of_neg (lt_of_not_ge hy)).symm)
        simp only [sevenDiskCenter, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        linarith
      · refine ⟨4, hsq_check 4 ?_⟩
        have h4 := hquad_ok (-1) 1 (by norm_num) (by norm_num)
          (by simpa using (abs_of_neg (lt_of_not_ge hx)).symm)
          (by simpa using (abs_of_nonneg hy).symm)
        simp only [sevenDiskCenter, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        linarith
      · refine ⟨6, hsq_check 6 ?_⟩
        have h6 := hquad_ok (-1) (-1) (by norm_num) (by norm_num)
          (by simpa using (abs_of_neg (lt_of_not_ge hx)).symm)
          (by simpa using (abs_of_neg (lt_of_not_ge hy)).symm)
        simp only [sevenDiskCenter, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        linarith

/-- **7-disk covering inequality for `complexLevyConc`.** For any `0 ≤ r`, doubling the radius
increases `complexLevyConc` by at most a factor of `7`. -/
theorem complexLevyConc_two_mul_le {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω)
    [IsFiniteMeasure P] {r : ℝ} (hr : 0 ≤ r) :
    complexLevyConc X P (2 * r) ≤ 7 * complexLevyConc X P r := by
  refine complexLevyConc_le_of_forall fun x ↦ ?_
  have hcover : {ω | ‖X ω - x‖ ≤ 2 * r} ⊆
      ⋃ k : Fin 7, {ω | ‖X ω - (x + sevenDiskCenter r k)‖ ≤ r} := by
    intro ω hω
    obtain ⟨k, hk⟩ := exists_sevenDiskCenter_dist_le hr hω
    exact Set.mem_iUnion.mpr ⟨k, by simpa [sub_add_eq_sub_sub] using hk⟩
  calc P.real {ω | ‖X ω - x‖ ≤ 2 * r}
      ≤ P.real (⋃ k : Fin 7, {ω | ‖X ω - (x + sevenDiskCenter r k)‖ ≤ r}) :=
        measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ k : Fin 7, P.real {ω | ‖X ω - (x + sevenDiskCenter r k)‖ ≤ r} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin 7, complexLevyConc X P r :=
        Finset.sum_le_sum fun k _ ↦ measureReal_norm_sub_le_complexLevyConc X P r _
    _ = 7 * complexLevyConc X P r := by simp [nsmul_eq_mul]

/-- **7-disk covering inequality for `lawLevyConc`.** For any `0 ≤ r`,
`lawLevyConc v μ (2 * r) ≤ 7 * lawLevyConc v μ r`. -/
theorem lawLevyConc_two_mul_le {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) :
    lawLevyConc v μ (2 * r) ≤ 7 * lawLevyConc v μ r := by
  rw [lawLevyConc_def, lawLevyConc_def]
  exact complexLevyConc_two_mul_le _ _ hr

/-- Safe Euclidean perturbation bound for `lawLevyConc` under centered `C`-subgaussian laws:
handles `a = b` cleanly without degenerating at `0 / 0`. -/
theorem lawLevyConc_le_add_exp_of_dist_le {n : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {a b : Fin n → ℂ} {d r₁ r₂ : ℝ} (hab : ‖WithLp.toLp 2 (a - b)‖ ≤ d)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    lawLevyConc a μ r₁ ≤
      lawLevyConc b μ (r₁ + r₂) + 3 * Real.exp (-subgaussianConcConst C * r₂ ^ 2 / d ^ 2) := by
  by_cases h0 : ‖WithLp.toLp 2 (a - b)‖ = 0
  · have hab_eq : a = b := sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp h0))
    subst hab_eq
    linarith [lawLevyConc_mono a μ (by linarith : r₁ ≤ r₁ + r₂),
      Real.exp_pos (-subgaussianConcConst C * r₂ ^ 2 / d ^ 2)]
  · have hpos : 0 < ‖WithLp.toLp 2 (a - b)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hdiv_le : subgaussianConcConst C * r₂ ^ 2 / d ^ 2 ≤
        subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (subgaussianConcConst_nonneg C) (sq_nonneg r₂))
        (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hab 2)
    have hexp_le :
        Real.exp (-subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2) ≤
          Real.exp (-subgaussianConcConst C * r₂ ^ 2 / d ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [show -subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2 =
            -(subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2) by ring,
          show -subgaussianConcConst C * r₂ ^ 2 / d ^ 2 =
            -(subgaussianConcConst C * r₂ ^ 2 / d ^ 2) by ring]
      linarith
    linarith [lawLevyConc_add_ge_sub_subgaussian hsub hmean a b hr₁ hr₂]

end SevenDiskCovering

/-! ### 6. Row-Markov union bound for subgaussian rich strata -/

section UnionBoundSubgaussian

private lemma exists_good_rows_of_norm_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) {K : ℝ} (hK : 0 < K) (hn : 1 ≤ n)
    (hnorm : ‖WithLp.toLp 2 (A *ᵥ w)‖ ≤ 3 * K * (n : ℝ) ^ ((1 : ℝ) / 20)) :
    ∃ S : Finset (Fin n),
      S.card = n - Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) ∧
      ∀ i ∈ S, ‖(A *ᵥ w) i‖ ≤ 3 * K := by
  classical
  let m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 3 * K < ‖(A *ᵥ w) i‖
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_le : B.card ≤ m := by
    by_contra hgt
    push Not at hgt
    have hB_gt : (n : ℝ) ^ ((1 : ℝ) / 10) < (B.card : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
    have hsq_lb : (B.card : ℝ) * (3 * K) ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 := by
      calc (B.card : ℝ) * (3 * K) ^ 2
          = ∑ _i ∈ B, (3 * K) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ B, ‖(A *ᵥ w) i‖ ^ 2 := Finset.sum_le_sum fun i hi ↦
            pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hi).2.le 2
        _ ≤ ∑ i : Fin n, ‖(A *ᵥ w) i‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    have hsq_ub : ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 ≤ (3 * K) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rwa [mul_pow, h2] at h1
    have hstrict : (3 * K) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) < (B.card : ℝ) * (3 * K) ^ 2 := by
      rw [mul_comm ((B.card : ℝ))]; exact mul_lt_mul_of_pos_left hB_gt (by positivity)
    linarith
  have hcompl_ge : n - m ≤ (Bᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcompl_ge
  refine ⟨S, hS_card, fun i hiS ↦ ?_⟩
  have hi_notB : i ∉ B := Finset.mem_compl.mp (hS_sub hiS)
  simpa [B] using hi_notB

private lemma probReal_forall_row_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℂ}
    (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hN : IsIIDComplexMatrix N μ P) (w : Fin n → ℂ) (R : ℝ) (S : Finset (Fin n)) :
    P.real {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ w) i‖ ≤ R} ≤
      lawLevyConc w μ R ^ S.card := by
  obtain ⟨hmeas, _, hlaw⟩ := isIIDComplexMatrix_iff.mp hN
  let rowFn : Fin n → Ω → (Fin n → ℂ) := fun i ω j ↦ N ω i j
  let sets : Fin n → Set (Fin n → ℂ) :=
    fun i ↦ {r : Fin n → ℂ | ‖(∑ j : Fin n, w j * r j) - (-(M *ᵥ w) i)‖ ≤ R}
  have hsets_meas : ∀ i : Fin n, i ∈ S → MeasurableSet (sets i) := fun i _ ↦
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hset_eq : {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ w) i‖ ≤ R} =
      ⋂ i ∈ S, rowFn i ⁻¹' sets i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, sets, rowFn]
    refine forall₂_congr fun i _ ↦ ?_
    have halg : ((M + N ω) *ᵥ w) i = (∑ j : Fin n, w j * N ω i j) - (-(M *ᵥ w) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
        sub_neg_eq_add, add_comm]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [halg]
  rw [hset_eq, measureReal_def,
    hN.iIndepFun_rows.measure_inter_preimage_eq_mul S hsets_meas, ENNReal.toReal_prod]
  have hterm : ∀ i ∈ S, (P (rowFn i ⁻¹' sets i)).toReal ≤ lawLevyConc w μ R := fun i _ ↦ by
    change P.real {ω | ‖(∑ j : Fin n, w j * N ω i j) - (-(M *ᵥ w) i)‖ ≤ R} ≤ lawLevyConc w μ R
    have h1 : P.real {ω | ‖(∑ j : Fin n, w j * N ω i j) - (-(M *ᵥ w) i)‖ ≤ R} ≤
        vecLevyConc w (fun j ω ↦ N ω i j) P R := by
      rw [vecLevyConc_def]; exact measureReal_norm_sub_le_complexLevyConc _ P R _
    exact h1.trans_eq (vecLevyConc_eq_lawLevyConc w (fun j ↦ hmeas i j) (hN.iIndepFun_row i)
      (fun j ↦ hlaw i j) R)
  calc ∏ i ∈ S, (P (rowFn i ⁻¹' sets i)).toReal
      ≤ ∏ _i ∈ S, lawLevyConc w μ R := by
        gcongr with i hi
        exact hterm i hi
    _ = lawLevyConc w μ R ^ S.card := by simp

/-- **Row-Markov union bound for subgaussian rich strata (explicit sum form).**
For `n ≥ subgApproxN0 hμ.one_le`, `‖M‖ ≤ K`, `2 * subgOpNormConst hsub.pos * √n ≤ K`,
and `β ≥ 2 ^ (-n ^ (2 / 1000))`, the probability that `M + N` contracts a vector in `richSubgJL`
below `η` is bounded by the binomial factor `Nat.choose n ⌊n^{1/10}⌋` times the sum over
`approxRichSubgJL` of `lawLevyConc v' μ (3 * K) ^ (n - ⌊n^{1/10}⌋)`, plus `2 * exp (-n)`. -/
theorem union_bound_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (hμ : IsGoodComplexLaw μ Cξ) {n : ℕ} (hn : subgApproxN0 hμ.one_le ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hN : IsIIDComplexMatrix N μ P)
    {K β η : ℝ} {j ℓ : ℕ}
    (hη : 0 < η) (hβ_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β)
    (hKf : 1 ≤ 2 * K * (subgF hμ.one_le β)⁻¹)
    (hK : 2 * subgOpNormConst hsub.pos * Real.sqrt (n : ℝ) ≤ K)
    (hM : ‖M‖ ≤ K) :
    let f := subgF hμ.one_le β
    let m := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
    let F := (approxRichSubgJL_finite (n := n) (μ := μ) (K := K) (β := β) (η := η)
      (f := f) (j := j) (ℓ := ℓ) hη hKf).toFinset
    P.real {ω | ∃ a ∈ richSubgJL n μ K β η f j ℓ, ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ≤
      (Nat.choose n m : ℝ) *
        (∑ v' ∈ F, lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ^ (n - m)) +
      2 * Real.exp (-(n : ℝ)) := by
  intro f m F
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) ((two_le_subgApproxN0 hμ.one_le).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn_ge1
  have hK_ge2 : 2 ≤ K := by nlinarith [subgOpNormConst_one_le hsub.pos]
  let E : Set Ω :=
    {ω | ∃ a ∈ richSubgJL n μ K β η f j ℓ, ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η}
  let O_bad : Set Ω := {ω | subgOpNormConst hsub.pos * Real.sqrt (n : ℝ) ≤ ‖N ω‖}
  let O_good : Set Ω := {ω | ‖N ω‖ < subgOpNormConst hsub.pos * Real.sqrt (n : ℝ)}
  have hsplit_prob : P.real E ≤ P.real (E ∩ O_good) + P.real O_bad := by
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans (measureReal_union_le _ _)
    by_cases hbad : subgOpNormConst hsub.pos * Real.sqrt (n : ℝ) ≤ ‖N ω‖
    · exact Or.inr hbad
    · exact Or.inl ⟨hω, lt_of_not_ge hbad⟩
  have hbad_le : P.real O_bad ≤ 2 * Real.exp (-(n : ℝ)) :=
    subgOpNormConst_spec hsub.pos n hsub hmean hN
  let goodSubsets : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (n - m)
  have hsub_union : E ∩ O_good ⊆
      ⋃ v' ∈ F, ⋃ S ∈ goodSubsets,
        {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * K} := by
    rintro ω ⟨⟨a, ha, ha_norm⟩, hN_lt⟩
    change ‖N ω‖ < subgOpNormConst hsub.pos * Real.sqrt (n : ℝ) at hN_lt
    obtain ⟨D, _, hD_hi, v', hv'_mem, hv'_dist⟩ :=
      approximate_jl_subgaussian hμ hn hη hβ_lb hKf ha
    let s : ℝ := (2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ))
    have hs_nn : 0 ≤ s := by
      have : 0 ≤ (2 * K * f⁻¹) ^ (-(j : ℤ)) := zpow_nonneg (by linarith) _
      dsimp [s]; positivity
    have hs_le : s ≤ (2 * η * Real.sqrt (n : ℝ))⁻¹ := by
      have hpow_le : (2 * K * f⁻¹) ^ (-(j : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hKf)
      calc s ≤ (2 * η * Real.sqrt (n : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 * η * Real.sqrt (n : ℝ))⁻¹ := mul_one _
    let v : Fin n → ℂ := (s : ℂ) • (D • a)
    have hv_mul : ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤
        (1 / 2 : ℝ) * K * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have hlin : WithLp.toLp 2 ((M + N ω) *ᵥ v) =
          (s : ℂ) • (D • WithLp.toLp 2 ((M + N ω) *ᵥ a)) := by
        ext i; simp [v, Matrix.mulVec_smul]
      rw [hlin, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_nn, ← mul_assoc]
      have hpart1 : s * ‖D‖ * ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤
          (2 * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) := by
        calc s * ‖D‖ * ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖
            ≤ (2 * η * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) * η := by gcongr
          _ = (2 * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) := by
              field_simp [hη.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      have hpart2 : (2 * Real.sqrt (n : ℝ))⁻¹ ≤ (1 / 2 : ℝ) * K := by
        have h1 : (2 * Real.sqrt (n : ℝ))⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div, one_div, one_div]; exact inv_anti₀ zero_lt_two (by linarith)
        nlinarith
      exact hpart1.trans (mul_le_mul_of_nonneg_right hpart2 (Real.rpow_nonneg hn_pos.le _))
    have hop_le : ‖M + N ω‖ ≤ (3 / 2 : ℝ) * K := by
      linarith [norm_add_le M (N ω)]
    have hdiff_le : ‖WithLp.toLp 2 ((M + N ω) *ᵥ (gaussianIntVecToComplex v' - v))‖ ≤
        (3 / 2 : ℝ) * K * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have hlin : ‖WithLp.toLp 2 ((M + N ω) *ᵥ (gaussianIntVecToComplex v' - v))‖ ≤
          ‖M + N ω‖ * ‖WithLp.toLp 2 (gaussianIntVecToComplex v' - v)‖ :=
        ((M + N ω).toEuclideanLin.toContinuousLinearMap).le_opNorm
          (WithLp.toLp 2 (gaussianIntVecToComplex v' - v))
      have hsymm : ‖WithLp.toLp 2 (gaussianIntVecToComplex v' - v)‖ =
          ‖WithLp.toLp 2 (v - gaussianIntVecToComplex v')‖ := by
        rw [show WithLp.toLp 2 (gaussianIntVecToComplex v' - v) =
            -WithLp.toLp 2 (v - gaussianIntVecToComplex v') by ext i; simp, norm_neg]
      rw [hsymm] at hlin
      exact hlin.trans (mul_le_mul hop_le hv'_dist (norm_nonneg _) (by positivity))
    have hv'_norm : ‖WithLp.toLp 2 ((M + N ω) *ᵥ gaussianIntVecToComplex v')‖ ≤
        3 * K * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have hdecomp : WithLp.toLp 2 ((M + N ω) *ᵥ gaussianIntVecToComplex v') =
          WithLp.toLp 2 ((M + N ω) *ᵥ v) +
            WithLp.toLp 2 ((M + N ω) *ᵥ (gaussianIntVecToComplex v' - v)) := by
        ext i; simp [Matrix.mulVec_sub]
      have htri := hdecomp ▸ norm_add_le (WithLp.toLp 2 ((M + N ω) *ᵥ v))
        (WithLp.toLp 2 ((M + N ω) *ᵥ (gaussianIntVecToComplex v' - v)))
      nlinarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 20)]
    obtain ⟨S, hS_card, hS_good⟩ := exists_good_rows_of_norm_mulVec_le (M + N ω)
      (gaussianIntVecToComplex v') (by linarith) hn1 hv'_norm
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr hv'_mem)
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩) hS_good)
  have hgood_le : P.real (E ∩ O_good) ≤
      (Nat.choose n m : ℝ) *
        (∑ v' ∈ F, lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ^ (n - m)) := by
    have hm_le_n : m ≤ n := Nat.floor_le_of_le (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) / 10 ≤ 1))
    have hcard_good : (goodSubsets.card : ℝ) = (Nat.choose n m : ℝ) := by
      simp only [goodSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_symm hm_le_n
    calc P.real (E ∩ O_good)
        ≤ P.real (⋃ v' ∈ F, ⋃ S ∈ goodSubsets,
            {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * K}) :=
          measureReal_mono hsub_union (measure_ne_top P _)
      _ ≤ ∑ v' ∈ F, P.real (⋃ S ∈ goodSubsets,
            {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * K}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ v' ∈ F, ∑ S ∈ goodSubsets,
            P.real {ω | ∀ i ∈ S, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * K} :=
          Finset.sum_le_sum fun v' _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ v' ∈ F, ∑ _S ∈ goodSubsets,
            lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ^ (n - m) := by
          refine Finset.sum_le_sum fun v' _ ↦ Finset.sum_le_sum fun S hS ↦ ?_
          simpa only [(Finset.mem_powersetCard.mp hS).2] using
            probReal_forall_row_le M hN (gaussianIntVecToComplex v') (3 * K) S
      _ = (Nat.choose n m : ℝ) *
            (∑ v' ∈ F, lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ^ (n - m)) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_good, Finset.mul_sum]
  linarith

/-- Uniform-bound cardinality form of `union_bound_subgaussian`: if
`lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ≤ B` for every `v' ∈ approxRichSubgJL`, then
the probability is bounded by `n.choose ⌊n^{1/10}⌋ * ncard * B ^ (n - ⌊n^{1/10}⌋) + 2 exp(-n)`. -/
theorem union_bound_subgaussian_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (hμ : IsGoodComplexLaw μ Cξ) {n : ℕ} (hn : subgApproxN0 hμ.one_le ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hN : IsIIDComplexMatrix N μ P)
    {K β η B : ℝ} {j ℓ : ℕ}
    (hη : 0 < η) (hβ_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β)
    (hKf : 1 ≤ 2 * K * (subgF hμ.one_le β)⁻¹)
    (hK : 2 * subgOpNormConst hsub.pos * Real.sqrt (n : ℝ) ≤ K)
    (hM : ‖M‖ ≤ K)
    (hbound : ∀ v' ∈ approxRichSubgJL n μ K β η (subgF hμ.one_le β) j ℓ,
      lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ≤ B) :
    let f := subgF hμ.one_le β
    let m := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
    P.real {ω | ∃ a ∈ richSubgJL n μ K β η f j ℓ, ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ≤
      (Nat.choose n m : ℝ) * ((approxRichSubgJL n μ K β η f j ℓ).ncard : ℝ) * B ^ (n - m) +
        2 * Real.exp (-(n : ℝ)) := by
  intro f m
  have hsum := union_bound_subgaussian (j := j) (ℓ := ℓ) hsub hmean hμ hn M hN hη hβ_lb hKf hK hM
  let hfin := approxRichSubgJL_finite (n := n) (μ := μ) (K := K) (β := β) (η := η)
    (f := f) (j := j) (ℓ := ℓ) hη hKf
  have hsum_le :
      (∑ v' ∈ hfin.toFinset, lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ^ (n - m)) ≤
        ((approxRichSubgJL n μ K β η f j ℓ).ncard : ℝ) * B ^ (n - m) := by
    calc ∑ v' ∈ hfin.toFinset, lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ^ (n - m)
        ≤ ∑ _v' ∈ hfin.toFinset, B ^ (n - m) := Finset.sum_le_sum fun v' hv' ↦
          pow_le_pow_left₀ (lawLevyConc_nonneg _ _ _)
            (hbound v' ((Set.Finite.mem_toFinset hfin).mp hv')) (n - m)
      _ = ((approxRichSubgJL n μ K β η f j ℓ).ncard : ℝ) * B ^ (n - m) := by
          rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
  have hmul :
      (Nat.choose n m : ℝ) *
        (∑ v' ∈ hfin.toFinset, lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ^ (n - m)) ≤
        (Nat.choose n m : ℝ) * ((approxRichSubgJL n μ K β η f j ℓ).ncard : ℝ) * B ^ (n - m) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
  linarith [hsum, hmul]

end UnionBoundSubgaussian

/-! ### 7. Small-ball probability control for Gaussian-integer approximations -/

section ControlSBPSubgaussian

/-- Canonical uniform anti-concentration constant `c₀ ∈ (0, 1)` for a `Cξ`-good complex law `μ`. -/
def subgAntiConcConst {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) : ℝ :=
  (exists_anticoncentration_of_isGoodComplexLaw hμ).choose

/-- Definitional expansion of `subgAntiConcConst`. -/
theorem subgAntiConcConst_def {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) :
    subgAntiConcConst hμ = (exists_anticoncentration_of_isGoodComplexLaw hμ).choose := by rfl

/-- `0 < subgAntiConcConst hμ`. -/
theorem subgAntiConcConst_pos {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) :
    0 < subgAntiConcConst hμ :=
  (exists_anticoncentration_of_isGoodComplexLaw hμ).choose_spec.1

/-- `subgAntiConcConst hμ < 1`. -/
theorem subgAntiConcConst_lt_one {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) :
    subgAntiConcConst hμ < 1 :=
  (exists_anticoncentration_of_isGoodComplexLaw hμ).choose_spec.2.1

/-- Uniform anti-concentration property of `subgAntiConcConst hμ`: every unit vector `v` satisfies
`lawLevyConc v μ c₀ ≤ 1 - c₀`. -/
theorem subgAntiConcConst_spec {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) (n : ℕ) (v : Fin n → ℂ) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    lawLevyConc v μ (subgAntiConcConst hμ) ≤ 1 - subgAntiConcConst hμ :=
  (exists_anticoncentration_of_isGoodComplexLaw hμ).choose_spec.2.2 n v hv

/-- **Small-ball probability control for Gaussian-integer approximations (explicit tail form).**
Whenever the subgaussian tail `3 * exp (-c * n^{9/10})` is at most `min (u₀ / 2) (2 ^ (-ℓ))` and
`4 * η * √n * (2 * K * f⁻¹)^{J + 1} ≤ v₀`, every `v' ∈ approxRichSubgJL` satisfies
`lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ≤ min (1 - u₀ / 2) (8 * n^{1/100} * 2^{-ℓ})`. -/
theorem control_sbp_subgaussian {n : ℕ} (hn : 1 ≤ n) {C : ℝ} {μ : Measure ℂ}
    [IsProbabilityMeasure μ] (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {K β η f u₀ v₀ : ℝ} {j ℓ : ℕ}
    (hη : 0 < η) (hf : 0 < f) (hKf : 1 ≤ 2 * K * f⁻¹)
    (hK : 2 * Real.sqrt (n : ℝ) ≤ K)
    (hj : j ≤ subgJ β n)
    (hanti : ∀ a : Fin n → ℂ, ‖WithLp.toLp 2 a‖ = 1 → lawLevyConc a μ v₀ ≤ 1 - u₀)
    (hrad_v₀ : 4 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (subgJ β n + 1) ≤ v₀)
    (htail_u₀ : 3 * Real.exp (-subgaussianConcConst C * (n : ℝ) ^ ((9 : ℝ) / 10)) ≤ u₀ / 2)
    (htail_ℓ : 3 * Real.exp (-subgaussianConcConst C * (n : ℝ) ^ ((9 : ℝ) / 10)) ≤
      (2 : ℝ) ^ (-(ℓ : ℝ)))
    {v' : Fin n → ℤ × ℤ} (hv' : v' ∈ approxRichSubgJL n μ K β η f j ℓ) :
    lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ≤
      min (1 - u₀ / 2) (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) := by
  obtain ⟨a, ha, D, hD_lo, _, hdist⟩ := mem_approxRichSubgJL.mp hv'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK_pos : 0 < K := by linarith [Real.sqrt_pos.mpr hn_pos]
  let s : ℝ := (2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ))
  have hs_pos : 0 < s := by
    have : 0 < (2 * K * f⁻¹) ^ (-(j : ℤ)) := zpow_pos (zero_lt_one.trans_le hKf) _
    dsimp [s]; positivity
  have hD_pos : 0 < ‖D‖ := hf.trans_le hD_lo
  let v : Fin n → ℂ := (s : ℂ) • (D • a)
  have hdist_symm :
      ‖WithLp.toLp 2 (gaussianIntVecToComplex v' - v)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [show WithLp.toLp 2 (gaussianIntVecToComplex v' - v) =
        -WithLp.toLp 2 (v - gaussianIntVecToComplex v') by ext i; simp, norm_neg]
    exact hdist
  have hpert := lawLevyConc_le_add_exp_of_dist_le hsub hmean hdist_symm
    (by positivity : 0 ≤ 3 * K) hK_pos.le
  have hexp_le :
      Real.exp (-subgaussianConcConst C * K ^ 2 / ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2) ≤
        Real.exp (-subgaussianConcConst C * (n : ℝ) ^ ((9 : ℝ) / 10)) := by
    apply Real.exp_le_exp.mpr
    have hK_sq : 4 * (n : ℝ) ≤ K ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hK 2
      rw [mul_pow, Real.sq_sqrt hn_pos.le] at h1; linarith
    have hd_sq : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [hd_sq]
    have hratio : (n : ℝ) ^ ((9 : ℝ) / 10) ≤ K ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_add hn_pos]
      norm_num; linarith
    rw [show -subgaussianConcConst C * K ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10) =
        -(subgaussianConcConst C * (K ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10))) by ring]
    nlinarith [subgaussianConcConst_pos hsub.pos]
  have hv_step : lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ≤
      lawLevyConc v μ (4 * K) +
        3 * Real.exp (-subgaussianConcConst C * (n : ℝ) ^ ((9 : ℝ) / 10)) := by
    rw [show 3 * K + K = 4 * K by ring] at hpert; linarith
  have hv_eq : lawLevyConc v μ (4 * K) = lawLevyConc a μ (4 * K / (s * ‖D‖)) := by
    have hv_smul : v = ((s : ℂ) * D) • a := by ext i; simp [v, mul_assoc]
    rw [hv_smul, lawLevyConc_smul a μ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
      (norm_pos_iff.mp hD_pos)), norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hrad_le : 4 * K / (s * ‖D‖) ≤
      2 * (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1)) := by
    have hs_inv : s⁻¹ = 2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j := by
      dsimp [s]; rw [mul_inv, inv_inv, zpow_neg, zpow_natCast, inv_inv]
    calc 4 * K / (s * ‖D‖)
        = s⁻¹ * (4 * K * ‖D‖⁻¹) := by field_simp [hs_pos.ne', hD_pos.ne']
      _ ≤ s⁻¹ * (4 * K * f⁻¹) := by gcongr
      _ = 2 * (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1)) := by
          rw [hs_inv, pow_succ]; ring
  have hv_mono : lawLevyConc v μ (4 * K) ≤
      lawLevyConc a μ (2 * (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1))) :=
    hv_eq ▸ lawLevyConc_mono a μ hrad_le
  refine le_min ?_ ?_
  · have hrad_J : 2 * (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1)) ≤ v₀ := by
      calc 2 * (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1))
          = 4 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1) := by ring
        _ ≤ 4 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (subgJ β n + 1) := by gcongr
        _ ≤ v₀ := hrad_v₀
    linarith [hv_mono.trans ((lawLevyConc_mono a μ hrad_J).trans (hanti a ha.1.1.1))]
  · have h7 : lawLevyConc v μ (4 * K) ≤
        7 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      calc lawLevyConc v μ (4 * K)
          ≤ 7 * lawLevyConc a μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (j + 1)) :=
            hv_mono.trans (lawLevyConc_two_mul_le a μ (by positivity))
        _ ≤ 7 * ((n : ℝ) ^ ((1 : ℝ) / 100) *
              lawLevyConc a μ (2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j)) := by
            have := ha.1.2; gcongr
        _ ≤ 7 * ((n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) := by
            have := ha.2.2; gcongr
        _ = 7 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by ring
    have htail_n : 3 * Real.exp (-subgaussianConcConst C * (n : ℝ) ^ ((9 : ℝ) / 10)) ≤
        (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)) :=
      htail_ℓ.trans (le_mul_of_one_le_left (Real.rpow_nonneg zero_le_two _)
        (Real.one_le_rpow hn_ge1 (by norm_num)))
    linarith

/-- Existence of a threshold `N₀(C, u₀)` above which the small-ball control lemma holds
automatically for all `β ≥ 2 ^ (-n ^ (2 / 1000))` and `ℓ ≤ subgL β`. -/
theorem exists_control_sbp_subgaussian {C Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (hμ : IsGoodComplexLaw μ Cξ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {K β η : ℝ} {j ℓ : ℕ},
        0 < η → (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β →
        1 ≤ 2 * K * (subgF hμ.one_le β)⁻¹ →
        2 * Real.sqrt (n : ℝ) ≤ K →
        j ≤ subgJ β n → ℓ ≤ subgL β →
        4 * η * Real.sqrt (n : ℝ) * (2 * K * (subgF hμ.one_le β)⁻¹) ^ (subgJ β n + 1) ≤
          subgAntiConcConst hμ →
        ∀ v' ∈ approxRichSubgJL n μ K β η (subgF hμ.one_le β) j ℓ,
          lawLevyConc (gaussianIntVecToComplex v') μ (3 * K) ≤
            min (1 - subgAntiConcConst hμ / 2)
              (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) := by
  let c : ℝ := subgaussianConcConst C
  let u₀ : ℝ := subgAntiConcConst hμ
  have hc_pos : 0 < c := subgaussianConcConst_pos hsub.pos
  have hu₀_pos : 0 < u₀ := subgAntiConcConst_pos hμ
  obtain ⟨N₁, hN₁2, hN₁⟩ := exists_nat_exp_rpow_le (A := 3) (c := c) (k := 450)
    (by norm_num) hc_pos (by omega)
  let N₂ : ℕ := max 2 (Nat.ceil ((max 1 (Real.log (6 / u₀) / c)) ^ (2 : ℕ)))
  refine ⟨max N₁ N₂, le_trans hN₁2 (le_max_left _ _),
    fun {n} hn {K β η} {j ℓ} hη hβ_lb hKf hK hj hℓ hrad v' hv' ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hβ0 : 0 < β := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hβ_lb
  have htail_u₀ : 3 * Real.exp (-c * (n : ℝ) ^ ((9 : ℝ) / 10)) ≤ u₀ / 2 := by
    have hM2_le : (max 1 (Real.log (6 / u₀) / c)) ^ (2 : ℕ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast ((le_max_right 2 _).trans ((le_max_right N₁ N₂).trans hn)))
    have hM_le_sqrt : max 1 (Real.log (6 / u₀) / c) ≤ Real.sqrt (n : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hM2_le
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    have hlog_le : Real.log (6 / u₀) ≤ c * (n : ℝ) ^ ((9 : ℝ) / 10) := by
      have h1 : Real.log (6 / u₀) / c ≤ (n : ℝ) ^ ((9 : ℝ) / 10) :=
        ((le_max_right _ _).trans hM_le_sqrt).trans hsqrt_le
      have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at h2
    have hexp_le : Real.exp (-c * (n : ℝ) ^ ((9 : ℝ) / 10)) ≤ u₀ / 6 := by
      have h1 := Real.exp_le_exp.mpr
        (by linarith : -c * (n : ℝ) ^ ((9 : ℝ) / 10) ≤ -Real.log (6 / u₀))
      rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
    linarith
  have htail_ℓ : 3 * Real.exp (-c * (n : ℝ) ^ ((9 : ℝ) / 10)) ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := by
    obtain ⟨a, ha, _, _, _, _⟩ := mem_approxRichSubgJL.mp hv'
    have hβ1 : β ≤ 1 := (ha.1.1.2.trans_le (lawLevyConc_le_one a μ _)).le
    have hβ_le_2ℓ : β ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hℓ_real : (ℓ : ℝ) ≤ Real.log β⁻¹ / Real.log 2 :=
        (Nat.cast_le.mpr hℓ).trans (Nat.floor_le
          (div_nonneg (Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)) hlog2_pos.le))
      have hmul : (ℓ : ℝ) * Real.log 2 ≤ Real.log β⁻¹ := (le_div_iff₀ hlog2_pos).mp hℓ_real
      rw [Real.log_inv] at hmul
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hβ0]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3exp : 3 * Real.exp (-c * (n : ℝ) ^ ((9 : ℝ) / 10)) ≤
        (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) := by
      have h450 : ((450 : ℕ) : ℝ) / 500 = (9 : ℝ) / 10 := by norm_num
      have hraw := hN₁ n ((le_max_left N₁ N₂).trans hn)
      rwa [h450] at hraw
    exact h3exp.trans (hβ_lb.trans hβ_le_2ℓ)
  exact control_sbp_subgaussian hn1 hsub hmean hη (subgF_pos hμ.one_le hβ0) hKf hK hj
    (fun a ha ↦ subgAntiConcConst_spec hμ n a ha) hrad htail_u₀ htail_ℓ hv'

end ControlSBPSubgaussian

end Papers.arxiv_1908_11255
