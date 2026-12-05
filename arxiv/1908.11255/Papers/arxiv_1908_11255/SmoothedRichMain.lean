module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.SmoothedRichCounting

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card

/-!
# Heavy-Tailed Rich-Vector Elimination (Sections 4.5–4.6)

Main union-bound and elimination theorems for rich vectors in the heavy-tailed regime from Sections
4.5 and 4.6 of Vishesh Jain, *Quantitative invertibility of random matrices: a combinatorial
perspective* (`arXiv:1908.11255v3`), under standard Lean axioms.

## Main declarations

* `union_bound_heavy`: conditioned row-regularization union bound over Gaussian-integer
  approximants `approxRichHeavyJL` and good-row subsets (Equation (6), including the binomial
  subset-selection factor `Nat.choose n ⌊n^{1/10}⌋`).
* `jl_heavy`: stretched-exponential upper bound on each dyadic rich-vector stratum `richHeavyJL`
  intersected with `opNormBoundEvent` (Proposition 4.13).
* `eliminate_rich_of_isGood`, `eliminate_rich`: elimination of all rich vectors `richHeavy` with
  failure probability at most `β + C * exp(-c * n^{2/3})` (Proposition 4.8).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Sections 4.5–4.6:
- Equation (6) (`main.tex:1097–1105`): `union_bound_heavy`.
- Proposition 4.13 (`main.tex:1050–1054`): `jl_heavy`.
- Proposition 4.8 (`main.tex:932–936, 1040–1048`):
  `eliminate_rich_of_isGood`, `eliminate_rich`.

## Formalization notes

In Equation (6) (`main.tex:1097–1105`), conditioning on the good-row set `I` and discarding up to
`⌊n^{1/10}⌋` rows where `‖((M + N) v') i‖ > 3 * S` produces a subset `J ⊆ I` of size
`I.card - ⌊n^{1/10}⌋`, which incurs a union-bound factor of at most `Nat.choose n ⌊n^{1/10}⌋`
over the choice of `J`. This factor is `exp(O(n^{1/10} log n))` and is absorbed cleanly into the
stretched-exponential decay of Propositions 4.13 and 4.8.
-/

public section
noncomputable section

open Finset Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Local asymptotic and operator-norm helpers -/

section Helpers

private lemma norm_toLp_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ := by
  have heq : A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 x) =
      WithLp.toLp 2 (A *ᵥ x) := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [← heq]
  exact ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 x)

private lemma natCast_le_smoothedScale' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (n : ℝ) ≤ smoothedScale M β := by
  rw [smoothedScale_def]
  have hinv_ge1 : 1 ≤ β ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hβ0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hβ0 _)).mpr
      (Real.rpow_le_one hβ0.le hβ1 (by norm_num))
  nlinarith [norm_nonneg M, Nat.cast_nonneg (α := ℝ) n]

private lemma one_le_step' {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    {Cξ : ℝ} (hCξ : 1 ≤ Cξ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    1 ≤ 2 * smoothedScale M β * (smoothedF hCξ β)⁻¹ := by
  have hS : (1 : ℝ) ≤ smoothedScale M β :=
    (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)).trans (natCast_le_smoothedScale' M hβ0 hβ1)
  have hinv : 1 ≤ (smoothedF hCξ β)⁻¹ :=
    (one_le_inv₀ (smoothedF_pos hCξ hβ0)).mpr (smoothedF_lt_one hCξ hβ1).le
  nlinarith

private lemma smoothedBeta_inv_le {α : ℝ} {n : ℕ}
    (hα_lo : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α) :
    (smoothedBeta α n)⁻¹ ≤ (2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
  rw [smoothedBeta_def, inv_div]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hinv : α⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
    have h := inv_anti₀ hpos hα_lo
    rwa [Real.rpow_neg zero_le_two, inv_inv] at h
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hinv (by positivity)

private lemma choose_le_pow_real (n k : ℕ) : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : Nat.choose n k ≤ n ^ k := calc
    Nat.choose n k ≤ k.factorial * Nat.choose n k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k
  exact_mod_cast hnat

private lemma eventually_rpow_ge' {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private lemma eventually_rpow_le_rpow' {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_ge' (sub_pos.mpr hab) C] with n hn hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (n : ℝ) ^ b = (n : ℝ) ^ (b - a) * (n : ℝ) ^ a by
    rw [← Real.rpow_add hn_pos]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn_pos.le _)

private lemma eventually_mul_log_le_rpow' {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  filter_upwards [eventually_ge_atTop 1,
    eventually_rpow_le_rpow' (a := δ / 2) (b := δ) (by linarith) (max C 0 / (δ / 2))]
    with n hn hpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (δ / 2))
    rw [Real.log_rpow hn_pos] at h1; rw [le_div_iff₀ hδ2]; linarith
  calc C * Real.log (n : ℝ)
      ≤ max C 0 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hn_ge1)
    _ ≤ max C 0 * ((n : ℝ) ^ (δ / 2) / (δ / 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (le_max_right _ _)
    _ = (max C 0 / (δ / 2)) * (n : ℝ) ^ (δ / 2) := by ring
    _ ≤ (n : ℝ) ^ δ := hpow

private lemma eventually_rpow_le_exp_rpow' {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ Real.exp (c * (n : ℝ) ^ b) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max a 0 / b)
  have hkb : a < (k : ℝ) * b := (le_max_left a 0).trans_lt ((div_lt_iff₀ hb).mp hk)
  have hck_pos : 0 < c ^ k / (Nat.factorial k : ℝ) :=
    div_pos (pow_pos hc k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  filter_upwards [eventually_ge_atTop 1,
    eventually_rpow_le_rpow' hkb (C / (c ^ k / (Nat.factorial k : ℝ)))] with n hn hpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp := Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ b) (by positivity) k
  rw [show (c * (n : ℝ) ^ b) ^ k / (Nat.factorial k : ℝ) =
      (c ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ ((k : ℝ) * b) by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ b), ← Real.rpow_mul hn_pos.le,
      mul_comm b (k : ℝ)]; ring] at hexp
  have hmul := mul_le_mul_of_nonneg_left hpow hck_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ hck_pos.ne'] at hmul
  exact hmul.trans hexp

private lemma two_pow_level_le_inv_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {ℓ : ℕ}
    (hℓ : ℓ ≤ smoothedL β) :
    (2 : ℝ) ^ ℓ ≤ β⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hℓ_le : (ℓ : ℝ) ≤ Real.log β⁻¹ / Real.log 2 :=
    (Nat.cast_le.mpr hℓ).trans (by
      rw [smoothedL_def]
      exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)) hlog2.le))
  have hlog_le : (ℓ : ℝ) * Real.log 2 ≤ Real.log β⁻¹ := (le_div_iff₀ hlog2).mp hℓ_le
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
  exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (inv_pos.mpr hβ0))

end Helpers

/-! ### 2. Equation (6) (`union_bound_heavy`) -/

section UnionBoundHeavy

/-- **Equation (6)** (`union_bound_heavy`, with the binomial subset-selection factor
`Nat.choose n ⌊n^{1/10}⌋`): for `n ≥ N₀(Cξ)`, the event that some `a ∈ richHeavyJL` has
`‖(M + N) a‖₂ ≤ η` on `opNormBoundEvent N β` is bounded via Gaussian-integer approximation,
Markov row-discarding, and row regularization. -/
theorem union_bound_heavy {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {Cξ : ℝ}
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ} {j ℓ : ℕ},
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 → 0 < η →
          ∀ (hA_fin : (approxRichHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n))
              (smoothedBeta α n) η (smoothedF hgood.one_le (smoothedBeta α n)) j ℓ).Finite),
          P.real ({ω | ∃ a ∈ richHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n))
              (smoothedBeta α n) η (smoothedF hgood.one_le (smoothedBeta α n)) j ℓ,
              ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ∩
              opNormBoundEvent N (smoothedBeta α n)) ≤
            (Nat.choose n (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))) : ℝ) *
              ∑ v' ∈ hA_fin.toFinset,
                condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps
                  (3 * smoothedScale M (smoothedBeta α n)) ^
                  (n - Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps))) +
              2 * Real.exp (-(n : ℝ) ^ (1 - smoothedEps) / 4) := by
  classical
  obtain ⟨N_ap, hN_ap⟩ := approximate_jl hμ hgood
  have hev : ∀ᶠ n : ℕ in atTop,
      N_ap ≤ n ∧ 2 ≤ n ∧ 3 * (n : ℝ) ^ (1 - smoothedEps) ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N_ap, eventually_ge_atTop 2,
      eventually_rpow_le_rpow' (a := 1 - smoothedEps) (b := 1)
        (by rw [smoothedEps_def]; norm_num) 3] with n hn_ap hn2 h3
    rw [Real.rpow_one] at h3
    exact ⟨hn_ap, hn2, h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun n hn Ω _ P _ M N hN α η j ℓ hα_lo hα_hi hη hA_fin ↦ ?_⟩
  obtain ⟨hn_ap, hn2, h3n⟩ := hN₀ n hn
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  set f : ℝ := smoothedF hgood.one_le β
  set k_m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
  set m : ℕ := n - Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps))
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
  have hβ0 : 0 < β := smoothedBeta_pos hα_pos n
  have hβ1 : β ≤ 1 := (smoothedBeta_le_self hα_pos.le n).trans hα_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hS_ge_n : (n : ℝ) ≤ S := natCast_le_smoothedScale' M hβ0 hβ1
  have hS_pos : 0 < S := hn_pos.trans_le hS_ge_n
  have hstep : 1 ≤ 2 * S * f⁻¹ := one_le_step' (by omega) M hgood.one_le hβ0 hβ1
  let E : Set Ω :=
    {ω | ∃ a ∈ richHeavyJL n μ smoothedEps S β η f j ℓ, ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ∩
      opNormBoundEvent N β
  have hb_nn : 0 ≤ (Nat.choose n k_m : ℝ) * ∑ v' ∈ hA_fin.toFinset,
      condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      pow_nonneg (condGoodLevyConc_nonneg _ _ _ _) _)
  refine measureReal_le_add_exp_of_cond_regRowsExactEvent hμ hN smoothedEps_pos smoothedEps_lt_half
    E hb_nn fun I hIc hpos ↦ ?_
  have hI_sum : I.card + Iᶜ.card = n := by
    simp [Fintype.card_fin]
  have hIc_km_le_fl : Iᶜ.card + k_m ≤ Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps)) := by
    refine Nat.le_floor ?_
    have hkm_le : (k_m : ℝ) ≤ (n : ℝ) ^ (1 - smoothedEps) :=
      (Nat.floor_le (Real.rpow_nonneg hn_pos.le _)).trans
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by rw [smoothedEps_def]; norm_num))
    push_cast; linarith
  have hfl_le_n : Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps)) ≤ n := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans h3n
  have hkm_le_I : k_m ≤ I.card := by omega
  have hm_le_Ikm : m ≤ I.card - k_m := by omega
  have hE_sub : E ⊆ ⋃ v' ∈ hA_fin.toFinset, ⋃ J ∈ I.powersetCard (I.card - k_m),
      {ω | ∀ i ∈ J, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * S} := by
    intro ω hω
    obtain ⟨⟨a, ha_jl, ha_norm⟩, hω_op⟩ := hω
    obtain ⟨D, hD_lo, hD_hi, v', happrox⟩ := hN_ap n hn_ap M hα_lo hα_hi hη a ha_jl
    have hv'_mem : v' ∈ hA_fin.toFinset :=
      hA_fin.mem_toFinset.mpr (mem_approxRichHeavyJL.mpr ⟨a, ha_jl, D, hD_lo, hD_hi, happrox⟩)
    set s : ℝ := (2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-(j : ℤ))
    have hs_pos : 0 < s := by
      have h2 : 0 < (2 * S * f⁻¹) ^ (-(j : ℤ)) := zpow_pos (zero_lt_one.trans_le hstep) _
      positivity
    let v : Fin n → ℂ := (s : ℂ) • (D • a)
    let w : Fin n → ℂ := gaussianIntVecToComplex v'
    have hMN_norm : ‖M + N ω‖ ≤ S := by
      have h1 : ‖N ω‖ ≤ β ^ (-(1 : ℝ) / 2) * (n : ℝ) := mem_opNormBoundEvent.mp hω_op
      have h2 : ‖M + N ω‖ ≤ ‖M‖ + ‖N ω‖ := norm_add_le M (N ω)
      rw [show S = ‖M‖ + β ^ (-(1 : ℝ) / 2) * (n : ℝ) from smoothedScale_def M β]
      linarith
    have hdiff_l2 : ‖WithLp.toLp 2 (v - w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
      simpa only [v, w, s, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_zpow,
        Complex.ofReal_ofNat] using happrox
    have hMNw_l2 : ‖WithLp.toLp 2 ((M + N ω) *ᵥ w)‖ ≤ 3 * S * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have hw_split : WithLp.toLp 2 ((M + N ω) *ᵥ w) =
          WithLp.toLp 2 ((M + N ω) *ᵥ v) - WithLp.toLp 2 ((M + N ω) *ᵥ (v - w)) := by
        rw [show w = v - (v - w) by ext i; simp, Matrix.mulVec_sub]; ext i; simp
      have hterm1 : ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ S * (n : ℝ) ^ ((1 : ℝ) / 20) := by
        have hsmul : WithLp.toLp 2 ((M + N ω) *ᵥ v) =
            ((s : ℂ) * D) • WithLp.toLp 2 ((M + N ω) *ᵥ a) := by
          ext i
          simp only [v, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
          ring
        rw [hsmul, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        have hzpow : (2 * S * f⁻¹) ^ (-(j : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hstep)
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge1
        have hS1 : (1 : ℝ) ≤ S := hn_ge1.trans hS_ge_n
        have hinv_le : (2 * S * Real.sqrt (n : ℝ))⁻¹ ≤ S := by
          have hden : 1 ≤ 2 * S * Real.sqrt (n : ℝ) := by nlinarith
          exact (inv_le_one_of_one_le₀ hden).trans hS1
        calc s * ‖D‖ * ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖
            ≤ s * (n : ℝ) ^ ((1 : ℝ) / 20) * η := by
              have h1 := mul_le_mul_of_nonneg_left hD_hi hs_pos.le
              exact mul_le_mul h1 ha_norm (norm_nonneg _) (by positivity)
          _ = (2 * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-(j : ℤ)) *
                (n : ℝ) ^ ((1 : ℝ) / 20) := by
              dsimp only [s]; field_simp [hη.ne', hS_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          _ ≤ (2 * S * Real.sqrt (n : ℝ))⁻¹ * 1 * (n : ℝ) ^ ((1 : ℝ) / 20) := by gcongr
          _ ≤ S * (n : ℝ) ^ ((1 : ℝ) / 20) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hn_pos.le _)
      have hterm2 : ‖WithLp.toLp 2 ((M + N ω) *ᵥ (v - w))‖ ≤ S * (n : ℝ) ^ ((1 : ℝ) / 20) :=
        (norm_toLp_mulVec_le (M + N ω) (v - w)).trans
          (mul_le_mul hMN_norm hdiff_l2 (norm_nonneg _) hS_pos.le)
      have htri : ‖WithLp.toLp 2 ((M + N ω) *ᵥ w)‖ ≤
          ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ + ‖WithLp.toLp 2 ((M + N ω) *ᵥ (v - w))‖ := by
        rw [hw_split]; exact norm_sub_le _ _
      have hnn : 0 ≤ S * (n : ℝ) ^ ((1 : ℝ) / 20) := by positivity
      linarith
    let B : Finset (Fin n) := Finset.univ.filter fun i ↦ 3 * S < ‖((M + N ω) *ᵥ w) i‖
    have hB_card : B.card ≤ k_m := by
      have hsum_ge : (B.card : ℝ) * (3 * S) ^ 2 ≤ ‖WithLp.toLp 2 ((M + N ω) *ᵥ w)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc (B.card : ℝ) * (3 * S) ^ 2
            = ∑ _i ∈ B, (3 * S) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ B, ‖((M + N ω) *ᵥ w) i‖ ^ 2 := Finset.sum_le_sum fun i hi ↦
              pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hi).2.le 2
          _ ≤ ∑ i : Fin n, ‖((M + N ω) *ᵥ w) i‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hsq_le : ‖WithLp.toLp 2 ((M + N ω) *ᵥ w)‖ ^ 2 ≤
          (3 * S) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
        calc ‖WithLp.toLp 2 ((M + N ω) *ᵥ w)‖ ^ 2
            ≤ (3 * S * (n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hMNw_l2 2
          _ = (3 * S) ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 := by rw [mul_pow]
          _ = (3 * S) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
      refine Nat.le_floor ?_
      have h3S2 : (0 : ℝ) < (3 * S) ^ 2 := by positivity
      exact le_of_mul_le_mul_right (by linarith : (B.card : ℝ) * (3 * S) ^ 2 ≤
        (n : ℝ) ^ ((1 : ℝ) / 10) * (3 * S) ^ 2) h3S2
    have hcard_sdiff : I.card - k_m ≤ (I \ B).card := by
      have h1 : I.card - B.card ≤ (I \ B).card := Finset.le_card_sdiff B I
      omega
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hcard_sdiff
    refine Set.mem_iUnion₂.mpr ⟨v', hv'_mem, Set.mem_iUnion₂.mpr ⟨J,
      Finset.mem_powersetCard.mpr ⟨hJ_sub.trans Finset.sdiff_subset, hJ_card⟩, ?_⟩⟩
    intro i hiJ
    have hi_notB : i ∉ B := (Finset.mem_sdiff.mp (hJ_sub hiJ)).2
    have hnot : ¬(3 * S < ‖((M + N ω) *ᵥ w) i‖) := by simpa [B] using hi_notB
    exact le_of_not_gt hnot
  let Q : Measure Ω := P[|regRowsExactEvent N smoothedEps I]
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hpos
  have hQ_inner : ∀ v' ∈ hA_fin.toFinset,
      Q.real (⋃ J ∈ I.powersetCard (I.card - k_m),
        {ω | ∀ i ∈ J, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * S}) ≤
        (Nat.choose n k_m : ℝ) *
          condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m := by
    intro v' _
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ J ∈ I.powersetCard (I.card - k_m),
        Q.real {ω | ∀ i ∈ J, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * S} ≤
          condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m := by
      intro J hJ
      obtain ⟨hJI, hJ_card⟩ := Finset.mem_powersetCard.mp hJ
      refine (cond_regRowsExactEvent_forall_row_mulVec_le hN M smoothedEps hJI hpos _
        (3 * S)).trans ?_
      exact pow_le_pow_of_le_one (condGoodLevyConc_nonneg _ _ _ _)
        (condGoodLevyConc_le_one _ _ _ _) (hJ_card ▸ hm_le_Ikm)
    calc ∑ J ∈ I.powersetCard (I.card - k_m),
          Q.real {ω | ∀ i ∈ J, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * S}
        ≤ ∑ _J ∈ I.powersetCard (I.card - k_m),
            condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m :=
          Finset.sum_le_sum hterm
      _ = ((I.powersetCard (I.card - k_m)).card : ℝ) *
            condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.choose n k_m : ℝ) *
            condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (condGoodLevyConc_nonneg _ _ _ _) _)
          have hcard_eq : (I.powersetCard (I.card - k_m)).card = I.card.choose k_m := by
            rw [Finset.card_powersetCard, Nat.choose_symm hkm_le_I]
          rw [hcard_eq]
          exact Nat.cast_le.mpr (Nat.choose_le_choose k_m (by omega))
  calc Q.real E
      ≤ Q.real (⋃ v' ∈ hA_fin.toFinset, ⋃ J ∈ I.powersetCard (I.card - k_m),
          {ω | ∀ i ∈ J, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * S}) :=
        measureReal_mono hE_sub (measure_ne_top Q _)
    _ ≤ ∑ v' ∈ hA_fin.toFinset, Q.real (⋃ J ∈ I.powersetCard (I.card - k_m),
          {ω | ∀ i ∈ J, ‖((M + N ω) *ᵥ gaussianIntVecToComplex v') i‖ ≤ 3 * S}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ v' ∈ hA_fin.toFinset, (Nat.choose n k_m : ℝ) *
          condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m :=
        Finset.sum_le_sum hQ_inner
    _ = (Nat.choose n k_m : ℝ) * ∑ v' ∈ hA_fin.toFinset,
          condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m := by
        rw [Finset.mul_sum]

end UnionBoundHeavy

/-! ### 3. Proposition 4.13 (`jl_heavy`): Dyadic stratum elimination -/

section JLHeavy

private lemma jl_heavy_thresholds {u₀ : ℝ} (C₁ : ℝ) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    ∀ᶠ n : ℕ in atTop,
      let k_m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
      let m : ℕ := n - Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps))
      let γ : ℝ := -Real.log (1 - u₀ / 2)
      2 ≤ n ∧ 3 * (n : ℝ) ^ (1 - smoothedEps) ≤ (n : ℝ) / 2 ∧
      (n : ℝ) ^ k_m * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) * (1 - u₀ / 2) ^ m ≤
        Real.exp (-((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (n : ℝ) ^ k_m ≤ Real.exp ((n : ℝ) / 4) ∧
      ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ^ (n - m) ≤
        Real.exp ((n : ℝ) / 4) ∧
      1024 * C₁ / (n : ℝ) ^ ((9 : ℝ) / 100) ≤ Real.exp (-1) ∧
      (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ∧
      (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 - smoothedEps) ∧
      0 < γ := by
  let γ : ℝ := -Real.log (1 - u₀ / 2)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; rw [neg_pos]; exact Real.log_neg (by linarith) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 2,
    eventually_rpow_le_rpow' (a := 1 - smoothedEps) (b := 1)
      (by rw [smoothedEps_def]; norm_num) 6,
    eventually_mul_log_le_rpow' (δ := (1 : ℝ) / 10) (by norm_num) 1,
    eventually_rpow_le_rpow' (a := (1 : ℝ) / 5) (b := 1) (by norm_num) (max (8 / γ) 4),
    eventually_rpow_le_rpow' (a := (99 : ℝ) / 100) (b := 1) (by norm_num) (16 * Real.log 2 / γ),
    eventually_rpow_le_rpow' (a := (2 : ℝ) / 3) (b := 1) (by norm_num) (1 / γ),
    eventually_mul_log_le_rpow' (δ := (1 : ℝ) / 1000) (by norm_num) 3,
    eventually_rpow_le_rpow' (a := (976 : ℝ) / 1000) (b := 1) (by norm_num) 36,
    eventually_rpow_ge' (a := (9 : ℝ) / 100) (by norm_num) (1024 * C₁ * Real.exp 1),
    eventually_rpow_ge' (a := (1 : ℝ) / 1000) (by norm_num) (Real.log 3)]
    with n hn2 h6 hlog1 h15 h99 h23 hlog3 h976 hC1 hlog3_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let k_m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
  let m : ℕ := n - Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps))
  rw [Real.rpow_one] at h6 h15 h99 h23 h976
  have h3n2 : 3 * (n : ℝ) ^ (1 - smoothedEps) ≤ (n : ℝ) / 2 := by linarith
  have hfl_le_n : Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps)) ≤ n := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans
      (by linarith : 3 * (n : ℝ) ^ (1 - smoothedEps) ≤ (n : ℝ))
  have hm_ge : (n : ℝ) / 2 ≤ (m : ℝ) := by
    rw [Nat.cast_sub hfl_le_n]
    linarith [Nat.floor_le (by positivity : 0 ≤ 3 * (n : ℝ) ^ (1 - smoothedEps))]
  have hnm_le : ((n - m : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 - smoothedEps) := by
    have heq : n - m = Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps)) := by omega
    rw [heq]; exact Nat.floor_le (by positivity)
  have hkm_log : (k_m : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have hkm_le : (k_m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    rw [one_mul] at hlog1
    calc (k_m : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) :=
          mul_le_mul hkm_le hlog1 (Real.log_nonneg hn_ge1) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hnk_exp : (n : ℝ) ^ k_m ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
    exact Real.exp_le_exp.mpr hkm_log
  have h15_γ : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (γ / 8) * (n : ℝ) := by
    have h1 : (8 / γ) * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)).trans h15
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hγ_pos.le (by norm_num : (0 : ℝ) ≤ 8))
    have hrew : γ / 8 * (8 / γ * (n : ℝ) ^ ((1 : ℝ) / 5)) = (n : ℝ) ^ ((1 : ℝ) / 5) := by
      field_simp [hγ_pos.ne']
    linarith
  have h15_4 : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) / 4 := by
    have h1 : 4 * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)).trans h15
    linarith
  have hterm1 : (n : ℝ) ^ k_m * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) * (1 - u₀ / 2) ^ m ≤
      Real.exp (-((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    have h99_γ : 2 * Real.log 2 * (n : ℝ) ^ ((99 : ℝ) / 100) ≤ (γ / 8) * (n : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left h99 (div_nonneg hγ_pos.le (by norm_num : (0 : ℝ) ≤ 8))
      have hrew : γ / 8 * (16 * Real.log 2 / γ * (n : ℝ) ^ ((99 : ℝ) / 100)) =
          2 * Real.log 2 * (n : ℝ) ^ ((99 : ℝ) / 100) := by field_simp [hγ_pos.ne']; ring
      linarith
    have h23_γ : (1 : ℝ) / 4 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (γ / 4) * (n : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left h23 (div_nonneg hγ_pos.le (by norm_num : (0 : ℝ) ≤ 4))
      have hrew : γ / 4 * (1 / γ * (n : ℝ) ^ ((2 : ℝ) / 3)) =
          (1 : ℝ) / 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by field_simp [hγ_pos.ne']
      linarith
    have hu_pow : (1 - u₀ / 2) ^ m ≤ Real.exp (-(γ / 2) * (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < 1 - u₀ / 2)]
      refine Real.exp_le_exp.mpr ?_
      have hlog_eq : Real.log (1 - u₀ / 2) = -γ := by dsimp only [γ]; ring
      rw [hlog_eq]
      nlinarith
    calc (n : ℝ) ^ k_m * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) * (1 - u₀ / 2) ^ m
        ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) *
            Real.exp (Real.log 2 * (2 * (n : ℝ) ^ ((99 : ℝ) / 100))) *
            Real.exp (-(γ / 2) * (n : ℝ)) := by
          rw [← Real.rpow_def_of_pos zero_lt_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hnk_exp (Real.rpow_nonneg zero_le_two _))
            hu_pow (pow_nonneg (by linarith) _) (by positivity)
      _ = Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5) + 2 * Real.log 2 * (n : ℝ) ^ ((99 : ℝ) / 100) -
            (γ / 2) * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
          Real.exp_le_exp.mpr (by linarith)
  have hbeta_nm : ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ^ (n - m) ≤
      Real.exp ((n : ℝ) / 4) := by
    have hbase_pos : 0 < (2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by positivity
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_2n1 : Real.log (2 * (n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hle3 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith
      calc Real.log (2 * (n : ℝ) + 1)
          ≤ Real.log (3 * (n : ℝ)) := Real.log_le_log (by positivity) hle3
        _ = Real.log 3 + Real.log (n : ℝ) := Real.log_mul (by norm_num) hn_pos.ne'
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) + (n : ℝ) ^ ((1 : ℝ) / 1000) := by
            have : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
              linarith [Real.log_nonneg hn_ge1]
            linarith
        _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by ring
    have hlog_base : Real.log ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ≤
        3 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos zero_lt_two _).ne',
        Real.log_rpow zero_lt_two]
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have hnn := Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 1000)
      nlinarith
    have hbase_ge1 : 1 ≤ (2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
      have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
        Real.one_le_rpow one_le_two (Real.rpow_nonneg hn_pos.le _)
      nlinarith
    calc Real.log ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) * ((n - m : ℕ) : ℝ)
        ≤ (3 * (n : ℝ) ^ ((1 : ℝ) / 1000)) * (3 * (n : ℝ) ^ (1 - smoothedEps)) :=
          mul_le_mul hlog_base hnm_le (Nat.cast_nonneg _) (by positivity)
      _ = 9 * (n : ℝ) ^ ((976 : ℝ) / 1000) := by
          have hadd : (n : ℝ) ^ ((1 : ℝ) / 1000) * (n : ℝ) ^ (1 - smoothedEps) =
              (n : ℝ) ^ ((976 : ℝ) / 1000) := by
            rw [← Real.rpow_add hn_pos, smoothedEps_def]; congr 1; norm_num
          calc (3 * (n : ℝ) ^ ((1 : ℝ) / 1000)) * (3 * (n : ℝ) ^ (1 - smoothedEps))
              = 9 * ((n : ℝ) ^ ((1 : ℝ) / 1000) * (n : ℝ) ^ (1 - smoothedEps)) := by ring
            _ = 9 * (n : ℝ) ^ ((976 : ℝ) / 1000) := by rw [hadd]
      _ ≤ (n : ℝ) / 4 := by linarith
  have h1024 : 1024 * C₁ / (n : ℝ) ^ ((9 : ℝ) / 100) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _), mul_comm (Real.exp 1)⁻¹,
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
    exact hC1
  refine ⟨hn2, h3n2, hterm1, hnk_exp.trans (Real.exp_le_exp.mpr h15_4), hbeta_nm, h1024, ?_, ?_,
    hγ_pos⟩
  · calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  · exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by rw [smoothedEps_def]; norm_num)

/-- **Proposition 4.13**: for every `n ≥ 1`, each dyadic rich-vector stratum
`richHeavyJL` (with `j ≤ smoothedJ β n`, `ℓ ≤ smoothedL β`) intersected with `opNormBoundEvent N β`
has probability at most `C * exp(-c * n^{2/3})`. -/
theorem jl_heavy {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {Cξ : ℝ}
    (hgood : IsGoodComplexLaw μ Cξ) {u₀ v₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hanti : ∀ (n : ℕ) (v : Fin n → ℂ), ‖WithLp.toLp 2 v‖ = 1 → lawLevyConc v μ v₀ ≤ 1 - u₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
          IsIIDComplexMatrix N μ P →
          ∀ {α η : ℝ} {j ℓ : ℕ},
            (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 →
            (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η →
            j ≤ smoothedJ (smoothedBeta α n) n → ℓ ≤ smoothedL (smoothedBeta α n) →
            4 * smoothedScale M (smoothedBeta α n) * η * Real.sqrt (n : ℝ) *
                (2 * smoothedScale M (smoothedBeta α n) *
                  (smoothedF hgood.one_le (smoothedBeta α n))⁻¹) ^
                  (smoothedJ (smoothedBeta α n) n + 1) ≤ v₀ →
            P.real ({ω | ∃ a ∈ richHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n))
                (smoothedBeta α n) η (smoothedF hgood.one_le (smoothedBeta α n)) j ℓ,
                ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ∩
                opNormBoundEvent N (smoothedBeta α n)) ≤
              C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  have : IsProbabilityMeasure μ := ((isCenteredUnitVarComplexLaw_def μ).mp hμ).1
  obtain ⟨N₁, hN₁⟩ := union_bound_heavy hμ hgood
  obtain ⟨N₂, hN₂⟩ := control_sbp_heavy hμ hu₀0 hu₀1 hanti
  obtain ⟨N₃, hN₃⟩ := counting_heavy hμ hgood
  let C₁ : ℝ := countingContinuousConst hgood.one_le
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp (jl_heavy_thresholds C₁ hu₀0 hu₀1)
  let N_all : ℕ := max (max N₁ N₂) (max N₃ N₄)
  let c : ℝ := 1 / 4
  let C : ℝ := max 4 (Real.exp (c * (N_all : ℝ) ^ ((2 : ℝ) / 3)))
  refine ⟨C, by linarith [le_max_left 4 (Real.exp (c * (N_all : ℝ) ^ ((2 : ℝ) / 3)))],
    c, by dsimp only [c]; norm_num,
    fun n hn1 Ω _ P _ M N hN α η j ℓ hα_lo hα_hi hη hjJ hℓL hv₀ ↦ ?_⟩
  by_cases hn_small : n < N_all
  · have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (N_all : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_small.le) (by norm_num)
    have h1_le : 1 ≤ C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc (1 : ℝ) = Real.exp (c * (n : ℝ) ^ ((2 : ℝ) / 3)) *
              Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [← Real.exp_add]; ring_nf; simp
        _ ≤ Real.exp (c * (N_all : ℝ) ^ ((2 : ℝ) / 3)) *
              Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
            have hc_nn : 0 ≤ c := by dsimp only [c]; norm_num
            gcongr
        _ ≤ C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h1_le
  · push Not at hn_small
    have hn_N1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn_small)
    have hn_N2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn_small)
    have hn_N3 : N₃ ≤ n := (le_max_left N₃ N₄).trans ((le_max_right _ _).trans hn_small)
    have hn_N4 : N₄ ≤ n := (le_max_right N₃ N₄).trans ((le_max_right _ _).trans hn_small)
    have hT := hN₄ n hn_N4
    dsimp only at hT
    rcases hT with ⟨hn2, _h3n2, hterm1_bound, hnk_exp, hbeta_nm, h1024, hn23_le_n, hn23_le_eps, _⟩
    set β : ℝ := smoothedBeta α n
    set S : ℝ := smoothedScale M β
    set f : ℝ := smoothedF hgood.one_le β
    set k_m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
    set m : ℕ := n - Nat.floor (3 * (n : ℝ) ^ (1 - smoothedEps))
    have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
    have hβ0 : 0 < β := smoothedBeta_pos hα_pos n
    have hβ1 : β ≤ 1 := (smoothedBeta_le_self hα_pos.le n).trans hα_hi
    have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη
    have hf_pos : 0 < f := smoothedF_pos hgood.one_le hβ0
    have hstep : 1 ≤ 2 * S * f⁻¹ := one_le_step' hn1 M hgood.one_le hβ0 hβ1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    obtain ⟨hA_fin, hA_card⟩ := hN₃ n hn_N3 M hα_lo hα_hi hη hjJ hℓL
    have hub := hN₁ n hn_N1 M N hN hα_lo hα_hi hη_pos hA_fin
    have hsbp : ∀ v' ∈ hA_fin.toFinset,
        condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ≤
          min (1 - u₀ / 2) (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) :=
      fun v' hv' ↦ hN₂ n hn_N2 M hα_lo hα_hi hη_pos hf_pos hstep hjJ hℓL hv₀ v'
        (hA_fin.mem_toFinset.mp hv')
    let p_bound : ℝ := min (1 - u₀ / 2) (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)))
    have hp_nn : 0 ≤ p_bound := le_min (by linarith) (by positivity)
    have hsum_le : ∑ v' ∈ hA_fin.toFinset,
        condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m ≤
        ((approxRichHeavyJL n μ smoothedEps S β η f j ℓ).ncard : ℝ) * p_bound ^ m := by
      calc ∑ v' ∈ hA_fin.toFinset,
            condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m
          ≤ ∑ _v' ∈ hA_fin.toFinset, p_bound ^ m :=
            Finset.sum_le_sum fun v' hv' ↦
              pow_le_pow_left₀ (condGoodLevyConc_nonneg _ _ _ _) (hsbp v' hv') m
        _ = (hA_fin.toFinset.card : ℝ) * p_bound ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((approxRichHeavyJL n μ smoothedEps S β η f j ℓ).ncard : ℝ) * p_bound ^ m := by
            rw [Set.ncard_eq_toFinset_card _ hA_fin]
    have hC₁_nn : 0 ≤ C₁ := zero_le_one.trans (countingContinuousConst_one_le hgood.one_le)
    have hprod_le : (Nat.choose n k_m : ℝ) * ∑ v' ∈ hA_fin.toFinset,
          condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m ≤
        (n : ℝ) ^ k_m * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) * (1 - u₀ / 2) ^ m +
        (n : ℝ) ^ k_m * (128 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n *
          (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) ^ m := by
      have h1 : (Nat.choose n k_m : ℝ) * ∑ v' ∈ hA_fin.toFinset,
            condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ^ m ≤
          (n : ℝ) ^ k_m *
            (((2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) +
              (128 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n) * p_bound ^ m) :=
        mul_le_mul (choose_le_pow_real n k_m)
          (hsum_le.trans (mul_le_mul_of_nonneg_right hA_card (pow_nonneg hp_nn m)))
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (condGoodLevyConc_nonneg _ _ _ _) _)
          (pow_nonneg hn_pos.le _)
      refine h1.trans ?_
      rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_nn (min_le_left _ _) m) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_nn (min_le_right _ _) m) (by positivity))
    have hterm2_bound : (n : ℝ) ^ k_m * (128 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n *
          (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) ^ m ≤
        Real.exp (-((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hm_le_n : m ≤ n := Nat.sub_le _ _
      have h2l_comb : ((2 : ℝ) ^ ℓ) ^ n * ((2 : ℝ) ^ (-(ℓ : ℝ))) ^ m = ((2 : ℝ) ^ ℓ) ^ (n - m) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
        nth_rw 1 [show n = (n - m) + m from (Nat.sub_add_cancel hm_le_n).symm]
        rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero m (pow_ne_zero ℓ two_ne_zero))]
      have h8_le : (8 * (n : ℝ) ^ ((1 : ℝ) / 100)) ^ m ≤ (8 * (n : ℝ) ^ ((1 : ℝ) / 100)) ^ n := by
        refine pow_le_pow_right₀ ?_ hm_le_n
        have := Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
        linarith
      have hmain_eq : (128 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n *
            (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) ^ m ≤
          (1024 * C₁ / (n : ℝ) ^ ((9 : ℝ) / 100)) ^ n * ((2 : ℝ) ^ ℓ) ^ (n - m) := by
        have hrew : (128 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n *
              (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) ^ m =
            ((128 * C₁ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n * (8 * (n : ℝ) ^ ((1 : ℝ) / 100)) ^ m) *
              (((2 : ℝ) ^ ℓ) ^ n * ((2 : ℝ) ^ (-(ℓ : ℝ))) ^ m) := by
          rw [mul_div_right_comm, mul_pow, mul_pow]; ring
        rw [hrew, h2l_comb]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (128 * C₁ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n * (8 * (n : ℝ) ^ ((1 : ℝ) / 100)) ^ m
            ≤ (128 * C₁ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n *
                (8 * (n : ℝ) ^ ((1 : ℝ) / 100)) ^ n :=
              mul_le_mul_of_nonneg_left h8_le (by positivity)
          _ = (1024 * C₁ / (n : ℝ) ^ ((9 : ℝ) / 100)) ^ n := by
              rw [← mul_pow]; congr 1
              have hdiv : (n : ℝ) ^ ((1 : ℝ) / 100) / (n : ℝ) ^ ((1 : ℝ) / 10) =
                  ((n : ℝ) ^ ((9 : ℝ) / 100))⁻¹ := by
                rw [← Real.rpow_sub hn_pos,
                  show (1 : ℝ) / 100 - (1 : ℝ) / 10 = -((9 : ℝ) / 100) by norm_num,
                  Real.rpow_neg hn_pos.le]
              calc 128 * C₁ / (n : ℝ) ^ ((1 : ℝ) / 10) * (8 * (n : ℝ) ^ ((1 : ℝ) / 100))
                  = 1024 * C₁ * ((n : ℝ) ^ ((1 : ℝ) / 100) / (n : ℝ) ^ ((1 : ℝ) / 10)) := by ring
                _ = 1024 * C₁ / (n : ℝ) ^ ((9 : ℝ) / 100) := by rw [hdiv, ← div_eq_mul_inv]
      have h2l_nm : ((2 : ℝ) ^ ℓ) ^ (n - m) ≤ Real.exp ((n : ℝ) / 4) :=
        (pow_le_pow_left₀ (by positivity)
          ((two_pow_level_le_inv_beta hβ0 hβ1 hℓL).trans (smoothedBeta_inv_le hα_lo)) _).trans
          hbeta_nm
      have h1024_pow : (1024 * C₁ / (n : ℝ) ^ ((9 : ℝ) / 100)) ^ n ≤ Real.exp (-(n : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) h1024 n).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      calc (n : ℝ) ^ k_m * (128 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n *
            (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) ^ m
          = (n : ℝ) ^ k_m * ((128 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n *
              (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) ^ m) := by ring
        _ ≤ (n : ℝ) ^ k_m * ((1024 * C₁ / (n : ℝ) ^ ((9 : ℝ) / 100)) ^ n *
              ((2 : ℝ) ^ ℓ) ^ (n - m)) :=
            mul_le_mul_of_nonneg_left hmain_eq (by positivity)
        _ ≤ Real.exp ((n : ℝ) / 4) * (Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) / 4)) :=
            mul_le_mul hnk_exp (mul_le_mul h1024_pow h2l_nm (by positivity) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(n : ℝ) / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            Real.exp_le_exp.mpr (by linarith)
    have hterm3_bound : 2 * Real.exp (-(n : ℝ) ^ (1 - smoothedEps) / 4) ≤
        2 * Real.exp (-((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have hC4 : (4 : ℝ) ≤ C := le_max_left _ _
    refine (hub.trans ?_).trans (mul_le_mul_of_nonneg_right hC4 (Real.exp_pos _).le)
    dsimp only [c]; linarith [hprod_le, hterm1_bound, hterm2_bound, hterm3_bound]

end JLHeavy

/-! ### 4. Proposition 4.8 (`eliminate_rich_of_isGood`, `eliminate_rich`) -/

section EliminateRich

/-- **Proposition 4.8** (given `IsGoodComplexLaw μ Cξ`):
for every `n ≥ 1`, the probability that `(M + N)` maps any rich vector `v ∈ richHeavy` to a vector
of Euclidean norm at most `η` is at most `β + C * exp(-c * n^{2/3})`. -/
theorem eliminate_rich_of_isGood {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {Cξ : ℝ}
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η →
          4 * smoothedScale M (smoothedBeta α n) * η * Real.sqrt (n : ℝ) *
              (2 * smoothedScale M (smoothedBeta α n) *
                (smoothedF hgood.one_le (smoothedBeta α n))⁻¹) ^
                (smoothedJ (smoothedBeta α n) n + 1) ≤ v₀ →
          P.real {ω | ∃ v ∈ richHeavy n μ smoothedEps (smoothedScale M (smoothedBeta α n))
              (smoothedBeta α n) η,
              ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤
            smoothedBeta α n + C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  have : IsProbabilityMeasure μ := ((isCenteredUnitVarComplexLaw_def μ).mp hμ).1
  obtain ⟨u₀, hu₀0, hu₀1, hanti⟩ := exists_anticoncentration_of_isGoodComplexLaw hgood
  obtain ⟨C_jl, hC_jl, c_jl, hc_jl, hjl⟩ := jl_heavy hμ hgood hu₀0 hu₀1 hanti
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := c_jl / 2
  have hc_pos : 0 < c := half_pos hc_jl
  let K_poly : ℝ := (101 / Real.log 2 + 1) ^ 2
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      Real.log ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) ∧
      K_poly * (n : ℝ) ≤ Real.exp (c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    filter_upwards [eventually_ge_atTop 2,
      eventually_mul_log_le_rpow' (δ := (1 : ℝ) / 2) (by norm_num) 2,
      eventually_rpow_le_rpow' (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 2) (by norm_num) 4,
      eventually_rpow_ge' (a := (1 : ℝ) / 2) (by norm_num) (4 * Real.log 3),
      eventually_rpow_le_exp_rpow' (a := 1) (b := (2 : ℝ) / 3) (c := c) (by norm_num) hc_pos K_poly]
      with n hn2 hlog_half h1000 hlog3 hpoly
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h3n : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hlog_bd : Real.log ((2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos zero_lt_two _).ne',
        Real.log_rpow zero_lt_two]
      have h1 : Real.log (2 * (n : ℝ) + 1) ≤ Real.log 3 + Real.log (n : ℝ) :=
        (Real.log_le_log (by positivity) h3n).trans_eq (Real.log_mul (by norm_num) hn_pos.ne')
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have hnn := Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 1000)
      nlinarith
    rw [Real.rpow_one] at hpoly
    exact ⟨hn2, hlog_bd, hpoly⟩
  obtain ⟨N_el, hN_el⟩ := eventually_atTop.mp hev
  let C : ℝ := max C_jl (Real.exp (c * (N_el : ℝ) ^ ((2 : ℝ) / 3)))
  refine ⟨u₀, hu₀0, C, hC_jl.trans (le_max_left _ _), c, hc_pos,
    fun n _ Ω _ P _ M N hN α η hα_lo hα_hi hη hv₀ ↦ ?_⟩
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  set f : ℝ := smoothedF hgood.one_le β
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
  have hβ0 : 0 < β := smoothedBeta_pos hα_pos n
  have hβ1 : β ≤ 1 := (smoothedBeta_le_self hα_pos.le n).trans hα_hi
  by_cases hn_small : n < N_el
  · have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (N_el : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_small.le) (by norm_num)
    have h1_le : 1 ≤ C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc (1 : ℝ) = Real.exp (c * (n : ℝ) ^ ((2 : ℝ) / 3)) *
              Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [← Real.exp_add]; ring_nf; simp
        _ ≤ Real.exp (c * (N_el : ℝ) ^ ((2 : ℝ) / 3)) *
              Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
        _ ≤ C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hprob_le1 : P.real {ω | ∃ v ∈ richHeavy n μ smoothedEps S β η,
        ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  · push Not at hn_small
    obtain ⟨hn2, hlog_bd, hpoly⟩ := hN_el n hn_small
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη
    have hS_pos : 0 < S := hn_pos.trans_le (natCast_le_smoothedScale' M hβ0 hβ1)
    have hstep : 1 ≤ 2 * S * f⁻¹ := one_le_step' (by omega) M hgood.one_le hβ0 hβ1
    let E_rich : Set Ω := {ω | ∃ v ∈ richHeavy n μ smoothedEps S β η,
      ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η}
    have hsplit : E_rich ⊆ (E_rich ∩ opNormBoundEvent N β) ∪ (opNormBoundEvent N β)ᶜ := by
      intro ω hω
      by_cases hop : ω ∈ opNormBoundEvent N β
      · exact Or.inl ⟨hω, hop⟩
      · exact Or.inr hop
    have hcov_jl : E_rich ∩ opNormBoundEvent N β ⊆
        ⋃ j ∈ Finset.range (smoothedJ β n + 1), ⋃ ℓ ∈ Finset.range (smoothedL β + 1),
          ({ω | ∃ a ∈ richHeavyJL n μ smoothedEps S β η f j ℓ,
            ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ∩ opNormBoundEvent N β) := by
      intro ω ⟨⟨v, hv, hnorm⟩, hop⟩
      obtain ⟨j, ℓ, hj, hℓ, hv_jl⟩ :=
        exists_mem_richHeavyJL_of_mem_richHeavy hn2 hβ0 hη_pos hS_pos hstep hv
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        Set.mem_iUnion₂.mpr ⟨ℓ, Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ),
          ⟨v, hv_jl, hnorm⟩, hop⟩⟩
    have hlog_inv_le : Real.log β⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      (Real.log_le_log (inv_pos.mpr hβ0) (smoothedBeta_inv_le hα_lo)).trans hlog_bd
    have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
    have hJ_le : ((smoothedJ β n + 1 : ℕ) : ℝ) ≤
        (101 / Real.log 2 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (smoothedJ β n : ℝ) ≤ 100 * Real.log β⁻¹ / Real.log (n : ℝ) := by
        rw [smoothedJ_def]
        exact Nat.floor_le (div_nonneg (mul_nonneg (by norm_num)
          (Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1))) (hlog2.le.trans hlogn_ge))
      have h2 : 100 * Real.log β⁻¹ / Real.log (n : ℝ) ≤
          (101 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        calc 100 * Real.log β⁻¹ / Real.log (n : ℝ)
            ≤ 100 * Real.log β⁻¹ / Real.log 2 :=
              div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
                (Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1))) hlog2 hlogn_ge
          _ ≤ 100 * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log 2 := by gcongr
          _ ≤ 101 * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log 2 := by gcongr; norm_num
          _ = (101 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hn_ge1 (by norm_num)
      push_cast; linarith
    have hL_le : ((smoothedL β + 1 : ℕ) : ℝ) ≤
        (101 / Real.log 2 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (smoothedL β : ℝ) ≤ Real.log β⁻¹ / Real.log 2 := by
        rw [smoothedL_def]
        exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)) hlog2.le)
      have h2 : Real.log β⁻¹ / Real.log 2 ≤ (101 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        calc Real.log β⁻¹ / Real.log 2
            ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log 2 := by gcongr
          _ ≤ 101 * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log 2 := by
              gcongr; linarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 2)]
          _ = (101 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hn_ge1 (by norm_num)
      push_cast; linarith
    have hJL_prod : ((smoothedJ β n + 1 : ℕ) : ℝ) * ((smoothedL β + 1 : ℕ) : ℝ) ≤
        Real.exp (c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc ((smoothedJ β n + 1 : ℕ) : ℝ) * ((smoothedL β + 1 : ℕ) : ℝ)
          ≤ ((101 / Real.log 2 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2)) *
              ((101 / Real.log 2 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul hJ_le hL_le (Nat.cast_nonneg _) (by positivity)
        _ = K_poly * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
            dsimp only [K_poly]; ring
        _ = K_poly * (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ Real.exp (c * (n : ℝ) ^ ((2 : ℝ) / 3)) := hpoly
    have hmain : P.real (E_rich ∩ opNormBoundEvent N β) ≤
        C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc P.real (E_rich ∩ opNormBoundEvent N β)
          ≤ P.real (⋃ j ∈ Finset.range (smoothedJ β n + 1),
              ⋃ ℓ ∈ Finset.range (smoothedL β + 1),
                ({ω | ∃ a ∈ richHeavyJL n μ smoothedEps S β η f j ℓ,
                  ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ∩ opNormBoundEvent N β)) :=
            measureReal_mono hcov_jl (measure_ne_top P _)
        _ ≤ ∑ j ∈ Finset.range (smoothedJ β n + 1),
              P.real (⋃ ℓ ∈ Finset.range (smoothedL β + 1),
                ({ω | ∃ a ∈ richHeavyJL n μ smoothedEps S β η f j ℓ,
                  ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ∩ opNormBoundEvent N β)) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range (smoothedJ β n + 1), ∑ ℓ ∈ Finset.range (smoothedL β + 1),
              P.real ({ω | ∃ a ∈ richHeavyJL n μ smoothedEps S β η f j ℓ,
                ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ∩ opNormBoundEvent N β) :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ Finset.range (smoothedJ β n + 1), ∑ _ℓ ∈ Finset.range (smoothedL β + 1),
              C_jl * Real.exp (-c_jl * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun ℓ hℓ ↦
              hjl n (by omega) M N hN hα_lo hα_hi hη
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) hv₀
        _ = ((smoothedJ β n + 1 : ℕ) : ℝ) * ((smoothedL β + 1 : ℕ) : ℝ) *
              (C_jl * Real.exp (-c_jl * (n : ℝ) ^ ((2 : ℝ) / 3))) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ Real.exp (c * (n : ℝ) ^ ((2 : ℝ) / 3)) *
              (C_jl * Real.exp (-c_jl * (n : ℝ) ^ ((2 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_right hJL_prod (by positivity)
        _ = C_jl * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
            congr 2; dsimp only [c]; ring
        _ ≤ C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hop_compl : P.real (opNormBoundEvent N β)ᶜ ≤ β :=
      measureReal_compl_opNormBoundEvent_le hμ hN hβ0 hβ1
    calc P.real E_rich
        ≤ P.real ((E_rich ∩ opNormBoundEvent N β) ∪ (opNormBoundEvent N β)ᶜ) :=
          measureReal_mono hsplit
      _ ≤ P.real (E_rich ∩ opNormBoundEvent N β) + P.real (opNormBoundEvent N β)ᶜ :=
          measureReal_union_le _ _
      _ ≤ β + C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by linarith

/-- **Proposition 4.8** (law-only form): for any centered
unit-variance complex entry law `μ`, there exist constants `C_f ≥ 1`, `v₀ > 0`, `C ≥ 1`, `c > 0`
depending only on `μ` such that for all `n ≥ 1`, `M`, `N`, `α ∈ [2^{-n^{1/1000}}, 1]`, and
`η ≥ 2^{-n^{1/100}}` satisfying `4 * S * η * √n * (2 * S * C_f * β⁻¹)^{smoothedJ β n + 1} ≤ v₀`,
`P.real {ω | ∃ v ∈ richHeavy n μ smoothedEps S β η, ‖(M + N ω) *ᵥ v‖₂ ≤ η} ≤
  β + C * exp(-c * n^{2/3})`. -/
theorem eliminate_rich {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) :
    ∃ C_f : ℝ, 1 ≤ C_f ∧ ∃ v₀ : ℝ, 0 < v₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η →
          4 * smoothedScale M (smoothedBeta α n) * η * Real.sqrt (n : ℝ) *
              (2 * smoothedScale M (smoothedBeta α n) * (C_f * (smoothedBeta α n)⁻¹)) ^
                (smoothedJ (smoothedBeta α n) n + 1) ≤ v₀ →
          P.real {ω | ∃ v ∈ richHeavy n μ smoothedEps (smoothedScale M (smoothedBeta α n))
              (smoothedBeta α n) η,
              ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤
            smoothedBeta α n + C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨Cξ, hgood⟩ := hμ.exists_isGoodComplexLaw
  obtain ⟨v₀, hv₀_pos, C, hC1, c, hc_pos, helim⟩ := eliminate_rich_of_isGood hμ hgood
  refine ⟨200 * diophantineConstC hgood.one_le,
    by linarith [one_le_diophantineConstC hgood.one_le], v₀, hv₀_pos, C, hC1, c, hc_pos, ?_⟩
  intro n _ Ω _ P _ M N hN α η hα_lo hα_hi hη hv₀
  have hinv_f : (smoothedF hgood.one_le (smoothedBeta α n))⁻¹ =
      200 * diophantineConstC hgood.one_le * (smoothedBeta α n)⁻¹ := by
    rw [smoothedF_def, inv_div, div_eq_mul_inv, mul_comm]
  exact helim n M N hN hα_lo hα_hi hη (by rwa [hinv_f])

end EliminateRich

end Papers.arxiv_1908_11255

end
