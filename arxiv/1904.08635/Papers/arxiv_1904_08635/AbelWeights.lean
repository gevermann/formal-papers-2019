module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Basis Weights and Auxiliary Abel Power Sums

Defines the basis weights `p_β(k, α) = (1 - β) * ((α + β * k) ^ k / k!) * exp(-(α + β * k))`
(Eq. `(1.6)`) and auxiliary power sums
`S(r, α, β) = ∑' k, ((α + β * k) ^ (k + r) / k!) * exp(-(α + β * k))` (Section 2), and proves
geometric-tail summability for `0 ≤ β < 1` and monotonicity of `x ↦ x ^ k * exp(-x)` on `[0, k]`
from Prashantkumar Patel, *Some Approximation Properties of New Families of Positive Linear
Operators* (`arXiv:1904.08635v1`, *FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.patelWeight`, `Papers.arxiv_1904_08635.abelPowerSum`.
- `Papers.arxiv_1904_08635.patelWeight_nonneg`, `Papers.arxiv_1904_08635.abelTerm_nonneg`,
  `Papers.arxiv_1904_08635.abelPowerSum_nonneg`.
- `Papers.arxiv_1904_08635.summable_abelPowerSum`,
  `Papers.arxiv_1904_08635.summable_patelWeight`.
- `Papers.arxiv_1904_08635.pow_mul_exp_neg_monoOn`.

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Equations `(1.5)`–`(1.6)` and the series `S(r, α, β)` in Lemma 1.

## Formalization notes
- Equations `(1.5)`–`(1.6)` and Lemma 1 state `|β| < 1`, whereas convergence at `z = 1`
  requires `|β| e^{1 - β} < 1` (`β ∈ (-W(1 / e), 1)`); see `SharpAbelDomain.lean` and
  `README.md` (`## Formalization Notes`, Note 5) for the `β = -1 / 2` counterexample and
  sharp-domain summability theorems.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

/-! ### Basis weights and auxiliary power sums -/

/-- Basis weight `p_β(k, α) = (1 - β) * ((α + β * k) ^ k / k!) * exp(-(α + β * k))`
from Eq. `(1.6)`. -/
noncomputable def patelWeight (β α : ℝ) (k : ℕ) : ℝ :=
  (1 - β) * ((α + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ)))

/-- Definitional equation for `patelWeight`. -/
lemma patelWeight_def (β α : ℝ) (k : ℕ) :
    patelWeight β α k =
      (1 - β) * ((α + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) :=
  rfl

/-- Auxiliary sum `S(r, α, β) = ∑' k, ((α + β * k) ^ (k + r) / k!) * exp(-(α + β * k))`. -/
noncomputable def abelPowerSum (r : ℕ) (α β : ℝ) : ℝ :=
  ∑' k : ℕ, ((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ)))

/-- Definitional equation for `abelPowerSum`. -/
lemma abelPowerSum_def (r : ℕ) (α β : ℝ) :
    abelPowerSum r α β =
      ∑' k : ℕ,
        ((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) :=
  rfl

/-- Nonnegativity of `patelWeight β α k` for `0 ≤ α` and `0 ≤ β ≤ 1`. -/
theorem patelWeight_nonneg {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ patelWeight β α k := by
  rw [patelWeight_def]
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h2 : 0 ≤ α + β * (k : ℝ) := by positivity
  have h3 : 0 ≤ (α + β * (k : ℝ)) ^ k / (k.factorial : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg h1 h3) (Real.exp_pos _).le

/-- Nonnegativity of each summand of `abelPowerSum r α β` for `0 ≤ α` and `0 ≤ β`. -/
theorem abelTerm_nonneg (r : ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (k : ℕ) :
    0 ≤ ((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) := by
  have h1 : 0 ≤ α + β * (k : ℝ) := by positivity
  positivity

/-- Nonnegativity of `abelPowerSum r α β` for `0 ≤ α` and `0 ≤ β`. -/
theorem abelPowerSum_nonneg (r : ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ abelPowerSum r α β :=
  tsum_nonneg fun k ↦ abelTerm_nonneg r hα hβ k

/-! ### Summability of the auxiliary series -/

private lemma nat_pow_div_factorial_le_exp_pow (k : ℕ) :
    ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
  rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hterm

/-- For `0 ≤ β < 1`, `β * exp(1 - β) < 1`. -/
theorem beta_mul_exp_one_sub_lt_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    β * Real.exp (1 - β) < 1 := by
  rcases eq_or_lt_of_le hβ0 with rfl | hpos
  · simp
  · have hexp : Real.exp (1 - β) < 1 / β := by
      rw [lt_div_iff₀ hpos]
      have h1 : Real.exp (1 - β) * β = Real.exp (1 - β + Real.log β) := by
        rw [Real.exp_add, Real.exp_log hpos]
      rw [h1, Real.exp_lt_one_iff]
      have hlog := Real.log_lt_sub_one_of_pos hpos hβ1.ne
      linarith
    calc
      β * Real.exp (1 - β) < β * (1 / β) := mul_lt_mul_of_pos_left hexp hpos
      _ = 1 := mul_one_div_cancel hpos.ne'

private lemma exists_geom_parameters {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (ρ₁ ρ' q' : ℝ),
      0 < ρ₁ ∧ β < ρ₁ ∧ ρ₁ < ρ' ∧ 0 < ρ' ∧ 0 < q' ∧ q' < 1 ∧ q' = ρ' * Real.exp (1 - β) := by
  have hbase : β * Real.exp (1 - β) < 1 := beta_mul_exp_one_sub_lt_one hβ0 hβ1
  have hε_pos : 0 < (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β)) :=
    div_pos (sub_pos.mpr hbase) (by positivity)
  refine ⟨(β + min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β)))) / 2,
    min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))),
    min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) *
      Real.exp (1 - β),
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · have hmin : 0 < min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) :=
      lt_min (by linarith) (by linarith)
    linarith
  · have hmin : β < min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) :=
      lt_min (by linarith) (by linarith)
    linarith
  · have hmin : β < min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) :=
      lt_min (by linarith) (by linarith)
    linarith
  · exact lt_min (by linarith) (by linarith)
  · have hmin : 0 < min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) :=
      lt_min (by linarith) (by linarith)
    exact mul_pos hmin (Real.exp_pos (1 - β))
  · have hle :
        min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) ≤
          β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β)) := min_le_right _ _
    calc
      min ((1 + β) / 2) (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) *
          Real.exp (1 - β)
        ≤ (β + (1 - β * Real.exp (1 - β)) / (2 * Real.exp (1 - β))) * Real.exp (1 - β) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = β * Real.exp (1 - β) + (1 - β * Real.exp (1 - β)) / 2 := by
          have hexp_ne : Real.exp (1 - β) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp_ne]
      _ < 1 := by linarith

private noncomputable def abelAbsTerm (r : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  |((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ)))|

private lemma abelAbsTerm_nonneg (r : ℕ) (α β : ℝ) (k : ℕ) : 0 ≤ abelAbsTerm r α β k :=
  abs_nonneg _

private lemma geom_bound_abelTerm_large (r : ℕ) (α : ℝ) {β ρ₁ ρ' q' : ℝ}
    (hβ0 : 0 ≤ β) (hρ₁_pos : 0 < ρ₁) (hρ₁_lt_one : ρ₁ < 1)
    (hρ'0 : 0 < ρ') (hq'_eq : q' = ρ' * Real.exp (1 - β)) {k : ℕ}
    (hk_pos : (0 : ℝ) < (k : ℝ))
    (hα_bound : |α| + β * (k : ℝ) ≤ ρ₁ * (k : ℝ))
    (hr_bound : ((k : ℝ) ^ r) * (ρ₁ / ρ') ^ k ≤ 1) :
    abelAbsTerm r α β k ≤ Real.exp (-α) * q' ^ k := by
  rw [abelAbsTerm]
  have habs_lin : |α + β * (k : ℝ)| ≤ ρ₁ * (k : ℝ) := by
    calc
      |α + β * (k : ℝ)| ≤ |α| + |β * (k : ℝ)| := abs_add_le _ _
      _ = |α| + β * (k : ℝ) := by
        rw [abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hk_pos.le]
      _ ≤ ρ₁ * (k : ℝ) := hα_bound
  have hρ₁_pow : ρ₁ ^ r ≤ 1 := pow_le_one₀ hρ₁_pos.le hρ₁_lt_one.le
  have hpow_bound : |α + β * (k : ℝ)| ^ (k + r) ≤ (ρ' * (k : ℝ)) ^ k := by
    calc
      |α + β * (k : ℝ)| ^ (k + r) ≤ (ρ₁ * (k : ℝ)) ^ (k + r) :=
        pow_le_pow_left₀ (abs_nonneg _) habs_lin (k + r)
      _ = ρ₁ ^ r * (((k : ℝ) ^ r * (ρ₁ / ρ') ^ k) * (ρ' * (k : ℝ)) ^ k) := by
        rw [pow_add, mul_pow, mul_pow, div_pow, mul_pow]
        have hρ'ne : ρ' ^ k ≠ 0 := pow_ne_zero k hρ'0.ne'
        field_simp [hρ'ne]
      _ ≤ 1 * (1 * (ρ' * (k : ℝ)) ^ k) :=
        mul_le_mul hρ₁_pow
          (mul_le_mul_of_nonneg_right hr_bound (pow_nonneg (mul_nonneg hρ'0.le hk_pos.le) k))
          (mul_nonneg (mul_nonneg (pow_nonneg hk_pos.le r)
            (pow_nonneg (div_nonneg hρ₁_pos.le hρ'0.le) k))
            (pow_nonneg (mul_nonneg hρ'0.le hk_pos.le) k))
          zero_le_one
      _ = (ρ' * (k : ℝ)) ^ k := by ring
  have hexp_bound :
      Real.exp (-(α + β * (k : ℝ))) ≤ Real.exp (-α) * Real.exp (-(β * (k : ℝ))) := by
    rw [neg_add, Real.exp_add]
  have hstirl : ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    nat_pow_div_factorial_le_exp_pow k
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
  calc
    |α + β * (k : ℝ)| ^ (k + r) / (k.factorial : ℝ) * Real.exp (-(α + β * (k : ℝ)))
        ≤ ((ρ' * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
            (Real.exp (-α) * Real.exp (-(β * (k : ℝ)))) :=
      mul_le_mul (div_le_div_of_nonneg_right hpow_bound (Nat.cast_nonneg _)) hexp_bound
        (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hρ'0.le hk_pos.le) k)
          (Nat.cast_nonneg _))
    _ = Real.exp (-α) * (ρ' ^ k * (((k : ℝ) ^ k) / (k.factorial : ℝ)) *
          Real.exp (-(β * (k : ℝ)))) := by
      rw [mul_pow]; ring
    _ ≤ Real.exp (-α) * (ρ' ^ k * Real.exp (k : ℝ) * Real.exp (-(β * (k : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hstirl (pow_nonneg hρ'0.le k)) (Real.exp_pos _).le
    _ = Real.exp (-α) * q' ^ k := by
      rw [hq'_eq, mul_pow, mul_assoc (ρ' ^ k), ← Real.exp_add, ← Real.exp_nat_mul]
      have hlin : (k : ℝ) + -(β * (k : ℝ)) = (k : ℝ) * (1 - β) := by ring
      rw [hlin]

private lemma exists_finset_bound (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (K : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ k < K, f k ≤ S :=
  ⟨∑ j ∈ Finset.range K, f j, Finset.sum_nonneg fun j _ ↦ hf j,
    fun _ hk ↦ Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_range.mpr hk)⟩

private lemma exists_geom_bound_abelTerm (r : ℕ) (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (C q : ℝ), 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ k : ℕ, abelAbsTerm r α β k ≤ C * q ^ k := by
  obtain ⟨ρ₁, ρ', q', hρ₁_pos, hβ_lt_ρ₁, hρ₁_lt_ρ', hρ'0, hq'0, hq'1, hq'_eq⟩ :=
    exists_geom_parameters hβ0 hβ1
  have hρ₁_lt_one : ρ₁ < 1 := by
    have hq_exp : q' < Real.exp (1 - β) := hq'1.trans_le (Real.one_le_exp (sub_nonneg.mpr hβ1.le))
    rw [hq'_eq] at hq_exp
    have hρ'_lt_one : ρ' < 1 := (mul_lt_iff_lt_one_left (Real.exp_pos (1 - β))).mp hq_exp
    exact hρ₁_lt_ρ'.trans hρ'_lt_one
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (|α| / (ρ₁ - β))
  have hratio0 : 0 < ρ₁ / ρ' := div_pos hρ₁_pos hρ'0
  have hratio1 : ρ₁ / ρ' < 1 := (div_lt_one hρ'0).mpr hρ₁_lt_ρ'
  have hsumm : Summable fun k : ℕ ↦ (k : ℝ) ^ r * (ρ₁ / ρ') ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r
      (by rw [Real.norm_eq_abs, abs_of_nonneg hratio0.le]; exact hratio1)
  have hpow_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ r * (ρ₁ / ρ') ^ k) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hpow_lim) 1 zero_lt_one
  obtain ⟨K, hK_one, hK_ge1, hK_ge2⟩ : ∃ K : ℕ, 1 ≤ K ∧ K₁ ≤ K ∧ K₂ ≤ K :=
    ⟨max 1 (max K₁ K₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨S_init, hS_nonneg, hS_ge⟩ := exists_finset_bound
    (fun k ↦ abelAbsTerm r α β k / q' ^ k)
    (fun k ↦ div_nonneg (abelAbsTerm_nonneg r α β k) (pow_nonneg hq'0.le k)) K
  have hC0 : 0 ≤ S_init + Real.exp (-α) := add_nonneg hS_nonneg (Real.exp_pos (-α)).le
  refine ⟨S_init + Real.exp (-α), q', hC0, hq'0.le, hq'1, fun k ↦ ?_⟩
  by_cases hk : k < K
  · have hqpow : 0 < q' ^ k := pow_pos hq'0 k
    have hle_sum := (div_le_iff₀ hqpow).mp (hS_ge k hk)
    have hleC : S_init ≤ S_init + Real.exp (-α) := le_add_of_nonneg_right (Real.exp_pos (-α)).le
    exact hle_sum.trans (mul_le_mul_of_nonneg_right hleC hqpow.le)
  · push Not at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα_bound : |α| + β * (k : ℝ) ≤ ρ₁ * (k : ℝ) := by
      have h1 : |α| < (ρ₁ - β) * (k : ℝ) := by
        rw [← div_lt_iff₀' (sub_pos.mpr hβ_lt_ρ₁)]
        exact hK₁.trans_le (Nat.cast_le.mpr (hK_ge1.trans hk))
      linarith
    have hr_bound : ((k : ℝ) ^ r) * (ρ₁ / ρ') ^ k ≤ 1 := by
      have hd := hK₂ k (hK_ge2.trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (pow_nonneg hk_pos.le r) (pow_nonneg hratio0.le k))] at hd
      exact hd.le
    calc
      abelAbsTerm r α β k ≤ Real.exp (-α) * q' ^ k :=
        geom_bound_abelTerm_large r α hβ0 hρ₁_pos hρ₁_lt_one hρ'0 hq'_eq hk_pos hα_bound hr_bound
      _ ≤ (S_init + Real.exp (-α)) * q' ^ k :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS_nonneg) (pow_nonneg hq'0.le k)

/-- Summability of the auxiliary series defining `abelPowerSum r α β` for `0 ≤ β < 1`. -/
theorem summable_abelPowerSum (r : ℕ) (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun k : ℕ ↦
      ((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) := by
  obtain ⟨C, q, _, hq0, hq1, hbound⟩ := exists_geom_bound_abelTerm r α hβ0 hβ1
  have hgeom : Summable fun k : ℕ ↦ C * q ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  exact Summable.of_norm_bounded hgeom fun k ↦ by
    rw [Real.norm_eq_abs]; exact hbound k

/-- Summability of `patelWeight β α` for `0 ≤ β < 1`. -/
theorem summable_patelWeight (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable (patelWeight β α) := by
  have hs := (summable_abelPowerSum 0 α hβ0 hβ1).mul_left (1 - β)
  refine hs.congr fun k ↦ ?_
  rw [patelWeight_def, add_zero, mul_assoc]

/-- Monotonicity of `x ↦ x ^ k * exp(-x)` on `[0, k]`. -/
theorem pow_mul_exp_neg_monoOn (k : ℕ) :
    MonotoneOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Set.Icc 0 (k : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (k : ℝ))
    (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ k * Real.exp (-t))
      (((k : ℝ) * x ^ (k - 1) - x ^ k) * Real.exp (-x)) x := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert hd1.mul hd2 using 1; ring
  rw [hd.deriv]
  rcases k with _ | m
  · simp at hx
  · simp only [Nat.add_sub_cancel]
    have hnonneg : 0 ≤ (((m + 1 : ℕ) : ℝ) - x) * x ^ m := by
      have hx0 : 0 ≤ x := hx.1.le
      have hxk : x ≤ ((m + 1 : ℕ) : ℝ) := hx.2.le
      exact mul_nonneg (sub_nonneg.mpr hxk) (pow_nonneg hx0 m)
    have hrew : (((m + 1 : ℕ) : ℝ) * x ^ m - x ^ (m + 1)) * Real.exp (-x) =
        ((((m + 1 : ℕ) : ℝ) - x) * x ^ m) * Real.exp (-x) := by
      rw [pow_succ]; ring
    rw [hrew]
    exact mul_nonneg hnonneg (Real.exp_pos _).le

end Papers.arxiv_1904_08635
