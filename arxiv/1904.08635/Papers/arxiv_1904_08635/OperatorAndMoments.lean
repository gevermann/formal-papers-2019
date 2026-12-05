module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.AbelClosedForms

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Positive Linear Operators `P_n^{[β]}` and Their Moments

Defines the operators `P_n^{[β]}(f, x) = ∑' k, p_β(k, n x) f(k / n)` (Eq. `(2.1)`), proves
summability for quadratically bounded functions, linearity, positivity, monotonicity, raw monomial
moments of orders `0..4` (Lemma 2), and central moments of orders `1..4` (Lemma 3) from Sections 2
and 3 of Prashantkumar Patel, *Some Approximation Properties of New Families of Positive Linear
Operators* (`arXiv:1904.08635v1`, *FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.patelOpEval`, `Papers.arxiv_1904_08635.patelOpIci`.
- `Papers.arxiv_1904_08635.summable_patelWeight_mul_nat_pow`,
  `Papers.arxiv_1904_08635.summable_patelOpEval_of_quadBounded`.
- `Papers.arxiv_1904_08635.patelOpEval_one`, `Papers.arxiv_1904_08635.patelOpEval_id`,
  `Papers.arxiv_1904_08635.patelOpEval_sq`, `Papers.arxiv_1904_08635.patelOpEval_cube`,
  `Papers.arxiv_1904_08635.patelOpEval_fourth` (Lemma 2).
- `Papers.arxiv_1904_08635.patelOpEval_central_one`,
  `Papers.arxiv_1904_08635.patelOpEval_central_two`,
  `Papers.arxiv_1904_08635.patelOpEval_central_three`,
  `Papers.arxiv_1904_08635.patelOpEval_central_fourth` (Lemma 3).

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Definition `(2.1)`, Lemma 2 (Section 3), and Lemma 3 (Section 3).

## Formalization notes
None in these definitions and moment identities.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

/-! ### Operator definitions, summability, positivity, and linearity -/

/-- Pointwise evaluation of the positive linear operator `P_n^{[β]}(f, x)` from Eq. `(2.1)`. -/
noncomputable def patelOpEval (β : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ))

/-- Definitional equation for `patelOpEval`. -/
lemma patelOpEval_def (β : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    patelOpEval β n f x =
      ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ)) :=
  rfl

/-- Evaluation of `P_n^{[β]}` on functions defined on `Set.Ici (0 : ℝ)`. -/
noncomputable def patelOpIci (β : ℝ) (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ)
    (x : Set.Ici (0 : ℝ)) : ℝ :=
  ∑' k : ℕ, patelWeight β ((n : ℝ) * (x : ℝ)) k *
    f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩

/-- Definitional equation for `patelOpIci`. -/
lemma patelOpIci_def (β : ℝ) (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ) (x : Set.Ici (0 : ℝ)) :
    patelOpIci β n f x =
      ∑' k : ℕ, patelWeight β ((n : ℝ) * (x : ℝ)) k *
        f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩ :=
  rfl

/-- Relation between `patelOpIci` and `patelOpEval` via clamping to `[0, ∞)`. -/
lemma patelOpIci_eq_patelOpEval (β : ℝ) (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ)
    (x : Set.Ici (0 : ℝ)) :
    patelOpIci β n f x = patelOpEval β n (fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (x : ℝ) := by
  rw [patelOpIci_def, patelOpEval_def]
  congr 1; ext k
  have hk : max ((k : ℝ) / (n : ℝ)) 0 = (k : ℝ) / (n : ℝ) :=
    max_eq_left (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))
  congr 2
  exact Subtype.ext hk.symm

private lemma summable_nat_pow_mul_pow_div_factorial (r : ℕ) (α : ℝ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ r * |α| ^ k / (k.factorial : ℝ) := by
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ r * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r (by norm_num)).tendsto_atTop_zero
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range K, (k : ℝ) ^ r * (1 / 2 : ℝ) ^ k
  have hpow_le : ∀ k : ℕ, (k : ℝ) ^ r ≤ C * (2 : ℝ) ^ k := by
    intro k
    by_cases hk : k < K
    · have hsingle : (k : ℝ) ^ r * (1 / 2 : ℝ) ^ k ≤ C := by
        have h1 := Finset.single_le_sum (f := fun j : ℕ ↦ (j : ℝ) ^ r * (1 / 2 : ℝ) ^ j)
          (fun j _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg j) r) (by positivity))
          (Finset.mem_range.mpr hk)
        dsimp [C]; linarith
      calc
        (k : ℝ) ^ r = ((k : ℝ) ^ r * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ C * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hsingle (by positivity)
    · push Not at hk
      have hd := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      have hC1 : 1 ≤ C := by
        dsimp [C]
        have hsum0 : 0 ≤ ∑ k ∈ Finset.range K, (k : ℝ) ^ r * (1 / 2 : ℝ) ^ k :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg j) r) (by positivity)
        linarith
      calc
        (k : ℝ) ^ r = ((k : ℝ) ^ r * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hd.le (by positivity)
        _ ≤ C * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have hdom : Summable fun k : ℕ ↦ C * ((2 * |α|) ^ k / (k.factorial : ℝ)) :=
    Summable.mul_left C (Real.summable_pow_div_factorial (2 * |α|))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
  calc
    (k : ℝ) ^ r * |α| ^ k / (k.factorial : ℝ)
      ≤ (C * (2 : ℝ) ^ k) * |α| ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hpow_le k) (by positivity))
          (Nat.cast_nonneg _)
    _ = C * ((2 * |α|) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring

/-- Summability of `k ↦ patelWeight β α k * (k : ℝ) ^ r` for `0 ≤ α` and `0 ≤ β < 1`. -/
theorem summable_patelWeight_mul_nat_pow (r : ℕ) (α : ℝ) {β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    Summable fun k : ℕ ↦ patelWeight β α k * (k : ℝ) ^ r := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · have hs := Summable.mul_left (Real.exp (-α)) (summable_nat_pow_mul_pow_div_factorial r α)
    refine hs.congr fun k ↦ ?_
    rw [patelWeight_def, abs_of_nonneg hα]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    ring
  · have hs := Summable.mul_left ((1 - β) * β⁻¹ ^ r) (summable_abelPowerSum r α hβ0 hβ1)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (patelWeight_nonneg hβ0 hβ1.le hα k) (by positivity))
      (fun k ↦ ?_) hs
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
    have hpow : (k : ℝ) ^ r ≤ β⁻¹ ^ r * (α + β * (k : ℝ)) ^ r := by
      have hlin : (k : ℝ) ≤ β⁻¹ * (α + β * (k : ℝ)) := by
        have hαβ : 0 ≤ β⁻¹ * α := mul_nonneg (inv_nonneg.mpr hβpos.le) hα
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβpos.ne', one_mul]
        linarith
      calc
        (k : ℝ) ^ r ≤ (β⁻¹ * (α + β * (k : ℝ))) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hlin r
        _ = β⁻¹ ^ r * (α + β * (k : ℝ)) ^ r := mul_pow _ _ r
    rw [patelWeight_def]
    have hbase_nonneg :
        0 ≤ ((α + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) := by
      positivity
    calc
      (1 - β) * ((α + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) *
          (k : ℝ) ^ r
        = (1 - β) * (((α + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
            Real.exp (-(α + β * (k : ℝ)))) * (k : ℝ) ^ r := by ring
      _ ≤ (1 - β) * (((α + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
            Real.exp (-(α + β * (k : ℝ)))) * (β⁻¹ ^ r * (α + β * (k : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg h1β hbase_nonneg)
      _ = (1 - β) * β⁻¹ ^ r *
            (((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) *
              Real.exp (-(α + β * (k : ℝ)))) := by
          rw [pow_add]; ring

/-- Summability of `k ↦ patelWeight β (n * x) k * f (k / n)` for quadratically bounded `f`. -/
theorem summable_patelOpEval_of_quadBounded {β x M : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M * (1 + t ^ 2)) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ)) := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have h0 := Summable.mul_left M (summable_patelWeight_mul_nat_pow 0 ((n : ℝ) * x) hα hβ0 hβ1)
  have h2 := Summable.mul_left (M / (n : ℝ) ^ 2)
    (summable_patelWeight_mul_nat_pow 2 ((n : ℝ) * x) hα hβ0 hβ1)
  refine Summable.of_norm_bounded (h0.add h2) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1.le hα k)]
  have hfk := hf ((k : ℝ) / (n : ℝ)) (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))
  calc
    patelWeight β ((n : ℝ) * x) k * |f ((k : ℝ) / (n : ℝ))|
      ≤ patelWeight β ((n : ℝ) * x) k * (M * (1 + ((k : ℝ) / (n : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hfk (patelWeight_nonneg hβ0 hβ1.le hα k)
    _ = M * (patelWeight β ((n : ℝ) * x) k * (k : ℝ) ^ 0) +
          (M / (n : ℝ) ^ 2) * (patelWeight β ((n : ℝ) * x) k * (k : ℝ) ^ 2) := by
        rw [div_pow, pow_zero]; ring

/-- Nonnegativity of `patelOpEval β n f x` for `f ≥ 0` on `[0, ∞)`. -/
theorem patelOpEval_nonneg {β x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) :
    0 ≤ patelOpEval β n f x :=
  tsum_nonneg fun k ↦
    mul_nonneg (patelWeight_nonneg hβ0 hβ1 (mul_nonneg (Nat.cast_nonneg n) hx) k)
      (hf _ (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)))

/-- Nonnegativity of `patelOpIci β n f x` for `f ≥ 0`. -/
theorem patelOpIci_nonneg {β : ℝ} {n : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {f : Set.Ici (0 : ℝ) → ℝ} (hf : ∀ t : Set.Ici (0 : ℝ), 0 ≤ f t) (x : Set.Ici (0 : ℝ)) :
    0 ≤ patelOpIci β n f x :=
  tsum_nonneg fun k ↦
    mul_nonneg (patelWeight_nonneg hβ0 hβ1 (mul_nonneg (Nat.cast_nonneg n) x.2) k) (hf _)

/-- Additivity of `patelOpEval β n`. -/
theorem patelOpEval_add {β x : ℝ} {n : ℕ} {f g : ℝ → ℝ}
    (hf : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ)))
    (hg : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * g ((k : ℝ) / (n : ℝ))) :
    patelOpEval β n (fun t ↦ f t + g t) x = patelOpEval β n f x + patelOpEval β n g x := by
  rw [patelOpEval_def, patelOpEval_def, patelOpEval_def, ← Summable.tsum_add hf hg]
  congr 1; ext k; ring

/-- Linearity under subtraction for `patelOpEval β n`. -/
theorem patelOpEval_sub {β x : ℝ} {n : ℕ} {f g : ℝ → ℝ}
    (hf : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ)))
    (hg : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * g ((k : ℝ) / (n : ℝ))) :
    patelOpEval β n (fun t ↦ f t - g t) x = patelOpEval β n f x - patelOpEval β n g x := by
  rw [patelOpEval_def, patelOpEval_def, patelOpEval_def, ← Summable.tsum_sub hf hg]
  congr 1; ext k; ring

/-- Scalar homogeneity of `patelOpEval β n`. -/
theorem patelOpEval_smul (β : ℝ) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    patelOpEval β n (fun t ↦ c * f t) x = c * patelOpEval β n f x := by
  rw [patelOpEval_def, patelOpEval_def, ← tsum_mul_left]
  congr 1; ext k; ring

/-- Monotonicity of `patelOpEval β n` for `0 ≤ x` and `0 ≤ β ≤ 1`. -/
theorem patelOpEval_mono {β x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {f g : ℝ → ℝ}
    (hf : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ)))
    (hg : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * g ((k : ℝ) / (n : ℝ)))
    (hfg : ∀ t : ℝ, 0 ≤ t → f t ≤ g t) :
    patelOpEval β n f x ≤ patelOpEval β n g x :=
  hf.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left
      (hfg _ (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)))
      (patelWeight_nonneg hβ0 hβ1 (mul_nonneg (Nat.cast_nonneg n) hx) k))
    hg

/-- Triangle inequality `|P_n^{[β]}(f, x)| ≤ P_n^{[β]}(|f|, x)`. -/
theorem abs_patelOpEval_le {β x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {f : ℝ → ℝ}
    (hf : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * |f ((k : ℝ) / (n : ℝ))|) :
    |patelOpEval β n f x| ≤ patelOpEval β n (fun t ↦ |f t|) x := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  rw [patelOpEval_def, patelOpEval_def]
  calc
    |∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ))|
      ≤ ∑' k : ℕ, ‖patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ))‖ :=
        norm_tsum_le_tsum_norm (hf.congr fun k ↦
          (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1 hα k)] :
            ‖patelWeight β ((n : ℝ) * x) k * f ((k : ℝ) / (n : ℝ))‖ =
              patelWeight β ((n : ℝ) * x) k * |f ((k : ℝ) / (n : ℝ))|).symm)
    _ = ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * |f ((k : ℝ) / (n : ℝ))| := by
        congr 1; ext k
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1 hα k)]

/-! ### Lemma 2: Raw monomial moments of orders `0` through `4` -/

private lemma nat_add_descFactorial_mul_factorial (m j : ℕ) :
    (m + j).descFactorial j * m.factorial = (m + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show m + (j + 1) = (m + j) + 1 by omega, Nat.succ_descFactorial_succ,
      Nat.factorial_succ]
    calc
      ((m + j + 1) * (m + j).descFactorial j) * m.factorial
        = (m + j + 1) * ((m + j).descFactorial j * m.factorial) := by ring
      _ = (m + j + 1) * (m + j).factorial := by rw [ih]

private lemma summable_patelWeight_mul_descFactorial (j : ℕ) (α : ℝ) {β : ℝ} (hα : 0 ≤ α)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun k : ℕ ↦ patelWeight β α k * (k.descFactorial j : ℝ) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (patelWeight_nonneg hβ0 hβ1.le hα k) (Nat.cast_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow k j)
      (patelWeight_nonneg hβ0 hβ1.le hα k))
    (summable_patelWeight_mul_nat_pow j α hα hβ0 hβ1)

private theorem tsum_patelWeight_mul_descFactorial (j : ℕ) (α : ℝ) {β : ℝ} (hα : 0 ≤ α)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∑' k : ℕ, patelWeight β α k * (k.descFactorial j : ℝ)) =
      (1 - β) * abelPowerSum j (α + (j : ℝ) * β) β := by
  have hs := summable_patelWeight_mul_descFactorial j α hα hβ0 hβ1
  rw [← hs.sum_add_tsum_nat_add j]
  have hpref : (∑ k ∈ Finset.range j, patelWeight β α k * (k.descFactorial j : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
    simp
  rw [hpref, zero_add, abelPowerSum_def,
    ← Summable.tsum_mul_left (1 - β)
      (summable_abelPowerSum j (α + (j : ℝ) * β) hβ0 hβ1)]
  congr 1; ext m
  rw [patelWeight_def]
  have hdesc : ((m + j).descFactorial j : ℝ) * (m.factorial : ℝ) = ((m + j).factorial : ℝ) := by
    exact_mod_cast nat_add_descFactorial_mul_factorial m j
  have hfact_ne : (((m + j).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_fact_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have harg : α + β * ((m + j : ℕ) : ℝ) = (α + (j : ℝ) * β) + β * (m : ℝ) := by push_cast; ring
  rw [harg]
  calc
    (1 - β) * ((α + (j : ℝ) * β + β * (m : ℝ)) ^ (m + j) / (((m + j).factorial : ℕ) : ℝ)) *
        Real.exp (-((α + (j : ℝ) * β) + β * (m : ℝ))) * (((m + j).descFactorial j : ℕ) : ℝ)
      = (1 - β) * (((α + (j : ℝ) * β + β * (m : ℝ)) ^ (m + j) *
          (((m + j).descFactorial j : ℝ) * (m.factorial : ℝ)) /
          ((((m + j).factorial : ℕ) : ℝ) * (m.factorial : ℝ))) *
          Real.exp (-((α + (j : ℝ) * β) + β * (m : ℝ)))) := by
          field_simp [hfact_ne, hm_fact_ne]
    _ = (1 - β) * (((α + (j : ℝ) * β + β * (m : ℝ)) ^ (m + j) / (m.factorial : ℝ)) *
          Real.exp (-((α + (j : ℝ) * β) + β * (m : ℝ)))) := by
          rw [hdesc]; field_simp [hfact_ne, hm_fact_ne]

/-- **Lemma 2 (item 1)**: `P_n^{[β]}(1, x) = 1`. -/
theorem patelOpEval_one {β x : ℝ} (n : ℕ) (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    patelOpEval β n (fun _ ↦ 1) x = 1 := by
  rw [patelOpEval_def]
  simp only [mul_one]
  exact tsum_patelWeight_eq_one (mul_nonneg (Nat.cast_nonneg n) hx) hβ0 hβ1

/-- **Lemma 2 (item 2)**: `P_n^{[β]}(t, x) = x / (1 - β) + β / (n (1 - β)²)`. -/
theorem patelOpEval_id {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    patelOpEval β n id x = x / (1 - β) + β / ((n : ℝ) * (1 - β) ^ 2) := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hs := summable_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1
  have hrew : patelOpEval β n id x =
      (n : ℝ)⁻¹ * ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 1 : ℝ) := by
    rw [patelOpEval_def, ← Summable.tsum_mul_left (n : ℝ)⁻¹ hs]
    congr 1; ext k
    simp only [id_eq, Nat.descFactorial_one]
    ring
  rw [hrew, tsum_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1]
  push_cast
  rw [abelPowerSum_one (by positivity) hβ0 hβ1]
  field_simp [hn_pos.ne', h1β]
  ring

/-- **Lemma 2 (item 3)**:
`P_n^{[β]}(t², x) = x² / (1 - β)² + x (1 + 2 β) / (n (1 - β)³) + β (1 + 2 β) / (n² (1 - β)⁴)`. -/
theorem patelOpEval_sq {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ t ^ 2) x =
      x ^ 2 / (1 - β) ^ 2 + x * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hs2 := summable_patelWeight_mul_descFactorial 2 ((n : ℝ) * x) hα hβ0 hβ1
  have hs1 := summable_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1
  have hrew : patelOpEval β n (fun t ↦ t ^ 2) x =
      ((n : ℝ) ^ 2)⁻¹ * ((∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 2 : ℝ)) +
        ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 1 : ℝ)) := by
    rw [patelOpEval_def, ← Summable.tsum_add hs2 hs1,
      ← Summable.tsum_mul_left ((n : ℝ) ^ 2)⁻¹ (hs2.add hs1)]
    congr 1; ext k
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel]; push_cast; rw [div_pow]; ring
  rw [hrew, tsum_patelWeight_mul_descFactorial 2 ((n : ℝ) * x) hα hβ0 hβ1,
    tsum_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1]
  push_cast
  rw [abelPowerSum_two (by positivity) hβ0 hβ1, abelPowerSum_one (by positivity) hβ0 hβ1]
  field_simp [hn_pos.ne', h1β]
  ring

/-- **Lemma 2 (item 4)**: closed form of `P_n^{[β]}(t³, x)`. -/
theorem patelOpEval_cube {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ t ^ 3) x =
      x ^ 3 / (1 - β) ^ 3 + 3 * x ^ 2 * (1 + β) / ((n : ℝ) * (1 - β) ^ 4) +
        x * (1 + 8 * β + 6 * β ^ 2) / ((n : ℝ) ^ 2 * (1 - β) ^ 5) +
        β * (1 + 8 * β + 6 * β ^ 2) / ((n : ℝ) ^ 3 * (1 - β) ^ 6) := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hs3 := summable_patelWeight_mul_descFactorial 3 ((n : ℝ) * x) hα hβ0 hβ1
  have hs2 := summable_patelWeight_mul_descFactorial 2 ((n : ℝ) * x) hα hβ0 hβ1
  have hs1 := summable_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1
  have hrew : patelOpEval β n (fun t ↦ t ^ 3) x =
      ((n : ℝ) ^ 3)⁻¹ * ((∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 3 : ℝ)) +
        3 * (∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 2 : ℝ)) +
        ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 1 : ℝ)) := by
    have s2 := Summable.mul_left 3 hs2
    rw [patelOpEval_def, ← Summable.tsum_mul_left 3 hs2,
      ← Summable.tsum_add hs3 s2, ← Summable.tsum_add (hs3.add s2) hs1,
      ← Summable.tsum_mul_left ((n : ℝ) ^ 3)⁻¹ ((hs3.add s2).add hs1)]
    congr 1; ext k
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul]
    rcases k with _ | _ | k
    · simp
    · simp; ring
    · rw [show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega]
      push_cast; rw [div_pow]; ring
  rw [hrew, tsum_patelWeight_mul_descFactorial 3 ((n : ℝ) * x) hα hβ0 hβ1,
    tsum_patelWeight_mul_descFactorial 2 ((n : ℝ) * x) hα hβ0 hβ1,
    tsum_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1]
  push_cast
  rw [abelPowerSum_three (by positivity) hβ0 hβ1, abelPowerSum_two (by positivity) hβ0 hβ1,
    abelPowerSum_one (by positivity) hβ0 hβ1]
  field_simp [hn_pos.ne', h1β]
  ring

/-- **Lemma 2 (item 5)**: closed form of `P_n^{[β]}(t⁴, x)`. -/
theorem patelOpEval_fourth {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ t ^ 4) x =
      x ^ 4 / (1 - β) ^ 4 + 2 * x ^ 3 * (3 + 2 * β) / ((n : ℝ) * (1 - β) ^ 5) +
        x ^ 2 * (7 + 26 * β + 12 * β ^ 2) / ((n : ℝ) ^ 2 * (1 - β) ^ 6) +
        x * (1 + 22 * β + 58 * β ^ 2 + 24 * β ^ 3) / ((n : ℝ) ^ 3 * (1 - β) ^ 7) +
        β * (1 + 22 * β + 58 * β ^ 2 + 24 * β ^ 3) / ((n : ℝ) ^ 4 * (1 - β) ^ 8) := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hs4 := summable_patelWeight_mul_descFactorial 4 ((n : ℝ) * x) hα hβ0 hβ1
  have hs3 := summable_patelWeight_mul_descFactorial 3 ((n : ℝ) * x) hα hβ0 hβ1
  have hs2 := summable_patelWeight_mul_descFactorial 2 ((n : ℝ) * x) hα hβ0 hβ1
  have hs1 := summable_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1
  have hrew : patelOpEval β n (fun t ↦ t ^ 4) x =
      ((n : ℝ) ^ 4)⁻¹ * ((∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 4 : ℝ)) +
        6 * (∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 3 : ℝ)) +
        7 * (∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 2 : ℝ)) +
        ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (k.descFactorial 1 : ℝ)) := by
    have s3 := Summable.mul_left 6 hs3
    have s2 := Summable.mul_left 7 hs2
    rw [patelOpEval_def, ← Summable.tsum_mul_left 6 hs3, ← Summable.tsum_mul_left 7 hs2,
      ← Summable.tsum_add hs4 s3, ← Summable.tsum_add (hs4.add s3) s2,
      ← Summable.tsum_add ((hs4.add s3).add s2) hs1,
      ← Summable.tsum_mul_left ((n : ℝ) ^ 4)⁻¹ (((hs4.add s3).add s2).add hs1)]
    congr 1; ext k
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rcases k with _ | _ | _ | k
    · simp
    · simp; ring
    · simp [div_pow]; ring
    · rw [show k + 1 + 1 + 1 - 3 = k by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega,
        show k + 1 + 1 + 1 - 1 = k + 2 by omega]
      push_cast; rw [div_pow]; ring
  rw [hrew, tsum_patelWeight_mul_descFactorial 4 ((n : ℝ) * x) hα hβ0 hβ1,
    tsum_patelWeight_mul_descFactorial 3 ((n : ℝ) * x) hα hβ0 hβ1,
    tsum_patelWeight_mul_descFactorial 2 ((n : ℝ) * x) hα hβ0 hβ1,
    tsum_patelWeight_mul_descFactorial 1 ((n : ℝ) * x) hα hβ0 hβ1]
  push_cast
  rw [abelPowerSum_four (by positivity) hβ0 hβ1, abelPowerSum_three (by positivity) hβ0 hβ1,
    abelPowerSum_two (by positivity) hβ0 hβ1, abelPowerSum_one (by positivity) hβ0 hβ1]
  field_simp [hn_pos.ne', h1β]
  ring

/-! ### Lemma 3: Central moments of orders `1` through `4` -/

private lemma summable_patelOpEval_monomial (r : ℕ) {β x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * ((k : ℝ) / (n : ℝ)) ^ r := by
  have hs := Summable.mul_left (((n : ℝ) ^ r)⁻¹)
    (summable_patelWeight_mul_nat_pow r ((n : ℝ) * x)
      (mul_nonneg (Nat.cast_nonneg n) hx) hβ0 hβ1)
  refine hs.congr fun k ↦ ?_
  rw [div_pow]; ring

/-- **Lemma 3 (item 1)**:
`P_n^{[β]}(t - x, x) = x β / (1 - β) + β / (n (1 - β)²)`. -/
theorem patelOpEval_central_one {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ t - x) x = x * β / (1 - β) + β / ((n : ℝ) * (1 - β) ^ 2) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hs1 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * ((k : ℝ) / (n : ℝ)) := by
    simpa using summable_patelOpEval_monomial 1 n hx hβ0 hβ1
  have hs0 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k :=
    summable_patelWeight ((n : ℝ) * x) hβ0 hβ1
  have hlin : patelOpEval β n (fun t ↦ t - x) x =
      patelOpEval β n id x - x * patelOpEval β n (fun _ ↦ 1) x := by
    simp only [patelOpEval_def, id_eq, mul_one]
    rw [← Summable.tsum_mul_left x hs0, ← Summable.tsum_sub hs1 (Summable.mul_left x hs0)]
    congr 1; ext k; ring
  rw [hlin, patelOpEval_id hn hx hβ0 hβ1, patelOpEval_one n hx hβ0 hβ1]
  field_simp [h1β]
  ring

private lemma summable_patelOpEval_monomial_zero_one_two {β x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable (fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k) ∧
      Summable (fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * ((k : ℝ) / (n : ℝ))) ∧
      Summable (fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * ((k : ℝ) / (n : ℝ)) ^ 2) :=
  ⟨summable_patelWeight ((n : ℝ) * x) hβ0 hβ1,
    by simpa using summable_patelOpEval_monomial 1 n hx hβ0 hβ1,
    summable_patelOpEval_monomial 2 n hx hβ0 hβ1⟩

/-- **Lemma 3 (item 2)**: closed form of `P_n^{[β]}((t - x)², x)`. -/
theorem patelOpEval_central_two {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ (t - x) ^ 2) x =
      x ^ 2 * β ^ 2 / (1 - β) ^ 2 + x * (1 + 2 * β ^ 2) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  obtain ⟨hs0, hs1, hs2⟩ := summable_patelOpEval_monomial_zero_one_two n hx hβ0 hβ1
  have hlin : patelOpEval β n (fun t ↦ (t - x) ^ 2) x =
      patelOpEval β n (fun t ↦ t ^ 2) x - 2 * x * patelOpEval β n id x +
        x ^ 2 * patelOpEval β n (fun _ ↦ 1) x := by
    simp only [patelOpEval_def, id_eq, mul_one]
    have s1 := Summable.mul_left (2 * x) hs1
    have s0 := Summable.mul_left (x ^ 2) hs0
    rw [← Summable.tsum_mul_left (2 * x) hs1, ← Summable.tsum_mul_left (x ^ 2) hs0,
      ← Summable.tsum_sub hs2 s1, ← Summable.tsum_add (hs2.sub s1) s0]
    congr 1; ext k; ring
  rw [hlin, patelOpEval_sq hn hx hβ0 hβ1, patelOpEval_id hn hx hβ0 hβ1,
    patelOpEval_one n hx hβ0 hβ1]
  field_simp [hn_pos.ne', h1β]
  ring

/-- **Lemma 3 (item 3)**: closed form of `P_n^{[β]}((t - x)³, x)`. -/
theorem patelOpEval_central_three {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ (t - x) ^ 3) x =
      x ^ 3 * β ^ 3 / (1 - β) ^ 3 + 3 * x ^ 2 * β * (1 + β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) +
        x * (1 + 5 * β + 3 * β ^ 2 + 6 * β ^ 3) / ((n : ℝ) ^ 2 * (1 - β) ^ 5) +
        β * (1 + 8 * β + 6 * β ^ 2) / ((n : ℝ) ^ 3 * (1 - β) ^ 6) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hs3 := summable_patelOpEval_monomial 3 n hx hβ0 hβ1
  obtain ⟨hs0, hs1, hs2⟩ := summable_patelOpEval_monomial_zero_one_two n hx hβ0 hβ1
  have hlin : patelOpEval β n (fun t ↦ (t - x) ^ 3) x =
      patelOpEval β n (fun t ↦ t ^ 3) x - 3 * x * patelOpEval β n (fun t ↦ t ^ 2) x +
        3 * x ^ 2 * patelOpEval β n id x - x ^ 3 * patelOpEval β n (fun _ ↦ 1) x := by
    simp only [patelOpEval_def, id_eq, mul_one]
    have s2 := Summable.mul_left (3 * x) hs2
    have s1 := Summable.mul_left (3 * x ^ 2) hs1
    have s0 := Summable.mul_left (x ^ 3) hs0
    rw [← Summable.tsum_mul_left (3 * x) hs2, ← Summable.tsum_mul_left (3 * x ^ 2) hs1,
      ← Summable.tsum_mul_left (x ^ 3) hs0,
      ← Summable.tsum_sub hs3 s2, ← Summable.tsum_add (hs3.sub s2) s1,
      ← Summable.tsum_sub ((hs3.sub s2).add s1) s0]
    congr 1; ext k; ring
  rw [hlin, patelOpEval_cube hn hx hβ0 hβ1, patelOpEval_sq hn hx hβ0 hβ1,
    patelOpEval_id hn hx hβ0 hβ1, patelOpEval_one n hx hβ0 hβ1]
  field_simp [hn_pos.ne', h1β]
  ring

/-- **Lemma 3 (item 4)**: closed form of `P_n^{[β]}((t - x)⁴, x)`. -/
theorem patelOpEval_central_fourth {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ (t - x) ^ 4) x =
      x ^ 4 * β ^ 4 / (1 - β) ^ 4 + 2 * x ^ 3 * β ^ 2 * (3 + 2 * β ^ 2) / ((n : ℝ) * (1 - β) ^ 5) +
        x ^ 2 * (3 + 4 * β + 20 * β ^ 2 + 6 * β ^ 3 + 12 * β ^ 4) / ((n : ℝ) ^ 2 * (1 - β) ^ 6) +
        x * (1 + 18 * β + 30 * β ^ 2 + 32 * β ^ 3 + 24 * β ^ 4) / ((n : ℝ) ^ 3 * (1 - β) ^ 7) +
        β * (1 + 22 * β + 58 * β ^ 2 + 24 * β ^ 3) / ((n : ℝ) ^ 4 * (1 - β) ^ 8) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hs4 := summable_patelOpEval_monomial 4 n hx hβ0 hβ1
  have hs3 := summable_patelOpEval_monomial 3 n hx hβ0 hβ1
  obtain ⟨hs0, hs1, hs2⟩ := summable_patelOpEval_monomial_zero_one_two n hx hβ0 hβ1
  have hlin : patelOpEval β n (fun t ↦ (t - x) ^ 4) x =
      patelOpEval β n (fun t ↦ t ^ 4) x - 4 * x * patelOpEval β n (fun t ↦ t ^ 3) x +
        6 * x ^ 2 * patelOpEval β n (fun t ↦ t ^ 2) x - 4 * x ^ 3 * patelOpEval β n id x +
        x ^ 4 * patelOpEval β n (fun _ ↦ 1) x := by
    simp only [patelOpEval_def, id_eq, mul_one]
    have s3 := Summable.mul_left (4 * x) hs3
    have s2 := Summable.mul_left (6 * x ^ 2) hs2
    have s1 := Summable.mul_left (4 * x ^ 3) hs1
    have s0 := Summable.mul_left (x ^ 4) hs0
    rw [← Summable.tsum_mul_left (4 * x) hs3, ← Summable.tsum_mul_left (6 * x ^ 2) hs2,
      ← Summable.tsum_mul_left (4 * x ^ 3) hs1, ← Summable.tsum_mul_left (x ^ 4) hs0,
      ← Summable.tsum_sub hs4 s3, ← Summable.tsum_add (hs4.sub s3) s2,
      ← Summable.tsum_sub ((hs4.sub s3).add s2) s1,
      ← Summable.tsum_add (((hs4.sub s3).add s2).sub s1) s0]
    congr 1; ext k; ring
  rw [hlin, patelOpEval_fourth hn hx hβ0 hβ1, patelOpEval_cube hn hx hβ0 hβ1,
    patelOpEval_sq hn hx hβ0 hβ1, patelOpEval_id hn hx hβ0 hβ1, patelOpEval_one n hx hβ0 hβ1]
  field_simp [hn_pos.ne', h1β]
  ring

end Papers.arxiv_1904_08635
