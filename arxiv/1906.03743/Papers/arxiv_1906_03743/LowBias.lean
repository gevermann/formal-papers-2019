module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, "Coin Theorems and the
   Fourier Expansion", arXiv:1906.03743, https://arxiv.org/abs/1906.03743, DOI:
   https://doi.org/10.4086/cjtcs.2020.004. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.FourierGrowth
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Bias Coin Distinguishing Advantage and Level-1 Fourier Spectrum

This module formalizes Section 1 and the low-bias / level-`1` Fourier equivalence of Section 2 from
Rohit Agrawal, *"Coin Theorems and the Fourier Expansion"* (`arXiv:1906.03743`), on canonical
`Cslib.BitString` and `PaperLib.BooleanFunction` carriers under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1906_03743.coinAdvantage`, `Papers.arxiv_1906_03743.classCoinAdvantage`:
  coin-distinguishing advantage `|biasedExpect ε f - 𝔼 x, f x|` for individual functions and
  function classes (Definition 1.1).
* `Papers.arxiv_1906_03743.posCoordCount`,
  `Papers.arxiv_1906_03743.symmetricCoinDistinguisher`: count of `+1` (`false`) coordinates and
  Neyman–Pearson likelihood-ratio threshold distinguisher.
* `Papers.arxiv_1906_03743.andTwoFun`: concrete nonlinear sign-monotone two-bit conjunction
  witnessing the `O(|ε|)` difference-quotient remainder rate.

## Main results

* `Papers.arxiv_1906_03743.coinAdvantage_le_symmetricCoinDistinguisher`: Neyman–Pearson threshold
  optimality among all `[-1, 1]`-valued distinguishers.
* `Papers.arxiv_1906_03743.fourierCoeff_eq_expect_mul_chi` (`fourierCoeff_eq_expect_mul_chi`):
  normalized Fourier coefficient expectation identity (Definition 1.2).
* `Papers.arxiv_1906_03743.coinAdvantage_le_two_mul_of_hasFourierGrowth`,
  `Papers.arxiv_1906_03743.classCoinAdvantage_le_two_mul_of_hasFourierGrowth`: folklore
  implication from Fourier growth `L_{1, k}(f) ≤ t ^ k` to strong coin bounds `2 t |ε|`.
* `Papers.arxiv_1906_03743.hasDerivAt_biasedExpect_zero`,
  `Papers.arxiv_1906_03743.tendsto_div_biasedExpect_sub_expect_zero`,
  `Papers.arxiv_1906_03743.abs_div_biasedExpect_sub_sum_singleton_le_high_var`,
  `Papers.arxiv_1906_03743.abs_div_biasedExpect_sub_sum_singleton_le_var`,
  `Papers.arxiv_1906_03743.abs_div_biasedExpect_sub_sum_singleton_le`,
  `Papers.arxiv_1906_03743.abs_div_biasedExpect_sub_sum_singleton_le_max_levelL2`: Proposition 2.1
  limit and effective convergence rates.
* `Papers.arxiv_1906_03743.levelOneNorm_le_sInf_of_fourierCoeff_nonneg`,
  `Papers.arxiv_1906_03743.totalInfluence_le_sInf_of_isSignMonotone`,
  `Papers.arxiv_1906_03743.classLevelOneNorm_le_sInf_of_coin_bound`,
  `Papers.arxiv_1906_03743.classLevelOneNorm_le_mul_add_one_of_coin_inv_nat`: Corollaries 2.2
  and 2.3.
* `Papers.arxiv_1906_03743.coinAdvantage_le_of_abs_sum_singleton_le`,
  `Papers.arxiv_1906_03743.coinAdvantage_le_two_mul_of_abs_sum_singleton_le`,
  `Papers.arxiv_1906_03743.coinAdvantage_le_of_lt_threshold`,
  `Papers.arxiv_1906_03743.coinAdvantage_le_all_biases_of_ge_threshold`: Corollaries 2.5 and 2.6.

## References

* R. Agrawal, *Coin Theorems and the Fourier Expansion*, `arXiv:1906.03743`, Chicago Journal of
  Theoretical Computer Science 2020, Art. 4 (doi:10.4086/cjtcs.2020.004).
-/

public section

namespace Papers.arxiv_1906_03743

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Coin Problem and Symmetric Linear Threshold Optimality -/

section CoinProblem

variable {n : ℕ}

private lemma expect_eq_inv_two_pow_mul_sum (f : (Fin n → Bool) → ℝ) :
    (𝔼 x, f x) = ((2 : ℝ) ^ n)⁻¹ * ∑ x, f x := by
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  rw [Finset.expect_eq_sum_div_card, card_univ, hcard, div_eq_inv_mul]

/-- The advantage `|biasedExpect ε f - 𝔼 x, f x|` of `f : (Fin n → Bool) → ℝ` in distinguishing
`ε`-biased coins from uniform coins (Definition 1.1). -/
@[expose]
noncomputable def coinAdvantage (ε : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  |biasedExpect ε f - 𝔼 x, f x|

@[simp]
theorem coinAdvantage_zero (f : (Fin n → Bool) → ℝ) : coinAdvantage 0 f = 0 := by
  simp [coinAdvantage]

@[simp]
theorem coinAdvantage_const (ε c : ℝ) : coinAdvantage (n := n) ε (fun _ ↦ c) = 0 := by
  simp [coinAdvantage]

/-- Nonnegativity of `coinAdvantage`. -/
theorem coinAdvantage_nonneg (ε : ℝ) (f : (Fin n → Bool) → ℝ) : 0 ≤ coinAdvantage ε f :=
  abs_nonneg _

@[simp]
theorem coinAdvantage_neg (ε : ℝ) (f : (Fin n → Bool) → ℝ) :
    coinAdvantage ε (-f) = coinAdvantage ε f := by
  have hneg : (-f : (Fin n → Bool) → ℝ) = fun x ↦ (-1 : ℝ) * f x := funext fun x ↦ by simp
  rw [coinAdvantage, coinAdvantage, hneg, biasedExpect_mul_left, ← mul_expect]
  have hsub : (-1 : ℝ) * biasedExpect ε f - (-1 : ℝ) * 𝔼 x, f x =
      -(biasedExpect ε f - 𝔼 x, f x) := by ring
  rw [hsub, abs_neg]

/-- Absolute scalar homogeneity of `coinAdvantage`. -/
theorem coinAdvantage_smul (ε c : ℝ) (f : (Fin n → Bool) → ℝ) :
    coinAdvantage ε (c • f) = |c| * coinAdvantage ε f := by
  have hsmul : (c • f : (Fin n → Bool) → ℝ) = fun x ↦ c * f x := rfl
  rw [coinAdvantage, coinAdvantage, hsmul, biasedExpect_mul_left, ← mul_expect, ← mul_sub, abs_mul]

/-- Any `f : (Fin n → Bool) → [-1, 1]` has distinguishing advantage at most `2` when `|ε| ≤ 1`. -/
theorem coinAdvantage_le_two_of_abs_le_one {ε : ℝ} (hε : |ε| ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : coinAdvantage ε f ≤ 2 := by
  rw [coinAdvantage]
  have h1 : |biasedExpect ε f| ≤ 1 := abs_biasedExpect_le hε hf
  have h0 : |𝔼 x, f x| ≤ 1 := by
    rw [← biasedExpect_zero]
    exact abs_biasedExpect_le (by norm_num) hf
  calc |biasedExpect ε f - 𝔼 x, f x|
      ≤ |biasedExpect ε f| + |𝔼 x, f x| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h0
    _ = 2 := by norm_num

/-- A nonempty Walsh character `chi ℝ S` achieves coin distinguishing advantage `|ε| ^ #S`. -/
theorem coinAdvantage_chi (ε : ℝ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    coinAdvantage ε (chi ℝ S) = |ε| ^ #S := by
  rw [coinAdvantage, biasedExpect_chi, ← biasedExpect_zero, biasedExpect_chi,
    zero_pow (card_ne_zero.mpr hS), sub_zero, abs_pow]

/-- Worst-case coin distinguishing advantage `sup_{f ∈ ℱ} coinAdvantage ε f` of a class `ℱ`. -/
noncomputable def classCoinAdvantage (ε : ℝ) (ℱ : Set ((Fin n → Bool) → ℝ)) : ℝ :=
  sSup (coinAdvantage ε '' ℱ)

@[simp]
theorem classCoinAdvantage_empty (ε : ℝ) : classCoinAdvantage (n := n) ε ∅ = 0 := by
  simp [classCoinAdvantage]

/-- Nonnegativity of `classCoinAdvantage`. -/
theorem classCoinAdvantage_nonneg (ε : ℝ) (ℱ : Set ((Fin n → Bool) → ℝ)) :
    0 ≤ classCoinAdvantage ε ℱ :=
  Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ coinAdvantage_nonneg ε f

/-- Uniform pointwise boundedness of `ℱ` implies `BddAbove (coinAdvantage ε '' ℱ)` when `|ε| ≤ 1`.
-/
theorem bddAbove_coinAdvantage_image_of_abs_le {ε M : ℝ} (hε : |ε| ≤ 1)
    {ℱ : Set ((Fin n → Bool) → ℝ)} (hM : ∀ f ∈ ℱ, ∀ x, |f x| ≤ M) :
    BddAbove (coinAdvantage ε '' ℱ) := by
  refine ⟨2 * max M 0, fun _ ⟨f, hf, hfeq⟩ ↦ ?_⟩
  rw [← hfeq, coinAdvantage]
  have hM' : ∀ x, |f x| ≤ max M 0 := fun x ↦ (hM f hf x).trans (le_max_left M 0)
  have h1 : |biasedExpect ε f| ≤ max M 0 := abs_biasedExpect_le hε hM'
  have h0 : |𝔼 x, f x| ≤ max M 0 := by
    rw [← biasedExpect_zero]
    exact abs_biasedExpect_le (by norm_num) hM'
  linarith [abs_sub (biasedExpect ε f) (𝔼 x, f x)]

/-- Member coin advantage is bounded by `classCoinAdvantage` whenever the image is bounded above. -/
theorem coinAdvantage_le_classCoinAdvantage {ε : ℝ} {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hbdd : BddAbove (coinAdvantage ε '' ℱ)) {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) :
    coinAdvantage ε f ≤ classCoinAdvantage ε ℱ :=
  le_csSup hbdd ⟨f, hf, rfl⟩

/-- Upper bound on `classCoinAdvantage` for a nonempty class `ℱ`. -/
theorem classCoinAdvantage_le {ε : ℝ} {ℱ : Set ((Fin n → Bool) → ℝ)} (hne : ℱ.Nonempty) {B : ℝ}
    (hB : ∀ f ∈ ℱ, coinAdvantage ε f ≤ B) : classCoinAdvantage ε ℱ ≤ B :=
  csSup_le (hne.image _) fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ hB f hf

/-- Number of `+1`-coordinates (`false` entries under `signVal`) of `x : Fin n → Bool`. -/
def posCoordCount (x : Fin n → Bool) : ℕ :=
  #{i : Fin n | x i = false}

/-- The number of `+1`-coordinates of `x : Fin n → Bool` is at most `n`. -/
theorem posCoordCount_le (x : Fin n → Bool) : posCoordCount x ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Exact likelihood formula for `biasedCoinWeight` in terms of `posCoordCount x`. -/
theorem biasedCoinWeight_eq_pow_posCoordCount (ε : ℝ) (x : Fin n → Bool) :
    biasedCoinWeight ε x =
      ((2 : ℝ) ^ n)⁻¹ * ((1 + ε) ^ posCoordCount x * (1 - ε) ^ (n - posCoordCount x)) := by
  rw [biasedCoinWeight_eq_prod]
  have hdiv : (∏ i : Fin n, (1 + ε * signVal (x i)) / 2) =
      ((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, (1 + ε * signVal (x i)) := by
    simp_rw [div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow,
      mul_comm]
  rw [hdiv]
  congr 1
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n ↦ x i = false)]
  have hpos : (∏ i ∈ univ.filter (fun i : Fin n ↦ x i = false), (1 + ε * signVal (x i))) =
      (1 + ε) ^ posCoordCount x := by
    refine (prod_congr rfl (g := fun _ ↦ 1 + ε) fun i hi ↦ ?_).trans ?_
    · rw [(mem_filter.mp hi).2, signVal_false, mul_one]
    · rw [prod_const, posCoordCount]
  have hneg_card : #(univ.filter fun i : Fin n ↦ ¬x i = false) = n - posCoordCount x := by
    have hadd := card_filter_add_card_filter_not (s := univ) (p := fun i : Fin n ↦ x i = false)
    rw [card_univ, Fintype.card_fin, ← posCoordCount] at hadd
    omega
  have hneg : (∏ i ∈ univ.filter (fun i : Fin n ↦ ¬x i = false), (1 + ε * signVal (x i))) =
      (1 - ε) ^ (n - posCoordCount x) := by
    refine (prod_congr rfl (g := fun _ ↦ 1 - ε) fun i hi ↦ ?_).trans ?_
    · have htrue : x i = true := by
        cases hx : x i
        · exact False.elim ((mem_filter.mp hi).2 hx)
        · rfl
      rw [htrue, signVal_true]
      ring
    · rw [prod_const, hneg_card]
  rw [hpos, hneg]

/-- Symmetric Neyman–Pearson threshold distinguisher for the `ε`-coin problem. -/
noncomputable def symmetricCoinDistinguisher (ε : ℝ) (x : Fin n → Bool) : ℝ :=
  if 1 ≤ (1 + ε) ^ posCoordCount x * (1 - ε) ^ (n - posCoordCount x) then 1 else -1

/-- `symmetricCoinDistinguisher` takes values in `{-1, 1}`. -/
theorem symmetricCoinDistinguisher_eq_one_or_neg_one (ε : ℝ) (x : Fin n → Bool) :
    symmetricCoinDistinguisher ε x = 1 ∨ symmetricCoinDistinguisher ε x = -1 := by
  rw [symmetricCoinDistinguisher]
  split_ifs <;> simp

@[simp]
theorem abs_symmetricCoinDistinguisher (ε : ℝ) (x : Fin n → Bool) :
    |symmetricCoinDistinguisher ε x| = 1 := by
  rcases symmetricCoinDistinguisher_eq_one_or_neg_one ε x with h | h <;> simp [h]

private lemma likelihood_mono_of_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    (1 + ε) ^ k₁ * (1 - ε) ^ (n - k₁) ≤ (1 + ε) ^ k₂ * (1 - ε) ^ (n - k₂) := by
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 ≤ 1 + ε := by linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : n - k₁ = (n - (k₁ + d)) + d := by omega
  rw [hsub, pow_add (1 - ε), pow_add (1 + ε)]
  have hd : (1 - ε) ^ d ≤ (1 + ε) ^ d := pow_le_pow_left₀ h1m.le (by linarith) d
  have hbase : 0 ≤ (1 + ε) ^ k₁ * (1 - ε) ^ (n - (k₁ + d)) :=
    mul_nonneg (pow_nonneg h1p _) (pow_nonneg h1m.le _)
  calc (1 + ε) ^ k₁ * ((1 - ε) ^ (n - (k₁ + d)) * (1 - ε) ^ d)
      = ((1 + ε) ^ k₁ * (1 - ε) ^ (n - (k₁ + d))) * (1 - ε) ^ d := by ring
    _ ≤ ((1 + ε) ^ k₁ * (1 - ε) ^ (n - (k₁ + d))) * (1 + ε) ^ d :=
        mul_le_mul_of_nonneg_left hd hbase
    _ = (1 + ε) ^ k₁ * (1 + ε) ^ d * (1 - ε) ^ (n - (k₁ + d)) := by ring

/-- For `0 ≤ ε < 1`, `symmetricCoinDistinguisher ε` is sign-monotone. -/
theorem isSignMonotone_symmetricCoinDistinguisher {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsSignMonotone (symmetricCoinDistinguisher (n := n) ε) := by
  intro x y hxy
  have hk : posCoordCount x ≤ posCoordCount y := by
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have hi' := hxy i
    rw [hi, signVal_false] at hi'
    cases hy : y i
    · rfl
    · rw [hy, signVal_true] at hi'
      norm_num at hi'
  have hlik := likelihood_mono_of_le hε0 hε1 hk (posCoordCount_le y)
  simp only [symmetricCoinDistinguisher]
  split_ifs with hx hy
  · exact le_rfl
  · exact False.elim (hy (hx.trans hlik))
  · norm_num
  · exact le_rfl

/-- The signed expectation difference of `symmetricCoinDistinguisher ε` equals the `ℓ₁` distance
`∑ x, |biasedCoinWeight ε x - 2 ^ (-n)|`. -/
theorem biasedExpect_sub_expect_symmetricCoinDistinguisher (ε : ℝ) :
    biasedExpect ε (symmetricCoinDistinguisher (n := n) ε) -
        (𝔼 x, symmetricCoinDistinguisher (n := n) ε x) =
      ∑ x : Fin n → Bool, |biasedCoinWeight ε x - ((2 : ℝ) ^ n)⁻¹| := by
  rw [biasedExpect_eq_sum, expect_eq_inv_two_pow_mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sub_mul, biasedCoinWeight_eq_pow_posCoordCount, symmetricCoinDistinguisher]
  set L : ℝ := (1 + ε) ^ posCoordCount x * (1 - ε) ^ (n - posCoordCount x)
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hfactor : ((2 : ℝ) ^ n)⁻¹ * L - ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n)⁻¹ * (L - 1) := by ring
  rw [hfactor, abs_mul, abs_of_pos h2]
  split_ifs with hL
  · rw [mul_one, abs_of_nonneg (sub_nonneg.mpr hL)]
  · push Not at hL
    rw [abs_of_neg (sub_neg.mpr hL)]
    ring

/-- The coin advantage of `symmetricCoinDistinguisher ε` equals the `ℓ₁` distance between the
`ε`-biased and uniform distributions on `Fin n → Bool`. -/
theorem coinAdvantage_symmetricCoinDistinguisher_eq_l1_dist (ε : ℝ) :
    coinAdvantage ε (symmetricCoinDistinguisher (n := n) ε) =
      ∑ x : Fin n → Bool, |biasedCoinWeight ε x - ((2 : ℝ) ^ n)⁻¹| := by
  rw [coinAdvantage, biasedExpect_sub_expect_symmetricCoinDistinguisher]
  exact abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Neyman–Pearson threshold optimality**: among all `f : (Fin n → Bool) → [-1, 1]`,
`symmetricCoinDistinguisher ε` maximizes `coinAdvantage ε`. -/
theorem coinAdvantage_le_symmetricCoinDistinguisher (ε : ℝ) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) :
    coinAdvantage ε f ≤ coinAdvantage ε (symmetricCoinDistinguisher (n := n) ε) := by
  rw [coinAdvantage_symmetricCoinDistinguisher_eq_l1_dist, coinAdvantage, biasedExpect_eq_sum,
    expect_eq_inv_two_pow_mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

end CoinProblem

/-! ### Fourier Identities and Folklore Fourier-Growth Coin Theorem -/

section FolkloreFourierGrowth

variable {n : ℕ}

/-- Normalized Fourier coefficient as uniform expectation against `chi ℝ S` (Definition 1.2). -/
theorem fourierCoeff_eq_expect_mul_chi (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = 𝔼 x, f x * chi ℝ S x :=
  rfl

private lemma sum_singleton_eq_sum_filter_card_one' (g : Finset (Fin n) → ℝ) :
    (∑ i : Fin n, g {i}) = ∑ S : Finset (Fin n) with #S = 1, g S := by
  refine sum_nbij (fun i ↦ ({i} : Finset (Fin n))) (fun i _ ↦ by simp)
    (fun _ _ _ _ hij ↦ singleton_injective hij) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, hi⟩ := card_eq_one.mp (mem_filter.mp hS).2
  exact ⟨i, mem_univ i, hi.symm⟩

/-- High-level Parseval variance decomposition (Lemma 2.7):
`Var[f] - ∑ i, f̂({i}) ^ 2 = ∑_{|S| ≥ 2} f̂(S) ^ 2`. -/
theorem expect_sub_expect_sq_sub_sum_singleton_sq (f : (Fin n → Bool) → ℝ) :
    (𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2 =
      ∑ S : Finset (Fin n) with 2 ≤ #S, fourierCoeff f S ^ 2 := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq,
    sum_singleton_eq_sum_filter_card_one' (fun S ↦ fourierCoeff f S ^ 2)]
  have hpart : univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅) =
      univ.filter (fun S : Finset (Fin n) ↦ #S = 1) ∪
        univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ #S) := by
    ext S
    simp only [mem_filter, mem_union, mem_univ, true_and, ← nonempty_iff_ne_empty, ← card_pos]
    omega
  have hdisj : Disjoint (univ.filter (fun S : Finset (Fin n) ↦ #S = 1))
      (univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ #S)) := by
    rw [disjoint_filter]
    intro _ _ h1 h2
    omega
  rw [hpart, sum_union hdisj, add_sub_cancel_left]

/-- Triangle-inequality bound on `coinAdvantage` in terms of `levelL1Norm`. -/
theorem coinAdvantage_le_sum_pow_mul_levelL1Norm (ε : ℝ) (f : (Fin n → Bool) → ℝ) :
    coinAdvantage ε f ≤ ∑ k ∈ Icc 1 n, |ε| ^ k * levelL1Norm k f := by
  rw [coinAdvantage, biasedExpect_sub_expect_eq_sum_Icc, Fintype.card_fin]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_sum_fourierCoeff_le_levelL1Norm k f)
    (pow_nonneg (abs_nonneg ε) k)

/-- Polynomial folklore bound: if `levelL1Norm k f ≤ t ^ k` for `1 ≤ k ≤ n`, then
`coinAdvantage ε f ≤ ∑ k ∈ Icc 1 n, (|ε| * t) ^ k`. -/
theorem coinAdvantage_le_sum_Icc_of_levelL1Norm_le_pow {t : ℝ} (ε : ℝ) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ k ∈ Icc 1 n, levelL1Norm k f ≤ t ^ k) :
    coinAdvantage ε f ≤ ∑ k ∈ Icc 1 n, (|ε| * t) ^ k := by
  refine (coinAdvantage_le_sum_pow_mul_levelL1Norm ε f).trans (sum_le_sum fun k hk ↦ ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hf k hk) (pow_nonneg (abs_nonneg ε) k)

private lemma one_sub_mul_sum_range_pow (u : ℝ) :
    ∀ m : ℕ, (1 - u) * ∑ j ∈ range m, u ^ j = 1 - u ^ m
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, mul_add, one_sub_mul_sum_range_pow u m, pow_succ]
    ring

/-- Geometric-series folklore coin bound: if `0 ≤ t`, `|ε| * t < 1`, and `levelL1Norm k f ≤ t ^ k`
for `1 ≤ k ≤ n`, then `coinAdvantage ε f ≤ |ε| * t / (1 - |ε| * t)`. -/
theorem coinAdvantage_le_div_of_levelL1Norm_le_pow {t ε : ℝ} (ht : 0 ≤ t) (hεt : |ε| * t < 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ k ∈ Icc 1 n, levelL1Norm k f ≤ t ^ k) :
    coinAdvantage ε f ≤ |ε| * t / (1 - |ε| * t) := by
  set u : ℝ := |ε| * t
  have hu0 : 0 ≤ u := mul_nonneg (abs_nonneg ε) ht
  have h1u : 0 < 1 - u := sub_pos.mpr hεt
  have hreindex : (∑ k ∈ Icc 1 n, u ^ k) = u * ∑ j ∈ range n, u ^ j := by
    rw [mul_sum]
    refine sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1)
      (fun k hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
      (fun j hj ↦ mem_Icc.mpr (by have := mem_range.mp hj; omega))
      (fun k hk ↦ by have := mem_Icc.mp hk; omega)
      (fun _ _ ↦ by omega)
      (fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  have hgeom : ∑ j ∈ range n, u ^ j ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ h1u, mul_comm]
    have hmul := one_sub_mul_sum_range_pow u n
    have hun : 0 ≤ u ^ n := pow_nonneg hu0 n
    linarith
  calc coinAdvantage ε f ≤ ∑ k ∈ Icc 1 n, u ^ k :=
    coinAdvantage_le_sum_Icc_of_levelL1Norm_le_pow ε hf
    _ = u * ∑ j ∈ range n, u ^ j := hreindex
    _ ≤ u * (1 / (1 - u)) := mul_le_mul_of_nonneg_left hgeom hu0
    _ = u / (1 - u) := mul_one_div u (1 - u)

/-- Quantitative folklore coin bound: if `0 ≤ t`, `|ε| * t ≤ 1 / 2`, and `levelL1Norm k f ≤ t ^ k`
for `1 ≤ k ≤ n`, then `coinAdvantage ε f ≤ 2 * t * |ε|`. -/
theorem coinAdvantage_le_two_mul_of_levelL1Norm_le_pow {t ε : ℝ} (ht : 0 ≤ t)
    (hεt : |ε| * t ≤ 1 / 2) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ k ∈ Icc 1 n, levelL1Norm k f ≤ t ^ k) :
    coinAdvantage ε f ≤ 2 * t * |ε| := by
  have hlt : |ε| * t < 1 := by linarith
  have h1u : 0 < 1 - |ε| * t := by linarith
  refine (coinAdvantage_le_div_of_levelL1Norm_le_pow ht hlt hf).trans ?_
  rw [div_le_iff₀ h1u]
  have hu0 : 0 ≤ |ε| * t := mul_nonneg (abs_nonneg ε) ht
  nlinarith

/-- Member folklore coin bound for `ℱ` satisfying `HasFourierGrowth ℱ t`. -/
theorem coinAdvantage_le_two_mul_of_hasFourierGrowth {ℱ : Set ((Fin n → Bool) → ℝ)} {t ε : ℝ}
    (hℱ : HasFourierGrowth ℱ t) (ht : 0 ≤ t) (hεt : |ε| * t ≤ 1 / 2) {f : (Fin n → Bool) → ℝ}
    (hf : f ∈ ℱ) : coinAdvantage ε f ≤ 2 * t * |ε| :=
  coinAdvantage_le_two_mul_of_levelL1Norm_le_pow ht hεt fun k _ ↦ hℱ k f hf

/-- Class folklore coin theorem: if `HasFourierGrowth ℱ t` (`t ≥ 0`), then for `|ε| * t ≤ 1 / 2`,
`classCoinAdvantage ε ℱ ≤ 2 * t * |ε|`. -/
theorem classCoinAdvantage_le_two_mul_of_hasFourierGrowth {ℱ : Set ((Fin n → Bool) → ℝ)} {t ε : ℝ}
    (hℱ : HasFourierGrowth ℱ t) (ht : 0 ≤ t) (hεt : |ε| * t ≤ 1 / 2) :
    classCoinAdvantage ε ℱ ≤ 2 * t * |ε| := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · rw [classCoinAdvantage_empty]
    positivity
  · exact classCoinAdvantage_le hne fun _ hf ↦
      coinAdvantage_le_two_mul_of_hasFourierGrowth hℱ ht hεt hf

end FolkloreFourierGrowth

/-! ### Low-Bias Expansion, Derivative, and Effective Convergence Rates -/

section LowBiasConvergence

variable {n : ℕ}

/-- Exact polynomial remainder after subtracting the linear level-`1` Fourier term. -/
theorem biasedExpect_sub_expect_sub_mul_sum_singleton (ε : ℝ) (f : (Fin n → Bool) → ℝ) :
    biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i} =
      ∑ k ∈ Icc 2 n, ε ^ k * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S := by
  rw [biasedExpect_sub_expect_eq_sum_Icc, Fintype.card_fin,
    sum_singleton_eq_sum_filter_card_one' (fun S ↦ fourierCoeff f S)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h10 : Icc 1 0 = ∅ := rfl
    have h20 : Icc 2 0 = ∅ := rfl
    have hc1 : (univ : Finset (Finset (Fin 0))).filter (fun S ↦ #S = 1) = ∅ := by
      ext S
      simp [card_eq_zero.mpr (Subsingleton.elim S ∅)]
    rw [h10, h20, hc1]
    simp
  · have hsplit : Icc 1 n = insert 1 (Icc 2 n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp), pow_one, add_sub_cancel_left]

/-- **Proposition 2.1 (limit)**:
`lim_{ε → 0} (biasedExpect ε f - 𝔼 x, f x) / ε = ∑ i, fourierCoeff f {i}`. -/
theorem tendsto_div_biasedExpect_sub_expect_zero (f : (Fin n → Bool) → ℝ) :
    Filter.Tendsto (fun ε ↦ (biasedExpect ε f - 𝔼 x, f x) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds (∑ i : Fin n, fourierCoeff f {i})) := by
  let Q : ℝ → ℝ := fun ε ↦ (∑ i : Fin n, fourierCoeff f {i}) +
    ε * ∑ k ∈ Icc 2 n, ε ^ (k - 2) * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S
  have hcont : Continuous Q := by dsimp [Q]; fun_prop
  have hQ0 : Q 0 = ∑ i : Fin n, fourierCoeff f {i} := by simp [Q]
  have htend : Filter.Tendsto Q (nhdsWithin 0 {0}ᶜ) (nhds (∑ i : Fin n, fourierCoeff f {i})) :=
    hQ0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε ↦ ?_))
  have hε0 : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
  have hrem := biasedExpect_sub_expect_sub_mul_sum_singleton ε f
  have hfac : (∑ k ∈ Icc 2 n, ε ^ k * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S) =
      ε * (ε * ∑ k ∈ Icc 2 n,
        ε ^ (k - 2) * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    calc ε ^ k * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S
        = (ε * (ε * ε ^ (k - 2))) * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S := by
          congr 1
          rw [← mul_assoc, ← sq, ← pow_add, show 2 + (k - 2) = k by omega]
      _ = ε * (ε * (ε ^ (k - 2) * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S)) := by ring
  dsimp [Q]
  rw [eq_div_iff hε0]
  linarith

/-- Exact derivative of `ε ↦ biasedExpect ε f` at `ε = 0`. -/
theorem hasDerivAt_biasedExpect_zero (f : (Fin n → Bool) → ℝ) :
    HasDerivAt (fun ε ↦ biasedExpect ε f) (∑ i : Fin n, fourierCoeff f {i}) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (tendsto_div_biasedExpect_sub_expect_zero f).congr fun ε ↦ ?_
  simp [slope_def_field]

private lemma one_add_pow_sub_le_sq :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → (m : ℝ) * x ≤ 1 →
      (1 + x) ^ m - (1 + (m : ℝ) * x) ≤ ((m : ℝ) * x) ^ 2
  | 0, _, _, _ => by simp
  | m + 1, x, hx0, hmx => by
    have hm_le : (m : ℝ) * x ≤ 1 := by
      push_cast at hmx
      nlinarith
    have ih := one_add_pow_sub_le_sq m hx0 hm_le
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + x) ^ (m + 1) ≤ (1 + (m : ℝ) * x + ((m : ℝ) * x) ^ 2) * (1 + x) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by linarith) h1x
    have hcubic : ((m : ℝ) * x) * ((m : ℝ) * x ^ 2) ≤ 1 * ((m : ℝ) * x ^ 2) :=
      mul_le_mul_of_nonneg_right hm_le (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x))
    push_cast
    nlinarith [sq_nonneg x]

private lemma sum_Icc_two_choose_mul_pow (m : ℕ) (x : ℝ) :
    (∑ k ∈ Icc 2 m, (m.choose k : ℝ) * x ^ k) = (1 + x) ^ m - (1 + (m : ℝ) * x) := by
  rcases m with _ | _ | m
  · simp
  · simp
  · have hbinom := add_pow x 1 (m + 2)
    have hsimp : (∑ k ∈ range (m + 2 + 1), x ^ k * 1 ^ (m + 2 - k) * ((m + 2).choose k : ℝ)) =
        1 + ((m + 2 : ℕ) : ℝ) * x + ∑ k ∈ Icc 2 (m + 2), ((m + 2).choose k : ℝ) * x ^ k := by
      have hsplit : range (m + 2 + 1) = insert 0 (insert 1 (Icc 2 (m + 2))) := by
        ext k
        simp only [mem_range, mem_insert, mem_Icc]
        omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one,
        Nat.choose_one_right]
      have htail : (∑ k ∈ Icc 2 (m + 2), x ^ k * ((m + 2).choose k : ℝ)) =
          ∑ k ∈ Icc 2 (m + 2), ((m + 2).choose k : ℝ) * x ^ k :=
        sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [htail]
      ring
    rw [add_comm x 1] at hbinom
    linarith

private lemma sum_Icc_two_levelWeight_eq (f : (Fin n → Bool) → ℝ) :
    (∑ k ∈ Icc 2 n, levelWeight k f) = ∑ S : Finset (Fin n) with 2 ≤ #S, fourierCoeff f S ^ 2 := by
  simp only [levelWeight]
  have hmap : ∀ S ∈ univ.filter (fun S : Finset (Fin n) ↦ 2 ≤ #S), #S ∈ Icc 2 n := fun S hS ↦
    mem_Icc.mpr ⟨(mem_filter.mp hS).2, S.card_le_univ.trans_eq (Fintype.card_fin n)⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun k hk ↦ sum_congr ?_ fun _ _ ↦ rfl
  have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
  ext S
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- Undivided high-level variance bound: whenever `n * ε ^ 2 ≤ 1`,
`|biasedExpect ε f - 𝔼 x, f x - ε * ∑ i, fourierCoeff f {i}|` is at most
`n * ε ^ 2 * √(Var[f] - ∑ i, f̂({i})^2)`.
-/
theorem abs_biasedExpect_sub_expect_sub_mul_le_high_var {ε : ℝ}
    (hε : (n : ℝ) * ε ^ 2 ≤ 1) (f : (Fin n → Bool) → ℝ) :
    |biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}| ≤
      (n : ℝ) * ε ^ 2 *
        Real.sqrt ((𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2) := by
  rw [biasedExpect_sub_expect_sub_mul_sum_singleton]
  have h1 : |∑ k ∈ Icc 2 n, ε ^ k * ∑ S : Finset (Fin n) with #S = k, fourierCoeff f S| ≤
      ∑ k ∈ Icc 2 n, (|ε| ^ k * Real.sqrt (n.choose k)) * Real.sqrt (levelWeight k f) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg ε) k)
    have h := levelL1Norm_le_sqrt_choose_mul_sqrt_levelWeight k f
    rw [Fintype.card_fin] at h
    exact (abs_sum_fourierCoeff_le_levelL1Norm k f).trans h
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Icc 2 n)
    (fun k ↦ |ε| ^ k * Real.sqrt (n.choose k)) (fun k ↦ Real.sqrt (levelWeight k f))
  have ha : (∑ k ∈ Icc 2 n, (|ε| ^ k * Real.sqrt (n.choose k)) ^ 2) =
      (1 + ε ^ 2) ^ n - (1 + (n : ℝ) * ε ^ 2) := by
    rw [← sum_Icc_two_choose_mul_pow n (ε ^ 2)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2, pow_mul, sq_abs,
      mul_comm]
  have hb : (∑ k ∈ Icc 2 n, Real.sqrt (levelWeight k f) ^ 2) =
      (𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2 := by
    have hsq : ∀ k ∈ Icc 2 n, Real.sqrt (levelWeight k f) ^ 2 = levelWeight k f :=
      fun k _ ↦ Real.sq_sqrt (levelWeight_nonneg k f)
    rw [sum_congr rfl hsq, sum_Icc_two_levelWeight_eq, expect_sub_expect_sq_sub_sum_singleton_sq]
  have hsqrt_a : Real.sqrt ((1 + ε ^ 2) ^ n - (1 + (n : ℝ) * ε ^ 2)) ≤ (n : ℝ) * ε ^ 2 :=
    (Real.sqrt_le_sqrt (one_add_pow_sub_le_sq n (sq_nonneg ε) hε)).trans_eq
      (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ε)))
  rw [ha, hb] at hcs
  exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hsqrt_a (Real.sqrt_nonneg _)))

private lemma nat_mul_sq_le_one_of_abs_le_inv_sqrt (hn : 1 ≤ n) {ε : ℝ}
    (hε : |ε| ≤ 1 / Real.sqrt n) : (n : ℝ) * ε ^ 2 ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hmul : |ε| * Real.sqrt n ≤ 1 := (le_div_iff₀ hsqrt_pos).mp hε
  have hsq : (|ε| * Real.sqrt n) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg ε) hsqrt_pos.le) hmul 2
  rw [mul_pow, sq_abs, Real.sq_sqrt hn_pos.le, one_pow, mul_comm] at hsq
  exact hsq

/-- **Proposition 2.1 (degree-`≥ 2` variance bound)**: for `ε ≠ 0` with `n * ε ^ 2 ≤ 1`,
`|(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i, f̂({i})| ≤ |ε| * n * √(Var[f] - ∑ i, f̂({i})^2)`. -/
theorem abs_div_biasedExpect_sub_sum_singleton_le_high_var {ε : ℝ} (hε0 : ε ≠ 0)
    (hε : (n : ℝ) * ε ^ 2 ≤ 1) (f : (Fin n → Bool) → ℝ) :
    |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}| ≤
      |ε| * (n : ℝ) *
        Real.sqrt ((𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2) := by
  have habs_pos : 0 < |ε| := abs_pos.mpr hε0
  have hdiv : (biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i} =
      (biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}) / ε := by
    field_simp [hε0]
  rw [hdiv, abs_div, div_le_iff₀ habs_pos]
  calc |biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}|
      ≤ (n : ℝ) * ε ^ 2 *
          Real.sqrt ((𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2) :=
        abs_biasedExpect_sub_expect_sub_mul_le_high_var hε f
    _ = |ε| * (n : ℝ) *
          Real.sqrt ((𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2) * |ε| := by
        rw [show ε ^ 2 = |ε| * |ε| by rw [← sq_abs, sq]]
        ring

/-- Effective variance bound on the low-bias difference quotient (unrestricted-`n` form). -/
theorem abs_div_biasedExpect_sub_sum_singleton_le_var_of_sq_le {ε : ℝ} (hε0 : ε ≠ 0)
    (hε : (n : ℝ) * ε ^ 2 ≤ 1) (f : (Fin n → Bool) → ℝ) :
    |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}| ≤
      |ε| * (n : ℝ) * Real.sqrt (𝔼 x, (f x - 𝔼 y, f y) ^ 2) := by
  refine (abs_div_biasedExpect_sub_sum_singleton_le_high_var hε0 hε f).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have hsum0 : 0 ≤ ∑ i : Fin n, fourierCoeff f {i} ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **Proposition 2.1 (variance bound)**: for `n ≥ 1` and `0 < |ε| ≤ 1 / √n`,
`|(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i, f̂({i})| ≤ |ε| * n * √Var[f]`. -/
theorem abs_div_biasedExpect_sub_sum_singleton_le_var (hn : 1 ≤ n) {ε : ℝ} (hε0 : ε ≠ 0)
    (hε : |ε| ≤ 1 / Real.sqrt n) (f : (Fin n → Bool) → ℝ) :
    |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}| ≤
      |ε| * (n : ℝ) * Real.sqrt (𝔼 x, (f x - 𝔼 y, f y) ^ 2) :=
  abs_div_biasedExpect_sub_sum_singleton_le_var_of_sq_le hε0
    (nat_mul_sq_le_one_of_abs_le_inv_sqrt hn hε) f

/-- Bounded-output difference-quotient error bound (unrestricted-`n` form). -/
theorem abs_div_biasedExpect_sub_sum_singleton_le_of_sq_le {ε : ℝ} (hε0 : ε ≠ 0)
    (hε : (n : ℝ) * ε ^ 2 ≤ 1) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}| ≤ |ε| * (n : ℝ) := by
  have hvar : Real.sqrt (𝔼 x, (f x - 𝔼 y, f y) ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (expect_sub_expect_sq_le_one_of_abs_le_one hf)).trans_eq Real.sqrt_one
  calc |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}|
      ≤ |ε| * (n : ℝ) * Real.sqrt (𝔼 x, (f x - 𝔼 y, f y) ^ 2) :=
        abs_div_biasedExpect_sub_sum_singleton_le_var_of_sq_le hε0 hε f
    _ ≤ |ε| * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = |ε| * (n : ℝ) := mul_one _

/-- **Proposition 2.1 (`[-1, 1]`-bounded specialization)**: for `n ≥ 1`, `|f x| ≤ 1` everywhere,
and `0 < |ε| ≤ 1 / √n`,
`|(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i, f̂({i})| ≤ |ε| * n`. -/
theorem abs_div_biasedExpect_sub_sum_singleton_le (hn : 1 ≤ n) {ε : ℝ} (hε0 : ε ≠ 0)
    (hε : |ε| ≤ 1 / Real.sqrt n) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}| ≤ |ε| * (n : ℝ) :=
  abs_div_biasedExpect_sub_sum_singleton_le_of_sq_le hε0
    (nat_mul_sq_le_one_of_abs_le_inv_sqrt hn hε) hf

/-- **Proposition 2.1 (maximum-level-`L₂` bound)**: if `n ≥ 1`, `0 < |ε| ≤ 1 / (2 * √n)`, `0 ≤ M`,
and `levelWeight k f ≤ M ^ 2` for all `2 ≤ k ≤ n`, then
`|(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i, f̂({i})| ≤ 2 * |ε| * n * M`. -/
theorem abs_div_biasedExpect_sub_sum_singleton_le_max_levelL2 (hn : 1 ≤ n) {ε M : ℝ}
    (hε0 : ε ≠ 0) (hε : |ε| ≤ 1 / (2 * Real.sqrt n)) (hM0 : 0 ≤ M) {f : (Fin n → Bool) → ℝ}
    (hM : ∀ k ∈ Icc 2 n, levelWeight k f ≤ M ^ 2) :
    |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}| ≤
      2 * |ε| * (n : ℝ) * M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have habs_pos : 0 < |ε| := abs_pos.mpr hε0
  set u : ℝ := |ε| * Real.sqrt n
  have hu0 : 0 ≤ u := mul_nonneg habs_pos.le hsqrt_pos.le
  have hu_half : u ≤ 1 / 2 := by
    have h1 : |ε| * (2 * Real.sqrt n) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε
    dsimp [u]
    linarith
  have hchoose : ∀ k : ℕ, Real.sqrt (n.choose k) ≤ (Real.sqrt n) ^ k := fun k ↦ by
    have hnat : n.choose k ≤ n ^ k := by
      calc n.choose k ≤ n.choose k * k.factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
        _ = n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ ≤ n ^ k := Nat.descFactorial_le_pow n k
    have hcast : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hnat
    have hsqrt_pow : Real.sqrt ((n : ℝ) ^ k) = (Real.sqrt n) ^ k :=
      (Real.sqrt_eq_iff_eq_sq (pow_nonneg hn_pos.le k) (pow_nonneg hsqrt_pos.le k)).mpr
        (by rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hn_pos.le])
    exact (Real.sqrt_le_sqrt hcast).trans_eq hsqrt_pow
  have hsum_rem : |biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}| ≤
      M * ∑ k ∈ Icc 2 n, u ^ k := by
    rw [biasedExpect_sub_expect_sub_mul_sum_singleton, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul, abs_pow]
    have hsqrtM : Real.sqrt (levelWeight k f) ≤ M :=
      (Real.sqrt_le_sqrt (hM k hk)).trans_eq (Real.sqrt_sq hM0)
    have hterm : |∑ S : Finset (Fin n) with #S = k, fourierCoeff f S| ≤ (Real.sqrt n) ^ k * M := by
      calc |∑ S : Finset (Fin n) with #S = k, fourierCoeff f S|
          ≤ levelL1Norm k f := abs_sum_le_sum_abs _ _
        _ ≤ Real.sqrt (n.choose k) * Real.sqrt (levelWeight k f) := by
            simpa [Fintype.card_fin] using levelL1Norm_le_sqrt_choose_mul_sqrt_levelWeight k f
        _ ≤ (Real.sqrt n) ^ k * M :=
            mul_le_mul (hchoose k) hsqrtM (Real.sqrt_nonneg _) (pow_nonneg hsqrt_pos.le k)
    calc |ε| ^ k * |∑ S : Finset (Fin n) with #S = k, fourierCoeff f S|
        ≤ |ε| ^ k * ((Real.sqrt n) ^ k * M) :=
          mul_le_mul_of_nonneg_left hterm (pow_nonneg habs_pos.le k)
      _ = M * u ^ k := by dsimp [u]; rw [mul_pow]; ring
  have hgeom : ∑ k ∈ Icc 2 n, u ^ k ≤ 2 * u ^ 2 := by
    by_cases hn2 : 2 ≤ n
    · have hreindex : (∑ k ∈ Icc 2 n, u ^ k) = u ^ 2 * ∑ j ∈ range (n - 1), u ^ j := by
        rw [mul_sum]
        refine sum_nbij' (fun k ↦ k - 2) (fun j ↦ j + 2)
          (fun k hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
          (fun j hj ↦ mem_Icc.mpr (by have := mem_range.mp hj; omega))
          (fun k hk ↦ by have := mem_Icc.mp hk; omega)
          (fun _ _ ↦ by omega)
          (fun k hk ↦ ?_)
        have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      have htail : ∑ j ∈ range (n - 1), u ^ j ≤ 2 := by
        have hmul := one_sub_mul_sum_range_pow u (n - 1)
        have hun : 0 ≤ u ^ (n - 1) := pow_nonneg hu0 (n - 1)
        have hnonneg : 0 ≤ ∑ j ∈ range (n - 1), u ^ j := sum_nonneg fun _ _ ↦ pow_nonneg hu0 _
        nlinarith
      rw [hreindex]
      nlinarith [sq_nonneg u]
    · have hempty : Icc 2 n = ∅ := by
        ext k
        simp only [mem_Icc, notMem_empty, iff_false]
        omega
      rw [hempty, sum_empty]
      positivity
  have hdiv : (biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i} =
      (biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}) / ε := by
    field_simp [hε0]
  rw [hdiv, abs_div, div_le_iff₀ habs_pos]
  have hu_sq : u ^ 2 = ε ^ 2 * (n : ℝ) := by
    dsimp [u]
    rw [mul_pow, sq_abs, Real.sq_sqrt hn_pos.le]
  have hsq_abs : ε ^ 2 = |ε| * |ε| := by rw [← sq_abs, sq]
  calc |biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}|
      ≤ M * ∑ k ∈ Icc 2 n, u ^ k := hsum_rem
    _ ≤ M * (2 * u ^ 2) := mul_le_mul_of_nonneg_left hgeom hM0
    _ = 2 * |ε| * (n : ℝ) * M * |ε| := by rw [hu_sq, hsq_abs]; ring

end LowBiasConvergence

/-! ### Level-1 Fourier Bounds from Coin Bounds -/

section CoinToLevelOne

variable {n : ℕ}

private lemma inv_nat_mem_low_bias_set (hn : 1 ≤ n) :
    (1 / (n : ℝ)) ∈ {ε : ℝ | ε ≠ 0 ∧ |ε| ≤ 1 / Real.sqrt n} := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  refine ⟨one_div_ne_zero hn_pos.ne', ?_⟩
  rw [abs_of_pos (one_div_pos.mpr hn_pos)]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) ?_
  calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n := Real.sqrt_sq hn_pos.le

/-- Pointwise level-`1` Fourier `ℓ₁` bound for `f : (Fin n → Bool) → [-1, 1]` with nonnegative
singleton Fourier coefficients. -/
theorem levelOneNorm_le_abs_div_add_of_fourierCoeff_nonneg (hn : 1 ≤ n) {ε : ℝ} (hε0 : ε ≠ 0)
    (hε : |ε| ≤ 1 / Real.sqrt n) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hnonneg : ∀ i : Fin n, 0 ≤ fourierCoeff f {i}) :
    levelL1Norm 1 f ≤ |(biasedExpect ε f - 𝔼 x, f x) / ε| + |ε| * (n : ℝ) := by
  have hsum : levelL1Norm 1 f = ∑ i : Fin n, fourierCoeff f {i} := by
    rw [levelOneNorm_eq_sum_singleton]
    exact sum_congr rfl fun i _ ↦ abs_of_nonneg (hnonneg i)
  have herr := abs_div_biasedExpect_sub_sum_singleton_le hn hε0 hε hf
  rw [hsum]
  have htri : ∑ i : Fin n, fourierCoeff f {i} ≤
      |(biasedExpect ε f - 𝔼 x, f x) / ε| +
        |(biasedExpect ε f - 𝔼 x, f x) / ε - ∑ i : Fin n, fourierCoeff f {i}| := by
    linarith [(abs_le.mp (le_rfl : |(biasedExpect ε f - 𝔼 x, f x) / ε -
      ∑ i : Fin n, fourierCoeff f {i}| ≤ _)).1,
      le_abs_self ((biasedExpect ε f - 𝔼 x, f x) / ε)]
  linarith

/-- **Corollary 2.2**: infimum level-`1` Fourier `ℓ₁` upper bound for
`f : (Fin n → Bool) → [-1, 1]` with nonnegative singleton Fourier coefficients. -/
theorem levelOneNorm_le_sInf_of_fourierCoeff_nonneg (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hnonneg : ∀ i : Fin n, 0 ≤ fourierCoeff f {i}) :
    levelL1Norm 1 f ≤
      sInf ((fun ε ↦ |(biasedExpect ε f - 𝔼 x, f x) / ε| + |ε| * (n : ℝ)) ''
        {ε : ℝ | ε ≠ 0 ∧ |ε| ≤ 1 / Real.sqrt n}) := by
  refine le_csInf ⟨_, ⟨1 / (n : ℝ), inv_nat_mem_low_bias_set hn, rfl⟩⟩ ?_
  rintro _ ⟨ε, ⟨hε0, hε⟩, rfl⟩
  exact levelOneNorm_le_abs_div_add_of_fourierCoeff_nonneg hn hε0 hε hf hnonneg

/-- **Corollary 2.2 (monotone total influence specialization)**: for a sign-monotone `±1`-valued
function `f`, `totalInfluence f = levelL1Norm 1 f` is bounded by the low-bias infimum. -/
theorem totalInfluence_le_sInf_of_isSignMonotone (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hmono : IsSignMonotone f) (hsign : ∀ x, f x = 1 ∨ f x = -1) :
    totalInfluence f ≤
      sInf ((fun ε ↦ |(biasedExpect ε f - 𝔼 x, f x) / ε| + |ε| * (n : ℝ)) ''
        {ε : ℝ | ε ≠ 0 ∧ |ε| ≤ 1 / Real.sqrt n}) := by
  have habs : ∀ x, |f x| ≤ 1 := fun x ↦ by rcases hsign x with hx | hx <;> simp [hx]
  rw [totalInfluence_eq_levelOneNorm_of_isSignMonotone hmono hsign]
  exact levelOneNorm_le_sInf_of_fourierCoeff_nonneg hn habs
    (fourierCoeff_singleton_nonneg_of_isSignMonotone hmono)

/-- Every class of sign-monotone functions satisfies singleton sign-alignment. -/
theorem exists_fourierCoeff_singleton_eq_abs_of_isSignMonotone {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hmono : ∀ f ∈ ℱ, IsSignMonotone f) :
    ∀ f ∈ ℱ, ∃ g ∈ ℱ, ∀ i : Fin n, fourierCoeff g {i} = |fourierCoeff f {i}| :=
  fun f hf ↦ ⟨f, hf, fun i ↦
    (abs_of_nonneg (fourierCoeff_singleton_nonneg_of_isSignMonotone (hmono f hf) i)).symm⟩

/-- Every class closed under input XOR translation `x ↦ f (x + σ)` satisfies singleton
sign-alignment. -/
theorem exists_fourierCoeff_singleton_eq_abs_of_comp_add_closed {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hneg : ∀ σ : Fin n → Bool, ∀ f ∈ ℱ, (fun x ↦ f (x + σ)) ∈ ℱ) :
    ∀ f ∈ ℱ, ∃ g ∈ ℱ, ∀ i : Fin n, fourierCoeff g {i} = |fourierCoeff f {i}| := by
  intro f hf
  obtain ⟨σ, hσ⟩ := exists_add_fourierCoeff_singleton_eq_abs f
  exact ⟨fun x ↦ f (x + σ), hneg σ f hf, hσ⟩

/-- Member level-`1` Fourier `ℓ₁` bound from a coin bound at a single nonzero bias `|ε| ≤ 1 / √n`.
-/
theorem levelOneNorm_le_of_coinAdvantage_le_at (hn : 1 ≤ n) {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ 1)
    (halign : ∀ f ∈ ℱ, ∃ g ∈ ℱ, ∀ i : Fin n, fourierCoeff g {i} = |fourierCoeff f {i}|)
    {ε B : ℝ} (hε0 : ε ≠ 0) (hε : |ε| ≤ 1 / Real.sqrt n)
    (hcoin : ∀ f ∈ ℱ, coinAdvantage ε f ≤ B) {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) :
    levelL1Norm 1 f ≤ |B / ε| + |ε| * (n : ℝ) := by
  obtain ⟨g, hg, hgf⟩ := halign f hf
  have heq : levelL1Norm 1 f = levelL1Norm 1 g := by
    rw [levelOneNorm_eq_sum_singleton, levelOneNorm_eq_sum_singleton]
    exact sum_congr rfl fun i _ ↦ by rw [hgf i, abs_abs]
  have hnonneg : ∀ i : Fin n, 0 ≤ fourierCoeff g {i} := fun i ↦ by
    rw [hgf i]
    exact abs_nonneg _
  have hB0 : 0 ≤ B := (coinAdvantage_nonneg ε g).trans (hcoin g hg)
  have hquot : |(biasedExpect ε g - 𝔼 x, g x) / ε| ≤ |B / ε| := by
    rw [abs_div, abs_div, ← coinAdvantage, abs_of_nonneg hB0]
    exact div_le_div_of_nonneg_right (hcoin g hg) (abs_nonneg ε)
  rw [heq]
  exact (levelOneNorm_le_abs_div_add_of_fourierCoeff_nonneg hn hε0 hε (hbdd g hg) hnonneg).trans
    (by linarith)

/-- Class level-`1` Fourier `ℓ₁` bound from a coin bound at a single nonzero bias `|ε| ≤ 1 / √n`. -/
theorem classLevelOneNorm_le_of_coinAdvantage_le_at (hn : 1 ≤ n) {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ 1)
    (halign : ∀ f ∈ ℱ, ∃ g ∈ ℱ, ∀ i : Fin n, fourierCoeff g {i} = |fourierCoeff f {i}|)
    {ε B : ℝ} (hε0 : ε ≠ 0) (hε : |ε| ≤ 1 / Real.sqrt n)
    (hcoin : ∀ f ∈ ℱ, coinAdvantage ε f ≤ B) :
    classLevelL1Norm 1 ℱ ≤ |B / ε| + |ε| * (n : ℝ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · rw [classLevelL1Norm_empty]
    positivity
  · exact classLevelL1Norm_le hne fun _ hf ↦
      levelOneNorm_le_of_coinAdvantage_le_at hn hbdd halign hε0 hε hcoin hf

/-- **Corollary 2.3**: class level-`1` Fourier `ℓ₁` bound from a low-bias
coin bound `β(ε)`. -/
theorem classLevelOneNorm_le_sInf_of_coin_bound (hn : 1 ≤ n) {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ 1)
    (halign : ∀ f ∈ ℱ, ∃ g ∈ ℱ, ∀ i : Fin n, fourierCoeff g {i} = |fourierCoeff f {i}|)
    {β : ℝ → ℝ} (hcoin : ∀ f ∈ ℱ, ∀ ε : ℝ, |ε| ≤ 1 / Real.sqrt n → coinAdvantage ε f ≤ β ε) :
    classLevelL1Norm 1 ℱ ≤
      sInf ((fun ε ↦ |β ε / ε| + |ε| * (n : ℝ)) ''
        {ε : ℝ | ε ≠ 0 ∧ |ε| ≤ 1 / Real.sqrt n}) := by
  refine le_csInf ⟨_, ⟨1 / (n : ℝ), inv_nat_mem_low_bias_set hn, rfl⟩⟩ ?_
  rintro _ ⟨ε, ⟨hε0, hε⟩, rfl⟩
  exact classLevelOneNorm_le_of_coinAdvantage_le_at hn hbdd halign hε0 hε fun f hf ↦ hcoin f hf ε hε

/-- Every sign-monotone `±1`-valued member `f ∈ ℱ` of a sign-aligned coin-bounded class has
`totalInfluence f` bounded by the class low-bias infimum. -/
theorem totalInfluence_le_sInf_of_mem_coin_class (hn : 1 ≤ n) {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ 1)
    (halign : ∀ f ∈ ℱ, ∃ g ∈ ℱ, ∀ i : Fin n, fourierCoeff g {i} = |fourierCoeff f {i}|)
    {β : ℝ → ℝ} (hcoin : ∀ f ∈ ℱ, ∀ ε : ℝ, |ε| ≤ 1 / Real.sqrt n → coinAdvantage ε f ≤ β ε)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) (hmono : IsSignMonotone f)
    (hsign : ∀ x, f x = 1 ∨ f x = -1) :
    totalInfluence f ≤
      sInf ((fun ε ↦ |β ε / ε| + |ε| * (n : ℝ)) ''
        {ε : ℝ | ε ≠ 0 ∧ |ε| ≤ 1 / Real.sqrt n}) := by
  rw [totalInfluence_eq_levelOneNorm_of_isSignMonotone hmono hsign]
  exact (levelL1Norm_le_classLevelL1Norm (bddAbove_levelL1Norm_image_of_abs_le hbdd 1) hf).trans
    (classLevelOneNorm_le_sInf_of_coin_bound hn hbdd halign hcoin)

/-- Specialization of Corollary 2.3 at bias `ε = 1 / n`. -/
theorem classLevelOneNorm_le_mul_add_one_of_coin_inv_nat (hn : 1 ≤ n)
    {ℱ : Set ((Fin n → Bool) → ℝ)} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ 1)
    (halign : ∀ f ∈ ℱ, ∃ g ∈ ℱ, ∀ i : Fin n, fourierCoeff g {i} = |fourierCoeff f {i}|)
    {B : ℝ} (hcoin : ∀ f ∈ ℱ, coinAdvantage (1 / (n : ℝ)) f ≤ B) :
    classLevelL1Norm 1 ℱ ≤ (n : ℝ) * |B| + 1 := by
  obtain ⟨hne0, hle⟩ := inv_nat_mem_low_bias_set hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := classLevelOneNorm_le_of_coinAdvantage_le_at hn hbdd halign hne0 hle hcoin
  have hrhs : |B / (1 / (n : ℝ))| + |1 / (n : ℝ)| * (n : ℝ) = (n : ℝ) * |B| + 1 := by
    have hdivB : B / (1 / (n : ℝ)) = B * (n : ℝ) := by field_simp [hn_pos.ne']
    rw [hdivB, abs_mul, abs_of_pos hn_pos, abs_of_pos (one_div_pos.mpr hn_pos),
      one_div_mul_cancel hn_pos.ne', mul_comm |B|]
  exact h1.trans_eq hrhs

end CoinToLevelOne

/-! ### Converse Small-Bias Coin Theorems and Sub-Threshold Improvement -/

section LevelOneToCoin

variable {n : ℕ}

/-- Small-bias coin bound from bounded singleton Fourier sum (unrestricted-`n` form). -/
theorem coinAdvantage_le_of_abs_sum_singleton_le_of_sq_le {ε t : ℝ} (hε : (n : ℝ) * ε ^ 2 ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (ht : |∑ i : Fin n, fourierCoeff f {i}| ≤ t) :
    coinAdvantage ε f ≤ |ε| * (t + |ε| * (n : ℝ)) := by
  rw [coinAdvantage]
  have herr : |biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}| ≤
      (n : ℝ) * ε ^ 2 := by
    have hvar :
        Real.sqrt ((𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2) ≤ 1 := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
      have hsum0 : 0 ≤ ∑ i : Fin n, fourierCoeff f {i} ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [expect_sub_expect_sq_le_one_of_abs_le_one hf]
    calc |biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}|
        ≤ (n : ℝ) * ε ^ 2 *
            Real.sqrt ((𝔼 x, (f x - 𝔼 y, f y) ^ 2) - ∑ i : Fin n, fourierCoeff f {i} ^ 2) :=
          abs_biasedExpect_sub_expect_sub_mul_le_high_var hε f
      _ ≤ (n : ℝ) * ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = (n : ℝ) * ε ^ 2 := mul_one _
  have hlin : |ε * ∑ i : Fin n, fourierCoeff f {i}| ≤ |ε| * t := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg ε)
  have htri : |biasedExpect ε f - 𝔼 x, f x| ≤
      |biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i}| +
        |ε * ∑ i : Fin n, fourierCoeff f {i}| := by
    simpa using abs_add_le
      (biasedExpect ε f - (𝔼 x, f x) - ε * ∑ i : Fin n, fourierCoeff f {i})
      (ε * ∑ i : Fin n, fourierCoeff f {i})
  have hsq : ε ^ 2 = |ε| * |ε| := by rw [← sq_abs, sq]
  linarith [htri, herr, hlin, show (n : ℝ) * ε ^ 2 + |ε| * t = |ε| * (t + |ε| * (n : ℝ)) by
    rw [hsq]; ring]

/-- **Corollary 2.6**: small-bias coin bound from
`|∑ i, fourierCoeff f {i}| ≤ t` for `n ≥ 1` and `|ε| ≤ 1 / √n`. -/
theorem coinAdvantage_le_of_abs_sum_singleton_le (hn : 1 ≤ n) {ε t : ℝ}
    (hε : |ε| ≤ 1 / Real.sqrt n) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (ht : |∑ i : Fin n, fourierCoeff f {i}| ≤ t) :
    coinAdvantage ε f ≤ |ε| * (t + |ε| * (n : ℝ)) :=
  coinAdvantage_le_of_abs_sum_singleton_le_of_sq_le
    (nat_mul_sq_le_one_of_abs_le_inv_sqrt hn hε) hf ht

/-- Small-bias coin bound from `levelL1Norm 1 f ≤ t` for `n ≥ 1` and `|ε| ≤ 1 / √n`. -/
theorem coinAdvantage_le_of_levelOneNorm_le (hn : 1 ≤ n) {ε t : ℝ}
    (hε : |ε| ≤ 1 / Real.sqrt n) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (ht : levelL1Norm 1 f ≤ t) :
    coinAdvantage ε f ≤ |ε| * (t + |ε| * (n : ℝ)) := by
  refine coinAdvantage_le_of_abs_sum_singleton_le hn hε hf ?_
  exact (abs_sum_le_sum_abs _ _).trans ((levelOneNorm_eq_sum_singleton f).symm.trans_le ht)

/-- Linear `2 t |ε|` coin bound in the very-low-bias regime `|ε| ≤ t / n`. -/
theorem coinAdvantage_le_two_mul_of_abs_sum_singleton_le (hn : 1 ≤ n) {ε t : ℝ}
    (hε1 : |ε| ≤ 1) (hεt : |ε| ≤ t / (n : ℝ)) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (ht : |∑ i : Fin n, fourierCoeff f {i}| ≤ t) :
    coinAdvantage ε f ≤ 2 * t * |ε| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hεn : |ε| * (n : ℝ) ≤ t := (le_div_iff₀ hn_pos).mp hεt
  by_cases hsq : (n : ℝ) * ε ^ 2 ≤ 1
  · calc coinAdvantage ε f ≤ |ε| * (t + |ε| * (n : ℝ)) :=
          coinAdvantage_le_of_abs_sum_singleton_le_of_sq_le hsq hf ht
      _ ≤ |ε| * (t + t) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
      _ = 2 * t * |ε| := by ring
  · push Not at hsq
    have hmul : (n : ℝ) * ε ^ 2 ≤ t * |ε| := by
      have hsq_abs : ε ^ 2 = |ε| * |ε| := by rw [← sq_abs, sq]
      calc (n : ℝ) * ε ^ 2 = |ε| * (|ε| * (n : ℝ)) := by rw [hsq_abs]; ring
        _ ≤ |ε| * t := mul_le_mul_of_nonneg_left hεn (abs_nonneg ε)
        _ = t * |ε| := mul_comm _ _
    have h2 : coinAdvantage ε f ≤ 2 := coinAdvantage_le_two_of_abs_le_one hε1 hf
    linarith

/-- Linear `2 t |ε|` coin bound in the very-low-bias regime `|ε| ≤ t / n` from
`levelL1Norm 1 f ≤ t`. -/
theorem coinAdvantage_le_two_mul_of_levelOneNorm_le (hn : 1 ≤ n) {ε t : ℝ}
    (hε1 : |ε| ≤ 1) (hεt : |ε| ≤ t / (n : ℝ)) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (ht : levelL1Norm 1 f ≤ t) :
    coinAdvantage ε f ≤ 2 * t * |ε| := by
  refine coinAdvantage_le_two_mul_of_abs_sum_singleton_le hn hε1 hεt hf ?_
  exact (abs_sum_le_sum_abs _ _).trans ((levelOneNorm_eq_sum_singleton f).symm.trans_le ht)

/-- **Corollary 2.5**: sub-threshold coin improvement below a
bias threshold `ε₀ ≤ 1 / √n`. -/
theorem coinAdvantage_le_of_lt_threshold (hn : 1 ≤ n) {B ε₀ ε : ℝ}
    (hε₀_le : ε₀ ≤ 1 / Real.sqrt n) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hcoin : ∀ δ : ℝ, ε₀ ≤ |δ| → |δ| ≤ 1 → coinAdvantage δ f ≤ |δ| * B)
    (hε : |ε| < ε₀) :
    coinAdvantage ε f ≤ |ε| * (B + (n : ℝ) * (|ε| + ε₀)) ∧
      |ε| * (B + (n : ℝ) * (|ε| + ε₀)) ≤ |ε| * (B + 2 * (n : ℝ) * ε₀) := by
  have hε₀_pos : 0 < ε₀ := lt_of_le_of_lt (abs_nonneg ε) hε
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hinv_le_one : 1 / Real.sqrt n ≤ 1 :=
    div_le_one_of_le₀ (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hn1)) (Real.sqrt_nonneg n)
  have hε₀_abs : |ε₀| = ε₀ := abs_of_pos hε₀_pos
  have hε₀_one : |ε₀| ≤ 1 := hε₀_abs.trans_le (hε₀_le.trans hinv_le_one)
  have hquot : |(biasedExpect ε₀ f - 𝔼 x, f x) / ε₀| ≤ B := by
    rw [abs_div, hε₀_abs, ← coinAdvantage, div_le_iff₀ hε₀_pos]
    simpa [hε₀_abs, mul_comm] using hcoin ε₀ (by rw [hε₀_abs]) hε₀_one
  have herr := abs_div_biasedExpect_sub_sum_singleton_le hn hε₀_pos.ne'
    (hε₀_abs.trans_le hε₀_le) hf
  have hsum : |∑ i : Fin n, fourierCoeff f {i}| ≤ B + (n : ℝ) * ε₀ := by
    have htri : |∑ i : Fin n, fourierCoeff f {i}| ≤
        |(biasedExpect ε₀ f - 𝔼 x, f x) / ε₀ - ∑ i : Fin n, fourierCoeff f {i}| +
          |(biasedExpect ε₀ f - 𝔼 x, f x) / ε₀| := by
      have heq : (∑ i : Fin n, fourierCoeff f {i}) =
          (biasedExpect ε₀ f - 𝔼 x, f x) / ε₀ -
            ((biasedExpect ε₀ f - 𝔼 x, f x) / ε₀ - ∑ i : Fin n, fourierCoeff f {i}) := by ring
      conv_lhs => rw [heq]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    rw [hε₀_abs] at herr
    linarith
  have hfirst : coinAdvantage ε f ≤ |ε| * (B + (n : ℝ) * (|ε| + ε₀)) := by
    calc coinAdvantage ε f
        ≤ |ε| * ((B + (n : ℝ) * ε₀) + |ε| * (n : ℝ)) :=
          coinAdvantage_le_of_abs_sum_singleton_le hn (hε.le.trans hε₀_le) hf hsum
      _ = |ε| * (B + (n : ℝ) * (|ε| + ε₀)) := by ring
  refine ⟨hfirst, mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul : (n : ℝ) * (|ε| + ε₀) ≤ (n : ℝ) * (2 * ε₀) :=
    mul_le_mul_of_nonneg_left (by linarith [hε.le]) hn0
  linarith

/-- Uniform coin theorem across all biases `|ε| ≤ 1` obtained by extending a coin theorem above
threshold `ε₀ ∈ [0, 1 / √n]` down to zero (Corollary 2.5). -/
theorem coinAdvantage_le_all_biases_of_ge_threshold (hn : 1 ≤ n) {B ε₀ ε : ℝ}
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_le : ε₀ ≤ 1 / Real.sqrt n) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1)
    (hcoin : ∀ δ : ℝ, ε₀ ≤ |δ| → |δ| ≤ 1 → coinAdvantage δ f ≤ |δ| * B)
    (hε1 : |ε| ≤ 1) :
    coinAdvantage ε f ≤ |ε| * (B + 2 * (n : ℝ) * ε₀) := by
  by_cases hlt : |ε| < ε₀
  · exact (coinAdvantage_le_of_lt_threshold hn hε₀_le hf hcoin hlt).1.trans
      (coinAdvantage_le_of_lt_threshold hn hε₀_le hf hcoin hlt).2
  · push Not at hlt
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnonneg : 0 ≤ 2 * (n : ℝ) * ε₀ := mul_nonneg (by linarith) hε₀_nonneg
    calc coinAdvantage ε f ≤ |ε| * B := hcoin ε hlt hε1
      _ ≤ |ε| * (B + 2 * (n : ℝ) * ε₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)

end LevelOneToCoin

/-! ### Concrete Non-Degenerate Benchmark Witness on `Fin 2 → Bool` -/

section BenchmarkWitness

/-- Nonlinear sign-monotone Boolean AND function on `Fin 2 → Bool`: `+1` on `(false, false)` and
`-1` otherwise. -/
def andTwoFun (x : Fin 2 → Bool) : ℝ :=
  if x 0 = false ∧ x 1 = false then 1 else -1

/-- Concrete verification on `andTwoFun` showing that all hypotheses of the low-bias / level-`1`
framework hold on a nonlinear monotone Boolean function and that the `O(|ε|)` remainder rate in the
difference quotient is genuinely nonzero (`ε / 2`). -/
theorem andTwoFun_rate_witness :
    (∀ x : Fin 2 → Bool, andTwoFun x = 1 ∨ andTwoFun x = -1) ∧
      IsSignMonotone andTwoFun ∧
      levelL1Norm 1 andTwoFun = 1 ∧
      totalInfluence andTwoFun = 1 ∧
      ∀ ε : ℝ, ε ≠ 0 →
        (biasedExpect ε andTwoFun - 𝔼 x, andTwoFun x) / ε -
            ∑ i : Fin 2, fourierCoeff andTwoFun {i} = ε / 2 := by
  have hbool : ∀ x : Fin 2 → Bool, andTwoFun x = 1 ∨ andTwoFun x = -1 := fun x ↦ by
    rw [andTwoFun]
    split_ifs <;> simp
  have hwalsh : andTwoFun = fun x ↦
      ((-1 / 2 : ℝ) * chi ℝ (∅ : Finset (Fin 2)) x +
        (1 / 2 : ℝ) * chi ℝ ({0} : Finset (Fin 2)) x) +
        ((1 / 2 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) x +
          (1 / 2 : ℝ) * chi ℝ ({0, 1} : Finset (Fin 2)) x) := by
    funext x
    simp only [chi_empty, chi_singleton, andTwoFun]
    rw [chi_eq_prod_signVal, prod_pair (by decide)]
    cases x 0 <;> cases x 1 <;> norm_num
  have hmono : IsSignMonotone andTwoFun := by
    intro x y hxy
    have h0 := hxy 0
    have h1 := hxy 1
    rw [andTwoFun, andTwoFun]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all
  have hc0 : fourierCoeff andTwoFun {0} = 1 / 2 := by
    rw [hwalsh]
    simp only [fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_chi]
    have hne01 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
    have hne10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    have hne00 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    simp [hne00, hne10, hne01.symm]
  have hc1 : fourierCoeff andTwoFun {1} = 1 / 2 := by
    rw [hwalsh]
    simp only [fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_chi]
    have hne12 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
    have hne01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    have hne00 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    simp [hne00, hne01, hne12.symm]
  have hl1 : levelL1Norm 1 andTwoFun = 1 := by
    rw [levelOneNorm_eq_sum_singleton, Fin.sum_univ_two, hc0, hc1]
    norm_num
  have hti : totalInfluence andTwoFun = 1 := by
    rw [totalInfluence_eq_levelOneNorm_of_isSignMonotone hmono hbool, hl1]
  have hbe : ∀ δ : ℝ, biasedExpect δ andTwoFun = (-1 + 2 * δ + δ ^ 2) / 2 := fun δ ↦ by
    rw [hwalsh, biasedExpect_add, biasedExpect_add, biasedExpect_add]
    simp only [biasedExpect_mul_left, biasedExpect_chi]
    have hcard : #({0, 1} : Finset (Fin 2)) = 2 := by decide
    rw [hcard]
    simp
    ring
  refine ⟨hbool, hmono, hl1, hti, fun ε hε0 ↦ ?_⟩
  have hue : (𝔼 x, andTwoFun x) = -1 / 2 := by
    rw [← biasedExpect_zero, hbe 0]
    ring
  rw [hbe ε, hue, Fin.sum_univ_two, hc0, hc1]
  field_simp [hε0]
  ring

end BenchmarkWitness

end Papers.arxiv_1906_03743
