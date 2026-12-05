module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. G. Blobel, "An Asymptotic Form of
   the Generating Function \prod_{k=1}^\infty (1+x^k/k)", arXiv:1904.07808 (v1, 2019-04-15),
   https://arxiv.org/abs/1904.07808. Original paper copyright (c) 2019 Andreas B. G. Blobel,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_1904_07808.AsymptoticLimit

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Convergence of `r(k)` to `C` and Main Asymptotic Generating Function Theorems

This module establishes the convergence `r(k) → C` as `k → ∞` by realizing
`(1 + x) \exp(-x) \exp(\mathrm{polylogTailSum}(x))` as an absolutely convergent `ℓ¹(ℕ)` power
series evaluating both on `(-1, 1)` to `(1 - x) R(x)` and at `x = 1` to `C`, identifying its
coefficients with the forward differences `r(n) - r(n - 1)`, and telescoping partial sums.

## Main declarations

- `Papers.arxiv_1904_07808.polylogTailTerm`, `Papers.arxiv_1904_07808.polylogTailTerm_def`,
  `Papers.arxiv_1904_07808.polylogTailCoeff`, `Papers.arxiv_1904_07808.polylogTailCoeff_def`,
  `Papers.arxiv_1904_07808.polylogTailCoeff_zero`, `Papers.arxiv_1904_07808.polylogTailSeries`,
  `Papers.arxiv_1904_07808.polylogTailSeries_def` ,
  `Papers.arxiv_1904_07808.coeff_polylogTailSeries` ,
  `Papers.arxiv_1904_07808.polylogTailCoeff_lt_four`: formal power series for `polylogTailSum x` on
  `|x| ≤ 1`.
- `Papers.arxiv_1904_07808.expPolylogTailCoeff`, `Papers.arxiv_1904_07808.expPolylogTailCoeff_def`,
  `Papers.arxiv_1904_07808.expPolylogTailCoeff_zero` ,
  `Papers.arxiv_1904_07808.expPolylogTailSeries` ,
  `Papers.arxiv_1904_07808.expPolylogTailSeries_def` ,
  `Papers.arxiv_1904_07808.coeff_expPolylogTailSeries` ,
  `Papers.arxiv_1904_07808.negExpSeries`, `Papers.arxiv_1904_07808.negExpSeries_def`,
  `Papers.arxiv_1904_07808.coeff_negExpSeries`:
  `ℓ¹(ℕ)` power series for `\exp(-x)` and `\exp(\mathrm{polylogTailSum}(x))` on `|x| ≤ 1`.
- `Papers.arxiv_1904_07808.limitDiffSeries`, `Papers.arxiv_1904_07808.limitDiffSeries_def`,
  `Papers.arxiv_1904_07808.limitDiffCoeff`, `Papers.arxiv_1904_07808.limitDiffCoeff_def`,
  `Papers.arxiv_1904_07808.hasSum_limitDiffCoeff_mul_pow` ,
  `Papers.arxiv_1904_07808.hasSum_limitDiffCoeff` :
  `ℓ¹(ℕ)` power series for `(1 - x) R(x)` on `(-1, 1)` with total sum `C` at `x = 1`.
- `Papers.arxiv_1904_07808.rDiffSeq` , `Papers.arxiv_1904_07808.rDiffSeq_def` ,
  `Papers.arxiv_1904_07808.rDiffSeq_zero` ,
  `Papers.arxiv_1904_07808.rDiffSeq_succ`, `Papers.arxiv_1904_07808.limitDiffCoeff_eq_rDiffSeq`,
  `Papers.arxiv_1904_07808.sum_range_succ_rDiffSeq`: identification of `limitDiffCoeff` with the
  forward differences of `r(k)`.
- `Papers.arxiv_1904_07808.tendsto_rSeq_atTop`: main sequence convergence `r(k) → C` as `k → ∞`.
- `Papers.arxiv_1904_07808.asymptotic_generating_function_abstract`,
  `Papers.arxiv_1904_07808.asymptotic_generating_function_main` : combined formalizations of the
  Abstract
  and Conclusion main theorems.

## Source correspondence

Corresponds to `BlobelPapers.arxiv_1904_07808.tex` (lines 65–67, 127–219, 372–395):
- Abstract & Conclusion: `Papers.arxiv_1904_07808.tendsto_rSeq_atTop`,
  `Papers.arxiv_1904_07808.asymptotic_generating_function_abstract`,
  `Papers.arxiv_1904_07808.asymptotic_generating_function_main`.
-/

@[expose] public section

open Filter
open scoped Finset Nat Topology

namespace Papers.arxiv_1904_07808

/-! ### `ℓ¹(ℕ)` Power-Series Algebra on `PowerSeries ℝ` -/

private def IsL1Series (f : PowerSeries ℝ) : Prop :=
  Summable fun n : ℕ ↦ ‖PowerSeries.coeff n f‖

private noncomputable def l1Norm (f : PowerSeries ℝ) : ℝ :=
  ∑' n : ℕ, ‖PowerSeries.coeff n f‖

private noncomputable def evalSeries (f : PowerSeries ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n f * x ^ n

private theorem isL1_one : IsL1Series 1 := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by simpa using hn
  simp [PowerSeries.coeff_one, hn0]

private theorem l1Norm_one : l1Norm 1 = 1 := by
  rw [l1Norm, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_one, hn]

private theorem isL1_X : IsL1Series PowerSeries.X := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
  have hn1 : n ≠ 1 := by simpa using hn
  simp [PowerSeries.coeff_X, hn1]

private theorem isL1_add {f g : PowerSeries ℝ} (hf : IsL1Series f) (hg : IsL1Series g) :
    IsL1Series (f + g) := by
  refine (hf.add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [map_add]
  exact norm_add_le _ _

private theorem isL1_mul {f g : PowerSeries ℝ} (hf : IsL1Series f) (hg : IsL1Series g) :
    IsL1Series (f * g) := by
  dsimp only [IsL1Series] at hf hg ⊢
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  simpa only [PowerSeries.coeff_mul] using h

private theorem norm_antidiagonal_tsum_le {a b : ℕ → ℝ}
    (ha : Summable fun n ↦ ‖a n‖) (hb : Summable fun n ↦ ‖b n‖) :
    (∑' n : ℕ, ‖∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2‖) ≤
      (∑' n : ℕ, ‖a n‖) * ∑' n : ℕ, ‖b n‖ := by
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦ a k * b l]
  have hsum_lhs : Summable fun n : ℕ ↦ ‖∑ k ∈ Finset.range (n + 1), a k * b (n - k)‖ :=
    summable_norm_sum_mul_range_of_summable_norm ha hb
  have hna : Summable fun n : ℕ ↦ ‖‖a n‖‖ := by simpa using ha
  have hnb : Summable fun n : ℕ ↦ ‖‖b n‖‖ := by simpa using hb
  have hsum_rhs : Summable fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ :=
    (hasSum_sum_range_mul_of_summable_norm hna hnb).summable
  have hprod := (hasSum_sum_range_mul_of_summable_norm hna hnb).tsum_eq
  rw [← hprod]
  refine hsum_lhs.tsum_le_tsum (fun n ↦ ?_) hsum_rhs
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_mul_le _ _)

private theorem l1Norm_mul_le {f g : PowerSeries ℝ} (hf : IsL1Series f) (hg : IsL1Series g) :
    l1Norm (f * g) ≤ l1Norm f * l1Norm g := by
  dsimp only [IsL1Series] at hf hg
  simp only [l1Norm, PowerSeries.coeff_mul]
  exact norm_antidiagonal_tsum_le hf hg

private theorem isL1_pow {f : PowerSeries ℝ} (hf : IsL1Series f) (j : ℕ) :
    IsL1Series (f ^ j) := by
  induction j with
  | zero => simpa using isL1_one
  | succ j ih =>
    rw [pow_succ]
    exact isL1_mul ih hf

private theorem l1Norm_pow_le {f : PowerSeries ℝ} (hf : IsL1Series f) (j : ℕ) :
    l1Norm (f ^ j) ≤ (l1Norm f) ^ j := by
  induction j with
  | zero => simp [l1Norm_one]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    refine (l1Norm_mul_le (isL1_pow hf j) hf).trans ?_
    exact mul_le_mul_of_nonneg_right ih (tsum_nonneg fun _ ↦ norm_nonneg _)

private theorem summable_norm_eval_term {f : PowerSeries ℝ} (hf : IsL1Series f)
    {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n f * x ^ n‖ := by
  refine hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs (x ^ n), abs_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg x) hx)

private theorem hasSum_evalSeries {f : PowerSeries ℝ} (hf : IsL1Series f)
    {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n f * x ^ n) (evalSeries f x) :=
  (summable_norm_eval_term hf hx).of_norm.hasSum

private theorem evalSeries_one_add_X (x : ℝ) : evalSeries (1 + PowerSeries.X) x = 1 + x := by
  rw [evalSeries]
  have hsum : HasSum (fun n : ℕ ↦ PowerSeries.coeff n (1 + PowerSeries.X) * x ^ n)
      (∑ n ∈ ({0, 1} : Finset ℕ), PowerSeries.coeff n (1 + PowerSeries.X) * x ^ n) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, hn.1, hn.2]
  have hrhs :
      ∑ n ∈ ({0, 1} : Finset ℕ), PowerSeries.coeff n (1 + PowerSeries.X) * x ^ n = 1 + x := by
    simp [Finset.sum_pair zero_ne_one]
  exact hsum.tsum_eq.trans hrhs

private theorem evalSeries_mul {f g : PowerSeries ℝ} (hf : IsL1Series f) (hg : IsL1Series g)
    {x : ℝ} (hx : |x| ≤ 1) :
    evalSeries (f * g) x = evalSeries f x * evalSeries g x := by
  have hfx := summable_norm_eval_term hf hx
  have hgx := summable_norm_eval_term hg hx
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfx hgx
  rw [evalSeries, evalSeries, evalSeries, hprod]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [← hadd, pow_add]
  ring

private theorem evalSeries_pow {f : PowerSeries ℝ} (hf : IsL1Series f)
    {x : ℝ} (hx : |x| ≤ 1) (j : ℕ) :
    evalSeries (f ^ j) x = (evalSeries f x) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, evalSeries, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_one, hn]
  | succ j ih =>
    rw [pow_succ, pow_succ, evalSeries_mul (isL1_pow hf j) hf hx, ih]

/-! ### Formal Power Series for `polylogTailSum` and `exp(polylogTailSum)` -/

/-- `(k, m)` summand of the expanded polylogarithm tail series `polylogTailSum`. -/
noncomputable def polylogTailTerm (k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) / ((m + 2 : ℝ) ^ (k + 2))

/-- Definitional unfolding of `Papers.arxiv_1904_07808.polylogTailTerm`. -/
theorem polylogTailTerm_def (k m : ℕ) :
    polylogTailTerm k m = (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) / ((m + 2 : ℝ) ^ (k + 2)) :=
  rfl

private def pairDegree (p : ℕ × ℕ) : ℕ :=
  (p.1 + 2) * (p.2 + 2)

private def degreeFiberFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p ↦ pairDegree p = n

private theorem mem_degreeFiberFinset_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ degreeFiberFinset n ↔ pairDegree p = n := by
  simp only [degreeFiberFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have h2 : 2 ≤ p.2 + 2 := by omega
    have hle : p.1 + 2 ≤ pairDegree p := Nat.le_mul_of_pos_right (p.1 + 2) (by omega)
    omega
  · have hle : p.2 + 2 ≤ pairDegree p := Nat.le_mul_of_pos_left (p.2 + 2) (by omega)
    omega

/-- Coefficient sequence of the formal series `polylogTailSum x = ∑_{n=4}^∞ g(n) x^n`. -/
noncomputable def polylogTailCoeff (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n,
    if (k + 2) * (m + 2) = n then polylogTailTerm k m else 0

/-- Definitional unfolding of `Papers.arxiv_1904_07808.polylogTailCoeff`. -/
theorem polylogTailCoeff_def (n : ℕ) :
    polylogTailCoeff n =
      ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n,
        if (k + 2) * (m + 2) = n then polylogTailTerm k m else 0 :=
  rfl

/-- Formal power series representing `polylogTailSum` on `[-1, 1]`. -/
noncomputable def polylogTailSeries : PowerSeries ℝ :=
  PowerSeries.mk polylogTailCoeff

/-- Definitional unfolding of `Papers.arxiv_1904_07808.polylogTailSeries`. -/
theorem polylogTailSeries_def : polylogTailSeries = PowerSeries.mk polylogTailCoeff :=
  rfl

/-- The `n`-th coefficient of `polylogTailSeries` is `polylogTailCoeff n`. -/
@[simp, grind =]
theorem coeff_polylogTailSeries (n : ℕ) :
    PowerSeries.coeff n polylogTailSeries = polylogTailCoeff n :=
  PowerSeries.coeff_mk n polylogTailCoeff

private theorem polylogTailCoeff_eq_sum_fiber (n : ℕ) :
    polylogTailCoeff n = ∑ p ∈ degreeFiberFinset n, polylogTailTerm p.1 p.2 := by
  rw [polylogTailCoeff, ← Finset.sum_product']
  rw [degreeFiberFinset, Finset.sum_filter]
  rfl

/-- For `n < 4`, `polylogTailCoeff n = 0`. -/
theorem polylogTailCoeff_lt_four {n : ℕ} (hn : n < 4) : polylogTailCoeff n = 0 := by
  rw [polylogTailCoeff_eq_sum_fiber]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hdeg := mem_degreeFiberFinset_iff.mp hp
  have h4 : 4 ≤ pairDegree p := by
    dsimp only [pairDegree]
    nlinarith
  omega

/-- Constant term `polylogTailCoeff 0 = 0`. -/
@[simp, grind =]
theorem polylogTailCoeff_zero : polylogTailCoeff 0 = 0 :=
  polylogTailCoeff_lt_four (by decide)

private theorem norm_polylogTailTerm (k m : ℕ) :
    ‖polylogTailTerm k m‖ = 1 / (k + 2 : ℝ) * (1 / ((m : ℝ) + 2) ^ (k + 2)) := by
  have hk_pos : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) ≤ (m + 2 : ℝ) ^ (k + 2) := by positivity
  have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
  rw [Real.norm_eq_abs, polylogTailTerm, abs_div, abs_div, abs_pow, hneg1, one_pow,
    abs_of_nonneg hk_pos, abs_of_nonneg hm_pos]
  ring

private theorem summable_norm_polylogTailTerm :
    Summable fun p : ℕ × ℕ ↦ ‖polylogTailTerm p.1 p.2‖ := by
  have hrow : ∀ k : ℕ, Summable fun m : ℕ ↦ ‖polylogTailTerm k m‖ := fun k ↦ by
    simp_rw [norm_polylogTailTerm]
    exact (hasSum_riemannZeta_re_sub_one (k := k + 2) (by omega)).summable.mul_left _
  have hcol : Summable fun k : ℕ ↦ ∑' m : ℕ, ‖polylogTailTerm k m‖ := by
    have hrew : (fun k : ℕ ↦ ∑' m : ℕ, ‖polylogTailTerm k m‖) = fun k : ℕ ↦
        ‖(-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1)‖ := by
      ext k
      simp_rw [norm_polylogTailTerm, tsum_mul_left,
        (hasSum_riemannZeta_re_sub_one (k := k + 2) (by omega)).tsum_eq]
      have hk_pos : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
      have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
      have hz_pos : 0 ≤ (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 :=
        (riemannZeta_nat_re_sub_one_pos (by omega)).le
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hneg1, one_pow,
        abs_of_nonneg hk_pos, abs_of_nonneg hz_pos]
    rw [hrew]
    exact summable_norm_deltaConst_term
  exact (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow, hcol⟩

private theorem isL1_polylogTailSeries : IsL1Series polylogTailSeries := by
  let e := Equiv.sigmaFiberEquiv pairDegree
  have hs_sigma : Summable fun q : Σ n : ℕ, {p : ℕ × ℕ // pairDegree p = n} ↦
      ‖polylogTailTerm (e q).1 (e q).2‖ :=
    e.summable_iff.mpr summable_norm_polylogTailTerm
  have hcol : Summable fun n : ℕ ↦
      ∑' c : {p : ℕ × ℕ // pairDegree p = n}, ‖polylogTailTerm (e ⟨n, c⟩).1 (e ⟨n, c⟩).2‖ :=
    ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hs_sigma).2
  refine hcol.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [polylogTailSeries, PowerSeries.coeff_mk, polylogTailCoeff_eq_sum_fiber]
  let eqv : degreeFiberFinset n ≃ {p : ℕ × ℕ // pairDegree p = n} :=
    { toFun := fun p ↦ ⟨p.1, mem_degreeFiberFinset_iff.mp p.2⟩
      invFun := fun p ↦ ⟨p.1, mem_degreeFiberFinset_iff.mpr p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htsum :
      (∑' c : {p : ℕ × ℕ // pairDegree p = n}, ‖polylogTailTerm (e ⟨n, c⟩).1 (e ⟨n, c⟩).2‖) =
        ∑ p ∈ degreeFiberFinset n, ‖polylogTailTerm p.1 p.2‖ := by
    rw [← eqv.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (degreeFiberFinset n) fun p ↦ ‖polylogTailTerm p.1 p.2‖
  rw [htsum]
  exact norm_sum_le _ _

private theorem evalSeries_polylogTailSeries {x : ℝ} (hx : |x| ≤ 1) :
    evalSeries polylogTailSeries x = polylogTailSum x := by
  let u : ℕ × ℕ → ℝ := fun p ↦ polylogTailTerm p.1 p.2 * x ^ pairDegree p
  have hu_norm : Summable fun p : ℕ × ℕ ↦ ‖u p‖ := by
    refine summable_norm_polylogTailTerm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [u]
    rw [norm_mul, Real.norm_eq_abs (x ^ pairDegree p), abs_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg x) hx)
  have hu : Summable u := hu_norm.of_norm
  have htsum_u : ∑' p : ℕ × ℕ, u p = polylogTailSum x := by
    rw [hu.tsum_prod' (fun k ↦ hu.comp_injective (Prod.mk_right_injective k)), polylogTailSum_def]
    refine tsum_congr fun k ↦ ?_
    have hrow : (fun m : ℕ ↦ u (k, m)) = fun m : ℕ ↦
        ((-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ)) *
          ((x ^ (k + 2)) ^ (m + 2) / ((m + 2 : ℝ) ^ (k + 2))) := by
      ext m
      dsimp only [u, polylogTailTerm, pairDegree]
      rw [← pow_mul]
      ring
    rw [hrow, tsum_mul_left, polylogTail_def]
  let e := Equiv.sigmaFiberEquiv pairDegree
  have hsigma : HasSum (fun q : Σ n : ℕ, {p : ℕ × ℕ // pairDegree p = n} ↦ u (e q))
      (polylogTailSum x) := by
    rw [← htsum_u]
    exact e.hasSum_iff.mpr hu.hasSum
  have hfiber : ∀ n : ℕ, HasSum (fun c : {p : ℕ × ℕ // pairDegree p = n} ↦ u (e ⟨n, c⟩))
      (polylogTailCoeff n * x ^ n) := by
    intro n
    let eqv : degreeFiberFinset n ≃ {p : ℕ × ℕ // pairDegree p = n} :=
      { toFun := fun p ↦ ⟨p.1, mem_degreeFiberFinset_iff.mp p.2⟩
        invFun := fun p ↦ ⟨p.1, mem_degreeFiberFinset_iff.mpr p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← eqv.hasSum_iff]
    have hsum_eq :
        ∑ c ∈ (degreeFiberFinset n).attach, u (e ⟨n, eqv c⟩) = polylogTailCoeff n * x ^ n := by
      change ∑ c ∈ (degreeFiberFinset n).attach, u c.1 = polylogTailCoeff n * x ^ n
      rw [Finset.sum_attach (degreeFiberFinset n) u, polylogTailCoeff_eq_sum_fiber, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      change polylogTailTerm p.1 p.2 * x ^ pairDegree p = polylogTailTerm p.1 p.2 * x ^ n
      rw [mem_degreeFiberFinset_iff.mp hp]
    rw [← hsum_eq, ← Finset.univ_eq_attach]
    exact hasSum_fintype (fun c : degreeFiberFinset n ↦ u (e ⟨n, eqv c⟩))
  have hres := hsigma.sigma hfiber
  rw [evalSeries]
  simpa only [polylogTailSeries, PowerSeries.coeff_mk] using hres.tsum_eq

private theorem coeff_pow_eq_zero_of_lt {f : PowerSeries ℝ} (hf0 : PowerSeries.coeff 0 f = 0)
    {j n : ℕ} (hnj : n < j) :
    PowerSeries.coeff n (f ^ j) = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rcases Nat.eq_zero_or_pos kl.2 with h0 | hpos
    · rw [h0, hf0, mul_zero]
    · have hlt : kl.1 < j := by omega
      rw [ih hlt, zero_mul]

/-- Coefficient sequence of the `ℓ¹(ℕ)` power series `\exp(\mathrm{polylogTailSum}(x))`. -/
noncomputable def expPolylogTailCoeff (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (j ! : ℝ)⁻¹ * PowerSeries.coeff n (polylogTailSeries ^ j)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.expPolylogTailCoeff`. -/
theorem expPolylogTailCoeff_def (n : ℕ) :
    expPolylogTailCoeff n =
      ∑ j ∈ Finset.range (n + 1), (j ! : ℝ)⁻¹ * PowerSeries.coeff n (polylogTailSeries ^ j) :=
  rfl

/-- Constant term `expPolylogTailCoeff 0 = 1`. -/
@[simp, grind =]
theorem expPolylogTailCoeff_zero : expPolylogTailCoeff 0 = 1 := by
  simp [expPolylogTailCoeff_def]

/-- Formal power series representing `\exp(\mathrm{polylogTailSum}(x))` on `[-1, 1]`. -/
noncomputable def expPolylogTailSeries : PowerSeries ℝ :=
  PowerSeries.mk expPolylogTailCoeff

/-- Definitional unfolding of `Papers.arxiv_1904_07808.expPolylogTailSeries`. -/
theorem expPolylogTailSeries_def :
    expPolylogTailSeries = PowerSeries.mk expPolylogTailCoeff :=
  rfl

/-- The `n`-th coefficient of `expPolylogTailSeries` is `expPolylogTailCoeff n`. -/
@[simp, grind =]
theorem coeff_expPolylogTailSeries (n : ℕ) :
    PowerSeries.coeff n expPolylogTailSeries = expPolylogTailCoeff n :=
  PowerSeries.coeff_mk n expPolylogTailCoeff

private theorem summable_norm_expPolylogTail_pair :
    Summable fun p : ℕ × ℕ ↦
      ‖(p.1 ! : ℝ)⁻¹ * PowerSeries.coeff p.2 (polylogTailSeries ^ p.1)‖ := by
  let L : ℝ := l1Norm polylogTailSeries
  have hrow : ∀ j : ℕ, Summable fun n : ℕ ↦
      ‖(j ! : ℝ)⁻¹ * PowerSeries.coeff n (polylogTailSeries ^ j)‖ := fun j ↦ by
    simp_rw [norm_mul]
    exact (isL1_pow isL1_polylogTailSeries j).mul_left _
  have hcol : Summable fun j : ℕ ↦ ∑' n : ℕ,
      ‖(j ! : ℝ)⁻¹ * PowerSeries.coeff n (polylogTailSeries ^ j)‖ := by
    have hexp : Summable fun j : ℕ ↦ L ^ j / (j ! : ℝ) :=
      (NormedSpace.expSeries_div_hasSum_exp L).summable
    refine hexp.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
    simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j ! : ℝ)⁻¹),
      tsum_mul_left, ← Real.norm_eq_abs]
    calc
      (j ! : ℝ)⁻¹ * l1Norm (polylogTailSeries ^ j)
          ≤ (j ! : ℝ)⁻¹ * L ^ j :=
        mul_le_mul_of_nonneg_left (l1Norm_pow_le isL1_polylogTailSeries j) (by positivity)
      _ = L ^ j / (j ! : ℝ) := by ring
  exact (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow, hcol⟩

private theorem isL1_expPolylogTailSeries : IsL1Series expPolylogTailSeries := by
  have hcomm := summable_norm_expPolylogTail_pair
  have hcol : Summable fun n : ℕ ↦
      ∑' j : ℕ, ‖(j ! : ℝ)⁻¹ * PowerSeries.coeff n (polylogTailSeries ^ j)‖ :=
    hcomm.prod_symm.prod
  refine hcol.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [expPolylogTailSeries, PowerSeries.coeff_mk, expPolylogTailCoeff]
  have hfin :
      ∑' j : ℕ, ‖(j ! : ℝ)⁻¹ * PowerSeries.coeff n (polylogTailSeries ^ j)‖ =
        ∑ j ∈ Finset.range (n + 1),
          ‖(j ! : ℝ)⁻¹ * PowerSeries.coeff n (polylogTailSeries ^ j)‖ := by
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    have hz : PowerSeries.coeff n (polylogTailSeries ^ j) = 0 :=
      coeff_pow_eq_zero_of_lt (by simp [polylogTailSeries, polylogTailCoeff_lt_four]) hj
    simp [hz]
  rw [hfin]
  exact norm_sum_le _ _

private theorem evalSeries_expPolylogTailSeries {x : ℝ} (hx : |x| ≤ 1) :
    evalSeries expPolylogTailSeries x = Real.exp (polylogTailSum x) := by
  let term : ℕ → ℕ → ℝ := fun j n ↦
    (j ! : ℝ)⁻¹ * (PowerSeries.coeff n (polylogTailSeries ^ j) * x ^ n)
  have hnorm : Summable (Function.uncurry term) := by
    refine (summable_norm_expPolylogTail_pair.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun p ↦ ?_).of_norm
    dsimp only [Function.uncurry, term]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (x ^ p.2), abs_pow, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg x) hx)
  have hleft : ∀ n : ℕ, ∑' j : ℕ, term j n = expPolylogTailCoeff n * x ^ n := by
    intro n
    have hfin : ∑' j : ℕ, term j n = ∑ j ∈ Finset.range (n + 1), term j n := by
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      have hz : PowerSeries.coeff n (polylogTailSeries ^ j) = 0 :=
        coeff_pow_eq_zero_of_lt (by simp [polylogTailSeries, polylogTailCoeff_lt_four]) hj
      simp [term, hz]
    rw [hfin, expPolylogTailCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; ring
  have hright : ∀ j : ℕ, ∑' n : ℕ, term j n = (polylogTailSum x) ^ j / (j ! : ℝ) := by
    intro j
    have hev : ∑' n : ℕ, term j n =
        (j ! : ℝ)⁻¹ * evalSeries (polylogTailSeries ^ j) x := by
      dsimp only [term, evalSeries]
      rw [tsum_mul_left]
    rw [hev, evalSeries_pow isL1_polylogTailSeries hx j, evalSeries_polylogTailSeries hx]
    ring
  rw [evalSeries]
  have hrew : (fun n : ℕ ↦ PowerSeries.coeff n expPolylogTailSeries * x ^ n) =
      fun n : ℕ ↦ ∑' j : ℕ, term j n := by
    ext n
    rw [expPolylogTailSeries, PowerSeries.coeff_mk, hleft n]
  have hcomm : (∑' n : ℕ, ∑' j : ℕ, term j n) = ∑' j : ℕ, ∑' n : ℕ, term j n :=
    Summable.tsum_comm hnorm
  rw [hrew, hcomm]
  simp_rw [hright]
  have hexp := NormedSpace.expSeries_div_hasSum_exp (polylogTailSum x)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  exact hexp.tsum_eq

/-! ### Full Product Series, Uniqueness on `(-1, 1)`, and `r(k) → C` -/

/-- Formal power series for `\exp(-X)` over `ℝ`. -/
noncomputable def negExpSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n : ℕ ↦ (-1 : ℝ) ^ n / (n ! : ℝ)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.negExpSeries`. -/
theorem negExpSeries_def :
    negExpSeries = PowerSeries.mk fun n : ℕ ↦ (-1 : ℝ) ^ n / (n ! : ℝ) :=
  rfl

/-- The `n`-th coefficient of `negExpSeries` is `(-1)^n / n!`. -/
@[simp, grind =]
theorem coeff_negExpSeries (n : ℕ) :
    PowerSeries.coeff n negExpSeries = (-1 : ℝ) ^ n / (n ! : ℝ) :=
  PowerSeries.coeff_mk n _

private theorem isL1_negExpSeries : IsL1Series negExpSeries := by
  have hexp : Summable fun n : ℕ ↦ (1 : ℝ) ^ n / (n ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  refine hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [negExpSeries, PowerSeries.coeff_mk, Real.norm_eq_abs, abs_div, abs_pow,
    show |(-1 : ℝ)| = 1 by norm_num, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ))]

private theorem evalSeries_negExpSeries (x : ℝ) :
    evalSeries negExpSeries x = Real.exp (-x) := by
  rw [evalSeries]
  have hrew : (fun n : ℕ ↦ PowerSeries.coeff n negExpSeries * x ^ n) =
      fun n : ℕ ↦ (-x) ^ n / (n ! : ℝ) := by
    ext n
    rw [negExpSeries, PowerSeries.coeff_mk, neg_eq_neg_one_mul x, mul_pow]
    ring
  rw [hrew]
  have hexp := NormedSpace.expSeries_div_hasSum_exp (-x)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  exact hexp.tsum_eq

/-- Formal product power series `(1 + X) * \exp(-X) * \exp(\mathrm{polylogTailSum}(X))`. -/
noncomputable def limitDiffSeries : PowerSeries ℝ :=
  (1 + PowerSeries.X) * negExpSeries * expPolylogTailSeries

/-- Definitional unfolding of `Papers.arxiv_1904_07808.limitDiffSeries`. -/
theorem limitDiffSeries_def :
    limitDiffSeries = (1 + PowerSeries.X) * negExpSeries * expPolylogTailSeries :=
  rfl

/-- Coefficients `d(n)` of `limitDiffSeries`. -/
noncomputable def limitDiffCoeff (n : ℕ) : ℝ :=
  PowerSeries.coeff n limitDiffSeries

/-- Definitional unfolding of `Papers.arxiv_1904_07808.limitDiffCoeff`. -/
theorem limitDiffCoeff_def (n : ℕ) :
    limitDiffCoeff n = PowerSeries.coeff n limitDiffSeries :=
  rfl

private theorem isL1_limitDiffSeries : IsL1Series limitDiffSeries :=
  isL1_mul (isL1_mul (isL1_add isL1_one isL1_X) isL1_negExpSeries) isL1_expPolylogTailSeries

/-- On `|x| ≤ 1`, `∑' n, d(n) x^n = (1 + x) \exp(-x) \exp(\mathrm{polylogTailSum}(x))`. -/
theorem hasSum_limitDiffCoeff_mul_pow {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ limitDiffCoeff n * x ^ n)
      ((1 + x) * Real.exp (-x) * Real.exp (polylogTailSum x)) := by
  have heval := hasSum_evalSeries isL1_limitDiffSeries hx
  have hm : evalSeries limitDiffSeries x =
      (1 + x) * Real.exp (-x) * Real.exp (polylogTailSum x) := by
    rw [limitDiffSeries,
      evalSeries_mul (isL1_mul (isL1_add isL1_one isL1_X) isL1_negExpSeries)
        isL1_expPolylogTailSeries hx,
      evalSeries_mul (isL1_add isL1_one isL1_X) isL1_negExpSeries hx,
      evalSeries_one_add_X, evalSeries_negExpSeries, evalSeries_expPolylogTailSeries hx]
  simpa only [limitDiffCoeff, hm] using heval

/-- At `x = 1`, `∑_{n=0}^\infty d(n) = C`. -/
theorem hasSum_limitDiffCoeff : HasSum limitDiffCoeff asymptoticC := by
  have h := hasSum_limitDiffCoeff_mul_pow (x := 1) (by norm_num)
  have hrhs : (1 + (1 : ℝ)) * Real.exp (-(1 : ℝ)) * Real.exp (polylogTailSum 1) = asymptoticC := by
    rw [polylogTailSum_one, asymptoticC_def, Real.exp_neg, Real.exp_neg, Real.exp_add]
    ring
  simpa only [one_pow, mul_one, hrhs] using h

/-- Forward-difference sequence `rDiffSeq 0 = r(0)` and `rDiffSeq (n + 1) = r(n + 1) - r(n)`. -/
def rDiffSeq : ℕ → ℝ
  | 0 => (rSeq 0 : ℝ)
  | n + 1 => (rSeq (n + 1) : ℝ) - (rSeq n : ℝ)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.rDiffSeq`. -/
theorem rDiffSeq_def (n : ℕ) :
    rDiffSeq n = if n = 0 then (rSeq 0 : ℝ) else (rSeq n : ℝ) - (rSeq (n - 1) : ℝ) := by
  cases n <;> rfl

/-- Initial forward difference `rDiffSeq 0 = 1`. -/
@[simp, grind =]
theorem rDiffSeq_zero : rDiffSeq 0 = 1 := by
  simp [rDiffSeq]

/-- Successor forward difference `rDiffSeq (n + 1) = r(n + 1) - r(n)`. -/
@[simp, grind =]
theorem rDiffSeq_succ (n : ℕ) : rDiffSeq (n + 1) = (rSeq (n + 1) : ℝ) - (rSeq n : ℝ) :=
  rfl

/-- On `|x| < 1`, `∑_{n=0}^\infty rDiffSeq(n) x^n = (1 - x) R(x)`. -/
theorem hasSum_rDiffSeq_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ rDiffSeq n * x ^ n) ((1 - x) * RReal x) := by
  have hr := hasSum_RReal hx
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (rSeq (n - 1) : ℝ) * x ^ n
  have hg_shift : HasSum (fun n : ℕ ↦ g (n + 1)) (x * RReal x - g 0) := by
    simpa only [g, Nat.add_sub_cancel, pow_succ', mul_left_comm, mul_assoc, sub_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using hr.mul_left x
  have hg : HasSum g (x * RReal x) :=
    (hasSum_nat_add_iff' (f := g) 1).mp (by simpa only [Finset.sum_range_one] using hg_shift)
  have hsub := hr.sub hg
  have hrew : (fun n : ℕ ↦ (rSeq n : ℝ) * x ^ n - g n) = fun n : ℕ ↦ rDiffSeq n * x ^ n := by
    ext n
    cases n with
    | zero => simp [g, rDiffSeq]
    | succ n =>
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        rDiffSeq]
      ring
  have hrhs : RReal x - x * RReal x = (1 - x) * RReal x := by ring
  rwa [hrew, hrhs] at hsub

private theorem eq_zero_of_hasSum_pow_eq_zero {c : ℕ → ℝ}
    (hc : ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ ↦ c n * x ^ n) 0) :
    ∀ n : ℕ, c n = 0 := by
  have ht0 : Tendsto (fun m : ℕ ↦ c m * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    (hc (1 / 2 : ℝ) (by norm_num)).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, |c k * (1 / 2 : ℝ) ^ k|
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |c k * (1 / 2 : ℝ) ^ k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hM_bound : ∀ m : ℕ, |c m| ≤ M * (2 : ℝ) ^ m := by
    intro m
    have hm : |c m * (1 / 2 : ℝ) ^ m| ≤ M := by
      by_cases hmN : m < N
      · have hle : |c m * (1 / 2 : ℝ) ^ m| ≤
            ∑ k ∈ Finset.range N, |c k * (1 / 2 : ℝ) ^ k| :=
          Finset.single_le_sum (f := fun k ↦ |c k * (1 / 2 : ℝ) ^ k|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hmN)
        linarith
      · have hlt : |c m * (1 / 2 : ℝ) ^ m| < 1 := by
          simpa [Real.dist_eq, sub_zero] using hN m (not_lt.mp hmN)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |c k * (1 / 2 : ℝ) ^ k| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
    rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
    calc
      |c m| = (|c m| * (1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ M * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hm (by positivity)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h_le_div : ∀ t : ℕ, |c n| ≤ (2 * M * (2 : ℝ) ^ (n + 1)) / ((t : ℝ) + 4) := by
      intro t
      let x : ℝ := 1 / ((t : ℝ) + 4)
      have hx_pos : 0 < x := by dsimp only [x]; positivity
      have hx_le : x ≤ 1 / 4 := by
        dsimp only [x]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [t.cast_nonneg (α := ℝ)])
      have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h0 : HasSum (fun m : ℕ ↦ c m * x ^ m) 0 := hc x hx_abs
      have hpre : ∑ m ∈ Finset.range n, c m * x ^ m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm), zero_mul]
      have hshift : HasSum (fun k : ℕ ↦ c (k + n) * x ^ (k + n)) 0 := by
        have h1 := (hasSum_nat_add_iff' (f := fun m ↦ c m * x ^ m) n).mpr h0
        rw [hpre, sub_zero] at h1
        exact h1
      have hsplit : HasSum (fun k : ℕ ↦ c (k + n + 1) * x ^ (k + n + 1)) (-(c n * x ^ n)) := by
        have h1 := (hasSum_nat_add_iff' (f := fun k ↦ c (k + n) * x ^ (k + n)) 1).mpr hshift
        simp only [Finset.sum_range_one, zero_add, zero_sub] at h1
        simpa only [Nat.add_right_comm] using h1
      have hdiv : HasSum (fun k : ℕ ↦ x * (c (k + n + 1) * x ^ k)) (-c n) := by
        have h1 := hsplit.mul_left (x ^ n)⁻¹
        have hrew : (fun k : ℕ ↦ (x ^ n)⁻¹ * (c (k + n + 1) * x ^ (k + n + 1))) =
            fun k : ℕ ↦ x * (c (k + n + 1) * x ^ k) := by
          ext k
          have hx_pow : x ^ (k + n + 1) = x ^ n * (x * x ^ k) := by ring
          rw [hx_pow]
          field_simp [hx_pos.ne']
        have hrhs : (x ^ n)⁻¹ * -(c n * x ^ n) = -c n := by
          field_simp [hx_pos.ne']
        rwa [hrew, hrhs] at h1
      have htail_bound : Summable fun k : ℕ ↦ (M * (2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ k :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
      have hterm_norm : ∀ k : ℕ, ‖c (k + n + 1) * x ^ k‖ ≤
          (M * (2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by
        intro k
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx_pos]
        calc
          |c (k + n + 1)| * x ^ k
              ≤ (M * (2 : ℝ) ^ (k + n + 1)) * (1 / 4 : ℝ) ^ k :=
            mul_le_mul (hM_bound (k + n + 1)) (pow_le_pow_left₀ hx_pos.le hx_le k)
              (by positivity) (by positivity)
          _ = (M * (2 : ℝ) ^ (n + 1)) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ k := by
            rw [show k + n + 1 = k + (n + 1) by omega, mul_pow, pow_add (2 : ℝ) k (n + 1)]
            ring
          _ = (M * (2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by norm_num
      have hsum_norm : Summable fun k : ℕ ↦ ‖c (k + n + 1) * x ^ k‖ :=
        htail_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
      have htsum_bound : |∑' k : ℕ, c (k + n + 1) * x ^ k| ≤ 2 * M * (2 : ℝ) ^ (n + 1) := by
        calc
          |∑' k : ℕ, c (k + n + 1) * x ^ k|
              ≤ ∑' k : ℕ, ‖c (k + n + 1) * x ^ k‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' k : ℕ, (M * (2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ k :=
            hsum_norm.tsum_le_tsum hterm_norm htail_bound
          _ = (M * (2 : ℝ) ^ (n + 1)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
          _ = 2 * M * (2 : ℝ) ^ (n + 1) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            ring
      have hcn_eq : c n = -(x * ∑' k : ℕ, c (k + n + 1) * x ^ k) := by
        have hts := hdiv.tsum_eq
        rw [tsum_mul_left] at hts
        linarith
      rw [hcn_eq, abs_neg, abs_mul, abs_of_pos hx_pos]
      calc
        x * |∑' k : ℕ, c (k + n + 1) * x ^ k|
            ≤ x * (2 * M * (2 : ℝ) ^ (n + 1)) := mul_le_mul_of_nonneg_left htsum_bound hx_pos.le
        _ = (2 * M * (2 : ℝ) ^ (n + 1)) / ((t : ℝ) + 4) := by dsimp only [x]; ring
    have hlim : Tendsto (fun t : ℕ ↦ (2 * M * (2 : ℝ) ^ (n + 1)) / ((t : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hle0 : |c n| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall h_le_div)
    exact abs_nonpos_iff.mp hle0

/-- Coefficient identity `limitDiffCoeff n = rDiffSeq n` for all `n : ℕ`. -/
theorem limitDiffCoeff_eq_rDiffSeq (n : ℕ) : limitDiffCoeff n = rDiffSeq n := by
  have hzero : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ ↦ (limitDiffCoeff k - rDiffSeq k) * x ^ k) 0 := by
    intro x hx
    have h1 := hasSum_limitDiffCoeff_mul_pow hx.le
    rw [← one_sub_mul_RReal_eq hx] at h1
    have h2 := hasSum_rDiffSeq_mul_pow hx
    simpa only [sub_mul, sub_self] using h1.sub h2
  exact sub_eq_zero.mp (eq_zero_of_hasSum_pow_eq_zero hzero n)

/-- Telescoping partial-sum identity `∑_{k=0}^N rDiffSeq k = r(N)`. -/
theorem sum_range_succ_rDiffSeq (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), rDiffSeq k = (rSeq N : ℝ) := by
  induction N with
  | zero => simp [rDiffSeq]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, rDiffSeq]
    ring

/-- Main sequence limit: `r(k) → C` as `k → ∞`. -/
theorem tendsto_rSeq_atTop :
    Tendsto (fun k : ℕ ↦ (rSeq k : ℝ)) atTop (𝓝 asymptoticC) := by
  have hsucc : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), limitDiffCoeff k) atTop
      (𝓝 asymptoticC) :=
    hasSum_limitDiffCoeff.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine hsucc.congr fun N ↦ ?_
  simp_rw [limitDiffCoeff_eq_rDiffSeq]
  exact sum_range_succ_rDiffSeq N

/-- Formal statement of the paper's Abstract: `r(k)` converges to `C > 0`, and `C` equals the
ordered partial-sum limit `\exp(- ∑_{k=2}^\infty ((-1)^k / k) \zeta(k))`. -/
theorem asymptotic_generating_function_abstract :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun k : ℕ ↦ (rSeq k : ℝ)) atTop (𝓝 C) ∧
      Tendsto (fun N : ℕ ↦
        Real.exp (- ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ) * (riemannZeta (k : ℂ)).re))
        atTop (𝓝 C) :=
  ⟨asymptoticC, asymptoticC_pos, tendsto_rSeq_atTop, tendsto_exp_neg_sum_Ico_zeta⟩

/-- Combined formal statement of the Conclusion: `R(x)` is asymptotic to `C / (1 - x)` as
`x → 1⁻`, `r(k) → C > 0` as `k → ∞`, and `C` satisfies both the ordered zeta partial-sum
limit and `C = 2 / \exp(1 + \Delta)`. -/
theorem asymptotic_generating_function_main :
    0 < asymptoticC ∧
      Tendsto (fun k : ℕ ↦ (rSeq k : ℝ)) atTop (𝓝 asymptoticC) ∧
      Tendsto (fun x : ℝ ↦ RReal x / (asymptoticC / (1 - x))) (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun N : ℕ ↦
        Real.exp (- ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ) * (riemannZeta (k : ℂ)).re))
        atTop (𝓝 asymptoticC) ∧
      asymptoticC = 2 / Real.exp (1 + deltaConst) :=
  ⟨asymptoticC_pos, tendsto_rSeq_atTop, tendsto_RReal_div_asymptoticC,
    tendsto_exp_neg_sum_Ico_zeta, asymptoticC_def⟩

end Papers.arxiv_1904_07808
