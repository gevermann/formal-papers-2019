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

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Papers.arxiv_1904_07808.FiniteProducts

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Analytic Generating Functions, Polylogarithm Expansion, and Limit Constant `C`

This module develops the real-analytic theory of the generating functions $Q(x)$ and $R(x)$ on the
unit interval $(-1, 1)$, the Mercator and polylogarithm series expansion of $\ln R(x)$, and the
rapidly convergent zeta correction $\Delta$ and asymptotic constant $C = 2 / e^{1 + \Delta}$.

## Main declarations

- `Papers.arxiv_1904_07808.QReal` , `Papers.arxiv_1904_07808.QReal_def` ,
  `Papers.arxiv_1904_07808.QReal_zero` ,
  `Papers.arxiv_1904_07808.summable_qSeq_mul_pow`, `Papers.arxiv_1904_07808.hasSum_QReal`,
  `Papers.arxiv_1904_07808.hasProd_QReal` , `Papers.arxiv_1904_07808.QReal_eq_tprod` ,
  `Papers.arxiv_1904_07808.QReal_pos` :
  real generating series $Q(x) = \sum_{k=0}^\infty q(k) x^k$ and infinite product
  $\prod_{k=1}^\infty (1 + x^k)$ on $|x| < 1$.
- `Papers.arxiv_1904_07808.RReal` , `Papers.arxiv_1904_07808.RReal_def` ,
  `Papers.arxiv_1904_07808.RReal_zero` ,
  `Papers.arxiv_1904_07808.summable_rSeq_mul_pow`, `Papers.arxiv_1904_07808.hasSum_RReal`,
  `Papers.arxiv_1904_07808.hasProd_RReal` , `Papers.arxiv_1904_07808.RReal_eq_tprod` ,
  `Papers.arxiv_1904_07808.RReal_pos` ,
  `Papers.arxiv_1904_07808.log_RReal_eq_tsum_log`: real generating series
  $R(x) = \sum_{k=0}^\infty r(k) x^k$, infinite product $\prod_{k=1}^\infty (1 + x^k / k)$,
  positivity, and logarithm series on $|x| < 1$.
- `Papers.arxiv_1904_07808.realPolylog` , `Papers.arxiv_1904_07808.realPolylog_def` ,
  `Papers.arxiv_1904_07808.realPolylog_zero` ,
  `Papers.arxiv_1904_07808.realPolylog_eq_complex_re`, `Papers.arxiv_1904_07808.realPolylog_one_eq`,
  `Papers.arxiv_1904_07808.realPolylog_add_two_one` ,
  `Papers.arxiv_1904_07808.log_RReal_eq_tsum_realPolylog` ,
  `Papers.arxiv_1904_07808.log_RReal_eq_tsum_polylog` ,
  `Papers.arxiv_1904_07808.summable_log_RReal_realPolylog` :
  Mercator / polylogarithm expansion of $\ln R(x)$.
- `Papers.arxiv_1904_07808.deltaConst`, `Papers.arxiv_1904_07808.deltaConst_def`,
  `Papers.arxiv_1904_07808.hasSum_riemannZeta_re_sub_one` ,
  `Papers.arxiv_1904_07808.riemannZeta_nat_re_sub_one_pos` ,
  `Papers.arxiv_1904_07808.riemannZeta_succ_re_sub_one_le`,
  `Papers.arxiv_1904_07808.riemannZeta_nat_re_sub_one_le_two_pow`,
  `Papers.arxiv_1904_07808.tendsto_riemannZeta_nat_re_atTop` ,
  `Papers.arxiv_1904_07808.strictAnti_zeta_sub_one_div` ,
  `Papers.arxiv_1904_07808.summable_norm_deltaConst_term` ,
  `Papers.arxiv_1904_07808.summable_deltaConst_term` ,
  `Papers.arxiv_1904_07808.deltaConst_pos` , `Papers.arxiv_1904_07808.asymptoticC` ,
  `Papers.arxiv_1904_07808.asymptoticC_def` ,
  `Papers.arxiv_1904_07808.asymptoticC_pos`, `Papers.arxiv_1904_07808.log_asymptoticC`:
  zeta correction $\Delta$, rapid convergence $\zeta(k) \to 1$, positivity, and limit constant
  $C = 2 / e^{1 + \Delta}$.

## Source correspondence

Corresponds to `BlobelPapers.arxiv_1904_07808.tex` (lines 70–220):
- `Eqs. (1a)–(1b)` (analytic): `Papers.arxiv_1904_07808.RReal`,
  `Papers.arxiv_1904_07808.RReal_eq_tprod` , `Papers.arxiv_1904_07808.QReal` ,
  `Papers.arxiv_1904_07808.QReal_eq_tprod` .
- `Eq. (5)`: `Papers.arxiv_1904_07808.log_RReal_eq_tsum_realPolylog`,
  `Papers.arxiv_1904_07808.log_RReal_eq_tsum_polylog`.
- `Eq. (9)`: `Papers.arxiv_1904_07808.realPolylog_one_eq`.
- Unnumbered Zeta Table caption (`\zeta(k) \to 1`):
  `Papers.arxiv_1904_07808.tendsto_riemannZeta_nat_re_atTop` .
- `Eqs. (12)–(14)`:
  `Papers.arxiv_1904_07808.deltaConst` , `Papers.arxiv_1904_07808.log_asymptoticC` ,
  `Papers.arxiv_1904_07808.asymptoticC` .
-/

@[expose] public section

open Filter
open scoped Finset Topology

namespace Papers.arxiv_1904_07808

/-! ### Real Generating Functions and Analytic Infinite Products -/

/-- Real ordinary generating function `Q(x) = ∑_{k=0}^∞ q(k) x^k`. -/
noncomputable def QReal (x : ℝ) : ℝ :=
  ∑' k : ℕ, (qSeq k : ℝ) * x ^ k

/-- Definitional unfolding of `Papers.arxiv_1904_07808.QReal`. -/
theorem QReal_def (x : ℝ) : QReal x = ∑' k : ℕ, (qSeq k : ℝ) * x ^ k :=
  rfl

/-- Evaluation `Q(0) = 1`. -/
@[simp, grind =]
theorem QReal_zero : QReal 0 = 1 := by
  rw [QReal_def, tsum_eq_single 0]
  · simp [qSeq_zero]
  · intro k hk
    simp [hk]

/-- Real ordinary generating function `R(x) = ∑_{k=0}^∞ r(k) x^k`. -/
noncomputable def RReal (x : ℝ) : ℝ :=
  ∑' k : ℕ, (rSeq k : ℝ) * x ^ k

/-- Definitional unfolding of `Papers.arxiv_1904_07808.RReal`. -/
theorem RReal_def (x : ℝ) : RReal x = ∑' k : ℕ, (rSeq k : ℝ) * x ^ k :=
  rfl

/-- Evaluation `R(0) = 1`. -/
@[simp, grind =]
theorem RReal_zero : RReal 0 = 1 := by
  rw [RReal_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

private theorem eval_QPoly_real (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n * (n + 1) / 2 + 1), (qFiniteSeq n k : ℝ) * x ^ k =
      ∏ k ∈ Finset.range n, (1 + x ^ (k + 1)) := by
  have hcast : ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) := fun q ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  have hdeg : (QPoly n).natDegree < n * (n + 1) / 2 + 1 := by
    have h1 : ∀ k, n * (n + 1) / 2 < k → (QPoly n).coeff k = 0 := fun k hk ↦ by
      rw [← natCast_qFiniteSeq_eq_coeff_QPoly, qFiniteSeq_eq_zero_of_gt hk, Nat.cast_zero]
    rw [Nat.lt_succ_iff]
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h1
  have heval1 : (Polynomial.map (algebraMap ℚ ℝ) (QPoly n)).eval x =
      ∑ k ∈ Finset.range (n * (n + 1) / 2 + 1), (qFiniteSeq n k : ℝ) * x ^ k := by
    have hdeg' : (Polynomial.map (algebraMap ℚ ℝ) (QPoly n)).natDegree < n * (n + 1) / 2 + 1 :=
      (Polynomial.natDegree_map_le).trans_lt hdeg
    rw [Polynomial.eval_eq_sum_range' hdeg']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_map, ← natCast_qFiniteSeq_eq_coeff_QPoly, hcast, Rat.cast_natCast]
  have heval2 : (Polynomial.map (algebraMap ℚ ℝ) (QPoly n)).eval x =
      ∏ k ∈ Finset.range n, (1 + x ^ (k + 1)) := by
    rw [QPoly_def, Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  exact heval1.symm.trans heval2

private theorem eval_RPoly_real (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n * (n + 1) / 2 + 1), (rFiniteSeq n k : ℝ) * x ^ k =
      ∏ k ∈ Finset.range n, (1 + x ^ (k + 1) / (k + 1 : ℝ)) := by
  have hcast : ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) := fun q ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  have hdeg : (RPoly n).natDegree < n * (n + 1) / 2 + 1 := by
    have h1 : ∀ k, n * (n + 1) / 2 < k → (RPoly n).coeff k = 0 := fun k hk ↦ by
      rw [← rFiniteSeq_def, rFiniteSeq_eq_zero_of_gt hk]
    rw [Nat.lt_succ_iff]
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h1
  have heval1 : (Polynomial.map (algebraMap ℚ ℝ) (RPoly n)).eval x =
      ∑ k ∈ Finset.range (n * (n + 1) / 2 + 1), (rFiniteSeq n k : ℝ) * x ^ k := by
    have hdeg' : (Polynomial.map (algebraMap ℚ ℝ) (RPoly n)).natDegree < n * (n + 1) / 2 + 1 :=
      (Polynomial.natDegree_map_le).trans_lt hdeg
    rw [Polynomial.eval_eq_sum_range' hdeg']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_map, ← rFiniteSeq_def, hcast]
  have heval2 : (Polynomial.map (algebraMap ℚ ℝ) (RPoly n)).eval x =
      ∏ k ∈ Finset.range n, (1 + x ^ (k + 1) / (k + 1 : ℝ)) := by
    rw [RPoly_def, Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [hcast, div_eq_inv_mul]
  exact heval1.symm.trans heval2

private theorem hasSum_qFiniteSeq_mul_pow (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (qFiniteSeq n k : ℝ) * x ^ k)
      (∏ k ∈ Finset.range n, (1 + x ^ (k + 1))) := by
  rw [← eval_QPoly_real n x]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [qFiniteSeq_eq_zero_of_gt (Nat.lt_of_succ_le hk), Nat.cast_zero, zero_mul]

private theorem hasSum_rFiniteSeq_mul_pow (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (rFiniteSeq n k : ℝ) * x ^ k)
      (∏ k ∈ Finset.range n, (1 + x ^ (k + 1) / (k + 1 : ℝ))) := by
  rw [← eval_RPoly_real n x]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [rFiniteSeq_eq_zero_of_gt (Nat.lt_of_succ_le hk), Rat.cast_zero, zero_mul]

/-- Absolute summability of `q(k) x^k` for `|x| < 1`. -/
theorem summable_qSeq_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ (qSeq k : ℝ) * x ^ k := by
  have hsum_abs : Summable fun k : ℕ ↦ (qSeq k : ℝ) * |x| ^ k := by
    refine summable_of_sum_range_le (c := Real.exp (|x| / (1 - |x|)))
      (fun _ ↦ by positivity) fun N ↦ ?_
    have hst : ∑ k ∈ Finset.range N, (qSeq k : ℝ) * |x| ^ k =
        ∑ k ∈ Finset.range N, (qFiniteSeq N k : ℝ) * |x| ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [qFiniteSeq_eq_qSeq_of_le (Finset.mem_range.mp hk).le]
    have hle_tot : ∑ k ∈ Finset.range N, (qFiniteSeq N k : ℝ) * |x| ^ k ≤
        ∏ j ∈ Finset.range N, (1 + |x| ^ (j + 1)) := by
      rw [← eval_QPoly_real N |x|]
      have hsub : N ≤ N * (N + 1) / 2 + 1 := by
        have hmul : 2 * N ≤ N * (N + 1) + 2 := by
          cases N with
          | zero => simp
          | succ k => nlinarith
        calc
          N = (2 * N) / 2 := by omega
          _ ≤ (N * (N + 1) + 2) / 2 := Nat.div_le_div_right hmul
          _ = N * (N + 1) / 2 + 1 := by omega
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
        fun _ _ _ ↦ by positivity
    have hprod_exp : ∏ j ∈ Finset.range N, (1 + |x| ^ (j + 1)) ≤
        Real.exp (∑ j ∈ Finset.range N, |x| ^ (j + 1)) :=
      Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity
    have hgeom : ∑ j ∈ Finset.range N, |x| ^ (j + 1) ≤ |x| / (1 - |x|) := by
      have hsg : Summable fun j : ℕ ↦ |x| ^ (j + 1) :=
        ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left |x|).congr
          fun j ↦ by rw [pow_succ']
      have hts : ∑' j : ℕ, |x| ^ (j + 1) = |x| / (1 - |x|) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg x) hx, div_eq_mul_inv]
      exact hts ▸ hsg.sum_le_tsum _ fun _ _ ↦ by positivity
    exact hst ▸ hle_tot.trans (hprod_exp.trans (Real.exp_le_exp.mpr hgeom))
  refine hsum_abs.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

/-- `HasSum` representation of `QReal x` on `|x| < 1`. -/
theorem hasSum_QReal {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (qSeq k : ℝ) * x ^ k) (QReal x) :=
  (summable_qSeq_mul_pow hx).hasSum

/-- Summability of `r(k) x^k` for `|x| < 1`. -/
theorem summable_rSeq_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ (rSeq k : ℝ) * x ^ k := by
  refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hr0 : 0 ≤ (rSeq k : ℝ) := Rat.cast_nonneg.mpr (rSeq_nonneg k)
  have hr1 : (rSeq k : ℝ) ≤ 1 := by exact_mod_cast rSeq_le_one k
  rw [abs_of_nonneg hr0]
  exact mul_le_of_le_one_left (by positivity) hr1

/-- `HasSum` representation of `RReal x` on `|x| < 1`. -/
theorem hasSum_RReal {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (rSeq k : ℝ) * x ^ k) (RReal x) :=
  (summable_rSeq_mul_pow hx).hasSum

private theorem summable_pow_div_nat_add_one {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ x ^ (k + 1) / (k + 1 : ℝ) := by
  refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun k ↦ ?_
  have hk_pos : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_pos]
  have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
  calc
    |x| ^ (k + 1) / (k + 1 : ℝ) ≤ |x| ^ (k + 1) := div_le_self (by positivity) h1
    _ ≤ |x| ^ k := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hx.le

/-- On `|x| < 1`, each factor `1 + x ^ (k + 1) / (k + 1)` is strictly positive. -/
theorem one_add_pow_div_pos {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    0 < 1 + x ^ (k + 1) / (k + 1 : ℝ) := by
  have hlt : |x ^ (k + 1) / (k + 1 : ℝ)| < 1 := by
    have hk_pos : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    rw [abs_div, abs_pow, abs_of_nonneg hk_pos]
    have hpow : |x| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg x) hx (Nat.succ_ne_zero k)
    have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
    exact (div_le_self (by positivity) h1).trans_lt hpow
  linarith [(abs_lt.mp hlt).1]

/-- On `|x| < 1`, each factor `1 + x ^ (k + 1)` is strictly positive. -/
theorem one_add_pow_pos {x : ℝ} (hx : |x| < 1) (k : ℕ) : 0 < 1 + x ^ (k + 1) := by
  have hlt : |x ^ (k + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (Nat.succ_ne_zero k)
  linarith [(abs_lt.mp hlt).1]

/-- Infinite product representation of `QReal x` on `|x| < 1`: `∏_{k=1}^∞ (1 + x^k) = Q(x)`. -/
theorem hasProd_QReal {x : ℝ} (hx : |x| < 1) :
    HasProd (fun k : ℕ ↦ 1 + x ^ (k + 1)) (QReal x) := by
  have hsum_pow : Summable fun k : ℕ ↦ x ^ (k + 1) := by
    have hbase : Summable fun k : ℕ ↦ x ^ k :=
      summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx)
    simpa [pow_succ'] using hbase.mul_left x
  have hmult : Multipliable fun k : ℕ ↦ 1 + x ^ (k + 1) :=
    Real.multipliable_one_add_of_summable hsum_pow
  have hbound : Summable fun k : ℕ ↦ (qSeq k : ℝ) * |x| ^ k :=
    summable_qSeq_mul_pow (x := |x|) (by simpa using hx)
  have htann : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (qFiniteSeq n k : ℝ) * x ^ k)
      atTop (𝓝 (QReal x)) := by
    rw [QReal_def]
    refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_)
      (Eventually.of_forall fun n k ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [qFiniteSeq_eq_qSeq_of_le hn]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast qFiniteSeq_le_qSeq n k) (by positivity)
  have htann' : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 + x ^ (k + 1)))
      atTop (𝓝 (QReal x)) :=
    htann.congr fun n ↦ (hasSum_qFiniteSeq_mul_pow n x).tsum_eq
  have heq : (∏' k : ℕ, (1 + x ^ (k + 1))) = QReal x :=
    tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat htann'
  exact heq ▸ hmult.hasProd

/-- Analytic product identity `Q(x) = ∏_{k=1}^∞ (1 + x^k)` on `|x| < 1`. -/
theorem QReal_eq_tprod {x : ℝ} (hx : |x| < 1) :
    QReal x = ∏' k : ℕ, (1 + x ^ (k + 1)) :=
  (hasProd_QReal hx).tprod_eq.symm

/-- Strict positivity `0 < Q(x)` on `|x| < 1`. -/
theorem QReal_pos {x : ℝ} (hx : |x| < 1) : 0 < QReal x := by
  have hsum_pow : Summable fun k : ℕ ↦ x ^ (k + 1) := by
    have hbase : Summable fun k : ℕ ↦ x ^ k :=
      summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx)
    simpa [pow_succ'] using hbase.mul_left x
  have hlog := Real.summable_log_one_add_of_summable hsum_pow
  rw [QReal_eq_tprod hx, ← Real.rexp_tsum_eq_tprod (one_add_pow_pos hx) hlog]
  exact Real.exp_pos _

/-- Infinite product representation of `RReal x` on `|x| < 1`:
`∏_{k=1}^∞ (1 + x^k / k) = R(x)`. -/
theorem hasProd_RReal {x : ℝ} (hx : |x| < 1) :
    HasProd (fun k : ℕ ↦ 1 + x ^ (k + 1) / (k + 1 : ℝ)) (RReal x) := by
  have hmult : Multipliable fun k : ℕ ↦ 1 + x ^ (k + 1) / (k + 1 : ℝ) :=
    Real.multipliable_one_add_of_summable (summable_pow_div_nat_add_one hx)
  have htann : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (rFiniteSeq n k : ℝ) * x ^ k)
      atTop (𝓝 (RReal x)) := by
    rw [RReal_def]
    refine tendsto_tsum_of_dominated_convergence
      (summable_geometric_of_lt_one (abs_nonneg x) hx) (fun k ↦ ?_)
      (Eventually.of_forall fun n k ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [rFiniteSeq_eq_rSeq_of_le hn]
    · rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hr0 : 0 ≤ (rFiniteSeq n k : ℝ) := Rat.cast_nonneg.mpr (rFiniteSeq_nonneg n k)
      have hr1 : (rFiniteSeq n k : ℝ) ≤ 1 := by exact_mod_cast rFiniteSeq_le_one n k
      rw [abs_of_nonneg hr0]
      exact mul_le_of_le_one_left (by positivity) hr1
  have htann' : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 + x ^ (k + 1) / (k + 1 : ℝ)))
      atTop (𝓝 (RReal x)) :=
    htann.congr fun n ↦ (hasSum_rFiniteSeq_mul_pow n x).tsum_eq
  have heq : (∏' k : ℕ, (1 + x ^ (k + 1) / (k + 1 : ℝ))) = RReal x :=
    tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat htann'
  exact heq ▸ hmult.hasProd

/-- Analytic product identity `R(x) = ∏_{k=1}^∞ (1 + x^k / k)` on `|x| < 1`. -/
theorem RReal_eq_tprod {x : ℝ} (hx : |x| < 1) :
    RReal x = ∏' k : ℕ, (1 + x ^ (k + 1) / (k + 1 : ℝ)) :=
  (hasProd_RReal hx).tprod_eq.symm

/-- Strict positivity `0 < R(x)` on `|x| < 1`. -/
theorem RReal_pos {x : ℝ} (hx : |x| < 1) : 0 < RReal x := by
  have hlog := Real.summable_log_one_add_of_summable (summable_pow_div_nat_add_one hx)
  rw [RReal_eq_tprod hx, ← Real.rexp_tsum_eq_tprod (one_add_pow_div_pos hx) hlog]
  exact Real.exp_pos _

/-- Logarithm identity `\ln R(x) = ∑_{k=1}^∞ \ln(1 + x^k / k)` on `|x| < 1`. -/
theorem log_RReal_eq_tsum_log {x : ℝ} (hx : |x| < 1) :
    Real.log (RReal x) = ∑' k : ℕ, Real.log (1 + x ^ (k + 1) / (k + 1 : ℝ)) := by
  have hlog := Real.summable_log_one_add_of_summable (summable_pow_div_nat_add_one hx)
  rw [RReal_eq_tprod hx, ← Real.rexp_tsum_eq_tprod (one_add_pow_div_pos hx) hlog, Real.log_exp]

/-! ### Polylogarithm Expansion of `\ln R(x)` -/

/-- Real polylogarithm `Li_s(x) = ∑_{k=1}^∞ x^k / k^s` for integer weight `s : ℕ`. -/
noncomputable def realPolylog (s : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ (k + 1) / ((k + 1 : ℝ) ^ s)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.realPolylog`. -/
theorem realPolylog_def (s : ℕ) (x : ℝ) :
    realPolylog s x = ∑' k : ℕ, x ^ (k + 1) / ((k + 1 : ℝ) ^ s) :=
  rfl

/-- Vanishing `Li_s(0) = 0`. -/
@[simp, grind =]
theorem realPolylog_zero (s : ℕ) : realPolylog s 0 = 0 := by
  simp [realPolylog_def]

/-- Summability of the defining series of `realPolylog s x` on `|x| < 1`. -/
theorem summable_realPolylog_term (s : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℝ) ^ s) := by
  refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun k ↦ ?_
  have hk_pos : (0 : ℝ) ≤ (k + 1 : ℝ) ^ s := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_pos]
  have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ s := one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
  calc
    |x| ^ (k + 1) / (k + 1 : ℝ) ^ s ≤ |x| ^ (k + 1) := div_le_self (by positivity) h1
    _ ≤ |x| ^ k := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hx.le

/-- `HasSum` representation of `realPolylog s x` on `|x| < 1`. -/
theorem hasSum_realPolylog (s : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℝ) ^ s)) (realPolylog s x) :=
  (summable_realPolylog_term s hx).hasSum

/-- Agreement between `realPolylog s x` and `(Complex.polylog s x).re` on `|x| < 1`. -/
theorem realPolylog_eq_complex_re (s : ℕ) {x : ℝ} (hx : |x| < 1) :
    realPolylog s x = (Complex.polylog (s : ℂ) (x : ℂ)).re := by
  have hx' : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hre := Complex.reCLM.hasSum (Complex.hasSum_polylog (s : ℂ) hx')
  have hterm : (fun k : ℕ ↦ Complex.reCLM ((x : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ (s : ℂ)))) =
      fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℝ) ^ s) := by
    ext k
    change (((x : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ (s : ℂ))).re) = _
    rw [Complex.cpow_natCast]
    have hcast : (((x ^ (k + 1) / ((k + 1 : ℝ) ^ s) : ℝ) : ℂ)) =
        (x : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ s) := by push_cast; rfl
    rw [← hcast, Complex.ofReal_re]
  rw [hterm] at hre
  exact (hasSum_realPolylog s hx).unique hre

/-- Weight-one polylogarithm identity `Li_1(x) = -\ln(1 - x)` on `|x| < 1`. -/
theorem realPolylog_one_eq {x : ℝ} (hx : |x| < 1) :
    realPolylog 1 x = -Real.log (1 - x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have h' : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℝ) ^ 1)) (-Real.log (1 - x)) := by
    simpa [pow_one] using h
  exact (hasSum_realPolylog 1 hx).unique h'

/-- At `x = 1` and `k ≥ 0`, `Li_{k+2}(1) = \mathrm{Re}\,\zeta(k + 2)`. -/
theorem realPolylog_add_two_one (k : ℕ) :
    realPolylog (k + 2) 1 = (riemannZeta ((k + 2 : ℕ) : ℂ)).re := by
  rw [realPolylog_def, ← Harmonic.tsum_one_div_nat_add_one_pow (n := k + 2) (by omega)]
  exact tsum_congr fun n ↦ by simp

private noncomputable def logDoubleTerm (x : ℝ) (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ m / (m + 1 : ℝ) * (x ^ (k + 1) / (k + 1 : ℝ)) ^ (m + 1)

private theorem norm_logDoubleTerm_le (x : ℝ) (m k : ℕ) :
    ‖logDoubleTerm x m k‖ ≤ (|x| ^ (m + 1)) ^ (k + 1) := by
  have hm_pos : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
  have hk_pos : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
  have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
  rw [Real.norm_eq_abs, logDoubleTerm, abs_mul, abs_div, abs_pow, hneg1, one_pow,
    abs_of_nonneg hm_pos, abs_pow, abs_div, abs_pow, abs_of_nonneg hk_pos]
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [m.cast_nonneg (α := ℝ)]
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
  calc
    1 / (m + 1 : ℝ) * (|x| ^ (k + 1) / (k + 1 : ℝ)) ^ (m + 1)
        ≤ 1 * (|x| ^ (k + 1)) ^ (m + 1) :=
      mul_le_mul (div_le_one_of_le₀ hm1 (by positivity))
        (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hk1) _)
        (by positivity) zero_le_one
    _ = (|x| ^ (m + 1)) ^ (k + 1) := by rw [one_mul, ← pow_mul, mul_comm, pow_mul]

private theorem summable_norm_logDoubleTerm {x : ℝ} (hx : |x| < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖logDoubleTerm x p.1 p.2‖ := by
  have hrow : ∀ m : ℕ, Summable fun k : ℕ ↦ ‖logDoubleTerm x m k‖ := fun m ↦ by
    have hpow : |x| ^ (m + 1) < 1 := pow_lt_one₀ (abs_nonneg x) hx (Nat.succ_ne_zero m)
    refine ((summable_geometric_of_lt_one (by positivity) hpow).mul_left
      (|x| ^ (m + 1))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    exact (norm_logDoubleTerm_le x m k).trans_eq (by rw [pow_succ'])
  have hcol : Summable fun m : ℕ ↦ ∑' k : ℕ, ‖logDoubleTerm x m k‖ := by
    refine ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left
      (|x| / (1 - |x|))).of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hpow : |x| ^ (m + 1) < 1 := pow_lt_one₀ (abs_nonneg x) hx (Nat.succ_ne_zero m)
    have hg : Summable fun k : ℕ ↦ (|x| ^ (m + 1)) ^ (k + 1) :=
      ((summable_geometric_of_lt_one (by positivity) hpow).mul_left (|x| ^ (m + 1))).congr
        fun k ↦ (pow_succ' (|x| ^ (m + 1)) k).symm
    have hsum_le : ∑' k : ℕ, ‖logDoubleTerm x m k‖ ≤ ∑' k : ℕ, (|x| ^ (m + 1)) ^ (k + 1) :=
      (hrow m).tsum_le_tsum (norm_logDoubleTerm_le x m) hg
    have hts : ∑' k : ℕ, (|x| ^ (m + 1)) ^ (k + 1) =
        |x| ^ (m + 1) / (1 - |x| ^ (m + 1)) := by
      simp_rw [pow_succ' (|x| ^ (m + 1))]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hpow, div_eq_mul_inv]
    rw [hts] at hsum_le
    have hden : 1 - |x| ≤ 1 - |x| ^ (m + 1) := by
      have : |x| ^ (m + 1) ≤ |x| := by
        simpa using pow_le_pow_of_le_one (abs_nonneg x) hx.le (Nat.succ_pos m)
      linarith
    calc
      ∑' k : ℕ, ‖logDoubleTerm x m k‖ ≤ |x| ^ (m + 1) / (1 - |x| ^ (m + 1)) := hsum_le
      _ ≤ |x| ^ (m + 1) / (1 - |x|) := div_le_div_of_nonneg_left (by positivity) (by linarith) hden
      _ = |x| / (1 - |x|) * |x| ^ m := by rw [pow_succ']; ring
  exact (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow, hcol⟩

private theorem summable_logDoubleTerm {x : ℝ} (hx : |x| < 1) :
    Summable fun p : ℕ × ℕ ↦ logDoubleTerm x p.1 p.2 :=
  (summable_norm_logDoubleTerm hx).of_norm

private theorem tsum_logDoubleTerm_left {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    ∑' m : ℕ, logDoubleTerm x m k = Real.log (1 + x ^ (k + 1) / (k + 1 : ℝ)) := by
  let y : ℝ := x ^ (k + 1) / (k + 1 : ℝ)
  have hy : |-y| < 1 := by
    have hk_pos : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    rw [abs_neg, abs_div, abs_pow, abs_of_nonneg hk_pos]
    have hpow : |x| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg x) hx (Nat.succ_ne_zero k)
    have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
    exact (div_le_self (by positivity) h1).trans_lt hpow
  have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one hy).mul_left (-1 : ℝ)
  have heq : (fun m : ℕ ↦ -1 * ((-y) ^ (m + 1) / (m + 1 : ℝ))) = fun m ↦ logDoubleTerm x m k := by
    ext m
    rw [logDoubleTerm, neg_pow, pow_succ (-1 : ℝ) m]
    dsimp only [y]
    ring
  have hlog : -1 * (-Real.log (1 - (-y))) = Real.log (1 + y) := by ring_nf
  rw [heq, hlog] at hsum
  exact hsum.tsum_eq

private theorem tsum_logDoubleTerm_right (x : ℝ) (m : ℕ) :
    ∑' k : ℕ, logDoubleTerm x m k =
      (-1 : ℝ) ^ m / (m + 1 : ℝ) * realPolylog (m + 1) (x ^ (m + 1)) := by
  have hrew : (fun k : ℕ ↦ logDoubleTerm x m k) = fun k : ℕ ↦
      ((-1 : ℝ) ^ m / (m + 1 : ℝ)) * ((x ^ (m + 1)) ^ (k + 1) / ((k + 1 : ℝ) ^ (m + 1))) := by
    ext k
    rw [logDoubleTerm, div_pow, ← pow_mul, mul_comm (k + 1) (m + 1), pow_mul]
  rw [hrew, tsum_mul_left, realPolylog_def]

/-- Mercator / polylogarithm series expansion for `\ln R(x)` on `|x| < 1`:
`\ln R(x) = ∑_{m=0}^\infty \frac{(-1)^m}{m+1} \mathrm{Li}_{m+1}(x^{m+1})`. -/
theorem log_RReal_eq_tsum_realPolylog {x : ℝ} (hx : |x| < 1) :
    Real.log (RReal x) =
      ∑' m : ℕ, (-1 : ℝ) ^ m / (m + 1 : ℝ) * realPolylog (m + 1) (x ^ (m + 1)) := by
  rw [log_RReal_eq_tsum_log hx]
  simp_rw [← tsum_logDoubleTerm_left hx, ← tsum_logDoubleTerm_right x]
  have hcomm : Summable (Function.uncurry (logDoubleTerm x)) := summable_logDoubleTerm hx
  exact Summable.tsum_comm (f := logDoubleTerm x) hcomm

/-- Polylogarithm expansion for `\ln R(x)` on `|x| < 1` via `Complex.polylog`. -/
theorem log_RReal_eq_tsum_polylog {x : ℝ} (hx : |x| < 1) :
    Real.log (RReal x) =
      ∑' m : ℕ, (-1 : ℝ) ^ m / (m + 1 : ℝ) *
        (Complex.polylog (m + 1 : ℂ) ((x : ℂ) ^ (m + 1))).re := by
  rw [log_RReal_eq_tsum_realPolylog hx]
  refine tsum_congr fun m ↦ ?_
  have hm_lt : |x ^ (m + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (Nat.succ_ne_zero m)
  rw [realPolylog_eq_complex_re (m + 1) hm_lt]
  push_cast
  rfl

/-- Summability of the polylogarithm series in `log_RReal_eq_tsum_realPolylog` on `|x| < 1`. -/
theorem summable_log_RReal_realPolylog {x : ℝ} (hx : |x| < 1) :
    Summable fun m : ℕ ↦ (-1 : ℝ) ^ m / (m + 1 : ℝ) * realPolylog (m + 1) (x ^ (m + 1)) := by
  simp_rw [← tsum_logDoubleTerm_right x]
  exact (summable_logDoubleTerm hx).prod

/-! ### Zeta Correction `\Delta` and Limit Constant `C` -/

/-- Zeta correction constant `\Delta = ∑_{k=0}^\infty \frac{(-1)^k}{k + 2} (\zeta(k + 2) - 1)`. -/
noncomputable def deltaConst : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.deltaConst`. -/
theorem deltaConst_def :
    deltaConst =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) :=
  rfl

/-- Tail series `ζ(k) - 1 = ∑_{n=0}^\infty 1 / (n + 2)^k` for `k ≥ 2`. -/
theorem hasSum_riemannZeta_re_sub_one {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ k) ((riemannZeta (k : ℂ)).re - 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Harmonic.hasSum_one_div_nat_add_one_pow hk)
  simpa [Finset.sum_range_one, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

/-- Strict positivity `1 < Re ζ(k)` for `k ≥ 2`. -/
theorem riemannZeta_nat_re_sub_one_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (riemannZeta (k : ℂ)).re - 1 := by
  have hs := hasSum_riemannZeta_re_sub_one hk
  rw [← hs.tsum_eq]
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 2) ^ k) ?_
  exact hs.summable.le_tsum 0 fun _ _ ↦ by positivity

/-- Geometric halving bound `ζ(k + 3) - 1 ≤ (1 / 2) * (ζ(k + 2) - 1)` for `k : ℕ`. -/
theorem riemannZeta_succ_re_sub_one_le (k : ℕ) :
    (riemannZeta ((k + 3 : ℕ) : ℂ)).re - 1 ≤
      (1 / 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) := by
  have h1 := hasSum_riemannZeta_re_sub_one (k := k + 3) (by omega)
  have h2 := (hasSum_riemannZeta_re_sub_one (k := k + 2) (by omega)).mul_left (1 / 2 : ℝ)
  refine hasSum_le (fun n ↦ ?_) h1 h2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
  have hpow : (2 : ℝ) * ((n : ℝ) + 2) ^ (k + 2) ≤ ((n : ℝ) + 2) ^ (k + 3) := by
    calc
      (2 : ℝ) * ((n : ℝ) + 2) ^ (k + 2)
          ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ (k + 2) :=
        mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = ((n : ℝ) + 2) ^ (k + 3) := (pow_succ' _ _).symm
  calc
    1 / ((n : ℝ) + 2) ^ (k + 3)
        ≤ 1 / (2 * ((n : ℝ) + 2) ^ (k + 2)) :=
      one_div_le_one_div_of_le (by positivity) hpow
    _ = (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2) ^ (k + 2)) := by field_simp

/-- Rapid geometric convergence bound `ζ(k + 2) - 1 ≤ (1 / 2)^k * (ζ(2) - 1)` for `k : ℕ`. -/
theorem riemannZeta_nat_re_sub_one_le_two_pow (k : ℕ) :
    (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 ≤
      (1 / 2 : ℝ) ^ k * ((riemannZeta 2).re - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (riemannZeta ((k + 1 + 2 : ℕ) : ℂ)).re - 1
          = (riemannZeta ((k + 3 : ℕ) : ℂ)).re - 1 := by ring_nf
      _ ≤ (1 / 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) :=
        riemannZeta_succ_re_sub_one_le k
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ((riemannZeta 2).re - 1)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) * ((riemannZeta 2).re - 1) := by rw [pow_succ']; ring

/-- Rapid convergence `Re ζ(k) → 1` as `k → ∞`. -/
theorem tendsto_riemannZeta_nat_re_atTop :
    Tendsto (fun k : ℕ ↦ (riemannZeta (k : ℂ)).re) atTop (𝓝 1) := by
  have hshift : Tendsto (fun k : ℕ ↦ (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (riemannZeta_nat_re_sub_one_pos (by omega)).le)
      riemannZeta_nat_re_sub_one_le_two_pow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ((riemannZeta 2).re - 1)
  have hadd : Tendsto (fun k : ℕ ↦ (riemannZeta ((k + 2 : ℕ) : ℂ)).re) atTop (𝓝 1) := by
    simpa using hshift.add_const 1
  exact (tendsto_add_atTop_iff_nat 2).mp hadd

/-- Strict antitonicity of `(ζ(k + 2) - 1) / (k + 2)`. -/
theorem strictAnti_zeta_sub_one_div :
    StrictAnti fun k : ℕ ↦ ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) / (k + 2 : ℝ) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have h0 : 0 < (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 :=
    riemannZeta_nat_re_sub_one_pos (by omega)
  have hhalf : (riemannZeta ((k + 3 : ℕ) : ℂ)).re - 1 ≤
      (1 / 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) :=
    riemannZeta_succ_re_sub_one_le k
  have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hnum : (riemannZeta ((k + 1 + 2 : ℕ) : ℂ)).re - 1 <
      (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 := by
    rw [show k + 1 + 2 = k + 3 by omega]
    linarith
  have hden : (k + 2 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
  calc
    ((riemannZeta ((k + 1 + 2 : ℕ) : ℂ)).re - 1) / (((k + 1 : ℕ) : ℝ) + 2)
        < ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) / (((k + 1 : ℕ) : ℝ) + 2) :=
      div_lt_div_of_pos_right hnum (by positivity)
    _ < ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) / (k + 2 : ℝ) :=
      div_lt_div_of_pos_left h0 hk_pos hden

/-- Absolute summability of the series defining `deltaConst`. -/
theorem summable_norm_deltaConst_term :
    Summable fun k : ℕ ↦
      ‖(-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1)‖ := by
  have hg : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ((riemannZeta 2).re - 1) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
  refine hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (by positivity), abs_of_nonneg (riemannZeta_nat_re_sub_one_pos (by omega)).le]
  have hk1 : (1 : ℝ) ≤ (k + 2 : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
  calc
    1 / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1)
        ≤ 1 * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) :=
      mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hk1 (by positivity))
        (riemannZeta_nat_re_sub_one_pos (by omega)).le
    _ ≤ (1 / 2 : ℝ) ^ k * ((riemannZeta 2).re - 1) := by
      rw [one_mul]; exact riemannZeta_nat_re_sub_one_le_two_pow k

/-- Summability of the series defining `deltaConst`. -/
theorem summable_deltaConst_term :
    Summable fun k : ℕ ↦
      (-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) :=
  summable_norm_deltaConst_term.of_norm

/-- Strict positivity `0 < deltaConst`. -/
theorem deltaConst_pos : 0 < deltaConst := by
  let u : ℕ → ℝ := fun k ↦ ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) / (k + 2 : ℝ)
  have hsum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * u k) deltaConst := by
    rw [deltaConst_def]
    simpa only [u, div_mul_eq_mul_div, mul_div_assoc] using summable_deltaConst_term.hasSum
  have hle := strictAnti_zeta_sub_one_div.antitone.alternating_series_le_tendsto
    hsum.tendsto_sum_nat 1
  have hu : 0 < u 0 - u 1 := sub_pos.mpr (strictAnti_zeta_sub_one_div zero_lt_one)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
    pow_one, neg_one_mul, ← sub_eq_add_neg] at hle
  linarith

/-- The asymptotic limit constant `C = 2 / e^{1 + Δ}`. -/
noncomputable def asymptoticC : ℝ :=
  2 / Real.exp (1 + deltaConst)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.asymptoticC`. -/
theorem asymptoticC_def : asymptoticC = 2 / Real.exp (1 + deltaConst) :=
  rfl

/-- Strict positivity `0 < C`. -/
theorem asymptoticC_pos : 0 < asymptoticC := by
  rw [asymptoticC_def]
  positivity

/-- Logarithm identity `\ln C = -\Delta + \ln 2 - 1`. -/
theorem log_asymptoticC : Real.log asymptoticC = -deltaConst + Real.log 2 - 1 := by
  rw [asymptoticC_def, Real.log_div two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
  ring

end Papers.arxiv_1904_07808
