module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02376.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantile Inverse Optimization: Solution Structure, MIP Reformulation, and Big-M Bounds

Formalizes structural results, the `IO_mip` reformulation (Eq. (6)), Big-$M$ derivations
(Appendix A.2), minimum-threshold problem `(10)` (Appendix A.1), and extensions (Appendix A.5)
from Zahed Shahmoradi and Taewoo Lee (*Quantile Inverse Optimization: Improving Stability in
Inverse Linear Programming*, `arXiv:1908.02376v2`, `DOI:10.1287/opre.2021.2143`).

## Main declarations

- **Hyperplane structure & Algorithm 1 (`prop:IO1`, `alg:IO1`, `lemma:Feasible_conic`)**:
  `exists_row_isQIOFeasible`, `exists_row_mem_qioCostSet`, `algIO1Support`, `algIO1Rows`,
  `algIO1Output`, `algIO1Output_eq_qioCostSet_inter_range`,
  `algIO1Output_nonempty_iff_isQIOProblemFeasible`, `mem_qioCostSet_of_conicHull`.
- **MIP equivalence & repairs (`prop:IO_mip`, `remark:IO_mip`, `L720`)**:
  `mem_qioCostSet_iff_mem_ioMipCostSet`, `ioMipCostSet_eq_qioCostSet`,
  `iUnion_freeIneqOptSet_qioCostSet_eq_ioMipConicSet_sdiff_zero`,
  `remark_io_mip_counterexample`, `L720_argmin_counterexample`.
- **Forward-stability bound (`prop:FS_bound_E`)**:
  `prop_FS_bound_E_counterexample`, `prop_FS_bound_E_repaired`.
- **Minimum-threshold problem `(10)` (`prop:IO1_minE`)**:
  `exists_qioMinTauOptimal_of_feasible`, `prop_IO1_minE`.
- **Appendix A.2 Big-$M$ constants (`appx:Big-M`)**: `pointMaxInfDist`,
  `pointMaxInfDist_eq_iSup_two_n`, `bigM2TopFormula`, `isValidBigM2_top_of_bigM2TopFormula`,
  `fin2_bigM2TopFormula_fails_for_l1`, `bigM2LpFormula`, `isValidBigM2_of_bigM2LpFormula`,
  `bigM1Formula`, `isValidBigM1_of_bigM1Formula`, `reducedMipBigMFormula`,
  `le_b_add_reducedMipBigMFormula`.
- **Appendix A.5 extensions (`appx:Extensions`)**: `IsConstrainedCostMQIOFeasible`,
  `isConstrainedCostMQIOFeasible_sound`, `constrainedCostMQIO_zero_rhs_iff`,
  `constrainedCostMQIO_support_iff`, `IsVaryingAMipFeasible`, `isVaryingAMipFeasible_sound`,
  `mem_qioCostSet_varyingB_of_mip`, `mem_qioCostSet_realized_of_uncertainty`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`): Proposition 2 (`prop:IO1`, L637–639, L1671–1676),
  Algorithm 1 (`alg:IO1`, L649–668), Lemma 1 (`lemma:Feasible_conic`, L675–678, L1682–1691),
  Theorem 1 (`prop:IO_mip`, L713–715, L1697–1703), `L720`, Corollary 1 (`remark:IO_mip`,
  L722–725), Proposition 4 (`prop:FS_bound_E`, L754–756, L1781–1785), Proposition 9
  (`prop:IO1_minE`, L1356–1360, L1862–1872), Appendix A.2 (`appx:Big-M`, L1371–1388), and
  Appendix A.5 (`appx:Extensions`, L1454–1473).

## Formalization notes

Four discrepancies are documented with counterexamples and repairs in `README.md`:
`remark_io_mip_counterexample` (`0 ∈ C_MIP` vs `‖c‖_p = 1`), `L720_argmin_counterexample`
(`argmin FO(0)` interior points), `prop_FS_bound_E_counterexample` (`n` dependent facets in
`ℝ^4`), and `fin2_bigM2TopFormula_fails_for_l1` (`M₂ = max_k d_k` fails for `ℓ = 1` at `τ = 0`).
In addition, `exists_qioMinTauOptimal_of_feasible` includes the boundary guard `0 < θ` for
Proposition 9 (Eq. (10)).
-/

public section

namespace Papers.arxiv_1908_02376

open scoped Matrix
open LinearProgramming

/-! ### Internal helpers -/

section Helpers

private lemma transpose_mulVec_single {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (i : m) : Aᵀ *ᵥ Pi.single i (1 : ℝ) = A i := by
  ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma single_one_nonneg {m : Type*} [DecidableEq m] (i j : m) :
    0 ≤ (Pi.single i (1 : ℝ) : m → ℝ) j := by
  rw [Pi.single_apply]; split_ifs <;> norm_num

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) : (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

private lemma sum_binary_eq_card_filter {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i, Optimization.IsBinary (u i)) :
    ∑ i : ι, u i =
      ((@Finset.filter ι (fun i ↦ u i = 1) (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ u i = 1
  have hEq : ∀ i : ι, u i = if i ∈ S then 1 else 0 := fun i ↦ by
    rcases (Optimization.isBinary_iff _).mp (hu i) with h | h <;> simp [S, h]
  rw [Finset.sum_congr rfl fun i _ ↦ hEq i]; simp [S]

private lemma ne_zero_of_norm_toLp_eq_one {n : Type*} [Fintype n] {p : ENNReal} [Fact (1 ≤ p)]
    {c : n → ℝ} (hnorm : ‖WithLp.toLp p c‖ = 1) : c ≠ 0 := fun h0 ↦ by
  rw [h0, WithLp.toLp_zero, norm_zero] at hnorm; norm_num at hnorm

private lemma norm_toLp_pos_of_ne_zero {n : Type*} [Fintype n] {p : ENNReal} [Fact (1 ≤ p)]
    {c : n → ℝ} (hc0 : c ≠ 0) : 0 < ‖WithLp.toLp p c‖ :=
  norm_pos_iff.mpr fun h0 ↦ hc0 (by
    ext j; simpa using congrArg (fun z : PiLp p (fun _ : n ↦ ℝ) ↦ z.ofLp j) h0)

private lemma unit_smul_mem_conicHull {m n : Type*} [Fintype n] (p : ENNReal) [Fact (1 ≤ p)]
    {A : Matrix m n ℝ} {I : Set m} {c : n → ℝ} (hc0 : c ≠ 0) (hc : c ∈ conicHullOfSet A I) :
    (‖WithLp.toLp p c‖⁻¹ • c) ∈ conicHullOfSet A I ∧
      ‖WithLp.toLp p (‖WithLp.toLp p c‖⁻¹ • c)‖ = 1 := by
  have hpos := norm_toLp_pos_of_ne_zero (p := p) hc0
  let α : ℝ := ‖WithLp.toLp p c‖⁻¹
  have hα : 0 < α := inv_pos.mpr hpos
  refine ⟨by rw [conicHullOfSet_def] at hc ⊢; exact PointedCone.smul_mem _ hα.le hc, ?_⟩
  rw [show WithLp.toLp p (α • c) = α • WithLp.toLp p c from rfl, norm_smul,
    Real.norm_of_nonneg hα.le, inv_mul_cancel₀ hpos.ne']

private lemma exists_pos_of_dual_norm_eq_one {m n : Type*} [Fintype m] [Fintype n]
    {p : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    (hy : IsFreeIneqDualFeasible A c y) (hnorm : ‖WithLp.toLp p c‖ = 1) : ∃ i : m, 0 < y i := by
  have hc0 := ne_zero_of_norm_toLp_eq_one hnorm
  have hy0 : y ≠ 0 := fun h ↦ hc0 (by rw [← hy.transpose_mulVec_eq, h, Matrix.mulVec_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
  exact ⟨i, lt_of_le_of_ne (hy.nonneg i) (Ne.symm hi)⟩

private lemma pos_dual_of_row_nonredundant {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {i : m} {y : m → ℝ} {x : n → ℝ}
    (hnr : IsNonredundantConstraints A b) (hy : IsFreeIneqDualFeasible A (A i) y)
    (hx : IsFreeIneqPrimalFeasible A b x) (heq : (A i) ⬝ᵥ x = b ⬝ᵥ y) : 0 < y i := by
  by_contra hnot
  have hyi0 : y i = 0 := le_antisymm (not_lt.mp hnot) (hy.nonneg i)
  obtain ⟨z, hz_other, hz_lt⟩ := (isNonredundantConstraints_iff.mp hnr) i
  have hlt : b ⬝ᵥ y < b i := calc
    b ⬝ᵥ y = ∑ j : m, y j * b j := by simp [dotProduct, mul_comm]
    _ ≤ ∑ j : m, y j * (A *ᵥ z) j := Finset.sum_le_sum fun j _ ↦ by
      by_cases hj : j = i
      · subst hj; simp [hyi0]
      · exact mul_le_mul_of_nonneg_left (hz_other j hj) (hy.nonneg j)
    _ = (Aᵀ *ᵥ y) ⬝ᵥ z := (dotProduct_transpose_mulVec A y z).symm
    _ = (A i) ⬝ᵥ z := by rw [hy.transpose_mulVec_eq]
    _ < b i := hz_lt
  have hge : b i ≤ b ⬝ᵥ y := by
    have h1 := hx.le_mulVec i; change b i ≤ (A i) ⬝ᵥ x at h1; linarith
  linarith

private lemma freeIneqOptSet_smul_pos {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {c : n → ℝ} {α : ℝ} (hα : 0 < α) :
    freeIneqOptSet A b (α • c) = freeIneqOptSet A b c := by
  ext x
  simp only [mem_freeIneqOptSet_iff, isFreeIneqPrimalOptimal_iff, smul_dotProduct, smul_eq_mul]
  exact and_congr_right fun _ ↦
    ⟨fun h x' hx' ↦ (mul_le_mul_iff_of_pos_left hα).mp (h x' hx'),
     fun h x' hx' ↦ mul_le_mul_of_nonneg_left (h x' hx') hα.le⟩

private lemma norm_toLp_top_le_toLp {n : Type*} [Fintype n]
    (l : ENNReal) [Fact (1 ≤ l)] (v : n → ℝ) : ‖WithLp.toLp ⊤ v‖ ≤ ‖WithLp.toLp l v‖ := by
  rcases isEmpty_or_nonempty n with hEmp | hNe
  · have h0 : WithLp.toLp ⊤ v = 0 := by ext j; exact False.elim (hEmp.false j)
    rw [h0, norm_zero]; exact norm_nonneg _
  · have : Nonempty n := hNe
    rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun j ↦ PiLp.norm_apply_le (WithLp.toLp l v) j

private lemma norm_toLp_le_card_mul_top {n : Type*} [Fintype n]
    (l : ENNReal) [Fact (1 ≤ l)] (v : n → ℝ) :
    ‖WithLp.toLp l v‖ ≤ (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ v‖ := by
  rcases isEmpty_or_nonempty n with hEmp | hNe
  · have h0 : WithLp.toLp l v = 0 := by ext j; exact False.elim (hEmp.false j)
    rw [h0, norm_zero]; positivity
  · have : Nonempty n := hNe
    have hdist := (PiLp.lipschitzWith_toLp l (fun _ : n ↦ ℝ)).dist_le_mul v 0
    rw [show WithLp.toLp l (0 : n → ℝ) = 0 from rfl, dist_zero_right, dist_zero_right] at hdist
    have hv : ‖v‖ ≤ ‖WithLp.toLp ⊤ v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦
      PiLp.norm_apply_le (WithLp.toLp ⊤ v) j
    have h1 : (1 / l : ENNReal) ≤ 1 := by
      simpa [one_div] using ENNReal.inv_le_one.mpr (Fact.out : (1 : ENNReal) ≤ l)
    have hrpow : (Fintype.card n : ℝ) ^ (1 / l).toReal ≤ (Fintype.card n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Fintype.card_pos (α := n)))
        ((ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one)).trans_eq
        (Real.rpow_one _)
    exact hdist.trans (mul_le_mul hrpow hv (norm_nonneg v) (by positivity))

private lemma norm_toLp_two_le_sqrt_card_mul_top {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ v‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ j : n, ‖v j‖ ^ 2 ≤ (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ v‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (WithLp.toLp ⊤ v) j) 2).trans_eq
      (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)])

private lemma abs_dotProduct_le_norm_two {n : Type*} [Fintype n] (a b : n → ℝ) :
    |a ⬝ᵥ b| ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  rw [PiLp.inner_apply] at hcs; simpa [dotProduct, mul_comm] using hcs

private lemma mulVec_sub_le_norm_two_mul {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (i : m) (xk eps : n → ℝ) :
    (A *ᵥ (xk - eps)) i ≤ ‖WithLp.toLp 2 (A i)‖ *
        (‖WithLp.toLp 2 xk‖ + Real.sqrt (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ eps‖) := by
  have hAx : (A *ᵥ (xk - eps)) i = A i ⬝ᵥ xk - A i ⬝ᵥ eps := by rw [← dotProduct_sub]; rfl
  have h1 := (le_abs_self (A i ⬝ᵥ xk)).trans (abs_dotProduct_le_norm_two (A i) xk)
  have h2 := (neg_le_abs (A i ⬝ᵥ eps)).trans (abs_dotProduct_le_norm_two (A i) eps)
  have h3 := mul_le_mul_of_nonneg_left (norm_toLp_two_le_sqrt_card_mul_top eps)
    (norm_nonneg (WithLp.toLp 2 (A i)))
  linarith

private lemma mulVec_sub_le_normA_add_b {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {xk eps : n → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (heps : ‖WithLp.toLp ⊤ eps‖ ≤ R) (i : m) :
    (A *ᵥ (xk - eps)) i - b i ≤ (⨆ j : m, ‖WithLp.toLp 2 (A j)‖) *
        (‖WithLp.toLp 2 xk‖ + Real.sqrt (Fintype.card n : ℝ) * R) + (⨆ j : m, -b j) := by
  have hsupA : ‖WithLp.toLp 2 (A i)‖ ≤ ⨆ j : m, ‖WithLp.toLp 2 (A j)‖ :=
    le_ciSup (f := fun j ↦ ‖WithLp.toLp 2 (A j)‖) (Set.Finite.bddAbove (Set.finite_range _)) i
  have hsupb : -b i ≤ ⨆ j : m, -b j :=
    le_ciSup (f := fun j ↦ -b j) (Set.Finite.bddAbove (Set.finite_range _)) i
  have hAx := (mulVec_sub_le_norm_two_mul A i xk eps).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left heps (Real.sqrt_nonneg _))) (norm_nonneg _))
  have hsec := mul_le_mul_of_nonneg_right hsupA
    (add_nonneg (norm_nonneg (WithLp.toLp 2 xk))
      (mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ)) hR))
  linarith [hAx.trans hsec, hsupb]

private lemma nonempty_facetSet_of_isNonredundant {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hnr : IsNonredundantConstraints A b) (i : m) : (facetSet A b i).Nonempty := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨x1, hx1_other, hx1_lt⟩ := (isNonredundantConstraints_iff.mp hnr) i
  have ha0 : 0 ≤ (A *ᵥ x0) i - b i := sub_nonneg.mpr (hx0.le_mulVec i)
  have ha1 : 0 < b i - (A *ᵥ x1) i := sub_pos.mpr hx1_lt
  have hden : 0 < (A *ᵥ x0) i - (A *ᵥ x1) i := by linarith
  let t := ((A *ᵥ x0) i - b i) / ((A *ᵥ x0) i - (A *ᵥ x1) i)
  have ht0 : 0 ≤ t := div_nonneg ha0 hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - t) * (A *ᵥ x0) i + t * (A *ᵥ x1) i = b i := by
    dsimp [t]; field_simp [hden.ne']; ring
  refine ⟨(1 - t) • x0 + t • x1, mem_facetSet_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hj : j = i
    · subst hj; exact hcomb.ge
    · linarith [mul_le_mul_of_nonneg_left (hx0.le_mulVec j) (sub_nonneg.mpr ht1),
        mul_le_mul_of_nonneg_left (hx1_other j hj) ht0]
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hcomb

private lemma nonneg_iSup_neg_rhs_of_isBounded {m n : Type*} [Finite m] [Fintype n] [Nonempty m]
    {A : Matrix m n ℝ} {b : m → ℝ} (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) : 0 ≤ ⨆ i : m, -b i := by
  by_contra hlt
  have hb_pos : ∀ i : m, 0 < b i := fun i ↦ by
    have hneg := not_le.mp hlt
    linarith [le_ciSup (f := fun j : m ↦ -b j) (Set.Finite.bddAbove (Set.finite_range _)) i]
  obtain ⟨x0, hx0⟩ := hne; obtain ⟨i0⟩ := ‹Nonempty m›
  have hx0_ne : x0 ≠ 0 := fun h0 ↦ by
    have hle := hx0.le_mulVec i0; rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hle
    linarith [hb_pos i0]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ))).mp hbd
  have hnorm_pos : 0 < ‖x0‖ := norm_pos_iff.mpr hx0_ne
  let t := max 1 ((|R| + 1) / ‖x0‖)
  have htx0 : t • x0 ∈ freeIneqFeasibleSet A b := fun i ↦ by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (le_max_left 1 ((|R| + 1) / ‖x0‖)) (hb_pos i).le,
      mul_le_mul_of_nonneg_left (hx0.le_mulVec i) (by positivity : 0 ≤ t)]
  have hleR : ‖t • x0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR htx0
  have hgeR : |R| + 1 ≤ ‖t • x0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 ((|R| + 1) / ‖x0‖)) hnorm_pos.le
    rwa [div_mul_cancel₀ _ hnorm_pos.ne'] at h1
  linarith [le_abs_self R]

private lemma norm_toLp_top_eq {n : Type*} [Fintype n] [Nonempty n] (v : n → ℝ) {r : ℝ}
    (h1 : ∀ j, |v j| ≤ r) (j0 : n) (h2 : |v j0| = r) : ‖WithLp.toLp ⊤ v‖ = r := by
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun j ↦ by simpa [Real.norm_eq_abs] using h1 j) ?_
  have hle := le_ciSup (f := fun j ↦ ‖(WithLp.toLp ⊤ v).ofLp j‖)
    (Set.Finite.bddAbove (Set.finite_range _)) j0
  simpa [Real.norm_eq_abs, h2] using hle

end Helpers

/-! ### Solution structure (`prop:IO1`), Algorithm 1 (`alg:IO1`), and conic sufficiency -/

section AlgIO1AndConic

/-- Solution-level hyperplane representation (`prop:IO1`): if `(c, eps, y, S)` is feasible for
`QIO`, then some constraint row `A i` with `0 < y i` is also feasible for `QIO` with the same
`(eps, S)` and unit dual vector `Pi.single i 1`. -/
theorem exists_row_isQIOFeasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    [DecidableEq m] {p l : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ θ : ℝ} {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ}
    {S : Finset kIdx}
    (hnorm : IsNormalizedRows p A) (hfeas : IsQIOFeasible p l A b xhat τ θ c eps y S) :
    ∃ i : m, 0 < y i ∧ IsQIOFeasible p l A b xhat τ θ (A i) eps (Pi.single i 1) S := by
  obtain ⟨hy, hprimal, hdual, heps, hcard, hcnorm⟩ := isQIOFeasible_iff.mp hfeas
  obtain ⟨i, hyi⟩ := exists_pos_of_dual_norm_eq_one hy hcnorm
  refine ⟨i, hyi, isQIOFeasible_iff.mpr
    ⟨⟨transpose_mulVec_single A i, single_one_nonneg i⟩, hprimal, fun k hk ↦ ?_,
      heps, hcard, (isNormalizedRows_iff.mp hnorm) i⟩⟩
  have hcs := (freeIneq_complementary_slackness_iff (hprimal k hk) hy).mp (hdual k hk) i
  change (A *ᵥ (xhat k - eps k)) i = b ⬝ᵥ Pi.single i 1
  simpa [dotProduct, Pi.single_apply] using
    sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_right hyi.ne')

/-- Row-level feasibility (`prop:IO1`): if `QIO(K, τ, θ)` is feasible, then at least one
normalized constraint row `A i` lies in `qioCostSet`. -/
theorem exists_row_mem_qioCostSet {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ : ℝ} (hnorm : IsNormalizedRows p A) (hfeas : IsQIOProblemFeasible p l A b xhat τ θ) :
    ∃ i : m, A i ∈ qioCostSet p l A b xhat τ θ := by
  classical
  rw [isQIOProblemFeasible_def] at hfeas; obtain ⟨c, hc⟩ := hfeas
  obtain ⟨eps, y, S, hqio⟩ := mem_qioCostSet_iff.mp hc
  obtain ⟨i, -, hrow⟩ := exists_row_isQIOFeasible hnorm hqio
  exact ⟨i, mem_qioCostSet_iff.mpr ⟨eps, Pi.single i 1, S, hrow⟩⟩

/-- Observation subset `S_i` computed by Algorithm 1 (`alg:IO1`) for row `i`: all indices `k` whose
data point `xhat k` is within `ℓ_l`-distance `τ` of `facetSet A b i`. -/
noncomputable def algIO1Support {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ : ℝ) (i : m) :
    Finset kIdx :=
  @Finset.filter kIdx (fun k ↦ ∃ x ∈ facetSet A b i, ‖WithLp.toLp l (xhat k - x)‖ ≤ τ)
    (Classical.decPred _) Finset.univ

lemma algIO1Support_def {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ : ℝ) (i : m) :
    algIO1Support l A b xhat τ i =
      @Finset.filter kIdx (fun k ↦ ∃ x ∈ facetSet A b i, ‖WithLp.toLp l (xhat k - x)‖ ≤ τ)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
lemma mem_algIO1Support_iff {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ : ℝ} {i : m}
    {k : kIdx} :
    k ∈ algIO1Support l A b xhat τ i ↔
      ∃ x ∈ facetSet A b i, ‖WithLp.toLp l (xhat k - x)‖ ≤ τ := by
  rw [algIO1Support_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ k))

/-- Active-row index set `A` returned by Algorithm 1 (`alg:IO1`): all rows `i` with
`θ * K ≤ (algIO1Support ... i).card`. -/
noncomputable def algIO1Rows {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ θ : ℝ) : Finset m :=
  @Finset.filter m
    (fun i ↦ θ * (Fintype.card kIdx : ℝ) ≤ ((algIO1Support l A b xhat τ i).card : ℝ))
    (Classical.decPred _) Finset.univ

lemma algIO1Rows_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ θ : ℝ) :
    algIO1Rows l A b xhat τ θ =
      @Finset.filter m
        (fun i ↦ θ * (Fintype.card kIdx : ℝ) ≤ ((algIO1Support l A b xhat τ i).card : ℝ))
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
lemma mem_algIO1Rows_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ : ℝ} {i : m} :
    i ∈ algIO1Rows l A b xhat τ θ ↔
      θ * (Fintype.card kIdx : ℝ) ≤ ((algIO1Support l A b xhat τ i).card : ℝ) := by
  rw [algIO1Rows_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ i))

/-- Cost-vector set `C = {a^i}_{i ∈ A}` returned by Algorithm 1 (`alg:IO1`). -/
noncomputable def algIO1Output {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ θ : ℝ) :
    Set (n → ℝ) :=
  A '' (algIO1Rows l A b xhat τ θ : Set m)

lemma algIO1Output_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ θ : ℝ) :
    algIO1Output l A b xhat τ θ = A '' (algIO1Rows l A b xhat τ θ : Set m) := by rfl

@[simp]
lemma mem_algIO1Output_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ : ℝ} {c : n → ℝ} :
    c ∈ algIO1Output l A b xhat τ θ ↔ ∃ i ∈ algIO1Rows l A b xhat τ θ, A i = c := by rfl

private lemma subset_algIO1Support_of_pos_dual {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ θ : ℝ} {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ}
    {S : Finset kIdx} {i : m}
    (hqio : IsQIOFeasible p l A b xhat τ θ c eps y S) (hyi : 0 < y i) :
    S ⊆ algIO1Support l A b xhat τ i := fun k hk ↦ by
  obtain ⟨hy, hprimal, hdual, heps, -, -⟩ := isQIOFeasible_iff.mp hqio
  have hcs := (freeIneq_complementary_slackness_iff (hprimal k hk) hy).mp (hdual k hk) i
  have hact : (A *ᵥ (xhat k - eps k)) i = b i :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_right hyi.ne')
  exact mem_algIO1Support_iff.mpr
    ⟨xhat k - eps k, mem_facetSet_iff.mpr ⟨hprimal k hk, hact⟩, by simpa using heps k hk⟩

/-- Every cost vector returned by Algorithm 1 (`alg:IO1`) is inverse-feasible when rows of `A`
are `ℓ_p`-normalized. -/
theorem algIO1Output_subset_qioCostSet {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ : ℝ}
    (hnorm : IsNormalizedRows p A) :
    algIO1Output l A b xhat τ θ ⊆ qioCostSet p l A b xhat τ θ ∩ Set.range A := by
  classical
  rintro c ⟨i, hi, rfl⟩
  refine ⟨mem_qioCostSet_iff.mpr ?_, i, rfl⟩
  rw [Finset.mem_coe, mem_algIO1Rows_iff] at hi
  let S : Finset kIdx := algIO1Support l A b xhat τ i
  have hex : ∀ k : kIdx, k ∈ S → ∃ x ∈ facetSet A b i, ‖WithLp.toLp l (xhat k - x)‖ ≤ τ :=
    fun _ hk ↦ mem_algIO1Support_iff.mp hk
  let eps : kIdx → n → ℝ := fun k ↦ if hk : k ∈ S then xhat k - (hex k hk).choose else 0
  refine ⟨eps, Pi.single i 1, S, isQIOFeasible_iff.mpr
    ⟨⟨transpose_mulVec_single A i, single_one_nonneg i⟩, fun k hk ↦ ?_, fun k hk ↦ ?_,
      fun k hk ↦ by simpa [eps, hk] using (hex k hk).choose_spec.2, hi,
      (isNormalizedRows_iff.mp hnorm) i⟩⟩
  · simpa [eps, hk] using (mem_facetSet_iff.mp (hex k hk).choose_spec.1).1
  · change (A *ᵥ (xhat k - eps k)) i = b ⬝ᵥ Pi.single i 1
    simpa [eps, hk, dotProduct, Pi.single_apply] using
      (mem_facetSet_iff.mp (hex k hk).choose_spec.1).2

/-- Algorithm 1 (`alg:IO1`) exactness: under `IsNormalizedRows p A` and
`IsNonredundantConstraints A b`, the output of Algorithm 1 equals `qioCostSet ∩ Set.range A`. -/
theorem algIO1Output_eq_qioCostSet_inter_range {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ θ : ℝ}
    (hnorm : IsNormalizedRows p A) (hnr : IsNonredundantConstraints A b) :
    algIO1Output l A b xhat τ θ = qioCostSet p l A b xhat τ θ ∩ Set.range A := by
  refine Set.Subset.antisymm (algIO1Output_subset_qioCostSet hnorm) ?_
  rintro c ⟨hc, i, rfl⟩
  obtain ⟨eps, y, S, hqio⟩ := mem_qioCostSet_iff.mp hc
  obtain ⟨hy, hprimal, hdual, -, hcard, -⟩ := isQIOFeasible_iff.mp hqio
  refine ⟨i, Finset.mem_coe.mpr (mem_algIO1Rows_iff.mpr ?_), rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨k0, hk0⟩
  · exact hcard.trans (by simp)
  · have hyi := pos_dual_of_row_nonredundant hnr hy (hprimal k0 hk0) (hdual k0 hk0)
    exact hcard.trans (Nat.cast_le.mpr
      (Finset.card_le_card (subset_algIO1Support_of_pos_dual hqio hyi)))

/-- Algorithm 1 (`alg:IO1`) decision equivalence: `algIO1Output` is nonempty if and only if
`QIO(K, τ, θ)` is feasible. -/
theorem algIO1Output_nonempty_iff_isQIOProblemFeasible {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ : ℝ}
    (hnorm : IsNormalizedRows p A) :
    (algIO1Output l A b xhat τ θ).Nonempty ↔ IsQIOProblemFeasible p l A b xhat τ θ := by
  classical
  rw [isQIOProblemFeasible_def]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, (algIO1Output_subset_qioCostSet hnorm hc).1⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨eps, y, S, hqio⟩ := mem_qioCostSet_iff.mp hc
  obtain ⟨i, hyi, hrow⟩ := exists_row_isQIOFeasible hnorm hqio
  exact ⟨A i, mem_algIO1Output_iff.mpr
    ⟨i, mem_algIO1Rows_iff.mpr ((isQIOFeasible_iff.mp hrow).2.2.2.2.1.trans
      (Nat.cast_le.mpr (Finset.card_le_card (subset_algIO1Support_of_pos_dual hqio hyi)))), rfl⟩⟩

/-- Conic sufficiency (`lemma:Feasible_conic`): if `|S| ≥ θ K`, every `k ∈ S` lies within `τ` of
`⋂ i ∈ Abar, facetSet A b i`, and `c ∈ conicHullOfSet A Abar` satisfies `‖c‖_p = 1`, then
`c ∈ qioCostSet`. -/
theorem mem_qioCostSet_of_conicHull {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ : ℝ} {Abar : Set m} {S : Finset kIdx} {c : n → ℝ}
    (hS : θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ))
    (hxbar : ∀ k ∈ S, ∃ xbar ∈ ⋂ i ∈ Abar, facetSet A b i, ‖WithLp.toLp l (xhat k - xbar)‖ ≤ τ)
    (hc : c ∈ conicHullOfSet A Abar) (hnorm : ‖WithLp.toLp p c‖ = 1) :
    c ∈ qioCostSet p l A b xhat τ θ := by
  classical
  obtain ⟨lam, hlam0, hlamOut, hlamEq⟩ := mem_conicHullOfSet_iff.mp hc
  obtain ⟨i0, hi0_pos⟩ := exists_pos_of_dual_norm_eq_one ⟨hlamEq, hlam0⟩ hnorm
  have hi0 : i0 ∈ Abar := by by_contra hnot; linarith [hlamOut i0 hnot]
  let eps : kIdx → n → ℝ := fun k ↦ if hk : k ∈ S then xhat k - (hxbar k hk).choose else 0
  refine mem_qioCostSet_iff.mpr ⟨eps, lam, S, isQIOFeasible_iff.mpr
    ⟨⟨hlamEq, hlam0⟩, fun k hk ↦ ?_, fun k hk ↦ ?_,
      fun k hk ↦ by simpa [eps, hk] using (hxbar k hk).choose_spec.2, hS, hnorm⟩⟩
  · simpa [eps, hk] using (mem_facetSet_iff.mp (Set.mem_iInter₂.mp
      (hxbar k hk).choose_spec.1 i0 hi0)).1
  · have hmem := (hxbar k hk).choose_spec.1
    have hxk : xhat k - eps k = (hxbar k hk).choose := by simp [eps, hk]
    rw [hxk, ← hlamEq, dotProduct_transpose_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ Abar
    · rw [(mem_facetSet_iff.mp (Set.mem_iInter₂.mp hmem i hi)).2, mul_comm]
    · simp [hlamOut i hi]

end AlgIO1AndConic

/-! ### MIP reformulation (`prop:IO_mip`), Corollary (`remark:IO_mip`), and `L720` -/

section MipEquivalence

/-- MIP cost-set equivalence (`prop:IO_mip`): under `[Fact (1 ≤ p)]`, bounded nonempty
`freeIneqFeasibleSet`, and valid Big-$M$ constants `M₁, M₂`, the QIO inverse-feasible cost set
coincides with the `ℓ_p`-normalized MIP conic cost set `ioMipCostSet`. -/
theorem mem_qioCostSet_iff_mem_ioMipCostSet {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ} {c : n → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2) :
    c ∈ qioCostSet p l A b xhat τ θ ↔ c ∈ ioMipCostSet p l A b xhat τ θ M1 M2 := by
  classical
  obtain ⟨-, hM1_bd⟩ := isValidBigM1_iff.mp hM1
  obtain ⟨-, hM2_bd⟩ := isValidBigM2_iff.mp hM2
  constructor
  · intro hc
    obtain ⟨eps, y, S, hqio⟩ := mem_qioCostSet_iff.mp hc
    obtain ⟨hy, hprimal, hdual, heps, hcard, hnorm⟩ := isQIOFeasible_iff.mp hqio
    have hcs_eq : ∀ {x : n → ℝ} {y0 : m → ℝ}, IsFreeIneqPrimalFeasible A b x →
        IsFreeIneqDualFeasible A c y0 → c ⬝ᵥ x = b ⬝ᵥ y0 → ∀ i, 0 < y0 i → (A *ᵥ x) i = b i :=
      fun hx hy0 hEq i hi ↦ sub_eq_zero.mp ((mul_eq_zero.mp
        ((freeIneq_complementary_slackness_iff hx hy0).mp hEq i)).resolve_right hi.ne')
    obtain ⟨xstar, ystar, hxstar, hystar, hact_star, hact_S⟩ :
        ∃ (xstar : n → ℝ) (ystar : m → ℝ),
          IsFreeIneqPrimalFeasible A b xstar ∧ IsFreeIneqDualFeasible A c ystar ∧
          (∀ i, 0 < ystar i → (A *ᵥ xstar) i = b i) ∧
          (∀ k ∈ S, ∀ i, 0 < ystar i → (A *ᵥ (xhat k - eps k)) i = b i) := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨k0, hk0⟩
      · obtain ⟨xstar, hxstar⟩ := nonempty_freeIneqOptSet_of_nonempty_isBounded c hne hbd
        obtain ⟨ystar, hystar, hEq⟩ :=
          exists_isFreeIneqDualFeasible_of_isFreeIneqPrimalOptimal hxstar
        exact ⟨xstar, ystar, hxstar.1, hystar, hcs_eq hxstar.1 hystar hEq.symm,
          fun _ hk ↦ False.elim (by simp at hk)⟩
      · have hact : ∀ k ∈ S, ∀ i, 0 < y i → (A *ᵥ (xhat k - eps k)) i = b i :=
          fun k hk ↦ hcs_eq (hprimal k hk) hy (hdual k hk)
        exact ⟨xhat k0 - eps k0, y, hprimal k0 hk0, hy, hact k0 hk0, hact⟩
    obtain ⟨i0, hi0⟩ := exists_pos_of_dual_norm_eq_one hystar hnorm
    let v : m → ℝ := fun i ↦ if 0 < ystar i then 1 else 0
    let u : kIdx → ℝ := fun k ↦ if k ∈ S then 1 else 0
    let eps' : kIdx → n → ℝ := fun k ↦ if k ∈ S then eps k else xhat k - xstar
    have hfeas_k : ∀ k, IsFreeIneqPrimalFeasible A b (xhat k - eps' k) := fun k ↦ by
      by_cases hk : k ∈ S <;> [simpa [eps', hk] using hprimal k hk; simpa [eps', hk] using hxstar]
    refine mem_ioMipCostSet_iff.mpr ⟨mem_ioMipConicSet_iff.mpr ⟨v, u, eps',
      isIOMipFeasible_iff.mpr ⟨fun i ↦ by dsimp [v]; split_ifs <;> simp [Optimization.isBinary_iff],
        fun k ↦ by dsimp [u]; split_ifs <;> simp [Optimization.isBinary_iff], fun i k ↦ ?_,
        fun k ↦ ?_, by simpa [u] using hcard⟩,
      ⟨i0, by simp [v, hi0]⟩, ?_⟩, hnorm⟩
    · refine ⟨(hfeas_k k).le_mulVec i, ?_⟩
      by_cases hi : 0 < ystar i
      · have hact : (A *ᵥ (xhat k - eps' k)) i = b i := by
          by_cases hk : k ∈ S <;>
            [simpa [eps', hk] using hact_S k hk i hi; simpa [eps', hk] using hact_star i hi]
        simp [v, hi, hact]
      · simp [v, hi]; linarith [hM1_bd (xhat k - eps' k) (hfeas_k k) i]
    · by_cases hk : k ∈ S <;>
        [simpa [eps', u, hk] using heps k hk; simpa [eps', u, hk] using hM2_bd xstar hxstar k]
    · rw [mem_conicHullOfSet_iff]
      exact ⟨ystar, hystar.nonneg, fun i hi ↦ le_antisymm (not_lt.mp fun hpos ↦ hi
        (by simp [v, hpos])) (hystar.nonneg i), hystar.transpose_mulVec_eq⟩
  · intro hc
    obtain ⟨hc_mip, hnorm⟩ := mem_ioMipCostSet_iff.mp hc
    obtain ⟨v, u, eps, hmip, -, hc_cone⟩ := mem_ioMipConicSet_iff.mp hc_mip
    obtain ⟨hv, hu, hAb, heps, hcard⟩ := isIOMipFeasible_iff.mp hmip
    obtain ⟨y, hy0, hyOut, hyc⟩ := mem_conicHullOfSet_iff.mp hc_cone
    let S : Finset kIdx := Finset.univ.filter fun k ↦ u k = 1
    refine mem_qioCostSet_iff.mpr ⟨eps, y, S, isQIOFeasible_iff.mpr
      ⟨⟨hyc, hy0⟩, fun k _ i ↦ (hAb i k).1, fun k hk ↦ ?_, fun k hk ↦ ?_,
        by rwa [← sum_binary_eq_card_filter u hu], hnorm⟩⟩
    · refine (freeIneq_complementary_slackness_iff (fun i ↦ (hAb i k).1) ⟨hyc, hy0⟩).mpr
        fun i ↦ ?_
      rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
      · simp [hyOut i (by simp [h0])]
      · have hle := (hAb i k).2; rw [h1, sub_self, mul_zero, add_zero] at hle
        simp [le_antisymm hle (hAb i k).1]
    · have hle := heps k; rwa [(Finset.mem_filter.mp hk).2, sub_self, mul_zero, add_zero] at hle

/-- Repaired characterization (`remark:IO_mip`): the `QIO` inverse-feasible cost set equals the
`ℓ_p`-normalized MIP conic cost set `ioMipCostSet` (requiring normalization `‖c‖_p = 1`). -/
theorem ioMipCostSet_eq_qioCostSet {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2) :
    ioMipCostSet p l A b xhat τ θ M1 M2 = qioCostSet p l A b xhat τ θ :=
  Set.ext fun _ ↦ (mem_qioCostSet_iff_mem_ioMipCostSet hbd hne hM1 hM2).symm

/-- Repaired `L720`: the union of forward optimal sets over `qioCostSet` equals the union of
forward optimal sets over nonzero vectors in `ioMipConicSet`. -/
theorem iUnion_freeIneqOptSet_qioCostSet_eq_ioMipConicSet_sdiff_zero {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2) :
    (⋃ c ∈ qioCostSet p l A b xhat τ θ, freeIneqOptSet A b c) =
      ⋃ c ∈ ioMipConicSet l A b xhat τ θ M1 M2 \ {0}, freeIneqOptSet A b c := by
  ext x; simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨hmip, hnorm⟩ := mem_ioMipCostSet_iff.mp
      ((mem_qioCostSet_iff_mem_ioMipCostSet hbd hne hM1 hM2).mp hc)
    exact ⟨c, ⟨hmip, ne_zero_of_norm_toLp_eq_one hnorm⟩, hx⟩
  · rintro ⟨c, ⟨hmip, hc0⟩, hx⟩
    obtain ⟨v, u, eps, hfeas, hvi, hc_cone⟩ := mem_ioMipConicSet_iff.mp hmip
    obtain ⟨hc'_cone, hc'_norm⟩ := unit_smul_mem_conicHull p hc0 hc_cone
    have hc'_qio := (mem_qioCostSet_iff_mem_ioMipCostSet hbd hne hM1 hM2).mpr
      (mem_ioMipCostSet_iff.mpr ⟨mem_ioMipConicSet_iff.mpr ⟨v, u, eps, hfeas, hvi, hc'_cone⟩,
        hc'_norm⟩)
    exact ⟨‖WithLp.toLp p c‖⁻¹ • c, hc'_qio,
      by rwa [freeIneqOptSet_smul_pos A b (inv_pos.mpr (norm_toLp_pos_of_ne_zero (p := p) hc0))]⟩

private def box2A : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![-1, 0], ![0, 1], ![1, 0]]
private def box2b : Fin 4 → ℝ := ![-2, -2, 0, 0]

private lemma box2A_mulVec_apply (x : Fin 2 → ℝ) (i : Fin 4) :
    (box2A *ᵥ x) i = match i with | 0 => -x 1 | 1 => -x 0 | 2 => x 1 | 3 => x 0 := by
  fin_cases i <;> simp [box2A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma box2A_feasible_iff {x : Fin 2 → ℝ} :
    IsFreeIneqPrimalFeasible box2A box2b x ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [isFreeIneqPrimalFeasible_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h0u, h1, h1u⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    norm_num [box2A_mulVec_apply, box2b] at h0 h1 h2 h3; exact ⟨h3, by linarith, h2, by linarith⟩
  · fin_cases i <;> norm_num [box2A_mulVec_apply, box2b] <;> linarith

private lemma box2A_abs_le_two {x : Fin 2 → ℝ}
    (hx : x ∈ freeIneqFeasibleSet box2A box2b) (j : Fin 2) : |x j| ≤ 2 := by
  obtain ⟨h0, h0u, h1, h1u⟩ := box2A_feasible_iff.mp hx
  fin_cases j <;> dsimp <;> rw [abs_le] <;> constructor <;> linarith

private lemma box2A_x0_mem_interior : ![1, 1] ∈ interior (freeIneqFeasibleSet box2A box2b) := by
  refine mem_interior.mpr ⟨Metric.ball ![1, 1] 0.5, fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
  have h0 := abs_lt.mp (by simpa [Real.dist_eq] using hx 0)
  have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hx 1)
  exact box2A_feasible_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma box2A_isRegular : IsRegularForwardLP ⊤ box2A box2b := by
  rw [isRegularForwardLP_iff]
  refine ⟨?_, ⟨![1, 1], box2A_x0_mem_interior⟩, isNonredundantConstraints_iff.mpr fun i ↦ ?_,
    isNormalizedRows_iff.mpr fun i ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun j ↦ by simpa [Real.norm_eq_abs] using box2A_abs_le_two hx j
  · let ws : Fin 4 → Fin 2 → ℝ := fun k ↦ match k with
      | 0 => ![1, 3] | 1 => ![3, 1] | 2 => ![1, -1] | 3 => ![-1, 1]
    refine ⟨ws i, fun j hj ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hj rfl) | norm_num [ws, box2A_mulVec_apply, box2b]
    · fin_cases i <;> norm_num [ws, box2A_mulVec_apply, box2b]
  · let idx : Fin 4 → Fin 2 := ![1, 0, 1, 0]
    exact norm_toLp_top_eq _ (fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [box2A])
      (idx i) (by fin_cases i <;> norm_num [idx, box2A])

private lemma box2A_validBigM1 : IsValidBigM1 box2A box2b 3 :=
  isValidBigM1_iff.mpr ⟨by norm_num, fun x hx i ↦ by
    obtain ⟨h0, h0u, h1, h1u⟩ := box2A_feasible_iff.mp hx
    fin_cases i <;> norm_num [box2A_mulVec_apply, box2b] <;> linarith⟩

private lemma box2A_validBigM2_two :
    IsValidBigM2 ⊤ box2A box2b (fun (_ : Fin 1) ↦ ![2, 2]) 0.5 3 :=
  isValidBigM2_iff.mpr ⟨by norm_num, fun x hx k ↦ by
    obtain ⟨h0, h0u, h1, h1u⟩ := box2A_feasible_iff.mp hx
    rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_; fin_cases k
    change |![2, 2] j - x j| ≤ 0.5 + 3
    fin_cases j <;> dsimp <;> rw [abs_le] <;> constructor <;> linarith⟩

private lemma box2A_zero_mem_ioMipConicSet :
    (0 : Fin 2 → ℝ) ∈ ioMipConicSet ⊤ box2A box2b (fun (_ : Fin 1) ↦ ![2, 2]) 0.5 1 3 3 := by
  let v : Fin 4 → ℝ := ![1, 0, 0, 0]
  let u : Fin 1 → ℝ := fun _ ↦ 1
  refine mem_ioMipConicSet_iff.mpr ⟨v, u, 0, isIOMipFeasible_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [v, Optimization.isBinary_iff],
     fun _ ↦ (Optimization.isBinary_iff _).mpr (Or.inr rfl),
     fun i k ↦ by fin_cases k; fin_cases i <;> norm_num [box2A_mulVec_apply, box2b, v],
     fun _ ↦ by rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun j ↦ by fin_cases j <;> norm_num [u],
     by simp [u]⟩, ⟨0, rfl⟩, ?_⟩
  rw [conicHullOfSet_def]; exact (PointedCone.hull ℝ (box2A '' {i | v i = 1})).zero_mem

/-- Counterexample for `remark:IO_mip`: even under `IsRegularForwardLP ⊤` and valid Big-$M$
constants, `0 ∈ ioMipConicSet` while `0 ∉ qioCostSet`, so omitting `‖c‖_p = 1` falsifies
`qioCostSet = ioMipConicSet`. -/
theorem remark_io_mip_counterexample :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (xhat : Fin 1 → Fin 2 → ℝ)
      (τ θ M1 M2 : ℝ),
      0 ≤ τ ∧ 0 < θ ∧ θ ≤ 1 ∧ IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b M1 ∧
      IsValidBigM2 ⊤ A b xhat τ M2 ∧ (0 : Fin 2 → ℝ) ∈ ioMipConicSet ⊤ A b xhat τ θ M1 M2 ∧
      (0 : Fin 2 → ℝ) ∉ qioCostSet ⊤ ⊤ A b xhat τ θ ∧
      qioCostSet ⊤ ⊤ A b xhat τ θ ≠ ioMipConicSet ⊤ A b xhat τ θ M1 M2 := by
  let xhat : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, 2]
  have h0not : (0 : Fin 2 → ℝ) ∉ qioCostSet ⊤ ⊤ box2A box2b xhat 0.5 1 := fun hmem ↦ by
    obtain ⟨eps, y, S, hqio⟩ := mem_qioCostSet_iff.mp hmem
    exact ne_zero_of_norm_toLp_eq_one (isQIOFeasible_iff.mp hqio).2.2.2.2.2 rfl
  refine ⟨box2A, box2b, xhat, 0.5, 1, 3, 3, by norm_num, by norm_num, le_rfl, box2A_isRegular,
    box2A_validBigM1, box2A_validBigM2_two, box2A_zero_mem_ioMipConicSet, h0not,
    fun hEq ↦ h0not ?_⟩
  rw [hEq]; exact box2A_zero_mem_ioMipConicSet

/-- Counterexample for `L720`: an interior feasible point `x₀ = ![1, 1]` lies in
`freeIneqOptSet A b 0 ⊆ ⋃ c ∈ ioMipConicSet, freeIneqOptSet A b c`, yet cannot optimize any
nonzero `c ∈ qioCostSet`, refuting `⋃_{c ∈ C_QIO} argmin FO(c) = ⋃_{c ∈ C_MIP} argmin FO(c)`. -/
theorem L720_argmin_counterexample :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (xhat : Fin 1 → Fin 2 → ℝ)
      (τ θ M1 M2 : ℝ) (x0 : Fin 2 → ℝ),
      0 ≤ τ ∧ 0 < θ ∧ θ ≤ 1 ∧ IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b M1 ∧
      IsValidBigM2 ⊤ A b xhat τ M2 ∧ x0 ∈ interior (freeIneqFeasibleSet A b) ∧
      x0 ∈ freeIneqOptSet A b 0 ∧
      x0 ∈ (⋃ c ∈ ioMipConicSet ⊤ A b xhat τ θ M1 M2, freeIneqOptSet A b c) ∧
      x0 ∉ (⋃ c ∈ qioCostSet ⊤ ⊤ A b xhat τ θ, freeIneqOptSet A b c) ∧
      (⋃ c ∈ qioCostSet ⊤ ⊤ A b xhat τ θ, freeIneqOptSet A b c) ≠
        (⋃ c ∈ ioMipConicSet ⊤ A b xhat τ θ M1 M2, freeIneqOptSet A b c) := by
  let xhat : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, 2]
  let x0 : Fin 2 → ℝ := ![1, 1]
  have hx0_opt0 : x0 ∈ freeIneqOptSet box2A box2b 0 :=
    ⟨interior_subset box2A_x0_mem_interior, fun _ _ ↦ by simp⟩
  have hx0_in_mip :
      x0 ∈ ⋃ c ∈ ioMipConicSet ⊤ box2A box2b xhat 0.5 1 3 3, freeIneqOptSet box2A box2b c :=
    Set.mem_biUnion box2A_zero_mem_ioMipConicSet hx0_opt0
  have hx0_not_qio :
      x0 ∉ ⋃ c ∈ qioCostSet ⊤ ⊤ box2A box2b xhat 0.5 1, freeIneqOptSet box2A box2b c := by
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro c hc hxopt
    obtain ⟨eps, y, S, hqio⟩ := mem_qioCostSet_iff.mp hc
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp
      (ne_zero_of_norm_toLp_eq_one (isQIOFeasible_iff.mp hqio).2.2.2.2.2)
    let δ : ℝ := if 0 < c j0 then -0.5 else 0.5
    let x' : Fin 2 → ℝ := fun j ↦ if j = j0 then x0 j + δ else x0 j
    have hbound : ∀ j : Fin 2, 0 ≤ x' j ∧ x' j ≤ 2 := fun j ↦ by
      have hx0j : x0 j = 1 := by fin_cases j <;> rfl
      dsimp only [x', δ]; split_ifs <;> constructor <;> linarith
    have hle := hxopt.le_dotProduct
      (box2A_feasible_iff.mpr ⟨(hbound 0).1, (hbound 0).2, (hbound 1).1, (hbound 1).2⟩)
    have hdiff : c ⬝ᵥ x' - c ⬝ᵥ x0 = c j0 * δ := by
      rw [← dotProduct_sub]; change ∑ j : Fin 2, c j * (x' j - x0 j) = c j0 * δ
      rw [Finset.sum_eq_single j0 (fun j _ hj ↦ by simp [x', hj]) (fun h ↦ by simp at h)]
      simp only [x', ↓reduceIte, add_sub_cancel_left]
    have hneg : c j0 * δ < 0 := by
      dsimp only [δ]; split_ifs with hpos
      · linarith
      · have hlt0 : c j0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj0; linarith
    linarith
  exact ⟨box2A, box2b, xhat, 0.5, 1, 3, 3, x0, by norm_num, by norm_num, le_rfl,
    box2A_isRegular, box2A_validBigM1, box2A_validBigM2_two, box2A_x0_mem_interior, hx0_opt0,
    hx0_in_mip, hx0_not_qio, fun hEq ↦ hx0_not_qio (hEq ▸ hx0_in_mip)⟩

end MipEquivalence

/-! ### Forward-stability bound (`prop:FS_bound_E`) and linear-independence repair -/

section ForwardStabilityBound

private def pyrBoxA : Matrix (Fin 7) (Fin 4) ℝ :=
  Matrix.of ![ ![-1, 0, 1, 0], ![ 1, 0, 1, 0], ![ 0,-1, 1, 0], ![ 0, 1, 1, 0],
     ![ 0, 0,-1, 0], ![ 0, 0, 0, 1], ![ 0, 0, 0,-1] ]
private def pyrBoxb : Fin 7 → ℝ := ![0, 0, 0, 0, -1, 0, -2]

private lemma pyrBoxA_mulVec_apply (p : Fin 4 → ℝ) (i : Fin 7) :
    (pyrBoxA *ᵥ p) i = match i with
      | 0 => -p 0 + p 2 | 1 => p 0 + p 2 | 2 => -p 1 + p 2 | 3 => p 1 + p 2
      | 4 => -p 2 | 5 => p 3 | 6 => -p 3 := by
  fin_cases i <;> simp [pyrBoxA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma pyrBoxA_feasible_iff {p : Fin 4 → ℝ} :
    IsFreeIneqPrimalFeasible pyrBoxA pyrBoxb p ↔
      p 0 ≤ p 2 ∧ -p 0 ≤ p 2 ∧ p 1 ≤ p 2 ∧ -p 1 ≤ p 2 ∧ p 2 ≤ 1 ∧ 0 ≤ p 3 ∧ p 3 ≤ 2 := by
  rw [isFreeIneqPrimalFeasible_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h0n, h1, h1n, h2, h3, h3u⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    norm_num [pyrBoxA_mulVec_apply, pyrBoxb] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h5, by linarith⟩
  · fin_cases i <;> norm_num [pyrBoxA_mulVec_apply, pyrBoxb] <;> linarith

private lemma pyrBoxA_abs_le_two {p : Fin 4 → ℝ}
    (hp : p ∈ freeIneqFeasibleSet pyrBoxA pyrBoxb) (j : Fin 4) : |p j| ≤ 2 := by
  obtain ⟨h0, h0n, h1, h1n, h2, h3, h3u⟩ := pyrBoxA_feasible_iff.mp hp
  fin_cases j <;> dsimp <;> rw [abs_le] <;> constructor <;> linarith

private lemma pyrBoxA_isRegular : IsRegularForwardLP ⊤ pyrBoxA pyrBoxb := by
  rw [isRegularForwardLP_iff]
  refine ⟨?_, ?_, isNonredundantConstraints_iff.mpr fun i ↦ ?_,
    isNormalizedRows_iff.mpr fun i ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 4 → ℝ))]
    refine ⟨2, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun j ↦ by simpa [Real.norm_eq_abs] using pyrBoxA_abs_le_two hp j
  · refine ⟨![0, 0, 0.5, 1], mem_interior.mpr ⟨Metric.ball ![0, 0, 0.5, 1] 0.2,
      fun p hp ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hp
    have h0 := abs_lt.mp (by simpa [Real.dist_eq] using hp 0)
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hp 1)
    have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hp 2)
    have h3 := abs_lt.mp (by simpa [Real.dist_eq] using hp 3)
    exact pyrBoxA_feasible_iff.mpr
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · let ws : Fin 7 → Fin 4 → ℝ := fun k ↦ match k with
      | 0 => ![1, 0, 0.5, 1] | 1 => ![-1, 0, 0.5, 1] | 2 => ![0, 1, 0.5, 1]
      | 3 => ![0, -1, 0.5, 1] | 4 => ![0, 0, 2, 1] | 5 => ![0, 0, 0.5, -1]
      | 6 => ![0, 0, 0.5, 3]
    refine ⟨ws i, fun j hj ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hj rfl) | norm_num [ws, pyrBoxA_mulVec_apply, pyrBoxb]
    · fin_cases i <;> norm_num [ws, pyrBoxA_mulVec_apply, pyrBoxb]
  · let idx : Fin 7 → Fin 4 := ![0, 0, 1, 1, 2, 3, 3]
    exact norm_toLp_top_eq _ (fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [pyrBoxA])
      (idx i) (by fin_cases i <;> norm_num [idx, pyrBoxA])

/-- Counterexample for `prop:FS_bound_E`: on the regular `Fin 7 × Fin 4` polytope
`(square pyramid in (x, y, z)) × [0, 2]` in `w`, `vbar` selects `4 = n` linearly dependent facets
meeting along `{0} × {0} × {0} × [0, 2]`, so `cbar ∈ strictConicHull` with `‖cbar‖_∞ = 1` admits
an optimal point at distance `2 > 0.5 = τ` from `xhat 0`. -/
theorem prop_FS_bound_E_counterexample :
    ∃ (A : Matrix (Fin 7) (Fin 4) ℝ) (b : Fin 7 → ℝ) (xhat : Fin 1 → Fin 4 → ℝ)
      (τ θ M1 M2 : ℝ) (vbar : Fin 7 → ℝ) (ubar : Fin 1 → ℝ) (eps : Fin 1 → Fin 4 → ℝ)
      (cbar : Fin 4 → ℝ),
      0 ≤ τ ∧ 0 < θ ∧ θ ≤ 1 ∧ IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b M1 ∧
      IsValidBigM2 ⊤ A b xhat τ M2 ∧ IsIOMipFeasible ⊤ A b xhat τ θ M1 M2 vbar ubar eps ∧
      (Finset.univ.filter fun i ↦ vbar i = 1).card = Fintype.card (Fin 4) ∧
      ∑ i : Fin 7, vbar i = (Fintype.card (Fin 4) : ℝ) ∧ ‖WithLp.toLp ⊤ cbar‖ = 1 ∧
      cbar ∈ strictConicHull ℝ (fun i : Finset.univ.filter (fun i ↦ vbar i = 1) ↦ A i.1) ∧
      ∃ (k : Fin 1) (x : Fin 4 → ℝ),
        ubar k = 1 ∧ x ∈ freeIneqOptSet A b cbar ∧
          τ < ‖WithLp.toLp ⊤ (xhat k - x)‖ ∧ τ < forStabAt ⊤ A b xhat cbar k := by
  let xhat : Fin 1 → Fin 4 → ℝ := fun _ ↦ 0
  let vbar : Fin 7 → ℝ := ![1, 1, 1, 1, 0, 0, 0]
  let ubar : Fin 1 → ℝ := fun _ ↦ 1
  let cbar : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hM1 : IsValidBigM1 pyrBoxA pyrBoxb 2 :=
    isValidBigM1_iff.mpr ⟨by norm_num, fun p hp i ↦ by
      obtain ⟨h0, h0n, h1, h1n, h2, h3, h3u⟩ := pyrBoxA_feasible_iff.mp hp
      fin_cases i <;> norm_num [pyrBoxA_mulVec_apply, pyrBoxb] <;> linarith⟩
  have hM2 : IsValidBigM2 ⊤ pyrBoxA pyrBoxb xhat 0.5 2 :=
    isValidBigM2_iff.mpr ⟨by norm_num, fun p hp k ↦ by
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_; fin_cases k
      simpa [xhat, Real.norm_eq_abs] using
        (pyrBoxA_abs_le_two hp j).trans (by norm_num : (2 : ℝ) ≤ 0.5 + 2)⟩
  have hmip : IsIOMipFeasible ⊤ pyrBoxA pyrBoxb xhat 0.5 1 2 2 vbar ubar 0 :=
    isIOMipFeasible_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [vbar, Optimization.isBinary_iff],
      fun _ ↦ (Optimization.isBinary_iff _).mpr (Or.inr rfl),
      fun i k ↦ by
        fin_cases k; fin_cases i <;> norm_num [pyrBoxA_mulVec_apply, pyrBoxb, xhat, vbar],
      fun _ ↦ by rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun j ↦ by fin_cases j <;> norm_num [ubar],
      by simp [ubar]⟩
  have hset : Finset.univ.filter (fun i ↦ vbar i = 1) = ({0, 1, 2, 3} : Finset (Fin 7)) := by
    ext i; fin_cases i <;> simp [vbar]
  have hcone :
      cbar ∈ strictConicHull ℝ
        (fun i : Finset.univ.filter (fun i ↦ vbar i = 1) ↦ pyrBoxA i.1) := by
    refine ⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, ?_⟩
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_eq_attach]
    rw [Finset.sum_attach (Finset.univ.filter fun i ↦ vbar i = 1)
      (fun i ↦ (1 / 4 : ℝ) * pyrBoxA i j), hset]
    fin_cases j <;> norm_num [pyrBoxA, cbar]
  let xstar : Fin 4 → ℝ := ![0, 0, 0, 2]
  have hxopt : xstar ∈ freeIneqOptSet pyrBoxA pyrBoxb cbar := by
    refine ⟨pyrBoxA_feasible_iff.mpr (by norm_num [xstar]), fun p hp ↦ ?_⟩
    obtain ⟨h0, h0n, -, -, -, -, -⟩ := pyrBoxA_feasible_iff.mp hp
    norm_num [cbar, xstar, dotProduct, Fin.sum_univ_four]; linarith
  have hdist : (0.5 : ℝ) < ‖WithLp.toLp ⊤ (xhat 0 - xstar)‖ := by
    have hle : (2 : ℝ) ≤ ‖WithLp.toLp ⊤ (xhat 0 - xstar)‖ :=
      (by norm_num [xhat, xstar] : (2 : ℝ) ≤ |(xhat 0 - xstar) 3|).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ (xhat 0 - xstar)) 3)
    linarith
  exact ⟨pyrBoxA, pyrBoxb, xhat, 0.5, 1, 2, 2, vbar, ubar, 0, cbar, by norm_num, by norm_num,
    le_rfl, pyrBoxA_isRegular, hM1, hM2, hmip, by simp [hset],
    by norm_num [Fin.sum_univ_seven, vbar],
    norm_toLp_top_eq cbar (fun j ↦ by fin_cases j <;> norm_num [cbar]) 2 (by norm_num [cbar]),
    hcone, 0, xstar, rfl, hxopt, hdist,
    hdist.trans_le (norm_sub_le_forStabAt pyrBoxA_isRegular.isBounded hxopt)⟩

/-- Repaired forward-stability bound (`prop:FS_bound_E`): when the `n` active rows
`{i | vbar i = 1}` selected by a feasible `IO_mip` solution are additionally linearly independent,
every strict conic combination `cbar` uniquely selects `xhat k - eps k` for `ubar k = 1`, ensuring
forward stability `≤ τ`. -/
theorem prop_FS_bound_E_repaired {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar : m → ℝ} {ubar : kIdx → ℝ} {eps : kIdx → n → ℝ}
    {cbar : n → ℝ} {k : kIdx}
    (hfeas : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar eps)
    (hsum : ∑ i : m, vbar i = (Fintype.card n : ℝ))
    (hli : LinearIndependent ℝ (fun i : Finset.univ.filter (fun i ↦ vbar i = 1) ↦ A i.1))
    (hc : cbar ∈ strictConicHull ℝ (fun i : Finset.univ.filter (fun i ↦ vbar i = 1) ↦ A i.1))
    (hk : ubar k = 1) :
    (∀ x ∈ freeIneqOptSet A b cbar, ‖WithLp.toLp l (xhat k - x)‖ ≤ τ) ∧
      forStabAt l A b xhat cbar k ≤ τ := by
  classical
  let Ibar : Finset m := Finset.univ.filter fun i ↦ vbar i = 1
  obtain ⟨hv, -, hAb, heps, -⟩ := isIOMipFeasible_iff.mp hfeas
  have hIcard : Ibar.card = Fintype.card n :=
    Nat.cast_injective ((sum_binary_eq_card_filter vbar hv).symm.trans hsum)
  have hxk_feas : IsFreeIneqPrimalFeasible A b (xhat k - eps k) := fun i ↦ (hAb i k).1
  have hxk_act : ∀ i ∈ Ibar, (A *ᵥ (xhat k - eps k)) i = b i := fun i hi ↦ by
    have hvi : vbar i = 1 := (Finset.mem_filter.mp hi).2
    have hle := (hAb i k).2; rw [hvi, sub_self, mul_zero, add_zero] at hle
    exact le_antisymm hle (hxk_feas.le_mulVec i)
  have hopt_eq : freeIneqOptSet A b cbar = {xhat k - eps k} :=
    freeIneqOptSet_eq_singleton_of_strictConicHull_basis hxk_feas hxk_act hIcard hli hc
  have heps_le : ‖WithLp.toLp l (eps k)‖ ≤ τ := by
    have hle := heps k; rwa [hk, sub_self, mul_zero, add_zero] at hle
  exact ⟨fun x hx ↦ by rw [hopt_eq, Set.mem_singleton_iff] at hx; subst hx; simpa using heps_le,
    by rw [forStabAt_def, hopt_eq, Set.image_singleton, csSup_singleton]; simpa using heps_le⟩

end ForwardStabilityBound

/-! ### Minimum-threshold problem `(10)` (`prop:IO1_minE`) -/

section MinThreshold

/-- Existence of a global optimum on hyperplanes for `(10)` (`prop:IO1_minE`): under
`IsRegularForwardLP p A b`, `[Nonempty kIdx]`, `0 < θ`, `[Fact (1 ≤ p)]`, and `[Fact (1 ≤ l)]`,
feasibility of `(10)` implies existence of an optimal solution `(τ*, A i*, eps*, y*, S*)`. Note
that `0 < θ` is required because `IsQIOMinTauFeasible` omits `0 ≤ τ`, so `θ = 0` allows `S = ∅`
and arbitrarily negative `τ`. -/
theorem exists_qioMinTauOptimal_of_feasible {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] [Nonempty kIdx]
    {p l : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {θ : ℝ}
    (hreg : IsRegularForwardLP p A b) (hθ : 0 < θ)
    (hfeas : ∃ τ c eps y S, IsQIOMinTauFeasible p l A b xhat θ τ c eps y S) :
    ∃ (τ : ℝ) (i : m) (eps : kIdx → n → ℝ) (y : m → ℝ) (S : Finset kIdx),
      IsQIOMinTauOptimal p l A b xhat θ τ (A i) eps y S := by
  classical
  obtain ⟨τ0, c0, eps0, y0, S0, hmin0⟩ := hfeas
  obtain ⟨i0, -, hrow0⟩ := exists_row_isQIOFeasible hreg.isNormalized
    (isQIOMinTauFeasible_iff.mp hmin0)
  have hcont : ∀ k : kIdx, Continuous fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖ := fun k ↦
    ((PiLp.lipschitzWith_toLp l (fun _ : n ↦ ℝ)).continuous.comp
      (continuous_const.sub continuous_id)).norm
  have hcomp : ∀ i : m, IsCompact (facetSet A b i) := fun i ↦
    Metric.isCompact_of_isClosed_isBounded (isClosed_facetSet A b i)
      (hreg.isBounded.subset (facetSet_subset_freeIneqFeasibleSet A b i))
  have hex_min : ∀ (i : m) (k : kIdx), ∃ x ∈ facetSet A b i, ∀ x' ∈ facetSet A b i,
      ‖WithLp.toLp l (xhat k - x)‖ ≤ ‖WithLp.toLp l (xhat k - x')‖ := fun i k ↦
    (hcomp i).exists_isMinOn (nonempty_facetSet_of_isNonredundant hreg.nonempty
      hreg.isNonredundant i) (hcont k).continuousOn
  let xMin : m → kIdx → n → ℝ := fun i k ↦ (hex_min i k).choose
  let dMin : m → kIdx → ℝ := fun i k ↦ ‖WithLp.toLp l (xhat k - xMin i k)‖
  let validS : Finset (Finset kIdx) :=
    Finset.univ.filter fun S ↦ θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ)
  have hS0_mem : S0 ∈ validS :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S0, (isQIOFeasible_iff.mp hrow0).2.2.2.2.1⟩
  have hS_ne : ∀ S ∈ validS, S.Nonempty := fun S hS ↦ by
    have hcard := (Finset.mem_filter.mp hS).2
    have hK : (0 : ℝ) < Fintype.card kIdx := Nat.cast_pos.mpr Fintype.card_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp (by linarith [mul_pos hθ hK] : (0 : ℝ) < S.card))
  let pairs : Finset (m × Finset kIdx) := Finset.univ ×ˢ validS
  let obj : m × Finset kIdx → ℝ := fun pS ↦
    if h : pS.2 ∈ validS then pS.2.sup' (hS_ne pS.2 h) (fun k ↦ dMin pS.1 k) else 0
  obtain ⟨⟨iStar, SStar⟩, hpStar, hpMin⟩ := Finset.exists_min_image pairs obj
    ⟨(i0, S0), Finset.mem_product.mpr ⟨Finset.mem_univ i0, hS0_mem⟩⟩
  have hSStar_valid : SStar ∈ validS := (Finset.mem_product.mp hpStar).2
  let τStar : ℝ := obj (iStar, SStar)
  have hτStar_eq : τStar = SStar.sup' (hS_ne SStar hSStar_valid) (fun k ↦ dMin iStar k) := by
    simp [τStar, obj, hSStar_valid]
  let epsStar : kIdx → n → ℝ := fun k ↦ xhat k - xMin iStar k
  refine ⟨τStar, iStar, epsStar, Pi.single iStar 1, SStar, isQIOMinTauOptimal_iff.mpr
    ⟨isQIOMinTauFeasible_iff.mpr (isQIOFeasible_iff.mpr ?_), fun τ' c' eps' y' S' hmin' ↦ ?_⟩⟩
  · refine ⟨⟨transpose_mulVec_single A iStar, single_one_nonneg iStar⟩, fun k _ ↦ ?_,
      fun k _ ↦ ?_, fun k hk ↦ ?_, (Finset.mem_filter.mp hSStar_valid).2,
      (isNormalizedRows_iff.mp hreg.isNormalized) iStar⟩
    · simpa [epsStar, xMin] using (mem_facetSet_iff.mp (hex_min iStar k).choose_spec.1).1
    · change (A *ᵥ (xhat k - epsStar k)) iStar = b ⬝ᵥ Pi.single iStar 1
      simpa [epsStar, xMin, dotProduct, Pi.single_apply] using
        (mem_facetSet_iff.mp (hex_min iStar k).choose_spec.1).2
    · rw [hτStar_eq]; exact (Finset.le_sup' (fun k' ↦ dMin iStar k') hk).trans_eq (by simp [dMin])
  · have hqio' := isQIOMinTauFeasible_iff.mp hmin'
    obtain ⟨hy', hprimal', hdual', heps', hcard', -⟩ := isQIOFeasible_iff.mp hqio'
    obtain ⟨i', hyi', -⟩ := exists_row_isQIOFeasible hreg.isNormalized hqio'
    have hS'_valid : S' ∈ validS := Finset.mem_filter.mpr ⟨Finset.mem_univ S', hcard'⟩
    have hS'_ne : S'.Nonempty := hS_ne S' hS'_valid
    have hobj_le : τStar ≤ S'.sup' hS'_ne (fun k ↦ dMin i' k) := by
      simpa [τStar, obj, hS'_valid] using
        hpMin (i', S') (Finset.mem_product.mpr ⟨Finset.mem_univ i', hS'_valid⟩)
    refine hobj_le.trans (Finset.sup'_le hS'_ne _ fun k hk ↦ ?_)
    have hcs := (freeIneq_complementary_slackness_iff (hprimal' k hk) hy').mp (hdual' k hk) i'
    have hact : (A *ᵥ (xhat k - eps' k)) i' = b i' :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_right hyi'.ne')
    exact ((hex_min i' k).choose_spec.2 (xhat k - eps' k)
      (mem_facetSet_iff.mpr ⟨hprimal' k hk, hact⟩)).trans (by simpa using heps' k hk)

/-- Hyperplane characterization for `(10)` (`prop:IO1_minE`): if `(τ, c, eps, y, S)` is optimal
for minimum-threshold problem `(10)`, then there exists a row `i` such that
`(τ, A i, eps, Pi.single i 1, S)` is also optimal for `(10)`. -/
theorem prop_IO1_minE {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx] [DecidableEq m]
    {p l : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {θ τ : ℝ} {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ} {S : Finset kIdx}
    (hnorm : IsNormalizedRows p A) (hopt : IsQIOMinTauOptimal p l A b xhat θ τ c eps y S) :
    ∃ i : m, IsQIOMinTauOptimal p l A b xhat θ τ (A i) eps (Pi.single i 1) S := by
  obtain ⟨hfeas, hmin⟩ := isQIOMinTauOptimal_iff.mp hopt
  obtain ⟨i, -, hrow⟩ := exists_row_isQIOFeasible hnorm (isQIOMinTauFeasible_iff.mp hfeas)
  exact ⟨i, isQIOMinTauOptimal_iff.mpr ⟨isQIOMinTauFeasible_iff.mpr hrow, hmin⟩⟩

end MinThreshold

/-! ### Appendix A.2 (`appx:Big-M`): Big-M formulas, `Fin 2` counterexample, and repair -/

section BigMFormulas

/-- Maximum `ℓ_∞` distance `d_k = max_{x ∈ X} ‖x - xk‖_∞` from `xk` to `freeIneqFeasibleSet A b`
(`eq:Max_Fizbl_Dist`). -/
noncomputable def pointMaxInfDist {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ) : ℝ :=
  sSup ((fun x : n → ℝ ↦ ‖WithLp.toLp ⊤ (x - xk)‖) '' freeIneqFeasibleSet A b)

lemma pointMaxInfDist_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ) :
    pointMaxInfDist A b xk =
      sSup ((fun x : n → ℝ ↦ ‖WithLp.toLp ⊤ (x - xk)‖) '' freeIneqFeasibleSet A b) := by rfl

/-- `2n`-LP identity (`appx:Big-M`, L1381): on nonempty bounded `X`, `d_k` equals the maximum
over `j : n` of the `2n` coordinatewise LP values `max_{x ∈ X} (x j - xk j)` and
`max_{x ∈ X} (xk j - x j)`. -/
theorem pointMaxInfDist_eq_iSup_two_n {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (xk : n → ℝ)
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    pointMaxInfDist A b xk =
      ⨆ j : n, max (sSup ((fun x : n → ℝ ↦ x j - xk j) '' freeIneqFeasibleSet A b))
        (sSup ((fun x : n → ℝ ↦ xk j - x j) '' freeIneqFeasibleSet A b)) := by
  rcases isEmpty_or_nonempty n with hEmp | hNe
  · have hzero : ∀ x : n → ℝ, ‖WithLp.toLp ⊤ (x - xk)‖ = 0 := fun x ↦ by
      rw [show WithLp.toLp ⊤ (x - xk) = 0 from by ext j; exact False.elim (hEmp.false j),
        norm_zero]
    have himg : ((fun x : n → ℝ ↦ ‖WithLp.toLp ⊤ (x - xk)‖) '' freeIneqFeasibleSet A b) = {0} :=
      Set.ext fun r ↦ ⟨fun ⟨x, _, h⟩ ↦ h ▸ hzero x,
        fun h ↦ h ▸ let ⟨x, hx⟩ := hne; ⟨x, hx, hzero x⟩⟩
    rw [pointMaxInfDist_def, himg, csSup_singleton, Real.iSup_of_isEmpty]
  · have : Nonempty n := hNe
    have hcont_inf : Continuous fun x : n → ℝ ↦ ‖WithLp.toLp ⊤ (x - xk)‖ :=
      ((PiLp.lipschitzWith_toLp ⊤ (fun _ : n ↦ ℝ)).continuous.comp
        (continuous_id.sub continuous_const)).norm
    obtain ⟨xStar, hxStar, hxMax⟩ := (Metric.isCompact_of_isClosed_isBounded
      (isClosed_freeIneqFeasibleSet A b) hbd).exists_isMaxOn hne hcont_inf.continuousOn
    have hlhs : pointMaxInfDist A b xk = ‖WithLp.toLp ⊤ (xStar - xk)‖ := by
      rw [pointMaxInfDist_def]
      exact le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hxMax hx)
        (le_csSup ⟨‖WithLp.toLp ⊤ (xStar - xk)‖, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hxMax hx⟩
          ⟨xStar, hxStar, rfl⟩)
    let g : n → ℝ := fun j ↦
      max (sSup ((fun x : n → ℝ ↦ x j - xk j) '' freeIneqFeasibleSet A b))
        (sSup ((fun x : n → ℝ ↦ xk j - x j) '' freeIneqFeasibleSet A b))
    change pointMaxInfDist A b xk = ⨆ j : n, g j
    have hbd_up : ∀ j (x : n → ℝ), x ∈ freeIneqFeasibleSet A b →
        x j - xk j ≤ ‖WithLp.toLp ⊤ (xStar - xk)‖ ∧
        xk j - x j ≤ ‖WithLp.toLp ⊤ (xStar - xk)‖ := fun j x hx ↦
      have hle := (PiLp.norm_apply_le (WithLp.toLp ⊤ (x - xk)) j).trans (hxMax hx)
      ⟨(le_abs_self (x j - xk j)).trans hle,
        ((le_abs_self (xk j - x j)).trans_eq (abs_sub_comm _ _)).trans hle⟩
    rw [hlhs]
    refine le_antisymm ?_ (ciSup_le fun j ↦ max_le
      (csSup_le (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (hbd_up j x hx).1)
      (csSup_le (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (hbd_up j x hx).2))
    rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_
    have hbdd_pos : BddAbove ((fun x : n → ℝ ↦ x j - xk j) '' freeIneqFeasibleSet A b) :=
      ⟨‖WithLp.toLp ⊤ (xStar - xk)‖, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (hbd_up j x hx).1⟩
    have hbdd_neg : BddAbove ((fun x : n → ℝ ↦ xk j - x j) '' freeIneqFeasibleSet A b) :=
      ⟨‖WithLp.toLp ⊤ (xStar - xk)‖, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (hbd_up j x hx).2⟩
    have hle_max : ‖(WithLp.toLp ⊤ (xStar - xk)).ofLp j‖ ≤ g j := by
      change |xStar j - xk j| ≤ g j; rw [abs_eq_max_neg]
      exact max_le (le_sup_of_le_left (le_csSup hbdd_pos ⟨xStar, hxStar, rfl⟩))
        (le_sup_of_le_right (le_csSup hbdd_neg ⟨xStar, hxStar, by simp⟩))
    exact hle_max.trans (le_ciSup (f := g) (Set.Finite.bddAbove (Set.finite_range g)) j)

/-- Appendix A.2 formula `M₂ = max_k d_k` (`appx:Big-M`, L1381). -/
noncomputable def bigM2TopFormula {m n kIdx : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) : ℝ :=
  ⨆ k : kIdx, pointMaxInfDist A b (xhat k)

lemma bigM2TopFormula_def {m n kIdx : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) :
    bigM2TopFormula A b xhat = ⨆ k : kIdx, pointMaxInfDist A b (xhat k) := by rfl

private lemma pointMaxInfDist_le_bigM2TopFormula {m n kIdx : Type*} [Fintype n] [Finite kIdx]
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (k : kIdx) :
    pointMaxInfDist A b (xhat k) ≤ bigM2TopFormula A b xhat := by
  rw [bigM2TopFormula_def]
  exact le_ciSup (f := fun k' ↦ pointMaxInfDist A b (xhat k'))
    (Set.Finite.bddAbove (Set.finite_range _)) k

private lemma norm_toLp_top_sub_le_pointMaxInfDist {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (xk : n → ℝ) {x : n → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) (hx : x ∈ freeIneqFeasibleSet A b) :
    ‖WithLp.toLp ⊤ (xk - x)‖ ≤ pointMaxInfDist A b xk := by
  have hcont : Continuous fun z : n → ℝ ↦ ‖WithLp.toLp ⊤ (z - xk)‖ :=
    ((PiLp.lipschitzWith_toLp ⊤ (fun _ : n ↦ ℝ)).continuous.comp
      (continuous_id.sub continuous_const)).norm
  obtain ⟨xStar, -, hxMax⟩ := (Metric.isCompact_of_isClosed_isBounded
    (isClosed_freeIneqFeasibleSet A b) hbd).exists_isMaxOn ⟨x, hx⟩ hcont.continuousOn
  have hrev : ‖WithLp.toLp ⊤ (xk - x)‖ = ‖WithLp.toLp ⊤ (x - xk)‖ := by
    simpa using norm_sub_rev (WithLp.toLp ⊤ xk) (WithLp.toLp ⊤ x)
  rw [hrev, pointMaxInfDist_def]
  exact le_csSup ⟨‖WithLp.toLp ⊤ (xStar - xk)‖, fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hxMax hz⟩
    ⟨x, hx, rfl⟩

/-- Appendix A.2 `M₂` validity (`ℓ = ∞`): under `0 ≤ τ`, `bigM2TopFormula` satisfies
`IsValidBigM2 ⊤ A b xhat τ`. -/
theorem isValidBigM2_top_of_bigM2TopFormula {m n kIdx : Type*} [Fintype n] [Finite kIdx]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ : ℝ}
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) (hτ : 0 ≤ τ) :
    IsValidBigM2 ⊤ A b xhat τ (bigM2TopFormula A b xhat) := by
  rw [isValidBigM2_iff]
  refine ⟨?_, fun x hx k ↦ by
    have h1 := (norm_toLp_top_sub_le_pointMaxInfDist (xhat k) hbd hx).trans
      (pointMaxInfDist_le_bigM2TopFormula A b xhat k)
    linarith⟩
  rcases isEmpty_or_nonempty kIdx with _ | ⟨⟨k0⟩⟩
  · simp [bigM2TopFormula_def]
  · obtain ⟨x0, hx0⟩ := hne
    exact ((norm_nonneg _).trans (norm_toLp_top_sub_le_pointMaxInfDist (xhat k0) hbd hx0)).trans
      (pointMaxInfDist_le_bigM2TopFormula A b xhat k0)

/-- Appendix A.2 `M₂` counterexample (`ℓ = 1`): on the `[0, 2]^2` box with `xhat 0 = ![0, 0]` and
`τ = 0`, `bigM2TopFormula` equals `2`, which fails `IsValidBigM2 1` because `x = ![2, 2]` has
`‖xhat 0 - x‖_1 = 4 > 2`. -/
theorem fin2_bigM2TopFormula_fails_for_l1 :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (xhat : Fin 1 → Fin 2 → ℝ),
      IsRegularForwardLP ⊤ A b ∧ bigM2TopFormula A b xhat = 2 ∧
      ¬ IsValidBigM2 1 A b xhat 0 (bigM2TopFormula A b xhat) := by
  let xhat : Fin 1 → Fin 2 → ℝ := fun _ ↦ 0
  have hmem : ![2, 2] ∈ freeIneqFeasibleSet box2A box2b := box2A_feasible_iff.mpr (by norm_num)
  have hdk : pointMaxInfDist box2A box2b (xhat 0) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [pointMaxInfDist_def]
      refine csSup_le ⟨0, 0, box2A_feasible_iff.mpr (by norm_num), by simp [xhat]⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only; rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun j ↦ by simpa [xhat, Real.norm_eq_abs] using box2A_abs_le_two hx j
    · have hle := norm_toLp_top_sub_le_pointMaxInfDist (xhat 0) box2A_isRegular.isBounded hmem
      have hval : ‖WithLp.toLp ⊤ (xhat 0 - ![2, 2])‖ = 2 :=
        norm_toLp_top_eq _ (fun j ↦ by fin_cases j <;> norm_num [xhat]) 0 (by norm_num [xhat])
      linarith
  have hM2 : bigM2TopFormula box2A box2b xhat = 2 := by
    refine le_antisymm ?_ ?_
    · rw [bigM2TopFormula_def]; exact ciSup_le fun k ↦ by fin_cases k; exact hdk.le
    · exact hdk.symm.trans_le (pointMaxInfDist_le_bigM2TopFormula box2A box2b xhat 0)
  refine ⟨box2A, box2b, xhat, box2A_isRegular, hM2, fun hval ↦ ?_⟩
  have hle := (isValidBigM2_iff.mp hval).2 ![2, 2] hmem 0
  rw [PiLp.norm_eq_sum (by norm_num)] at hle; norm_num [Fin.sum_univ_two, xhat] at hle; linarith

/-- Repaired Appendix A.2 formula `M₂ = n * max_k d_k`, valid for all `1 ≤ ℓ ≤ ∞`. -/
noncomputable def bigM2LpFormula {m n kIdx : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) : ℝ :=
  (Fintype.card n : ℝ) * bigM2TopFormula A b xhat

lemma bigM2LpFormula_def {m n kIdx : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) :
    bigM2LpFormula A b xhat = (Fintype.card n : ℝ) * bigM2TopFormula A b xhat := by rfl

/-- Repaired Appendix A.2 `M₂` validity (`1 ≤ ℓ`): under `[Fact (1 ≤ l)]` and `0 ≤ τ`,
`n * max_k d_k` satisfies `IsValidBigM2 l A b xhat τ`. -/
theorem isValidBigM2_of_bigM2LpFormula {m n kIdx : Type*} [Fintype n] [Finite kIdx]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ : ℝ}
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) (hτ : 0 ≤ τ) :
    IsValidBigM2 l A b xhat τ (bigM2LpFormula A b xhat) := by
  have htop := isValidBigM2_iff.mp (isValidBigM2_top_of_bigM2TopFormula (xhat := xhat) hne hbd hτ)
  rw [isValidBigM2_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) htop.1, fun x hx k ↦ ?_⟩
  have h1 := norm_toLp_le_card_mul_top l (xhat k - x)
  have hmul := mul_le_mul_of_nonneg_left ((norm_toLp_top_sub_le_pointMaxInfDist (xhat k) hbd
    hx).trans (pointMaxInfDist_le_bigM2TopFormula A b xhat k)) (Nat.cast_nonneg (Fintype.card n))
  rw [bigM2LpFormula_def]; linarith

/-- Appendix A.2 formula for `M₁` (`appx:Big-M`, L1386):
`(max_i ‖a^i‖₂) * (max_k ‖xhat^k‖₂ + √n * max_k d_k) + max_i (-b_i)`. -/
noncomputable def bigM1Formula {m n kIdx : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) : ℝ :=
  (⨆ i : m, ‖WithLp.toLp 2 (A i)‖) *
      ((⨆ k : kIdx, ‖WithLp.toLp 2 (xhat k)‖) +
        Real.sqrt (Fintype.card n : ℝ) * bigM2TopFormula A b xhat) +
    (⨆ i : m, -b i)

lemma bigM1Formula_def {m n kIdx : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) :
    bigM1Formula A b xhat =
      (⨆ i : m, ‖WithLp.toLp 2 (A i)‖) *
          ((⨆ k : kIdx, ‖WithLp.toLp 2 (xhat k)‖) +
            Real.sqrt (Fintype.card n : ℝ) * bigM2TopFormula A b xhat) +
        (⨆ i : m, -b i) := by rfl

/-- Appendix A.2 `M₁` validity: under `[Nonempty m]`, `[Nonempty kIdx]`, nonempty bounded `X`,
`bigM1Formula A b xhat` satisfies `IsValidBigM1 A b`. -/
theorem isValidBigM1_of_bigM1Formula {m n kIdx : Type*}
    [Finite m] [Fintype n] [Finite kIdx] [Nonempty m] [Nonempty kIdx]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    IsValidBigM1 A b (bigM1Formula A b xhat) := by
  have hbound : ∀ x ∈ freeIneqFeasibleSet A b, ∀ i : m,
      (A *ᵥ x) i - b i ≤ bigM1Formula A b xhat := fun x hx i ↦ by
    obtain ⟨k0⟩ := ‹Nonempty kIdx›
    have htop : ‖WithLp.toLp ⊤ (xhat k0 - x)‖ ≤ bigM2TopFormula A b xhat :=
      (norm_toLp_top_sub_le_pointMaxInfDist (xhat k0) hbd hx).trans
        (pointMaxInfDist_le_bigM2TopFormula A b xhat k0)
    have h1 := mulVec_sub_le_normA_add_b A b (xk := xhat k0) (eps := xhat k0 - x)
      ((norm_nonneg _).trans htop) htop i
    rw [sub_sub_cancel] at h1; rw [bigM1Formula_def]
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (le_ciSup (f := fun k ↦ ‖WithLp.toLp 2 (xhat k)‖)
        (Set.Finite.bddAbove (Set.finite_range _)) k0) le_rfl)
      ((norm_nonneg _).trans (le_ciSup (f := fun j ↦ ‖WithLp.toLp 2 (A j)‖)
        (Set.Finite.bddAbove (Set.finite_range _)) i))) le_rfl)
  obtain ⟨x0, hx0⟩ := hne; obtain ⟨i0⟩ := ‹Nonempty m›
  exact isValidBigM1_iff.mpr ⟨(sub_nonneg.mpr (hx0.le_mulVec i0)).trans (hbound x0 hx0 i0), hbound⟩

/-- Appendix A.2 reduced-MIP Big-$M$ formula for `(8)` at observation `xk` (`appx:Big-M`, L1388):
`(max_i ‖a^i‖₂) * (‖xk‖₂ + τ * √n) + max_i (-b_i)`. -/
noncomputable def reducedMipBigMFormula {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ) (τ : ℝ) : ℝ :=
  (⨆ i : m, ‖WithLp.toLp 2 (A i)‖) *
      (‖WithLp.toLp 2 xk‖ + τ * Real.sqrt (Fintype.card n : ℝ)) +
    (⨆ i : m, -b i)

lemma reducedMipBigMFormula_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ) (τ : ℝ) :
    reducedMipBigMFormula A b xk τ =
      (⨆ i : m, ‖WithLp.toLp 2 (A i)‖) *
          (‖WithLp.toLp 2 xk‖ + τ * Real.sqrt (Fintype.card n : ℝ)) +
        (⨆ i : m, -b i) := by rfl

/-- Appendix A.2 reduced-MIP `M` validity: for `1 ≤ l`, `0 ≤ τ`, nonempty bounded `X`, and
perturbation `‖eps‖_l ≤ τ`, `reducedMipBigMFormula` is nonnegative and valid for `(8b)`. -/
theorem le_b_add_reducedMipBigMFormula {m n : Type*} [Finite m] [Fintype n] [Nonempty m]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {xk eps : n → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) (heps : ‖WithLp.toLp l eps‖ ≤ τ) :
    0 ≤ reducedMipBigMFormula A b xk τ ∧
      ∀ i : m, (A *ᵥ (xk - eps)) i ≤ b i + reducedMipBigMFormula A b xk τ := by
  obtain ⟨i0⟩ := ‹Nonempty m›
  have hA : 0 ≤ ⨆ i : m, ‖WithLp.toLp 2 (A i)‖ := (norm_nonneg _).trans
    (le_ciSup (f := fun i ↦ ‖WithLp.toLp 2 (A i)‖) (Set.Finite.bddAbove (Set.finite_range _)) i0)
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [reducedMipBigMFormula_def]
    exact add_nonneg (mul_nonneg hA (by positivity)) (nonneg_iSup_neg_rhs_of_isBounded hne hbd)
  have h1 := mulVec_sub_le_normA_add_b A b (xk := xk) hτ
    ((norm_toLp_top_le_toLp l eps).trans heps) i
  rw [mul_comm (Real.sqrt _) τ, ← reducedMipBigMFormula_def] at h1; linarith

end BigMFormulas

/-! ### Appendix A.5 (`appx:Extensions`): cost constraints, varying `(A^k, b^k)`, uncertainty -/

section Extensions

/-- Feasibility predicate for cost-constrained `MQIO` formulation `(13)` (`eq:IO_mip_ConstrainedC`),
requiring `D *ᵥ c ≤ d`, `Aᵀ *ᵥ lam = c`, `0 ≤ lam ≤ v`, and `IO_mip` constraints. -/
def IsConstrainedCostMQIOFeasible {m n kIdx rIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (D : Matrix rIdx n ℝ) (d : rIdx → ℝ)
    (v : m → ℝ) (u : kIdx → ℝ) (c : n → ℝ) (lam : m → ℝ) (eps : kIdx → n → ℝ) : Prop :=
  IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
    D *ᵥ c ≤ d ∧ Aᵀ *ᵥ lam = c ∧ (∀ i, 0 ≤ lam i ∧ lam i ≤ v i)

lemma isConstrainedCostMQIOFeasible_def {m n kIdx rIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (D : Matrix rIdx n ℝ) (d : rIdx → ℝ)
    (v : m → ℝ) (u : kIdx → ℝ) (c : n → ℝ) (lam : m → ℝ) (eps : kIdx → n → ℝ) :
    IsConstrainedCostMQIOFeasible l A b xhat τ θ M1 M2 D d v u c lam eps =
      (IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
        D *ᵥ c ≤ d ∧ Aᵀ *ᵥ lam = c ∧ (∀ i, 0 ≤ lam i ∧ lam i ≤ v i)) := by rfl

@[simp]
lemma isConstrainedCostMQIOFeasible_iff {m n kIdx rIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {D : Matrix rIdx n ℝ} {d : rIdx → ℝ}
    {v : m → ℝ} {u : kIdx → ℝ} {c : n → ℝ} {lam : m → ℝ} {eps : kIdx → n → ℝ} :
    IsConstrainedCostMQIOFeasible l A b xhat τ θ M1 M2 D d v u c lam eps ↔
      IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
        D *ᵥ c ≤ d ∧ Aᵀ *ᵥ lam = c ∧ (∀ i, 0 ≤ lam i ∧ lam i ≤ v i) := by rfl

/-- Soundness of cost-constrained `MQIO` formulation `(13)`: every nonzero solution yields
`D *ᵥ c ≤ d` and an `ℓ_p`-normalized inverse-feasible cost vector `‖c‖_p⁻¹ • c ∈ qioCostSet`. -/
theorem isConstrainedCostMQIOFeasible_sound {m n kIdx rIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ}
    {D : Matrix rIdx n ℝ} {d : rIdx → ℝ}
    {v : m → ℝ} {u : kIdx → ℝ} {c : n → ℝ} {lam : m → ℝ} {eps : kIdx → n → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2) (hc0 : c ≠ 0)
    (hfeas : IsConstrainedCostMQIOFeasible l A b xhat τ θ M1 M2 D d v u c lam eps) :
    D *ᵥ c ≤ d ∧ (‖WithLp.toLp p c‖⁻¹ • c) ∈ qioCostSet p l A b xhat τ θ := by
  obtain ⟨hmip, hDc, hlamEq, hlam⟩ := isConstrainedCostMQIOFeasible_iff.mp hfeas
  have hv := (isIOMipFeasible_iff.mp hmip).1
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hc0 (by rw [← hlamEq, h0, Matrix.mulVec_zero])
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hlam_ne
  have hi0_pos : 0 < lam i0 := lt_of_le_of_ne (hlam i0).1 (Ne.symm hi0)
  have hv0 : v i0 = 1 :=
    ((Optimization.isBinary_iff _).mp (hv i0)).resolve_left fun h0 ↦ by linarith [(hlam i0).2]
  have hcone : c ∈ conicHullOfSet A {i | v i = 1} := mem_conicHullOfSet_iff.mpr
    ⟨lam, fun i ↦ (hlam i).1, fun i hi ↦ by
      have hv0' : v i = 0 := ((Optimization.isBinary_iff _).mp (hv i)).resolve_right hi
      linarith [(hlam i).1, (hlam i).2], hlamEq⟩
  obtain ⟨hc'_cone, hc'_norm⟩ := unit_smul_mem_conicHull p hc0 hcone
  exact ⟨hDc, (mem_qioCostSet_iff_mem_ioMipCostSet hbd hne hM1 hM2).mpr
    (mem_ioMipCostSet_iff.mpr ⟨mem_ioMipConicSet_iff.mpr
      ⟨v, u, eps, hmip, ⟨i0, hv0⟩, hc'_cone⟩, hc'_norm⟩)⟩

/-- Exact equivalence of `(13)` with `qioCostSet ∩ {c | D *ᵥ c ≤ 0}` for homogeneous cost
constraints `D *ᵥ c ≤ 0` (up to positive rescaling so `0 ≤ lam ≤ v` holds). -/
theorem constrainedCostMQIO_zero_rhs_iff {m n kIdx rIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ}
    {D : Matrix rIdx n ℝ} {c : n → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2) :
    (c ∈ qioCostSet p l A b xhat τ θ ∧ D *ᵥ c ≤ 0) ↔
      ‖WithLp.toLp p c‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ ∃ v u lam eps,
        IsConstrainedCostMQIOFeasible l A b xhat τ θ M1 M2 D 0 v u (t • c) lam eps := by
  classical
  constructor
  · rintro ⟨hc, hDc⟩
    obtain ⟨hmip_c, hnorm⟩ := mem_ioMipCostSet_iff.mp
      ((mem_qioCostSet_iff_mem_ioMipCostSet hbd hne hM1 hM2).mp hc)
    obtain ⟨v, u, eps, hmip, -, hc_cone⟩ := mem_ioMipConicSet_iff.mp hmip_c
    obtain ⟨lam, hlam0, hlamOut, hlamEq⟩ := mem_conicHullOfSet_iff.mp hc_cone
    have hv := (isIOMipFeasible_iff.mp hmip).1
    let M : ℝ := 1 + ∑ i : m, lam i
    have hMpos : 0 < M := by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hlam0 i]
    refine ⟨hnorm, M⁻¹, inv_pos.mpr hMpos, v, u, M⁻¹ • lam, eps,
      isConstrainedCostMQIOFeasible_iff.mpr ⟨hmip, fun r ↦ ?_, by rw [Matrix.mulVec_smul, hlamEq],
        fun i ↦ ?_⟩⟩
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hMpos.le) (hDc r)
    · refine ⟨mul_nonneg (inv_nonneg.mpr hMpos.le) (hlam0 i), ?_⟩
      rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
      · simp [hlamOut i (by simp [h0]), h0]
      · rw [h1, Pi.smul_apply, smul_eq_mul, inv_mul_le_one₀ hMpos]
        linarith [Finset.single_le_sum (fun j _ ↦ hlam0 j) (Finset.mem_univ i)]
  · rintro ⟨hnorm, t, ht, v, u, lam, eps, hfeas⟩
    have hc_ne : t • c ≠ 0 := fun h0 ↦ ne_zero_of_norm_toLp_eq_one hnorm
      ((smul_eq_zero.mp h0).resolve_left ht.ne')
    obtain ⟨hDtc, hqio⟩ := isConstrainedCostMQIOFeasible_sound (p := p) hbd hne hM1 hM2 hc_ne hfeas
    have hnorm_eq : ‖WithLp.toLp p (t • c)‖⁻¹ • (t • c) = c := by
      rw [show WithLp.toLp p (t • c) = t • WithLp.toLp p c from rfl, norm_smul,
        Real.norm_of_nonneg ht.le, hnorm, mul_one, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    refine ⟨by rwa [hnorm_eq] at hqio, fun r ↦ ?_⟩
    by_contra hpos
    have hr := hDtc r
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    simp only [Pi.zero_apply, not_le] at hpos; linarith [mul_pos ht hpos]

/-- Exact equivalence of constrained-cost `MQIO` for arbitrary `D *ᵥ c ≤ d` when `0 ≤ lam ≤ v` is
relaxed to the support condition `0 ≤ lam i` and `v i = 0 → lam i = 0`. -/
theorem constrainedCostMQIO_support_iff {m n kIdx rIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ}
    {D : Matrix rIdx n ℝ} {d : rIdx → ℝ} {c : n → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2) :
    (c ∈ qioCostSet p l A b xhat τ θ ∧ D *ᵥ c ≤ d) ↔
      ‖WithLp.toLp p c‖ = 1 ∧ ∃ v u lam eps,
        IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧ (∃ i, v i = 1) ∧
          D *ᵥ c ≤ d ∧ Aᵀ *ᵥ lam = c ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, v i = 0 → lam i = 0) := by
  constructor
  · rintro ⟨hc, hDc⟩
    obtain ⟨hmip_c, hnorm⟩ := mem_ioMipCostSet_iff.mp
      ((mem_qioCostSet_iff_mem_ioMipCostSet hbd hne hM1 hM2).mp hc)
    obtain ⟨v, u, eps, hmip, hvi, hc_cone⟩ := mem_ioMipConicSet_iff.mp hmip_c
    obtain ⟨lam, hlam0, hlamOut, hlamEq⟩ := mem_conicHullOfSet_iff.mp hc_cone
    exact ⟨hnorm, v, u, lam, eps, hmip, hvi, hDc, hlamEq, hlam0,
      fun i hv0 ↦ hlamOut i (by simp [hv0])⟩
  · rintro ⟨hnorm, v, u, lam, eps, hmip, hvi, hDc, hlamEq, hlam0, hlamOut⟩
    have hv := (isIOMipFeasible_iff.mp hmip).1
    have hcone : c ∈ conicHullOfSet A {i | v i = 1} := mem_conicHullOfSet_iff.mpr
      ⟨lam, hlam0,
        fun i hi ↦ hlamOut i (((Optimization.isBinary_iff _).mp (hv i)).resolve_right hi), hlamEq⟩
    exact ⟨(mem_qioCostSet_iff_mem_ioMipCostSet hbd hne hM1 hM2).mpr
      (mem_ioMipCostSet_iff.mpr ⟨mem_ioMipConicSet_iff.mpr ⟨v, u, eps, hmip, hvi, hcone⟩, hnorm⟩),
      hDc⟩

/-- Feasibility predicate for the observation-varying matrix MIP (`appx:Extensions`, L1455–1456),
where both `A^k` and `b^k` depend on `k : kIdx` and `c` lies in the intersection of the
observation-wise conic hulls for all chosen observations `u k = 1`. -/
def IsVaryingAMipFeasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : kIdx → Matrix m n ℝ) (b : kIdx → m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (v : kIdx → m → ℝ) (u : kIdx → ℝ) (c : n → ℝ)
    (lam : kIdx → m → ℝ) (eps : kIdx → n → ℝ) : Prop :=
  (∀ k i, Optimization.IsBinary (v k i)) ∧ (∀ k, Optimization.IsBinary (u k)) ∧
    (∀ k i, b k i ≤ (A k *ᵥ (xhat k - eps k)) i ∧
      (A k *ᵥ (xhat k - eps k)) i ≤ b k i + M1 * (1 - v k i)) ∧
    (∀ k, ‖WithLp.toLp l (eps k)‖ ≤ τ + M2 * (1 - u k)) ∧
    θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k ∧
    ∀ k, u k = 1 → (A k)ᵀ *ᵥ (lam k) = c ∧ ∀ i, 0 ≤ lam k i ∧ lam k i ≤ v k i

lemma isVaryingAMipFeasible_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : kIdx → Matrix m n ℝ) (b : kIdx → m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (v : kIdx → m → ℝ) (u : kIdx → ℝ) (c : n → ℝ)
    (lam : kIdx → m → ℝ) (eps : kIdx → n → ℝ) :
    IsVaryingAMipFeasible l A b xhat τ θ M1 M2 v u c lam eps =
      ((∀ k i, Optimization.IsBinary (v k i)) ∧ (∀ k, Optimization.IsBinary (u k)) ∧
        (∀ k i, b k i ≤ (A k *ᵥ (xhat k - eps k)) i ∧
          (A k *ᵥ (xhat k - eps k)) i ≤ b k i + M1 * (1 - v k i)) ∧
        (∀ k, ‖WithLp.toLp l (eps k)‖ ≤ τ + M2 * (1 - u k)) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k ∧
        ∀ k, u k = 1 → (A k)ᵀ *ᵥ (lam k) = c ∧ ∀ i, 0 ≤ lam k i ∧ lam k i ≤ v k i) := by rfl

@[simp]
lemma isVaryingAMipFeasible_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : kIdx → Matrix m n ℝ} {b : kIdx → m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {v : kIdx → m → ℝ} {u : kIdx → ℝ} {c : n → ℝ}
    {lam : kIdx → m → ℝ} {eps : kIdx → n → ℝ} :
    IsVaryingAMipFeasible l A b xhat τ θ M1 M2 v u c lam eps ↔
      (∀ k i, Optimization.IsBinary (v k i)) ∧ (∀ k, Optimization.IsBinary (u k)) ∧
        (∀ k i, b k i ≤ (A k *ᵥ (xhat k - eps k)) i ∧
          (A k *ᵥ (xhat k - eps k)) i ≤ b k i + M1 * (1 - v k i)) ∧
        (∀ k, ‖WithLp.toLp l (eps k)‖ ≤ τ + M2 * (1 - u k)) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k ∧
        ∀ k, u k = 1 → (A k)ᵀ *ᵥ (lam k) = c ∧ ∀ i, 0 ≤ lam k i ∧ lam k i ≤ v k i := by rfl

private lemma freeIneq_optimal_of_binary_mip {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x c : n → ℝ} {M1 : ℝ} {v y : m → ℝ}
    (hv : ∀ i, Optimization.IsBinary (v i))
    (hAb : ∀ i, b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i + M1 * (1 - v i))
    (hyc : Aᵀ *ᵥ y = c) (hy0 : ∀ i, 0 ≤ y i) (hyOut : ∀ i, v i = 0 → y i = 0) :
    IsFreeIneqPrimalOptimal A b c x ∧ IsFreeIneqDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  have hp : IsFreeIneqPrimalFeasible A b x := fun i ↦ (hAb i).1
  have hd : IsFreeIneqDualFeasible A c y := ⟨hyc, hy0⟩
  have hcs : ∀ i, ((A *ᵥ x) i - b i) * y i = 0 := fun i ↦ by
    rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
    · simp [hyOut i h0]
    · have hle := (hAb i).2; rw [h1, sub_self, mul_zero, add_zero] at hle
      simp [le_antisymm hle (hp.le_mulVec i)]
  exact ⟨isFreeIneqPrimalOptimal_of_complementary_slackness hp hd hcs,
    isFreeIneqDualOptimal_of_complementary_slackness hp hd hcs,
    (freeIneq_complementary_slackness_iff hp hd).mpr hcs⟩

/-- Soundness of observation-varying MIP `IsVaryingAMipFeasible`: for the chosen subset
`S = {k | u k = 1}` of size `≥ θ K`, every `k ∈ S` has `xhat k - eps k` primal optimal and `lam k`
dual optimal for `(A k, b k, c)`, with `‖eps k‖_l ≤ τ`. -/
theorem isVaryingAMipFeasible_sound {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : kIdx → Matrix m n ℝ} {b : kIdx → m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {v : kIdx → m → ℝ} {u : kIdx → ℝ} {c : n → ℝ}
    {lam : kIdx → m → ℝ} {eps : kIdx → n → ℝ}
    (hfeas : IsVaryingAMipFeasible l A b xhat τ θ M1 M2 v u c lam eps) :
    let S : Finset kIdx := @Finset.filter kIdx (fun k ↦ u k = 1) (Classical.decPred _) Finset.univ
    θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ) ∧
      ∀ k ∈ S,
        IsFreeIneqPrimalOptimal (A k) (b k) c (xhat k - eps k) ∧
        IsFreeIneqDualOptimal (A k) (b k) c (lam k) ∧
        c ⬝ᵥ (xhat k - eps k) = b k ⬝ᵥ lam k ∧ ‖WithLp.toLp l (eps k)‖ ≤ τ := by
  classical
  obtain ⟨hv, hu, hAb, heps, hcard, hcone⟩ := isVaryingAMipFeasible_iff.mp hfeas
  let S : Finset kIdx := Finset.univ.filter fun k ↦ u k = 1
  refine ⟨by simpa [S, ← sum_binary_eq_card_filter u hu] using hcard, fun k hk ↦ ?_⟩
  have huk : u k = 1 := (Finset.mem_filter.mp hk).2
  obtain ⟨hdualEq, hlam⟩ := hcone k huk
  obtain ⟨hp, hd, heq⟩ := freeIneq_optimal_of_binary_mip (hv k) (hAb k) hdualEq
    (fun i ↦ (hlam i).1) fun i hi ↦ le_antisymm (by linarith [(hlam i).2]) (hlam i).1
  exact ⟨hp, hd, heq, by simpa [huk] using heps k⟩

/-- Soundness of varying right-hand side `b^k` with shared constraint matrix `A`
(`appx:Extensions`, L1454–1455). -/
theorem mem_qioCostSet_varyingB_of_mip {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : kIdx → m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {v : m → ℝ} {u : kIdx → ℝ} {eps : kIdx → n → ℝ} {c : n → ℝ}
    (hv : ∀ i, Optimization.IsBinary (v i)) (hu : ∀ k, Optimization.IsBinary (u k))
    (hAb : ∀ k i, b k i ≤ (A *ᵥ (xhat k - eps k)) i ∧
      (A *ᵥ (xhat k - eps k)) i ≤ b k i + M1 * (1 - v i))
    (heps : ∀ k, ‖WithLp.toLp l (eps k)‖ ≤ τ + M2 * (1 - u k))
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k)
    (hc : c ∈ conicHullOfSet A {i | v i = 1}) :
    ∃ y : m → ℝ,
      let S : Finset kIdx := @Finset.filter kIdx (fun k ↦ u k = 1) (Classical.decPred _) Finset.univ
      θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ) ∧
        ∀ k ∈ S,
          IsFreeIneqPrimalOptimal A (b k) c (xhat k - eps k) ∧
          IsFreeIneqDualOptimal A (b k) c y ∧ ‖WithLp.toLp l (eps k)‖ ≤ τ := by
  classical
  obtain ⟨y, hy0, hyOut, hyc⟩ := mem_conicHullOfSet_iff.mp hc
  let S : Finset kIdx := Finset.univ.filter fun k ↦ u k = 1
  refine ⟨y, by simpa [S, ← sum_binary_eq_card_filter u hu] using hcard, fun k hk ↦ ?_⟩
  have huk : u k = 1 := (Finset.mem_filter.mp hk).2
  obtain ⟨hp, hd, -⟩ :=
    freeIneq_optimal_of_binary_mip hv (hAb k) hyc hy0 fun i hv0 ↦ hyOut i (by simp [hv0])
  exact ⟨hp, hd, by simpa [huk] using heps k⟩

/-- Parameter uncertainty persistence criterion (`appx:Extensions`, L1460–1464): if
`c ∈ Cbar ∩ conicHullOfSet Atilde Itilde` with `‖c‖_p = 1` and at least `θ K` observations lie
within `τ` of `⋂ i ∈ Itilde, facetSet Atilde btilde i`, then `c` remains inverse-feasible for the
realized problem `(Atilde, btilde)`. -/
theorem mem_qioCostSet_realized_of_uncertainty {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)]
    {Atilde : Matrix m n ℝ} {btilde : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ : ℝ}
    {Cbar : Set (n → ℝ)} {Itilde : Set m} {S : Finset kIdx} {c : n → ℝ}
    (hS : θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ))
    (hx : ∀ k ∈ S, ∃ xbar ∈ ⋂ i ∈ Itilde, facetSet Atilde btilde i,
      ‖WithLp.toLp l (xhat k - xbar)‖ ≤ τ)
    (hc : c ∈ Cbar ∩ conicHullOfSet Atilde Itilde) (hnorm : ‖WithLp.toLp p c‖ = 1) :
    c ∈ Cbar ∧ c ∈ qioCostSet p l Atilde btilde xhat τ θ :=
  ⟨hc.1, mem_qioCostSet_of_conicHull hS hx hc.2 hnorm⟩

end Extensions

end Papers.arxiv_1908_02376
