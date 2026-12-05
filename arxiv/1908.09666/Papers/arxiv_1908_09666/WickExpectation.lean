module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_09666.AdmissibleSeq
public import Papers.arxiv_1908_09666.WickTheorem

import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wick Monomial Expectations and Admissibility

Formalizes the remainder of Section 4 (Corollary 4.2 through Proposition 4.3, Eqs. (4.7)–(4.9))
of `arXiv:1908.09666v4` under standard Lean axioms:
- Appell differentiation of Wick powers (`partialDeriv_ne_wickPow_coeff`,
  `partialDeriv_wickPow_coeff`, `partialDeriv_pow_wickPow_coeff`), Wick monomial products
  `wickMonomialProd`, and repaired Corollary 4.2 (`wick_theorem_wickPow`,
  `wick_theorem_wickPow_coeff`, `wick_theorem_wickPow_coeff_zero_right`), plus the counterexample
  to Eq. (4.7) (`sourceCor4_2Rhs`, `cor4_2_source_formula_false`).
- Remark 4.3 (`symmUpper`, `isSymm_symmUpper`, `commute_formalStarSeries_symmUpper`,
  `diagBivectorOp_symmUpper`, `wickMonomialProd_toPowerSeries_symmUpper`).
- Definition 4.2 (`wickMonomialProd_coeff_eq_zero_of_gt`, `wickExpectation`,
  `wickMonomialProd_top_coeff_eq_algebraMap`, `wickExpectation_zero_eq`) and the counterexample
  to Eq. (4.9) (`sourceWickExpectationFormula`, `def4_2_source_formula_ne_wickExpectation`).
- Proposition 4.3 counterexamples (`prop4_3_nonzero_of_nonadmissible_diag`,
  `prop4_3_zero_of_admissible_zero_prop`, `prop4_3_zero_of_admissible_nonzero_offdiag`) and the
  repaired characterization `wickExpectation_ne_zero_iff_isAdmissibleSeq` (`K = 0`, `0 < K₁ i j`).

## Source correspondence
- Corollary 4.2 (`main.tex`, lines 1533–1556, Eq. (4.7)): source uses binomial coefficients
  `C(n_i, α_i)` instead of descending factorials `n_i^{\underline{α_i}}`
  (`cor4_2_source_formula_false`).
- Remark 4.3 (`main.tex`, lines 1558–1566): propagator symmetrization.
- Definition 4.2 (`main.tex`, lines 1582–1608, Eqs. (4.8)–(4.9)): Eq. (4.9) omits `∏_i n_i!`
  (`def4_2_source_formula_ne_wickExpectation`).
- Proposition 4.3 (`main.tex`, lines 1626–1629): fails when `K ≠ 0` or off-diagonal `K₁` vanishes
  or cancels; holds for `K = 0` and `0 < K₁ i j` (`i < j`).
-/

public section

namespace Papers.arxiv_1908_09666

open scoped Papers.arxiv_1908_09666

section WickExpectationSection

variable {d : ℕ} {𝒜 : Type*} [CommRing 𝒜] [Algebra ℝ 𝒜]

/-! ### Appell Identity and Corollary 4.2 (Eq. 4.7) -/

private lemma partialDeriv_ofSmoothFun_coordFun_pow (j i : Fin d) : ∀ k : ℕ,
    partialDeriv j (ofSmoothFun (𝒜 := 𝒜) (coordFun i ^ k)) =
      if j = i then (k : 𝒜) • ofSmoothFun (coordFun i ^ (k - 1)) else 0
  | 0 => by simp
  | 1 => by
    rw [pow_one, partialDeriv_coordFun]; split_ifs
    · rw [Nat.sub_self, pow_zero, map_one, Nat.cast_one, one_smul]
    · rfl
  | k + 2 => by
    have ih := partialDeriv_ofSmoothFun_coordFun_pow j i (k + 1)
    rw [pow_succ, map_mul, partialDeriv_mul, ih, partialDeriv_coordFun]; split_ifs
    · rw [Nat.add_sub_cancel, mul_one, smul_mul_assoc, ← map_mul, ← pow_succ,
        show k + 2 - 1 = k + 1 by omega]
      conv_rhs => rw [show k + 2 = (k + 1) + 1 from rfl, Nat.cast_succ, add_smul, one_smul]
    · simp

/-- Coordinate derivatives annihilate coefficients of `:x_i^l:_K` along `j ≠ i`. -/
theorem partialDeriv_ne_wickPow_coeff (K : Matrix (Fin d) (Fin d) 𝒜) {j i : Fin d} (hji : j ≠ i)
    (l r : ℕ) : partialDeriv j ((wickPow K i l).coeff r) = 0 := by
  rw [wickPow_coeff]; split_ifs
  · rw [map_smul, map_smul, partialDeriv_ofSmoothFun_coordFun_pow,
      ite_eq_right_iff.mpr fun h ↦ (hji h).elim, smul_zero, smul_zero]
  · exact map_zero _

/-- Appell identity for Wick power coefficients: `∂_i` lowers `l` by `1` multiplying by `l`. -/
theorem partialDeriv_wickPow_coeff (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l r : ℕ) :
    partialDeriv i ((wickPow K i l).coeff r) = (l : 𝒜) • (wickPow K i (l - 1)).coeff r := by
  rw [wickPow_coeff, wickPow_coeff]
  by_cases hr : 2 * r ≤ l
  · simp only [hr, ite_true, map_smul, partialDeriv_ofSmoothFun_coordFun_pow, ite_true]
    rcases eq_or_lt_of_le hr with heq | hlt
    · have hsub : l - 2 * r = 0 := by omega
      rw [hsub, Nat.cast_zero, zero_smul, smul_zero, smul_zero]
      symm; by_cases hl : l = 0
      · simp [hl]
      · rw [ite_eq_right_iff.mpr (by omega), smul_zero]
    · have hr1 : 2 * r ≤ l - 1 := by omega
      simp only [hr1, ite_true]
      rw [smul_smul, smul_smul, smul_smul, smul_smul, show l - 2 * r - 1 = l - 1 - 2 * r by omega]
      congr 1; rw [mul_assoc, mul_comm (K i i ^ r), ← mul_assoc]; congr 1
      rw [← map_natCast (algebraMap ℝ 𝒜) (l - 2 * r), ← map_natCast (algebraMap ℝ 𝒜) l,
        ← map_mul, ← map_mul]; congr 1
      have hfl : (l.factorial : ℝ) = (l : ℝ) * ((l - 1).factorial : ℝ) := by
        exact_mod_cast (show l.factorial = l * (l - 1).factorial by
          conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ,
            show l - 1 + 1 = l by omega])
      have hfs : ((l - 2 * r).factorial : ℝ) =
          ((l - 2 * r : ℕ) : ℝ) * ((l - 1 - 2 * r).factorial : ℝ) := by
        exact_mod_cast (show (l - 2 * r).factorial = (l - 2 * r) * (l - 1 - 2 * r).factorial by
          conv_lhs => rw [show l - 2 * r = (l - 1 - 2 * r) + 1 by omega, Nat.factorial_succ,
            show l - 1 - 2 * r + 1 = l - 2 * r by omega])
      have hsub_ne : ((l - 2 * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.cast_mul, Nat.cast_pow]; rw [hfl, hfs]; field_simp
  · have hr1 : ¬ (2 * r ≤ l - 1) := by omega
    simp [hr, hr1]

/-- Iterated Appell identity: `∂_i^α` lowers `:x_i^l:_K` to `l^{\underline{α}} :x_i^{l-α}:_K`. -/
theorem partialDeriv_pow_wickPow_coeff (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l α r : ℕ) :
    (partialDeriv i ^ α) ((wickPow K i l).coeff r) =
      (l.descFactorial α : 𝒜) • (wickPow K i (l - α)).coeff r := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, partialDeriv_wickPow_coeff, smul_smul,
      ← Nat.cast_mul, mul_comm, ← Nat.descFactorial_succ, Nat.sub_sub]

/-- The Wick monomial star product `:x₁^{n₁}:_K ★_{K₁} ⋯ ★_{K₁} :x_d^{n_d}:_K` in
`FormalStarSeries (starCoeffs K₁)`. -/
noncomputable def wickMonomialProd (K K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ) :
    FormalStarSeries (starCoeffs K₁) :=
  (List.ofFn fun i : Fin d ↦
    (⟨(wickPow K i (n i)).toPowerSeries⟩ : FormalStarSeries (starCoeffs K₁))).prod

theorem wickMonomialProd_def (K K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ) :
    wickMonomialProd K K₁ n = (List.ofFn fun i : Fin d ↦
      (⟨(wickPow K i (n i)).toPowerSeries⟩ : FormalStarSeries (starCoeffs K₁))).prod := by
  rfl

private lemma wickMonomialProd_toPowerSeries_eq (K K₁ : Matrix (Fin d) (Fin d) 𝒜)
    (n : Fin d → ℕ) :
    (wickMonomialProd K K₁ n).toPowerSeries =
      formalExpSeries (diagBivectorOp K₁) (∏ i : Fin d, (wickPow K i (n i)).toPowerSeries) := by
  rw [wickMonomialProd_def, coordStarProd_series_eq_formalExpSeries, List.prod_ofFn]
  intro i k j hji; rw [seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def]
  exact partialDeriv_ne_wickPow_coeff K hji (n i) k

/-- Corollary 4.2 (series form): changing the outer star-product propagator in a Wick monomial
from `K₁` to `K₂` via `exp(ℏ ∑_{i < j} ((K₁)_{ij} - (K₂)_{ij}) ∂_i ∂_j)`. -/
theorem wick_theorem_wickPow (K K₁ K₂ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ) :
    (wickMonomialProd K K₁ n).toPowerSeries =
      formalExpSeries (diagBivectorOp (K₁ - K₂)) (wickMonomialProd K K₂ n).toPowerSeries := by
  rw [wickMonomialProd_toPowerSeries_eq K K₁ n, wickMonomialProd_toPowerSeries_eq K K₂ n,
    formalExpSeries_comp (commute_diagBivectorOp _ _), diagBivectorOp_sub, sub_add_cancel]

private lemma prod_smul_fun {ι : Type*} (s : Finset ι) (c : ι → 𝒜) (g : ι → SmoothFunAlg d 𝒜) :
    (∏ i ∈ s, c i • g i) = (∏ i ∈ s, c i) • ∏ i ∈ s, g i := by
  simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]

/-- Corollary 4.2 (repaired Eq. 4.7): `ℏ^m` coefficient of `:x₁^{n₁}:_K ★_{K₁} ⋯ ★_{K₁}
:x_d^{n_d}:_K` expanded in `★_{K₂}`-products of lower Wick powers with descending factorials
`∏ i, (n i).descFactorial (M.rowSum i)`. -/
theorem wick_theorem_wickPow_coeff (K K₁ K₂ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ)
    (m : ℕ) :
    (wickMonomialProd K K₁ n).coeff m =
      ∑ p ∈ Finset.antidiagonal m, algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
        ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
          (M.multinomialCoeff : 𝒜) •
            ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) •
              ((∏ q ∈ upperPairs d, (K₁ q.1 q.2 - K₂ q.1 q.2) ^ M.val q.1 q.2) •
                (wickMonomialProd K K₂ (fun i ↦ n i - M.rowSum i)).coeff p.2)) := by
  rw [FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff, wick_theorem_wickPow K K₁ K₂ n,
    seriesCoeff_formalExpSeries]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  rw [wickMonomialProd_toPowerSeries_eq K K₂ n, seriesCoeff_formalExpSeries, map_sum]
  have hterm (q : ℕ × ℕ) :
      (diagBivectorOp (K₁ - K₂) ^ p.1) (algebraMap ℝ 𝒜 ((q.1.factorial : ℝ)⁻¹) •
          (diagBivectorOp K₂ ^ q.1)
            (seriesCoeff q.2 (∏ i : Fin d, (wickPow K i (n i)).toPowerSeries))) =
        ∑ M ∈ adjMatricesOfDeg d p.1, (M.multinomialCoeff : 𝒜) •
          ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) •
            ((∏ e ∈ upperPairs d, (K₁ e.1 e.2 - K₂ e.1 e.2) ^ M.val e.1 e.2) •
              (algebraMap ℝ 𝒜 ((q.1.factorial : ℝ)⁻¹) • (diagBivectorOp K₂ ^ q.1)
                (seriesCoeff q.2 (∏ i : Fin d,
                  (wickPow K i (n i - M.rowSum i)).toPowerSeries))))) := by
    rw [map_smul, ← mul_apply_eq_comp,
      (((commute_diagBivectorOp (K₁ - K₂) K₂).pow_left p.1).pow_right q.1).eq,
      mul_apply_eq_comp, seriesCoeff_eq_coeff, PowerSeries.coeff_prod, map_sum, map_sum]
    have hl_eq (l : Fin d →₀ ℕ) :
        (diagBivectorOp (K₁ - K₂) ^ p.1)
            (∏ i : Fin d, PowerSeries.coeff (l i) (wickPow K i (n i)).toPowerSeries) =
          ∑ M ∈ adjMatricesOfDeg d p.1, (M.multinomialCoeff : 𝒜) •
            ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) •
              ((∏ e ∈ upperPairs d, (K₁ e.1 e.2 - K₂ e.1 e.2) ^ M.val e.1 e.2) •
                ∏ i : Fin d,
                  PowerSeries.coeff (l i) (wickPow K i (n i - M.rowSum i)).toPowerSeries)) := by
      simp_rw [← FormalStarSeries.coeff_def]
      rw [diagBivectorOp_pow_prod_of_supp (K₁ - K₂) p.1 _
        (fun j i hij ↦ partialDeriv_ne_wickPow_coeff K hij (n j) (l j))]
      refine Finset.sum_congr rfl fun M _ ↦ congrArg _ ?_
      simp_rw [partialDeriv_pow_wickPow_coeff, prod_smul_fun Finset.univ, Matrix.sub_apply]
      rw [smul_comm]
    simp_rw [hl_eq, map_sum, map_smul]; rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    simp only [← Finset.smul_sum]
    rw [smul_comm (algebraMap ℝ 𝒜 ((q.1.factorial : ℝ)⁻¹)),
      smul_comm (algebraMap ℝ 𝒜 ((q.1.factorial : ℝ)⁻¹)),
      smul_comm (algebraMap ℝ 𝒜 ((q.1.factorial : ℝ)⁻¹))]
    congr 4; rw [← map_sum, seriesCoeff_eq_coeff, PowerSeries.coeff_prod]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_comm]
  have hfilt :
      ∑ M ∈ adjMatricesOfDeg d p.1, (M.multinomialCoeff : 𝒜) •
        ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) •
          ((∏ e ∈ upperPairs d, (K₁ e.1 e.2 - K₂ e.1 e.2) ^ M.val e.1 e.2) •
            (wickMonomialProd K K₂ (fun i ↦ n i - M.rowSum i)).coeff p.2)) =
      ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
        (M.multinomialCoeff : 𝒜) •
          ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) •
            ((∏ e ∈ upperPairs d, (K₁ e.1 e.2 - K₂ e.1 e.2) ^ M.val e.1 e.2) •
              (wickMonomialProd K K₂ (fun i ↦ n i - M.rowSum i)).coeff p.2)) := by
    refine (Finset.sum_filter_of_ne fun M _ hne i ↦ by_contra fun hgt ↦ hne ?_).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hgt), Nat.cast_zero]),
      zero_smul, smul_zero]
  rw [← hfilt]; refine Finset.sum_congr rfl fun M _ ↦ ?_
  simp only [← Finset.smul_sum]; congr 3
  rw [FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff,
    wickMonomialProd_toPowerSeries_eq K K₂, seriesCoeff_formalExpSeries]

/-- Corollary 4.2 specialized to `K₂ = 0`. -/
theorem wick_theorem_wickPow_coeff_zero_right (K K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ)
    (m : ℕ) :
    (wickMonomialProd K K₁ n).coeff m =
      ∑ p ∈ Finset.antidiagonal m, algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
        ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
          (M.multinomialCoeff : 𝒜) •
            ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) •
              ((∏ q ∈ upperPairs d, K₁ q.1 q.2 ^ M.val q.1 q.2) •
                PowerSeries.coeff p.2
                  (∏ i : Fin d, (wickPow K i (n i - M.rowSum i)).toPowerSeries))) := by
  rw [wick_theorem_wickPow_coeff K K₁ 0 n m]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ (Finset.sum_congr rfl fun M _ ↦ ?_)
  have hzero n' : (wickMonomialProd K (0 : Matrix (Fin d) (Fin d) 𝒜) n').coeff p.2 =
      PowerSeries.coeff p.2 (∏ i : Fin d, (wickPow K i (n' i)).toPowerSeries) := by
    rw [FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff,
      wickMonomialProd_toPowerSeries_eq K 0 n', diagBivectorOp_zero, formalExpSeries_zero,
      seriesCoeff_eq_coeff]
  simp only [Matrix.zero_apply, sub_zero, hzero]

/-- The uncorrected right-hand side of Eq. (4.7) in `arXiv:1908.09666v4` (`main.tex`, lines
1534–1555), using binomial coefficients `n_i.choose (M.rowSum i)` without `(M.rowSum i)!`. -/
noncomputable def sourceCor4_2Rhs (K K₁ K₂ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ)
    (m : ℕ) : SmoothFunAlg d 𝒜 :=
  ∑ p ∈ Finset.antidiagonal m, algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
    ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
      (M.multinomialCoeff : 𝒜) •
        ((∏ i : Fin d, ((n i).choose (M.rowSum i) : 𝒜)) •
          ((∏ q ∈ upperPairs d, (K₁ q.1 q.2 - K₂ q.1 q.2) ^ M.val q.1 q.2) •
            (wickMonomialProd K K₂ (fun i ↦ n i - M.rowSum i)).coeff p.2))

private lemma wickPow_zero_coeff (l : Fin d) (r k : ℕ) :
    (wickPow (0 : Matrix (Fin d) (Fin d) 𝒜) l r).coeff k =
      if k = 0 then ofSmoothFun (coordFun l ^ r) else 0 := by
  cases k with
  | zero =>
    have h1 : (r.factorial : ℝ) / ((2 ^ 0 * Nat.factorial 0 * Nat.factorial r : ℕ) : ℝ) = 1 := by
      have : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      simp only [pow_zero, Nat.factorial_zero, mul_one, one_mul]; exact div_self this
    rw [wickPow_coeff, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.zero_le _)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_zero, Nat.sub_zero, h1, map_one, one_smul,
      pow_zero, one_smul]
  | succ k => simp [wickPow_coeff, zero_pow (Nat.succ_ne_zero k)]

private lemma evalAt_zero_prod_wickPow_zero (n' : Fin d → ℕ) (r : ℕ) :
    evalAt (0 : EuclideanSpace ℝ (Fin d)) (PowerSeries.coeff r (∏ i : Fin d,
        (wickPow (0 : Matrix (Fin d) (Fin d) 𝒜) i (n' i)).toPowerSeries)) =
      if r = 0 ∧ ∀ i, n' i = 0 then 1 else 0 := by
  rw [PowerSeries.coeff_prod]
  cases r with
  | zero =>
    rw [Finset.finsuppAntidiag_zero, Finset.sum_singleton, map_prod]
    have hf i : evalAt (0 : EuclideanSpace ℝ (Fin d))
        ((wickPow (0 : Matrix (Fin d) (Fin d) 𝒜) i (n' i)).coeff 0) =
        if n' i = 0 then 1 else 0 := by
      simp only [wickPow_zero_coeff, ite_true, evalAt_ofSmoothFun]
      change algebraMap ℝ 𝒜 ((coordFun i ⟨0, trivial⟩) ^ n' i) = _
      rw [coordFun_apply]; cases n' i <;> simp
    simp_rw [Finsupp.coe_zero, Pi.zero_apply, ← FormalStarSeries.coeff_def, hf]
    by_cases hall : ∀ i, n' i = 0
    · simp [hall]
    · simp only [hall, and_false, ite_false]; push Not at hall; obtain ⟨i, hi⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | succ r =>
    simp only [Nat.succ_ne_zero, false_and, ite_false, map_sum]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i : Fin d, l i ≠ 0 := by
      by_contra hall; push Not at hall
      have hs := (Finset.mem_finsuppAntidiag.mp hl).1; simp [hall] at hs
    exact (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [← FormalStarSeries.coeff_def, wickPow_zero_coeff, ite_eq_right_iff.mpr (by omega),
        map_zero]))

private lemma upperPairs_two : upperPairs 2 = {(0, 1)} := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [mem_upperPairs]

private lemma adjacencyMatrix_ext_upper {m : ℕ} {M N : AdjacencyMatrix m}
    (h : ∀ p ∈ upperPairs m, M.val p.1 p.2 = N.val p.1 p.2) : M = N := by
  ext a b; rcases lt_trichotomy a b with hab | rfl | hba
  · exact h (a, b) (mem_upperPairs.mpr hab)
  · rw [M.diag_zero, N.diag_zero]
  · rw [M.isSymm, N.isSymm]; exact h (b, a) (mem_upperPairs.mpr hba)

private lemma upperSum_two_eq (M : AdjacencyMatrix 2) : M.upperSum = M.val 0 1 := by
  have hdeg := M.deg_eq_two_mul_upperSum
  have hsum : M.deg = 2 * M.val 0 1 := by
    rw [M.deg_eq_sum_rowSum, Fin.sum_univ_two, M.rowSum_eq_sum_upper, M.rowSum_eq_sum_upper,
      upperPairs_two, Finset.sum_singleton]
    simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; omega
  omega

private lemma adjMatricesOfDeg_two (k : ℕ) :
    adjMatricesOfDeg 2 k = {AdjacencyMatrix.ofUpper fun _ ↦ k} := by
  let M₀ : AdjacencyMatrix 2 := AdjacencyMatrix.ofUpper fun _ ↦ k
  ext M; simp only [mem_adjMatricesOfDeg, Finset.mem_singleton]
  refine ⟨fun hdeg ↦ adjacencyMatrix_ext_upper fun p hp ↦ ?_, ?_⟩
  · rw [upperPairs_two, Finset.mem_singleton] at hp; subst hp
    rw [AdjacencyMatrix.ofUpper_val_of_lt _ (by decide)]
    dsimp only; have := M.deg_eq_two_mul_upperSum; have := upperSum_two_eq M; omega
  · rintro rfl; rw [M₀.deg_eq_two_mul_upperSum, upperSum_two_eq M₀,
      AdjacencyMatrix.ofUpper_val_of_lt _ (by decide)]

private lemma multinomialCoeff_eq_one_of_two (M : AdjacencyMatrix 2) :
    M.multinomialCoeff = 1 := by
  have hspec := M.multinomialCoeff_spec
  rw [upperPairs_two, Finset.prod_singleton, upperSum_two_eq M] at hspec
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (by simpa [mul_one] using hspec)

/-- Counterexample to Eq. (4.7) (`main.tex`, lines 1534–1555): for `d = 2`, `𝒜 = ℝ`, `K = 0`,
`K₁ = !![0, 1; 1, 0]`, `K₂ = 0`, `n = ![2, 2]`, and `m = 2`, the true `ℏ^2` coefficient evaluates
to `2` whereas `sourceCor4_2Rhs` evaluates to `1 / 2`. -/
theorem cor4_2_source_formula_false :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 0
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let n : Fin 2 → ℕ := ![2, 2]
    evalAt (0 : EuclideanSpace ℝ (Fin 2)) ((wickMonomialProd K K₁ n).coeff 2) = 2 ∧
      evalAt (0 : EuclideanSpace ℝ (Fin 2)) (sourceCor4_2Rhs K K₁ K₂ n 2) = 1 / 2 ∧
      (wickMonomialProd K K₁ n).coeff 2 ≠ sourceCor4_2Rhs K K₁ K₂ n 2 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := 0
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
  let K₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let n : Fin 2 → ℕ := ![2, 2]
  have hm0 n' r : evalAt (0 : EuclideanSpace ℝ (Fin 2)) ((wickMonomialProd K K₂ n').coeff r) =
      if r = 0 ∧ ∀ i, n' i = 0 then 1 else 0 := by
    rw [FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff, wickMonomialProd_toPowerSeries_eq,
      diagBivectorOp_zero, formalExpSeries_zero, seriesCoeff_eq_coeff]
    exact evalAt_zero_prod_wickPow_zero n' r
  have hrow2 : (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 2).rowSum = fun _ ↦ 2 := by
    ext i; rw [AdjacencyMatrix.rowSum_eq_sum_upper, upperPairs_two]; fin_cases i <;> simp
  have heval_sum (w : AdjacencyMatrix 2 → ℝ) :
      (∑ p ∈ Finset.antidiagonal 2, ((p.1.factorial : ℝ)⁻¹) •
        ∑ M ∈ (adjMatricesOfDeg 2 p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
          (M.multinomialCoeff : ℝ) • ((w M) •
            ((∏ q ∈ upperPairs 2, (K₁ q.1 q.2 - K₂ q.1 q.2) ^ M.val q.1 q.2) •
              evalAt (0 : EuclideanSpace ℝ (Fin 2))
                ((wickMonomialProd K K₂ (fun i ↦ n i - M.rowSum i)).coeff p.2)))) =
      (1 / 2 : ℝ) * w (AdjacencyMatrix.ofUpper fun _ ↦ 2) := by
    rw [Finset.sum_eq_single (2, 0)]
    · have hM2 : ((adjMatricesOfDeg 2 2).filter fun M ↦ ∀ i, M.rowSum i ≤ n i) =
          {AdjacencyMatrix.ofUpper fun _ ↦ 2} := by
        have hle : ∀ i : Fin 2, (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 2).rowSum i ≤ n i := by
          intro i; rw [hrow2]; fin_cases i <;> decide
        simp [adjMatricesOfDeg_two, hle]
      have hn0 : ∀ i, n i - (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 2).rowSum i = 0 := by
        intro i; rw [hrow2]; fin_cases i <;> decide
      rw [hM2, Finset.sum_singleton, multinomialCoeff_eq_one_of_two, upperPairs_two,
        Finset.prod_singleton, AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1),
        hm0 _ 0, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, hn0⟩))]
      simp [K₁, K₂]
    · rintro ⟨a, b⟩ hab hne; rcases b with _ | b
      · exact (hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hab; omega) rfl)).elim
      · simp [hm0 _ (b + 1)]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  have hlhs : evalAt (0 : EuclideanSpace ℝ (Fin 2)) ((wickMonomialProd K K₁ n).coeff 2) = 2 := by
    rw [wick_theorem_wickPow_coeff K K₁ K₂ n 2, map_sum]
    simp only [map_smul, map_sum, Algebra.algebraMap_self, RingHom.id_apply]
    rw [heval_sum fun M ↦ (∏ i : Fin 2, ((n i).descFactorial (M.rowSum i) : ℝ)), hrow2]
    simp [n]
  have hrhs : evalAt (0 : EuclideanSpace ℝ (Fin 2)) (sourceCor4_2Rhs K K₁ K₂ n 2) = 1 / 2 := by
    rw [sourceCor4_2Rhs, map_sum]
    simp only [map_smul, map_sum, Algebra.algebraMap_self, RingHom.id_apply]
    rw [heval_sum fun M ↦ (∏ i : Fin 2, ((n i).choose (M.rowSum i) : ℝ)), hrow2]
    simp [n]
  exact ⟨hlhs, hrhs, fun h ↦ by
    have := congrArg (evalAt (0 : EuclideanSpace ℝ (Fin 2))) h; linarith⟩

/-! ### Remark 4.3: Symmetrization to Commutative Star Products -/

omit [CommRing 𝒜] [Algebra ℝ 𝒜] in
/-- Upper-triangular symmetrization of `K`, agreeing with `K` on `i ≤ j`. -/
def symmUpper (K : Matrix (Fin d) (Fin d) 𝒜) : Matrix (Fin d) (Fin d) 𝒜 :=
  Matrix.of fun i j ↦ if i < j then K i j else if j < i then K j i else K i i

omit [CommRing 𝒜] [Algebra ℝ 𝒜] in
@[simp]
theorem symmUpper_apply_of_lt (K : Matrix (Fin d) (Fin d) 𝒜) {i j : Fin d} (hij : i < j) :
    symmUpper K i j = K i j := by
  simp [symmUpper, hij]

omit [CommRing 𝒜] [Algebra ℝ 𝒜] in
theorem isSymm_symmUpper (K : Matrix (Fin d) (Fin d) 𝒜) : (symmUpper K).IsSymm := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [symmUpper, hij, not_lt_of_gt hij]
  · simp [symmUpper]
  · simp [symmUpper, hji, not_lt_of_gt hji]

/-- Remark 4.3 (commutativity): the star product for `symmUpper K` is commutative. -/
theorem commute_formalStarSeries_symmUpper (K : Matrix (Fin d) (Fin d) 𝒜)
    (f g : FormalStarSeries (starCoeffs (symmUpper K))) : f * g = g * f :=
  (commute_formalStarSeries_iff_isSymm (symmUpper K)).mpr (isSymm_symmUpper K) f g

theorem diagBivectorOp_symmUpper (K : Matrix (Fin d) (Fin d) 𝒜) :
    diagBivectorOp (symmUpper K) = diagBivectorOp K := LinearMap.ext fun _ ↦ by
  simp only [diagBivectorOp_apply]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [symmUpper_apply_of_lt K (mem_upperPairs.mp hp)]

/-- Remark 4.3: replacing `K₁` by `symmUpper K₁` preserves the Wick monomial power series. -/
theorem wickMonomialProd_toPowerSeries_symmUpper (K K₁ : Matrix (Fin d) (Fin d) 𝒜)
    (n : Fin d → ℕ) :
    (wickMonomialProd K K₁ n).toPowerSeries =
      (wickMonomialProd K (symmUpper K₁) n).toPowerSeries := by
  rw [wickMonomialProd_toPowerSeries_eq, wickMonomialProd_toPowerSeries_eq,
    diagBivectorOp_symmUpper]

/-! ### Definition 4.2 (Eqs. (4.8)–(4.9)) and Proposition 4.3 -/

private lemma prod_wickPow_coeff_eq_zero_of_lt (K : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ)
    {r : ℕ} (h : ∑ i : Fin d, n i < 2 * r) :
    PowerSeries.coeff r (∏ i : Fin d, (wickPow K i (n i)).toPowerSeries) = 0 := by
  rw [PowerSeries.coeff_prod]; refine Finset.sum_eq_zero fun l hl ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin d, n i < 2 * l i := by
    by_contra hall; push Not at hall
    have hsum : ∑ i : Fin d, 2 * l i ≤ ∑ i : Fin d, n i := Finset.sum_le_sum fun i _ ↦ hall i
    rw [← Finset.mul_sum, (Finset.mem_finsuppAntidiag.mp hl).1] at hsum; omega
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [← FormalStarSeries.coeff_def, wickPow_coeff, ite_eq_right_iff.mpr (by omega)])

/-- Polynomial degree bound in `ℏ`: `:x₁^{n₁}:_K ★_{K₁} ⋯ ★_{K₁} :x_d^{n_d}:_K` has zero `ℏ^m`
coefficient whenever `∑ i, n i < 2 * m`. -/
theorem wickMonomialProd_coeff_eq_zero_of_gt (K K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ)
    {m : ℕ} (h : ∑ i : Fin d, n i < 2 * m) : (wickMonomialProd K K₁ n).coeff m = 0 := by
  rw [wick_theorem_wickPow_coeff_zero_right]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.sum_eq_zero fun M hM ↦ ?_, smul_zero]
  have hp_eq := Finset.mem_antidiagonal.mp hp
  have hM' := Finset.mem_filter.mp hM
  have hdeg : ∑ i : Fin d, M.rowSum i = 2 * p.1 := by
    rw [← M.deg_eq_sum_rowSum, (mem_adjMatricesOfDeg.mp hM'.1)]
  have hsub : ∑ i : Fin d, (n i - M.rowSum i) < 2 * p.2 := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hM'.2 i
    have hsum_sub : ∑ i : Fin d, (n i - M.rowSum i) + ∑ i : Fin d, M.rowSum i =
        ∑ i : Fin d, n i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hM'.2 i)
    omega
  rw [prod_wickPow_coeff_eq_zero_of_lt K (fun i ↦ n i - M.rowSum i) hsub, smul_zero, smul_zero,
    smul_zero]

/-- Definition 4.2: the expectation `⟨:x₁^{n₁}:_K ★_{K₁} ⋯ ★_{K₁} :x_d^{n_d}:_K⟩` as the
constant coefficient of `ℏ^{(∑ n_i) / 2}` when `∑ n_i` is even, and `0` when `∑ n_i` is odd. -/
noncomputable def wickExpectation (K K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ) : 𝒜 :=
  if Even (∑ i : Fin d, n i) then evalAt 0 ((wickMonomialProd K K₁ n).coeff ((∑ i, n i) / 2))
  else 0

theorem wickExpectation_def (K K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ) :
    wickExpectation K K₁ n = if Even (∑ i : Fin d, n i) then
      evalAt 0 ((wickMonomialProd K K₁ n).coeff ((∑ i, n i) / 2)) else 0 := by rfl

private lemma isConst_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothFunAlg d 𝒜)
    (hf : ∀ x ∈ s, ∃ c : 𝒜, f x = algebraMap 𝒜 (SmoothFunAlg d 𝒜) c) :
    ∃ c : 𝒜, (∑ x ∈ s, f x) = algebraMap 𝒜 (SmoothFunAlg d 𝒜) c := by
  classical induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ca, hca⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨cs, hcs⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact ⟨ca + cs, by rw [Finset.sum_insert ha, hca, hcs, map_add]⟩

private lemma isConst_prod {ι : Type*} (s : Finset ι) (f : ι → SmoothFunAlg d 𝒜)
    (hf : ∀ x ∈ s, ∃ c : 𝒜, f x = algebraMap 𝒜 (SmoothFunAlg d 𝒜) c) :
    ∃ c : 𝒜, (∏ x ∈ s, f x) = algebraMap 𝒜 (SmoothFunAlg d 𝒜) c := by
  classical induction s using Finset.induction_on with
  | empty => exact ⟨1, (map_one _).symm⟩
  | insert a s ha ih =>
    obtain ⟨ca, hca⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨cs, hcs⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact ⟨ca * cs, by rw [Finset.prod_insert ha, hca, hcs, map_mul]⟩

private lemma isConst_smul (a : 𝒜) {x : SmoothFunAlg d 𝒜}
    (hx : ∃ c : 𝒜, x = algebraMap 𝒜 (SmoothFunAlg d 𝒜) c) :
    ∃ c : 𝒜, a • x = algebraMap 𝒜 (SmoothFunAlg d 𝒜) c := by
  obtain ⟨c, rfl⟩ := hx; exact ⟨a * c, by rw [Algebra.smul_def, map_mul]⟩

/-- When `∑ i, n i = 2 * m`, the top `ℏ^m` coefficient of `wickMonomialProd K K₁ n` equals
`algebraMap 𝒜 (SmoothFunAlg d 𝒜) (wickExpectation K K₁ n)`. -/
theorem wickMonomialProd_top_coeff_eq_algebraMap (K K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ)
    {m : ℕ} (hm : ∑ i : Fin d, n i = 2 * m) :
    (wickMonomialProd K K₁ n).coeff m =
      algebraMap 𝒜 (SmoothFunAlg d 𝒜) (wickExpectation K K₁ n) := by
  suffices h : ∃ c : 𝒜, (wickMonomialProd K K₁ n).coeff m = algebraMap 𝒜 (SmoothFunAlg d 𝒜) c by
    obtain ⟨c, hc⟩ := h
    have hev : wickExpectation K K₁ n = c := by
      rw [wickExpectation_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨m, by omega⟩).elim),
        show (∑ i, n i) / 2 = m by omega, hc, (evalAt 0).commutes]; simp
    rw [hc, hev]
  rw [wick_theorem_wickPow_coeff_zero_right]
  refine isConst_sum _ _ fun p hp ↦ isConst_smul _ (isConst_sum _ _ fun M hM ↦
    isConst_smul _ (isConst_smul _ (isConst_smul _ ?_)))
  rw [PowerSeries.coeff_prod]; refine isConst_sum _ _ fun l hl ↦ ?_
  by_cases hle : ∀ i : Fin d, 2 * l i ≤ n i - M.rowSum i
  · have hsum_le : ∑ i : Fin d, (2 * l i + M.rowSum i) ≤ ∑ i : Fin d, n i :=
      Finset.sum_le_sum fun i _ ↦ by have := hle i; have := (Finset.mem_filter.mp hM).2 i; omega
    have hsum_eq : ∑ i : Fin d, (2 * l i + M.rowSum i) = ∑ i : Fin d, n i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, (Finset.mem_finsuppAntidiag.mp hl).1,
        ← M.deg_eq_sum_rowSum, mem_adjMatricesOfDeg.mp (Finset.mem_filter.mp hM).1]
      have := Finset.mem_antidiagonal.mp hp; omega
    have heq : ∀ i : Fin d, 2 * l i = n i - M.rowSum i := fun i ↦ by
      have := Finset.sum_eq_sum_iff_of_le (fun j _ ↦ by
        have := hle j; have := (Finset.mem_filter.mp hM).2 j; omega) |>.mp hsum_eq i
        (Finset.mem_univ i)
      omega
    refine isConst_prod _ _ fun i _ ↦ ?_
    rw [← FormalStarSeries.coeff_def, wickPow_coeff,
      ite_eq_left_iff.mpr (fun h ↦ (h (by have := heq i; omega)).elim),
      show n i - M.rowSum i - 2 * l i = 0 by have := heq i; omega, pow_zero, map_one]
    exact isConst_smul _ (isConst_smul _ ⟨1, (map_one _).symm⟩)
  · push Not at hle; obtain ⟨i₀, hi₀⟩ := hle
    exact ⟨0, by rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [← FormalStarSeries.coeff_def, wickPow_coeff, ite_eq_right_iff.mpr (by omega)]),
      map_zero]⟩

/-- Definition 4.2 (repaired Eq. (4.9) for `K = 0`). -/
theorem wickExpectation_zero_eq (K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ) {m : ℕ}
    (hm : ∑ i : Fin d, n i = 2 * m) :
    wickExpectation 0 K₁ n = algebraMap ℝ 𝒜 ((m.factorial : ℝ)⁻¹) *
      ∑ M ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i,
        (M.multinomialCoeff : 𝒜) * ((∏ i : Fin d, (n i).factorial : ℕ) : 𝒜) *
          ∏ p ∈ upperPairs d, K₁ p.1 p.2 ^ M.val p.1 p.2 := by
  rw [wickExpectation_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨m, by omega⟩).elim),
    show (∑ i, n i) / 2 = m by omega, wick_theorem_wickPow_coeff_zero_right, map_sum,
    Finset.sum_eq_single (m, 0)]
  · simp only [map_smul, map_sum, smul_eq_mul]; congr 1
    have hfilt : ((adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i ≤ n i).filter
        (fun M ↦ ∀ i, n i - M.rowSum i = 0) =
        (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i := by
      ext M; simp only [Finset.mem_filter]; refine ⟨fun h ↦ ⟨h.1.1, fun i ↦ by
        have := h.1.2 i; have := h.2 i; omega⟩, fun h ↦ ⟨⟨h.1, fun i ↦ le_of_eq (h.2 i)⟩,
        fun i ↦ by rw [h.2 i, Nat.sub_self]⟩⟩
    have hsum : (∑ M ∈ ((adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i ≤ n i).filter
          fun M ↦ ∀ i, n i - M.rowSum i = 0,
          (M.multinomialCoeff : 𝒜) * ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) *
            ((∏ q ∈ upperPairs d, K₁ q.1 q.2 ^ M.val q.1 q.2) *
              evalAt (0 : EuclideanSpace ℝ (Fin d)) (PowerSeries.coeff 0
                (∏ i : Fin d, (wickPow 0 i (n i - M.rowSum i)).toPowerSeries))))) =
        ∑ M ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
          (M.multinomialCoeff : 𝒜) * ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : 𝒜)) *
            ((∏ q ∈ upperPairs d, K₁ q.1 q.2 ^ M.val q.1 q.2) *
              evalAt (0 : EuclideanSpace ℝ (Fin d)) (PowerSeries.coeff 0
                (∏ i : Fin d, (wickPow 0 i (n i - M.rowSum i)).toPowerSeries)))) := by
      refine Finset.sum_filter_of_ne fun M _ hne ↦ by_contra fun hnot ↦ hne ?_
      rw [evalAt_zero_prod_wickPow_zero, ite_eq_right_iff.mpr (fun h ↦ (hnot h.2).elim),
        mul_zero, mul_zero, mul_zero]
    rw [← hsum, hfilt]; refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hrow := (Finset.mem_filter.mp hM).2
    have hsub0 : ∀ i, n i - M.rowSum i = 0 := fun i ↦ by rw [hrow i, Nat.sub_self]
    rw [evalAt_zero_prod_wickPow_zero, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, hsub0⟩)),
      mul_one, ← mul_assoc]
    simp_rw [hrow, Nat.descFactorial_self, Nat.cast_prod]
  · rintro ⟨a, b⟩ hab hne; rcases b with _ | b
    · exact (hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hab; omega) rfl)).elim
    · rw [map_smul, map_sum]; simp [map_smul, evalAt_zero_prod_wickPow_zero]
  · intro h; exact (h (Finset.mem_antidiagonal.mpr (add_zero m))).elim

/-- The uncorrected expectation formula Eq. (4.9) of `arXiv:1908.09666v4` (`main.tex`, lines
1598–1607), which omits `∏ i, (n i)!`. -/
noncomputable def sourceWickExpectationFormula (K₁ : Matrix (Fin d) (Fin d) 𝒜) (n : Fin d → ℕ) :
    𝒜 :=
  if Even (∑ i : Fin d, n i) then
    let m := (∑ i : Fin d, n i) / 2
    algebraMap ℝ 𝒜 ((m.factorial : ℝ)⁻¹) *
      ∑ M ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i,
        (M.multinomialCoeff : 𝒜) * ∏ p ∈ upperPairs d, K₁ p.1 p.2 ^ M.val p.1 p.2
  else 0

/-- Counterexample to Eq. (4.9) (`main.tex`, lines 1598–1607): for `d = 2`, `K = 0`,
`K₁ = !![0, 1; 1, 0]`, and `n = ![2, 2]`, `wickExpectation 0 K₁ n = 2` whereas
`sourceWickExpectationFormula K₁ n = 1 / 2`. -/
theorem def4_2_source_formula_ne_wickExpectation :
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
    let n : Fin 2 → ℕ := ![2, 2]
    wickExpectation 0 K₁ n = 2 ∧ sourceWickExpectationFormula K₁ n = 1 / 2 ∧
      sourceWickExpectationFormula K₁ n ≠ wickExpectation 0 K₁ n := by
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
  let n : Fin 2 → ℕ := ![2, 2]
  have hrow2 : ∀ i : Fin 2, (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 2).rowSum i = n i := by
    intro i; rw [AdjacencyMatrix.rowSum_eq_sum_upper, upperPairs_two]; fin_cases i <;> simp [n]
  have hfilt : ((adjMatricesOfDeg 2 2).filter fun M ↦ ∀ i, M.rowSum i = n i) =
      {AdjacencyMatrix.ofUpper fun _ ↦ 2} := by simp [adjMatricesOfDeg_two, hrow2]
  have hw : wickExpectation 0 K₁ n = 2 := by
    rw [wickExpectation_zero_eq K₁ n (m := 2) (by decide), hfilt, Finset.sum_singleton,
      multinomialCoeff_eq_one_of_two, upperPairs_two, Finset.prod_singleton,
      AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]
    simp [K₁, n, Fin.prod_univ_two]; norm_num
  have hs : sourceWickExpectationFormula K₁ n = 1 / 2 := by
    rw [sourceWickExpectationFormula, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨2, by decide⟩))]
    dsimp only; rw [show (∑ i : Fin 2, n i) / 2 = 2 by decide, hfilt, Finset.sum_singleton,
      multinomialCoeff_eq_one_of_two, upperPairs_two, Finset.prod_singleton,
      AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]
    simp [K₁]
  exact ⟨hw, hs, by linarith⟩

/-- Counterexample to Proposition 4.3 (`main.tex`, lines 1626–1629) when `K ≠ 0`: for `d = 2`,
`n = ![3, 1]` (positive, `¬ IsAdmissibleSeq n`), symmetric `K = constPropMatrix 1 2`, and
symmetric off-diagonal-nonzero `K₁ = !![0, 1; 1, 0]`, `wickExpectation K K₁ n = 3 ≠ 0`. -/
theorem prop4_3_nonzero_of_nonadmissible_diag :
    let K : Matrix (Fin 2) (Fin 2) ℝ := constPropMatrix 1 2
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
    let n : Fin 2 → ℕ := ![3, 1]
    (∀ i, 0 < n i) ∧ K.IsSymm ∧ K₁.IsSymm ∧ (∀ i j, i ≠ j → K₁ i j ≠ 0) ∧
      ¬ IsAdmissibleSeq n ∧ wickExpectation K K₁ n = 3 ∧ wickExpectation K K₁ n ≠ 0 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := constPropMatrix 1 2
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
  let n : Fin 2 → ℕ := ![3, 1]
  have hpos : ∀ i, 0 < n i := fun i ↦ by fin_cases i <;> decide
  have hK : K.IsSymm := by ext a b; simp [K]
  have hK₁ : K₁.IsSymm := by ext a b; simp [K₁, eq_comm]
  have hnz : ∀ i j, i ≠ j → K₁ i j ≠ 0 := fun i j h ↦ by simp [K₁, h]
  have hn_adm : ¬ IsAdmissibleSeq n := fun hadm ↦ by
    have := hadm.two_mul_le_sum 0; have : ∑ i : Fin 2, n i = 4 := by decide
    have : n 0 = 3 := rfl; omega
  have hw : wickExpectation K K₁ n = 3 := by
    rw [wickExpectation_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨2, by decide⟩)),
      show (∑ i : Fin 2, n i) / 2 = 2 by decide, wick_theorem_wickPow_coeff_zero_right, map_sum]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hM_val (M : AdjacencyMatrix 2) (k : ℕ) (hM : M ∈ adjMatricesOfDeg 2 k) :
        M.rowSum = fun _ ↦ k := by
      rw [adjMatricesOfDeg_two, Finset.mem_singleton] at hM; subst hM
      ext i; rw [AdjacencyMatrix.rowSum_eq_sum_upper, upperPairs_two]; fin_cases i <;> simp
    have hterm p (hp : p ∈ Finset.antidiagonal 2) :
        evalAt (0 : EuclideanSpace ℝ (Fin 2)) (((p.1.factorial : ℝ)⁻¹) •
          ∑ M ∈ (adjMatricesOfDeg 2 p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
            (M.multinomialCoeff : ℝ) • ((∏ i : Fin 2, ((n i).descFactorial (M.rowSum i) : ℝ)) •
              ((∏ q ∈ upperPairs 2, K₁ q.1 q.2 ^ M.val q.1 q.2) •
                PowerSeries.coeff p.2
                  (∏ i : Fin 2, (wickPow K i (n i - M.rowSum i)).toPowerSeries)))) =
          if p = (1, 1) then 3 else 0 := by
      rcases p with ⟨a, b⟩; rcases a with _ | _ | a
      · have hb2 : b = 2 := by have := Finset.mem_antidiagonal.mp hp; omega
        subst hb2
        have hzero :
            PowerSeries.coeff 2 (∏ i : Fin 2, (wickPow K i (n i)).toPowerSeries) = 0 := by
          rw [PowerSeries.coeff_prod]; refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hsum := (Finset.mem_finsuppAntidiag.mp hl).1; rw [Fin.sum_univ_two] at hsum
          have hbd : 3 < 2 * l 0 ∨ 1 < 2 * l 1 := by omega
          rcases hbd with h0 | h1
          · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by
              rw [← FormalStarSeries.coeff_def, wickPow_coeff,
                ite_eq_right_iff.mpr (fun h ↦ by change 2 * l 0 ≤ 3 at h; omega)])
          · exact Finset.prod_eq_zero (Finset.mem_univ 1) (by
              rw [← FormalStarSeries.coeff_def, wickPow_coeff,
                ite_eq_right_iff.mpr (fun h ↦ by change 2 * l 1 ≤ 1 at h; omega)])
        have hrow0 : ∀ i : Fin 2, (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 0).rowSum i = 0 :=
          fun i ↦ by rw [hM_val _ 0 (adjMatricesOfDeg_two 0 ▸ Finset.mem_singleton_self _)]
        have hfilt0 : ((adjMatricesOfDeg 2 0).filter fun M ↦ ∀ i, M.rowSum i ≤ n i) =
            {AdjacencyMatrix.ofUpper fun _ ↦ 0} := by
          simp [adjMatricesOfDeg_two, hrow0]
        rw [ite_eq_right_iff.mpr (by intro h; cases h), hfilt0, Finset.sum_singleton]
        dsimp only; simp only [hrow0, Nat.sub_zero]; rw [hzero]; simp
      · have hfilt : ((adjMatricesOfDeg 2 1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i) =
            {AdjacencyMatrix.ofUpper fun _ ↦ 1} := by
          have hle :
              ∀ i : Fin 2, (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 1).rowSum i ≤ n i := by
            intro i; rw [hM_val _ 1 (adjMatricesOfDeg_two 1 ▸ Finset.mem_singleton_self _)]
            fin_cases i <;> decide
          simp [adjMatricesOfDeg_two, hle]
        have hb1 : b = 1 := by have := Finset.mem_antidiagonal.mp hp; omega
        subst hb1
        simp only [Nat.zero_add, ite_true]
        rw [hfilt, Finset.sum_singleton, multinomialCoeff_eq_one_of_two,
          hM_val _ 1 (adjMatricesOfDeg_two 1 ▸ Finset.mem_singleton_self _)]
        simp only [Nat.cast_one, one_smul, map_smul, smul_eq_mul, upperPairs_two,
          Finset.prod_singleton,
          AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]
        have hc1 : evalAt (0 : EuclideanSpace ℝ (Fin 2)) (PowerSeries.coeff 1
            (∏ i : Fin 2, (wickPow K i (n i - 1)).toPowerSeries)) = 1 := by
          rw [PowerSeries.coeff_prod, map_sum, Finset.sum_eq_single (Finsupp.single 0 1)]
          · rw [map_prod, Fin.prod_univ_two]
            simp only [Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            have hw0 : (wickPow K 0 (n 0 - 1)).coeff 1 = (1 : SmoothFunAlg 2 ℝ) := by
              rw [show n 0 - 1 = 2 by rfl, wickPow_coeff,
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide)))]
              simp only [Nat.sub_self, pow_zero, map_one, one_smul, pow_one, K,
                constPropMatrix_apply, Algebra.algebraMap_self, RingHom.id_apply]
              norm_num
            have hw1 : (wickPow K 1 (n 1 - 1)).coeff 0 = (1 : SmoothFunAlg 2 ℝ) := by
              rw [show n 1 - 1 = 0 by rfl, wickPow_coeff,
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide)))]
              simp only [mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, mul_one,
                Nat.cast_one, div_one, map_one, one_smul]
            rw [← FormalStarSeries.coeff_def, ← FormalStarSeries.coeff_def, hw0, hw1, map_one,
              mul_one]
          · intro l hl hne
            have hsum := (Finset.mem_finsuppAntidiag.mp hl).1; rw [Fin.sum_univ_two] at hsum
            by_cases hl1 : l 1 = 0
            · refine (hne (Finsupp.ext fun i ↦ ?_)).elim
              fin_cases i <;> simp [hl1, show l 0 = 1 by omega]
            · exact (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ 1) (by
                rw [← FormalStarSeries.coeff_def, show n 1 - 1 = 0 by rfl, wickPow_coeff,
                  ite_eq_right_iff.mpr (by omega), map_zero]))
          · intro hm; exact (hm (Finset.mem_finsuppAntidiag.mpr ⟨by simp, by simp⟩)).elim
        rw [hc1]; simp [K₁, n]
      · have hfilt : ((adjMatricesOfDeg 2 (a + 2)).filter fun M ↦ ∀ i, M.rowSum i ≤ n i) = ∅ := by
          rw [adjMatricesOfDeg_two, Finset.filter_singleton, ite_eq_right_iff.mpr]
          intro hle; exfalso; have := hle 1
          rw [hM_val _ (a + 2)
            (adjMatricesOfDeg_two (a + 2) ▸ Finset.mem_singleton_self _)] at this
          change a + 2 ≤ 1 at this; omega
        have hne11 : (a + 2, b) ≠ (1, 1) := by intro h; cases h
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne11 h).elim),
          hfilt, Finset.sum_empty, smul_zero, map_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  exact ⟨hpos, hK, hK₁, hnz, hn_adm, hw,
    fun h ↦ by have : (3 : ℝ) = 0 := hw.symm.trans h; norm_num at this⟩

/-- Counterexample to Proposition 4.3 when `K₁ = 0`: `n = ![1, 1]` is admissible yet
`wickExpectation 0 0 ![1, 1] = 0`. -/
theorem prop4_3_zero_of_admissible_zero_prop :
    let n : Fin 2 → ℕ := ![1, 1]
    IsAdmissibleSeq n ∧ wickExpectation (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 n = 0 := by
  let n : Fin 2 → ℕ := ![1, 1]
  refine ⟨isAdmissibleSeq_of_twoRowSSYT (by decide) (fun i ↦ by fin_cases i <;> decide), ?_⟩
  have hrow1 : ∀ i : Fin 2, (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 1).rowSum i = n i := by
    intro i; rw [AdjacencyMatrix.rowSum_eq_sum_upper, upperPairs_two]; fin_cases i <;> simp [n]
  rw [wickExpectation_zero_eq _ n (m := 1) (by decide)]
  have h1 : ((adjMatricesOfDeg 2 1).filter fun M ↦ ∀ i, M.rowSum i = n i) =
      {AdjacencyMatrix.ofUpper fun _ ↦ 1} := by simp [adjMatricesOfDeg_two, hrow1]
  rw [h1, Finset.sum_singleton, upperPairs_two, Finset.prod_singleton,
    AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]
  simp

private lemma upperPairs_four :
    upperPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [mem_upperPairs]

private lemma rowSum_four (M : AdjacencyMatrix 4) :
    M.rowSum 0 = M.val 0 1 + M.val 0 2 + M.val 0 3 ∧
      M.rowSum 1 = M.val 0 1 + M.val 1 2 + M.val 1 3 ∧
      M.rowSum 2 = M.val 0 2 + M.val 1 2 + M.val 2 3 ∧
      M.rowSum 3 = M.val 0 3 + M.val 1 3 + M.val 2 3 := by
  simp_rw [M.rowSum_eq_sum_upper, upperPairs_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; dsimp only; simp; omega

/-- Counterexample to Proposition 4.3 even when `K₁` is symmetric and every off-diagonal entry is
nonzero: for `d = 4`, `n = ![1, 1, 1, 1]`, `K = 0`, and `K₁` with `K₁ 0 3 = K₁ 3 0 = -2` and all
other off-diagonal entries `1`, the three matchings cancel to `wickExpectation 0 K₁ n = 0`. -/
theorem prop4_3_zero_of_admissible_nonzero_offdiag :
    let K₁ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b ↦
      if a = b then 0 else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then -2 else 1
    let n : Fin 4 → ℕ := ![1, 1, 1, 1]
    IsAdmissibleSeq n ∧ K₁.IsSymm ∧ (∀ i j, i ≠ j → K₁ i j ≠ 0) ∧
      wickExpectation 0 K₁ n = 0 := by
  let K₁ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b ↦
    if a = b then 0 else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then -2 else 1
  let n : Fin 4 → ℕ := ![1, 1, 1, 1]
  have hadm : IsAdmissibleSeq n :=
    isAdmissibleSeq_of_twoRowSSYT (by decide) (fun i ↦ by fin_cases i <;> decide)
  have hsym : K₁.IsSymm := by ext a b; simp [K₁, eq_comm, or_comm, and_comm]
  have hnz : ∀ i j, i ≠ j → K₁ i j ≠ 0 := fun i j h ↦ by
    simp only [K₁, Matrix.of_apply, ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
    split_ifs <;> norm_num
  let M₁ : AdjacencyMatrix 4 :=
    AdjacencyMatrix.ofUpper fun p ↦ if p = (0, 1) ∨ p = (2, 3) then 1 else 0
  let M₂ : AdjacencyMatrix 4 :=
    AdjacencyMatrix.ofUpper fun p ↦ if p = (0, 2) ∨ p = (1, 3) then 1 else 0
  let M₃ : AdjacencyMatrix 4 :=
    AdjacencyMatrix.ofUpper fun p ↦ if p = (0, 3) ∨ p = (1, 2) then 1 else 0
  have hM1_val : M₁.val 0 1 = 1 ∧ M₁.val 0 2 = 0 ∧ M₁.val 0 3 = 0 ∧
      M₁.val 1 2 = 0 ∧ M₁.val 1 3 = 0 ∧ M₁.val 2 3 = 1 := by
    simp only [M₁]; repeat' constructor
    all_goals rw [AdjacencyMatrix.ofUpper_val_of_lt _ (by decide)]; simp
  have hM2_val : M₂.val 0 1 = 0 ∧ M₂.val 0 2 = 1 ∧ M₂.val 0 3 = 0 ∧
      M₂.val 1 2 = 0 ∧ M₂.val 1 3 = 1 ∧ M₂.val 2 3 = 0 := by
    simp only [M₂]; repeat' constructor
    all_goals rw [AdjacencyMatrix.ofUpper_val_of_lt _ (by decide)]; simp
  have hM3_val : M₃.val 0 1 = 0 ∧ M₃.val 0 2 = 0 ∧ M₃.val 0 3 = 1 ∧
      M₃.val 1 2 = 1 ∧ M₃.val 1 3 = 0 ∧ M₃.val 2 3 = 0 := by
    simp only [M₃]; repeat' constructor
    all_goals rw [AdjacencyMatrix.ofUpper_val_of_lt _ (by decide)]; simp
  have hrow_eq (M : AdjacencyMatrix 4) (h1 : M.rowSum 0 = 1) (h2 : M.rowSum 1 = 1)
      (h3 : M.rowSum 2 = 1) (h4 : M.rowSum 3 = 1) : M.deg = 2 * 2 ∧ ∀ i, M.rowSum i = n i :=
    ⟨by rw [M.deg_eq_sum_rowSum, Fin.sum_univ_four, h1, h2, h3, h4],
      fun i ↦ by fin_cases i <;> simp [h1, h2, h3, h4, n]⟩
  have hfilt : ((adjMatricesOfDeg 4 2).filter fun M ↦ ∀ i, M.rowSum i = n i) = {M₁, M₂, M₃} := by
    ext M; simp only [Finset.mem_filter, mem_adjMatricesOfDeg, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hrow⟩
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2; have hr3 := hrow 3
      obtain ⟨r0, r1, r2, r3⟩ := rowSum_four M
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hr2 hr3
      rcases (show M.val 0 1 = 1 ∧ M.val 0 2 = 0 ∧ M.val 0 3 = 0 ∨
          M.val 0 1 = 0 ∧ M.val 0 2 = 1 ∧ M.val 0 3 = 0 ∨
          M.val 0 1 = 0 ∧ M.val 0 2 = 0 ∧ M.val 0 3 = 1 by omega) with
        ⟨h01, h02, h03⟩ | ⟨h01, h02, h03⟩ | ⟨h01, h02, h03⟩
      · left; refine adjacencyMatrix_ext_upper fun p hp ↦ ?_
        rw [upperPairs_four] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hM1_val] <;> omega
      · right; left; refine adjacencyMatrix_ext_upper fun p hp ↦ ?_
        rw [upperPairs_four] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hM2_val] <;> omega
      · right; right; refine adjacencyMatrix_ext_upper fun p hp ↦ ?_
        rw [upperPairs_four] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hM3_val] <;> omega
    · rintro (rfl | rfl | rfl)
      · obtain ⟨r0, r1, r2, r3⟩ := rowSum_four M₁
        exact hrow_eq M₁ (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨r0, r1, r2, r3⟩ := rowSum_four M₂
        exact hrow_eq M₂ (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨r0, r1, r2, r3⟩ := rowSum_four M₃
        exact hrow_eq M₃ (by omega) (by omega) (by omega) (by omega)
  have hne12 : M₁ ≠ M₂ := fun h ↦ by
    have := congrArg (fun M : AdjacencyMatrix 4 ↦ M.val 0 1) h; omega
  have hne13 : M₁ ≠ M₃ := fun h ↦ by
    have := congrArg (fun M : AdjacencyMatrix 4 ↦ M.val 0 1) h; omega
  have hne23 : M₂ ≠ M₃ := fun h ↦ by
    have := congrArg (fun M : AdjacencyMatrix 4 ↦ M.val 0 2) h; omega
  have hmc (M : AdjacencyMatrix 4) (hM : M ∈ ({M₁, M₂, M₃} : Finset (AdjacencyMatrix 4))) :
      M.multinomialCoeff = 2 := by
    have hspec := M.multinomialCoeff_spec
    have hdeg : M.upperSum = 2 := by
      have hm2 : M ∈ (adjMatricesOfDeg 4 2).filter fun M ↦ ∀ i, M.rowSum i = n i := hfilt ▸ hM
      have hd := mem_adjMatricesOfDeg.mp (Finset.mem_filter.mp hm2).1
      rw [M.deg_eq_two_mul_upperSum] at hd; omega
    have hprod : ∏ p ∈ upperPairs 4, (M.val p.1 p.2).factorial = 1 := by
      rw [upperPairs_four]; repeat rw [Finset.prod_insert (by decide)]
      rw [Finset.prod_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl <;> simp [hM1_val, hM2_val, hM3_val]
    rw [hprod, one_mul, hdeg] at hspec; exact hspec
  have hw : wickExpectation 0 K₁ n = 0 := by
    rw [wickExpectation_zero_eq K₁ n (m := 2) (by decide), hfilt]
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    rw [hmc M₁ (by simp), hmc M₂ (by simp), hmc M₃ (by simp)]
    rw [upperPairs_four]; repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    simp only [hM1_val, hM2_val, hM3_val, pow_zero, pow_one, one_mul]
    have hnfac : (∏ i : Fin 4, (n i).factorial) = 1 := by simp [Fin.prod_univ_four, n]
    rw [hnfac]; simp [K₁]; norm_num
  exact ⟨hadm, hsym, hnz, hw⟩

/-- Repaired Proposition 4.3: when `K = 0` and `0 < K₁ i j` for all `i < j`,
`wickExpectation 0 K₁ n ≠ 0 ↔ IsAdmissibleSeq n`. -/
theorem wickExpectation_ne_zero_iff_isAdmissibleSeq (K₁ : Matrix (Fin d) (Fin d) ℝ)
    (hK₁ : ∀ i j : Fin d, i < j → 0 < K₁ i j) (n : Fin d → ℕ) :
    wickExpectation 0 K₁ n ≠ 0 ↔ IsAdmissibleSeq n := by
  constructor
  · intro hne
    have heven : Even (∑ i : Fin d, n i) := by
      by_contra hodd
      rw [wickExpectation_def, ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim)] at hne
      exact hne rfl
    obtain ⟨m, hm⟩ := heven
    have hsum_eq : ∑ i : Fin d, n i = 2 * m := by omega
    rw [wickExpectation_zero_eq K₁ n hsum_eq] at hne
    by_contra hnot
    have hempty : ((adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦
        hnot (isAdmissibleSeq_iff.mpr ⟨M, (Finset.mem_filter.mp hM).2⟩)
    rw [hempty, Finset.sum_empty, mul_zero] at hne
    exact hne rfl
  · intro hadm
    obtain ⟨m, hm⟩ := hadm.even_sum
    have hsum_eq : ∑ i : Fin d, n i = 2 * m := by omega
    obtain ⟨M₀, hM₀⟩ := isAdmissibleSeq_iff.mp hadm
    have hM₀_mem : M₀ ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i := by
      rw [Finset.mem_filter, mem_adjMatricesOfDeg]
      refine ⟨?_, hM₀⟩
      rw [M₀.deg_eq_sum_rowSum]; simp_rw [hM₀]; exact hsum_eq
    have hpos_term (M : AdjacencyMatrix d) :
        0 < (M.multinomialCoeff : ℝ) * ((∏ i : Fin d, (n i).factorial : ℕ) : ℝ) *
          ∏ p ∈ upperPairs d, K₁ p.1 p.2 ^ M.val p.1 p.2 := by
      have hm_pos : 0 < M.multinomialCoeff := by
        have hspec := M.multinomialCoeff_spec
        exact Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hspec; exact (Nat.factorial_pos _).ne' hspec.symm
      have hp1 : (0 : ℝ) < M.multinomialCoeff := Nat.cast_pos.mpr hm_pos
      have hp2 : (0 : ℝ) < ((∏ i : Fin d, (n i).factorial : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.factorial_pos _)
      have hp3 : (0 : ℝ) < ∏ p ∈ upperPairs d, K₁ p.1 p.2 ^ M.val p.1 p.2 :=
        Finset.prod_pos fun p hp ↦ pow_pos (hK₁ p.1 p.2 (mem_upperPairs.mp hp)) _
      positivity
    rw [wickExpectation_zero_eq K₁ n hsum_eq]
    have hsum_pos : 0 < ∑ M ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i,
        (M.multinomialCoeff : ℝ) * ((∏ i : Fin d, (n i).factorial : ℕ) : ℝ) *
          ∏ p ∈ upperPairs d, K₁ p.1 p.2 ^ M.val p.1 p.2 :=
      lt_of_lt_of_le (hpos_term M₀)
        (Finset.single_le_sum (fun M _ ↦ le_of_lt (hpos_term M)) hM₀_mem)
    have hfac_pos : (0 : ℝ) < ((m.factorial : ℝ)⁻¹) := by positivity
    exact ne_of_gt (mul_pos hfac_pos hsum_pos)

end WickExpectationSection

end Papers.arxiv_1908_09666
