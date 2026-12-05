module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, "Finite-Sample Concentration
   of the Multinomial in Relative Entropy", arXiv:1904.02291 (v4),
   https://arxiv.org/abs/1904.02291, DOI: https://doi.org/10.1109/TIT.2020.2996134. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_1904_02291.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Multinomial.Support

/-!
# Multinomial Wilks' Theorem for the Empirical KL Divergence

Proof of the multinomial Wilks' theorem used in Section III of `arXiv:1904.02291v4`: for a
finite alphabet $\iota$ of size $k = |\iota| \ge 2$ and a strictly positive probability simplex
$P \in \Delta(\iota)$ ($p_i \ne 0$ for all $i$), the discrete likelihood-ratio statistic
$2 n V_{n,k,P}$ converges in distribution as $n \to \infty$ to $\chi^2_{k-1}$.

## Main declarations

* `Papers.arxiv_1904_02291.tendstoInDistribution_likelihoodRatioStat_chiSquared`: Weak
  convergence of $2 n V_{n, k, P}$ under `multinomialMeasure n P` to `chiSquaredMeasure (k - 1)`
  as $n \to \infty$, proved via the multivariate CLT, Mahalanobis chi-squared pushforward, and
  uniform third-order Taylor linearization on high-probability compacts.

## Source correspondence

* Agrawal (`arXiv:1904.02291v4`, Section III):
  * Multinomial Wilks' theorem (Wilks 1938; Csiszár–Shields 2005, Theorem 4.2):
    `tendstoInDistribution_likelihoodRatioStat_chiSquared`.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1904_02291

section MultinomialWilks

local instance instIsProbMultinomialWilks {ι : Type*} [Fintype ι] (n : ℕ)
    (P : StdSimplex NNReal ι) : IsProbabilityMeasure (multinomialMeasure n P) :=
  isProbabilityMeasure_multinomialMeasure n P

local instance instIsProbChiSquaredWilks (d : ℕ) :
    IsProbabilityMeasure (chiSquaredMeasure (d : ℝ)) :=
  isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)

private lemma abs_mul_log_sub_quad_le {x : ℝ} (hx1 : |x - 1| ≤ 1 / 2) :
    |x * Real.log x - (x - 1) - (x - 1) ^ 2 / 2| ≤ 2 * |x - 1| ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u) - u - u ^ 2 / 2
  let g' : ℝ → ℝ := fun u ↦ Real.log (1 + u) - u
  let g'' : ℝ → ℝ := fun u ↦ -u / (1 + u)
  let s : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hs_conv : Convex ℝ s := convex_Icc _ _
  have hu_mem : x - 1 ∈ s := abs_le.mp hx1
  have h0_mem : (0 : ℝ) ∈ s := ⟨by norm_num, by norm_num⟩
  have hpos_on : ∀ t ∈ s, 0 < 1 + t := fun t ht ↦ by linarith [ht.1]
  have hg'_deriv : ∀ t ∈ s, HasDerivWithinAt g' (g'' t) s t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := (hpos_on t ht).ne'
    have hlog := (Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_add (1 : ℝ))
    have hsub := hlog.sub (hasDerivAt_id t)
    refine hsub.hasDerivWithinAt.congr_deriv ?_
    dsimp only [g'']
    field_simp [h1t]
    ring
  have hg_deriv : ∀ t ∈ s, HasDerivWithinAt g (g' t) s t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := (hpos_on t ht).ne'
    have hadd : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 + t)⁻¹ t :=
      ((Real.hasDerivAt_log h1t).comp t hadd).congr_deriv (mul_one _)
    have hmul := hadd.mul hlog
    have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    have hall := (hmul.sub (hasDerivAt_id t)).sub hpow
    refine hall.hasDerivWithinAt.congr_deriv ?_
    dsimp only [g']
    field_simp [h1t]
    ring
  have hg'_bound : ∀ t ∈ s, |g' t| ≤ 2 * t ^ 2 := by
    intro t ht
    let r : ℝ := |t|
    have hr : 0 ≤ r := abs_nonneg t
    let sr : Set ℝ := Set.Icc (-r) r
    have hsr_sub : sr ⊆ s := fun w hw ↦ by
      have ht_abs : r ≤ 1 / 2 := abs_le.mpr ht
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hsr_conv : Convex ℝ sr := convex_Icc _ _
    have h0_sr : (0 : ℝ) ∈ sr := ⟨by simp [r], by simp [r]⟩
    have ht_sr : t ∈ sr := abs_le.mp le_rfl
    have hbound'' : ∀ w ∈ sr, ‖g'' w‖ ≤ 2 * r := by
      intro w hw
      have h1w : 1 / 2 ≤ 1 + w := by linarith [(hsr_sub hw).1]
      rw [Real.norm_eq_abs]
      dsimp only [g'']
      rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + w), div_le_iff₀ (by linarith)]
      have hw_abs : |w| ≤ r := abs_le.mpr hw
      nlinarith
    have hmvt := hsr_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ (hg'_deriv w (hsr_sub hw)).mono hsr_sub) hbound'' h0_sr ht_sr
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [hg'0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g' t| ≤ 2 * r * |t| := hmvt
      _ = 2 * |t| ^ 2 := by dsimp only [r]; ring
      _ = 2 * t ^ 2 := by rw [sq_abs]
  have hg_bound : ∀ t ∈ s, |g t| ≤ 2 * |t| ^ 3 := by
    intro t ht
    let r : ℝ := |t|
    let sr : Set ℝ := Set.Icc (-r) r
    have hsr_sub : sr ⊆ s := fun w hw ↦ by
      have ht_abs : r ≤ 1 / 2 := abs_le.mpr ht
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hsr_conv : Convex ℝ sr := convex_Icc _ _
    have h0_sr : (0 : ℝ) ∈ sr := ⟨by simp [r], by simp [r]⟩
    have ht_sr : t ∈ sr := abs_le.mp le_rfl
    have hbound' : ∀ w ∈ sr, ‖g' w‖ ≤ 2 * r ^ 2 := by
      intro w hw
      rw [Real.norm_eq_abs]
      have hw_abs : |w| ≤ r := abs_le.mpr hw
      calc |g' w| ≤ 2 * w ^ 2 := hg'_bound w (hsr_sub hw)
        _ = 2 * |w| ^ 2 := by rw [sq_abs]
        _ ≤ 2 * r ^ 2 := by nlinarith [abs_nonneg w]
    have hmvt := hsr_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ (hg_deriv w (hsr_sub hw)).mono hsr_sub) hbound' h0_sr ht_sr
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g t| ≤ 2 * r ^ 2 * |t| := hmvt
      _ = 2 * |t| ^ 3 := by dsimp only [r]; ring
  have hgx : g (x - 1) = x * Real.log x - (x - 1) - (x - 1) ^ 2 / 2 := by
    dsimp only [g]
    ring_nf
  rw [← hgx]
  exact hg_bound (x - 1) hu_mem

private noncomputable def pearsonChiSqStat {d : ℕ} (m : ℕ)
    (Q : StdSimplex NNReal (Fin (d + 1))) (c : Fin (d + 1) → ℕ) : ℝ :=
  ∑ a : Fin (d + 1),
    ((c a : ℝ) - (m : ℝ) * (Q.weights a : ℝ)) ^ 2 / ((m : ℝ) * (Q.weights a : ℝ))

private noncomputable def reducedMultinomialCov {d : ℕ}
    (Q : StdSimplex NNReal (Fin (d + 1))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun r : Fin d ↦ (Q.weights r.castSucc : ℝ)) -
    Matrix.vecMulVec (fun r : Fin d ↦ (Q.weights r.castSucc : ℝ))
      (fun r : Fin d ↦ (Q.weights r.castSucc : ℝ))

private noncomputable def reducedMultinomialCovInv {d : ℕ}
    (Q : StdSimplex NNReal (Fin (d + 1))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun r : Fin d ↦ (Q.weights r.castSucc : ℝ)⁻¹) +
    Matrix.of fun _ _ ↦ (Q.weights (Fin.last d) : ℝ)⁻¹

private lemma reducedMultinomialCov_mul_inv {d : ℕ}
    (Q : StdSimplex NNReal (Fin (d + 1))) (hQ : ∀ a, Q.weights a ≠ 0) :
    reducedMultinomialCov Q * reducedMultinomialCovInv Q = 1 := by
  have hsum : ∑ r : Fin d, (Q.weights r.castSucc : ℝ) =
      1 - (Q.weights (Fin.last d) : ℝ) := by
    have ht := sum_stdSimplex_weights_eq_one Q
    rw [Fin.sum_univ_castSucc] at ht
    linarith
  have hlast_ne : (Q.weights (Fin.last d) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (hQ (Fin.last d))
  ext r s
  simp only [reducedMultinomialCov, reducedMultinomialCovInv, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ t : Fin d,
      ((if r = t then (Q.weights r.castSucc : ℝ) else 0) -
        (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ)) *
      ((if t = s then (Q.weights t.castSucc : ℝ)⁻¹ else 0) +
        (Q.weights (Fin.last d) : ℝ)⁻¹) =
      (if r = t ∧ t = s then
        (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ)⁻¹ else 0) +
      (if r = t then (Q.weights r.castSucc : ℝ) * (Q.weights (Fin.last d) : ℝ)⁻¹ else 0) -
      (if t = s then
        (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ) *
          (Q.weights t.castSucc : ℝ)⁻¹ else 0) -
      (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ) *
        (Q.weights (Fin.last d) : ℝ)⁻¹ := fun t ↦ by
    have hqr : (Q.weights r.castSucc : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hQ r.castSucc)
    have hqt : (Q.weights t.castSucc : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hQ t.castSucc)
    by_cases hrt : r = t <;> by_cases hts : t = s
    · subst hrt hts; simp only [ite_true, and_self]; field_simp [hqr]; ring
    · subst hrt; simp [hts]; ring
    · subst hts; simp only [hrt, ite_false, false_and, ite_true]; field_simp [hqt]; ring
    · simp [hrt, hts]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ t : Fin d, (if r = t ∧ t = s then
      (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ)⁻¹ else 0) =
      if r = s then 1 else 0 := by
    by_cases hrs : r = s
    · subst hrs
      have hsum_diag : ∑ t : Fin d, (if r = t ∧ t = r then
          (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ)⁻¹ else 0) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp [NNReal.coe_ne_zero.mpr (hQ r.castSucc)]
        · intro t _ htr; simp [Ne.symm htr]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp [hsum_diag]
    · have hsum_off : ∑ t : Fin d, (if r = t ∧ t = s then
          (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases hrt : r = t
        · subst hrt; simp [hrs]
        · simp [hrt]
      simp [hrs, hsum_off]
  have hs2 : ∑ t : Fin d,
      (if r = t then (Q.weights r.castSucc : ℝ) * (Q.weights (Fin.last d) : ℝ)⁻¹ else 0) =
      (Q.weights r.castSucc : ℝ) * (Q.weights (Fin.last d) : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro t _ htr; simp [Ne.symm htr]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hs3 : ∑ t : Fin d, (if t = s then
      (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ) *
        (Q.weights t.castSucc : ℝ)⁻¹ else 0) =
      (Q.weights r.castSucc : ℝ) := by
    rw [Finset.sum_eq_single s]
    · simp [NNReal.coe_ne_zero.mpr (hQ s.castSucc)]
    · intro t _ hts; simp [hts]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hs4 : ∑ t : Fin d, (Q.weights r.castSucc : ℝ) * (Q.weights t.castSucc : ℝ) *
      (Q.weights (Fin.last d) : ℝ)⁻¹ =
      (Q.weights r.castSucc : ℝ) * (1 - (Q.weights (Fin.last d) : ℝ)) *
        (Q.weights (Fin.last d) : ℝ)⁻¹ := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul, hsum]
    ring
  rw [hs1, hs2, hs3, hs4]
  have hcancel : (Q.weights r.castSucc : ℝ) * (Q.weights (Fin.last d) : ℝ)⁻¹ -
      (Q.weights r.castSucc : ℝ) -
      (Q.weights r.castSucc : ℝ) * (1 - (Q.weights (Fin.last d) : ℝ)) *
        (Q.weights (Fin.last d) : ℝ)⁻¹ = 0 := by
    field_simp [hlast_ne]
    ring
  linarith

private lemma posDef_reducedMultinomialCov {d : ℕ}
    (Q : StdSimplex NNReal (Fin (d + 1))) (hQ : ∀ a, Q.weights a ≠ 0) :
    (reducedMultinomialCov Q).PosDef := by
  have hSymm : (reducedMultinomialCov Q).IsSymm := by
    ext r s
    simp only [reducedMultinomialCov, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
      ring
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hSymm, fun v hv ↦ ?_⟩
  rw [star_trivial]
  let vExt : Fin (d + 1) → ℝ := Fin.lastCases 0 v
  let m : ℝ := ∑ r : Fin d, (Q.weights r.castSucc : ℝ) * v r
  have hm_ext : ∑ a : Fin (d + 1), (Q.weights a : ℝ) * vExt a = m := by
    rw [Fin.sum_univ_castSucc]
    simp [vExt, m]
  have hsum_Q : ∑ a : Fin (d + 1), (Q.weights a : ℝ) = 1 := sum_stdSimplex_weights_eq_one Q
  have hquad : v ⬝ᵥ (reducedMultinomialCov Q).mulVec v =
      ∑ a : Fin (d + 1), (Q.weights a : ℝ) * (vExt a - m) ^ 2 := by
    have hrhs : ∑ a : Fin (d + 1), (Q.weights a : ℝ) * (vExt a - m) ^ 2 =
        (∑ a : Fin (d + 1), (Q.weights a : ℝ) * (vExt a) ^ 2) - m ^ 2 := by
      have hpt : ∀ a : Fin (d + 1), (Q.weights a : ℝ) * (vExt a - m) ^ 2 =
          (Q.weights a : ℝ) * (vExt a) ^ 2 - 2 * m * ((Q.weights a : ℝ) * vExt a) +
            m ^ 2 * (Q.weights a : ℝ) := fun a ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hm_ext, hsum_Q]
      ring
    have hsq_ext : ∑ a : Fin (d + 1), (Q.weights a : ℝ) * (vExt a) ^ 2 =
        ∑ r : Fin d, (Q.weights r.castSucc : ℝ) * (v r) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp [vExt]
    have hlhs : v ⬝ᵥ (reducedMultinomialCov Q).mulVec v =
        (∑ r : Fin d, (Q.weights r.castSucc : ℝ) * (v r) ^ 2) - m ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, reducedMultinomialCov, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.vecMulVec_apply]
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      have hdiag : ∑ r : Fin d, v r * ∑ s : Fin d,
          (if r = s then (Q.weights r.castSucc : ℝ) else 0) * v s =
          ∑ r : Fin d, (Q.weights r.castSucc : ℝ) * (v r) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp; ring
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hrank1 : ∑ r : Fin d, v r * ∑ s : Fin d,
          (Q.weights r.castSucc : ℝ) * (Q.weights s.castSucc : ℝ) * v s = m ^ 2 := by
        have h1 : ∀ r : Fin d, v r * ∑ s : Fin d,
            (Q.weights r.castSucc : ℝ) * (Q.weights s.castSucc : ℝ) * v s =
            ((Q.weights r.castSucc : ℝ) * v r) * m := fun r ↦ by
          dsimp only [m]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          ring
        simp_rw [h1, ← Finset.sum_mul]
        dsimp only [m]
        ring
      rw [hdiag, hrank1]
    rw [hlhs, hrhs, hsq_ext]
  rw [hquad]
  have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin (d + 1))),
      0 ≤ (Q.weights a : ℝ) * (vExt a - m) ^ 2 := fun a _ ↦
    mul_nonneg (Q.weights a).coe_nonneg (sq_nonneg _)
  rcases eq_or_lt_of_le (Finset.sum_nonneg hnonneg) with hzero | hpos
  · exfalso
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm
    have hconst : ∀ a : Fin (d + 1), vExt a = m := fun a ↦ by
      have ha := hall a (Finset.mem_univ a)
      have hwa : (Q.weights a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hQ a)
      have hsq0 : (vExt a - m) ^ 2 = 0 := (mul_eq_zero.mp ha).resolve_left hwa
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hm0 : m = 0 := by simpa [vExt] using (hconst (Fin.last d)).symm
    apply hv
    ext r
    simpa [vExt, hm0] using hconst r.castSucc
  · exact hpos

private lemma mahalanobisForm_reduced_eq_pearsonChiSqStat {d m : ℕ} (hm : 1 ≤ m)
    (Q : StdSimplex NNReal (Fin (d + 1))) (hQ : ∀ a, Q.weights a ≠ 0)
    {c : Fin (d + 1) → ℕ} (hsum : ∑ a, c a = m) :
    mahalanobisForm (reducedMultinomialCov Q)
        (WithLp.toLp 2 fun r : Fin d ↦
          ((c r.castSucc : ℝ) - (m : ℝ) * (Q.weights r.castSucc : ℝ)) / √(m : ℝ)) =
      pearsonChiSqStat m Q c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsqrt_sq : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hinv : (reducedMultinomialCov Q)⁻¹ = reducedMultinomialCovInv Q :=
    Matrix.inv_eq_right_inv (reducedMultinomialCov_mul_inv Q hQ)
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun r : Fin d ↦
    ((c r.castSucc : ℝ) - (m : ℝ) * (Q.weights r.castSucc : ℝ)) / √(m : ℝ)
  have hx_sum : ∑ r : Fin d, x r =
      -(((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) / √(m : ℝ)) := by
    have hc_sum : (∑ r : Fin d, (c r.castSucc : ℝ)) + (c (Fin.last d) : ℝ) = (m : ℝ) := by
      have hcast : ∑ a : Fin (d + 1), (c a : ℝ) = (m : ℝ) := by exact_mod_cast hsum
      rwa [Fin.sum_univ_castSucc] at hcast
    have hq_sum : (∑ r : Fin d, (Q.weights r.castSucc : ℝ)) +
        (Q.weights (Fin.last d) : ℝ) = 1 := by
      have ht := sum_stdSimplex_weights_eq_one Q
      rwa [Fin.sum_univ_castSucc] at ht
    simp only [x, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ r : Fin d, (c r.castSucc : ℝ) = (m : ℝ) - (c (Fin.last d) : ℝ) by linarith,
      show ∑ r : Fin d, (Q.weights r.castSucc : ℝ) =
        1 - (Q.weights (Fin.last d) : ℝ) by linarith]
    ring
  rw [mahalanobisForm_def, hinv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, reducedMultinomialCovInv, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.of_apply]
  have hsplit : ∑ r : Fin d, (∑ s : Fin d,
      ((if r = s then (Q.weights r.castSucc : ℝ)⁻¹ else 0) +
        (Q.weights (Fin.last d) : ℝ)⁻¹) * x s) * x r =
      (∑ r : Fin d, (∑ s : Fin d,
        (if r = s then (Q.weights r.castSucc : ℝ)⁻¹ else 0) * x s) * x r) +
      (∑ r : Fin d, (∑ s : Fin d, (Q.weights (Fin.last d) : ℝ)⁻¹ * x s) * x r) := by
    simp_rw [add_mul, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
  have hdiag : ∑ r : Fin d, (∑ s : Fin d,
      (if r = s then (Q.weights r.castSucc : ℝ)⁻¹ else 0) * x s) * x r =
      ∑ r : Fin d, ((c r.castSucc : ℝ) - (m : ℝ) * (Q.weights r.castSucc : ℝ)) ^ 2 /
        ((m : ℝ) * (Q.weights r.castSucc : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp only [ite_true, x]
      rw [mul_assoc, ← sq, div_pow, hsqrt_sq]
      field_simp [hm_ne, NNReal.coe_ne_zero.mpr (hQ r.castSucc)]
    · intro s _ hsr; simp [Ne.symm hsr]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hrank1 : ∑ r : Fin d, (∑ s : Fin d, (Q.weights (Fin.last d) : ℝ)⁻¹ * x s) * x r =
      ((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) ^ 2 /
        ((m : ℝ) * (Q.weights (Fin.last d) : ℝ)) := by
    have hx_pull : ∀ r : Fin d, (∑ s : Fin d, (Q.weights (Fin.last d) : ℝ)⁻¹ * x s) * x r =
        ((Q.weights (Fin.last d) : ℝ)⁻¹ * (∑ s : Fin d, x s)) * x r := fun r ↦ by
      rw [Finset.mul_sum]
    simp_rw [hx_pull, ← Finset.mul_sum, hx_sum]
    have hsq : (-(((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) /
        √(m : ℝ))) *
        (-(((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) / √(m : ℝ))) =
        ((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) ^ 2 / (m : ℝ) := by
      rw [neg_mul_neg, ← sq, div_pow, hsqrt_sq]
    calc (Q.weights (Fin.last d) : ℝ)⁻¹ *
          (-(((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) / √(m : ℝ))) *
          (-(((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) / √(m : ℝ)))
        = (Q.weights (Fin.last d) : ℝ)⁻¹ *
            ((-(((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) / √(m : ℝ))) *
              (-(((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) / √(m : ℝ)))) :=
          by ring
      _ = (Q.weights (Fin.last d) : ℝ)⁻¹ *
            (((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) ^ 2 / (m : ℝ)) :=
          by rw [hsq]
      _ = ((c (Fin.last d) : ℝ) - (m : ℝ) * (Q.weights (Fin.last d) : ℝ)) ^ 2 /
            ((m : ℝ) * (Q.weights (Fin.last d) : ℝ)) := by
          field_simp [hm_ne, NNReal.coe_ne_zero.mpr (hQ (Fin.last d))]
  rw [hsplit, hdiag, hrank1, pearsonChiSqStat, Fin.sum_univ_castSucc]

private lemma tendstoInDistribution_pearsonChiSqStat {d : ℕ}
    (Q : StdSimplex NNReal (Fin (d + 1))) (hQ : ∀ a, Q.weights a ≠ 0) :
    TendstoInDistribution (fun n : ℕ ↦ pearsonChiSqStat (n + 1) Q) atTop
      (id : ℝ → ℝ) (fun n ↦ multinomialMeasure (n + 1) Q) (chiSquaredMeasure d) := by
  let μ₀ : Measure (Fin (d + 1)) := categoricalMeasure Q
  let P_inf : Measure (ℕ → Fin (d + 1)) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let X₀ : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun a ↦
    WithLp.toLp 2 fun r : Fin d ↦ if a = r.castSucc then 1 else 0
  let ξ : ℕ → (ℕ → Fin (d + 1)) → EuclideanSpace ℝ (Fin d) := fun j ω ↦ X₀ (ω j)
  let θ₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun r : Fin d ↦ (Q.weights r.castSucc : ℝ)
  have hX₀_meas : Measurable X₀ := measurable_of_countable _
  have hindep : iIndepFun ξ P_inf :=
    (iIndepFun_infinitePi fun _ ↦ measurable_id).comp (fun _ ↦ X₀) (fun _ ↦ hX₀_meas)
  have heval_law (j : ℕ) : HasLaw (fun ω : ℕ → Fin (d + 1) ↦ ω j) μ₀ P_inf :=
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  have hident (j : ℕ) : IdentDistrib (ξ j) (ξ 0) P_inf P_inf :=
    ((heval_law j).identDistrib (heval_law 0)).comp hX₀_meas
  have hξ0_law : HasLaw (ξ 0) (μ₀.map X₀) P_inf :=
    ⟨hX₀_meas.comp_aemeasurable (heval_law 0).aemeasurable, by
      change P_inf.map (X₀ ∘ fun ω ↦ ω 0) = μ₀.map X₀
      rw [← Measure.map_map hX₀_meas (measurable_pi_apply 0), Measure.infinitePi_map_eval _ 0]⟩
  have hLp : MemLp (ξ 0) 2 P_inf := by
    refine MemLp.of_bound
      (hX₀_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable ((d : ℝ) + 1)
      (ae_of_all _ fun ω ↦ ?_)
    rw [EuclideanSpace.norm_eq]
    have hsum_sq : ∑ r : Fin d, ‖X₀ (ω 0) r‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
      have hterm : ∀ r : Fin d, ‖X₀ (ω 0) r‖ ^ 2 ≤ 1 := fun r ↦ by
        simp only [X₀, Real.norm_eq_abs]
        split_ifs <;> norm_num
      have hs : ∑ r : Fin d, ‖X₀ (ω 0) r‖ ^ 2 ≤ (d : ℝ) :=
        (Finset.sum_le_sum fun r _ ↦ hterm r).trans (by simp)
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_sq⟩
  have hX₀_Lp : MemLp X₀ 2 μ₀ := by
    refine MemLp.of_bound hX₀_meas.aestronglyMeasurable ((d : ℝ) + 1) (ae_of_all _ fun a ↦ ?_)
    rw [EuclideanSpace.norm_eq]
    have hsum_sq : ∑ r : Fin d, ‖X₀ a r‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
      have hterm : ∀ r : Fin d, ‖X₀ a r‖ ^ 2 ≤ 1 := fun r ↦ by
        simp only [X₀, Real.norm_eq_abs]
        split_ifs <;> norm_num
      have hs : ∑ r : Fin d, ‖X₀ a r‖ ^ 2 ≤ (d : ℝ) :=
        (Finset.sum_le_sum fun r _ ↦ hterm r).trans (by simp)
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_sq⟩
  have hint0 : Integrable X₀ μ₀ := hX₀_Lp.integrable one_le_two
  have hmean : ∫ ω, ξ 0 ω ∂P_inf = θ₀ := by
    rw [hξ0_law.integral_eq,
      MeasureTheory.integral_map hX₀_meas.aemeasurable aestronglyMeasurable_id (f := fun x ↦ x)]
    ext r
    have hproj : (fun z : EuclideanSpace ℝ (Fin d) ↦ z r) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) r) := rfl
    change (EuclideanSpace.proj (𝕜 := ℝ) r) (∫ x, X₀ x ∂μ₀) = θ₀ r
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hint0,
      integral_categoricalMeasure]
    simp only [PiLp.proj_apply, X₀, θ₀, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r.castSucc]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ r.castSucc) h
  have hcov : TauCeti.covMatrix (P_inf.map (ξ 0)) = reducedMultinomialCov Q := by
    rw [hξ0_law.map_eq]
    ext r s
    rw [covMatrix_map_apply hX₀_Lp r s, reducedMultinomialCov, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    have hr_int : MemLp (fun a ↦ X₀ a r) 2 μ₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hX₀_Lp
    have hs_int : MemLp (fun a ↦ X₀ a s) 2 μ₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' hX₀_Lp
    rw [covariance_eq_sub hr_int hs_int, integral_categoricalMeasure, integral_categoricalMeasure,
      integral_categoricalMeasure]
    have hsr : ∑ a : Fin (d + 1), (Q.weights a : ℝ) • X₀ a r = (Q.weights r.castSucc : ℝ) := by
      simp only [X₀, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r.castSucc]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ r.castSucc) h
    have hss : ∑ a : Fin (d + 1), (Q.weights a : ℝ) • X₀ a s = (Q.weights s.castSucc : ℝ) := by
      simp only [X₀, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single s.castSucc]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ s.castSucc) h
    have hrs_prod : ∑ a : Fin (d + 1), (Q.weights a : ℝ) • (X₀ a r * X₀ a s) =
        if r = s then (Q.weights r.castSucc : ℝ) else 0 := by
      by_cases hrs : r = s
      · subst hrs
        have hsum_diag : ∑ a : Fin (d + 1), (Q.weights a : ℝ) • (X₀ a r * X₀ a r) =
            (Q.weights r.castSucc : ℝ) := by
          rw [Finset.sum_eq_single r.castSucc]
          · simp [X₀]
          · intro a _ ha; simp [X₀, ha]
          · intro h; exact absurd (Finset.mem_univ r.castSucc) h
        rw [hsum_diag]
        simp
      · have hsum_off : ∑ a : Fin (d + 1), (Q.weights a : ℝ) • (X₀ a r * X₀ a s) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp only [X₀, smul_eq_mul]
          by_cases har : a = r.castSucc
          · subst har
            have has : r.castSucc ≠ s.castSucc := fun h ↦ hrs (Fin.castSucc_injective d h)
            simp [has]
          · simp [har]
        rw [hsum_off, ite_eq_right hrs]
    simp only [Pi.mul_apply]
    rw [hrs_prod, hsr, hss]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (reducedMultinomialCov Q)) (Z := id) hindep hident hLp
    (hcov ▸ HasLaw.id)
  have hclt_succ := hclt.comp_tendsto (tendsto_add_atTop_nat 1)
  have hposDef := posDef_reducedMultinomialCov Q hQ
  have hmah_cont : Continuous (mahalanobisForm (reducedMultinomialCov Q)) := by
    have heq : mahalanobisForm (reducedMultinomialCov Q) =
        fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, (reducedMultinomialCov Q)⁻¹.toEuclideanLin z⟫ :=
      funext (mahalanobisForm_def _)
    rw [heq]
    fun_prop
  have hmah_tendsto := (hclt_succ.comp_of_ae_continuousAt hmah_cont.measurable
    (ae_of_all _ fun z ↦ hmah_cont.continuousAt (x := z)))
  have hmah_law : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (reducedMultinomialCov Q)).map (mahalanobisForm (reducedMultinomialCov Q)) =
      chiSquaredMeasure d := by
    simpa only [Fintype.card_fin] using map_mahalanobisForm_multivariateGaussian_zero hposDef
  have htransfer : ∀ n : ℕ,
      (P_inf.map (mahalanobisForm (reducedMultinomialCov Q) ∘
        fun ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
          (∑ k ∈ Finset.range (n + 1), ξ k ω - ((n + 1 : ℕ) : ℝ) • ∫ ω', ξ 0 ω' ∂P_inf))) =
      (multinomialMeasure (n + 1) Q).map (pearsonChiSqStat (n + 1) Q) := by
    intro n
    let C : (ℕ → Fin (d + 1)) → Fin (d + 1) → ℕ := fun ω a ↦
      ((Finset.range (n + 1)).filter fun j ↦ ω j = a).card
    have hC_law : HasLaw C (multinomialMeasure (n + 1) Q) P_inf := by
      rw [← Finset.card_range (n + 1)]
      exact (iIndepFun_infinitePi fun _ ↦ measurable_id).hasLaw_card_filter_multinomialMeasure
        heval_law (Finset.range (n + 1))
    have hpt : (mahalanobisForm (reducedMultinomialCov Q) ∘
        fun ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
          (∑ k ∈ Finset.range (n + 1), ξ k ω - ((n + 1 : ℕ) : ℝ) • ∫ ω', ξ 0 ω' ∂P_inf)) =
        pearsonChiSqStat (n + 1) Q ∘ C := by
      ext ω
      have hsumC : ∑ a : Fin (d + 1), C ω a = n + 1 := by
        dsimp only [C]
        have hpart : Finset.univ.biUnion (fun a : Fin (d + 1) ↦
            (Finset.range (n + 1)).filter fun j ↦ ω j = a) = Finset.range (n + 1) := by
          ext j; simp
        rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          hab (h1.symm.trans h2)), hpart, Finset.card_range]
      have hvec : (√((n + 1 : ℕ) : ℝ))⁻¹ •
          (∑ k ∈ Finset.range (n + 1), ξ k ω - ((n + 1 : ℕ) : ℝ) • ∫ ω', ξ 0 ω' ∂P_inf) =
          WithLp.toLp 2 fun r : Fin d ↦
            ((C ω r.castSucc : ℝ) - ((n + 1 : ℕ) : ℝ) * (Q.weights r.castSucc : ℝ)) /
              √((n + 1 : ℕ) : ℝ) := by
        rw [hmean]
        ext r
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ξ, X₀, θ₀]
        have hsum_r : (∑ k ∈ Finset.range (n + 1), WithLp.toLp 2
            (fun r' : Fin d ↦ if ω k = r'.castSucc then (1 : ℝ) else 0)) r =
            (C ω r.castSucc : ℝ) := by
          have heval : ∀ (f : ℕ → EuclideanSpace ℝ (Fin d)),
              (∑ k ∈ Finset.range (n + 1), f k) r = ∑ k ∈ Finset.range (n + 1), f k r := by
            intro f
            induction Finset.range (n + 1) using Finset.induction with
            | empty => simp
            | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
          rw [heval]
          simp only [C, Finset.card_filter, Nat.cast_sum,
            Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [hsum_r, inv_mul_eq_div]
      simp only [Function.comp_apply, hvec]
      exact mahalanobisForm_reduced_eq_pearsonChiSqStat (by omega) Q hQ hsumC
    rw [hpt, ← AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
      hC_law.aemeasurable, hC_law.map_eq]
  refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  have hmah_pm := hmah_tendsto.tendsto
  have hcongr :
      (fun n : ℕ ↦ (⟨(multinomialMeasure (n + 1) Q).map (pearsonChiSqStat (n + 1) Q),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n : ℕ ↦ (⟨P_inf.map (mahalanobisForm (reducedMultinomialCov Q) ∘
        fun ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
          (∑ k ∈ Finset.range (n + 1), ξ k ω - ((n + 1 : ℕ) : ℝ) • ∫ ω', ξ 0 ω' ∂P_inf)),
        inferInstance⟩ : ProbabilityMeasure ℝ) :=
    funext fun n ↦ ProbabilityMeasure.toMeasure_injective (htransfer n).symm
  have hlim_congr :
      (⟨(chiSquaredMeasure d).map (id : ℝ → ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (reducedMultinomialCov Q)).map (mahalanobisForm (reducedMultinomialCov Q) ∘ id),
        inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simp [Measure.map_id, hmah_law])
  rw [hcongr, hlim_congr]
  exact hmah_pm

private lemma abs_likelihoodRatioStat_sub_pearsonChiSqStat_le {d m : ℕ} (hm : 1 ≤ m)
    (Q : StdSimplex NNReal (Fin (d + 1))) (hQ : ∀ a, Q.weights a ≠ 0)
    {c : Fin (d + 1) → ℕ} (hsum : ∑ a, c a = m)
    {M : ℝ}
    (hbound : ∀ a : Fin (d + 1),
      |(c a : ℝ) - (m : ℝ) * (Q.weights a : ℝ)| / √(m : ℝ) ≤ M)
    (hsmall : ∀ a : Fin (d + 1), M / ((Q.weights a : ℝ) * √(m : ℝ)) ≤ 1 / 2) :
    |likelihoodRatioStat m Q c - pearsonChiSqStat m Q c| ≤
      (∑ a : Fin (d + 1), 4 / ((Q.weights a : ℝ) ^ 2 * √(m : ℝ))) * M ^ 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_sq : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hzero_lin : ∑ a : Fin (d + 1),
      2 * (m : ℝ) * (Q.weights a : ℝ) *
        (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) = 0 := by
    have hpt : ∀ a : Fin (d + 1),
        2 * (m : ℝ) * (Q.weights a : ℝ) * (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) =
        2 * ((c a : ℝ) - (m : ℝ) * (Q.weights a : ℝ)) := fun a ↦ by
      have hqa : (Q.weights a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hQ a)
      field_simp [hm_ne, hqa]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_stdSimplex_weights_eq_one Q]
    have hc_sum : ∑ a : Fin (d + 1), (c a : ℝ) = (m : ℝ) := by exact_mod_cast hsum
    linarith
  have hdecomp : likelihoodRatioStat m Q c - pearsonChiSqStat m Q c =
      ∑ a : Fin (d + 1), 2 * (m : ℝ) * (Q.weights a : ℝ) *
        ((((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ)) *
          Real.log (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ)) -
          (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) -
          (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) ^ 2 / 2) := by
    rw [likelihoodRatioStat_def, empiricalKLDiv_eq_sum, pearsonChiSqStat, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← sub_zero (∑ a, _), ← hzero_lin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hqa : (Q.weights a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hQ a)
    field_simp [hm_ne, hqa]
    ring
  rw [hdecomp]
  calc |∑ a : Fin (d + 1), 2 * (m : ℝ) * (Q.weights a : ℝ) *
        ((((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ)) *
          Real.log (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ)) -
          (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) -
          (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) ^ 2 / 2)|
      ≤ ∑ a : Fin (d + 1), |2 * (m : ℝ) * (Q.weights a : ℝ) *
          ((((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ)) *
            Real.log (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ)) -
            (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) -
            (((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1) ^ 2 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (d + 1), (4 / ((Q.weights a : ℝ) ^ 2 * √(m : ℝ))) * M ^ 3 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hqa_pos : 0 < (Q.weights a : ℝ) :=
          lt_of_le_of_ne (Q.weights a).coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr (hQ a)))
        let xa : ℝ := ((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ)
        have hxa_sub : |xa - 1| =
            (|(c a : ℝ) - (m : ℝ) * (Q.weights a : ℝ)| / √(m : ℝ)) /
              ((Q.weights a : ℝ) * √(m : ℝ)) := by
          dsimp only [xa]
          have heq : ((c a : ℝ) / (m : ℝ)) / (Q.weights a : ℝ) - 1 =
              ((c a : ℝ) - (m : ℝ) * (Q.weights a : ℝ)) / ((m : ℝ) * (Q.weights a : ℝ)) := by
            field_simp [hm_ne, hqa_pos.ne']
          rw [heq, abs_div, abs_of_pos (mul_pos hm_pos hqa_pos), div_div]
          congr 1
          calc (m : ℝ) * (Q.weights a : ℝ)
              = √(m : ℝ) ^ 2 * (Q.weights a : ℝ) := by rw [hsqrt_sq]
            _ = √(m : ℝ) * ((Q.weights a : ℝ) * √(m : ℝ)) := by ring
        have hxa_half : |xa - 1| ≤ 1 / 2 := by
          rw [hxa_sub]
          exact (div_le_div_of_nonneg_right (hbound a) (by positivity)).trans (hsmall a)
        have htaylor := abs_mul_log_sub_quad_le hxa_half
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (m : ℝ) * (Q.weights a : ℝ))]
        calc 2 * (m : ℝ) * (Q.weights a : ℝ) *
              |xa * Real.log xa - (xa - 1) - (xa - 1) ^ 2 / 2|
            ≤ 2 * (m : ℝ) * (Q.weights a : ℝ) * (2 * |xa - 1| ^ 3) :=
              mul_le_mul_of_nonneg_left htaylor (by positivity)
          _ ≤ 2 * (m : ℝ) * (Q.weights a : ℝ) *
                (2 * (M / ((Q.weights a : ℝ) * √(m : ℝ))) ^ 3) := by
              have hcube : |xa - 1| ^ 3 ≤ (M / ((Q.weights a : ℝ) * √(m : ℝ))) ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _)
                  (hxa_sub ▸ div_le_div_of_nonneg_right (hbound a) (by positivity)) 3
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube zero_le_two)
                (by positivity)
          _ = (4 / ((Q.weights a : ℝ) ^ 2 * √(m : ℝ))) * M ^ 3 := by
              rw [div_pow, mul_pow, show √(m : ℝ) ^ 3 = √(m : ℝ) ^ 2 * √(m : ℝ) by ring, hsqrt_sq]
              field_simp [hm_ne, hqa_pos.ne', hsqrt_pos.ne']
              ring
    _ = (∑ a : Fin (d + 1), 4 / ((Q.weights a : ℝ) ^ 2 * √(m : ℝ))) * M ^ 3 :=
        (Finset.sum_mul _ _ _).symm

private lemma tendstoInDistribution_likelihoodRatioStat_fin_succ {d : ℕ}
    (Q : StdSimplex NNReal (Fin (d + 1))) (hQ : ∀ a, Q.weights a ≠ 0) :
    TendstoInDistribution (fun n : ℕ ↦ likelihoodRatioStat (n + 1) Q) atTop
      (id : ℝ → ℝ) (fun n ↦ multinomialMeasure (n + 1) Q) (chiSquaredMeasure d) := by
  have hpearson := tendstoInDistribution_pearsonChiSqStat Q hQ
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hpearson
    (fun n ↦ (measurable_likelihoodRatioStat (n + 1) Q).aemeasurable) fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  let ν : ProbabilityMeasure ℝ := ⟨chiSquaredMeasure d, inferInstance⟩
  let C : ℕ → Set ℝ := fun K ↦ {x : ℝ | ((K : ℝ) + 1) ≤ |x|}
  have hC_closed (K : ℕ) : IsClosed (C K) := isClosed_le continuous_const continuous_abs
  have hC_anti : Antitone C := fun a b hab x hx ↦ by
    change ((a : ℝ) + 1) ≤ |x|
    have hbx : ((b : ℝ) + 1) ≤ |x| := hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ K : ℕ, C K) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨K, hK⟩ := exists_nat_gt |x|
    exact ⟨K, by linarith⟩
  have htend_K : Tendsto (fun K : ℕ ↦ (ν : Measure ℝ) (C K)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun K ↦ (hC_closed K).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (ν : Measure ℝ) _⟩
  obtain ⟨K, hK⟩ := (htend_K.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  let R : ℝ := (K : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hlimsup :
      (atTop.limsup fun n : ℕ ↦
        ((⟨(multinomialMeasure (n + 1) Q).map (pearsonChiSqStat (n + 1) Q),
          inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (C K)) ≤
      ((⟨(chiSquaredMeasure d).map (id : ℝ → ℝ), inferInstance⟩ :
        ProbabilityMeasure ℝ) : Measure ℝ) (C K) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hpearson.tendsto (hC_closed K)
  have hlt_R : (atTop.limsup fun n : ℕ ↦
      (multinomialMeasure (n + 1) Q) {c | R ≤ |pearsonChiSqStat (n + 1) Q c|}) <
      ENNReal.ofReal η := by
    have hmap : ∀ n : ℕ,
        ((⟨(multinomialMeasure (n + 1) Q).map (pearsonChiSqStat (n + 1) Q),
          inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (C K) =
        (multinomialMeasure (n + 1) Q) {c | R ≤ |pearsonChiSqStat (n + 1) Q c|} := fun n ↦ by
      change ((multinomialMeasure (n + 1) Q).map (pearsonChiSqStat (n + 1) Q)) (C K) = _
      exact Measure.map_apply (measurable_of_countable _) (hC_closed K).measurableSet
    have hnu : ((⟨(chiSquaredMeasure d).map (id : ℝ → ℝ), inferInstance⟩ :
        ProbabilityMeasure ℝ) : Measure ℝ) (C K) = (ν : Measure ℝ) (C K) := by
      change ((chiSquaredMeasure d).map (id : ℝ → ℝ)) (C K) = (chiSquaredMeasure d) (C K)
      rw [Measure.map_id]
    simp_rw [hmap, hnu] at hlimsup
    exact hlimsup.trans_lt (hK.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  have hev_R : ∀ᶠ n : ℕ in atTop,
      (multinomialMeasure (n + 1) Q).real {c | R ≤ |pearsonChiSqStat (n + 1) Q c|} < η := by
    filter_upwards [eventually_lt_of_limsup_lt hlt_R] with n hn
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  let M : ℝ := √R
  have hM_pos : 0 < M := Real.sqrt_pos.mpr hR_pos
  let S_const : ℝ := ∑ a : Fin (d + 1), 4 / ((Q.weights a : ℝ) ^ 2)
  have hS_pos : 0 < S_const := Finset.sum_pos
    (fun a _ ↦ div_pos (by norm_num) (sq_pos_of_ne_zero (NNReal.coe_ne_zero.mpr (hQ a))))
    Finset.univ_nonempty
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr
      (fun n ↦ (Real.sqrt_eq_rpow _).symm)
  have hev_small : ∀ᶠ n : ℕ in atTop,
      ∀ a : Fin (d + 1), M / ((Q.weights a : ℝ) * √((n + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [eventually_all]
    intro a
    have hqa_pos : 0 < (Q.weights a : ℝ) :=
      lt_of_le_of_ne (Q.weights a).coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr (hQ a)))
    filter_upwards [hsqrt_tendsto.eventually
      (eventually_ge_atTop (2 * M / (Q.weights a : ℝ)))] with n hn
    rw [div_le_div_iff₀ (mul_pos hqa_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
      two_pos]
    rw [div_le_iff₀ hqa_pos] at hn
    linarith
  have hev_eps : ∀ᶠ n : ℕ in atTop,
      (∑ a : Fin (d + 1), 4 / ((Q.weights a : ℝ) ^ 2 * √((n + 1 : ℕ) : ℝ))) * M ^ 3 < ε := by
    filter_upwards [hsqrt_tendsto.eventually
      (eventually_gt_atTop (S_const * M ^ 3 / ε))] with n hn
    have hsqrt_pos : 0 < √((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsum_eq : (∑ a : Fin (d + 1), 4 / ((Q.weights a : ℝ) ^ 2 * √((n + 1 : ℕ) : ℝ))) * M ^ 3 =
        (S_const * M ^ 3) / √((n + 1 : ℕ) : ℝ) := by
      dsimp only [S_const]
      simp_rw [← div_div, ← Finset.sum_div]
      ring
    rw [hsum_eq, div_lt_iff₀ hsqrt_pos]
    rw [div_lt_iff₀ hε] at hn
    linarith
  filter_upwards [hev_R, hev_small, hev_eps] with n hnR hn_small hn_eps
  have hsupp_ae : ∀ᵐ c ∂multinomialMeasure (n + 1) Q, ∑ a, c a = n + 1 := by
    have hs := (multinomialMeasure (n + 1) Q).support_mem_ae
    rw [support_multinomialMeasure] at hs
    filter_upwards [hs] with _ hc
    exact hc.1
  have hsub_ae :
      {c | ε ≤ dist (likelihoodRatioStat (n + 1) Q c) (pearsonChiSqStat (n + 1) Q c)} ≤ᵐ[
        multinomialMeasure (n + 1) Q]
      {c | R ≤ |pearsonChiSqStat (n + 1) Q c|} := by
    filter_upwards [hsupp_ae] with c hsum
    intro hdist
    simp only [Real.dist_eq] at hdist ⊢
    by_contra! hlt_R
    have hbound_a : ∀ a : Fin (d + 1),
        |(c a : ℝ) - ((n + 1 : ℕ) : ℝ) * (Q.weights a : ℝ)| / √((n + 1 : ℕ) : ℝ) ≤ M := by
      intro a
      have hqa_pos : 0 < (Q.weights a : ℝ) :=
        lt_of_le_of_ne (Q.weights a).coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr (hQ a)))
      have hqa_le1 : (Q.weights a : ℝ) ≤ 1 := by
        have ht := sum_stdSimplex_weights_eq_one Q
        exact (Finset.single_le_sum (fun b _ ↦ (Q.weights b).coe_nonneg)
          (Finset.mem_univ a)).trans_eq ht
      have hterm_le : ((c a : ℝ) - ((n + 1 : ℕ) : ℝ) * (Q.weights a : ℝ)) ^ 2 /
          (((n + 1 : ℕ) : ℝ) * (Q.weights a : ℝ)) ≤ pearsonChiSqStat (n + 1) Q c :=
        Finset.single_le_sum
          (f := fun b : Fin (d + 1) ↦
            ((c b : ℝ) - ((n + 1 : ℕ) : ℝ) * (Q.weights b : ℝ)) ^ 2 /
              (((n + 1 : ℕ) : ℝ) * (Q.weights b : ℝ)))
          (fun b _ ↦ div_nonneg (sq_nonneg _) (by positivity)) (Finset.mem_univ a)
      have hsq_le : (|(c a : ℝ) - ((n + 1 : ℕ) : ℝ) * (Q.weights a : ℝ)| /
          √((n + 1 : ℕ) : ℝ)) ^ 2 ≤ R := by
        rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
        have h1 : ((c a : ℝ) - ((n + 1 : ℕ) : ℝ) * (Q.weights a : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ) ≤
            ((c a : ℝ) - ((n + 1 : ℕ) : ℝ) * (Q.weights a : ℝ)) ^ 2 /
              (((n + 1 : ℕ) : ℝ) * (Q.weights a : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_of_le_one_right (Nat.cast_nonneg _) hqa_le1)
        exact h1.trans (hterm_le.trans ((le_abs_self _).trans hlt_R.le))
      have habs_sqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity)] at habs_sqrt
    have htaylor := abs_likelihoodRatioStat_sub_pearsonChiSqStat_le (by omega) Q hQ hsum
      hbound_a hn_small
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, measureReal_def]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans_lt
    ((measureReal_def _ _).symm ▸ hnR)

/-- **Multinomial Wilks' theorem**: for a finite alphabet $\iota$ with $k = |\iota| \ge 2$ and a
strictly positive probability vector $P \in \Delta(\iota)$ ($p_i \ne 0$ for all $i$), the
likelihood-ratio statistic $2 n V_{n,k,P}$ converges in distribution as $n \to \infty$ to
$\chi^2_{k-1}$. -/
theorem tendstoInDistribution_likelihoodRatioStat_chiSquared
    {ι : Type*} [Fintype ι] (hk : 2 ≤ Fintype.card ι)
    (P : StdSimplex NNReal ι) (hP : ∀ i, P.weights i ≠ 0) :
    TendstoInDistribution (fun n : ℕ ↦ likelihoodRatioStat (n + 1) P) atTop
      (id : ℝ → ℝ) (fun n ↦ multinomialMeasure (n + 1) P)
      (chiSquaredMeasure ((Fintype.card ι - 1 : ℕ) : ℝ)) := by
  let d : ℕ := Fintype.card ι - 1
  have hd_eq : d + 1 = Fintype.card ι := by omega
  let e : Fin (d + 1) ≃ ι := (Fintype.equivFinOfCardEq hd_eq.symm).symm
  let Q : StdSimplex NNReal (Fin (d + 1)) := P.map e.symm
  have hQ_weights : ∀ a : Fin (d + 1), Q.weights a = P.weights (e a) := by
    intro a
    dsimp only [Q]
    rw [StdSimplex.weights_map]
    simp [e]
  have hQ_pos : ∀ a : Fin (d + 1), Q.weights a ≠ 0 := by
    intro a
    rw [hQ_weights a]
    exact hP (e a)
  have hwilks_Q := tendstoInDistribution_likelihoodRatioStat_fin_succ Q hQ_pos
  have hmap_meas (n : ℕ) :
      (multinomialMeasure (n + 1) Q).map (likelihoodRatioStat (n + 1) Q) =
        (multinomialMeasure (n + 1) P).map (likelihoodRatioStat (n + 1) P) := by
    classical
    let φ : (Fin (d + 1) → ℕ) → (ι → ℕ) := fun c i ↦ c (e.symm i)
    have hφ_map : (multinomialMeasure (n + 1) Q).map φ = multinomialMeasure (n + 1) P := by
      rw [multinomialMeasure_def, multinomialMeasure_def,
        Measure.map_finset_sum (measurable_of_countable φ).aemeasurable]
      refine Finset.sum_nbij' (fun c ↦ φ c) (fun c' a ↦ c' (e a)) ?_ ?_ ?_ ?_ ?_
      · intro c hc
        have hc_sum : ∑ a : Fin (d + 1), c a = n + 1 :=
          ((@Finset.mem_piAntidiag (Fin (d + 1)) ℕ (fun a b ↦ Classical.propDecidable (a = b))
            _ _ _ Finset.univ (n + 1) c).mp hc).1
        have hφ_sum : ∑ i : ι, φ c i = n + 1 := by
          simpa [φ] using (Equiv.sum_comp e.symm c).trans hc_sum
        exact (@Finset.mem_piAntidiag ι ℕ (fun a b ↦ Classical.propDecidable (a = b))
          _ _ _ Finset.univ (n + 1) (φ c)).mpr ⟨hφ_sum, fun _ _ ↦ Finset.mem_univ _⟩
      · intro c' hc'
        have hc'_sum : ∑ i : ι, c' i = n + 1 :=
          ((@Finset.mem_piAntidiag ι ℕ (fun a b ↦ Classical.propDecidable (a = b))
            _ _ _ Finset.univ (n + 1) c').mp hc').1
        have h_sum : ∑ a : Fin (d + 1), c' (e a) = n + 1 := by
          simpa using (Equiv.sum_comp e c').trans hc'_sum
        exact (@Finset.mem_piAntidiag (Fin (d + 1)) ℕ (fun a b ↦ Classical.propDecidable (a = b))
          _ _ _ Finset.univ (n + 1) (fun a ↦ c' (e a))).mpr ⟨h_sum, fun _ _ ↦ Finset.mem_univ _⟩
      · intro c _; ext a; simp [φ]
      · intro c' _; ext i; simp [φ]
      · intro c _
        have hmult : Nat.multinomial Finset.univ c = Nat.multinomial Finset.univ (φ c) := by
          have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (d + 1))) c
          have h2 := Nat.multinomial_spec (Finset.univ : Finset ι) (φ c)
          rw [show ∏ i : ι, (φ c i).factorial = ∏ a : Fin (d + 1), (c a).factorial from by
              simpa [φ] using Equiv.prod_comp e.symm (fun a : Fin (d + 1) ↦ (c a).factorial),
            show ∑ i : ι, φ c i = ∑ a : Fin (d + 1), c a from by
              simpa [φ] using Equiv.sum_comp e.symm c] at h2
          exact Nat.eq_of_mul_eq_mul_left
            (Finset.prod_pos fun a _ ↦ Nat.factorial_pos (c a)) (h1.trans h2.symm)
        have hw : multinomialWeight Q.weights c = multinomialWeight P.weights (φ c) := by
          rw [multinomialWeight_def, multinomialWeight_def, hmult]
          congr 1
          rw [← Equiv.prod_comp e.symm (fun a ↦ (Q.weights a : ℝ≥0∞) ^ c a)]
          simp [φ, hQ_weights]
        rw [Measure.map_smul (f := φ) _ (measurable_of_countable φ).aemeasurable,
          Measure.map_dirac c, hw]
    have hpt : likelihoodRatioStat (n + 1) Q = likelihoodRatioStat (n + 1) P ∘ φ := by
      ext c
      simp only [Function.comp_apply, likelihoodRatioStat_def, empiricalKLDiv_eq_sum]
      congr 1
      refine (Equiv.sum_comp e.symm _).symm.trans ?_
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      simp [φ, hQ_weights]
    rw [← hφ_map, Measure.map_map (measurable_likelihoodRatioStat (n + 1) P)
      (measurable_of_countable φ), ← hpt]
  refine ⟨fun n ↦ (measurable_likelihoodRatioStat (n + 1) P).aemeasurable, aemeasurable_id, ?_⟩
  refine hwilks_Q.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  simpa using hmap_meas n

end MultinomialWilks

end Papers.arxiv_1904_02291

end
