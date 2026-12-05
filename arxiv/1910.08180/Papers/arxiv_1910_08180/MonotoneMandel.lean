module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sama Arjika, Manuel Calixto, Julio
   Guerrero, "Quantum statistical properties of multiphoton hypergeometric coherent states and
   the discrete circle representation", arXiv:1910.08180 (v1), https://arxiv.org/abs/1910.08180,
   DOI: https://doi.org/10.1063/1.5099683. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_08180.MandelParameter

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Global $k = 1$ Monotonicity Criteria and Confluent Mandel Classification

This module builds on `Papers.arxiv_1910_08180.MandelParameter` to formalize the global $k = 1$
monotonicity criteria for nonlinear $f$-coherent states and $1$-hypercats, the super- and
sub-Poissonian and Poissonian classification of confluent (${}_1 F_1$) hypergeometric coherent
states in Section III.B (Figure 4, lines 647--675) of Arjika--Calixto--Guerrero
(`arXiv:1910.08180v1`), and the small-amplitude sign reversal for confluent $k \ge 2$ hypercats
(Figure 5) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.nonlinearCoherentMean`,
  `Papers.arxiv_1910_08180.nonlinearCoherentSecondMoment`,
  `Papers.arxiv_1910_08180.nonlinearCoherentVar`,
  `Papers.arxiv_1910_08180.nonlinearCoherentMandel`: radial photon-number moments, variance, and
  Mandel parameter of a general nonlinear $f$-coherent state $|z; f\rangle$, with Hilbert-space
  `numberOp` bridges `inner_numberOp_nonlinearCoherentState` and
  `norm_sq_numberOp_nonlinearCoherentState`.
* `Papers.arxiv_1910_08180.nonlinearCoherent_mandel_pos_of_strictAnti`,
  `Papers.arxiv_1910_08180.nonlinearCoherent_mandel_neg_of_strictMono`: global $k = 1$ Mandel
  sign theorems via an exact folded binomial Cauchy-product kernel for nonzero $f$: strictly
  decreasing $|f|$ on $n \ge 1$ gives super-Poissonian light ($\mathcal{Q} > 0$), while strictly
  increasing $|f|$ gives sub-Poissonian light ($\mathcal{Q} < 0$).
* `Papers.arxiv_1910_08180.kHypercatMandel_one_zero_pos_of_strictAnti`,
  `Papers.arxiv_1910_08180.kHypercatMandel_one_zero_neg_of_strictMono`: specialization to
  $1$-hypercats ($k = 1, j = 0$).
* `Papers.arxiv_1910_08180.confluent_hypergeomDeformation_strictAnti`,
  `Papers.arxiv_1910_08180.confluent_hypergeomDeformation_strictMono`,
  `Papers.arxiv_1910_08180.confluent_k1_mandel_pos`,
  `Papers.arxiv_1910_08180.confluent_k1_mandel_zero`,
  `Papers.arxiv_1910_08180.confluent_k1_mandel_neg`: complete super-Poissonian ($\alpha < \beta$),
  Poissonian ($\alpha = \beta$), and sub-Poissonian ($\alpha > \beta$) classification for confluent
  coherent states.
* `Papers.arxiv_1910_08180.exists_pos_confluent_sub_mandel_pos_of_k_ge_two`,
  `Papers.arxiv_1910_08180.exists_pos_confluent_super_mandel_neg_of_k_ge_two`: small-amplitude
  sign reversals for confluent $k$-hypercats with $k \ge 2$.

## Source correspondence

* Section III.B (items (1)--(2) following Eq. 39, Figures 4--5, lines 647--682,
  `arXiv:1910.08180v1`): `nonlinearCoherent_mandel_pos_of_strictAnti`,
  `nonlinearCoherent_mandel_neg_of_strictMono`, `kHypercatMandel_one_zero_pos_of_strictAnti`,
  `kHypercatMandel_one_zero_neg_of_strictMono`, `confluent_k1_mandel_pos`,
  `confluent_k1_mandel_zero`, `confluent_k1_mandel_neg`,
  `exists_pos_confluent_sub_mandel_pos_of_k_ge_two`,
  `exists_pos_confluent_super_mandel_neg_of_k_ge_two`.

## Formalization notes

* Section III.B items (1)--(2) following Eq. (39) hold globally at $k = 1$
  (`nonlinearCoherent_mandel_pos_of_strictAnti`, `nonlinearCoherent_mandel_neg_of_strictMono`),
  whereas for every $k \ge 2$ even the sub-Poissonian confluent family ($\alpha > \beta > 0$) has
  strictly positive Mandel parameter near $x = 0$ at $j = 0$
  (`exists_pos_confluent_sub_mandel_pos_of_k_ge_two`), and conversely at $j \ge 1$ in the
  super-Poissonian confluent family ($\alpha < \beta$,
  `exists_pos_confluent_super_mandel_neg_of_k_ge_two`).
-/

public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter Set
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

/-! ### 1. Nonlinear $f$-Coherent Photon Statistics and `numberOp` Bridges -/

/-- Radial mean photon number $\langle \hat{n}\rangle_f(x)$ of a nonlinear $f$-coherent state at
$x = |z|^2$. -/
def nonlinearCoherentMean (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * (x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) /
    (∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))

theorem nonlinearCoherentMean_def (f : ℕ → ℂ) :
    nonlinearCoherentMean f = fun x ↦
      (∑' n : ℕ, (n : ℝ) * (x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) /
        (∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by rfl

@[simp, grind =]
theorem nonlinearCoherentMean_apply (f : ℕ → ℂ) (x : ℝ) :
    nonlinearCoherentMean f x =
      (∑' n : ℕ, (n : ℝ) * (x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) /
        (∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by rfl

/-- Radial second photon-number moment $\langle \hat{n}^2\rangle_f(x)$ of a nonlinear
$f$-coherent state at $x = |z|^2$. -/
def nonlinearCoherentSecondMoment (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) /
    (∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))

theorem nonlinearCoherentSecondMoment_def (f : ℕ → ℂ) :
    nonlinearCoherentSecondMoment f = fun x ↦
      (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) /
        (∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by rfl

@[simp, grind =]
theorem nonlinearCoherentSecondMoment_apply (f : ℕ → ℂ) (x : ℝ) :
    nonlinearCoherentSecondMoment f x =
      (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) /
        (∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by rfl

/-- Radial photon-number variance $\sigma_{\hat{n}}^2 =
\langle \hat{n}^2\rangle_f - \langle \hat{n}\rangle_f^2$ of a nonlinear $f$-coherent state. -/
def nonlinearCoherentVar (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  nonlinearCoherentSecondMoment f x - (nonlinearCoherentMean f x) ^ 2

theorem nonlinearCoherentVar_def (f : ℕ → ℂ) :
    nonlinearCoherentVar f = fun x ↦
      nonlinearCoherentSecondMoment f x - (nonlinearCoherentMean f x) ^ 2 := by rfl

@[simp, grind =]
theorem nonlinearCoherentVar_apply (f : ℕ → ℂ) (x : ℝ) :
    nonlinearCoherentVar f x =
      nonlinearCoherentSecondMoment f x - (nonlinearCoherentMean f x) ^ 2 := by rfl

/-- Radial Mandel parameter $\mathcal{Q}_f(x) =
(\sigma_{\hat{n}}^2 - \langle \hat{n}\rangle_f) / \langle \hat{n}\rangle_f$ of a nonlinear
$f$-coherent state. -/
def nonlinearCoherentMandel (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  (nonlinearCoherentVar f x - nonlinearCoherentMean f x) / nonlinearCoherentMean f x

theorem nonlinearCoherentMandel_def (f : ℕ → ℂ) :
    nonlinearCoherentMandel f = fun x ↦
      (nonlinearCoherentVar f x - nonlinearCoherentMean f x) / nonlinearCoherentMean f x := by rfl

@[simp, grind =]
theorem nonlinearCoherentMandel_apply (f : ℕ → ℂ) (x : ℝ) :
    nonlinearCoherentMandel f x =
      (nonlinearCoherentVar f x - nonlinearCoherentMean f x) / nonlinearCoherentMean f x := by rfl

private lemma summable_nl_weight_sq_of_mem_numberOp_domain {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)))
    (hdom : nonlinearCoherentState f z ∈ numberOp.domain) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ 2 * ((‖z‖ ^ 2) ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) := by
  have hN : 0 < nonlinearCoherentNorm f ‖z‖ := nonlinearCoherentNorm_pos hsum
  rw [mem_numberOp_domain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hdom
  have hm := hdom.mul_left (nonlinearCoherentNorm f ‖z‖)
  refine hm.congr fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_natCast,
    nonlinearCoherentState_apply hsum, norm_inv, Complex.norm_real, norm_div, norm_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow,
    Real.sq_sqrt hN.le, Real.sq_sqrt (Nat.cast_nonneg _), pow_right_comm ‖z‖ n 2]
  have hN_ne : nonlinearCoherentNorm f ‖z‖ ≠ 0 := hN.ne'
  field_simp

private lemma tsum_weighted_nonlinearCoherent_eq {f : ℕ → ℂ} {z : ℂ} (w : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    (∑' n : ℕ, w n * ‖nonlinearCoherentState f z n‖ ^ 2) =
      (∑' n : ℕ, w n * ((‖z‖ ^ 2) ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) /
        (∑' n : ℕ, (‖z‖ ^ 2) ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by
  have hN : 0 ≤ nonlinearCoherentNorm f ‖z‖ := (nonlinearCoherentNorm_pos hsum).le
  have hnorm_eq : (∑' n : ℕ, (‖z‖ ^ 2) ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) =
      nonlinearCoherentNorm f ‖z‖ := by
    rw [nonlinearCoherentNorm_def]
    exact tsum_congr fun n ↦ by rw [pow_mul]
  rw [hnorm_eq, div_eq_inv_mul, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [nonlinearCoherentState_apply hsum, norm_mul, norm_inv, Complex.norm_real, norm_div,
    norm_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow,
    Real.sq_sqrt hN, Real.sq_sqrt (Nat.cast_nonneg _), pow_right_comm ‖z‖ n 2]
  ring

/-- Hilbert-space expectation value $\langle z; f \mid \hat{n} \mid z; f\rangle =
\langle \hat{n}\rangle_f(|z|^2)$ on `BosonicFockSpace`. -/
theorem inner_numberOp_nonlinearCoherentState {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)))
    (hdom : nonlinearCoherentState f z ∈ numberOp.domain) :
    ⟪nonlinearCoherentState f z, numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ =
      (nonlinearCoherentMean f (‖z‖ ^ 2) : ℂ) := by
  rw [lp.inner_eq_tsum, nonlinearCoherentMean_apply,
    ← tsum_weighted_nonlinearCoherent_eq (fun n ↦ (n : ℝ)) hsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [numberOp_apply_coe, RCLike.inner_apply]
  have hmul : (n : ℂ) * nonlinearCoherentState f z n *
        starRingEnd ℂ (nonlinearCoherentState f z n) =
      (n : ℂ) * (starRingEnd ℂ (nonlinearCoherentState f z n) *
        nonlinearCoherentState f z n) := by ring
  rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Squared norm $\|\hat{n} |z; f\rangle\|^2 = \langle \hat{n}^2\rangle_f(|z|^2)$ on
`BosonicFockSpace`. -/
theorem norm_sq_numberOp_nonlinearCoherentState {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)))
    (hdom : nonlinearCoherentState f z ∈ numberOp.domain) :
    ‖numberOp ⟨nonlinearCoherentState f z, hdom⟩‖ ^ 2 =
      nonlinearCoherentSecondMoment f (‖z‖ ^ 2) := by
  have hre : (⟪numberOp ⟨nonlinearCoherentState f z, hdom⟩,
      numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re =
      ‖numberOp ⟨nonlinearCoherentState f z, hdom⟩‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hre, lp.inner_eq_tsum]
  have hterm : ∀ m : ℕ,
      ⟪(numberOp ⟨nonlinearCoherentState f z, hdom⟩) m,
        (numberOp ⟨nonlinearCoherentState f z, hdom⟩) m⟫_ℂ =
        ((‖(numberOp ⟨nonlinearCoherentState f z, hdom⟩) m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [nonlinearCoherentSecondMoment_apply,
    ← tsum_weighted_nonlinearCoherent_eq (fun n ↦ (n : ℝ) ^ 2) hsum]
  refine tsum_congr fun n ↦ ?_
  rw [numberOp_apply_coe, norm_mul, Complex.norm_natCast, mul_pow]

/-- Exact equality between `nonlinearCoherentMandel f (|z|^2)` and the `numberOp` Hilbert-space
Mandel parameter on `BosonicFockSpace`. -/
theorem nonlinearCoherentMandel_eq_numberOp_mandel {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)))
    (hdom : nonlinearCoherentState f z ∈ numberOp.domain) :
    nonlinearCoherentMandel f (‖z‖ ^ 2) =
      (‖numberOp ⟨nonlinearCoherentState f z, hdom⟩‖ ^ 2 -
          (⟪nonlinearCoherentState f z, numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re ^ 2 -
          (⟪nonlinearCoherentState f z, numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re) /
        (⟪nonlinearCoherentState f z, numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re := by
  rw [nonlinearCoherentMandel_apply, nonlinearCoherentVar_apply,
    ← norm_sq_numberOp_nonlinearCoherentState hsum hdom,
    inner_numberOp_nonlinearCoherentState hsum hdom, Complex.ofReal_re]

/-! ### 2. Folded Binomial Cauchy-Product Kernel and Global $k = 1$ Monotonicity -/

private def binomDiff (N k : ℕ) : ℝ :=
  (if k ≤ N then (Nat.choose N k : ℝ) else 0) -
    (if k = 0 then 0 else if k - 1 ≤ N then (Nat.choose N (k - 1) : ℝ) else 0)

private lemma binomDiff_reflect {N k : ℕ} (hk : k ≤ N) :
    binomDiff N (N + 1 - k) = -binomDiff N k := by
  dsimp only [binomDiff]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have h1 : N + 1 - k ≤ N := by omega
    have h2 : N + 1 - k ≠ 0 := by omega
    have h3 : N + 1 - k - 1 = N - k := by omega
    have h4 : N + 1 - k - 1 ≤ N := by omega
    have h5 : k - 1 ≤ N := by omega
    have h6 : N + 1 - k = N - (k - 1) := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h4, h3, h6, Nat.choose_symm h5,
      Nat.choose_symm hk, ite_eq_left hk, ite_eq_right hk_pos.ne', ite_eq_left h5]
    ring

private lemma binomDiff_pos {N k : ℕ} (hk : k ≤ N / 2) : 0 < binomDiff N k := by
  dsimp only [binomDiff]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hkN : k ≤ N := by omega
    have hkm : k - 1 ≤ N := by omega
    have hpos : 0 < Nat.choose N (k - 1) := Nat.choose_pos hkm
    have hmul := Nat.choose_succ_right_eq N (k - 1)
    rw [show k - 1 + 1 = k by omega] at hmul
    have hlt : Nat.choose N (k - 1) < Nat.choose N k := by
      have hk_lt : k < N - (k - 1) := by omega
      nlinarith
    rw [ite_eq_left hkN, ite_eq_right hk_pos.ne', ite_eq_left hkm]
    exact sub_pos.mpr (by exact_mod_cast hlt)

private lemma finite_binom_kernel_split (N : ℕ) (d : ℕ → ℝ) :
    (∑ i ∈ Finset.range (N + 1),
        (Nat.choose N i : ℝ) * (d i * d (N + 2 - i) - d (i + 1) * d (N + 1 - i))) =
      ∑ r ∈ Finset.range (N + 2), binomDiff N r * (d r * d (N + 2 - r)) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, binomDiff, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · conv_rhs => rw [Finset.sum_range_succ, ite_eq_right (by omega : ¬(N + 1 ≤ N)), zero_mul,
      add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left (Finset.mem_range_succ_iff.mp hi)]
  · conv_rhs => rw [Finset.sum_range_succ', ite_eq_left (rfl : 0 = 0), zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, ite_eq_left hiN,
      show N + 2 - (i + 1) = N + 1 - i by omega]

private lemma finite_binom_kernel_fold (N : ℕ) (d : ℕ → ℝ) :
    (∑ r ∈ Finset.range (N + 2), binomDiff N r * (d r * d (N + 2 - r))) =
      ∑ k ∈ Finset.range (N / 2 + 1),
        binomDiff N k * (d k * d (N + 2 - k) - d (k + 1) * d (N + 1 - k)) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [show 2 * m / 2 = m by omega, show 2 * m + 2 = (m + 1) + (m + 1) by omega,
      Finset.sum_range_add, sub_eq_add_neg]
    have h1 : (∑ x ∈ Finset.range (m + 1),
        binomDiff (2 * m) x * (d x * d ((m + 1) + (m + 1) - x))) =
        ∑ k ∈ Finset.range (m + 1), binomDiff (2 * m) k * (d k * d (2 * m + 2 - k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (m + 1) + (m + 1) - k = 2 * m + 2 - k by omega]
    have h2 : (∑ j ∈ Finset.range (m + 1),
        binomDiff (2 * m) (m + 1 + j) *
          (d (m + 1 + j) * d ((m + 1) + (m + 1) - (m + 1 + j)))) =
        - ∑ k ∈ Finset.range (m + 1), binomDiff (2 * m) k * (d (k + 1) * d (2 * m + 1 - k)) := by
      rw [← Finset.sum_range_reflect (fun j ↦ binomDiff (2 * m) (m + 1 + j) *
          (d (m + 1 + j) * d ((m + 1) + (m + 1) - (m + 1 + j)))) (m + 1),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Finset.mem_range_succ_iff.mp hk
      have hidx : m + 1 + (m + 1 - 1 - k) = 2 * m + 1 - k := by omega
      have hidx2 : (m + 1) + (m + 1) - (2 * m + 1 - k) = k + 1 := by omega
      rw [hidx, hidx2, binomDiff_reflect (by omega : k ≤ 2 * m), mul_comm (d (2 * m + 1 - k)),
        neg_mul]
    rw [h1, h2]
  · rw [show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1) + 2 = (m + 1) + (1 + (m + 1)) by omega,
      Finset.sum_range_add _ (m + 1) (1 + (m + 1)),
      Finset.sum_range_add _ 1 (m + 1), Finset.sum_range_one, sub_eq_add_neg]
    have hmid : binomDiff (2 * m + 1) (m + 1 + 0) *
        (d (m + 1 + 0) * d (m + 1 + (1 + (m + 1)) - (m + 1 + 0))) = 0 := by
      have href := binomDiff_reflect (by omega : m + 1 ≤ 2 * m + 1)
      rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega] at href
      have hz : binomDiff (2 * m + 1) (m + 1) = 0 := by linarith
      rw [add_zero, hz, zero_mul]
    have h1 : (∑ x ∈ Finset.range (m + 1),
        binomDiff (2 * m + 1) x * (d x * d (m + 1 + (1 + (m + 1)) - x))) =
        ∑ k ∈ Finset.range (m + 1),
          binomDiff (2 * m + 1) k * (d k * d (2 * m + 1 + 2 - k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show m + 1 + (1 + (m + 1)) - k = 2 * m + 1 + 2 - k by omega]
    have h2 : (∑ j ∈ Finset.range (m + 1),
        binomDiff (2 * m + 1) (m + 1 + (1 + j)) *
          (d (m + 1 + (1 + j)) * d (m + 1 + (1 + (m + 1)) - (m + 1 + (1 + j))))) =
        - ∑ k ∈ Finset.range (m + 1),
          binomDiff (2 * m + 1) k * (d (k + 1) * d (2 * m + 1 + 1 - k)) := by
      rw [← Finset.sum_range_reflect (fun j ↦ binomDiff (2 * m + 1) (m + 1 + (1 + j)) *
          (d (m + 1 + (1 + j)) * d (m + 1 + (1 + (m + 1)) - (m + 1 + (1 + j))))) (m + 1),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Finset.mem_range_succ_iff.mp hk
      have hidx : m + 1 + (1 + (m + 1 - 1 - k)) = 2 * m + 1 + 1 - k := by omega
      have hidx2 : m + 1 + (1 + (m + 1)) - (2 * m + 1 + 1 - k) = k + 1 := by omega
      rw [hidx, hidx2, binomDiff_reflect (by omega : k ≤ 2 * m + 1),
        mul_comm (d (2 * m + 1 + 1 - k)), neg_mul]
    rw [hmid, zero_add, h1, h2]

private lemma d_rec_pos {w d : ℕ → ℝ} (hw : ∀ n, 1 ≤ n → 0 < w n) (hd0 : d 0 = 1)
    (hds : ∀ n, d (n + 1) = d n / (w (n + 1)) ^ 2) (n : ℕ) : 0 < d n := by
  induction n with
  | zero => rw [hd0]; exact zero_lt_one
  | succ k ih => rw [hds]; exact div_pos ih (sq_pos_of_pos (hw (k + 1) (by omega)))

private lemma core_series_mandel_sign {w d : ℕ → ℝ} (hw : ∀ n, 1 ≤ n → 0 < w n) (hd0 : d 0 = 1)
    (hds : ∀ n, d (n + 1) = d n / (w (n + 1)) ^ 2) {x σ : ℝ} (hx : 0 < x)
    (hpair : ∀ {a b : ℕ}, 1 ≤ a → a < b → 0 < σ * ((w a) ^ 2 - (w b) ^ 2))
    (hsum0 : Summable (fun n : ℕ ↦ d n / (n.factorial : ℝ) * x ^ n))
    (hsum2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (d n / (n.factorial : ℝ) * x ^ n))) :
    let S₀ := ∑' n : ℕ, d n / (n.factorial : ℝ) * x ^ n
    let S₁ := ∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * x ^ n)
    let S₂ := ∑' n : ℕ, (n : ℝ) ^ 2 * (d n / (n.factorial : ℝ) * x ^ n)
    0 < σ * ((S₂ / S₀ - (S₁ / S₀) ^ 2 - S₁ / S₀) / (S₁ / S₀)) := by
  intro S₀ S₁ S₂
  have hd_pos : ∀ n : ℕ, 0 < d n := d_rec_pos hw hd0 hds
  have hS₀_pos : 0 < S₀ :=
    lt_of_lt_of_le (by simp [hd0] : (0 : ℝ) < d 0 / ((0 : ℕ).factorial : ℝ) * x ^ 0)
      (hsum0.le_tsum 0 fun n _ ↦
        mul_nonneg (div_nonneg (hd_pos n).le (Nat.cast_nonneg _)) (pow_nonneg hx.le _))
  have hsum1 : Summable (fun n : ℕ ↦ (n : ℝ) * (d n / (n.factorial : ℝ) * x ^ n)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (div_nonneg (hd_pos n).le (Nat.cast_nonneg _)) (pow_nonneg hx.le _)))
      (fun n ↦ ?_) hsum2
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (div_nonneg (hd_pos n).le (Nat.cast_nonneg _)) (pow_nonneg hx.le _))
    cases n with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := Nat.one_le_cast.mpr (by omega)
      nlinarith
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le (by
      simpa using mul_pos (hd_pos 1) hx :
        0 < ((1 : ℕ) : ℝ) * (d 1 / ((1 : ℕ).factorial : ℝ) * x ^ 1))
    (hsum1.le_tsum 1 fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (div_nonneg (hd_pos n).le (Nat.cast_nonneg _)) (pow_nonneg hx.le _)))
  have hsum_fact2 :
      Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * (d n / (n.factorial : ℝ) * x ^ n)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum2
    · refine mul_nonneg ?_
        (mul_nonneg (div_nonneg (hd_pos n).le (Nat.cast_nonneg _)) (pow_nonneg hx.le _))
      cases n with
      | zero => simp
      | succ m =>
        have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := Nat.one_le_cast.mpr (by omega)
        nlinarith
    · refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (div_nonneg (hd_pos n).le (Nat.cast_nonneg _)) (pow_nonneg hx.le _))
      cases n with
      | zero => simp
      | succ m => nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
  have hT₁_sum : Summable (fun n : ℕ ↦ d (n + 1) / (n.factorial : ℝ) * x ^ n) := by
    have hs := ((summable_nat_add_iff 1).mpr hsum1).mul_left x⁻¹
    refine hs.congr fun n ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp
  have hT₂_sum : Summable (fun n : ℕ ↦ d (n + 2) / (n.factorial : ℝ) * x ^ n) := by
    have hs := ((summable_nat_add_iff 2).mpr hsum_fact2).mul_left (x ^ 2)⁻¹
    refine hs.congr fun n ↦ ?_
    rw [show n + 2 = n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, pow_add]
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx_ne : x ≠ 0 := hx.ne'
    push_cast; field_simp; ring
  let T₀ : ℕ → ℝ := fun n ↦ d n / (n.factorial : ℝ) * x ^ n
  let T₁ : ℕ → ℝ := fun n ↦ d (n + 1) / (n.factorial : ℝ) * x ^ n
  let T₂ : ℕ → ℝ := fun n ↦ d (n + 2) / (n.factorial : ℝ) * x ^ n
  have hT₀_norm : Summable (fun n : ℕ ↦ ‖T₀ n‖) :=
    hsum0.congr fun n ↦ (Real.norm_of_nonneg
      (mul_nonneg (div_nonneg (hd_pos n).le (Nat.cast_nonneg _)) (pow_nonneg hx.le _))).symm
  have hT₁_norm : Summable (fun n : ℕ ↦ ‖T₁ n‖) :=
    hT₁_sum.congr fun n ↦ (Real.norm_of_nonneg
      (mul_nonneg (div_nonneg (hd_pos (n + 1)).le (Nat.cast_nonneg _))
        (pow_nonneg hx.le _))).symm
  have hT₂_norm : Summable (fun n : ℕ ↦ ‖T₂ n‖) :=
    hT₂_sum.congr fun n ↦ (Real.norm_of_nonneg
      (mul_nonneg (div_nonneg (hd_pos (n + 2)).le (Nat.cast_nonneg _))
        (pow_nonneg hx.le _))).symm
  have hS₁_eq : S₁ = x * ∑' n : ℕ, T₁ n := by
    rw [show S₁ = ∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * x ^ n) from rfl,
      hsum1.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [T₁]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hS₂_sub_eq : S₂ - S₁ = x ^ 2 * ∑' n : ℕ, T₂ n := by
    have hsf_eq : S₂ - S₁ =
        ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (d n / (n.factorial : ℝ) * x ^ n) := by
      rw [← hsum2.tsum_sub hsum1]
      exact tsum_congr fun n ↦ by ring
    rw [hsf_eq, hsum_fact2.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum_fact2).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, sub_self, mul_zero, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [T₂]
    rw [show n + 2 = n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, pow_add]
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp; ring
  have hdiff_hasSum :=
    ((hasSum_sum_range_mul_of_summable_norm hT₀_norm hT₂_norm).sub
      (hasSum_sum_range_mul_of_summable_norm hT₁_norm hT₁_norm)).mul_left σ
  let Δ : ℕ → ℝ := fun N ↦
    ∑ k ∈ Finset.range (N / 2 + 1),
      binomDiff N k * (d k * d (N + 2 - k) - d (k + 1) * d (N + 1 - k))
  have hterm_eq : ∀ N : ℕ,
      (∑ i ∈ Finset.range (N + 1), T₀ i * T₂ (N - i)) -
          (∑ i ∈ Finset.range (N + 1), T₁ i * T₁ (N - i)) =
        (x ^ N / (N.factorial : ℝ)) * Δ N := fun N ↦ by
    dsimp only [Δ]
    rw [← Finset.sum_sub_distrib, ← finite_binom_kernel_fold, ← finite_binom_kernel_split,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    have hch : (Nat.choose N i : ℝ) * ((i.factorial : ℝ) * ((N - i).factorial : ℝ)) =
        (N.factorial : ℝ) := by
      exact_mod_cast (by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hiN)
    have hi_f : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hni_f : ((N - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - i))
    have hN_f : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hch_ne : (Nat.choose N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hiN).ne'
    dsimp only [T₀, T₁, T₂]
    rw [show N - i + 2 = N + 2 - i by omega, show N - i + 1 = N + 1 - i by omega, ← hch,
      show x ^ N = x ^ i * x ^ (N - i) from by rw [← pow_add, Nat.add_sub_cancel' hiN]]
    field_simp
  have hΔ_pos : ∀ N : ℕ, ∀ k ≤ N / 2,
      0 < σ * (d k * d (N + 2 - k) - d (k + 1) * d (N + 1 - k)) := fun N k hk ↦ by
    have hkN : k ≤ N := by omega
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : k + 1 < N + 2 - k := by omega
    have hstep1 : d (k + 1) = d k / (w (k + 1)) ^ 2 := hds k
    have hstep2 : d (N + 2 - k) = d (N + 1 - k) / (w (N + 2 - k)) ^ 2 := by
      have hid : N + 2 - k = (N + 1 - k) + 1 := by omega
      rw [hid, hds, ← hid]
    have hw1_pos : 0 < (w (k + 1)) ^ 2 := sq_pos_of_pos (hw (k + 1) h1)
    have hw2_pos : 0 < (w (N + 2 - k)) ^ 2 := sq_pos_of_pos (hw (N + 2 - k) (by omega))
    have heq : σ * (d k * d (N + 2 - k) - d (k + 1) * d (N + 1 - k)) =
        (d k * d (N + 1 - k) / ((w (k + 1)) ^ 2 * (w (N + 2 - k)) ^ 2)) *
          (σ * ((w (k + 1)) ^ 2 - (w (N + 2 - k)) ^ 2)) := by
      have hw1_ne : w (k + 1) ≠ 0 := (hw (k + 1) h1).ne'
      have hw2_ne : w (N + 2 - k) ≠ 0 := (hw (N + 2 - k) (by omega)).ne'
      rw [hstep1, hstep2]
      field_simp
    rw [heq]
    exact mul_pos (div_pos (mul_pos (hd_pos k) (hd_pos _)) (mul_pos hw1_pos hw2_pos))
      (hpair h1 h2)
  have hΔ_sign : ∀ N : ℕ, 0 < σ * Δ N := fun N ↦ by
    dsimp only [Δ]
    rw [Finset.mul_sum]
    have hnonneg : ∀ k ∈ Finset.range (N / 2 + 1),
        0 ≤ σ * (binomDiff N k * (d k * d (N + 2 - k) - d (k + 1) * d (N + 1 - k))) := by
      intro k hk
      have hkle : k ≤ N / 2 := Finset.mem_range_succ_iff.mp hk
      rw [show σ * (binomDiff N k * (d k * d (N + 2 - k) - d (k + 1) * d (N + 1 - k))) =
          binomDiff N k * (σ * (d k * d (N + 2 - k) - d (k + 1) * d (N + 1 - k))) by ring]
      exact mul_nonneg (binomDiff_pos hkle).le (hΔ_pos N k hkle).le
    refine Finset.sum_pos' hnonneg ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    rw [show σ * (binomDiff N 0 * (d 0 * d (N + 2 - 0) - d (0 + 1) * d (N + 1 - 0))) =
        binomDiff N 0 * (σ * (d 0 * d (N + 2 - 0) - d (0 + 1) * d (N + 1 - 0))) by ring]
    exact mul_pos (binomDiff_pos (Nat.zero_le _)) (hΔ_pos N 0 (Nat.zero_le _))
  have hprod_pos : 0 < σ * ((∑' n, T₀ n) * (∑' n, T₂ n) - (∑' n, T₁ n) * (∑' n, T₁ n)) := by
    rw [← hdiff_hasSum.tsum_eq]
    refine lt_of_lt_of_le ?_ (hdiff_hasSum.summable.le_tsum 0 fun N _ ↦ ?_)
    · rw [hterm_eq 0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact hΔ_pos 0 0 (le_rfl) |> fun h0 ↦ by simpa [Δ, binomDiff] using h0
    · rw [hterm_eq N,
        show σ * (x ^ N / (N.factorial : ℝ) * Δ N) = x ^ N / (N.factorial : ℝ) * (σ * Δ N) by
          ring]
      exact mul_nonneg (div_nonneg (pow_nonneg hx.le _) (Nat.cast_nonneg _)) (hΔ_sign N).le
  have hM_eq : σ * ((S₂ / S₀ - (S₁ / S₀) ^ 2 - S₁ / S₀) / (S₁ / S₀)) =
      (x ^ 2 / (S₀ * S₁)) *
        (σ * ((∑' n, T₀ n) * (∑' n, T₂ n) - (∑' n, T₁ n) * (∑' n, T₁ n))) := by
    rw [hS₁_eq, show S₂ = (S₂ - S₁) + S₁ by ring, hS₂_sub_eq, hS₁_eq]
    rw [show S₀ = ∑' n, T₀ n from rfl]
    have hT0_ne : (∑' n, T₀ n) ≠ 0 := hS₀_pos.ne'
    have hT1_ne : (∑' n, T₁ n) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hS₁_eq; linarith
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp; ring
  rw [hM_eq]
  exact mul_pos (div_pos (sq_pos_of_pos hx) (mul_pos hS₀_pos hS₁_pos)) hprod_pos

private lemma strictPair_of_strictAnti {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ n → 0 < w n)
    (hanti : StrictAntiOn w (Set.Ici 1)) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    0 < 1 * ((w a) ^ 2 - (w b) ^ 2) := by
  have hlt : w b < w a := hanti ha (le_trans ha hab.le) hab
  have hsq : (w b) ^ 2 < (w a) ^ 2 := by
    nlinarith [hw a ha, hw b (le_trans ha hab.le)]
  linarith

private lemma strictPair_of_strictMono {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ n → 0 < w n)
    (hmono : StrictMonoOn w (Set.Ici 1)) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    0 < (-1) * ((w a) ^ 2 - (w b) ^ 2) := by
  have hlt : w a < w b := hmono ha (le_trans ha hab.le) hab
  have hsq : (w a) ^ 2 < (w b) ^ 2 := by
    nlinarith [hw a ha, hw b (le_trans ha hab.le)]
  linarith

private lemma core_nonlinearCoherent_mandel_sign {f : ℕ → ℂ} {z : ℂ} (σ : ℝ)
    (hf : ∀ n, 1 ≤ n → f n ≠ 0)
    (hpair : ∀ {a b : ℕ}, 1 ≤ a → a < b → 0 < σ * (‖f a‖ ^ 2 - ‖f b‖ ^ 2))
    (hz : z ≠ 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)))
    (hdom : nonlinearCoherentState f z ∈ numberOp.domain) :
    0 < σ * nonlinearCoherentMandel f (‖z‖ ^ 2) ∧
      0 < σ * ((‖numberOp ⟨nonlinearCoherentState f z, hdom⟩‖ ^ 2 -
          (⟪nonlinearCoherentState f z,
            numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re ^ 2 -
          (⟪nonlinearCoherentState f z,
            numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re) /
        (⟪nonlinearCoherentState f z,
          numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re) := by
  let w : ℕ → ℝ := fun n ↦ ‖f n‖
  let d : ℕ → ℝ := fun n ↦ (‖deformedFactorial f n‖ ^ 2)⁻¹
  have hw : ∀ n, 1 ≤ n → 0 < w n := fun n hn ↦ norm_pos_iff.mpr (hf n hn)
  have hd0 : d 0 = 1 := by simp [d]
  have hds : ∀ n, d (n + 1) = d n / (w (n + 1)) ^ 2 := fun n ↦ by
    dsimp only [d, w]
    rw [deformedFactorial_succ, norm_mul, mul_pow, mul_inv, div_eq_mul_inv]
  have hsum0 : Summable (fun n : ℕ ↦ d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n) := by
    refine hsum.congr fun n ↦ ?_
    dsimp only [d]; rw [pow_mul]; ring
  have hsum2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) := by
    refine (summable_nl_weight_sq_of_mem_numberOp_domain hsum hdom).congr fun n ↦ ?_
    dsimp only [d]; ring
  have hcore := core_series_mandel_sign hw hd0 hds (sq_pos_of_pos (norm_pos_iff.mpr hz)) hpair
    hsum0 hsum2
  have hM_eq : nonlinearCoherentMandel f (‖z‖ ^ 2) =
      ((∑' n : ℕ, (n : ℝ) ^ 2 * (d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) /
          (∑' n : ℕ, d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n) -
        ((∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) /
          (∑' n : ℕ, d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) ^ 2 -
        (∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) /
          (∑' n : ℕ, d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) /
      ((∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) /
        (∑' n : ℕ, d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n)) := by
    rw [nonlinearCoherentMandel_apply, nonlinearCoherentVar_apply,
      nonlinearCoherentSecondMoment_apply, nonlinearCoherentMean_apply]
    simp_rw [show ∀ n : ℕ, (‖z‖ ^ 2) ^ n / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2) =
      d n / (n.factorial : ℝ) * (‖z‖ ^ 2) ^ n from fun n ↦ by dsimp only [d]; ring]
  have hpos : 0 < σ * nonlinearCoherentMandel f (‖z‖ ^ 2) := by rwa [hM_eq]
  exact ⟨hpos, by rwa [← nonlinearCoherentMandel_eq_numberOp_mandel hsum hdom]⟩

/-- Global $k = 1$ monotonicity criterion (super-Poissonian half): for any nonzero deformation
function $f$ with strictly decreasing modulus $|f|$ on $n \ge 1$ and every $z \ne 0$ whose coherent
state lies in `numberOp.domain`, the Mandel parameter is strictly positive ($\mathcal{Q} > 0$). -/
theorem nonlinearCoherent_mandel_pos_of_strictAnti {f : ℕ → ℂ} {z : ℂ}
    (hf : ∀ n, 1 ≤ n → f n ≠ 0) (hanti : StrictAntiOn (fun n : ℕ ↦ ‖f n‖) (Set.Ici 1))
    (hz : z ≠ 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)))
    (hdom : nonlinearCoherentState f z ∈ numberOp.domain) :
    0 < nonlinearCoherentMandel f (‖z‖ ^ 2) ∧
      0 < (‖numberOp ⟨nonlinearCoherentState f z, hdom⟩‖ ^ 2 -
          (⟪nonlinearCoherentState f z,
            numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re ^ 2 -
          (⟪nonlinearCoherentState f z,
            numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re) /
        (⟪nonlinearCoherentState f z,
          numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re := by
  have h := core_nonlinearCoherent_mandel_sign 1 hf
    (strictPair_of_strictAnti (fun n hn ↦ norm_pos_iff.mpr (hf n hn)) hanti) hz hsum hdom
  simpa using h

/-- Global $k = 1$ monotonicity criterion (sub-Poissonian half): for nonzero $f$ with strictly
increasing modulus $|f|$ on $n \ge 1$ and every $z \ne 0$ whose coherent state lies in
`numberOp.domain`, the Mandel parameter is strictly negative ($\mathcal{Q} < 0$). -/
theorem nonlinearCoherent_mandel_neg_of_strictMono {f : ℕ → ℂ} {z : ℂ}
    (hf : ∀ n, 1 ≤ n → f n ≠ 0) (hmono : StrictMonoOn (fun n : ℕ ↦ ‖f n‖) (Set.Ici 1))
    (hz : z ≠ 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)))
    (hdom : nonlinearCoherentState f z ∈ numberOp.domain) :
    nonlinearCoherentMandel f (‖z‖ ^ 2) < 0 ∧
      (‖numberOp ⟨nonlinearCoherentState f z, hdom⟩‖ ^ 2 -
          (⟪nonlinearCoherentState f z,
            numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re ^ 2 -
          (⟪nonlinearCoherentState f z,
            numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re) /
        (⟪nonlinearCoherentState f z,
          numberOp ⟨nonlinearCoherentState f z, hdom⟩⟫_ℂ).re < 0 := by
  have h := core_nonlinearCoherent_mandel_sign (-1) hf
    (strictPair_of_strictMono (fun n hn ↦ norm_pos_iff.mpr (hf n hn)) hmono) hz hsum hdom
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma core_kHypercat_k1_mandel_sign {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} (σ : ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l)
    (hpair : ∀ {a b : ℕ}, 1 ≤ a → a < b →
      0 < σ * ((hypergeomDeformation α β a) ^ 2 - (hypergeomDeformation α β b) ^ 2))
    {x : ℝ} (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    0 < σ * kHypercatMandel α β 1 0 x := by
  let w : ℕ → ℝ := hypergeomDeformation α β
  let d : ℕ → ℝ := fun n ↦
    (‖deformedFactorial (fun m ↦ (hypergeomDeformation α β m : ℂ)) n‖ ^ 2)⁻¹
  have hw : ∀ n, 1 ≤ n → 0 < w n := fun n _ ↦ hypergeomDeformation_pos hα hβ n
  have hd0 : d 0 = 1 := by simp [d]
  have hds : ∀ n, d (n + 1) = d n / (w (n + 1)) ^ 2 := fun n ↦ by
    dsimp only [d, w]
    rw [deformedFactorial_succ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ _).le, mul_pow, mul_inv, div_eq_mul_inv]
  have hterm_eq : ∀ n : ℕ, d n / (n.factorial : ℝ) * x ^ n = x ^ n / hypergeomRho α β n :=
    fun n ↦ by
      dsimp only [d]
      rw [hypergeomRho_eq_factorial_mul_deformedFactorial_sq hα hβ n]
      ring
  have hpq_lt : p < q + 1 ∨ (p = q + 1 ∧ x < 1) :=
    hpq.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, (abs_lt.mp h2).2⟩
  have hsum0 : Summable (fun n : ℕ ↦ d n / (n.factorial : ℝ) * x ^ n) := by
    simpa [hterm_eq] using summable_pow_mul_pow_div_hypergeomRho hα hβ 0 hx.le hpq_lt
  have hsum2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (d n / (n.factorial : ℝ) * x ^ n)) :=
    (summable_pow_mul_pow_div_hypergeomRho hα hβ 2 hx.le hpq_lt).congr fun n ↦ by
      rw [hterm_eq, mul_div_assoc]
  have hcore := core_series_mandel_sign hw hd0 hds hx hpair hsum0 hsum2
  have hM_eq : kHypercatMandel α β 1 0 x =
      ((∑' n : ℕ, (n : ℝ) ^ 2 * (d n / (n.factorial : ℝ) * x ^ n)) /
          (∑' n : ℕ, d n / (n.factorial : ℝ) * x ^ n) -
        ((∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * x ^ n)) /
          (∑' n : ℕ, d n / (n.factorial : ℝ) * x ^ n)) ^ 2 -
        (∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * x ^ n)) /
          (∑' n : ℕ, d n / (n.factorial : ℝ) * x ^ n)) /
      ((∑' n : ℕ, (n : ℝ) * (d n / (n.factorial : ℝ) * x ^ n)) /
        (∑' n : ℕ, d n / (n.factorial : ℝ) * x ^ n)) := by
    simp only [kHypercatMandel_apply, kHypercatPhotonVar_apply, kHypercatSecondMoment_apply,
      kHypercatMeanPhoton_apply, mul_one, Nat.add_zero, mul_div_assoc, hterm_eq]
  rwa [hM_eq]

/-- Specialization to $1$-hypercats ($k = 1, j = 0$): strictly decreasing `hypergeomDeformation` on
$n \ge 1$ implies $\mathcal{Q}(\alpha, \beta; 1, 0; x) > 0$ for all $x > 0$ on the convergence
domain. -/
theorem kHypercatMandel_one_zero_pos_of_strictAnti {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l)
    (hanti : StrictAntiOn (hypergeomDeformation α β) (Set.Ici 1))
    {x : ℝ} (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    0 < kHypercatMandel α β 1 0 x := by
  have h := core_kHypercat_k1_mandel_sign 1 hα hβ
    (strictPair_of_strictAnti (fun n _ ↦ hypergeomDeformation_pos hα hβ n) hanti) hx hpq
  simpa using h

/-- Specialization to $1$-hypercats ($k = 1, j = 0$): strictly increasing `hypergeomDeformation` on
$n \ge 1$ implies $\mathcal{Q}(\alpha, \beta; 1, 0; x) < 0$ for all $x > 0$ on the convergence
domain. -/
theorem kHypercatMandel_one_zero_neg_of_strictMono {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l)
    (hmono : StrictMonoOn (hypergeomDeformation α β) (Set.Ici 1))
    {x : ℝ} (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatMandel α β 1 0 x < 0 := by
  have h := core_kHypercat_k1_mandel_sign (-1) hα hβ
    (strictPair_of_strictMono (fun n _ ↦ hypergeomDeformation_pos hα hβ n) hmono) hx hpq
  linarith

/-! ### 3. Confluent ($p = 1 = q$) Classification and $k \ge 2$ Small-Amplitude Reversals -/

private lemma strictAntiOn_Ici_one_of_succ {g : ℕ → ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → g (n + 1) < g n) : StrictAntiOn g (Set.Ici 1) := by
  intro a ha b hb hab
  clear hb
  induction b, hab using Nat.le_induction with
  | base => exact h a ha
  | succ b hlt ih => exact lt_trans (h b (le_trans ha (Nat.le_of_succ_le hlt))) ih

private lemma strictMonoOn_Ici_one_of_succ {g : ℕ → ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → g n < g (n + 1)) : StrictMonoOn g (Set.Ici 1) := by
  intro a ha b hb hab
  clear hb
  induction b, hab using Nat.le_induction with
  | base => exact h a ha
  | succ b hlt ih => exact lt_trans ih (h b (le_trans ha (Nat.le_of_succ_le hlt)))

/-- For confluent parameters $0 < a < b$, $f(n) = \sqrt{(b + n - 1) / (a + n - 1)}$ is strictly
decreasing on $n \ge 1$. -/
theorem confluent_hypergeomDeformation_strictAnti {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a < b) :
    StrictAntiOn (hypergeomDeformation ![a] ![b]) (Set.Ici 1) := by
  refine strictAntiOn_Ici_one_of_succ fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hypergeomDeformation_succ, hypergeomDeformation_succ]
  simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For confluent parameters $0 < b < a$, $f(n) = \sqrt{(b + n - 1) / (a + n - 1)}$ is strictly
increasing on $n \ge 1$. -/
theorem confluent_hypergeomDeformation_strictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b < a) :
    StrictMonoOn (hypergeomDeformation ![a] ![b]) (Set.Ici 1) := by
  refine strictMonoOn_Ici_one_of_succ fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hypergeomDeformation_succ, hypergeomDeformation_succ]
  simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Super-Poissonian confluent coherent states: for $0 < a < b$ and $x > 0$,
$\mathcal{Q}(a, b; 1, 0; x) > 0$. -/
theorem confluent_k1_mandel_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (hx : 0 < x) :
    0 < kHypercatMandel ![a] ![b] 1 0 x :=
  kHypercatMandel_one_zero_pos_of_strictAnti (Fin.forall_fin_one.mpr ha)
    (Fin.forall_fin_one.mpr hb) (confluent_hypergeomDeformation_strictAnti ha hb hab) hx
    (Or.inl (by omega))

/-- Poissonian self-conjugate confluent coherent states: for $a > 0$ and $x \ne 0$,
$\mathcal{Q}(a, a; 1, 0; x) = 0$. -/
theorem confluent_k1_mandel_zero {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    kHypercatMandel ![a] ![a] 1 0 x = 0 := by
  rw [confluent_self_kHypercatMandel ha 1 0 x, (canonical_k1_fanoFactor_mandel hx).2]

/-- Sub-Poissonian confluent coherent states: for $0 < b < a$ and $x > 0$,
$\mathcal{Q}(a, b; 1, 0; x) < 0$. -/
theorem confluent_k1_mandel_neg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hx : 0 < x) :
    kHypercatMandel ![a] ![b] 1 0 x < 0 :=
  kHypercatMandel_one_zero_neg_of_strictMono (Fin.forall_fin_one.mpr ha)
    (Fin.forall_fin_one.mpr hb) (confluent_hypergeomDeformation_strictMono ha hb hba) hx
    (Or.inl (by omega))

/-- Small-amplitude sign reversal for sub-Poissonian confluent $k$-hypercats ($k \ge 2$): even when
$0 < b < a$ (strictly increasing $f$, sub-Poissonian at $k = 1$), the even-sector ($j = 0$)
$k$-hypercat has strictly positive Mandel parameter $\mathcal{Q}(a, b; k, 0; x) > 0$ on some
neighborhood $(0, \delta)$ of $0$. -/
theorem exists_pos_confluent_sub_mandel_pos_of_k_ge_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, 0 < kHypercatMandel ![a] ![b] k 0 x := by
  have hα : ∀ i : Fin 1, 0 < ![a] i := fun i ↦ by fin_cases i; exact ha
  have hβ : ∀ i : Fin 1, 0 < ![b] i := fun i ↦ by fin_cases i; exact hb
  have hlim := tendsto_kHypercatMandel_zero_nhdsGT_zero hα hβ (p := 1) (q := 1) (by omega)
    (by omega : 1 ≤ k)
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < kHypercatMandel ![a] ![b] k 0 x :=
    hlim.eventually (Ioi_mem_nhds hk_pos)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨δ, hδ, fun x hx ↦ hsub hx⟩

/-- Small-amplitude sign reversal for super-Poissonian confluent $k$-hypercats ($k \ge 2$): for any
$0 < a, b$, $k \ge 2$, and excited sector $1 \le j < k$, $\mathcal{Q}(a, b; k, j; x) < 0$ on some
neighborhood $(0, \delta)$ of $0$. -/
theorem exists_pos_confluent_super_mandel_neg_of_k_ge_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, kHypercatMandel ![a] ![b] k j x < 0 := by
  have hα : ∀ i : Fin 1, 0 < ![a] i := fun i ↦ by fin_cases i; exact ha
  have hβ : ∀ i : Fin 1, 0 < ![b] i := fun i ↦ by fin_cases i; exact hb
  have hlim := tendsto_kHypercatMandel_pos_nhdsGT_zero hα hβ (p := 1) (q := 1) (by omega)
    (by omega : 1 ≤ k) hj
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), kHypercatMandel ![a] ![b] k j x < 0 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨δ, hδ, fun x hx ↦ hsub hx⟩

/-- Every confluent hypergeometric coherent state $|z; a, b\rangle$ ($a, b > 0, z \in \mathbb{C}$)
belongs to `numberOp.domain` on `BosonicFockSpace`. -/
theorem confluent_hypergeomCoherentState_mem_numberOp_domain {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : ℂ) :
    hypergeomCoherentState ![a] ![b] z ∈ numberOp.domain := by
  have hα : ∀ i : Fin 1, 0 < ![a] i := fun i ↦ by fin_cases i; exact ha
  have hβ : ∀ i : Fin 1, 0 < ![b] i := fun i ↦ by fin_cases i; exact hb
  have hz_dom : (1 : ℕ) < 1 + 1 ∨ (1 = 1 + 1 ∧ ‖z‖ < 1) := Or.inl (by omega)
  have hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho ![a] ![b] n) := by
    have hw := summable_norm_pow_div_hypergeomRho (w := ((‖z‖ ^ 2 : ℝ) : ℂ)) hα hβ
      (Or.inl (by omega))
    simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hw
  rw [← kHypercat_one_zero hα hβ hsum]
  exact kHypercat_mem_numberOp_domain hα hβ le_rfl Nat.zero_lt_one (Or.inr rfl) hz_dom

/-- Joint non-vacuity witness on `BosonicFockSpace`: at $a = 1, b = 2, z = 1$, the confluent
coherent state lies in `numberOp.domain` and its `numberOp` Hilbert-space Mandel parameter is
strictly positive. -/
theorem confluent_one_two_numberOp_mandel_pos :
    let f : ℕ → ℂ := fun n ↦ (hypergeomDeformation ![(1 : ℝ)] ![(2 : ℝ)] n : ℂ)
    ∃ hdom : hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1 ∈ numberOp.domain,
      0 < nonlinearCoherentMandel f (‖(1 : ℂ)‖ ^ 2) ∧
        0 < (‖numberOp ⟨hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1, hdom⟩‖ ^ 2 -
            (⟪hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1,
              numberOp ⟨hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1, hdom⟩⟫_ℂ).re ^ 2 -
            (⟪hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1,
              numberOp ⟨hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1, hdom⟩⟫_ℂ).re) /
          (⟪hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1,
            numberOp ⟨hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1, hdom⟩⟫_ℂ).re := by
  intro f
  have hα : ∀ i : Fin 1, 0 < ![(1 : ℝ)] i := fun i ↦ by fin_cases i; norm_num
  have hβ : ∀ i : Fin 1, 0 < ![(2 : ℝ)] i := fun i ↦ by fin_cases i; norm_num
  have hdom : hypergeomCoherentState ![(1 : ℝ)] ![(2 : ℝ)] 1 ∈ numberOp.domain :=
    confluent_hypergeomCoherentState_mem_numberOp_domain zero_lt_one zero_lt_two 1
  have hsum_hyp :
      Summable (fun n : ℕ ↦ (‖(1 : ℂ)‖ ^ 2) ^ n / hypergeomRho ![(1 : ℝ)] ![(2 : ℝ)] n) := by
    have hw := summable_norm_pow_div_hypergeomRho (w := ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ)) hα hβ
      (Or.inl (by omega))
    simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hw
  have hsum : Summable (fun n : ℕ ↦
      ‖(1 : ℂ)‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by
    refine hsum_hyp.congr fun n ↦ ?_
    rw [pow_mul, hypergeomRho_eq_factorial_mul_deformedFactorial_sq hα hβ n]
  have hf : ∀ n, 1 ≤ n → f n ≠ 0 := fun n _ ↦
    Complex.ofReal_ne_zero.mpr (hypergeomDeformation_ne_zero hα hβ n)
  have hanti : StrictAntiOn (fun n : ℕ ↦ ‖f n‖) (Set.Ici 1) := by
    refine (confluent_hypergeomDeformation_strictAnti zero_lt_one zero_lt_two (by norm_num)).congr
      fun n _ ↦ ?_
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ n).le]
  have hmain := nonlinearCoherent_mandel_pos_of_strictAnti hf hanti one_ne_zero hsum hdom
  exact ⟨hdom, hmain⟩

end Papers.arxiv_1910_08180
end
