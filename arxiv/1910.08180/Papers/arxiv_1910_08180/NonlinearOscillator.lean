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

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1910_08180.FockSpace

import Mathlib.Analysis.PSeries

/-!
# Nonlinear $f$-Coherent States and Hypergeometric Coherent States

This module builds on `Papers.arxiv_1910_08180.FockSpace` to formalize Barut--Girardello
nonlinear $f$-coherent states $|z; f\rangle$, their dual exponential creation-series
representation, and generalized hypergeometric coherent states $|z; \alpha, \beta\rangle$ over
arbitrary parameter tuples $(\alpha, \beta)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.nonlinearCoherentNorm`,
  `Papers.arxiv_1910_08180.nonlinearCoherentState`,
  `Papers.arxiv_1910_08180.dualDeformation`: Barut--Girardello nonlinear $f$-coherent states
  $|z; f\rangle$, their unit-norm and $\hat{a}_f^k$-eigenstate theorems, and their dual
  exponential creation-series representation.
* `Papers.arxiv_1910_08180.hypergeomDeformation`, `Papers.arxiv_1910_08180.hypergeomRho`,
  `Papers.arxiv_1910_08180.genHypergeomSeries`, `Papers.arxiv_1910_08180.genHypergeomReal`,
  `Papers.arxiv_1910_08180.hypergeomCoherentState`: generalized hypergeometric coherent states
  $|z; \alpha, \beta\rangle$, bridge to `Complex.regularizedHGFun`, interior and boundary
  convergence theorems, overlap identity, and norm-continuity on the convergence domain.

## Source correspondence

* Section I, Eq. (2): `nonlinearCoherentNorm`, `nonlinearCoherentState`,
  `fAnnihilationOp_nonlinearCoherentState`.
* Section II, Eqs. (4)--(6): `hypergeomDeformation`, `hypergeomRho`, `genHypergeomSeries`,
  `genHypergeomReal`, `hypergeomCoherentState`,
  `genHypergeomSeries_eq_prod_gamma_mul_regularizedHGFun`.
* Section II.A, Eq. (7) and Eq. (12): `dualDeformation`,
  `hasSum_nonlinearCoherentState_dualCreation`.
* Section II.A, Eq. (8): `inner_hypergeomCoherentState`.

## Formalization notes

* Section II.A (paragraph following Eq. 6, `arXiv:1910.08180v1`): the text states that for
  $p = q + 1$ the normalization series $\mathcal{N}_f(|z|) = {}_p F_q(\alpha, \beta; |z|^2)$
  converges at $|z| = 1$ whenever $0 \le \eta < 1$ and $z \ne 1$, where
  $\eta = \sum_{i=1}^p \alpha_i - \sum_{j=1}^q \beta_j$. Because the argument of ${}_p F_q$ in
  $\mathcal{N}_f(|z|)$ is $|z|^2 = 1$ (positive real unity) for every $z$ on the unit circle,
  conditional convergence of ${}_p F_q(\alpha, \beta; w)$ for $w \ne 1$ on $|w| = 1$ does not
  apply to $|z|^2 = 1$: at $p = 1, q = 0, \alpha = (1/2)$ and $z = -1 \ne 1$, the normalization
  series diverges (`not_summable_hypergeomNorm_half_at_neg_one`), whereas for $\eta < 0$ it
  converges on the entire unit circle (`summable_div_hypergeomRho_at_one_of_sum_lt`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter
open scoped Topology ComplexConjugate BigOperators InnerProductSpace

/-! ### 1. General Nonlinear $f$-Coherent States and Duality -/

/-- The normalization function $\mathcal{N}_f(r) = \sum_{n=0}^\infty \frac{r^{2n}}{n!\,|f(n)!|^2}$
of a nonlinear $f$-coherent state. -/
def nonlinearCoherentNorm (f : ℕ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)

/-- Unfolding identity for `nonlinearCoherentNorm`. -/
theorem nonlinearCoherentNorm_def (f : ℕ → ℂ) (r : ℝ) :
    nonlinearCoherentNorm f r =
      ∑' n : ℕ, r ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2) := rfl

/-- At $r = 0$, the normalization factor $\mathcal{N}_f(0)$ equals $1$. -/
@[simp, grind =]
theorem nonlinearCoherentNorm_zero (f : ℕ → ℂ) : nonlinearCoherentNorm f 0 = 1 := by
  rw [nonlinearCoherentNorm, tsum_eq_single 0]
  · simp
  · intro n hn
    have h2n : 2 * n ≠ 0 := by omega
    simp [zero_pow h2n]

/-- Whenever the normalization series is summable, $\mathcal{N}_f(r) \ge 1$. -/
theorem one_le_nonlinearCoherentNorm {f : ℕ → ℂ} {r : ℝ}
    (hsum : Summable (fun n : ℕ ↦
      r ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    1 ≤ nonlinearCoherentNorm f r := by
  rw [nonlinearCoherentNorm]
  have h0 : (1 : ℝ) =
      r ^ (2 * 0) / (((0 : ℕ).factorial : ℝ) * ‖deformedFactorial f 0‖ ^ 2) := by simp
  rw [h0]
  refine Summable.le_tsum hsum 0 fun n _ ↦ ?_
  have hpow : 0 ≤ r ^ (2 * n) := by
    rw [pow_mul]
    positivity
  positivity

/-- Whenever the normalization series is summable, $\mathcal{N}_f(r) > 0$. -/
theorem nonlinearCoherentNorm_pos {f : ℕ → ℂ} {r : ℝ}
    (hsum : Summable (fun n : ℕ ↦
      r ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    0 < nonlinearCoherentNorm f r :=
  lt_of_lt_of_le zero_lt_one (one_le_nonlinearCoherentNorm hsum)

private lemma norm_sq_nonlinearCoherent_coord (f : ℕ → ℂ) (z : ℂ) (n : ℕ)
    (hN : 0 ≤ nonlinearCoherentNorm f ‖z‖) :
    ‖((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
        (z ^ n / ((Real.sqrt n.factorial : ℂ) * deformedFactorial f n))‖ ^ 2 =
      (nonlinearCoherentNorm f ‖z‖)⁻¹ *
        (‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by
  simp only [norm_mul, norm_inv, Complex.norm_real, norm_div, norm_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow, Real.sq_sqrt hN,
    Real.sq_sqrt (Nat.cast_nonneg _), pow_mul']

lemma memℓp_nonlinearCoherentState {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    Memℓp (fun n : ℕ ↦
      ((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
        (z ^ n / ((Real.sqrt n.factorial : ℂ) * deformedFactorial f n))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hN := (nonlinearCoherentNorm_pos hsum).le
  convert hsum.mul_left (nonlinearCoherentNorm f ‖z‖)⁻¹ using 1
  ext n
  simpa using norm_sq_nonlinearCoherent_coord f z n hN

/-- The Barut--Girardello nonlinear $f$-coherent state
$|z; f\rangle = \mathcal{N}_f(|z|)^{-1/2} \sum_{n=0}^\infty \frac{z^n}{\sqrt{n!}\,f(n)!}|n\rangle$,
taking value `0` outside the convergence domain of $\mathcal{N}_f(|z|)$. -/
def nonlinearCoherentState (f : ℕ → ℂ) (z : ℂ) : BosonicFockSpace := by
  classical
  exact if hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) then
    ⟨fun n ↦ ((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
      (z ^ n / ((Real.sqrt n.factorial : ℂ) * deformedFactorial f n)),
      memℓp_nonlinearCoherentState hsum⟩
  else 0

/-- Unfolding characterization of `nonlinearCoherentState`. -/
theorem nonlinearCoherentState_def (f : ℕ → ℂ) (z : ℂ) :
    nonlinearCoherentState f z = by
      classical
      exact if hsum : Summable (fun n : ℕ ↦
          ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) then
        ⟨fun n ↦ ((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
          (z ^ n / ((Real.sqrt n.factorial : ℂ) * deformedFactorial f n)),
          memℓp_nonlinearCoherentState hsum⟩
      else 0 := by
  classical
  unfold nonlinearCoherentState
  rfl

/-- Coordinate formula for `nonlinearCoherentState` when the normalization series converges. -/
@[grind =]
theorem nonlinearCoherentState_apply {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) (n : ℕ) :
    nonlinearCoherentState f z n =
      ((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) *
        (z ^ n / ((Real.sqrt n.factorial : ℂ) * deformedFactorial f n)) := by
  classical
  rw [nonlinearCoherentState, dite_eq_left hsum]

/-- Every convergent nonlinear $f$-coherent state $|z; f\rangle$ is normalized to unit length. -/
theorem norm_nonlinearCoherentState {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    ‖nonlinearCoherentState f z‖ = 1 := by
  have hN : 0 < nonlinearCoherentNorm f ‖z‖ := nonlinearCoherentNorm_pos hsum
  have hsq : ‖nonlinearCoherentState f z‖ ^ (2 : ENNReal).toReal = 1 := by
    rw [lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, nonlinearCoherentState_apply hsum,
      norm_sq_nonlinearCoherent_coord f z _ hN.le, tsum_mul_left, ← nonlinearCoherentNorm_def]
    exact inv_mul_cancel₀ hN.ne'
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
  nlinarith [norm_nonneg (nonlinearCoherentState f z)]

/-- At $z = 0$, the nonlinear $f$-coherent state reduces to the vacuum ket $|0\rangle$. -/
@[simp, grind =]
theorem nonlinearCoherentState_zero (f : ℕ → ℂ) :
    nonlinearCoherentState f 0 = fockKet 0 := by
  have hsum : Summable (fun n : ℕ ↦
      ‖(0 : ℂ)‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    have h2n : 2 * n ≠ 0 := by omega
    simp [zero_pow h2n]
  ext n
  rw [nonlinearCoherentState_apply hsum, norm_zero, nonlinearCoherentNorm_zero]
  cases n with
  | zero => simp
  | succ m => simp

/-- Under $f(n) \ne 0$ ($n \ge 1$) and summability of $\mathcal{N}_f(|z|)$, $|z; f\rangle$ belongs
to the domain of $\hat{a}_f$ and satisfies the Barut--Girardello coordinate identity. -/
theorem nonlinearCoherentState_mem_fAnnihilationOp_domain {f : ℕ → ℂ} {z : ℂ}
    (hf : ∀ n, 1 ≤ n → f n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    nonlinearCoherentState f z ∈ (fAnnihilationOp f).domain := by
  rw [mem_fAnnihilationOp_domain_iff]
  have hcoord : (fun n : ℕ ↦
      (Real.sqrt (n + 1) : ℂ) * f (n + 1) * nonlinearCoherentState f z (n + 1)) =
      fun n : ℕ ↦ z * nonlinearCoherentState f z n := by
    ext n
    rw [nonlinearCoherentState_apply hsum, nonlinearCoherentState_apply hsum]
    have hfn : f (n + 1) ≠ 0 := hf (n + 1) (Nat.le_add_left 1 n)
    have hdfn : deformedFactorial f n ≠ 0 :=
      deformedFactorial_ne_zero fun k hk1 _ ↦ hf k hk1
    have hsqrt_ne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    have hfact_ne : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
    have hsqrt_succ : (Real.sqrt ((n + 1).factorial : ℝ) : ℂ) =
        (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul (by positivity), Complex.ofReal_mul]
    rw [hsqrt_succ, deformedFactorial_succ, pow_succ]
    field_simp
  rw [hcoord]
  exact (lp.memℓp (nonlinearCoherentState f z)).const_smul z

/-- Barut--Girardello eigenstate equation: $\hat{a}_f |z; f\rangle = z |z; f\rangle$. -/
theorem fAnnihilationOp_nonlinearCoherentState {f : ℕ → ℂ} {z : ℂ}
    (hf : ∀ n, 1 ≤ n → f n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    fAnnihilationOp f
        ⟨nonlinearCoherentState f z,
          nonlinearCoherentState_mem_fAnnihilationOp_domain hf hsum⟩ =
      z • nonlinearCoherentState f z := by
  ext n
  rw [fAnnihilationOp_apply_coe, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    nonlinearCoherentState_apply hsum, nonlinearCoherentState_apply hsum]
  have hfn : f (n + 1) ≠ 0 := hf (n + 1) (Nat.le_add_left 1 n)
  have hdfn : deformedFactorial f n ≠ 0 :=
    deformedFactorial_ne_zero fun k hk1 _ ↦ hf k hk1
  have hsqrt_ne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hfact_ne : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have hsqrt_succ : (Real.sqrt ((n + 1).factorial : ℝ) : ℂ) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  rw [hsqrt_succ, deformedFactorial_succ, pow_succ]
  field_simp

/-- Every nonlinear $f$-coherent state $|z; f\rangle$ belongs to the domain of $\hat{a}_f^k$ for
all $k \in \mathbb{N}$. -/
theorem nonlinearCoherentState_mem_pMapPow_fAnnihilationOp_domain {f : ℕ → ℂ} {z : ℂ}
    (hf : ∀ n, 1 ≤ n → f n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) (k : ℕ) :
    nonlinearCoherentState f z ∈ (pMapPow (fAnnihilationOp f) k).domain :=
  (pMapPow_eigenstate (nonlinearCoherentState_mem_fAnnihilationOp_domain hf hsum)
    (fAnnihilationOp_nonlinearCoherentState hf hsum) k).1

/-- Iterated Barut--Girardello eigenstate theorem:
$\hat{a}_f^k |z; f\rangle = z^k |z; f\rangle$ for every $k \in \mathbb{N}$. -/
theorem pMapPow_fAnnihilationOp_nonlinearCoherentState {f : ℕ → ℂ} {z : ℂ}
    (hf : ∀ n, 1 ≤ n → f n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) (k : ℕ) :
    pMapPow (fAnnihilationOp f) k
        ⟨nonlinearCoherentState f z,
          nonlinearCoherentState_mem_pMapPow_fAnnihilationOp_domain hf hsum k⟩ =
      (z ^ k) • nonlinearCoherentState f z :=
  (pMapPow_eigenstate (nonlinearCoherentState_mem_fAnnihilationOp_domain hf hsum)
    (fAnnihilationOp_nonlinearCoherentState hf hsum) k).2

/-- The dual deformation function $f^*(n) = f(n)^{-1}$ associated with $f$-oscillator duality. -/
def dualDeformation (f : ℕ → ℂ) (n : ℕ) : ℂ := (f n)⁻¹

/-- Unfolding identity for `dualDeformation`. -/
theorem dualDeformation_def (f : ℕ → ℂ) (n : ℕ) : dualDeformation f n = (f n)⁻¹ := rfl

/-- Pointwise evaluation of `dualDeformation`. -/
@[simp, grind =]
theorem dualDeformation_apply (f : ℕ → ℂ) (n : ℕ) : dualDeformation f n = (f n)⁻¹ := rfl

/-- Duality $f \mapsto 1 / f$ is an involution on deformation functions. -/
@[simp]
theorem dualDeformation_dualDeformation (f : ℕ → ℂ) :
    dualDeformation (dualDeformation f) = f := by
  ext n
  simp [dualDeformation]

/-- Action of the $n$-th power of the conjugate-dual creation operator on the vacuum ket:
$(\hat{a}_{1/\bar{f}}^\dagger)^n |0\rangle = \frac{\sqrt{n!}}{f(n)!}\,|n\rangle$. -/
theorem pMapPow_fCreationOp_inv_conj_fockKet_zero (f : ℕ → ℂ) (n : ℕ) :
    pMapPow (fCreationOp (fun m ↦ (starRingEnd ℂ (f m))⁻¹)) n
        ⟨fockKet 0, fockKet_mem_pMapPow_fCreationOp_domain _ n 0⟩ =
      ((Real.sqrt n.factorial : ℂ) / deformedFactorial f n) • fockKet n := by
  rw [pMapPow_fCreationOp_fockKet_zero]
  congr 1
  rw [deformedFactorial_inv, map_inv₀, deformedFactorial_conj,
    RingHomCompTriple.comp_apply, RingHom.id_apply, div_eq_mul_inv]

/-- For a real-valued deformation $f : \mathbb{N} \to \mathbb{R}$, iterating the dual creation
operator $\hat{a}_{1/f}^\dagger$ on $|0\rangle$ yields $\frac{\sqrt{n!}}{f(n)!}\,|n\rangle$. -/
theorem pMapPow_fCreationOp_dualDeformation_ofReal_fockKet_zero (f : ℕ → ℝ) (n : ℕ) :
    pMapPow (fCreationOp (dualDeformation (fun m ↦ (f m : ℂ)))) n
        ⟨fockKet 0, fockKet_mem_pMapPow_fCreationOp_domain _ n 0⟩ =
      ((Real.sqrt n.factorial : ℂ) / deformedFactorial (fun m ↦ (f m : ℂ)) n) • fockKet n := by
  have hfun : dualDeformation (fun m ↦ (f m : ℂ)) =
      fun m ↦ (starRingEnd ℂ (f m : ℂ))⁻¹ := by
    ext m
    simp [dualDeformation]
  rw [hfun]
  exact pMapPow_fCreationOp_inv_conj_fockKet_zero (fun m ↦ (f m : ℂ)) n

/-- Dual exponential creation-series expansion of $|z; f\rangle$ in `BosonicFockSpace`:
$|z; f\rangle = \mathcal{N}_f(|z|)^{-1/2} \sum_{n=0}^\infty \frac{z^n}{n!}\,
(\hat{a}_{1/\bar{f}}^\dagger)^n |0\rangle$. -/
theorem hasSum_nonlinearCoherentState_dualCreation {f : ℕ → ℂ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) / ((n.factorial : ℝ) * ‖deformedFactorial f n‖ ^ 2))) :
    HasSum (fun n : ℕ ↦
        ((Real.sqrt (nonlinearCoherentNorm f ‖z‖))⁻¹ : ℂ) •
          ((n.factorial : ℂ)⁻¹ •
            (z ^ n • pMapPow (fCreationOp (fun m ↦ (starRingEnd ℂ (f m))⁻¹)) n
              ⟨fockKet 0, fockKet_mem_pMapPow_fCreationOp_domain _ n 0⟩)))
      (nonlinearCoherentState f z) := by
  convert hasSum_fockKet (nonlinearCoherentState f z) using 1
  ext n
  rw [pMapPow_fCreationOp_inv_conj_fockKet_zero, nonlinearCoherentState_apply hsum,
    smul_smul, smul_smul, smul_smul]
  have hfact_ne : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have hsq : (n.factorial : ℂ) =
      (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hsq]
  field_simp

/-- Dual exponential creation-series expansion for real-valued deformation functions via
`dualDeformation`:
$|z; f\rangle = \mathcal{N}_f(|z|)^{-1/2} \sum_{n=0}^\infty \frac{z^n}{n!}\,
(\hat{a}_{1/f}^\dagger)^n |0\rangle$. -/
theorem hasSum_nonlinearCoherentState_dualDeformation_ofReal {f : ℕ → ℝ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦
      ‖z‖ ^ (2 * n) /
        ((n.factorial : ℝ) * ‖deformedFactorial (fun m ↦ (f m : ℂ)) n‖ ^ 2))) :
    HasSum (fun n : ℕ ↦
        ((Real.sqrt (nonlinearCoherentNorm (fun m ↦ (f m : ℂ)) ‖z‖))⁻¹ : ℂ) •
          ((n.factorial : ℂ)⁻¹ •
            (z ^ n • pMapPow (fCreationOp (dualDeformation (fun m ↦ (f m : ℂ)))) n
              ⟨fockKet 0, fockKet_mem_pMapPow_fCreationOp_domain _ n 0⟩)))
      (nonlinearCoherentState (fun m ↦ (f m : ℂ)) z) := by
  have hfun : dualDeformation (fun m ↦ (f m : ℂ)) =
      fun m ↦ (starRingEnd ℂ (f m : ℂ))⁻¹ := by
    ext m; simp [dualDeformation]
  rw [hfun]
  exact hasSum_nonlinearCoherentState_dualCreation hsum

/-! ### 2. Hypergeometric Coherent States -/

/-- The hypergeometric oscillator deformation function
$f(n) = \sqrt{\frac{\prod_j (\beta_j + n - 1)}{\prod_i (\alpha_i + n - 1)}}$ for $n \ge 1$ and
$f(0) = 1$. -/
def hypergeomDeformation {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else Real.sqrt ((∏ j, (β j + n - 1)) / (∏ i, (α i + n - 1)))

/-- Unfolding identity for `hypergeomDeformation`. -/
theorem hypergeomDeformation_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    hypergeomDeformation α β n =
      if n = 0 then 1 else Real.sqrt ((∏ j, (β j + n - 1)) / (∏ i, (α i + n - 1))) := rfl

/-- Base value $f(0) = 1$ of `hypergeomDeformation`. -/
@[simp, grind =]
theorem hypergeomDeformation_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    hypergeomDeformation α β 0 = 1 := rfl

/-- Value of `hypergeomDeformation` at $n + 1$:
$f(n + 1) = \sqrt{\frac{\prod_j (\beta_j + n)}{\prod_i (\alpha_i + n)}}$. -/
@[simp, grind =]
theorem hypergeomDeformation_succ {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    hypergeomDeformation α β (n + 1) =
      Real.sqrt ((∏ j, (β j + n)) / (∏ i, (α i + n))) := by
  simp only [hypergeomDeformation, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.cast_add, Nat.cast_one]
  congr 2
  · refine Finset.prod_congr rfl fun j _ ↦ by ring
  · refine Finset.prod_congr rfl fun i _ ↦ by ring

/-- For positive parameter tuples $\alpha, \beta$, `hypergeomDeformation α β n` is strictly
positive for every $n \in \mathbb{N}$. -/
theorem hypergeomDeformation_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (n : ℕ) :
    0 < hypergeomDeformation α β n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [hypergeomDeformation_succ]
    refine Real.sqrt_pos.mpr (div_pos ?_ ?_)
    · exact Finset.prod_pos fun j _ ↦ add_pos_of_pos_of_nonneg (hβ j) (Nat.cast_nonneg m)
    · exact Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg m)

/-- For positive parameter tuples $\alpha, \beta$, `hypergeomDeformation α β n` is nonzero. -/
theorem hypergeomDeformation_ne_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (n : ℕ) :
    hypergeomDeformation α β n ≠ 0 :=
  (hypergeomDeformation_pos hα hβ n).ne'

/-- The hypergeometric moment sequence
${}_p\rho_q(n) = n!\,\frac{\prod_{j=1}^q (\beta_j)_n}{\prod_{i=1}^p (\alpha_i)_n}$. -/
def hypergeomRho {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (∏ j, (ascPochhammer ℝ n).eval (β j)) /
    (∏ i, (ascPochhammer ℝ n).eval (α i))

/-- Unfolding identity for `hypergeomRho`. -/
theorem hypergeomRho_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    hypergeomRho α β n =
      (n.factorial : ℝ) * (∏ j, (ascPochhammer ℝ n).eval (β j)) /
        (∏ i, (ascPochhammer ℝ n).eval (α i)) := rfl

/-- Base value ${}_p\rho_q(0) = 1$. -/
@[simp, grind =]
theorem hypergeomRho_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    hypergeomRho α β 0 = 1 := by
  simp [hypergeomRho]

/-- Step recurrence for ${}_p\rho_q(n + 1)$. -/
@[grind =]
theorem hypergeomRho_succ {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    hypergeomRho α β (n + 1) =
      hypergeomRho α β n * ((n + 1 : ℝ) * (∏ j, (β j + n)) / (∏ i, (α i + n))) := by
  simp only [hypergeomRho, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ascPochhammer_succ_eval, Finset.prod_mul_distrib]
  ring

/-- Positivity ${}_p\rho_q(n) > 0$ for positive parameter tuples $\alpha, \beta$. -/
theorem hypergeomRho_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (n : ℕ) :
    0 < hypergeomRho α β n := by
  rw [hypergeomRho]
  refine div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_) ?_
  · exact Finset.prod_pos fun j _ ↦ ascPochhammer_pos n (β j) (hβ j)
  · exact Finset.prod_pos fun i _ ↦ ascPochhammer_pos n (α i) (hα i)

/-- Nonvanishing of ${}_p\rho_q(n)$ for positive parameter tuples $\alpha, \beta$. -/
theorem hypergeomRho_ne_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (n : ℕ) :
    hypergeomRho α β n ≠ 0 :=
  (hypergeomRho_pos hα hβ n).ne'

/-- Identity ${}_p\rho_q(n) = n!\,|f(n)!|^2$ linking `hypergeomRho` and `hypergeomDeformation`. -/
theorem hypergeomRho_eq_factorial_mul_deformedFactorial_sq {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (n : ℕ) :
    hypergeomRho α β n =
      (n.factorial : ℝ) *
        ‖deformedFactorial (fun m ↦ (hypergeomDeformation α β m : ℂ)) n‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hypergeomRho_succ, ih, deformedFactorial_succ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ (n + 1)).le, mul_pow,
      hypergeomDeformation_succ]
    have hnum : 0 ≤ ∏ j, (β j + n) :=
      Finset.prod_nonneg fun j _ ↦ add_nonneg (hβ j).le (Nat.cast_nonneg n)
    have hden : 0 ≤ ∏ i, (α i + n) :=
      Finset.prod_nonneg fun i _ ↦ add_nonneg (hα i).le (Nat.cast_nonneg n)
    rw [Real.sq_sqrt (div_nonneg hnum hden), Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Canonical specialization ${}_0\rho_0(n) = n!$. -/
@[simp]
theorem hypergeomRho_empty_empty (n : ℕ) :
    hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) n = n.factorial := by
  simp [hypergeomRho]

/-- Specialization ${}_1\rho_0(a; \cdot; n) = n! / (a)_n$. -/
@[simp]
theorem hypergeomRho_singleton_empty (a : ℝ) (n : ℕ) :
    hypergeomRho ![a] (![] : Fin 0 → ℝ) n = (n.factorial : ℝ) / (ascPochhammer ℝ n).eval a := by
  simp [hypergeomRho]

/-- Specialization ${}_0\rho_1(\cdot; b; n) = n!\,(b)_n$. -/
@[simp]
theorem hypergeomRho_empty_singleton (b : ℝ) (n : ℕ) :
    hypergeomRho (![] : Fin 0 → ℝ) ![b] n = (n.factorial : ℝ) * (ascPochhammer ℝ n).eval b := by
  simp [hypergeomRho]

/-- Specialization ${}_1\rho_1(a; b; n) = n!\,(b)_n / (a)_n$. -/
@[simp]
theorem hypergeomRho_singleton_singleton (a b : ℝ) (n : ℕ) :
    hypergeomRho ![a] ![b] n =
      (n.factorial : ℝ) * (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval a := by
  simp [hypergeomRho]

/-- The generalized hypergeometric series
${}_p F_q(\alpha, \beta; w) = \sum_{n=0}^\infty \frac{w^n}{{}_p\rho_q(n)}$ for $w \in \mathbb{C}$.
-/
def genHypergeomSeries {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ n / (hypergeomRho α β n : ℂ)

/-- Unfolding identity for `genHypergeomSeries`. -/
theorem genHypergeomSeries_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (w : ℂ) :
    genHypergeomSeries α β w = ∑' n : ℕ, w ^ n / (hypergeomRho α β n : ℂ) := rfl

/-- Value ${}_p F_q(\alpha, \beta; 0) = 1$ at the origin. -/
@[simp, grind =]
theorem genHypergeomSeries_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    genHypergeomSeries α β 0 = 1 := by
  rw [genHypergeomSeries, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Real-valued generalized hypergeometric series
${}_p F_q(\alpha, \beta; x) = \sum_{n=0}^\infty \frac{x^n}{{}_p\rho_q(n)}$ for $x \in \mathbb{R}$.
-/
def genHypergeomReal {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / hypergeomRho α β n

/-- Unfolding identity for `genHypergeomReal`. -/
theorem genHypergeomReal_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (x : ℝ) :
    genHypergeomReal α β x = ∑' n : ℕ, x ^ n / hypergeomRho α β n := rfl

/-- Value ${}_p F_q(\alpha, \beta; 0) = 1$ of the real series at $x = 0$. -/
@[simp, grind =]
theorem genHypergeomReal_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    genHypergeomReal α β 0 = 1 := by
  rw [genHypergeomReal, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Compatibility of `genHypergeomSeries` and `genHypergeomReal` on real arguments. -/
@[simp, grind =]
theorem genHypergeomSeries_ofReal {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (x : ℝ) :
    genHypergeomSeries α β (x : ℂ) = (genHypergeomReal α β x : ℂ) := by
  rw [genHypergeomSeries, genHypergeomReal, Complex.ofReal_tsum]
  congr 1 with n
  simp

/-- Complex conjugation symmetry
${}_p F_q(\alpha, \beta; \bar{w}) = \overline{{}_p F_q(\alpha, \beta; w)}$. -/
theorem genHypergeomSeries_conj {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (w : ℂ) :
    genHypergeomSeries α β (starRingEnd ℂ w) = starRingEnd ℂ (genHypergeomSeries α β w) := by
  rw [genHypergeomSeries, genHypergeomSeries]
  by_cases hsum : Summable (fun n : ℕ ↦ w ^ n / (hypergeomRho α β n : ℂ))
  · change _ = Complex.conjCLE (∑' n : ℕ, w ^ n / (hypergeomRho α β n : ℂ))
    rw [Complex.conjCLE.map_tsum]
    congr 1 with n
    change (starRingEnd ℂ w) ^ n / (hypergeomRho α β n : ℂ) =
      starRingEnd ℂ (w ^ n / (hypergeomRho α β n : ℂ))
    simp
  · have hsum_conj : ¬ Summable (fun n : ℕ ↦ (starRingEnd ℂ w) ^ n / (hypergeomRho α β n : ℂ)) := by
      intro hc
      apply hsum
      have hc' : Summable (fun n : ℕ ↦ Complex.conjCLE (w ^ n / (hypergeomRho α β n : ℂ))) := by
        convert hc using 1
        ext n
        change starRingEnd ℂ (w ^ n / (hypergeomRho α β n : ℂ)) =
          (starRingEnd ℂ w) ^ n / (hypergeomRho α β n : ℂ)
        simp
      exact Complex.conjCLE.summable.mp hc'
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum_conj, map_zero]

/-- For $x \ge 0$ and positive parameters $\alpha, \beta$, ${}_p F_q(\alpha, \beta; x) \ge 1$
whenever the series is summable. -/
theorem one_le_genHypergeomReal {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / hypergeomRho α β n)) :
    1 ≤ genHypergeomReal α β x := by
  rw [genHypergeomReal]
  have h0 : (1 : ℝ) = x ^ (0 : ℕ) / hypergeomRho α β 0 := by simp
  rw [h0]
  exact Summable.le_tsum hsum 0 fun n _ ↦ div_nonneg (pow_nonneg hx n) (hypergeomRho_pos hα hβ n).le

/-- Strict positivity ${}_p F_q(\alpha, \beta; x) > 0$ for $x \ge 0$ and positive parameters when
summable. -/
theorem genHypergeomReal_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / hypergeomRho α β n)) :
    0 < genHypergeomReal α β x :=
  lt_of_lt_of_le zero_lt_one (one_le_genHypergeomReal hx hα hβ hsum)

private lemma regularizedHGFunCoeff_ofFn_eq {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hβ : ∀ j, 0 < β j) (n : ℕ) :
    (∏ j : Fin q, Complex.Gamma (β j)) *
        Complex.regularizedHGFunCoeff (Finset.univ.val.map fun i ↦ (α i : ℂ))
          (Finset.univ.val.map fun j ↦ (β j : ℂ)) n =
      ((hypergeomRho α β n : ℝ) : ℂ)⁻¹ := by
  rw [Complex.regularizedHGFunCoeff, Multiset.map_map, Multiset.map_map]
  have hprod_fin : ∀ {k : ℕ} (g : Fin k → ℂ), (Finset.univ.val.map g).prod = ∏ i : Fin k, g i :=
    fun _ ↦ rfl
  rw [hprod_fin, hprod_fin]
  have hcast :
      ∀ (r : ℝ), (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
    intro r
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
      push_cast
      ring
  simp_rw [Function.comp_def]
  have hnum_cast :
      (∏ i : Fin p, Polynomial.eval (α i : ℂ) (ascPochhammer ℂ n)) =
        ∏ i : Fin p, ((Polynomial.eval (α i) (ascPochhammer ℝ n) : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun i _ ↦ hcast (α i)
  have hβ_not_neg : ∀ (j : Fin q) (k : ℕ), (β j : ℂ) ≠ -(k : ℂ) := by
    intro j k h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [hβ j, Nat.cast_nonneg (α := ℝ) k]
  have hgamma_ne : ∀ j : Fin q, Complex.Gamma (β j) ≠ 0 :=
    fun j ↦ Complex.Gamma_ne_zero_of_re_pos (by simpa using hβ j)
  have hpoch_ne : ∀ j : Fin q, (((ascPochhammer ℝ n).eval (β j) : ℝ) : ℂ) ≠ 0 :=
    fun j ↦ Complex.ofReal_ne_zero.mpr (ascPochhammer_pos n (β j) (hβ j)).ne'
  have hgamma_prod :
      ∏ j : Fin q, Complex.Gamma ((β j : ℂ) + n) =
        (∏ j : Fin q, Complex.Gamma (β j)) *
          ∏ j : Fin q, (((ascPochhammer ℝ n).eval (β j) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiv := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (β j : ℂ) (hβ_not_neg j)
    rw [hcast (β j), div_eq_iff (hgamma_ne j)] at hdiv
    rw [hdiv, mul_comm]
  have hG_ne : (∏ j : Fin q, Complex.Gamma (β j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hgamma_ne j
  have hB_ne : (∏ j : Fin q, (((ascPochhammer ℝ n).eval (β j) : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpoch_ne j
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hnum_cast, hgamma_prod, hypergeomRho, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_prod, Complex.ofReal_prod]
  field_simp

/-- Bridge identity expressing `genHypergeomSeries` in terms of `Complex.regularizedHGFun`:
${}_p F_q(\alpha, \beta; w) = \left(\prod_{j=1}^q \Gamma(\beta_j)\right)
{}_p\tilde{F}_q(\alpha, \beta; w)$. -/
theorem genHypergeomSeries_eq_prod_gamma_mul_regularizedHGFun {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hβ : ∀ j, 0 < β j) (w : ℂ) :
    genHypergeomSeries α β w =
      (∏ j : Fin q, Complex.Gamma (β j)) *
        Complex.regularizedHGFun
          (Finset.univ.val.map fun i ↦ (α i : ℂ))
          (Finset.univ.val.map fun j ↦ (β j : ℂ)) w := by
  rw [genHypergeomSeries, Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.sum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← mul_assoc,
    regularizedHGFunCoeff_ofFn_eq hβ n, div_eq_mul_inv, mul_comm (w ^ n)]

/-- Absolute convergence of ${}_p F_q(\alpha, \beta; w)$ whenever $p < q + 1$ or
($p = q + 1$ and $|w| < 1$). -/
theorem summable_norm_div_hypergeomRho {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {w : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hw : p < q + 1 ∨ (p = q + 1 ∧ ‖w‖ < 1)) :
    Summable (fun n : ℕ ↦ ‖w ^ n / (hypergeomRho α β n : ℂ)‖) := by
  let a : Multiset ℂ := Finset.univ.val.map fun i ↦ (α i : ℂ)
  let b : Multiset ℂ := Finset.univ.val.map fun j ↦ (β j : ℂ)
  have ha_card : a.card = p := by simp [a]
  have hb_card : b.card = q := by simp [b]
  have hrad : w ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries a b).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    rcases hw with hpq | ⟨hpq, hnorm⟩
    · have hcard : a.card ≤ b.card := by rw [ha_card, hb_card]; omega
      rw [Complex.radius_regularizedHGFunSeries_eq_top hcard]
      exact eNorm_lt_top
    · have hcard : a.card = b.card + 1 := by rw [ha_card, hb_card, hpq]
      have ha_ne : ∀ u ∈ a, ∀ k : ℕ, u ≠ -(k : ℂ) := by
        intro u hu k heq
        simp only [a, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨i, rfl⟩
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [hα i, Nat.cast_nonneg (α := ℝ) k]
      rw [Complex.radius_regularizedHGFunSeries_eq_one hcard ha_ne, ← ofReal_norm,
        ENNReal.ofReal_lt_one]
      exact hnorm
  have hsum_reg := (Complex.regularizedHGFunSeries a b).summable_norm_apply hrad
  have hterm : ∀ n : ℕ,
      w ^ n / (hypergeomRho α β n : ℂ) =
        (∏ j : Fin q, Complex.Gamma (β j)) *
          ((Complex.regularizedHGFunSeries a b n) fun _ ↦ w) := by
    intro n
    rw [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← mul_assoc, regularizedHGFunCoeff_ofFn_eq hβ n, div_eq_mul_inv, mul_comm (w ^ n)]
  convert hsum_reg.mul_left ‖∏ j : Fin q, Complex.Gamma (β j)‖ using 1
  ext n
  rw [hterm n, norm_mul]

/-- Real-norm series convergence $\sum_{n=0}^\infty |w|^n / {}_p\rho_q(n) < \infty$ on the
convergence domain. -/
theorem summable_norm_pow_div_hypergeomRho {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {w : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hw : p < q + 1 ∨ (p = q + 1 ∧ ‖w‖ < 1)) :
    Summable (fun n : ℕ ↦ ‖w‖ ^ n / hypergeomRho α β n) := by
  convert summable_norm_div_hypergeomRho hα hβ hw using 1
  ext n
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hypergeomRho_pos hα hβ n).le]

private lemma ascPochhammer_eval_eq_prod_range (s : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval s = ∏ m ∈ Finset.range n, (s + m) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma tendsto_rpow_mul_factorial_div_ascPochhammer {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * (n.factorial : ℝ) / (ascPochhammer ℝ n).eval s)
      atTop (𝓝 (Real.Gamma s)) := by
  have hratio : Tendsto (fun n : ℕ ↦ (s + (n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ s / (n : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_div_atTop_nhds_zero_nat s).add_const 1
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  have hprod := (Real.GammaSeq_tendsto_Gamma s).mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpoch_ne : (ascPochhammer ℝ n).eval s ≠ 0 := (ascPochhammer_pos n s hs).ne'
  have hsn_ne : s + (n : ℝ) ≠ 0 := (add_pos hs hn_pos).ne'
  rw [Real.GammaSeq, Finset.prod_range_succ, ← ascPochhammer_eval_eq_prod_range]
  have hrpow : (n : ℝ) ^ s = (n : ℝ) ^ (s - 1) * (n : ℝ) := by
    rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
  rw [hrpow]
  field_simp

/-- Boundary convergence at $|w| = 1$ for $p = q + 1$: when $\sum_i \alpha_i - \sum_j \beta_j < 0$,
the series $\sum_{n=0}^\infty \frac{1}{{}_p\rho_q(n)}$ converges absolutely. -/
theorem summable_div_hypergeomRho_at_one_of_sum_lt {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hpq : p = q + 1)
    (hη : ∑ i, α i - ∑ j, β j < 0) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / hypergeomRho α β n) := by
  let A : ℕ → ℝ := fun n ↦
    ∏ i : Fin p, ((ascPochhammer ℝ n).eval (α i) / ((n : ℝ) ^ (α i - 1) * (n.factorial : ℝ)))
  let B : ℕ → ℝ := fun n ↦
    ∏ j : Fin q, ((n : ℝ) ^ (β j - 1) * (n.factorial : ℝ) / (ascPochhammer ℝ n).eval (β j))
  let L : ℝ := (∏ i : Fin p, (Real.Gamma (α i))⁻¹) * (∏ j : Fin q, Real.Gamma (β j))
  have hA : Tendsto A atTop (𝓝 (∏ i : Fin p, (Real.Gamma (α i))⁻¹)) := by
    refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
    have hi := (tendsto_rpow_mul_factorial_div_ascPochhammer (hα i)).inv₀
      (Real.Gamma_pos_of_pos (hα i)).ne'
    simpa only [inv_div] using hi
  have hB : Tendsto B atTop (𝓝 (∏ j : Fin q, Real.Gamma (β j))) :=
    tendsto_finsetProd Finset.univ fun j _ ↦ tendsto_rpow_mul_factorial_div_ascPochhammer (hβ j)
  have hAB : Tendsto (fun n ↦ A n * B n) atTop (𝓝 L) := hA.mul hB
  have hev_bound : ∀ᶠ n : ℕ in atTop, A n * B n ≤ L + 1 :=
    hAB.eventually (ge_mem_nhds (by linarith))
  have hpseries : Summable (fun n : ℕ ↦ (L + 1) * (n : ℝ) ^ ((∑ i, α i - ∑ j, β j) - 1)) := by
    refine (Real.summable_nat_rpow.mpr ?_).mul_left (L + 1)
    linarith
  refine Summable.of_norm_bounded_eventually_nat hpseries ?_
  filter_upwards [hev_bound, eventually_ne_atTop 0] with n hle hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hrho_pos : 0 < hypergeomRho α β n := hypergeomRho_pos hα hβ n
  rw [Real.norm_of_nonneg (div_nonneg zero_le_one hrho_pos.le)]
  have hident : 1 / hypergeomRho α β n =
      (A n * B n) * (n : ℝ) ^ ((∑ i, α i - ∑ j, β j) - 1) := by
    dsimp only [A, B, hypergeomRho]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_fin,
      Finset.card_fin]
    have hrpow_α : ∏ x : Fin p, (n : ℝ) ^ (α x - 1) = (n : ℝ) ^ ((∑ i, α i) - p) := by
      rw [← Real.rpow_sum_of_pos hn_pos]
      simp [Finset.sum_sub_distrib]
    have hrpow_β : ∏ x : Fin q, (n : ℝ) ^ (β x - 1) = (n : ℝ) ^ ((∑ j, β j) - q) := by
      rw [← Real.rpow_sum_of_pos hn_pos]
      simp [Finset.sum_sub_distrib]
    rw [hrpow_α, hrpow_β]
    have hfact_p : (n.factorial : ℝ) ^ p = (n.factorial : ℝ) ^ q * (n.factorial : ℝ) := by
      rw [hpq, pow_succ]
    have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfact_q_ne : (n.factorial : ℝ) ^ q ≠ 0 := pow_ne_zero q hfact_ne
    have hpoch_α_ne : (∏ i, (ascPochhammer ℝ n).eval (α i)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ ascPochhammer_pos n (α i) (hα i)).ne'
    have hpoch_β_ne : (∏ j, (ascPochhammer ℝ n).eval (β j)) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ ascPochhammer_pos n (β j) (hβ j)).ne'
    have hrpow_α_ne : (n : ℝ) ^ ((∑ i, α i) - p) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hrpow_cancel :
        (n : ℝ) ^ ((∑ j, β j) - q) / (n : ℝ) ^ ((∑ i, α i) - p) *
            (n : ℝ) ^ ((∑ i, α i - ∑ j, β j) - 1) = 1 := by
      rw [← Real.rpow_sub hn_pos, ← Real.rpow_add hn_pos]
      have hexp : (∑ j, β j) - (q : ℝ) - ((∑ i, α i) - (p : ℝ)) +
          ((∑ i, α i - ∑ j, β j) - 1) = 0 := by
        have hpq_real : (p : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hpq
        rw [hpq_real]
        ring
      rw [hexp, Real.rpow_zero]
    rw [hfact_p]
    calc
      1 / ((n.factorial : ℝ) * (∏ j, (ascPochhammer ℝ n).eval (β j)) /
            ∏ i, (ascPochhammer ℝ n).eval (α i)) =
          (∏ i, (ascPochhammer ℝ n).eval (α i)) /
            ((n.factorial : ℝ) * ∏ j, (ascPochhammer ℝ n).eval (β j)) := by
        field_simp
      _ = ((∏ i, (ascPochhammer ℝ n).eval (α i)) /
            ((n.factorial : ℝ) * ∏ j, (ascPochhammer ℝ n).eval (β j))) *
          (((n : ℝ) ^ ((∑ j, β j) - q) / (n : ℝ) ^ ((∑ i, α i) - p) *
            (n : ℝ) ^ ((∑ i, α i - ∑ j, β j) - 1)) *
            ((n.factorial : ℝ) ^ q / (n.factorial : ℝ) ^ q)) := by
        rw [hrpow_cancel, div_self hfact_q_ne, one_mul, mul_one]
      _ = _ := by field_simp
  rw [hident]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hn_pos _).le

private lemma inv_two_mul_succ_le_pochhammer_half_div_factorial (n : ℕ) :
    1 / (2 * ((n : ℝ) + 1)) ≤ (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hstep :
        1 / (2 * ((n : ℝ) + 1 + 1)) ≤
          (1 / (2 * ((n : ℝ) + 1))) * ((1 / 2 + (n : ℝ)) / ((n : ℝ) + 1)) := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hrew : ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) /
        (((n : ℝ) + 1) * (n.factorial : ℝ)) =
        ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) *
          ((1 / 2 + (n : ℝ)) / ((n : ℝ) + 1)) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    rw [hrew]
    exact hstep.trans (mul_le_mul_of_nonneg_right ih (by positivity))

/-- Counterexample on the unit circle for $p = 1, q = 0, \alpha = (1/2)$ at $z = -1 \ne 1$:
although $0 \le \eta = 1/2 < 1$ and $z \ne 1$, the normalization series at $|z|^2 = 1$ diverges. -/
theorem not_summable_hypergeomNorm_half_at_neg_one :
    ¬ Summable (fun n : ℕ ↦ (‖(-1 : ℂ)‖ ^ 2) ^ n / hypergeomRho ![(1 / 2 : ℝ)] ![] n) := by
  intro hsum
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    rw [norm_neg, norm_one, one_pow, one_pow, hypergeomRho_singleton_empty, one_div_div]
    exact inv_two_mul_succ_le_pochhammer_half_div_factorial n
  have h2 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    convert h1.mul_left 2 using 1
    ext n; field_simp
  have h3 : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    exact (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using h2)
  exact Real.not_summable_one_div_natCast h3

/-- The generalized hypergeometric coherent state $|z; \alpha, \beta\rangle$ defined as the
nonlinear $f$-coherent state associated with `hypergeomDeformation α β`. -/
def hypergeomCoherentState {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (z : ℂ) :
    BosonicFockSpace :=
  nonlinearCoherentState (fun n ↦ (hypergeomDeformation α β n : ℂ)) z

/-- Unfolding identity for `hypergeomCoherentState`. -/
theorem hypergeomCoherentState_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (z : ℂ) :
    hypergeomCoherentState α β z =
      nonlinearCoherentState (fun n ↦ (hypergeomDeformation α β n : ℂ)) z := rfl

private lemma summable_nonlinear_iff_hypergeom {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (z : ℂ) :
    (fun n : ℕ ↦ ‖z‖ ^ (2 * n) /
        ((n.factorial : ℝ) *
          ‖deformedFactorial (fun m ↦ (hypergeomDeformation α β m : ℂ)) n‖ ^ 2)) =
      fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n := by
  ext n
  rw [pow_mul, hypergeomRho_eq_factorial_mul_deformedFactorial_sq hα hβ n]

private lemma nonlinearCoherentNorm_eq_genHypergeomReal {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (z : ℂ) :
    nonlinearCoherentNorm (fun m ↦ (hypergeomDeformation α β m : ℂ)) ‖z‖ =
      genHypergeomReal α β (‖z‖ ^ 2) := by
  rw [nonlinearCoherentNorm_def, genHypergeomReal_def, summable_nonlinear_iff_hypergeom hα hβ z]

private lemma sqrt_hypergeomRho_eq_mul_deformedFactorial {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (n : ℕ) :
    (Real.sqrt (hypergeomRho α β n) : ℂ) =
      (Real.sqrt n.factorial : ℂ) *
        deformedFactorial (fun m ↦ (hypergeomDeformation α β m : ℂ)) n := by
  have hprod_nonneg : 0 ≤ ∏ m ∈ Finset.Icc 1 n, hypergeomDeformation α β m :=
    Finset.prod_nonneg fun m _ ↦ (hypergeomDeformation_pos hα hβ m).le
  have hdf : deformedFactorial (fun m ↦ (hypergeomDeformation α β m : ℂ)) n =
      ((∏ m ∈ Finset.Icc 1 n, hypergeomDeformation α β m : ℝ) : ℂ) := by
    rw [deformedFactorial_def]
    simp
  rw [hypergeomRho_eq_factorial_mul_deformedFactorial_sq hα hβ n, hdf, Complex.norm_real,
    Real.norm_of_nonneg hprod_nonneg, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hprod_nonneg, Complex.ofReal_mul]

/-- Explicit coordinate formula for $|z; \alpha, \beta\rangle$ whenever the normalization series
converges:
$\langle n | z; \alpha, \beta\rangle = {}_p F_q(\alpha, \beta; |z|^2)^{-1/2}
\frac{z^n}{\sqrt{{}_p\rho_q(n)}}$. -/
@[grind =]
theorem hypergeomCoherentState_apply {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) (n : ℕ) :
    hypergeomCoherentState α β z n =
      ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) *
        (z ^ n / (Real.sqrt (hypergeomRho α β n) : ℂ)) := by
  have hsum' : Summable (fun m : ℕ ↦ ‖z‖ ^ (2 * m) /
      ((m.factorial : ℝ) *
        ‖deformedFactorial (fun k ↦ (hypergeomDeformation α β k : ℂ)) m‖ ^ 2)) := by
    rwa [summable_nonlinear_iff_hypergeom hα hβ z]
  rw [hypergeomCoherentState, nonlinearCoherentState_apply hsum',
    nonlinearCoherentNorm_eq_genHypergeomReal hα hβ z,
    sqrt_hypergeomRho_eq_mul_deformedFactorial hα hβ n]

/-- Convenience coordinate formula for $|z; \alpha, \beta\rangle$ on the open convergence domain
$p < q + 1 \lor (p = q + 1 \land |z| < 1)$. -/
theorem hypergeomCoherentState_apply_of_mem {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hz : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) (n : ℕ) :
    hypergeomCoherentState α β z n =
      ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) *
        (z ^ n / (Real.sqrt (hypergeomRho α β n) : ℂ)) := by
  have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ < 1) := by
    rcases hz with h | ⟨hpq, hlt⟩
    · exact Or.inl h
    · refine Or.inr ⟨hpq, ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq_lt_one_iff₀ (norm_nonneg z)]
      exact hlt
  have hsum := summable_norm_pow_div_hypergeomRho hα hβ hw
  simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hsum
  exact hypergeomCoherentState_apply hα hβ hsum n

/-- Every convergent hypergeometric coherent state $|z; \alpha, \beta\rangle$ has unit norm. -/
theorem norm_hypergeomCoherentState {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    ‖hypergeomCoherentState α β z‖ = 1 := by
  have hsum' : Summable (fun m : ℕ ↦ ‖z‖ ^ (2 * m) /
      ((m.factorial : ℝ) *
        ‖deformedFactorial (fun k ↦ (hypergeomDeformation α β k : ℂ)) m‖ ^ 2)) := by
    rwa [summable_nonlinear_iff_hypergeom hα hβ z]
  exact norm_nonlinearCoherentState hsum'

/-- At $z = 0$, the hypergeometric coherent state $|0; \alpha, \beta\rangle$ equals $|0\rangle$. -/
@[simp, grind =]
theorem hypergeomCoherentState_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    hypergeomCoherentState α β 0 = fockKet 0 :=
  nonlinearCoherentState_zero _

/-- Membership of $|z; \alpha, \beta\rangle$ in the domain of the hypergeometric annihilation
operator $\hat{a}_f$. -/
theorem hypergeomCoherentState_mem_fAnnihilationOp_domain {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    hypergeomCoherentState α β z ∈
      (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))).domain := by
  have hsum' : Summable (fun m : ℕ ↦ ‖z‖ ^ (2 * m) /
      ((m.factorial : ℝ) *
        ‖deformedFactorial (fun k ↦ (hypergeomDeformation α β k : ℂ)) m‖ ^ 2)) := by
    rwa [summable_nonlinear_iff_hypergeom hα hβ z]
  exact nonlinearCoherentState_mem_fAnnihilationOp_domain
    (fun n _ ↦ Complex.ofReal_ne_zero.mpr (hypergeomDeformation_ne_zero hα hβ n)) hsum'

/-- Barut--Girardello eigenstate equation $\hat{a}_f |z; \alpha, \beta\rangle =
z |z; \alpha, \beta\rangle$ for hypergeometric coherent states. -/
theorem fAnnihilationOp_hypergeomCoherentState {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))
        ⟨hypergeomCoherentState α β z,
          hypergeomCoherentState_mem_fAnnihilationOp_domain hα hβ hsum⟩ =
      z • hypergeomCoherentState α β z := by
  have hsum' : Summable (fun m : ℕ ↦ ‖z‖ ^ (2 * m) /
      ((m.factorial : ℝ) *
        ‖deformedFactorial (fun k ↦ (hypergeomDeformation α β k : ℂ)) m‖ ^ 2)) := by
    rwa [summable_nonlinear_iff_hypergeom hα hβ z]
  exact fAnnihilationOp_nonlinearCoherentState
    (fun n _ ↦ Complex.ofReal_ne_zero.mpr (hypergeomDeformation_ne_zero hα hβ n)) hsum'

/-- Membership of $|z; \alpha, \beta\rangle$ in the domain of $\hat{a}_f^k$ for all $k$. -/
theorem hypergeomCoherentState_mem_pMapPow_fAnnihilationOp_domain {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) (k : ℕ) :
    hypergeomCoherentState α β z ∈
      (pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k).domain := by
  have hsum' : Summable (fun m : ℕ ↦ ‖z‖ ^ (2 * m) /
      ((m.factorial : ℝ) *
        ‖deformedFactorial (fun k ↦ (hypergeomDeformation α β k : ℂ)) m‖ ^ 2)) := by
    rwa [summable_nonlinear_iff_hypergeom hα hβ z]
  exact nonlinearCoherentState_mem_pMapPow_fAnnihilationOp_domain
    (fun n _ ↦ Complex.ofReal_ne_zero.mpr (hypergeomDeformation_ne_zero hα hβ n)) hsum' k

/-- Iterated eigenstate equation $\hat{a}_f^k |z; \alpha, \beta\rangle =
z^k |z; \alpha, \beta\rangle$ for hypergeometric coherent states. -/
theorem pMapPow_fAnnihilationOp_hypergeomCoherentState {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) (k : ℕ) :
    pMapPow (fAnnihilationOp (fun n ↦ (hypergeomDeformation α β n : ℂ))) k
        ⟨hypergeomCoherentState α β z,
          hypergeomCoherentState_mem_pMapPow_fAnnihilationOp_domain hα hβ hsum k⟩ =
      (z ^ k) • hypergeomCoherentState α β z := by
  have hsum' : Summable (fun m : ℕ ↦ ‖z‖ ^ (2 * m) /
      ((m.factorial : ℝ) *
        ‖deformedFactorial (fun k ↦ (hypergeomDeformation α β k : ℂ)) m‖ ^ 2)) := by
    rwa [summable_nonlinear_iff_hypergeom hα hβ z]
  exact pMapPow_fAnnihilationOp_nonlinearCoherentState
    (fun n _ ↦ Complex.ofReal_ne_zero.mpr (hypergeomDeformation_ne_zero hα hβ n)) hsum' k

/-- Inner-product overlap formula for two hypergeometric coherent states:
$\langle z; \alpha, \beta | z'; \alpha, \beta\rangle =
\frac{{}_p F_q(\alpha, \beta; \bar{z} z')}{\sqrt{{}_p F_q(\alpha, \beta; |z|^2)\,
{}_p F_q(\alpha, \beta; |z'|^2)}}$. -/
theorem inner_hypergeomCoherentState {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {z z' : ℂ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hz : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n))
    (hz' : Summable (fun n : ℕ ↦ (‖z'‖ ^ 2) ^ n / hypergeomRho α β n)) :
    ⟪hypergeomCoherentState α β z, hypergeomCoherentState α β z'⟫_ℂ =
      genHypergeomSeries α β (starRingEnd ℂ z * z') /
        (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) * genHypergeomReal α β (‖z'‖ ^ 2)) : ℂ) := by
  rw [lp.inner_eq_tsum]
  have hFz : 0 ≤ genHypergeomReal α β (‖z‖ ^ 2) :=
    (genHypergeomReal_pos (sq_nonneg _) hα hβ hz).le
  have hsqrt_mul :
      ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) * genHypergeomReal α β (‖z'‖ ^ 2)))⁻¹ : ℂ) =
        ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) *
          ((Real.sqrt (genHypergeomReal α β (‖z'‖ ^ 2)))⁻¹ : ℂ) := by
    rw [Real.sqrt_mul hFz, Complex.ofReal_mul, mul_inv]
  have hterm : ∀ n : ℕ,
      ⟪hypergeomCoherentState α β z n, hypergeomCoherentState α β z' n⟫_ℂ =
        ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) * genHypergeomReal α β (‖z'‖ ^ 2)))⁻¹ : ℂ) *
          ((starRingEnd ℂ z * z') ^ n / (hypergeomRho α β n : ℂ)) := by
    intro n
    rw [hypergeomCoherentState_apply hα hβ hz n, hypergeomCoherentState_apply hα hβ hz' n,
      RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal, map_div₀, map_pow,
      Complex.conj_ofReal, hsqrt_mul, mul_pow]
    have hrho : (Real.sqrt (hypergeomRho α β n) : ℂ) * (Real.sqrt (hypergeomRho α β n) : ℂ) =
        (hypergeomRho α β n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hypergeomRho_pos hα hβ n).le]
    calc
      ((Real.sqrt (genHypergeomReal α β (‖z'‖ ^ 2)))⁻¹ : ℂ) *
          (z' ^ n / (Real.sqrt (hypergeomRho α β n) : ℂ)) *
          (((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) *
            ((starRingEnd ℂ z) ^ n / (Real.sqrt (hypergeomRho α β n) : ℂ))) =
        (((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)))⁻¹ : ℂ) *
          ((Real.sqrt (genHypergeomReal α β (‖z'‖ ^ 2)))⁻¹ : ℂ)) *
          (((starRingEnd ℂ z) ^ n * z' ^ n) /
            ((Real.sqrt (hypergeomRho α β n) : ℂ) * (Real.sqrt (hypergeomRho α β n) : ℂ))) := by
        ring
      _ = _ := by rw [hrho]
  simp_rw [hterm, tsum_mul_left, ← genHypergeomSeries_def, inv_mul_eq_div]

private lemma continuousAt_genHypergeomSeries_of_mem {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hβ : ∀ j, 0 < β j) {w : ℂ} (hw : p < q + 1 ∨ (p = q + 1 ∧ ‖w‖ < 1)) :
    ContinuousAt (genHypergeomSeries α β) w := by
  have hfun : genHypergeomSeries α β = fun z ↦
      (∏ j : Fin q, Complex.Gamma (β j)) *
        Complex.regularizedHGFun
          (Finset.univ.val.map fun i ↦ (α i : ℂ))
          (Finset.univ.val.map fun j ↦ (β j : ℂ)) z :=
    funext (genHypergeomSeries_eq_prod_gamma_mul_regularizedHGFun hβ)
  rw [hfun]
  refine continuousAt_const.mul ?_
  rcases hw with hpq | ⟨hpq, hlt⟩
  · refine (Complex.analyticAt_regularizedHGFun_of_card_le ?_ w).continuousAt
    simp; omega
  · refine (Complex.analyticAt_regularizedHGFun_of_card_eq_add_one ?_ hlt).continuousAt
    simp [hpq]

/-- Continuity of the coherent-state map $z \mapsto |z; \alpha, \beta\rangle$ in the Hilbert-space
norm of `BosonicFockSpace` on $\{z \in \mathbb{C} \mid p < q + 1 \lor (p = q + 1 \land |z| < 1)\}$.
-/
theorem continuousOn_hypergeomCoherentState {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    ContinuousOn (hypergeomCoherentState α β)
      {z : ℂ | p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)} := by
  set S : Set ℂ := {z : ℂ | p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)}
  have hopen : IsOpen S := by
    by_cases hp1 : p < q + 1
    · have hS : S = Set.univ := Set.ext fun z ↦ by simp [S, hp1]
      rw [hS]; exact isOpen_univ
    · by_cases hp2 : p = q + 1
      · have hS : S = Metric.ball 0 1 := Set.ext fun z ↦ by simp [S, hp2]
        rw [hS]; exact Metric.isOpen_ball
      · have hS : S = ∅ := Set.ext fun z ↦ by simp [S, hp1, hp2]
        rw [hS]; exact isOpen_empty
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff']
  have hsq_mem : ∀ {z : ℂ}, z ∈ S → ((‖z‖ ^ 2 : ℝ) : ℂ) ∈ S := by
    intro z hz
    rcases hz with h | ⟨hpq, hlt⟩
    · exact Or.inl h
    · refine Or.inr ⟨hpq, ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq_lt_one_iff₀ (norm_nonneg z)]
      exact hlt
  have hsum_mem : ∀ {z : ℂ}, z ∈ S → Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n) := by
    intro z hz
    have h := summable_norm_pow_div_hypergeomRho hα hβ (hsq_mem hz)
    simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using h
  have hreal_cont : ContinuousAt (fun z : ℂ ↦ genHypergeomReal α β (‖z‖ ^ 2)) z₀ := by
    have heq : (fun z : ℂ ↦ genHypergeomReal α β (‖z‖ ^ 2)) =
        fun z : ℂ ↦ (genHypergeomSeries α β ((‖z‖ ^ 2 : ℝ) : ℂ)).re := by
      ext z
      rw [genHypergeomSeries_ofReal, Complex.ofReal_re]
    rw [heq]
    have h1 : ContinuousAt (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) z₀ := by fun_prop
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ))
        (continuousAt_genHypergeomSeries_of_mem hβ (hsq_mem hz₀)) h1)
  have hF₀_pos : 0 < genHypergeomReal α β (‖z₀‖ ^ 2) :=
    genHypergeomReal_pos (sq_nonneg _) hα hβ (hsum_mem hz₀)
  let g : ℂ → ℂ := fun z ↦
    genHypergeomSeries α β (starRingEnd ℂ z₀ * z) /
      (Real.sqrt (genHypergeomReal α β (‖z₀‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2)) : ℂ)
  have hg_cont : ContinuousAt g z₀ := by
    have hprod_mem : starRingEnd ℂ z₀ * z₀ ∈ S := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
      exact hsq_mem hz₀
    have hnum_cont : ContinuousAt (fun z : ℂ ↦ genHypergeomSeries α β (starRingEnd ℂ z₀ * z)) z₀ :=
      ContinuousAt.comp (f := fun z : ℂ ↦ starRingEnd ℂ z₀ * z)
        (continuousAt_genHypergeomSeries_of_mem hβ hprod_mem)
        (continuous_const.mul continuous_id).continuousAt
    have hden_cont : ContinuousAt (fun z : ℂ ↦
        (Real.sqrt (genHypergeomReal α β (‖z₀‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2)) : ℂ)) z₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hreal_cont))
    have hden_ne : (Real.sqrt
        (genHypergeomReal α β (‖z₀‖ ^ 2) * genHypergeomReal α β (‖z₀‖ ^ 2)) : ℂ) ≠ 0 := by
      rw [Real.sqrt_mul_self hF₀_pos.le]
      exact Complex.ofReal_ne_zero.mpr hF₀_pos.ne'
    exact hnum_cont.div hden_cont hden_ne
  have hg_z₀ : g z₀ = 1 := by
    dsimp only [g]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, genHypergeomSeries_ofReal,
      Real.sqrt_mul_self hF₀_pos.le, div_self (Complex.ofReal_ne_zero.mpr hF₀_pos.ne')]
  have hlim_sqrt :
      Tendsto (fun z : ℂ ↦ Real.sqrt (2 - 2 * (g z).re)) (𝓝 z₀) (𝓝 0) := by
    have h0 : Real.sqrt (2 - 2 * (g z₀).re) = 0 := by simp [hg_z₀]
    rw [← h0]
    exact (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub
        (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hg_cont)))).tendsto
  intro ε hε
  have hev1 : ∀ᶠ z in 𝓝 z₀, dist (Real.sqrt (2 - 2 * (g z).re)) 0 < ε :=
    hlim_sqrt (Metric.ball_mem_nhds 0 hε)
  refine (hev1.and (hopen.mem_nhds hz₀)).mono fun z ⟨hdist, hz⟩ ↦ ?_
  have hnorm_z := norm_hypergeomCoherentState hα hβ (hsum_mem hz)
  have hnorm_z₀ := norm_hypergeomCoherentState hα hβ (hsum_mem hz₀)
  have hinner := inner_hypergeomCoherentState hα hβ (hsum_mem hz₀) (hsum_mem hz)
  have hsub_sq :
      ‖hypergeomCoherentState α β z - hypergeomCoherentState α β z₀‖ ^ 2 =
        2 - 2 * (g z).re := by
    rw [norm_sub_sq (𝕜 := ℂ), hnorm_z, hnorm_z₀]
    have hre : RCLike.re ⟪hypergeomCoherentState α β z, hypergeomCoherentState α β z₀⟫_ℂ =
        (g z).re := by
      rw [inner_re_symm]
      exact congrArg Complex.re hinner
    change (1 : ℝ) ^ 2 - 2 * RCLike.re ⟪hypergeomCoherentState α β z,
        hypergeomCoherentState α β z₀⟫_ℂ + (1 : ℝ) ^ 2 = 2 - 2 * (g z).re
    rw [hre]
    ring
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (hypergeomCoherentState α β z -
      hypergeomCoherentState α β z₀)), hsub_sq]
  simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hdist

/-- Continuity of the phase-circle parametrization
$\theta \mapsto |r e^{i\theta}; \alpha, \beta\rangle$ on $\mathbb{R}$ whenever $p < q + 1$ or
($p = q + 1$ and $|r| < 1$). -/
theorem continuous_hypergeomCoherentState_circle {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    {r : ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hr : p < q + 1 ∨ (p = q + 1 ∧ |r| < 1)) :
    Continuous (fun θ : ℝ ↦ hypergeomCoherentState α β (r * Complex.exp (Complex.I * θ))) := by
  have hcont_circle : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * θ)) := by
    fun_prop
  refine (continuousOn_hypergeomCoherentState hα hβ).comp_continuous hcont_circle fun θ ↦ ?_
  rcases hr with hpq | ⟨hpq, hlt⟩
  · exact Or.inl hpq
  · refine Or.inr ⟨hpq, ?_⟩
    have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I θ
    rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hlt

end Papers.arxiv_1910_08180
end
