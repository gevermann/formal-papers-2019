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

public import Papers.arxiv_1910_08180.HypergeomSpecializations
public import Papers.arxiv_1910_08180.MandelParameter
public import Papers.arxiv_1910_08180.PhotonMomentsMandel

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Nonlinear Number-Operator Statistics and Appendix C Formulas

This module formalizes Appendix C (Eqs. C1--C3, lines 1004--1020) of Arjika--Calixto--Guerrero
(`arXiv:1910.08180v1`) under standard Lean axioms, linking true Hilbert-space moments of the
deformed number operator $\hat{n}_f = \hat{a}_f^\dagger \hat{a}_f$ and normal-ordered powers
$\hat{a}_f^2$ on `BosonicFockSpace` to shifted-index hypergeometric sums.

## Main declarations

* `Papers.arxiv_1910_08180.deformedNumberWeight`,
  `Papers.arxiv_1910_08180.kHypercatNLMean`,
  `Papers.arxiv_1910_08180.kHypercatNLFactMoment2`,
  `Papers.arxiv_1910_08180.kHypercatNLSecondMoment`,
  `Papers.arxiv_1910_08180.kHypercatNLVar`,
  `Papers.arxiv_1910_08180.kHypercatNLMandel`: deformed number weight $n|f(n)|^2$, true
  deformed number-operator mean $\langle \hat{n}_f\rangle$, normal-ordered second factorial moment
  $\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle$, second moment $\langle \hat{n}_f^2\rangle$,
  variance $\mathrm{Var}(\hat{n}_f)$, and Mandel parameter.
* `Papers.arxiv_1910_08180.kHypercatNLNormOrderedVar`,
  `Papers.arxiv_1910_08180.kHypercatNLNormOrderedMandel`: normal-ordered variance and Mandel
  parameter computed by Appendix C's $\sigma_{\hat{n}_f}$ and $\mathcal{Q}_f$ displays.
* `Papers.arxiv_1910_08180.norm_sq_fAnnihilationOp_kHypercat`,
  `Papers.arxiv_1910_08180.inner_fNumberOp_kHypercat`,
  `Papers.arxiv_1910_08180.norm_sq_pMapPow_two_fAnnihilationOp_kHypercat`,
  `Papers.arxiv_1910_08180.norm_sq_fNumberOp_kHypercat`: exact unbounded-operator bridges on
  `BosonicFockSpace` over the entire interior convergence domain.
* `Papers.arxiv_1910_08180.kHypercatNLMean_eq_shifted_ratio`,
  `Papers.arxiv_1910_08180.kHypercatNLNormOrderedVar_eq_literal`,
  `Papers.arxiv_1910_08180.kHypercatNLNormOrderedStd_eq_literal`,
  `Papers.arxiv_1910_08180.kHypercatNLNormOrderedMandel_eq_shifted_ratio`: shifted-index
  formulas (both modulo-$k$ for all $k \ge 1, j < k$ and literal unreduced form for $k \ge 3,
  2 \le j < k$).
* `Papers.arxiv_1910_08180.susskindGlogower_k3_j2_nlVar_ne_normOrdered`,
  `Papers.arxiv_1910_08180.susskindGlogower_k3_j2_fNumberOp_var_ne_normOrdered`:
  Susskind--Glogower ($p = 1, q = 0, \alpha = (1)$) counterexample at $k = 3, j = 2, x = 1/2$
  showing that Appendix C's normal-ordered variance and Mandel parameter differ from the true
  `fNumberOp` variance and Mandel parameter on `BosonicFockSpace`.

## Source correspondence

* Appendix C (Eqs. C1--C3, lines 1004--1020, `arXiv:1910.08180v1`): `kHypercatNLMean`,
  `kHypercatNLFactMoment2`, `kHypercatNLSecondMoment`, `kHypercatNLVar`, `kHypercatNLMandel`,
  `kHypercatNLNormOrderedVar`, `kHypercatNLNormOrderedMandel`, `kHypercatNLMean_eq_shifted_ratio`,
  `kHypercatNLFactMoment2_eq_shifted_ratio`.

## Formalization notes

* Appendix C Eqs. (C2)--(C3) compute $\sigma_{\hat{n}_f}^2$ and $\mathcal{Q}_f$ via
  $\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle + \langle \hat{n}_f\rangle -
  \langle \hat{n}_f\rangle^2$ (as if $\hat{n}_f^2 = \hat{a}_f^{\dagger 2}\hat{a}_f^2 + \hat{n}_f$),
  which differs from the true variance $\langle \hat{n}_f^2\rangle - \langle \hat{n}_f\rangle^2$
  for non-canonical $f \not\equiv 1$; for Susskind--Glogower at $k = 3, j = 2, x = 1/2$, the true
  variance is $0$ (and Mandel $-1$) whereas Appendix C gives $1$ (and Mandel $0$)
  (`susskindGlogower_k3_j2_nlVar_ne_normOrdered`). Moreover Eq. (C1) requires $x \ne 0$ for
  $j \ge 1$ (since at $x = 0$, $\langle j|\hat{n}_f|j\rangle = j|f(j)|^2 \ne 0$,
  `kHypercatNLMean_at_zero`) and Eq. (C3) fixes the typo `; |x)` $\to$ `; x)`.
-/

public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter Set
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

/-! ### 1. Deformed Number-Operator Moments and Appendix C Normal-Ordered Quantities -/

/-- Deformed number-operator weight $n |f(n)|^2 = n \frac{\prod_l (\beta_l + n - 1)}
{\prod_i (\alpha_i + n - 1)}$ for $n \ge 1$ and $0$ at $n = 0$. -/
def deformedNumberWeight {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * hypergeomDeformation α β n ^ 2

theorem deformedNumberWeight_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    deformedNumberWeight α β = fun (n : ℕ) ↦ (n : ℝ) * hypergeomDeformation α β n ^ 2 := by
  rfl

@[simp, grind =]
theorem deformedNumberWeight_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    deformedNumberWeight α β n = (n : ℝ) * hypergeomDeformation α β n ^ 2 := by rfl

private lemma deformedNumberWeight_nonneg {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (n : ℕ) :
    0 ≤ deformedNumberWeight α β n := by
  rw [deformedNumberWeight_apply]
  exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)

private lemma deformedNumberWeight_zero {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) :
    deformedNumberWeight α β 0 = 0 := by
  simp [deformedNumberWeight_apply]

private lemma kHypercatNorm_nonneg_nl {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (k j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ kHypercatNorm α β k j x := by
  rw [kHypercatNorm_def]
  exact tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg hx _) (hypergeomRho_pos hα hβ _).le

private lemma norm_sq_eq_tsum_fock_nl (φ : BosonicFockSpace) :
    ‖φ‖ ^ 2 = ∑' m : ℕ, ‖φ m‖ ^ 2 := by
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp2 φ

private lemma deformedNumberWeight_succ_mul_hypergeomRho {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (m : ℕ) :
    deformedNumberWeight α β (m + 1) * hypergeomRho α β m = hypergeomRho α β (m + 1) := by
  have hnum : 0 ≤ ∏ l, (β l + m) :=
    Finset.prod_nonneg fun l _ ↦ add_nonneg (hβ l).le (Nat.cast_nonneg m)
  have hden : 0 ≤ ∏ i, (α i + m) :=
    Finset.prod_nonneg fun i _ ↦ add_nonneg (hα i).le (Nat.cast_nonneg m)
  rw [deformedNumberWeight_apply, hypergeomDeformation_succ, Real.sq_sqrt (div_nonneg hnum hden),
    hypergeomRho_succ]
  push_cast
  ring

private lemma deformedNumberWeight_succ_div_hypergeomRho {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (m : ℕ) :
    deformedNumberWeight α β (m + 1) / hypergeomRho α β (m + 1) = (hypergeomRho α β m)⁻¹ := by
  have hr1 : hypergeomRho α β (m + 1) ≠ 0 := (hypergeomRho_pos hα hβ (m + 1)).ne'
  have hr0 : hypergeomRho α β m ≠ 0 := (hypergeomRho_pos hα hβ m).ne'
  have hnw : deformedNumberWeight α β (m + 1) ≠ 0 := fun h0 ↦ by
    have h := deformedNumberWeight_succ_mul_hypergeomRho hα hβ m
    rw [h0, zero_mul] at h
    exact hr1 h.symm
  rw [← deformedNumberWeight_succ_mul_hypergeomRho hα hβ m]
  field_simp

private lemma deformedNumberWeight_pair_div_hypergeomRho {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (m : ℕ) :
    deformedNumberWeight α β (m + 2) * deformedNumberWeight α β (m + 1) /
        hypergeomRho α β (m + 2) =
      (hypergeomRho α β m)⁻¹ := by
  have h2 := deformedNumberWeight_succ_mul_hypergeomRho hα hβ (m + 1)
  have hr2 := (hypergeomRho_pos hα hβ (m + 2)).ne'
  have hnw2 : deformedNumberWeight α β (m + 2) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h2; exact hr2 h2.symm
  calc deformedNumberWeight α β (m + 2) * deformedNumberWeight α β (m + 1) /
          hypergeomRho α β (m + 2)
      = deformedNumberWeight α β (m + 2) * deformedNumberWeight α β (m + 1) /
          (deformedNumberWeight α β (m + 2) * hypergeomRho α β (m + 1)) := by rw [h2]
    _ = deformedNumberWeight α β (m + 1) / hypergeomRho α β (m + 1) := mul_div_mul_left _ _ hnw2
    _ = (hypergeomRho α β m)⁻¹ := deformedNumberWeight_succ_div_hypergeomRho hα hβ m

private lemma deformedNumberWeight_le_const_mul_pow {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (n : ℕ) :
    deformedNumberWeight α β n ≤
      ((∏ l : Fin q, (β l + 1)) / (∏ i : Fin p, α i)) * (n : ℝ) ^ (q + 1) := by
  cases n with
  | zero =>
    rw [deformedNumberWeight_zero]
    exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun l _ ↦ by linarith [hβ l])
      (Finset.prod_nonneg fun i _ ↦ (hα i).le)) (pow_nonneg (Nat.cast_nonneg _) _)
  | succ m =>
    have hnum_nn : 0 ≤ ∏ l, (β l + m) :=
      Finset.prod_nonneg fun l _ ↦ add_nonneg (hβ l).le (Nat.cast_nonneg m)
    have hden_pos : 0 < ∏ i, (α i + m) :=
      Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg m)
    have hden_ge : (∏ i : Fin p, α i) ≤ ∏ i : Fin p, (α i + m) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hα i).le) fun i _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hnum_le : (∏ l : Fin q, (β l + m)) ≤
        (∏ l : Fin q, (β l + 1)) * ((m + 1 : ℕ) : ℝ) ^ q := by
      have hcard : ((m + 1 : ℕ) : ℝ) ^ q = ∏ _l : Fin q, ((m + 1 : ℕ) : ℝ) := by
        simp [Finset.prod_const]
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun l _ ↦ add_nonneg (hβ l).le (Nat.cast_nonneg m))
        fun l _ ↦ ?_
      push_cast
      nlinarith [(hβ l).le, Nat.cast_nonneg (α := ℝ) m]
    have hdenA_pos : 0 < ∏ i : Fin p, α i := Finset.prod_pos fun i _ ↦ hα i
    rw [deformedNumberWeight_apply, hypergeomDeformation_succ,
      Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le)]
    have hc_nn : 0 ≤ (∏ l : Fin q, (β l + 1)) * ((m + 1 : ℕ) : ℝ) ^ q :=
      mul_nonneg (Finset.prod_nonneg fun l _ ↦ by linarith [hβ l])
        (pow_nonneg (Nat.cast_nonneg _) _)
    have h1 : (∏ l, (β l + m)) / (∏ i, (α i + m)) ≤
        ((∏ l : Fin q, (β l + 1)) * ((m + 1 : ℕ) : ℝ) ^ q) / (∏ i : Fin p, α i) :=
      div_le_div₀ hc_nn hnum_le hdenA_pos hden_ge
    calc
      ((m + 1 : ℕ) : ℝ) * ((∏ l, (β l + m)) / (∏ i, (α i + m)))
        ≤ ((m + 1 : ℕ) : ℝ) *
            (((∏ l : Fin q, (β l + 1)) * ((m + 1 : ℕ) : ℝ) ^ q) / (∏ i : Fin p, α i)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((∏ l : Fin q, (β l + 1)) / (∏ i : Fin p, α i)) * ((m + 1 : ℕ) : ℝ) ^ (q + 1) := by
          rw [pow_succ]; ring

/-- Mean value $\langle \hat{n}_f\rangle(\alpha, \beta; k, j; x)$ of the deformed number operator
$\hat{n}_f = \hat{a}_f^\dagger \hat{a}_f$ in a $k$-hypercat state (with $x^j$ factored out so
$x = 0$ evaluates to $j |f(j)|^2$). -/
def kHypercatNLMean {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (∑' n : ℕ,
      deformedNumberWeight α β (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
    (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j))

theorem kHypercatNLMean_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatNLMean α β k j = fun x ↦
      (∑' n : ℕ,
          deformedNumberWeight α β (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

@[simp, grind =]
theorem kHypercatNLMean_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatNLMean α β k j x =
      (∑' n : ℕ,
          deformedNumberWeight α β (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

/-- Normal-ordered second factorial moment
$\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle(\alpha, \beta; k, j; x)$. -/
def kHypercatNLFactMoment2 {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, (if 2 ≤ n * k + j then
        deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1) else 0) *
      x ^ (n * k) / hypergeomRho α β (n * k + j)) /
    (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j))

theorem kHypercatNLFactMoment2_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatNLFactMoment2 α β k j = fun x ↦
      (∑' n : ℕ, (if 2 ≤ n * k + j then
            deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1)
          else 0) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

@[simp, grind =]
theorem kHypercatNLFactMoment2_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ)
    (x : ℝ) :
    kHypercatNLFactMoment2 α β k j x =
      (∑' n : ℕ, (if 2 ≤ n * k + j then
            deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1)
          else 0) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

/-- True second moment $\langle \hat{n}_f^2\rangle(\alpha, \beta; k, j; x) =
\|\hat{n}_f |z; \alpha, \beta; k, j\rangle\|^2$ ($x = |z|^2$). -/
def kHypercatNLSecondMoment {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, (deformedNumberWeight α β (n * k + j)) ^ 2 * x ^ (n * k) /
      hypergeomRho α β (n * k + j)) /
    (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j))

theorem kHypercatNLSecondMoment_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatNLSecondMoment α β k j = fun x ↦
      (∑' n : ℕ, (deformedNumberWeight α β (n * k + j)) ^ 2 * x ^ (n * k) /
          hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

@[simp, grind =]
theorem kHypercatNLSecondMoment_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ)
    (x : ℝ) :
    kHypercatNLSecondMoment α β k j x =
      (∑' n : ℕ, (deformedNumberWeight α β (n * k + j)) ^ 2 * x ^ (n * k) /
          hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

/-- True variance $\mathrm{Var}(\hat{n}_f) =
\langle \hat{n}_f^2\rangle - \langle \hat{n}_f\rangle^2$. -/
def kHypercatNLVar {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  kHypercatNLSecondMoment α β k j x - (kHypercatNLMean α β k j x) ^ 2

theorem kHypercatNLVar_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatNLVar α β k j = fun x ↦
      kHypercatNLSecondMoment α β k j x - (kHypercatNLMean α β k j x) ^ 2 := by rfl

@[simp, grind =]
theorem kHypercatNLVar_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatNLVar α β k j x =
      kHypercatNLSecondMoment α β k j x - (kHypercatNLMean α β k j x) ^ 2 := by rfl

/-- True Mandel parameter $(\mathrm{Var}(\hat{n}_f) - \langle \hat{n}_f\rangle) /
\langle \hat{n}_f\rangle$ of the deformed number operator $\hat{n}_f$. -/
def kHypercatNLMandel {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (kHypercatNLVar α β k j x - kHypercatNLMean α β k j x) / kHypercatNLMean α β k j x

theorem kHypercatNLMandel_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatNLMandel α β k j = fun x ↦
      (kHypercatNLVar α β k j x - kHypercatNLMean α β k j x) / kHypercatNLMean α β k j x := by
  rfl

@[simp, grind =]
theorem kHypercatNLMandel_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatNLMandel α β k j x =
      (kHypercatNLVar α β k j x - kHypercatNLMean α β k j x) / kHypercatNLMean α β k j x := by
  rfl

/-- Normal-ordered variance expression
$\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle + \langle \hat{n}_f\rangle -
\langle \hat{n}_f\rangle^2$ for the $k$-hypercat deformed number operator. -/
def kHypercatNLNormOrderedVar {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    ℝ :=
  kHypercatNLFactMoment2 α β k j x + kHypercatNLMean α β k j x -
    (kHypercatNLMean α β k j x) ^ 2

theorem kHypercatNLNormOrderedVar_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatNLNormOrderedVar α β k j = fun x ↦
      kHypercatNLFactMoment2 α β k j x + kHypercatNLMean α β k j x -
        (kHypercatNLMean α β k j x) ^ 2 := by rfl

@[simp, grind =]
theorem kHypercatNLNormOrderedVar_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ)
    (x : ℝ) :
    kHypercatNLNormOrderedVar α β k j x =
      kHypercatNLFactMoment2 α β k j x + kHypercatNLMean α β k j x -
        (kHypercatNLMean α β k j x) ^ 2 := by rfl

/-- Normal-ordered Mandel parameter
$\mathcal{Q}_f = (\sigma_{\mathrm{no}}^2 - \langle \hat{n}_f\rangle) / \langle \hat{n}_f\rangle$
associated with `kHypercatNLNormOrderedVar`. -/
def kHypercatNLNormOrderedMandel {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    ℝ :=
  (kHypercatNLNormOrderedVar α β k j x - kHypercatNLMean α β k j x) /
    kHypercatNLMean α β k j x

theorem kHypercatNLNormOrderedMandel_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatNLNormOrderedMandel α β k j = fun x ↦
      (kHypercatNLNormOrderedVar α β k j x - kHypercatNLMean α β k j x) /
        kHypercatNLMean α β k j x := by rfl

@[simp, grind =]
theorem kHypercatNLNormOrderedMandel_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ)
    (x : ℝ) :
    kHypercatNLNormOrderedMandel α β k j x =
      (kHypercatNLNormOrderedVar α β k j x - kHypercatNLMean α β k j x) /
        kHypercatNLMean α β k j x := by rfl

/-! ### 2. Unbounded-Operator Fock-Space Bridges for $\hat{a}_f$, $\hat{a}_f^2$, and $\hat{n}_f$ -/

private lemma divMod_inj_nl {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Function.Injective (fun n : ℕ ↦ n * k + j) := fun _ _ hab ↦
  Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel hab)

private lemma tsum_divMod_eq_nl {k j : ℕ} (hk : 1 ≤ k) (g : ℕ → ℝ)
    (hzero : ∀ m : ℕ, m % k ≠ j → g m = 0) :
    (∑' m : ℕ, g m) = ∑' n : ℕ, g (n * k + j) := by
  refine ((divMod_inj_nl hk j).tsum_eq fun m hm ↦ ?_).symm
  by_cases hmod : m % k = j
  · exact ⟨m / k, by dsimp only; rw [← hmod, Nat.div_add_mod']⟩
  · exact absurd (hzero m hmod) (Function.mem_support.mp hm)

private lemma summable_kHypercat_nl {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {z : ℂ}
    (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
  have h1 := summable_pow_mul_pow_div_hypergeomRho hα hβ 0 (sq_nonneg ‖z‖)
    (hz_dom.imp id fun ⟨heq, hlt⟩ ↦ ⟨heq, by rwa [sq_lt_one_iff₀ (norm_nonneg z)]⟩)
  refine (h1.comp_injective (divMod_inj_nl hk j)).congr fun n ↦ ?_
  simp only [Function.comp_apply, pow_zero, one_mul]

private lemma summable_nl_full {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (d : ℕ) {z : ℂ}
    (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    Summable (fun m : ℕ ↦ (m : ℝ) ^ d * (‖z‖ ^ 2) ^ m / hypergeomRho α β m) :=
  summable_pow_mul_pow_div_hypergeomRho hα hβ d (sq_nonneg ‖z‖)
    (hz_dom.imp id fun ⟨heq, hlt⟩ ↦ ⟨heq, by rwa [sq_lt_one_iff₀ (norm_nonneg z)]⟩)

/-- Every $k$-hypercat on the interior convergence domain belongs to the domain of $\hat{a}_f$. -/
theorem kHypercat_mem_fAnnihilationOp_domain {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    kHypercat α β k j z ∈
      (fAnnihilationOp (fun m ↦ (hypergeomDeformation α β m : ℂ))).domain := by
  rw [mem_fAnnihilationOp_domain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum := summable_kHypercat_nl hα hβ hk j hz_dom
  have hbase := (summable_nl_full hα hβ 0 hz_dom).mul_left
    (‖z‖ ^ 2 / kHypercatNorm α β k j (‖z‖ ^ 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hbase
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), ← kHypercatPhotonProb_apply,
    kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk (m + 1) hz hsum,
    kHypercatPhotonDist_apply]
  split_ifs with hmod
  · have hnw : ((m : ℝ) + 1) * |hypergeomDeformation α β (m + 1)| ^ 2 =
        deformedNumberWeight α β (m + 1) := by
      rw [deformedNumberWeight_apply, abs_of_nonneg (hypergeomDeformation_pos hα hβ (m + 1)).le]
      push_cast; rfl
    rw [hnw]
    refine le_of_eq ?_
    calc
      _ = (deformedNumberWeight α β (m + 1) / hypergeomRho α β (m + 1)) *
            ((‖z‖ ^ 2) ^ (m + 1) / kHypercatNorm α β k j (‖z‖ ^ 2)) := by ring
      _ = (hypergeomRho α β m)⁻¹ *
            ((‖z‖ ^ 2) ^ (m + 1) / kHypercatNorm α β k j (‖z‖ ^ 2)) := by
          rw [deformedNumberWeight_succ_div_hypergeomRho hα hβ m]
      _ = _ := by rw [pow_zero, one_mul, pow_succ']; ring
  · have hkn := kHypercatNorm_nonneg_nl hα hβ k j (sq_nonneg ‖z‖)
    simp only [mul_zero]
    exact mul_nonneg (div_nonneg (sq_nonneg _) hkn)
      (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
        (hypergeomRho_pos hα hβ _).le)

private lemma tsum_weight_mul_kHypercatPhotonDist_eq {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    {k j : ℕ} (hjk : j < k) (w : ℕ → ℝ) (x : ℝ) (hx : x ≠ 0 ∨ j = 0) :
    (∑' n : ℕ, w (n * k + j) * kHypercatPhotonDist α β k j (n * k + j) x) =
      (∑' n : ℕ, w (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by
  have heq : (∑' n : ℕ, w (n * k + j) * kHypercatPhotonDist α β k j (n * k + j) x) =
      (x ^ j * ∑' n : ℕ, w (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (x ^ j * ∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by
    rw [← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    have hmod : (n * k + j) % k = j := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjk]
    rw [kHypercatPhotonDist_apply, ite_eq_left hmod, kHypercatNorm_def]
    simp_rw [show ∀ r : ℕ, x ^ (r * k + j) / hypergeomRho α β (r * k + j) =
        x ^ j * (x ^ (r * k) / hypergeomRho α β (r * k + j)) from fun r ↦ by
          rw [pow_add]; ring, tsum_mul_left]
    ring
  rw [heq]
  rcases hx with hx0 | rfl
  · rw [mul_div_mul_left _ _ (pow_ne_zero j hx0)]
  · simp only [pow_zero, one_mul]

/-- Squared norm $\|\hat{a}_f |z; \alpha, \beta; k, j\rangle\|^2 =
\langle \hat{n}_f\rangle(\alpha, \beta; k, j; |z|^2)$. -/
theorem norm_sq_fAnnihilationOp_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    ‖fAnnihilationOp (fun m ↦ (hypergeomDeformation α β m : ℂ))
        ⟨kHypercat α β k j z,
          kHypercat_mem_fAnnihilationOp_domain hα hβ hk hjk hz hz_dom⟩‖ ^ 2 =
      kHypercatNLMean α β k j (‖z‖ ^ 2) := by
  have hsum := summable_kHypercat_nl hα hβ hk j hz_dom
  have hx : ‖z‖ ^ 2 ≠ 0 ∨ j = 0 := hz.imp (fun h ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) id
  have hdom := kHypercat_mem_fAnnihilationOp_domain hα hβ hk hjk hz hz_dom
  let g : ℕ → ℝ := fun m ↦ deformedNumberWeight α β m * kHypercatPhotonDist α β k j m (‖z‖ ^ 2)
  have hg_sum : Summable g := by
    have hbd : Summable (fun m : ℕ ↦
        ((∏ l : Fin q, (β l + 1)) / (∏ i : Fin p, α i)) *
          ((m : ℝ) ^ (q + 1) * (‖z‖ ^ 2) ^ m / hypergeomRho α β m) /
          kHypercatNorm α β k j (‖z‖ ^ 2)) :=
      ((summable_nl_full hα hβ (q + 1) hz_dom).mul_left _).div_const _
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (deformedNumberWeight_nonneg α β m)
      (kHypercatPhotonDist_nonneg hα hβ k j m (sq_nonneg _))) (fun m ↦ ?_) hbd
    dsimp only [g]; rw [kHypercatPhotonDist_apply]; split_ifs
    · calc deformedNumberWeight α β m *
              ((‖z‖ ^ 2) ^ m / hypergeomRho α β m / kHypercatNorm α β k j (‖z‖ ^ 2))
          ≤ (((∏ l : Fin q, (β l + 1)) / (∏ i : Fin p, α i)) * (m : ℝ) ^ (q + 1)) *
              ((‖z‖ ^ 2) ^ m / hypergeomRho α β m / kHypercatNorm α β k j (‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right (deformedNumberWeight_le_const_mul_pow hα hβ m)
              (div_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) (hypergeomRho_pos hα hβ _).le)
                (kHypercatNorm_nonneg_nl hα hβ k j (sq_nonneg _)))
        _ = _ := by ring
    · simp only [mul_zero]
      exact div_nonneg (mul_nonneg (div_nonneg (Finset.prod_nonneg fun l _ ↦ by linarith [hβ l])
        (Finset.prod_nonneg fun i _ ↦ (hα i).le))
        (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
          (hypergeomRho_pos hα hβ _).le)) (kHypercatNorm_nonneg_nl hα hβ k j (sq_nonneg _))
  have hg_split : (∑' m : ℕ, g m) = ∑' n : ℕ, g (n * k + j) :=
    tsum_divMod_eq_nl hk g fun m hmod ↦ by
      dsimp only [g]; rw [kHypercatPhotonDist_apply, ite_eq_right hmod, mul_zero]
  have hshift : (∑' m : ℕ, g (m + 1)) = ∑' m : ℕ, g m := by
    rw [hg_sum.tsum_eq_zero_add, show g 0 = 0 by simp [g], zero_add]
  rw [norm_sq_eq_tsum_fock_nl]
  have hterm : ∀ m : ℕ,
      ‖(fAnnihilationOp (fun r ↦ (hypergeomDeformation α β r : ℂ))
          ⟨kHypercat α β k j z, hdom⟩) m‖ ^ 2 = g (m + 1) := fun m ↦ by
    rw [fAnnihilationOp_apply_coe, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ (m + 1)).le, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), ← kHypercatPhotonProb_apply,
      kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk (m + 1) hz hsum]
    dsimp only [g, deformedNumberWeight]; push_cast; ring
  simp_rw [hterm, hshift, hg_split]
  rw [kHypercatNLMean_apply]
  exact tsum_weight_mul_kHypercatPhotonDist_eq hjk (deformedNumberWeight α β) (‖z‖ ^ 2) hx

/-- Every $k$-hypercat on the interior convergence domain belongs to the domain of $\hat{n}_f$. -/
theorem kHypercat_mem_fNumberOp_domain {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    kHypercat α β k j z ∈
      (fNumberOp (fun m ↦ (hypergeomDeformation α β m : ℂ))).domain := by
  rw [mem_fNumberOp_domain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum := summable_kHypercat_nl hα hβ hk j hz_dom
  set C : ℝ := (∏ l : Fin q, (β l + 1)) / (∏ i : Fin p, α i)
  have hbase := ((summable_nl_full hα hβ (2 * (q + 1)) hz_dom).mul_left (C ^ 2)).div_const
    (kHypercatNorm α β k j (‖z‖ ^ 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hbase
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, norm_pow,
    norm_norm, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow, ← kHypercatPhotonProb_apply,
    kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk m hz hsum, kHypercatPhotonDist_apply]
  split_ifs with hmod
  · have hm_le := deformedNumberWeight_le_const_mul_pow hα hβ m
    have hsq_le : ((m : ℝ) * ‖hypergeomDeformation α β m‖ ^ 2) ^ 2 ≤
        C ^ 2 * (m : ℝ) ^ (2 * (q + 1)) := by
      have h1 : (m : ℝ) * ‖hypergeomDeformation α β m‖ ^ 2 = deformedNumberWeight α β m := by
        rw [deformedNumberWeight_apply, Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ m).le]
      rw [h1]
      calc (deformedNumberWeight α β m) ^ 2 ≤ (C * (m : ℝ) ^ (q + 1)) ^ 2 :=
            sq_le_sq' (by linarith [deformedNumberWeight_nonneg α β m]) hm_le
        _ = C ^ 2 * (m : ℝ) ^ (2 * (q + 1)) := by rw [mul_pow, ← pow_mul]; ring
    calc (m : ℝ) ^ 2 * (‖hypergeomDeformation α β m‖ ^ 2) ^ 2 *
          ((‖z‖ ^ 2) ^ m / hypergeomRho α β m / kHypercatNorm α β k j (‖z‖ ^ 2))
        = ((m : ℝ) * ‖hypergeomDeformation α β m‖ ^ 2) ^ 2 *
            ((‖z‖ ^ 2) ^ m / hypergeomRho α β m / kHypercatNorm α β k j (‖z‖ ^ 2)) := by
          rw [mul_pow]
      _ ≤ (C ^ 2 * (m : ℝ) ^ (2 * (q + 1))) *
            ((‖z‖ ^ 2) ^ m / hypergeomRho α β m / kHypercatNorm α β k j (‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hsq_le (div_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _)
            (hypergeomRho_pos hα hβ _).le) (kHypercatNorm_nonneg_nl hα hβ k j (sq_nonneg _)))
      _ = C ^ 2 * ((m : ℝ) ^ (2 * (q + 1)) * (‖z‖ ^ 2) ^ m / hypergeomRho α β m) /
            kHypercatNorm α β k j (‖z‖ ^ 2) := by ring
  · rw [mul_zero]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (pow_nonneg
      (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _)) (hypergeomRho_pos hα hβ _).le))
      (kHypercatNorm_nonneg_nl hα hβ k j (sq_nonneg _))

/-- Hilbert-space expectation value $\langle z; \alpha, \beta; k, j \mid \hat{n}_f \mid
z; \alpha, \beta; k, j\rangle = \langle \hat{n}_f\rangle(\alpha, \beta; k, j; |z|^2)$. -/
theorem inner_fNumberOp_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    ⟪kHypercat α β k j z,
        fNumberOp (fun m ↦ (hypergeomDeformation α β m : ℂ))
          ⟨kHypercat α β k j z,
            kHypercat_mem_fNumberOp_domain hα hβ hk hjk hz hz_dom⟩⟫_ℂ =
      (kHypercatNLMean α β k j (‖z‖ ^ 2) : ℂ) := by
  have hdomN := kHypercat_mem_fNumberOp_domain hα hβ hk hjk hz hz_dom
  have hadj : ⟪kHypercat α β k j z,
      fNumberOp (fun m ↦ (hypergeomDeformation α β m : ℂ))
        ⟨kHypercat α β k j z, hdomN⟩⟫_ℂ =
      ⟪fAnnihilationOp (fun m ↦ (hypergeomDeformation α β m : ℂ)) ⟨kHypercat α β k j z, hdomN.1⟩,
        fAnnihilationOp (fun m ↦ (hypergeomDeformation α β m : ℂ))
          ⟨kHypercat α β k j z, hdomN.1⟩⟫_ℂ := by
    change ⟪kHypercat α β k j z, fCreationOp _ ⟨fAnnihilationOp _ ⟨kHypercat α β k j z, hdomN.1⟩,
      hdomN.2⟩⟫_ℂ = _
    exact (isFormalAdjoint_fAnnihilationOp_fCreationOp
      (fun m ↦ (hypergeomDeformation α β m : ℂ))
      ⟨kHypercat α β k j z, hdomN.1⟩
      ⟨fAnnihilationOp _ ⟨kHypercat α β k j z, hdomN.1⟩, hdomN.2⟩).symm
  have hsub : (⟨kHypercat α β k j z, hdomN.1⟩ :
        (fAnnihilationOp (fun m ↦ (hypergeomDeformation α β m : ℂ))).domain) =
      ⟨kHypercat α β k j z, kHypercat_mem_fAnnihilationOp_domain hα hβ hk hjk hz hz_dom⟩ := rfl
  rw [hadj, hsub, inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using
    congrArg Complex.ofReal (norm_sq_fAnnihilationOp_kHypercat hα hβ hk hjk hz hz_dom)

/-- Squared norm $\|\hat{n}_f |z; \alpha, \beta; k, j\rangle\|^2 =
\langle \hat{n}_f^2\rangle(\alpha, \beta; k, j; |z|^2)$ on `BosonicFockSpace`. -/
theorem norm_sq_fNumberOp_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    ‖fNumberOp (fun m ↦ (hypergeomDeformation α β m : ℂ))
        ⟨kHypercat α β k j z,
          kHypercat_mem_fNumberOp_domain hα hβ hk hjk hz hz_dom⟩‖ ^ 2 =
      kHypercatNLSecondMoment α β k j (‖z‖ ^ 2) := by
  have hsum := summable_kHypercat_nl hα hβ hk j hz_dom
  have hx : ‖z‖ ^ 2 ≠ 0 ∨ j = 0 := hz.imp (fun h ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) id
  have hdom := kHypercat_mem_fNumberOp_domain hα hβ hk hjk hz hz_dom
  let g : ℕ → ℝ := fun m ↦
    (deformedNumberWeight α β m) ^ 2 * kHypercatPhotonDist α β k j m (‖z‖ ^ 2)
  have hg_split : (∑' m : ℕ, g m) = ∑' n : ℕ, g (n * k + j) :=
    tsum_divMod_eq_nl hk g fun m hmod ↦ by
      dsimp only [g]; rw [kHypercatPhotonDist_apply, ite_eq_right hmod, mul_zero]
  rw [norm_sq_eq_tsum_fock_nl]
  have hterm : ∀ m : ℕ,
      ‖(fNumberOp (fun r ↦ (hypergeomDeformation α β r : ℂ))
          ⟨kHypercat α β k j z, hdom⟩) m‖ ^ 2 = g m := fun m ↦ by
    simp only [fNumberOp_apply_coe, norm_mul, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ m).le, mul_pow,
      ← kHypercatPhotonProb_apply,
      kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk m hz hsum]
    dsimp only [g, deformedNumberWeight]
    ring
  simp_rw [hterm, hg_split]
  rw [kHypercatNLSecondMoment_apply]
  exact tsum_weight_mul_kHypercatPhotonDist_eq hjk
    (fun m ↦ (deformedNumberWeight α β m) ^ 2) (‖z‖ ^ 2) hx

/-- Membership of `kHypercat α β k j z` in the domain of $\hat{a}_f^2$ on the interior convergence
domain. -/
theorem kHypercat_mem_pMapPow_two_fAnnihilationOp_domain {p q : ℕ} {α : Fin p → ℝ}
    {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k)
    (hjk : j < k) {z : ℂ} (hz : z ≠ 0 ∨ j = 0)
    (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    kHypercat α β k j z ∈
      (pMapPow (fAnnihilationOp (fun m ↦ (hypergeomDeformation α β m : ℂ))) 2).domain := by
  have hdom1 := kHypercat_mem_fAnnihilationOp_domain hα hβ hk hjk hz hz_dom
  rw [show (2 : ℕ) = 1 + 1 from rfl, pMapPow_succ, pMapPow_one, mem_pMapMul_domain_iff]
  refine ⟨hdom1, ?_⟩
  rw [mem_fAnnihilationOp_domain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum := summable_kHypercat_nl hα hβ hk j hz_dom
  have hbase := (summable_nl_full hα hβ 0 hz_dom).mul_left
    ((‖z‖ ^ 2) ^ 2 / kHypercatNorm α β k j (‖z‖ ^ 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hbase
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, fAnnihilationOp_apply_coe, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ _).le, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1),
    ← kHypercatPhotonProb_apply,
    kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk (m + 2) hz hsum,
    kHypercatPhotonDist_apply]
  split_ifs with hmod
  · have hnw1 : ((m : ℝ) + 1) * (hypergeomDeformation α β (m + 1)) ^ 2 =
        deformedNumberWeight α β (m + 1) := by
      rw [deformedNumberWeight_apply]; push_cast; rfl
    have hnw2 : (((m + 1 : ℕ) : ℝ) + 1) * (hypergeomDeformation α β (m + 1 + 1)) ^ 2 =
        deformedNumberWeight α β (m + 2) := by
      rw [deformedNumberWeight_apply, show m + 1 + 1 = m + 2 by omega]; push_cast; ring
    refine le_of_eq ?_
    calc
      _ = (deformedNumberWeight α β (m + 2) * deformedNumberWeight α β (m + 1) /
              hypergeomRho α β (m + 2)) *
            ((‖z‖ ^ 2) ^ (m + 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) := by
          rw [hnw1, hnw2]; ring
      _ = (hypergeomRho α β m)⁻¹ *
            ((‖z‖ ^ 2) ^ (m + 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) := by
          rw [deformedNumberWeight_pair_div_hypergeomRho hα hβ m]
      _ = _ := by rw [pow_zero, one_mul, pow_add]; ring
  · have hkn := kHypercatNorm_nonneg_nl hα hβ k j (sq_nonneg ‖z‖)
    simp only [mul_zero]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) hkn)
      (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
        (hypergeomRho_pos hα hβ _).le)

/-- Squared norm $\|\hat{a}_f^2 |z; \alpha, \beta; k, j\rangle\|^2 =
\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle(\alpha, \beta; k, j; |z|^2)$. -/
theorem norm_sq_pMapPow_two_fAnnihilationOp_kHypercat {p q : ℕ} {α : Fin p → ℝ}
    {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k)
    (hjk : j < k) {z : ℂ} (hz : z ≠ 0 ∨ j = 0)
    (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    ‖pMapPow (fAnnihilationOp (fun m ↦ (hypergeomDeformation α β m : ℂ))) 2
        ⟨kHypercat α β k j z,
          kHypercat_mem_pMapPow_two_fAnnihilationOp_domain hα hβ hk hjk hz hz_dom⟩‖ ^ 2 =
      kHypercatNLFactMoment2 α β k j (‖z‖ ^ 2) := by
  have hsum := summable_kHypercat_nl hα hβ hk j hz_dom
  have hx : ‖z‖ ^ 2 ≠ 0 ∨ j = 0 := hz.imp (fun h ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) id
  have hdom := kHypercat_mem_pMapPow_two_fAnnihilationOp_domain hα hβ hk hjk hz hz_dom
  let g : ℕ → ℝ := fun m ↦
    (if 2 ≤ m then deformedNumberWeight α β m * deformedNumberWeight α β (m - 1) else 0) *
      kHypercatPhotonDist α β k j m (‖z‖ ^ 2)
  have hg_shift_sum : Summable (fun m : ℕ ↦ g (m + 2)) := by
    have hbd := (summable_nl_full hα hβ 0 hz_dom).mul_left
      ((‖z‖ ^ 2) ^ 2 / kHypercatNorm α β k j (‖z‖ ^ 2))
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hbd
    · refine mul_nonneg ?_ (kHypercatPhotonDist_nonneg hα hβ k j _ (sq_nonneg _))
      split_ifs
      · exact mul_nonneg (deformedNumberWeight_nonneg α β _) (deformedNumberWeight_nonneg α β _)
      · exact le_rfl
    · dsimp only [g]
      rw [ite_eq_left (by omega : 2 ≤ m + 2), show m + 2 - 1 = m + 1 from rfl,
        kHypercatPhotonDist_apply]
      split_ifs
      · refine le_of_eq ?_
        calc
          _ = (deformedNumberWeight α β (m + 2) * deformedNumberWeight α β (m + 1) /
                  hypergeomRho α β (m + 2)) *
                ((‖z‖ ^ 2) ^ (m + 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) := by ring
          _ = (hypergeomRho α β m)⁻¹ *
                ((‖z‖ ^ 2) ^ (m + 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) := by
              rw [deformedNumberWeight_pair_div_hypergeomRho hα hβ m]
          _ = _ := by rw [pow_zero, one_mul, pow_add]; ring
      · have hkn := kHypercatNorm_nonneg_nl hα hβ k j (sq_nonneg ‖z‖)
        simp only [mul_zero]
        exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) hkn)
          (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
            (hypergeomRho_pos hα hβ _).le)
  have hg_sum : Summable g := (summable_nat_add_iff 2).mp hg_shift_sum
  have hg_shift : (∑' m : ℕ, g (m + 2)) = ∑' m : ℕ, g m := by
    have hs1 : Summable (fun m : ℕ ↦ g (m + 1)) := (summable_nat_add_iff 1).mpr hg_sum
    rw [hg_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add,
      show g 0 = 0 by simp [g], show g 1 = 0 by simp [g], zero_add, zero_add]
  have hg_split : (∑' m : ℕ, g m) = ∑' n : ℕ, g (n * k + j) :=
    tsum_divMod_eq_nl hk g fun m hmod ↦ by
      dsimp only [g]; rw [kHypercatPhotonDist_apply, ite_eq_right hmod, mul_zero]
  rw [norm_sq_eq_tsum_fock_nl]
  have hterm : ∀ m : ℕ,
      ‖(pMapPow (fAnnihilationOp (fun r ↦ (hypergeomDeformation α β r : ℂ))) 2
          ⟨kHypercat α β k j z, hdom⟩) m‖ ^ 2 = g (m + 2) := fun m ↦ by
    have hval :
        (pMapPow (fAnnihilationOp (fun r ↦ (hypergeomDeformation α β r : ℂ))) 2
          ⟨kHypercat α β k j z, hdom⟩) m =
        (Real.sqrt (m + 1) : ℂ) * (hypergeomDeformation α β (m + 1) : ℂ) *
          ((Real.sqrt ((m + 1 : ℕ) + 1) : ℂ) * (hypergeomDeformation α β (m + 2) : ℂ)) *
          kHypercat α β k j z (m + 2) := by
      simpa [Finset.prod_range_succ, Nat.add_assoc, mul_assoc] using
        pMapPow_fAnnihilationOp_apply_coe (fun r ↦ (hypergeomDeformation α β r : ℂ)) 2
          (kHypercat α β k j z) hdom m
    rw [hval]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hypergeomDeformation_pos hα hβ _).le, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1),
      ← kHypercatPhotonProb_apply,
      kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk (m + 2) hz hsum]
    dsimp only [g, deformedNumberWeight]
    rw [ite_eq_left (by omega : 2 ≤ m + 2), show m + 2 - 1 = m + 1 from rfl]
    push_cast; ring
  simp_rw [hterm, hg_shift, hg_split]
  rw [kHypercatNLFactMoment2_apply]
  exact tsum_weight_mul_kHypercatPhotonDist_eq hjk
    (fun m ↦ if 2 ≤ m then deformedNumberWeight α β m * deformedNumberWeight α β (m - 1) else 0)
    (‖z‖ ^ 2) hx

/-! ### 3. Shifted-Index Appendix C Identities and Susskind--Glogower Counterexample -/

private lemma summable_nl_shifted_num {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
  have h1 := summable_pow_mul_pow_div_hypergeomRho hα hβ 0 (abs_nonneg x)
    (hpq.imp id fun ⟨heq, hlt⟩ ↦ ⟨heq, hlt⟩)
  have hsub := h1.comp_injective (divMod_inj_nl hk j)
  refine Summable.of_norm_bounded hsub fun n ↦ ?_
  have hrho := hypergeomRho_pos hα hβ (n * k + j)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hrho, Function.comp_apply, pow_zero, one_mul]

/-- Exact shifted-index formula for $\langle \hat{n}_f\rangle$ (valid for all $k \ge 1, j < k$
with modulo-$k$ index wrapping; $x \ne 0$ or $j = 0$):
$\langle \hat{n}_f\rangle(\alpha, \beta; k, j; x) =
x\,\frac{{}_p^k F_q^{(j + k - 1) \bmod k}(\alpha, \beta; x)}
{{}_p^k F_q^j(\alpha, \beta; x)}$. -/
theorem kHypercatNLMean_eq_shifted_ratio {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : x ≠ 0 ∨ j = 0) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatNLMean α β k j x =
      x * kHypercatNorm α β k ((j + k - 1) % k) x / kHypercatNorm α β k j x := by
  have hsum_j := summable_nl_shifted_num hα hβ hk j hpq
  have hsum_prev := summable_nl_shifted_num hα hβ hk ((j + k - 1) % k) hpq
  have hnum_eq :
      (∑' n : ℕ, deformedNumberWeight α β (n * k + j) * x ^ (n * k + j) /
          hypergeomRho α β (n * k + j)) =
        x * kHypercatNorm α β k ((j + k - 1) % k) x := by
    have hsum_lhs : Summable (fun n : ℕ ↦
        deformedNumberWeight α β (n * k + j) * x ^ (n * k + j) /
          hypergeomRho α β (n * k + j)) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hs1 := (summable_nl_shifted_num hα hβ hk ((0 + k - 1) % k) hpq).mul_left x
        refine (summable_nat_add_iff 1).mp (hs1.congr fun n ↦ ?_)
        have hidx : (n + 1) * k + 0 = (n * k + ((0 + k - 1) % k)) + 1 := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega), Nat.add_mul, one_mul]; omega
        rw [hidx, mul_comm (deformedNumberWeight α β _) (x ^ _), mul_div_assoc,
          deformedNumberWeight_succ_div_hypergeomRho hα hβ, pow_succ']
        ring
      · refine hsum_prev.mul_left x |>.congr fun n ↦ ?_
        have hmod : (j + k - 1) % k = j - 1 := by
          rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hidx : n * k + j = (n * k + (j - 1)) + 1 := by omega
        rw [hmod, hidx, mul_comm (deformedNumberWeight α β _) (x ^ _), mul_div_assoc,
          deformedNumberWeight_succ_div_hypergeomRho hα hβ, pow_succ']
        ring
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [hsum_lhs.tsum_eq_zero_add, Nat.zero_mul, Nat.zero_add, deformedNumberWeight_zero,
        zero_mul, zero_div, zero_add, kHypercatNorm_def, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hidx : (n + 1) * k + 0 = (n * k + ((0 + k - 1) % k)) + 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega), Nat.add_mul, one_mul]; omega
      rw [hidx, mul_comm (deformedNumberWeight α β _) (x ^ _), mul_div_assoc,
        deformedNumberWeight_succ_div_hypergeomRho hα hβ, pow_succ']
      ring
    · rw [kHypercatNorm_def, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hmod : (j + k - 1) % k = j - 1 := by
        rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hidx : n * k + j = (n * k + (j - 1)) + 1 := by omega
      rw [hmod, hidx, mul_comm (deformedNumberWeight α β _) (x ^ _), mul_div_assoc,
        deformedNumberWeight_succ_div_hypergeomRho hα hβ, pow_succ']
      ring
  have heq : kHypercatNLMean α β k j x =
      (∑' n : ℕ, deformedNumberWeight α β (n * k + j) * x ^ (n * k + j) /
          hypergeomRho α β (n * k + j)) /
        kHypercatNorm α β k j x := by
    rw [kHypercatNLMean_apply, kHypercatNorm_def]
    rcases hx with hx0 | rfl
    · have hxjn : x ^ j ≠ 0 := pow_ne_zero j hx0
      rw [show (∑' n : ℕ, deformedNumberWeight α β (n * k + j) * x ^ (n * k + j) /
            hypergeomRho α β (n * k + j)) =
          x ^ j * ∑' n : ℕ, deformedNumberWeight α β (n * k + j) * x ^ (n * k) /
            hypergeomRho α β (n * k + j) from by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_add]; ring,
        show (∑' n : ℕ, x ^ (n * k + j) / hypergeomRho α β (n * k + j)) =
          x ^ j * ∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j) from by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_add]; ring,
        mul_div_mul_left _ _ hxjn]
    · simp only [Nat.add_zero]
  rw [heq, hnum_eq]

/-- Shifted-index identity for the normal-ordered second factorial moment (all $k \ge 1, j < k$,
$x \ne 0$ or $j = 0$):
$\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle(\alpha, \beta; k, j; x) =
x^2\,\frac{{}_p^k F_q^{(j + 2k - 2) \bmod k}(\alpha, \beta; x)}
{{}_p^k F_q^j(\alpha, \beta; x)}$. -/
theorem kHypercatNLFactMoment2_eq_shifted_ratio {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : x ≠ 0 ∨ j = 0) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatNLFactMoment2 α β k j x =
      x ^ 2 * kHypercatNorm α β k ((j + 2 * k - 2) % k) x / kHypercatNorm α β k j x := by
  have hsum_j2 := summable_nl_shifted_num hα hβ hk ((j + 2 * k - 2) % k) hpq
  have hnum_eq :
      (∑' n : ℕ, (if 2 ≤ n * k + j then
            deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1)
          else 0) * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) =
        x ^ 2 * kHypercatNorm α β k ((j + 2 * k - 2) % k) x := by
    have hterm_congr : ∀ n : ℕ, 2 ≤ n * k + j →
        (if 2 ≤ n * k + j then
            deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1)
          else 0) * x ^ (n * k + j) / hypergeomRho α β (n * k + j) =
        x ^ 2 * (x ^ (n * k + j - 2) / hypergeomRho α β (n * k + j - 2)) := fun n hn2 ↦ by
      rw [ite_eq_left hn2]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn2
      rw [hm, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        mul_comm (deformedNumberWeight α β (m + 2) * deformedNumberWeight α β (m + 1))
          (x ^ (m + 2)),
        mul_div_assoc, deformedNumberWeight_pair_div_hypergeomRho hα hβ m, pow_add]
      ring
    by_cases hk1 : k = 1
    · subst hk1; obtain rfl : j = 0 := by omega
      have hsum_lhs : Summable (fun n : ℕ ↦ (if 2 ≤ n * 1 + 0 then
            deformedNumberWeight α β (n * 1 + 0) * deformedNumberWeight α β (n * 1 + 0 - 1)
          else 0) * x ^ (n * 1 + 0) / hypergeomRho α β (n * 1 + 0)) := by
        refine (summable_nat_add_iff 2).mp ((hsum_j2.mul_left (x ^ 2)).congr fun n ↦ ?_)
        rw [hterm_congr (n + 2) (by omega), Nat.mod_one,
          show (n + 2) * 1 + 0 - 2 = n * 1 + 0 by omega]
      rw [hsum_lhs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_lhs).tsum_eq_zero_add,
        ite_eq_right (by omega : ¬(2 ≤ 0 * 1 + 0)), zero_mul, zero_div, zero_add,
        ite_eq_right (by omega : ¬(2 ≤ 1 * 1 + 0)), zero_mul, zero_div, zero_add,
        Nat.mod_one, kHypercatNorm_def, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [hterm_congr (n + 2) (by omega), show (n + 2) * 1 + 0 - 2 = n * 1 + 0 by omega]
    · have hk2 : 2 ≤ k := by omega
      rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
      · obtain rfl : j = 0 := by omega
        have hmod : (0 + 2 * k - 2) % k = k - 2 := by
          rw [zero_add, show 2 * k - 2 = (k - 2) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hidx_fn : ∀ n : ℕ, (n + 1) * k + 0 - 2 = n * k + (k - 2) := fun n ↦ by
          calc (n + 1) * k + 0 - 2 = n * k + k - 2 := by rw [Nat.add_mul, one_mul, Nat.add_zero]
            _ = n * k + (k - 2) := by omega
        have hge2 : ∀ n : ℕ, 2 ≤ (n + 1) * k + 0 := fun n ↦ by
          calc 2 ≤ k := hk2
            _ = 1 * k := (one_mul k).symm
            _ ≤ (n + 1) * k := Nat.mul_le_mul_right k (by omega)
            _ ≤ (n + 1) * k + 0 := Nat.le_add_right _ _
        have hsum_lhs : Summable (fun n : ℕ ↦ (if 2 ≤ n * k + 0 then
              deformedNumberWeight α β (n * k + 0) * deformedNumberWeight α β (n * k + 0 - 1)
            else 0) * x ^ (n * k + 0) / hypergeomRho α β (n * k + 0)) := by
          refine (summable_nat_add_iff 1).mp ((hsum_j2.mul_left (x ^ 2)).congr fun n ↦ ?_)
          rw [hterm_congr (n + 1) (hge2 n), hmod, hidx_fn n]
        rw [hsum_lhs.tsum_eq_zero_add, ite_eq_right (by omega : ¬(2 ≤ 0 * k + 0)), zero_mul,
          zero_div, zero_add, kHypercatNorm_def, hmod, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [hterm_congr (n + 1) (hge2 n), hidx_fn n]
      · have hmod : (1 + 2 * k - 2) % k = k - 1 := by
          rw [show 1 + 2 * k - 2 = (k - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hidx_fn : ∀ n : ℕ, (n + 1) * k + 1 - 2 = n * k + (k - 1) := fun n ↦ by
          calc (n + 1) * k + 1 - 2 = n * k + k + 1 - 2 := by rw [Nat.add_mul, one_mul]
            _ = n * k + (k - 1) := by omega
        have hge2 : ∀ n : ℕ, 2 ≤ (n + 1) * k + 1 := fun n ↦ by
          calc 2 ≤ k := hk2
            _ = 1 * k := (one_mul k).symm
            _ ≤ (n + 1) * k := Nat.mul_le_mul_right k (by omega)
            _ ≤ (n + 1) * k + 1 := Nat.le_add_right _ _
        have hsum_lhs : Summable (fun n : ℕ ↦ (if 2 ≤ n * k + 1 then
              deformedNumberWeight α β (n * k + 1) * deformedNumberWeight α β (n * k + 1 - 1)
            else 0) * x ^ (n * k + 1) / hypergeomRho α β (n * k + 1)) := by
          refine (summable_nat_add_iff 1).mp ((hsum_j2.mul_left (x ^ 2)).congr fun n ↦ ?_)
          rw [hterm_congr (n + 1) (hge2 n), hmod, hidx_fn n]
        rw [hsum_lhs.tsum_eq_zero_add, ite_eq_right (by omega : ¬(2 ≤ 0 * k + 1)), zero_mul,
          zero_div, zero_add, kHypercatNorm_def, hmod, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [hterm_congr (n + 1) (hge2 n), hidx_fn n]
      · have hmod : (j + 2 * k - 2) % k = j - 2 := by
          rw [show j + 2 * k - 2 = (j - 2) + 2 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [kHypercatNorm_def, hmod, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [hterm_congr n (by omega), show n * k + j - 2 = n * k + (j - 2) by omega]
  have heq : kHypercatNLFactMoment2 α β k j x =
      (∑' n : ℕ, (if 2 ≤ n * k + j then
            deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1)
          else 0) * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) /
        kHypercatNorm α β k j x := by
    rw [kHypercatNLFactMoment2_apply, kHypercatNorm_def]
    rcases hx with hx0 | rfl
    · have hxjn : x ^ j ≠ 0 := pow_ne_zero j hx0
      rw [show (∑' n : ℕ, (if 2 ≤ n * k + j then
              deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1)
            else 0) * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) =
          x ^ j * ∑' n : ℕ, (if 2 ≤ n * k + j then
              deformedNumberWeight α β (n * k + j) * deformedNumberWeight α β (n * k + j - 1)
            else 0) * x ^ (n * k) / hypergeomRho α β (n * k + j) from by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_add]; ring,
        show (∑' n : ℕ, x ^ (n * k + j) / hypergeomRho α β (n * k + j)) =
          x ^ j * ∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j) from by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_add]; ring,
        mul_div_mul_left _ _ hxjn]
    · simp only [Nat.add_zero]
  rw [heq, hnum_eq]

/-- At $x = 0$, every $k$-hypercat ($k \ge 1$) evaluates to $j |f(j)|^2$ for
`kHypercatNLMean`. -/
theorem kHypercatNLMean_at_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    kHypercatNLMean α β k j 0 = deformedNumberWeight α β j := by
  have hnum : (∑' n : ℕ, deformedNumberWeight α β (n * k + j) * (0 : ℝ) ^ (n * k) /
        hypergeomRho α β (n * k + j)) =
      deformedNumberWeight α β j / hypergeomRho α β j := by
    rw [tsum_eq_single 0]
    · simp only [zero_mul, zero_add, pow_zero, mul_one]
    · intro n hn
      simp only [zero_pow (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk).ne', mul_zero, zero_div]
  have hden : (∑' n : ℕ, (0 : ℝ) ^ (n * k) / hypergeomRho α β (n * k + j)) =
      1 / hypergeomRho α β j := by
    rw [tsum_eq_single 0]
    · simp only [zero_mul, zero_add, pow_zero]
    · intro n hn
      simp only [zero_pow (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk).ne', zero_div]
  rw [kHypercatNLMean_apply, hnum, hden, div_div_div_cancel_right₀ (hypergeomRho_pos hα hβ j).ne',
    div_one]

/-- Unreduced shifted-index mean formula for $\langle \hat{n}_f\rangle$ when $k \ge 3$,
$1 \le j < k$, and $x \ne 0$:
$\langle \hat{n}_f\rangle = x \frac{{}_p^k F_q^{j-1}(\alpha, \beta; x)}
{{}_p^k F_q^j(\alpha, \beta; x)}$. -/
theorem kHypercatNLMean_eq_literal {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 3 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k)
    {x : ℝ} (hx : x ≠ 0) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatNLMean α β k j x =
      x * kHypercatNorm α β k (j - 1) x / kHypercatNorm α β k j x := by
  rw [kHypercatNLMean_eq_shifted_ratio hα hβ (by omega) hjk (Or.inl hx) hpq,
    show (j + k - 1) % k = j - 1 by
      rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]

/-- Unreduced shifted-index normal-ordered variance expression for $k \ge 3$ and $2 \le j < k$. -/
theorem kHypercatNLNormOrderedVar_eq_literal {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j < k)
    {x : ℝ} (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatNLNormOrderedVar α β k j x =
      x ^ 2 * kHypercatNorm α β k (j - 2) x / kHypercatNorm α β k j x +
        x * kHypercatNorm α β k (j - 1) x / kHypercatNorm α β k j x -
        (x * kHypercatNorm α β k (j - 1) x / kHypercatNorm α β k j x) ^ 2 := by
  rw [kHypercatNLNormOrderedVar_apply,
    kHypercatNLFactMoment2_eq_shifted_ratio hα hβ (by omega) hjk (Or.inl hx.ne') hpq,
    kHypercatNLMean_eq_shifted_ratio hα hβ (by omega) hjk (Or.inl hx.ne') hpq,
    show (j + 2 * k - 2) % k = j - 2 by
      rw [show j + 2 * k - 2 = (j - 2) + 2 * k by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)],
    show (j + k - 1) % k = j - 1 by
      rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]

/-- Unreduced square-root identity for the normal-ordered standard deviation ($k \ge 3$,
$2 \le j < k$, $x > 0$). -/
theorem kHypercatNLNormOrderedStd_eq_literal {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j < k)
    {x : ℝ} (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    Real.sqrt (kHypercatNLNormOrderedVar α β k j x) =
      Real.sqrt (x ^ 2 * kHypercatNorm α β k (j - 2) x / kHypercatNorm α β k j x +
        x * kHypercatNorm α β k (j - 1) x / kHypercatNorm α β k j x -
        (x * kHypercatNorm α β k (j - 1) x / kHypercatNorm α β k j x) ^ 2) := by
  rw [kHypercatNLNormOrderedVar_eq_literal hα hβ hk hj2 hjk hx hpq]

/-- Normal-ordered Mandel parameter formula (with modulo-$k$ index wrapping; $k \ge 1, j < k,
x > 0$):
$\mathcal{Q}_f(\alpha, \beta; k, j; x) =
x \left( \frac{{}_p^k F_q^{(j + 2k - 2) \bmod k}(\alpha, \beta; x)}
{{}_p^k F_q^{(j + k - 1) \bmod k}(\alpha, \beta; x)} -
\frac{{}_p^k F_q^{(j + k - 1) \bmod k}(\alpha, \beta; x)}
{{}_p^k F_q^j(\alpha, \beta; x)} \right)$. -/
theorem kHypercatNLNormOrderedMandel_eq_shifted_ratio {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatNLNormOrderedMandel α β k j x =
      x * (kHypercatNorm α β k ((j + 2 * k - 2) % k) x /
          kHypercatNorm α β k ((j + k - 1) % k) x -
        kHypercatNorm α β k ((j + k - 1) % k) x / kHypercatNorm α β k j x) := by
  have hsum_full : Summable (fun n : ℕ ↦ x ^ n / hypergeomRho α β n) := by
    refine (summable_pow_mul_pow_div_hypergeomRho hα hβ 0 hx.le
      (hpq.imp id fun ⟨heq, hlt⟩ ↦ ⟨heq, (abs_lt.mp hlt).2⟩)).congr fun n ↦ ?_
    simp only [pow_zero, one_mul]
  have hF0 : 0 < kHypercatNorm α β k j x :=
    kHypercatNorm_pos hα hβ hk j hx.le (Or.inl hx) hsum_full
  have hF1 : 0 < kHypercatNorm α β k ((j + k - 1) % k) x :=
    kHypercatNorm_pos hα hβ hk ((j + k - 1) % k) hx.le (Or.inl hx) hsum_full
  rw [kHypercatNLNormOrderedMandel_apply, kHypercatNLNormOrderedVar_apply,
    kHypercatNLFactMoment2_eq_shifted_ratio hα hβ hk hjk (Or.inl hx.ne') hpq,
    kHypercatNLMean_eq_shifted_ratio hα hβ hk hjk (Or.inl hx.ne') hpq]
  have hF0_ne : kHypercatNorm α β k j x ≠ 0 := hF0.ne'
  have hF1_ne : kHypercatNorm α β k ((j + k - 1) % k) x ≠ 0 := hF1.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp; ring

/-- Unreduced shifted-index normal-ordered Mandel parameter formula for $k \ge 3$ and
$2 \le j < k$. -/
theorem kHypercatNLNormOrderedMandel_eq_literal {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j < k)
    {x : ℝ} (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatNLNormOrderedMandel α β k j x =
      x * (kHypercatNorm α β k (j - 2) x / kHypercatNorm α β k (j - 1) x -
        kHypercatNorm α β k (j - 1) x / kHypercatNorm α β k j x) := by
  rw [kHypercatNLNormOrderedMandel_eq_shifted_ratio hα hβ (by omega) hjk hx hpq,
    show (j + 2 * k - 2) % k = j - 2 by
      rw [show j + 2 * k - 2 = (j - 2) + 2 * k by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)],
    show (j + k - 1) % k = j - 1 by
      rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]

/-- Separating counterexample for true versus normal-ordered $\hat{n}_f$ variance: for
Susskind--Glogower ($p = 1, q = 0, \alpha = (1)$) at $k = 3, j = 2, x = 1/2$ ($z = 1/\sqrt{2}$),
the true deformed number-operator variance is $\mathrm{Var}(\hat{n}_f) = 0$ (and Mandel
parameter $-1$), whereas the normal-ordered variance and Mandel parameter equal $1$ and $0$. -/
theorem susskindGlogower_k3_j2_nlVar_ne_normOrdered :
    kHypercatNLMean ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 1 ∧
      kHypercatNLVar ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 0 ∧
      kHypercatNLNormOrderedVar ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 1 ∧
      kHypercatNLMandel ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = -1 ∧
      kHypercatNLNormOrderedMandel ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 0 ∧
      kHypercatNLVar ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) ≠
        kHypercatNLNormOrderedVar ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) := by
  have hα : ∀ i : Fin 1, 0 < (![(1 : ℝ)] i) := Fin.forall_fin_one.mpr zero_lt_one
  have hβ : ∀ l : Fin 0, 0 < (![] : Fin 0 → ℝ) l := fun l ↦ l.elim0
  have hpq : 1 < 0 + 1 ∨ (1 = 0 + 1 ∧ |(1 / 2 : ℝ)| < 1) := Or.inr ⟨rfl, by norm_num⟩
  have hnorm_j : ∀ j < 3, kHypercatNorm ![1] (![] : Fin 0 → ℝ) 3 j (1 / 2) =
      (1 / 2 : ℝ) ^ j / (1 - (1 / 2 : ℝ) ^ 3) := fun j _ ↦
    susskindGlogower_kHypercatNorm_eq_div (k := 3) (by decide) j (by norm_num) (by norm_num)
  have hmean : kHypercatNLMean ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 1 := by
    rw [kHypercatNLMean_eq_shifted_ratio hα hβ (by decide) (by decide) (Or.inl (by norm_num)) hpq,
      show (2 + 3 - 1) % 3 = 1 from rfl, hnorm_j 1 (by decide), hnorm_j 2 (by decide)]
    norm_num
  have hnorm_ord_mandel : kHypercatNLNormOrderedMandel ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 0 := by
    rw [kHypercatNLNormOrderedMandel_eq_literal hα hβ le_rfl le_rfl (by decide)
        (by norm_num) hpq,
      hnorm_j 0 (by decide), hnorm_j 1 (by decide), hnorm_j 2 (by decide)]
    norm_num
  have hnorm_ord_var : kHypercatNLNormOrderedVar ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 1 := by
    have hm := hnorm_ord_mandel
    rw [kHypercatNLNormOrderedMandel_apply, hmean, sub_div, div_one, div_one, sub_eq_zero] at hm
    exact hm
  have hsg_w : ∀ n : ℕ, deformedNumberWeight ![1] (![] : Fin 0 → ℝ) (n * 3 + 2) = 1 := fun n ↦ by
    have hn : 1 ≤ n * 3 + 2 := by omega
    rw [deformedNumberWeight_apply, hypergeomDeformation_susskindGlogower hn, one_div, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ((n * 3 + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hm2 : kHypercatNLSecondMoment ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 1 := by
    rw [kHypercatNLSecondMoment_apply]
    simp_rw [hsg_w, one_pow, one_mul]
    have hpos : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n * 3) /
        hypergeomRho ![1] (![] : Fin 0 → ℝ) (n * 3 + 2)) ≠ 0 := by
      have hp := kHypercatNorm_unshifted_pos hα hβ (by decide : 1 ≤ 3) 2 (by norm_num) hpq
      exact hp.ne'
    exact div_self hpos
  have hvar : kHypercatNLVar ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = 0 := by
    rw [kHypercatNLVar_apply, hm2, hmean]; norm_num
  have hmandel : kHypercatNLMandel ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) = -1 := by
    rw [kHypercatNLMandel_apply, hvar, hmean]; norm_num
  refine ⟨hmean, hvar, hnorm_ord_var, hmandel, hnorm_ord_mandel, ?_⟩
  rw [hvar, hnorm_ord_var]; norm_num

/-- Hilbert-space `fNumberOp` witness separating true operator variance from the normal-ordered
variance on `BosonicFockSpace` for Susskind--Glogower ($k = 3, j = 2, z = 1/\sqrt{2}$):
$\|\hat{n}_f \psi\|^2 - \langle \psi \mid \hat{n}_f \psi\rangle^2 = 0 \ne 1$. -/
theorem susskindGlogower_k3_j2_fNumberOp_var_ne_normOrdered :
    let ψ := kHypercat ![1] (![] : Fin 0 → ℝ) 3 2 ((Real.sqrt (1 / 2) : ℝ) : ℂ)
    let f : ℕ → ℂ := fun m ↦ (hypergeomDeformation ![1] (![] : Fin 0 → ℝ) m : ℂ)
    let hα : ∀ i : Fin 1, 0 < (![(1 : ℝ)] i) := Fin.forall_fin_one.mpr zero_lt_one
    let hβ : ∀ l : Fin 0, 0 < (![] : Fin 0 → ℝ) l := fun l ↦ l.elim0
    let hz : ((Real.sqrt (1 / 2) : ℝ) : ℂ) ≠ 0 ∨ 2 = 0 := Or.inl (by
      rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by norm_num)).ne')
    let hz_dom : 1 < 0 + 1 ∨ (1 = 0 + 1 ∧ ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ < 1) :=
      Or.inr ⟨rfl, by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos]
        norm_num⟩
    let hdomN := kHypercat_mem_fNumberOp_domain hα hβ (by decide : 1 ≤ 3) (by decide : 2 < 3) hz
      hz_dom
    ‖fNumberOp f ⟨ψ, hdomN⟩‖ ^ 2 - (⟪ψ, fNumberOp f ⟨ψ, hdomN⟩⟫_ℂ).re ^ 2 = 0 ∧
      ‖fNumberOp f ⟨ψ, hdomN⟩‖ ^ 2 - (⟪ψ, fNumberOp f ⟨ψ, hdomN⟩⟫_ℂ).re ^ 2 ≠
        kHypercatNLNormOrderedVar ![1] (![] : Fin 0 → ℝ) 3 2 (1 / 2) := by
  intro ψ f hα hβ hz hz_dom hdomN
  have hsq : ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hm2 := norm_sq_fNumberOp_kHypercat hα hβ (by decide : 1 ≤ 3) (by decide : 2 < 3) hz hz_dom
  have hm1 := inner_fNumberOp_kHypercat hα hβ (by decide : 1 ≤ 3) (by decide : 2 < 3) hz hz_dom
  change ‖fNumberOp f ⟨ψ, hdomN⟩‖ ^ 2 = kHypercatNLSecondMoment ![1] ![] 3 2 _ at hm2
  change ⟪ψ, fNumberOp f ⟨ψ, hdomN⟩⟫_ℂ = (kHypercatNLMean ![1] ![] 3 2 _ : ℂ) at hm1
  rw [hm2, hm1, Complex.ofReal_re, hsq, ← kHypercatNLVar_apply]
  exact ⟨susskindGlogower_k3_j2_nlVar_ne_normOrdered.2.1,
    susskindGlogower_k3_j2_nlVar_ne_normOrdered.2.2.2.2.2⟩

end Papers.arxiv_1910_08180
end
