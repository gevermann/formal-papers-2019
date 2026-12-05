module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinfa Cheng, "On the Definitions of
   Fractional Sum and Difference on Non-uniform Lattices", arXiv:1910.05130 (v1),
   https://arxiv.org/abs/1910.05130. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.QCalculus.QGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Contour.Residue.Quotient

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Symmetric $q$-Numbers, Modified $q$-Gamma Function, and Pole Residues

Foundational special-function infrastructure for non-uniform lattice fractional calculus under
standard Lean axioms:

1. **Symmetric $q$-numbers and factorials**: `symQNum`, `symQPochhammer`, and `symQFactorial`,
   with algebraic shift identities, exact vanishing characterizations, entire analyticity, and the
   limit $\mu / [\mu]_q \to (q^{1/2} - q^{-1/2}) / \log q$ as $\mu \to 0$.
2. **Global meromorphic theory of `QCalculus.qGamma`**: exact characterization of the zeros of
   `TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)`, the generalized functional equation
   `qGamma_add_one_of_cpow_ne_one` holding wherever $q^z \ne 1$, analyticity away from the pole
   lattice (`analyticAt_qGamma`), and global meromorphy on $\mathbb{C}$ (`meromorphicAt_qGamma`).
3. **Modified $q$-Gamma function**: `modQGamma q s = q^{-(s-1)(s-2)/4} Γ_q(s)`, with unit
   evaluations, symmetric functional equation, factorial agreement at positive integers,
   nonvanishing, global meromorphy, and shifted Pochhammer-ratio identities.
4. **Simple-pole orders and residues at $-k$ ($k \in \mathbb{N}$)**: global meromorphy, simple-pole
   order $-1$, and exact residues at $s = -k$ for `Complex.Gamma`, `QCalculus.qGamma`, and
   `modQGamma`, plus classical Gamma Pochhammer-ratio identities and concrete witnesses.

## Main declarations

* `Papers.«arxiv-1910.05130».symQNum`, `Papers.«arxiv-1910.05130».symQPochhammer`,
  `Papers.«arxiv-1910.05130».symQFactorial`.
* `Papers.«arxiv-1910.05130».qPochhammerInf_cpow_eq_zero_iff`,
  `Papers.«arxiv-1910.05130».qGamma_add_one_of_cpow_ne_one`,
  `Papers.«arxiv-1910.05130».analyticAt_qGamma`,
  `Papers.«arxiv-1910.05130».meromorphicAt_qGamma`.
* `Papers.«arxiv-1910.05130».modQGamma`, `Papers.«arxiv-1910.05130».modQGamma_one`,
  `Papers.«arxiv-1910.05130».modQGamma_two`, `Papers.«arxiv-1910.05130».modQGamma_add_one`,
  `Papers.«arxiv-1910.05130».modQGamma_natCast_add_one`,
  `Papers.«arxiv-1910.05130».modQGamma_add_one_div_modQGamma_sub_nat`,
  `Papers.«arxiv-1910.05130».analyticAt_modQGamma`,
  `Papers.«arxiv-1910.05130».meromorphicAt_modQGamma`.
* `Papers.«arxiv-1910.05130».meromorphicAt_Gamma`,
  `Papers.«arxiv-1910.05130».residue_Gamma_neg_nat`,
  `Papers.«arxiv-1910.05130».meromorphicOrderAt_Gamma_neg_nat`,
  `Papers.«arxiv-1910.05130».residue_qGamma_neg_nat`,
  `Papers.«arxiv-1910.05130».meromorphicOrderAt_qGamma_neg_nat`,
  `Papers.«arxiv-1910.05130».residue_modQGamma_neg_nat`,
  `Papers.«arxiv-1910.05130».meromorphicOrderAt_modQGamma_neg_nat`,
  `Papers.«arxiv-1910.05130».Gamma_add_one_div_Gamma_sub_nat`,
  `Papers.«arxiv-1910.05130».Gamma_add_one_div_Gamma_sub_nat_ofReal`,
  `Papers.«arxiv-1910.05130».Gamma_add_one_div_Gamma_sub_nat_ofReal_eq_prod`.

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Definition 7 (`\label{def7}`), Eq. `\eqref{gammaq}`: `modQGamma`, `QCalculus.qGamma`.
  - Definition 8 (`\label{def8}`), Eq. `\eqref{muq}`: `symQNum`, `symQPochhammer`,
    `symQFactorial`.
  - Section 3 (`\label{maindef1}`): `modQGamma_one`, `modQGamma_two`, `modQGamma_add_one`.
  - Section 7 (proof of `\label{complexdef2}`): `residue_Gamma_neg_nat`,
    `residue_modQGamma_neg_nat`, `Gamma_add_one_div_Gamma_sub_nat`,
    `modQGamma_add_one_div_modQGamma_sub_nat`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1910_05130

open Filter Finset
open scoped Topology

/-! ### Private exponential and analyticity helpers -/

private lemma cpow_ofReal_eq_exp {q : ℝ} (hq0 : 0 < q) (w : ℂ) :
    (q : ℂ) ^ w = Complex.exp ((Real.log q : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.ofReal_log hq0.le]

private lemma differentiable_cpow_ofReal {q : ℝ} (hq0 : 0 < q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (fun z : ℂ ↦ (q : ℂ) ^ (f z)) := by
  have heq : (fun z : ℂ ↦ (q : ℂ) ^ (f z)) =
      fun z : ℂ ↦ Complex.exp ((Real.log q : ℂ) * f z) :=
    funext fun z ↦ cpow_ofReal_eq_exp hq0 (f z)
  rw [heq]
  exact ((differentiable_const (Real.log q : ℂ)).mul hf).cexp

private lemma meromorphicOrderAt_eq_neg_one_of_residue_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hres : TauCeti.Contour.residue f z₀ ≠ 0) : meromorphicOrderAt f z₀ = -1 := by
  rcases eq_or_ne (meromorphicOrderAt f z₀) ⊤ with htop | hne
  · exact absurd (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
      (by rw [htop]; exact le_top)) hres
  · lift meromorphicOrderAt f z₀ to ℤ using hne with m hm
    have hm_ge : (-1 : ℤ) ≤ m := by exact_mod_cast hord
    have hm_lt : m < 0 := by
      by_contra hge; push Not at hge
      exact hres (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
        (by rw [← hm]; exact_mod_cast hge))
    have hm1 : m = -1 := by omega
    rw [hm1]; rfl

private lemma tendsto_add_const_nhdsNE (z₀ c : ℂ) :
    Tendsto (fun z : ℂ ↦ z + c) (𝓝[≠] z₀) (𝓝[≠] (z₀ + c)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((continuous_add_const c).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact add_left_injective c |>.ne hz

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma two_mul_nat_mul_pred_div_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma two_mul_nat_mul_succ_div_two (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-! ### Symmetric $q$-numbers, symmetric $q$-Pochhammer symbols, and factorials -/

section SymQ

/-- The symmetric $q$-number $[\mu]_q = \frac{q^{\mu / 2} - q^{-\mu / 2}}{q^{1/2} - q^{-1/2}}$. -/
noncomputable def symQNum (q : ℝ) (μ : ℂ) : ℂ :=
  ((q : ℂ) ^ (μ / 2) - (q : ℂ) ^ (-μ / 2)) /
    ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)))

/-- Defining quotient formula for `symQNum`. -/
theorem symQNum_def (q : ℝ) (μ : ℂ) :
    symQNum q μ =
      ((q : ℂ) ^ (μ / 2) - (q : ℂ) ^ (-μ / 2)) /
        ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) := rfl

/-- Evaluation $[0]_q = 0$. -/
@[simp, grind =] theorem symQNum_zero (q : ℝ) : symQNum q 0 = 0 := by simp [symQNum_def]

/-- Oddness $[-\mu]_q = -[\mu]_q$ of symmetric $q$-numbers. -/
@[simp, grind =] theorem symQNum_neg (q : ℝ) (μ : ℂ) : symQNum q (-μ) = -symQNum q μ := by
  rw [symQNum_def, symQNum_def, neg_neg, neg_div, ← neg_sub, neg_div]

/-- Nonvanishing of $q^{1/2} - q^{-1/2}$ for $0 < q$ and $q \ne 1$. -/
theorem symQNum_denom_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  intro h
  have heq : (q : ℂ) ^ (1 / 2 : ℂ) = (q : ℂ) ^ (-(1 / 2 : ℂ)) := sub_eq_zero.mp h
  have hsq : (q : ℂ) = 1 := by
    calc (q : ℂ) = (q : ℂ) ^ ((1 / 2 : ℂ) + (1 / 2 : ℂ)) := by norm_num
      _ = (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (1 / 2 : ℂ) := Complex.cpow_add _ _ hq_ne
      _ = (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (-(1 / 2 : ℂ)) := by rw [← heq]
      _ = (q : ℂ) ^ ((1 / 2 : ℂ) + (-(1 / 2 : ℂ))) := (Complex.cpow_add _ _ hq_ne).symm
      _ = 1 := by simp
  exact hq1 (Complex.ofReal_inj.mp hsq)

/-- Unit evaluation $[1]_q = 1$ for $0 < q$ and $q \ne 1$. -/
theorem symQNum_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) : symQNum q 1 = 1 := by
  rw [symQNum_def, show -(1 : ℂ) / 2 = -(1 / 2 : ℂ) by ring]
  exact div_self (symQNum_denom_ne_zero hq0 hq1)

/-- Bridge $[\mu]_q = q^{-(\mu - 1)/2} \frac{1 - q^\mu}{1 - q}$ for $0 < q$. -/
theorem symQNum_eq_cpow_mul_div {q : ℝ} (hq0 : 0 < q) (μ : ℂ) :
    symQNum q μ = (q : ℂ) ^ (-(μ - 1) / 2) * ((1 - (q : ℂ) ^ μ) / (1 - (q : ℂ))) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hnum : (q : ℂ) ^ (μ / 2) - (q : ℂ) ^ (-μ / 2) =
      -((q : ℂ) ^ (-μ / 2) * (1 - (q : ℂ) ^ μ)) := by
    rw [mul_sub, mul_one, ← Complex.cpow_add _ _ hq_ne]
    simp only [show -μ / 2 + μ = μ / 2 by ring, neg_sub]
  have hden : (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)) =
      -((q : ℂ) ^ (-(1 / 2 : ℂ)) * (1 - (q : ℂ))) := by
    have hmul : (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
      conv_lhs => rhs; rw [← Complex.cpow_one (q : ℂ)]
      rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    rw [mul_sub, mul_one, hmul, neg_sub]
  have hpow : (q : ℂ) ^ (-μ / 2) / (q : ℂ) ^ (-(1 / 2 : ℂ)) = (q : ℂ) ^ (-(μ - 1) / 2) := by
    rw [← Complex.cpow_sub _ _ hq_ne]; congr 1; ring
  rw [symQNum_def, hnum, hden, neg_div_neg_eq, ← div_mul_div_comm, hpow]

/-- Natural-number bridge $[n]_q = q^{-(n-1)/2} [n]_q^{\mathrm{std}}$ for $0 < q$ and
$q \ne 1$. -/
theorem symQNum_natCast_eq_cpow_mul_qInt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    symQNum q (n : ℂ) = (q : ℂ) ^ (-((n : ℂ) - 1) / 2) * QAnalogue.qInt (q : ℂ) n := by
  rw [symQNum_eq_cpow_mul_div hq0, Complex.cpow_natCast,
    ← QCalculus.qInt_eq_one_sub_pow_div (Complex.ofReal_ne_one.mpr hq1)]

/-- Addition identity $[\mu + \nu]_q = q^{\nu/2} [\mu]_q + q^{-\mu/2} [\nu]_q$ for $0 < q$. -/
theorem symQNum_add {q : ℝ} (hq0 : 0 < q) (μ ν : ℂ) :
    symQNum q (μ + ν) =
      (q : ℂ) ^ (ν / 2) * symQNum q μ + (q : ℂ) ^ (-μ / 2) * symQNum q ν := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [symQNum_def, symQNum_def, symQNum_def, mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1
  rw [mul_sub, mul_sub, ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne,
    ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne,
    show ν / 2 + μ / 2 = (μ + ν) / 2 by ring, show ν / 2 + -μ / 2 = -μ / 2 + ν / 2 by ring,
    show -μ / 2 + -ν / 2 = -(μ + ν) / 2 by ring]
  ring

/-- Dual addition identity $[\mu + \nu]_q = q^{-\nu/2} [\mu]_q + q^{\mu/2} [\nu]_q$ for
$0 < q$. -/
theorem symQNum_add' {q : ℝ} (hq0 : 0 < q) (μ ν : ℂ) :
    symQNum q (μ + ν) =
      (q : ℂ) ^ (-ν / 2) * symQNum q μ + (q : ℂ) ^ (μ / 2) * symQNum q ν := by
  rw [add_comm μ ν, symQNum_add hq0 ν μ, add_comm]

/-- Subtraction identity $[\mu - \nu]_q = q^{-\nu/2} [\mu]_q - q^{-\mu/2} [\nu]_q$ for
$0 < q$. -/
theorem symQNum_sub {q : ℝ} (hq0 : 0 < q) (μ ν : ℂ) :
    symQNum q (μ - ν) =
      (q : ℂ) ^ (-ν / 2) * symQNum q μ - (q : ℂ) ^ (-μ / 2) * symQNum q ν := by
  rw [sub_eq_add_neg, symQNum_add hq0 μ (-ν), symQNum_neg, mul_neg, ← sub_eq_add_neg]

/-- Dual subtraction identity $[\mu - \nu]_q = q^{\nu/2} [\mu]_q - q^{\mu/2} [\nu]_q$ for
$0 < q$. -/
theorem symQNum_sub' {q : ℝ} (hq0 : 0 < q) (μ ν : ℂ) :
    symQNum q (μ - ν) =
      (q : ℂ) ^ (ν / 2) * symQNum q μ - (q : ℂ) ^ (μ / 2) * symQNum q ν := by
  rw [sub_eq_add_neg, symQNum_add' hq0 μ (-ν), symQNum_neg, neg_neg, mul_neg, ← sub_eq_add_neg]

/-- Exact period-lattice characterization of $q^w = 1$ for $0 < q$ and $q \ne 1$. -/
theorem cpow_eq_one_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (w : ℂ) :
    (q : ℂ) ^ w = 1 ↔ ∃ m : ℤ, w = (2 * Real.pi * Complex.I / Real.log q) * (m : ℂ) := by
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1)
  rw [cpow_ofReal_eq_exp hq0 w, Complex.exp_eq_one_iff]
  refine exists_congr fun m ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdiv := congrArg (· / (Real.log q : ℂ)) h
    rw [mul_div_cancel_left₀ _ hlog] at hdiv; rw [hdiv]; ring
  · rw [h]; field_simp [hlog]

/-- Real specialization: for $0 < q$, $q \ne 1$, and $x \in \mathbb{R}$, $q^x = 1 \iff x = 0$. -/
theorem cpow_ofReal_eq_one_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x : ℝ) :
    (q : ℂ) ^ (x : ℂ) = 1 ↔ x = 0 := by
  rw [cpow_eq_one_iff hq0 hq1 (x : ℂ)]
  constructor
  · rintro ⟨m, hm⟩
    have him := congrArg Complex.im hm
    have hlog := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1
    have hcast : 2 * (Real.pi : ℂ) * Complex.I / (Real.log q : ℂ) * (m : ℂ) =
        ((2 * Real.pi / Real.log q * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im] at him
    rcases mul_eq_zero.mp him.symm with h0 | hm0
    · exfalso; exact (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlog) h0
    · rw [Int.cast_eq_zero.mp hm0, Int.cast_zero, mul_zero] at hm
      exact Complex.ofReal_eq_zero.mp hm
  · rintro rfl; exact ⟨0, by simp⟩

/-- Exact characterization $[\mu]_q = 0 \iff q^\mu = 1$ for $0 < q$ and $q \ne 1$. -/
theorem symQNum_eq_zero_iff_cpow_eq_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (μ : ℂ) :
    symQNum q μ = 0 ↔ (q : ℂ) ^ μ = 1 := by
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1).symm
  have hpow_ne : (q : ℂ) ^ (-(μ - 1) / 2) ≠ 0 := by
    rw [cpow_ofReal_eq_exp hq0]; exact Complex.exp_ne_zero _
  rw [symQNum_eq_cpow_mul_div hq0 μ, mul_eq_zero, or_iff_right hpow_ne, div_eq_zero_iff,
    or_iff_left h1q_ne, sub_eq_zero, eq_comm]

/-- Nonvanishing criterion $[\mu]_q \ne 0 \iff q^\mu \ne 1$ for $0 < q$ and $q \ne 1$. -/
theorem symQNum_ne_zero_iff_cpow_ne_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (μ : ℂ) :
    symQNum q μ ≠ 0 ↔ (q : ℂ) ^ μ ≠ 1 :=
  not_congr (symQNum_eq_zero_iff_cpow_eq_one hq0 hq1 μ)

/-- Exact zero-locus characterization of $[\mu]_q$ for $0 < q$ and $q \ne 1$. -/
theorem symQNum_eq_zero_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (μ : ℂ) :
    symQNum q μ = 0 ↔ ∃ m : ℤ, μ = (2 * Real.pi * Complex.I / Real.log q) * (m : ℂ) :=
  (symQNum_eq_zero_iff_cpow_eq_one hq0 hq1 μ).trans (cpow_eq_one_iff hq0 hq1 μ)

/-- Nonvanishing of $[x]_q$ for nonzero real $x$ when $0 < q$ and $q \ne 1$. -/
theorem symQNum_ofReal_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {x : ℝ} (hx : x ≠ 0) :
    symQNum q (x : ℂ) ≠ 0 :=
  (symQNum_ne_zero_iff_cpow_ne_one hq0 hq1 (x : ℂ)).mpr
    (mt (cpow_ofReal_eq_one_iff hq0 hq1 x).mp hx)

/-- Nonvanishing $[n + 1]_q \ne 0$ for every $n \in \mathbb{N}$ when $0 < q$ and $q \ne 1$. -/
theorem symQNum_natCast_succ_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    symQNum q ((n + 1 : ℕ) : ℂ) ≠ 0 := by
  simpa using symQNum_ofReal_ne_zero hq0 hq1
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℝ) ≠ 0)

/-- Nonvanishing $[n]_q \ne 0$ for every nonzero $n \in \mathbb{Z}$ when $0 < q$ and $q \ne 1$. -/
theorem symQNum_intCast_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    symQNum q (n : ℂ) ≠ 0 := by
  simpa using symQNum_ofReal_ne_zero hq0 hq1 (Int.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)

/-- Entire differentiability of $\mu \mapsto [\mu]_q$ on $\mathbb{C}$ for $0 < q$. -/
theorem differentiable_symQNum {q : ℝ} (hq0 : 0 < q) : Differentiable ℂ (symQNum q) := by
  have h1 : Differentiable ℂ (fun μ : ℂ ↦ (q : ℂ) ^ (μ / 2)) :=
    differentiable_cpow_ofReal hq0 (differentiable_id.div_const 2)
  have h2 : Differentiable ℂ (fun μ : ℂ ↦ (q : ℂ) ^ (-μ / 2)) :=
    differentiable_cpow_ofReal hq0 (differentiable_id.fun_neg.div_const 2)
  exact (h1.fun_sub h2).div_const _

/-- Analyticity of $\mu \mapsto [\mu]_q$ at every $\mu \in \mathbb{C}$ for $0 < q$. -/
theorem analyticAt_symQNum {q : ℝ} (hq0 : 0 < q) (μ : ℂ) : AnalyticAt ℂ (symQNum q) μ :=
  (differentiable_symQNum hq0).analyticAt μ

/-- Derivative of $\mu \mapsto [\mu]_q$ at $\mu = 0$ for $0 < q$. -/
theorem hasDerivAt_symQNum_zero {q : ℝ} (hq0 : 0 < q) :
    HasDerivAt (symQNum q)
      ((Real.log q : ℂ) / ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)))) 0 := by
  have hd1 : HasDerivAt (fun μ : ℂ ↦ (q : ℂ) ^ (μ / 2)) ((Real.log q : ℂ) / 2) 0 := by
    rw [show (fun μ : ℂ ↦ (q : ℂ) ^ (μ / 2)) =
        fun μ ↦ Complex.exp (((Real.log q : ℂ) / 2) * μ) from
      funext fun μ ↦ by rw [cpow_ofReal_eq_exp hq0]; congr 1; ring]
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((Real.log q : ℂ) / 2)).cexp
  have hd2 : HasDerivAt (fun μ : ℂ ↦ (q : ℂ) ^ (-μ / 2)) (-(Real.log q : ℂ) / 2) 0 := by
    rw [show (fun μ : ℂ ↦ (q : ℂ) ^ (-μ / 2)) =
        fun μ ↦ Complex.exp ((-(Real.log q : ℂ) / 2) * μ) from
      funext fun μ ↦ by rw [cpow_ofReal_eq_exp hq0]; congr 1; ring]
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(Real.log q : ℂ) / 2)).cexp
  have hsub : HasDerivAt (fun μ : ℂ ↦ (q : ℂ) ^ (μ / 2) - (q : ℂ) ^ (-μ / 2))
      (Real.log q : ℂ) 0 := by
    simpa only [sub_neg_eq_add, neg_div, add_halves] using hd1.fun_sub hd2
  exact hsub.div_const _

/-- Limit $\lim_{\mu \to 0} \frac{\mu}{[\mu]_q} = \frac{q^{1/2} - q^{-1/2}}{\log q}$ for
$0 < q$ and $q \ne 1$. -/
theorem tendsto_div_symQNum_nhds_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    Tendsto (fun μ : ℂ ↦ μ / symQNum q μ) (𝓝[≠] 0)
      (𝓝 (((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ))) := by
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1)
  have hinv := (hasDerivAt_symQNum_zero hq0).tendsto_slope.inv₀
    (div_ne_zero hlog (symQNum_denom_ne_zero hq0 hq1))
  rw [inv_div] at hinv
  refine hinv.congr' (Eventually.of_forall fun μ ↦ ?_)
  rw [slope_def_field, symQNum_zero, sub_zero, sub_zero, inv_div]

/-- The symmetric $q$-Pochhammer symbol $([\mu]_q)_k = \prod_{j=0}^{k-1} [\mu + j]_q$. -/
noncomputable def symQPochhammer (q : ℝ) (μ : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, symQNum q (μ + j)

/-- The symmetric $q$-factorial $[k]_q! = \prod_{j=0}^{k-1} [j + 1]_q = ([1]_q)_k$. -/
noncomputable def symQFactorial (q : ℝ) (k : ℕ) : ℂ := symQPochhammer q 1 k

/-- Defining finite-product formula for `symQPochhammer`. -/
theorem symQPochhammer_def (q : ℝ) (μ : ℂ) (k : ℕ) :
    symQPochhammer q μ k = ∏ j ∈ Finset.range k, symQNum q (μ + j) := rfl

/-- At length `0`, `symQPochhammer q μ 0 = 1`. -/
@[simp, grind =] theorem symQPochhammer_zero (q : ℝ) (μ : ℂ) : symQPochhammer q μ 0 = 1 := by
  simp [symQPochhammer_def]

/-- At length `1`, `symQPochhammer q μ 1 = symQNum q μ`. -/
@[simp, grind =] theorem symQPochhammer_one (q : ℝ) (μ : ℂ) :
    symQPochhammer q μ 1 = symQNum q μ := by simp [symQPochhammer_def]

/-- Rightward recurrence $([\mu]_q)_{k+1} = ([\mu]_q)_k [\mu + k]_q$. -/
theorem symQPochhammer_succ (q : ℝ) (μ : ℂ) (k : ℕ) :
    symQPochhammer q μ (k + 1) = symQPochhammer q μ k * symQNum q (μ + k) := by
  rw [symQPochhammer_def, symQPochhammer_def, Finset.prod_range_succ]

/-- Leftward shift recurrence $([\mu]_q)_{k+1} = [\mu]_q ([\mu + 1]_q)_k$. -/
theorem symQPochhammer_succ_left (q : ℝ) (μ : ℂ) (k : ℕ) :
    symQPochhammer q μ (k + 1) = symQNum q μ * symQPochhammer q (μ + 1) k := by
  rw [symQPochhammer_def, symQPochhammer_def, Finset.prod_range_succ', Nat.cast_zero, add_zero,
    mul_comm]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring_nf

/-- Addition law $([\mu]_q)_{m+n} = ([\mu]_q)_m ([\mu + m]_q)_n$. -/
theorem symQPochhammer_add (q : ℝ) (μ : ℂ) (m n : ℕ) :
    symQPochhammer q μ (m + n) = symQPochhammer q μ m * symQPochhammer q (μ + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, symQPochhammer_succ, ih, symQPochhammer_succ, mul_assoc, Nat.cast_add,
      add_assoc]

/-- Truncation vanishing $([0]_q)_{k+1} = 0$. -/
@[simp, grind =] theorem symQPochhammer_zero_left (q : ℝ) (k : ℕ) :
    symQPochhammer q 0 (k + 1) = 0 := by rw [symQPochhammer_succ_left, symQNum_zero, zero_mul]

/-- Truncation vanishing $([-n]_q)_k = 0$ for $n < k$. -/
theorem symQPochhammer_neg_nat_of_lt (q : ℝ) {n k : ℕ} (hnk : n < k) :
    symQPochhammer q (-(n : ℂ)) k = 0 := by
  rw [symQPochhammer_def]; exact Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)

/-- Nonvanishing of `symQPochhammer q μ k` when $q^{\mu + j} \ne 1$ for all $j < k$. -/
theorem symQPochhammer_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {μ : ℂ} {k : ℕ}
    (h : ∀ j < k, (q : ℂ) ^ (μ + j) ≠ 1) : symQPochhammer q μ k ≠ 0 := by
  rw [symQPochhammer_def]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
    (symQNum_ne_zero_iff_cpow_ne_one hq0 hq1 (μ + j)).mpr (h j (Finset.mem_range.mp hj))

/-- Reflection identity $([-\alpha]_q)_k = (-1)^k \prod_{j=0}^{k-1} [\alpha - j]_q$. -/
theorem symQPochhammer_neg (q : ℝ) (α : ℂ) (k : ℕ) :
    symQPochhammer q (-α) k = (-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, symQNum q (α - j) := by
  rw [symQPochhammer_def]
  have hterm : ∀ j ∈ Finset.range k, symQNum q (-α + j) = (-1 : ℂ) * symQNum q (α - j) :=
    fun j _ ↦ by rw [show -α + (j : ℂ) = -(α - (j : ℂ)) by ring, symQNum_neg, neg_one_mul]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Shift-reflection identity $([\alpha + 1 - k]_q)_k = (-1)^k ([-\alpha]_q)_k$. -/
theorem symQPochhammer_add_one_sub (q : ℝ) (α : ℂ) (k : ℕ) :
    symQPochhammer q (α + 1 - k) k = (-1 : ℂ) ^ k * symQPochhammer q (-α) k := by
  rw [symQPochhammer_neg, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num,
    one_pow, one_mul, symQPochhammer_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)),
    Nat.cast_sub (by have := Finset.mem_range.mp hj; omega), Nat.cast_one]
  congr 1; ring

/-- Defining expansion of `symQFactorial`. -/
theorem symQFactorial_def (q : ℝ) (k : ℕ) : symQFactorial q k = symQPochhammer q 1 k := rfl

/-- At `0`, $[0]_q! = 1$. -/
@[simp, grind =] theorem symQFactorial_zero (q : ℝ) : symQFactorial q 0 = 1 :=
  symQPochhammer_zero q 1

/-- At `1`, $[1]_q! = 1$ for $0 < q$ and $q \ne 1$. -/
theorem symQFactorial_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) : symQFactorial q 1 = 1 := by
  rw [symQFactorial_def, symQPochhammer_one, symQNum_one hq0 hq1]

/-- Factorial recurrence $[k + 1]_q! = [k]_q! [k + 1]_q$. -/
theorem symQFactorial_succ (q : ℝ) (k : ℕ) :
    symQFactorial q (k + 1) = symQFactorial q k * symQNum q ((k + 1 : ℕ) : ℂ) := by
  rw [symQFactorial_def, symQPochhammer_succ, ← symQFactorial_def]
  congr 2; push_cast; ring

/-- Nonvanishing $[k]_q! \ne 0$ for all $k \in \mathbb{N}$ when $0 < q$ and $q \ne 1$. -/
theorem symQFactorial_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (k : ℕ) :
    symQFactorial q k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [symQFactorial_succ]
    exact mul_ne_zero ih (symQNum_natCast_succ_ne_zero hq0 hq1 k)

/-- Negative-integer symmetric Pochhammer evaluation $([-k]_q)_k = (-1)^k [k]_q!$. -/
theorem symQPochhammer_neg_nat_self (q : ℝ) (k : ℕ) :
    symQPochhammer q (-k : ℂ) k = (-1 : ℂ) ^ k * symQFactorial q k := by
  have h := symQPochhammer_add_one_sub q (k : ℂ) k
  rw [show (k : ℂ) + 1 - (k : ℂ) = 1 by ring, ← symQFactorial_def] at h
  have h' := congrArg ((-1 : ℂ) ^ k * ·) h
  rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul] at h'
  exact h'.symm

/-- Bridge $[k]_q! = q^{-k(k-1)/4} [k]_q^{\mathrm{std}}!$ for $0 < q$ and $q \ne 1$. -/
theorem symQFactorial_eq_cpow_mul_qFactorial {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (k : ℕ) :
    symQFactorial q k =
      (q : ℂ) ^ (-((k * (k - 1) / 2 : ℕ) : ℂ) / 2) * QAnalogue.qFactorial (q : ℂ) k := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [symQFactorial_succ, ih, symQNum_natCast_eq_cpow_mul_qInt hq0 hq1 (k + 1),
      QAnalogue.qFactorial_succ]
    have hpow_nat : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      refine Nat.mul_left_cancel two_pos ?_
      rw [two_mul_nat_mul_pred_div_two (k + 1), mul_add, two_mul_nat_mul_pred_div_two k]
      cases k with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
    have hexp :
        -((k * (k - 1) / 2 : ℕ) : ℂ) / 2 + -(((k + 1 : ℕ) : ℂ) - 1) / 2 =
          -(((k + 1) * (k + 1 - 1) / 2 : ℕ) : ℂ) / 2 := by rw [hpow_nat]; push_cast; ring
    calc _ = ((q : ℂ) ^ (-((k * (k - 1) / 2 : ℕ) : ℂ) / 2) *
              (q : ℂ) ^ (-(((k + 1 : ℕ) : ℂ) - 1) / 2)) *
              (QAnalogue.qFactorial (q : ℂ) k * QAnalogue.qInt (q : ℂ) (k + 1)) := by ring
      _ = _ := by rw [← Complex.cpow_add _ _ hq_ne, hexp]

end SymQ

/-! ### Global meromorphic API for `QCalculus.qGamma` -/

section GlobalQGamma

/-- Exact vanishing criterion $(a; q)_\infty = 0 \iff \exists k \in \mathbb{N},\; a q^k = 1$. -/
theorem qPochhammerInf_eq_zero_iff {a q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q = 0 ↔ ∃ k : ℕ, a * q ^ k = 1 := by
  constructor
  · intro h0; by_contra h; push Not at h; exact TauCeti.qPochhammerInf_ne_zero hq h h0
  · rintro ⟨k, hk⟩
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a (k + 1),
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨k, Nat.lt_succ_self k, hk⟩, zero_mul]

/-- Shift vanishing criterion $(q^z; q)_\infty = 0 \iff \exists k \in \mathbb{N},\; q^{z + k} = 1$
for $0 < q < 1$. -/
theorem qPochhammerInf_cpow_eq_zero_iff_exists_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℂ) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) = 0 ↔ ∃ k : ℕ, (q : ℂ) ^ (z + k) = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qPochhammerInf_eq_zero_iff (norm_ofReal_lt_one hq0 hq1)]
  refine exists_congr fun k ↦ ?_
  rw [← Complex.cpow_natCast (q : ℂ) k, ← Complex.cpow_add _ _ hq_ne]

/-- Exact pole-lattice characterization for $(q^z; q)_\infty = 0$ when $0 < q < 1$. -/
theorem qPochhammerInf_cpow_eq_zero_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) = 0 ↔
      ∃ k : ℕ, ∃ m : ℤ, z = -(k : ℂ) + (2 * Real.pi * Complex.I / Real.log q) * (m : ℂ) := by
  rw [qPochhammerInf_cpow_eq_zero_iff_exists_cpow hq0 hq1 z]
  refine exists_congr fun k ↦ ?_
  rw [cpow_eq_one_iff hq0 hq1.ne]
  exact exists_congr fun m ↦ eq_sub_iff_add_eq.symm.trans (by rw [sub_eq_add_neg, add_comm])

/-- Nonvanishing of $(q^z; q)_\infty$ for $0 < q < 1$ when $q^{z + k} \ne 1$ for all
$k \in \mathbb{N}$. -/
theorem qPochhammerInf_cpow_ne_zero_of_forall {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ k : ℕ, (q : ℂ) ^ (z + k) ≠ 1) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) ≠ 0 := by
  rw [ne_eq, qPochhammerInf_cpow_eq_zero_iff_exists_cpow hq0 hq1 z]; push Not; exact hz

/-- Nonvanishing of $(q^x; q)_\infty$ for real $x \notin \{0, -1, -2, \dots\}$. -/
theorem qPochhammerInf_cpow_ofReal_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ (x : ℂ)) (q : ℂ) ≠ 0 := by
  refine qPochhammerInf_cpow_ne_zero_of_forall hq0 hq1 fun k hk ↦ ?_
  have hcast : (q : ℂ) ^ ((x : ℂ) + (k : ℂ)) = (q : ℂ) ^ ((x + (k : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, cpow_ofReal_eq_one_iff hq0 hq1.ne] at hk; exact hx k (by linarith)

/-- Vanishing $(q^{-k}; q)_\infty = 0$ for every $k \in \mathbb{N}$ when $0 < q < 1$. -/
@[simp, grind =] theorem qPochhammerInf_cpow_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ (-k : ℂ)) (q : ℂ) = 0 := by
  rw [qPochhammerInf_cpow_eq_zero_iff_exists_cpow hq0 hq1]; exact ⟨k, by simp⟩

/-- Generalized functional equation
$\Gamma_q(z + 1) = \frac{1 - q^z}{1 - q}\,\Gamma_q(z)$ for $0 < q < 1$ and $q^z \ne 1$. -/
theorem qGamma_add_one_of_cpow_ne_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : (q : ℂ) ^ z ≠ 1) :
    QCalculus.qGamma q (z + 1) = ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ))) * QCalculus.qGamma q z := by
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have h1q_ne' : (1 : ℂ) - (q : ℂ) ≠ 0 := by simpa using h1q_ne
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpow : ((1 - q : ℝ) : ℂ) ^ (1 - (z + 1)) = ((1 - q : ℝ) : ℂ) ^ (1 - z) / (1 - (q : ℂ)) := by
    rw [show (1 : ℂ) - (z + 1) = (1 - z) - 1 by ring, Complex.cpow_sub _ _ h1q_ne,
      Complex.cpow_one]; push_cast; rfl
  have hqz : (q : ℂ) ^ (z + 1) = (q : ℂ) ^ z * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift (norm_ofReal_lt_one hq0 hq1) ((q : ℂ) ^ z)
  by_cases hD : TauCeti.qPochhammerInf ((q : ℂ) ^ (z + 1)) (q : ℂ) = 0
  · rw [hqz] at hD; rw [QCalculus.qGamma_def, QCalculus.qGamma_def, hqz, hshift, hD]; simp
  · rw [QCalculus.qGamma_def, QCalculus.qGamma_def, hpow, hqz, hshift]
    rw [hqz] at hD; field_simp [h1q_ne', sub_ne_zero.mpr hz.symm, hD]

/-- Nonvanishing $\Gamma_q(z) \ne 0$ for $0 < q < 1$ when $q^{z + k} \ne 1$ for all
$k \in \mathbb{N}$. -/
theorem qGamma_ne_zero_of_forall {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ k : ℕ, (q : ℂ) ^ (z + k) ≠ 1) : QCalculus.qGamma q z ≠ 0 := by
  have hq_norm := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  rw [QCalculus.qGamma_def]
  refine div_ne_zero (mul_ne_zero ?_ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm
    hq_norm)) (qPochhammerInf_cpow_ne_zero_of_forall hq0 hq1 hz)
  rw [Complex.cpow_def_of_ne_zero h1q_ne]; exact Complex.exp_ne_zero _

/-- Vanishing $\Gamma_q(-k) = 0$ at every pole $-k$ ($k \in \mathbb{N}$) for $0 < q < 1$. -/
@[simp, grind =] theorem qGamma_neg_nat_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    QCalculus.qGamma q (-k : ℂ) = 0 := by
  rw [QCalculus.qGamma_def, qPochhammerInf_cpow_neg_nat hq0 hq1 k, div_zero]

private lemma differentiable_qGamma_num {q : ℝ} (hq1 : q < 1) :
    Differentiable ℂ (fun z : ℂ ↦
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) :=
  (differentiable_cpow_ofReal (sub_pos.mpr hq1)
    (differentiable_const 1 |>.sub differentiable_id)).mul (differentiable_const _)

private lemma differentiable_qPochhammerInf_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)) :=
  (TauCeti.differentiable_qPochhammerInf_left (norm_ofReal_lt_one hq0 hq1)).comp
    (differentiable_cpow_ofReal hq0 differentiable_id)

/-- Analyticity of $z \mapsto \Gamma_q(z)$ when $q^{z + k} \ne 1$ for all $k \in \mathbb{N}$. -/
theorem analyticAt_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ k : ℕ, (q : ℂ) ^ (z + k) ≠ 1) : AnalyticAt ℂ (QCalculus.qGamma q) z :=
  (((differentiable_qGamma_num hq1).analyticAt z).div
    ((differentiable_qPochhammerInf_cpow hq0 hq1).analyticAt z)
    (qPochhammerInf_cpow_ne_zero_of_forall hq0 hq1 hz)).congr
    (Eventually.of_forall fun w ↦ (QCalculus.qGamma_def q w).symm)

/-- Complex differentiability of $z \mapsto \Gamma_q(z)$ away from the pole lattice. -/
theorem differentiableAt_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ k : ℕ, (q : ℂ) ^ (z + k) ≠ 1) : DifferentiableAt ℂ (QCalculus.qGamma q) z :=
  (analyticAt_qGamma hq0 hq1 hz).differentiableAt

/-- Continuity of $z \mapsto \Gamma_q(z)$ away from the pole lattice. -/
theorem continuousAt_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ k : ℕ, (q : ℂ) ^ (z + k) ≠ 1) : ContinuousAt (QCalculus.qGamma q) z :=
  (analyticAt_qGamma hq0 hq1 hz).continuousAt

/-- Global meromorphy of $z \mapsto \Gamma_q(z)$ on $\mathbb{C}$ for $0 < q < 1$. -/
theorem meromorphicAt_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    MeromorphicAt (QCalculus.qGamma q) z :=
  (((differentiable_qGamma_num hq1).analyticAt z).meromorphicAt.div
    ((differentiable_qPochhammerInf_cpow hq0 hq1).analyticAt z).meromorphicAt).congr
    (Eventually.of_forall fun w ↦ (QCalculus.qGamma_def q w).symm)

end GlobalQGamma

/-! ### Modified $q$-Gamma function `modQGamma` -/

section ModQGamma

/-- The modified $q$-Gamma function $[\Gamma(s)]_q = q^{-(s - 1)(s - 2)/4} \Gamma_q(s)$. -/
noncomputable def modQGamma (q : ℝ) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-(s - 1) * (s - 2) / 4) * QCalculus.qGamma q s

/-- Defining product formula for `modQGamma`. -/
theorem modQGamma_def (q : ℝ) (s : ℂ) :
    modQGamma q s = (q : ℂ) ^ (-(s - 1) * (s - 2) / 4) * QCalculus.qGamma q s := rfl

/-- Unit evaluation $[\Gamma(1)]_q = 1$ for $0 < q < 1$. -/
theorem modQGamma_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : modQGamma q 1 = 1 := by
  rw [modQGamma_def, sub_self, neg_zero, zero_mul, zero_div, Complex.cpow_zero, one_mul,
    QCalculus.qGamma_one hq0 hq1]

/-- Unit evaluation $[\Gamma(2)]_q = 1$ for $0 < q < 1$. -/
theorem modQGamma_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : modQGamma q 2 = 1 := by
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  rw [modQGamma_def, sub_self, mul_zero, zero_div, Complex.cpow_zero, one_mul,
    show (2 : ℂ) = 1 + 1 by norm_num, QCalculus.qGamma_add_one hq0 hq1 (by simp),
    QCalculus.qGamma_one hq0 hq1, Complex.cpow_one, div_self h1q_ne, mul_one]

/-- Symmetric functional equation $[\Gamma(s + 1)]_q = [s]_q [\Gamma(s)]_q$ for $0 < q < 1$
and $q^s \ne 1$. -/
theorem modQGamma_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ} (hs : (q : ℂ) ^ s ≠ 1) :
    modQGamma q (s + 1) = symQNum q s * modQGamma q s := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [modQGamma_def, modQGamma_def,
    show -((s + 1) - 1) * ((s + 1) - 2) / 4 = -(s - 1) / 2 + -(s - 1) * (s - 2) / 4 by ring,
    Complex.cpow_add _ _ hq_ne, qGamma_add_one_of_cpow_ne_one hq0 hq1 hs,
    symQNum_eq_cpow_mul_div hq0 s]
  ring

/-- Symmetric functional equation $[\Gamma(s + 1)]_q = [s]_q [\Gamma(s)]_q$ on
$\{\mathrm{Re}(s) > 0\}$. -/
theorem modQGamma_add_one_of_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : 0 < s.re) : modQGamma q (s + 1) = symQNum q s * modQGamma q s := by
  refine modQGamma_add_one hq0 hq1 fun h ↦ ?_
  have hlt : ‖(q : ℂ) ^ s‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; exact Real.rpow_lt_one hq0.le hq1 hs
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Iterated recurrence $[\Gamma(s + n)]_q = ([s]_q)_n [\Gamma(s)]_q$ for $0 < q < 1$ when
$q^{s + j} \ne 1$ for all $j < n$. -/
theorem modQGamma_add_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ} (n : ℕ)
    (hs : ∀ j < n, (q : ℂ) ^ (s + j) ≠ 1) :
    modQGamma q (s + n) = symQPochhammer q s n * modQGamma q s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      modQGamma_add_one hq0 hq1 (hs n (Nat.lt_succ_self n)),
      ih fun j hj ↦ hs j (Nat.lt_succ_of_lt hj), symQPochhammer_succ]
    ring

/-- Agreement $[\Gamma(n + 1)]_q = [n]_q!$ at positive integers for $0 < q < 1$. -/
theorem modQGamma_natCast_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    modQGamma q (n + 1 : ℕ) = symQFactorial q n := by
  have hs : ∀ j < n, (q : ℂ) ^ ((1 : ℂ) + j) ≠ 1 := fun j _ h ↦ by
    rw [show (1 : ℂ) + j = ((1 + j : ℕ) : ℂ) by push_cast; rfl] at h
    exact (by omega : 1 + j ≠ 0) (Nat.cast_eq_zero.mp
      ((cpow_ofReal_eq_one_iff hq0 hq1.ne (1 + j : ℕ)).mp h))
  have hadd := modQGamma_add_nat hq0 hq1 (s := (1 : ℂ)) n hs
  rw [add_comm (1 : ℂ) (n : ℂ), ← symQFactorial_def, modQGamma_one hq0 hq1, mul_one] at hadd
  simpa only [Nat.cast_add, Nat.cast_one] using hadd

/-- Nonvanishing $[\Gamma(s)]_q \ne 0$ for $0 < q < 1$ when $q^{s + k} \ne 1$ for all
$k \in \mathbb{N}$. -/
theorem modQGamma_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : ∀ k : ℕ, (q : ℂ) ^ (s + k) ≠ 1) : modQGamma q s ≠ 0 := by
  rw [modQGamma_def, cpow_ofReal_eq_exp hq0]
  exact mul_ne_zero (Complex.exp_ne_zero _) (qGamma_ne_zero_of_forall hq0 hq1 hs)

/-- Nonvanishing $[\Gamma(s)]_q \ne 0$ on $\{\mathrm{Re}(s) > 0\}$ for $0 < q < 1$. -/
theorem modQGamma_ne_zero_of_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : 0 < s.re) : modQGamma q s ≠ 0 := by
  refine modQGamma_ne_zero hq0 hq1 fun k h ↦ ?_
  have hlt : ‖(q : ℂ) ^ (s + k)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    refine Real.rpow_lt_one hq0.le hq1 ?_
    rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Vanishing $[\Gamma(-k)]_q = 0$ at every pole $-k$ ($k \in \mathbb{N}$) for $0 < q < 1$. -/
@[simp, grind =] theorem modQGamma_neg_nat_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    modQGamma q (-k : ℂ) = 0 := by
  rw [modQGamma_def, qGamma_neg_nat_eq_zero hq0 hq1 k, mul_zero]

private lemma differentiable_modQGamma_prefactor {q : ℝ} (hq0 : 0 < q) :
    Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-(s - 1) * (s - 2) / 4)) :=
  differentiable_cpow_ofReal hq0 <|
    (((differentiable_id.sub_const 1).neg).mul (differentiable_id.sub_const 2)).div_const 4

/-- Analyticity of $s \mapsto [\Gamma(s)]_q$ when $q^{s + k} \ne 1$ for all $k \in \mathbb{N}$. -/
theorem analyticAt_modQGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : ∀ k : ℕ, (q : ℂ) ^ (s + k) ≠ 1) : AnalyticAt ℂ (modQGamma q) s :=
  (((differentiable_modQGamma_prefactor hq0).analyticAt s).mul
    (analyticAt_qGamma hq0 hq1 hs)).congr (Eventually.of_forall fun w ↦ (modQGamma_def q w).symm)

/-- Analyticity of $s \mapsto [\Gamma(s)]_q$ on $\{\mathrm{Re}(s) > 0\}$ for $0 < q < 1$. -/
theorem analyticAt_modQGamma_of_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : 0 < s.re) : AnalyticAt ℂ (modQGamma q) s := by
  refine analyticAt_modQGamma hq0 hq1 fun k h ↦ ?_
  have hlt : ‖(q : ℂ) ^ (s + k)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    refine Real.rpow_lt_one hq0.le hq1 ?_
    rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Analyticity of $s \mapsto [\Gamma(s)]_q$ at real $x \notin \{0, -1, -2, \dots\}$. -/
theorem analyticAt_modQGamma_ofReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) : AnalyticAt ℂ (modQGamma q) (x : ℂ) := by
  refine analyticAt_modQGamma hq0 hq1 fun k hk ↦ ?_
  have hcast : (q : ℂ) ^ ((x : ℂ) + (k : ℂ)) = (q : ℂ) ^ ((x + (k : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, cpow_ofReal_eq_one_iff hq0 hq1.ne] at hk; exact hx k (by linarith)

/-- Global meromorphy of $s \mapsto [\Gamma(s)]_q$ on $\mathbb{C}$ for $0 < q < 1$. -/
theorem meromorphicAt_modQGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s : ℂ) :
    MeromorphicAt (modQGamma q) s :=
  (((differentiable_modQGamma_prefactor hq0).analyticAt s).meromorphicAt.mul
    (meromorphicAt_qGamma hq0 hq1 s)).congr (Eventually.of_forall fun w ↦ (modQGamma_def q w).symm)

/-- Shift ratio $\frac{[\Gamma(s + n)]_q}{[\Gamma(s)]_q} = ([s]_q)_n$ for $0 < q < 1$ when
$q^{s + m} \ne 1$ for all $m \in \mathbb{N}$. -/
theorem modQGamma_add_nat_div_modQGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ} (n : ℕ)
    (hs : ∀ m : ℕ, (q : ℂ) ^ (s + m) ≠ 1) :
    modQGamma q (s + n) / modQGamma q s = symQPochhammer q s n := by
  rw [modQGamma_add_nat hq0 hq1 n fun j _ ↦ hs j,
    mul_div_cancel_right₀ _ (modQGamma_ne_zero hq0 hq1 hs)]

/-- Modified $q$-Gamma ratio identity
$\frac{[\Gamma(\alpha + 1)]_q}{[\Gamma(\alpha + 1 - k)]_q} (-1)^k = ([-\alpha]_q)_k$. -/
theorem modQGamma_add_one_div_modQGamma_sub_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α : ℂ}
    {k : ℕ} (h : (∀ m : ℕ, (q : ℂ) ^ (α + 1 - k + m) ≠ 1) ∨ (∃ n : ℕ, n < k ∧ α = n)) :
    (modQGamma q (α + 1) / modQGamma q (α + 1 - k)) * (-1 : ℂ) ^ k = symQPochhammer q (-α) k := by
  rcases h with hno | ⟨n, hnk, rfl⟩
  · have heq : α + 1 = (α + 1 - k) + k := by ring
    conv_lhs => arg 1; arg 1; rw [heq]
    rw [modQGamma_add_nat_div_modQGamma hq0 hq1 k hno, symQPochhammer_add_one_sub q α k,
      mul_comm ((-1 : ℂ) ^ k), mul_assoc, ← mul_pow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, mul_one]
  · have hcast : (n : ℂ) + 1 - (k : ℂ) = -((k - 1 - n : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast, modQGamma_neg_nat_eq_zero hq0 hq1 (k - 1 - n), div_zero, zero_mul,
      symQPochhammer_neg_nat_of_lt q hnk]

/-- Real specialization of `modQGamma_add_one_div_modQGamma_sub_nat` for $\alpha \in \mathbb{R}$
with $\alpha + 1 \notin \{0, -1, -2, \dots\}$. -/
theorem modQGamma_add_one_div_modQGamma_sub_nat_ofReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℝ} (hα : ∀ m : ℕ, α + 1 ≠ -(m : ℝ)) (k : ℕ) :
    (modQGamma q ((α : ℂ) + 1) / modQGamma q ((α : ℂ) + 1 - k)) * (-1 : ℂ) ^ k =
      symQPochhammer q (-(α : ℂ)) k := by
  refine modQGamma_add_one_div_modQGamma_sub_nat hq0 hq1 ?_
  by_cases hno : ∀ m : ℕ, (q : ℂ) ^ (((α : ℂ) + 1 - k) + m) ≠ 1
  · exact Or.inl hno
  · push Not at hno; obtain ⟨m, hm⟩ := hno
    have hcast : (q : ℂ) ^ (((α : ℂ) + 1 - k) + m) =
        (q : ℂ) ^ ((α + 1 - (k : ℝ) + (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, cpow_ofReal_eq_one_iff hq0 hq1.ne] at hm
    have hmk : m < k := by
      by_contra hge; push Not at hge
      exact hα (m - k) (by rw [Nat.cast_sub hge]; linarith)
    refine Or.inr ⟨k - 1 - m, by omega, ?_⟩
    exact_mod_cast (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith :
      α = ((k - 1 - m : ℕ) : ℝ))

end ModQGamma

/-! ### Pole orders and residues of `Complex.Gamma`, `QCalculus.qGamma`, and `modQGamma` -/

section Residues

/-- Global meromorphy of `Complex.Gamma` on $\mathbb{C}$. -/
theorem meromorphicAt_Gamma (z : ℂ) : MeromorphicAt Complex.Gamma z := by
  have hinv : MeromorphicAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) z :=
    (Complex.differentiable_one_div_Gamma.analyticAt z).meromorphicAt
  have h : (fun s : ℂ ↦ ((Complex.Gamma s)⁻¹)⁻¹) = Complex.Gamma := funext fun s ↦ inv_inv _
  exact h ▸ hinv.inv

/-- Punctured-neighborhood pole limit
$\lim_{z \to -k} (z + k) \Gamma(z) = \frac{(-1)^k}{k!}$ for every $k \in \mathbb{N}$. -/
theorem tendsto_sub_mul_Gamma_neg_nat (k : ℕ) :
    Tendsto (fun z : ℂ ↦ (z - (-k : ℂ)) * Complex.Gamma z) (𝓝[≠] (-k : ℂ))
      (𝓝 ((-1 : ℂ) ^ k / (k.factorial : ℂ))) := by
  induction k with
  | zero => simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ k ih =>
    have ht := tendsto_add_const_nhdsNE (-((k + 1 : ℕ) : ℂ)) 1
    rw [show (-((k + 1 : ℕ) : ℂ)) + 1 = (-k : ℂ) by push_cast; ring] at ht
    have hden : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (-((k + 1 : ℕ) : ℂ)))
        (𝓝 (-((k + 1 : ℕ) : ℂ))) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (-((k + 1 : ℕ) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hdiv := (ih.comp ht).div hden hne
    have hlim : ((-1 : ℂ) ^ k / (k.factorial : ℂ)) / (-((k + 1 : ℕ) : ℂ)) =
        (-1 : ℂ) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp [hk1, hkfac]
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with z hz
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [Complex.Gamma_add_one z hz,
      show z - (-((k + 1 : ℕ) : ℂ)) = (z + 1) - (-k : ℂ) by push_cast; ring]
    field_simp [hz]

/-- Residue of `Complex.Gamma` at $-k$: $\mathrm{Res}_{z = -k} \Gamma(z) = \frac{(-1)^k}{k!}$. -/
theorem residue_Gamma_neg_nat (k : ℕ) :
    TauCeti.Contour.residue Complex.Gamma (-k : ℂ) = (-1 : ℂ) ^ k / (k.factorial : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_Gamma (-k : ℂ))
    (tendsto_sub_mul_Gamma_neg_nat k)

/-- Simple-pole order of `Complex.Gamma` at $-k$: $\mathrm{ord}_{-k}(\Gamma) = -1$. -/
theorem meromorphicOrderAt_Gamma_neg_nat (k : ℕ) :
    meromorphicOrderAt Complex.Gamma (-k : ℂ) = -1 := by
  refine meromorphicOrderAt_eq_neg_one_of_residue_ne_zero
    (TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
      (tendsto_sub_mul_Gamma_neg_nat k)) ?_
  rw [residue_Gamma_neg_nat]
  exact div_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)

private noncomputable def qGammaQuotNum (q : ℝ) (z : ℂ) : ℂ :=
  ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
    TauCeti.qPochhammerInf ((q : ℂ) ^ (z + 1)) (q : ℂ)

private lemma analyticAt_qGammaQuotNum_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AnalyticAt ℂ (qGammaQuotNum q) 0 := by
  have hq_norm := norm_ofReal_lt_one hq0 hq1
  have hne : TauCeti.qPochhammerInf ((q : ℂ) ^ ((0 : ℂ) + 1)) (q : ℂ) ≠ 0 := by
    rw [zero_add, Complex.cpow_one]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
  exact ((differentiable_qGamma_num hq1).analyticAt 0).div
    (((differentiable_qPochhammerInf_cpow hq0 hq1).comp
      (differentiable_id.add_const 1)).analyticAt 0) hne

private lemma qGammaQuotNum_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    qGammaQuotNum q 0 = 1 - (q : ℂ) := by
  have hq_norm := norm_ofReal_lt_one hq0 hq1
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
  rw [qGammaQuotNum, sub_zero, Complex.cpow_one, zero_add, Complex.cpow_one,
    mul_div_cancel_right₀ _ hne]; push_cast; rfl

private lemma qGamma_eq_qGammaQuotNum_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    QCalculus.qGamma q z = qGammaQuotNum q z / (1 - (q : ℂ) ^ z) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift (norm_ofReal_lt_one hq0 hq1) ((q : ℂ) ^ z)
  have hqz : (q : ℂ) ^ (z + 1) = (q : ℂ) ^ z * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  rw [QCalculus.qGamma_def, qGammaQuotNum, hshift, ← hqz, mul_comm (1 - (q : ℂ) ^ z), ← div_div]

private lemma analyticAt_one_sub_cpow {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ 1 - (q : ℂ) ^ w) z :=
  analyticAt_const.sub ((differentiable_cpow_ofReal hq0 differentiable_id).analyticAt z)

private lemma deriv_one_sub_cpow_zero {q : ℝ} (hq0 : 0 < q) :
    deriv (fun w : ℂ ↦ 1 - (q : ℂ) ^ w) 0 = -(Real.log q : ℂ) := by
  rw [show (fun w : ℂ ↦ 1 - (q : ℂ) ^ w) = fun w ↦ 1 - Complex.exp ((Real.log q : ℂ) * w) from
    funext fun w ↦ by rw [cpow_ofReal_eq_exp hq0]]
  exact (by simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (Real.log q : ℂ)).cexp).const_sub 1 :
    HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp ((Real.log q : ℂ) * w)) (-(Real.log q : ℂ)) 0).deriv

private lemma modQGamma_zero_quot_data {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AnalyticAt ℂ (fun w ↦ (q : ℂ) ^ (-(w - 1) * (w - 2) / 4) * qGammaQuotNum q w) 0 ∧
      (q : ℂ) ^ (-(0 - (1 : ℂ)) * (0 - 2) / 4) * qGammaQuotNum q 0 =
        -((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) ∧
      (q : ℂ) ^ (-(0 - (1 : ℂ)) * (0 - 2) / 4) * qGammaQuotNum q 0 ≠ 0 ∧
      modQGamma q = fun w : ℂ ↦
        ((q : ℂ) ^ (-(w - 1) * (w - 2) / 4) * qGammaQuotNum q w) / (1 - (q : ℂ) ^ w) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  refine ⟨((differentiable_modQGamma_prefactor hq0).analyticAt 0).mul
    (analyticAt_qGammaQuotNum_zero hq0 hq1), ?_, ?_, ?_⟩
  · rw [qGammaQuotNum_zero hq0 hq1, show -(0 - (1 : ℂ)) * (0 - 2) / 4 = -(1 / 2 : ℂ) by ring,
      mul_sub, mul_one]
    have hmul : (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
      conv_lhs => rhs; rw [← Complex.cpow_one (q : ℂ)]
      rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    rw [hmul, neg_sub]
  · rw [qGammaQuotNum_zero hq0 hq1]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm)
    rw [cpow_ofReal_eq_exp hq0]; exact Complex.exp_ne_zero _
  · funext w; rw [modQGamma_def, qGamma_eq_qGammaQuotNum_div hq0 hq1, mul_div_assoc']

/-- Residue of `QCalculus.qGamma` at `0` for $0 < q < 1$:
$\mathrm{Res}_{z = 0} \Gamma_q(z) = \frac{q - 1}{\log q}$. -/
theorem residue_qGamma_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    TauCeti.Contour.residue (QCalculus.qGamma q) 0 = ((q : ℂ) - 1) / (Real.log q : ℂ) := by
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
  have hderiv := deriv_one_sub_cpow_zero hq0
  have hd_ne : deriv (fun w : ℂ ↦ 1 - (q : ℂ) ^ w) 0 ≠ 0 := hderiv ▸ neg_ne_zero.mpr hlog
  rw [show QCalculus.qGamma q = fun w ↦ qGammaQuotNum q w / (1 - (q : ℂ) ^ w) from
      funext (qGamma_eq_qGammaQuotNum_div hq0 hq1),
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (analyticAt_qGammaQuotNum_zero hq0 hq1)
      (analyticAt_one_sub_cpow hq0 0) (by simp) hd_ne,
    qGammaQuotNum_zero hq0 hq1, hderiv, div_neg, ← neg_div, neg_sub]

/-- Residue of `modQGamma` at `0` for $0 < q < 1$:
$\mathrm{Res}_{s = 0} [\Gamma(s)]_q = \frac{q^{1/2} - q^{-1/2}}{\log q}$. -/
theorem residue_modQGamma_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    TauCeti.Contour.residue (modQGamma q) 0 =
      ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ) := by
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
  have hderiv := deriv_one_sub_cpow_zero hq0
  have hd_ne : deriv (fun w : ℂ ↦ 1 - (q : ℂ) ^ w) 0 ≠ 0 := hderiv ▸ neg_ne_zero.mpr hlog
  obtain ⟨hg, hg0, -, hfun⟩ := modQGamma_zero_quot_data hq0 hq1
  rw [hfun, TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg
    (analyticAt_one_sub_cpow hq0 0) (by simp) hd_ne, hg0, hderiv, neg_div_neg_eq]

/-- Simple-pole order of `modQGamma` at `0` for $0 < q < 1$: $\mathrm{ord}_0([\Gamma]_q) = -1$. -/
theorem meromorphicOrderAt_modQGamma_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    meromorphicOrderAt (modQGamma q) 0 = -1 := by
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
  have hd_ne : deriv (fun w : ℂ ↦ 1 - (q : ℂ) ^ w) 0 ≠ 0 :=
    (deriv_one_sub_cpow_zero hq0) ▸ neg_ne_zero.mpr hlog
  obtain ⟨hg, -, hg_ne, hfun⟩ := modQGamma_zero_quot_data hq0 hq1
  rw [hfun]
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one hg hg_ne
    (analyticAt_one_sub_cpow hq0 0) (by simp) hd_ne

/-- Punctured-neighborhood pole limit
$\lim_{s \to -k} (s + k) [\Gamma(s)]_q = \frac{q^{1/2} - q^{-1/2}}{\log q}
\frac{(-1)^k}{[k]_q!}$ for $0 < q < 1$. -/
theorem tendsto_sub_mul_modQGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - (-k : ℂ)) * modQGamma q s) (𝓝[≠] (-k : ℂ))
      (𝓝 (((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ) *
        ((-1 : ℂ) ^ k / symQFactorial q k))) := by
  induction k with
  | zero =>
    simpa [residue_modQGamma_zero hq0 hq1] using
      TauCeti.Contour.tendsto_sub_mul_nhds_residue_of_order_eq_neg_one
        (meromorphicOrderAt_modQGamma_zero hq0 hq1)
  | succ k ih =>
    have ht := tendsto_add_const_nhdsNE (-((k + 1 : ℕ) : ℂ)) 1
    rw [show (-((k + 1 : ℕ) : ℂ)) + 1 = (-k : ℂ) by push_cast; ring] at ht
    have hden_cont : ContinuousAt (symQNum q) (-((k + 1 : ℕ) : ℂ)) :=
      (differentiable_symQNum hq0).continuous.continuousAt
    have hden : Tendsto (symQNum q) (𝓝[≠] (-((k + 1 : ℕ) : ℂ)))
        (𝓝 (-symQNum q ((k + 1 : ℕ) : ℂ))) := by
      simpa only [Nat.cast_add, Nat.cast_one, symQNum_neg] using
        hden_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hsym_ne : -symQNum q ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (symQNum_natCast_succ_ne_zero hq0 hq1.ne k)
    have hdiv := (ih.comp ht).div hden hsym_ne
    have hlim :
        ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ) *
            ((-1 : ℂ) ^ k / symQFactorial q k) / (-symQNum q ((k + 1 : ℕ) : ℂ)) =
          ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ) *
            ((-1 : ℂ) ^ (k + 1) / symQFactorial q (k + 1)) := by
      rw [symQFactorial_succ, pow_succ]
      field_simp [symQFactorial_ne_zero hq0 hq1.ne k, symQNum_natCast_succ_ne_zero hq0 hq1.ne k]
    rw [hlim] at hdiv
    have hcpow_cont : ContinuousAt (fun s : ℂ ↦ (q : ℂ) ^ s) (-((k + 1 : ℕ) : ℂ)) :=
      (differentiable_cpow_ofReal hq0 differentiable_id).continuous.continuousAt
    have hcpow_ne_pt : (q : ℂ) ^ (-((k + 1 : ℕ) : ℂ)) ≠ 1 := by
      rw [show (-((k + 1 : ℕ) : ℂ)) = ((-((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ne_eq, cpow_ofReal_eq_one_iff hq0 hq1.ne]
      exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hev_cpow : ∀ᶠ s in 𝓝[≠] (-((k + 1 : ℕ) : ℂ)), (q : ℂ) ^ s ≠ 1 :=
      (hcpow_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hcpow_ne_pt
    have hev_sym : ∀ᶠ s in 𝓝[≠] (-((k + 1 : ℕ) : ℂ)), symQNum q s ≠ 0 :=
      (hden_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
        (by rw [symQNum_neg]; exact hsym_ne)
    refine hdiv.congr' ?_
    filter_upwards [hev_cpow, hev_sym] with s hs_pow hs_sym
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [modQGamma_add_one hq0 hq1 hs_pow,
      show s - (-((k + 1 : ℕ) : ℂ)) = (s + 1) - (-k : ℂ) by push_cast; ring]
    field_simp [hs_sym]

/-- Residue of `modQGamma` at $-k$ ($k \in \mathbb{N}$) for $0 < q < 1$. -/
theorem residue_modQGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    TauCeti.Contour.residue (modQGamma q) (-k : ℂ) =
      ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ) *
        ((-1 : ℂ) ^ k / symQFactorial q k) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_modQGamma hq0 hq1 (-k : ℂ))
    (tendsto_sub_mul_modQGamma_neg_nat hq0 hq1 k)

/-- Simple-pole order of `modQGamma` at $-k$: $\mathrm{ord}_{-k}([\Gamma]_q) = -1$. -/
theorem meromorphicOrderAt_modQGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    meromorphicOrderAt (modQGamma q) (-k : ℂ) = -1 := by
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
  refine meromorphicOrderAt_eq_neg_one_of_residue_ne_zero
    (TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
      (tendsto_sub_mul_modQGamma_neg_nat hq0 hq1 k)) ?_
  rw [residue_modQGamma_neg_nat hq0 hq1 k]
  exact mul_ne_zero (div_ne_zero (symQNum_denom_ne_zero hq0 hq1.ne) hlog)
    (div_ne_zero (pow_ne_zero k (by norm_num)) (symQFactorial_ne_zero hq0 hq1.ne k))

/-- Punctured-neighborhood pole limit
$\lim_{z \to -k} (z + k) \Gamma_q(z) = \frac{q - 1}{\log q}
\frac{(-1)^k q^{k(k+1)/2}}{[k]_q^{\mathrm{std}}!}$ for $0 < q < 1$. -/
theorem tendsto_sub_mul_qGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Tendsto (fun z : ℂ ↦ (z - (-k : ℂ)) * QCalculus.qGamma q z) (𝓝[≠] (-k : ℂ))
      (𝓝 (((q : ℂ) - 1) / (Real.log q : ℂ) *
        ((-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k + 1) / 2) / QAnalogue.qFactorial (q : ℂ) k))) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
  have hpre_diff : Differentiable ℂ (fun z : ℂ ↦ (q : ℂ) ^ ((z - 1) * (z - 2) / 4)) :=
    differentiable_cpow_ofReal hq0 <|
      ((differentiable_id.sub_const 1).mul (differentiable_id.sub_const 2)).div_const 4
  have hpre_lim : Tendsto (fun z : ℂ ↦ (q : ℂ) ^ ((z - 1) * (z - 2) / 4)) (𝓝[≠] (-k : ℂ))
      (𝓝 ((q : ℂ) ^ (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 4))) := by
    have hval : (-((k : ℂ)) - 1) * (-(k : ℂ) - 2) / 4 =
        ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 4 := by push_cast; ring
    simpa only [hval] using
      (hpre_diff.continuous.continuousAt (x := (-k : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hpre_lim.mul (tendsto_sub_mul_modQGamma_neg_nat hq0 hq1 k)
  have hqfac_ne := QCalculus.qFactorial_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) k
  have hlim :
      (q : ℂ) ^ (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 4) *
          (((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ) *
            ((-1 : ℂ) ^ k / symQFactorial q k)) =
        ((q : ℂ) - 1) / (Real.log q : ℂ) *
          ((-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k + 1) / 2) / QAnalogue.qFactorial (q : ℂ) k) := by
    have hnum_fac : (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)) =
        (q : ℂ) ^ (-(1 / 2 : ℂ)) * ((q : ℂ) - 1) := by
      have hmul : (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
        conv_lhs => rhs; rw [← Complex.cpow_one (q : ℂ)]
        rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      rw [mul_sub, mul_one, hmul]
    rw [symQFactorial_eq_cpow_mul_qFactorial hq0 hq1.ne k, hnum_fac]
    have hpow_exp :
        (q : ℂ) ^ (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 4) *
            (q : ℂ) ^ (-(1 / 2 : ℂ)) / (q : ℂ) ^ (-((k * (k - 1) / 2 : ℕ) : ℂ) / 2) =
          (q : ℂ) ^ (k * (k + 1) / 2) := by
      rw [← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_sub _ _ hq_ne,
        ← Complex.cpow_natCast (q : ℂ) (k * (k + 1) / 2)]
      congr 1
      have h1 : ((k * (k - 1) / 2 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
        have hnat' : (2 : ℂ) * ((k * (k - 1) / 2 : ℕ) : ℂ) = ((k * (k - 1) : ℕ) : ℂ) := by
          exact_mod_cast two_mul_nat_mul_pred_div_two k
        apply eq_div_of_mul_eq (by norm_num : (2 : ℂ) ≠ 0)
        rw [mul_comm, hnat']
        cases k with
        | zero => simp
        | succ m => rw [Nat.add_sub_cancel]; push_cast; ring
      have h2 : ((k * (k + 1) / 2 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) + 1) / 2 := by
        have hnat' : (2 : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ) = ((k * (k + 1) : ℕ) : ℂ) := by
          exact_mod_cast two_mul_nat_mul_succ_div_two k
        apply eq_div_of_mul_eq (by norm_num : (2 : ℂ) ≠ 0)
        rw [mul_comm, hnat']; push_cast; ring
      rw [h1, h2]; push_cast; ring
    have hpow_ne : (q : ℂ) ^ (-((k * (k - 1) / 2 : ℕ) : ℂ) / 2) ≠ 0 := by
      rw [cpow_ofReal_eq_exp hq0]; exact Complex.exp_ne_zero _
    rw [← hpow_exp]; field_simp [hlog, hqfac_ne, hpow_ne]
  rw [hlim] at hprod
  refine hprod.congr' (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [modQGamma_def]
  calc (q : ℂ) ^ ((z - 1) * (z - 2) / 4) * ((z - (-k : ℂ)) *
        ((q : ℂ) ^ (-(z - 1) * (z - 2) / 4) * QCalculus.qGamma q z))
      = (z - (-k : ℂ)) * (((q : ℂ) ^ ((z - 1) * (z - 2) / 4) *
          (q : ℂ) ^ (-(z - 1) * (z - 2) / 4)) * QCalculus.qGamma q z) := by ring
    _ = (z - (-k : ℂ)) * QCalculus.qGamma q z := by
        rw [← Complex.cpow_add _ _ hq_ne,
          show (z - 1) * (z - 2) / 4 + -(z - 1) * (z - 2) / 4 = 0 by ring,
          Complex.cpow_zero, one_mul]

/-- Residue of `QCalculus.qGamma` at $-k$ ($k \in \mathbb{N}$) for $0 < q < 1$. -/
theorem residue_qGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    TauCeti.Contour.residue (QCalculus.qGamma q) (-k : ℂ) =
      ((q : ℂ) - 1) / (Real.log q : ℂ) *
        ((-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k + 1) / 2) / QAnalogue.qFactorial (q : ℂ) k) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_qGamma hq0 hq1 (-k : ℂ))
    (tendsto_sub_mul_qGamma_neg_nat hq0 hq1 k)

/-- Simple-pole order of `QCalculus.qGamma` at $-k$: $\mathrm{ord}_{-k}(\Gamma_q) = -1$. -/
theorem meromorphicOrderAt_qGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    meromorphicOrderAt (QCalculus.qGamma q) (-k : ℂ) = -1 := by
  have hlog : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q_ne : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne)
  have hqfac_ne := QCalculus.qFactorial_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) k
  refine meromorphicOrderAt_eq_neg_one_of_residue_ne_zero
    (TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
      (tendsto_sub_mul_qGamma_neg_nat hq0 hq1 k)) ?_
  rw [residue_qGamma_neg_nat hq0 hq1 k]
  exact mul_ne_zero (div_ne_zero h1q_ne hlog)
    (div_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero _ hq_ne)) hqfac_ne)

/-- Multiplying a meromorphic function with at worst a simple pole by an analytic factor
scales the residue by the value of the analytic factor at the point. -/
theorem residue_mul_analyticAt_of_neg_one_le {g f : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hf : MeromorphicAt f z₀) (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    TauCeti.Contour.residue (fun z ↦ g z * f z) z₀ = g z₀ * TauCeti.Contour.residue f z₀ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hg.meromorphicAt.mul hf) ?_
  have h1 : Tendsto g (𝓝[≠] z₀) (𝓝 (g z₀)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (h1.mul (TauCeti.Contour.tendsto_sub_mul_nhds_residue hf hord)).congr (fun z ↦ by ring)

/-- Residue of $s \mapsto g(s) [\Gamma(s - z)]_q$ at $s = z - k$ when $g$ is analytic at
$z - k$, for $0 < q < 1$ and $k \in \mathbb{N}$. -/
theorem residue_analyticAt_mul_modQGamma_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℂ → ℂ}
    {z : ℂ} (k : ℕ) (hg : AnalyticAt ℂ g (z - k)) :
    TauCeti.Contour.residue (fun s ↦ g s * modQGamma q (s - z)) (z - k) =
      g (z - k) * (((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) / (Real.log q : ℂ) *
        ((-1 : ℂ) ^ k / symQFactorial q k)) := by
  have hm : MeromorphicAt (fun s ↦ modQGamma q (s - z)) (z - k) :=
    (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt).mpr
      (meromorphicAt_modQGamma hq0 hq1 (z - k - z))
  have hord : ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ modQGamma q (s - z)) (z - k) := by
    rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt,
      show z - (k : ℂ) - z = (-k : ℂ) by ring, meromorphicOrderAt_modQGamma_neg_nat hq0 hq1 k]
    exact le_of_eq (by norm_cast)
  rw [residue_mul_analyticAt_of_neg_one_le hg hm hord]
  have hres : TauCeti.Contour.residue (fun s ↦ modQGamma q (s - z)) (z - k) =
      TauCeti.Contour.residue (modQGamma q) (-k : ℂ) := by
    simp_rw [sub_eq_add_neg]
    rw [TauCeti.Contour.residue_comp_add_const (modQGamma q) (-z) (z + -((k : ℕ) : ℂ))]
    congr 1; ring
  rw [hres, residue_modQGamma_neg_nat hq0 hq1 k]

/-- Residue of $s \mapsto g(s) \Gamma(s - z)$ at $s = z - k$ when $g$ is analytic at $z - k$,
for $k \in \mathbb{N}$. -/
theorem residue_analyticAt_mul_Gamma_sub {g : ℂ → ℂ} {z : ℂ} (k : ℕ)
    (hg : AnalyticAt ℂ g (z - k)) :
    TauCeti.Contour.residue (fun s ↦ g s * Complex.Gamma (s - z)) (z - k) =
      g (z - k) * ((-1 : ℂ) ^ k / (k.factorial : ℂ)) := by
  have hm : MeromorphicAt (fun s ↦ Complex.Gamma (s - z)) (z - k) :=
    (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt).mpr (meromorphicAt_Gamma (z - k - z))
  have hord : ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ Complex.Gamma (s - z)) (z - k) := by
    rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt,
      show z - (k : ℂ) - z = (-k : ℂ) by ring, meromorphicOrderAt_Gamma_neg_nat k]
    exact le_of_eq (by norm_cast)
  rw [residue_mul_analyticAt_of_neg_one_le hg hm hord]
  have hres : TauCeti.Contour.residue (fun s ↦ Complex.Gamma (s - z)) (z - k) =
      TauCeti.Contour.residue Complex.Gamma (-k : ℂ) := by
    simp_rw [sub_eq_add_neg]
    rw [TauCeti.Contour.residue_comp_add_const Complex.Gamma (-z) (z + -((k : ℕ) : ℂ))]
    congr 1; ring
  rw [hres, residue_Gamma_neg_nat k]

end Residues

/-! ### Classical Gamma and Pochhammer ratio identities -/

section ClassicalPochhammer

/-- Finite-product expansion `(ascPochhammer ℂ k).eval x = ∏ j ∈ Finset.range k, (x + j)`. -/
theorem ascPochhammer_eval_eq_prod (x : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval x = ∏ j ∈ Finset.range k, (x + (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Truncation vanishing `(ascPochhammer ℂ k).eval (-n) = 0` for $n < k$. -/
theorem ascPochhammer_eval_neg_nat_of_lt {n k : ℕ} (hnk : n < k) :
    (ascPochhammer ℂ k).eval (-(n : ℂ)) = 0 := by
  rw [ascPochhammer_eval_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)

/-- Reflection identity `(ascPochhammer ℂ k).eval (-α) = (-1)^k ∏_{j=0}^{k-1} (α - j)`. -/
theorem ascPochhammer_eval_neg (α : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (-α) = (-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, (α - (j : ℂ)) := by
  rw [ascPochhammer_eval_eq_prod]
  have hterm : ∀ j ∈ Finset.range k, -α + (j : ℂ) = (-1 : ℂ) * (α - (j : ℂ)) := fun j _ ↦ by ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Shift-reflection identity
`(ascPochhammer ℂ k).eval (α + 1 - k) = (-1)^k (ascPochhammer ℂ k).eval (-α)`. -/
theorem ascPochhammer_eval_add_one_sub (α : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (α + 1 - k) = (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-α) := by
  rw [ascPochhammer_eval_neg, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num,
    one_pow, one_mul, ascPochhammer_eval_eq_prod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)),
    Nat.cast_sub (by have := Finset.mem_range.mp hj; omega), Nat.cast_one]
  ring

/-- Classical Gamma Pochhammer-ratio identity
$\frac{\Gamma(\alpha + 1)}{\Gamma(\alpha + 1 - k)} (-1)^k = (-\alpha)_k$. -/
theorem Gamma_add_one_div_Gamma_sub_nat {α : ℂ} {k : ℕ}
    (h : (∀ m : ℕ, α + 1 - k + m ≠ 0) ∨ (∃ n : ℕ, n < k ∧ α = n)) :
    (Complex.Gamma (α + 1) / Complex.Gamma (α + 1 - k)) * (-1 : ℂ) ^ k =
      (ascPochhammer ℂ k).eval (-α) := by
  rcases h with hno | ⟨n, hnk, rfl⟩
  · have hdiv := Complex.Gamma_add_nat_div_Gamma_eq (α + 1 - k)
      (fun m hm ↦ hno m (by rw [hm]; ring)) (n := k)
    rw [show (α + 1 - k) + k = α + 1 by ring] at hdiv
    rw [hdiv, ascPochhammer_eval_add_one_sub, mul_comm ((-1 : ℂ) ^ k), mul_assoc, ← mul_pow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, mul_one]
  · have hcast : (n : ℂ) + 1 - (k : ℂ) = -((k - 1 - n : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast, Complex.Gamma_neg_nat_eq_zero (k - 1 - n), div_zero, zero_mul,
      ascPochhammer_eval_neg_nat_of_lt hnk]

/-- Classical Gamma Pochhammer-ratio identity for all $\alpha \in \mathbb{C}$ with
$\alpha + 1 \notin \{0, -1, -2, \dots\}$. -/
theorem Gamma_add_one_div_Gamma_sub_nat_of_forall {α : ℂ} (hα : ∀ m : ℕ, α + 1 ≠ -(m : ℂ))
    (k : ℕ) :
    (Complex.Gamma (α + 1) / Complex.Gamma (α + 1 - k)) * (-1 : ℂ) ^ k =
      (ascPochhammer ℂ k).eval (-α) := by
  refine Gamma_add_one_div_Gamma_sub_nat ?_
  by_cases hno : ∀ m : ℕ, α + 1 - k + m ≠ 0
  · exact Or.inl hno
  · push Not at hno; obtain ⟨m, hm⟩ := hno
    have hmk : m < k := by
      by_contra hge; push Not at hge
      exact hα (m - k) (by rw [Nat.cast_sub hge]; linear_combination hm)
    refine Or.inr ⟨k - 1 - m, by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linear_combination hm

/-- Real specialization of `Gamma_add_one_div_Gamma_sub_nat` for $\alpha \in \mathbb{R}$ with
$\alpha + 1 \notin \{0, -1, -2, \dots\}$. -/
theorem Gamma_add_one_div_Gamma_sub_nat_ofReal {α : ℝ} (hα : ∀ m : ℕ, α + 1 ≠ -(m : ℝ))
    (k : ℕ) :
    (Complex.Gamma ((α : ℂ) + 1) / Complex.Gamma ((α : ℂ) + 1 - k)) * (-1 : ℂ) ^ k =
      (ascPochhammer ℂ k).eval (-(α : ℂ)) :=
  Gamma_add_one_div_Gamma_sub_nat_of_forall (fun m hm ↦ hα m (by exact_mod_cast hm)) k

/-- Product form of `Gamma_add_one_div_Gamma_sub_nat_ofReal`:
$\frac{\Gamma(\alpha + 1)}{\Gamma(\alpha + 1 - k)} (-1)^k = \prod_{j=0}^{k-1} (-\alpha + j)$. -/
theorem Gamma_add_one_div_Gamma_sub_nat_ofReal_eq_prod {α : ℝ} (hα : ∀ m : ℕ, α + 1 ≠ -(m : ℝ))
    (k : ℕ) :
    (Complex.Gamma ((α : ℂ) + 1) / Complex.Gamma ((α : ℂ) + 1 - k)) * (-1 : ℂ) ^ k =
      ∏ j ∈ Finset.range k, (-(α : ℂ) + (j : ℂ)) := by
  rw [Gamma_add_one_div_Gamma_sub_nat_ofReal hα k, ascPochhammer_eval_eq_prod]

end ClassicalPochhammer

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete evaluation witness $[\Gamma(1)]_{1/2} = 1$. -/
theorem modQGamma_one_half_one : modQGamma (1 / 2) 1 = 1 :=
  modQGamma_one (by norm_num) (by norm_num)

/-- Concrete evaluation witness $[\Gamma(2)]_{1/2} = 1$. -/
theorem modQGamma_one_half_two : modQGamma (1 / 2) 2 = 1 :=
  modQGamma_two (by norm_num) (by norm_num)

/-- Concrete nonvanishing witness $[\Gamma(3)]_{1/2} \ne 0$. -/
theorem modQGamma_one_half_three_ne_zero : modQGamma (1 / 2) 3 ≠ 0 :=
  modQGamma_ne_zero_of_re_pos (by norm_num) (by norm_num) (by simp)

/-- Concrete recurrence evaluation $[\Gamma(3)]_{1/2} = [2]_{1/2}$. -/
theorem modQGamma_one_half_three : modQGamma (1 / 2) 3 = symQNum (1 / 2) 2 := by
  have h := modQGamma_add_one_of_re_pos (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (s := (2 : ℂ)) (by norm_num)
  rw [show (2 : ℂ) + 1 = 3 by norm_num, modQGamma_one_half_two, mul_one] at h
  exact h

/-- Concrete nonvanishing residue witness $\mathrm{Res}_{s = -1} [\Gamma(s)]_{1/2} \ne 0$. -/
theorem residue_modQGamma_one_half_neg_one_ne_zero :
    TauCeti.Contour.residue (modQGamma (1 / 2)) (-1 : ℂ) ≠ 0 := by
  have hlog : (Real.log (1 / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  have hres := residue_modQGamma_neg_nat (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 1
  simp only [Nat.cast_one] at hres
  rw [hres]
  exact mul_ne_zero (div_ne_zero (symQNum_denom_ne_zero (by norm_num) (by norm_num)) hlog)
    (div_ne_zero (by norm_num) (symQFactorial_ne_zero (by norm_num) (by norm_num) 1))

end Witnesses

end Papers.arxiv_1910_05130
