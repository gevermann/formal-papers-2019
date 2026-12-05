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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import TauCeti.Probability.Distributions.Multinomial.Support

/-!
# Definitions and Basic Identities for Empirical Multinomial KL Divergence

Core definitions, API lemmas, measurability/integrability properties, and the binary chain-rule
decomposition for the empirical relative entropy $V_{n,k,P}$ and likelihood-ratio statistic
$2 n V_{n,k,P}$ of a multinomial sample (`arXiv:1904.02291v4`).

## Main declarations

* `Papers.arxiv_1904_02291.empiricalDist`: Empirical probability mass function $c_i / n$ of a
  count vector $c : \iota \to \mathbb{N}$.
* `Papers.arxiv_1904_02291.empiricalKLDiv`: Empirical Kullback–Leibler divergence
  $V_{n,k,P}(c) = D(c/n \Vert P)$ (Definition I.1).
* `Papers.arxiv_1904_02291.likelihoodRatioStat`: Discrete likelihood-ratio statistic
  $2 n V_{n,k,P}(c)$ (Definition I.1).
* `Papers.arxiv_1904_02291.binomialSimplex`: Two-outcome probability simplex $(p, 1 - p)$ on
  `Fin 2`.
* `Papers.arxiv_1904_02291.IsSampleIndepBinomialKLMGFBound`: Predicate defining a
  sample-independent MGF bound $f : [0, 1) \to \mathbb{R}$ for the binomial KL divergence
  (Definition II.1).
* `Papers.arxiv_1904_02291.oneSidedBinaryKLDiv`: Upper-tail binary KL divergence
  $D_>(p \Vert q)$ (Conjecture IV.2).
* `Papers.arxiv_1904_02291.BetterBinaryMGFConjecture` and
  `Papers.arxiv_1904_02291.HalfChiSquaredBinomialConjecture`: Open conjectures from Section IV.A
  (Conjectures IV.1 and IV.2).
* `Papers.arxiv_1904_02291.empiricalKLDiv_fin_succ_eq`: Chain-rule decomposition of the
  multinomial empirical KL divergence on `Fin (k + 1)` (Eq. (II.1)).

## Source correspondence

* Agrawal (`arXiv:1904.02291v4`):
  * Definition I.1: `empiricalDist`, `empiricalKLDiv`, `likelihoodRatioStat`.
  * Definition II.1 & Remark 1: `binomialSimplex`, `IsSampleIndepBinomialKLMGFBound`,
    `isSampleIndepBinomialKLMGFBound_iff_likelihoodRatioStat`.
  * Eq. (II.1): `empiricalKLDiv_fin_succ_eq`.
  * Conjecture IV.1: `BetterBinaryMGFConjecture`.
  * Conjecture IV.2: `oneSidedBinaryKLDiv`, `HalfChiSquaredBinomialConjecture`.
-/

public section

open Convexity MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1904_02291

/-! ### Empirical distribution, KL divergence, and likelihood-ratio statistic -/

section EmpiricalKL

variable {ι : Type*}

/-- Empirical probability mass function $i \mapsto c_i / n$ of a count vector
$c : \iota \to \mathbb{N}$ from $n$ samples. -/
noncomputable def empiricalDist (n : ℕ) (c : ι → ℕ) : ι → ℝ :=
  fun i ↦ (c i : ℝ) / (n : ℝ)

/-- Definitional unfolding of `empiricalDist`. -/
theorem empiricalDist_def (n : ℕ) (c : ι → ℕ) :
    empiricalDist n c = fun i ↦ (c i : ℝ) / (n : ℝ) := (rfl)

/-- Pointwise evaluation of `empiricalDist`. -/
@[simp]
theorem empiricalDist_apply (n : ℕ) (c : ι → ℕ) (i : ι) :
    empiricalDist n c i = (c i : ℝ) / (n : ℝ) := (rfl)

/-- Nonnegativity of `empiricalDist`. -/
theorem empiricalDist_nonneg (n : ℕ) (c : ι → ℕ) (i : ι) : 0 ≤ empiricalDist n c i := by
  simp only [empiricalDist_apply]
  positivity

/-- When $\sum_i c_i = n$ and $1 \le n$, the empirical weights sum to $1$. -/
theorem sum_empiricalDist_eq_one [Fintype ι] {n : ℕ} (hn : 1 ≤ n) {c : ι → ℕ}
    (hc : ∑ i, c i = n) : ∑ i, empiricalDist n c i = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [empiricalDist_apply, ← Finset.sum_div, ← Nat.cast_sum, hc, div_self hn0]

/-- Sum of real weights of a `StdSimplex NNReal ι` over `Finset.univ`. -/
theorem sum_stdSimplex_weights_eq_one [Fintype ι] (P : StdSimplex NNReal ι) :
    ∑ i, (P.weights i : ℝ) = 1 := by
  have h : ∑ i, P.weights i = 1 := by
    have ht := P.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
    exact ht
  exact_mod_cast h

/-- Empirical Kullback–Leibler divergence $V_{n,k,P}(c) = D(c/n \Vert P)$ between the empirical
distribution of a count vector $c : \iota \to \mathbb{N}$ and a probability simplex $P$. -/
noncomputable def empiricalKLDiv [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) (c : ι → ℕ) : ℝ :=
  discreteKLDiv (empiricalDist n c) (fun i ↦ (P.weights i : ℝ))

/-- Definitional unfolding of `empiricalKLDiv`. -/
theorem empiricalKLDiv_def [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) (c : ι → ℕ) :
    empiricalKLDiv n P c = discreteKLDiv (empiricalDist n c) (fun i ↦ (P.weights i : ℝ)) := (rfl)

/-- Sum formula for `empiricalKLDiv`. -/
theorem empiricalKLDiv_eq_sum [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) (c : ι → ℕ) :
    empiricalKLDiv n P c =
      ∑ i, ((c i : ℝ) / (n : ℝ)) * Real.log (((c i : ℝ) / (n : ℝ)) / (P.weights i : ℝ)) := by
  rw [empiricalKLDiv_def, discreteKLDiv_eq_sum]
  rfl

/-- Discrete likelihood-ratio statistic $2 n V_{n,k,P}(c)$. -/
noncomputable def likelihoodRatioStat [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι)
    (c : ι → ℕ) : ℝ :=
  2 * (n : ℝ) * empiricalKLDiv n P c

/-- Definitional unfolding of `likelihoodRatioStat`. -/
theorem likelihoodRatioStat_def [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) (c : ι → ℕ) :
    likelihoodRatioStat n P c = 2 * (n : ℝ) * empiricalKLDiv n P c := (rfl)

/-- Nonnegativity of `empiricalKLDiv` on valid multinomial count vectors. -/
theorem empiricalKLDiv_nonneg [Fintype ι] {n : ℕ} (hn : 1 ≤ n) (P : StdSimplex NNReal ι)
    {c : ι → ℕ} (hsum : ∑ i, c i = n) (hsupp : ∀ i, c i ≠ 0 → P.weights i ≠ 0) :
    0 ≤ empiricalKLDiv n P c := by
  rw [empiricalKLDiv_def]
  refine discreteKLDiv_nonneg (empiricalDist_nonneg n c) (fun i ↦ (P.weights i).coe_nonneg)
    (sum_empiricalDist_eq_one hn hsum) (sum_stdSimplex_weights_eq_one P) (fun i hpi ↦ ?_)
  have hwi : P.weights i = 0 := NNReal.coe_eq_zero.mp hpi
  have hci : c i = 0 := by
    by_contra hci0
    exact hsupp i hci0 hwi
  simp [empiricalDist, hci]

/-- Almost-sure nonnegativity of `empiricalKLDiv` under `multinomialMeasure n P`. -/
theorem ae_empiricalKLDiv_nonneg [Fintype ι] {n : ℕ} (hn : 1 ≤ n) (P : StdSimplex NNReal ι) :
    ∀ᵐ c ∂multinomialMeasure n P, 0 ≤ empiricalKLDiv n P c := by
  have hsupp := (multinomialMeasure n P).support_mem_ae
  rw [support_multinomialMeasure] at hsupp
  filter_upwards [hsupp] with c hc
  exact empiricalKLDiv_nonneg hn P hc.1 hc.2

/-- Almost-sure nonnegativity of `likelihoodRatioStat` under `multinomialMeasure n P`. -/
theorem ae_likelihoodRatioStat_nonneg [Fintype ι] {n : ℕ} (hn : 1 ≤ n)
    (P : StdSimplex NNReal ι) :
    ∀ᵐ c ∂multinomialMeasure n P, 0 ≤ likelihoodRatioStat n P c := by
  filter_upwards [ae_empiricalKLDiv_nonneg hn P] with c hc
  rw [likelihoodRatioStat_def]
  positivity

/-- Every function `(ι → ℕ) → ℝ` is measurable since `ι → ℕ` has the discrete measurable space. -/
theorem measurable_empiricalKLDiv [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) :
    Measurable (empiricalKLDiv n P) :=
  measurable_of_countable _

/-- Measurability of `likelihoodRatioStat`. -/
theorem measurable_likelihoodRatioStat [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) :
    Measurable (likelihoodRatioStat n P) :=
  measurable_of_countable _

/-- Integrability of `fun c ↦ Real.exp (t * empiricalKLDiv n P c)` under
`multinomialMeasure n P`. -/
theorem integrable_exp_mul_empiricalKLDiv [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) (t : ℝ) :
    Integrable (fun c ↦ Real.exp (t * empiricalKLDiv n P c)) (multinomialMeasure n P) :=
  integrable_multinomialMeasure _ n P

/-- Integrability of `fun c ↦ Real.exp (s * likelihoodRatioStat n P c)` under
`multinomialMeasure n P`. -/
theorem integrable_exp_mul_likelihoodRatioStat [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι)
    (s : ℝ) :
    Integrable (fun c ↦ Real.exp (s * likelihoodRatioStat n P c)) (multinomialMeasure n P) :=
  integrable_multinomialMeasure _ n P

/-- `mgf (empiricalKLDiv n P) (multinomialMeasure n P) t` written as a finite sum over
`Finset.piAntidiag Finset.univ n`. -/
theorem mgf_empiricalKLDiv_eq_sum [Fintype ι] [DecidableEq ι] (n : ℕ)
    (P : StdSimplex NNReal ι) (t : ℝ) :
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t =
      ∑ c ∈ Finset.piAntidiag Finset.univ n,
        multinomialWeightReal P.weights c * Real.exp (t * empiricalKLDiv n P c) := by
  rw [mgf, integral_multinomialMeasure]
  convert rfl

/-- On a 1-element alphabet (`Fin 1`), `empiricalKLDiv` vanishes on valid count vectors. -/
theorem empiricalKLDiv_fin_one_eq_zero {n : ℕ} (hn : 1 ≤ n) (P : StdSimplex NNReal (Fin 1))
    {c : Fin 1 → ℕ} (hsum : ∑ i, c i = n) :
    empiricalKLDiv n P c = 0 := by
  have hc0 : c 0 = n := by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalKLDiv_eq_sum]
  simp [Finset.univ_unique, Fin.default_eq_zero, hc0, div_self hn0]

end EmpiricalKL

/-! ### Binary simplex, sample-independent MGF bounds, and conjectures -/

section BinaryAndConjectures

/-- Two-outcome probability simplex $(p, 1 - p)$ on `Fin 2`, clamping $p$ to $[0, 1]$. -/
noncomputable def binomialSimplex (p : ℝ) : StdSimplex NNReal (Fin 2) :=
  StdSimplex.duple (0 : Fin 2) 1 bot_le bot_le
    (add_tsub_cancel_of_le (Real.toNNReal_le_one.mpr (min_le_left 1 p)))

/-- First coordinate of `binomialSimplex p` for $p \in [0, 1]$. -/
@[simp]
theorem binomialSimplex_apply_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((binomialSimplex p).weights 0 : ℝ) = p := by
  simp [binomialSimplex, min_eq_right hp1, Real.coe_toNNReal p hp0]

/-- Second coordinate of `binomialSimplex p` for $p \in [0, 1]$. -/
@[simp]
theorem binomialSimplex_apply_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((binomialSimplex p).weights 1 : ℝ) = 1 - p := by
  simp only [binomialSimplex, min_eq_right hp1]
  rw [StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply, ite_eq_right (by decide), ite_eq_left (by decide), zero_add,
    NNReal.coe_sub (Real.toNNReal_le_one.mpr hp1), NNReal.coe_one, Real.coe_toNNReal p hp0]

/-- Exact identification of `empiricalKLDiv n (binomialSimplex p) c` with `binaryKLDiv` when
$c_0 + c_1 = n$, $1 \le n$, and $p \in [0, 1]$. -/
theorem empiricalKLDiv_binomialSimplex_eq_binaryKLDiv {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : Fin 2 → ℕ} (hsum : ∑ i, c i = n) :
    empiricalKLDiv n (binomialSimplex p) c = binaryKLDiv ((c 0 : ℝ) / (n : ℝ)) p := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : (c 1 : ℝ) = (n : ℝ) - (c 0 : ℝ) := by
    rw [Fin.sum_univ_two] at hsum
    have hcast : (c 0 : ℝ) + (c 1 : ℝ) = (n : ℝ) := by exact_mod_cast hsum
    linarith
  have hdiv1 : (c 1 : ℝ) / (n : ℝ) = 1 - (c 0 : ℝ) / (n : ℝ) := by
    rw [hc1, sub_div, div_self hn0]
  rw [empiricalKLDiv_eq_sum, Fin.sum_univ_two, binaryKLDiv_def,
    binomialSimplex_apply_zero hp0 hp1, binomialSimplex_apply_one hp0 hp1, hdiv1]

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a *sample-independent MGF bound for the binomial
KL* if for every positive integer $n \ge 1$, real $t \in [0, n)$, and $p \in [0, 1]$,
$\mathbb{E}[\exp(t \cdot V_{n, 2, (p, 1-p)})] \le f(t / n)$. -/
def IsSampleIndepBinomialKLMGFBound (f : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ), 0 ≤ t → t < (n : ℝ) → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
    mgf (empiricalKLDiv n (binomialSimplex p)) (multinomialMeasure n (binomialSimplex p)) t ≤
      f (t / (n : ℝ))

/-- Definitional unfolding of `IsSampleIndepBinomialKLMGFBound`. -/
theorem isSampleIndepBinomialKLMGFBound_def (f : ℝ → ℝ) :
    IsSampleIndepBinomialKLMGFBound f =
      (∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ), 0 ≤ t → t < (n : ℝ) → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
        mgf (empiricalKLDiv n (binomialSimplex p)) (multinomialMeasure n (binomialSimplex p)) t ≤
          f (t / (n : ℝ))) := (rfl)

/-- Equivalent formulation of `IsSampleIndepBinomialKLMGFBound` in terms of the likelihood-ratio
statistic $2 n V_{n, 2, (p, 1-p)}$ for $0 \le s < 1/2$ (Remark 1, following Definition II.1). -/
theorem isSampleIndepBinomialKLMGFBound_iff_likelihoodRatioStat (f : ℝ → ℝ) :
    IsSampleIndepBinomialKLMGFBound f ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (s : ℝ), 0 ≤ s → s < 1 / 2 → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
        mgf (likelihoodRatioStat n (binomialSimplex p))
            (multinomialMeasure n (binomialSimplex p)) s ≤
          f (2 * s) := by
  rw [isSampleIndepBinomialKLMGFBound_def]
  constructor
  · intro hf n hn s hs0 hs1 p hp0 hp1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := hf n hn (s * (2 * (n : ℝ))) (by positivity) (by nlinarith) p hp0 hp1
    have hfun : (fun c ↦ Real.exp (s * likelihoodRatioStat n (binomialSimplex p) c)) =
        fun c ↦ Real.exp (s * (2 * (n : ℝ)) * empiricalKLDiv n (binomialSimplex p) c) := by
      ext c
      rw [likelihoodRatioStat_def]
      ring_nf
    have hdiv : s * (2 * (n : ℝ)) / (n : ℝ) = 2 * s := by
      field_simp [hn_pos.ne']
    rw [mgf, hfun]
    rw [mgf, hdiv] at h
    exact h
  · intro hf n hn t ht0 htn p hp0 hp1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs0 : 0 ≤ t / (2 * (n : ℝ)) := by positivity
    have hs1 : t / (2 * (n : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    have h := hf n hn (t / (2 * (n : ℝ))) hs0 hs1 p hp0 hp1
    have hfun : (fun c ↦ Real.exp (t / (2 * (n : ℝ)) *
        likelihoodRatioStat n (binomialSimplex p) c)) =
        fun c ↦ Real.exp (t * empiricalKLDiv n (binomialSimplex p) c) := by
      ext c
      rw [likelihoodRatioStat_def]
      congr 1
      field_simp [hn_pos.ne']
    have hmul : 2 * (t / (2 * (n : ℝ))) = t / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [mgf, hfun] at h
    rw [hmul] at h
    exact h

/-- Any sample-independent MGF bound satisfies $1 \le f(x)$ for all $x \in [0, 1)$, obtained by
evaluating at $n = 1$, $t = x$, and $p = 0$. -/
theorem one_le_of_isSampleIndepBinomialKLMGFBound {f : ℝ → ℝ}
    (hf : IsSampleIndepBinomialKLMGFBound f) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 ≤ f x := by
  have h1 := hf 1 le_rfl x hx0 (by simpa using hx1) 0 le_rfl zero_le_one
  rw [Nat.cast_one, div_one] at h1
  have hmgf : mgf (empiricalKLDiv 1 (binomialSimplex 0))
      (multinomialMeasure 1 (binomialSimplex 0)) x = 1 := by
    rw [mgf, integral_multinomialMeasure]
    have hdiag : Finset.piAntidiag Finset.univ 1 = ({![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)) := by
      ext c
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hsum
        rcases eq_or_ne (c 0) 0 with h0 | h0
        · right; ext i; fin_cases i <;> simp <;> omega
        · left; ext i; fin_cases i <;> simp <;> omega
      · rintro (rfl | rfl) <;> simp
    have hkl1 : empiricalKLDiv 1 (binomialSimplex 0) ![0, 1] = 0 := by
      rw [empiricalKLDiv_eq_sum, Fin.sum_univ_two]
      simp [binomialSimplex_apply_zero le_rfl zero_le_one,
        binomialSimplex_apply_one le_rfl zero_le_one]
    refine Eq.trans (Finset.sum_congr (s₂ := ({![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)))
      (by convert hdiag) fun _ _ ↦ rfl) ?_
    rw [Finset.sum_pair (by decide)]
    simp [multinomialWeightReal_def, Nat.multinomial,
      binomialSimplex_apply_zero le_rfl zero_le_one,
      binomialSimplex_apply_one le_rfl zero_le_one, hkl1]
  linarith

/-- One-sided upper-tail binary KL divergence $D_>(p \Vert q) = 0$ if $p \le q$ and
$D((p, 1-p) \Vert (q, 1-q))$ if $p > q$. -/
noncomputable def oneSidedBinaryKLDiv (p q : ℝ) : ℝ :=
  if p ≤ q then 0 else binaryKLDiv p q

/-- Definitional unfolding of `oneSidedBinaryKLDiv`. -/
theorem oneSidedBinaryKLDiv_def (p q : ℝ) :
    oneSidedBinaryKLDiv p q = if p ≤ q then 0 else binaryKLDiv p q := (rfl)

/-- Evaluation of `oneSidedBinaryKLDiv` when $p \le q$. -/
@[simp]
theorem oneSidedBinaryKLDiv_of_le {p q : ℝ} (hpq : p ≤ q) : oneSidedBinaryKLDiv p q = 0 := by
  simp [oneSidedBinaryKLDiv_def, hpq]

/-- Evaluation of `oneSidedBinaryKLDiv` when $q < p$. -/
theorem oneSidedBinaryKLDiv_of_lt {p q : ℝ} (hqp : q < p) :
    oneSidedBinaryKLDiv p q = binaryKLDiv p q := by
  simp [oneSidedBinaryKLDiv_def, not_le.mpr hqp]

/-- Conjecture IV.1: $f(x) = \frac{2}{\sqrt{1 - x}} - 1$ is a
sample-independent MGF bound for the binomial KL divergence. -/
def BetterBinaryMGFConjecture : Prop :=
  IsSampleIndepBinomialKLMGFBound (fun x ↦ 2 / Real.sqrt (1 - x) - 1)

/-- Definitional unfolding of `BetterBinaryMGFConjecture`. -/
theorem betterBinaryMGFConjecture_def :
    BetterBinaryMGFConjecture =
      IsSampleIndepBinomialKLMGFBound (fun x ↦ 2 / Real.sqrt (1 - x) - 1) := (rfl)

/-- Conjecture IV.2: for every positive integer $n \ge 1$,
$t \in [0, n)$, and $p \in [0, 1]$, the one-sided binary KL divergence $D_>(B/n \Vert p)$ satisfies
$\mathbb{E}[\exp(t \cdot D_>(B/n \Vert p))] \le \frac{1}{\sqrt{1 - t/n}}$. -/
def HalfChiSquaredBinomialConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ), 0 ≤ t → t < (n : ℝ) → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
    mgf (fun c : Fin 2 → ℕ ↦ oneSidedBinaryKLDiv ((c 0 : ℝ) / (n : ℝ)) p)
      (multinomialMeasure n (binomialSimplex p)) t ≤ 1 / Real.sqrt (1 - t / (n : ℝ))

/-- Definitional unfolding of `HalfChiSquaredBinomialConjecture`. -/
theorem halfChiSquaredBinomialConjecture_def :
    HalfChiSquaredBinomialConjecture =
      (∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ), 0 ≤ t → t < (n : ℝ) → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
        mgf (fun c : Fin 2 → ℕ ↦ oneSidedBinaryKLDiv ((c 0 : ℝ) / (n : ℝ)) p)
          (multinomialMeasure n (binomialSimplex p)) t ≤ 1 / Real.sqrt (1 - t / (n : ℝ))) := (rfl)

end BinaryAndConjectures

/-! ### Multinomial chain-rule decomposition on `Fin (k + 1)` -/

section ChainRule

/-- Conditional probability simplex $P' = (p_0 / (1 - p_k), \dots, p_{k-1} / (1 - p_k))$ on
`Fin k` obtained by conditioning $P$ on avoiding the last outcome `Fin.last k`. -/
noncomputable def condTailSimplex {k : ℕ} (P : StdSimplex NNReal (Fin (k + 1)))
    (hlast : (P.weights (Fin.last k) : ℝ) < 1) : StdSimplex NNReal (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin k ↦
    Real.toNNReal ((P.weights i.castSucc : ℝ) / (1 - (P.weights (Fin.last k) : ℝ)))
  nonneg _ := bot_le
  total := by
    ext
    have hsum : ∑ i : Fin (k + 1), (P.weights i : ℝ) = 1 := sum_stdSimplex_weights_eq_one P
    rw [Fin.sum_univ_castSucc] at hsum
    have hden : 1 - (P.weights (Fin.last k) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlast)
    have h1p : 0 ≤ 1 - (P.weights (Fin.last k) : ℝ) := sub_nonneg.mpr hlast.le
    have hnn : ∀ i : Fin k,
        0 ≤ (P.weights i.castSucc : ℝ) / (1 - (P.weights (Fin.last k) : ℝ)) :=
      fun i ↦ div_nonneg (P.weights i.castSucc).coe_nonneg h1p
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_sum,
      Real.coe_toNNReal _ (hnn _), ← Finset.sum_div, NNReal.coe_one]
    rw [div_eq_iff hden, one_mul]
    linarith

/-- Coordinate evaluation of `condTailSimplex`. -/
@[simp]
theorem condTailSimplex_apply {k : ℕ} (P : StdSimplex NNReal (Fin (k + 1)))
    (hlast : (P.weights (Fin.last k) : ℝ) < 1) (i : Fin k) :
    ((condTailSimplex P hlast).weights i : ℝ) =
      (P.weights i.castSucc : ℝ) / (1 - (P.weights (Fin.last k) : ℝ)) := by
  have h1p : 0 ≤ 1 - (P.weights (Fin.last k) : ℝ) := sub_nonneg.mpr hlast.le
  simp [condTailSimplex,
    Real.coe_toNNReal _ (div_nonneg (P.weights i.castSucc).coe_nonneg h1p)]

/-- Chain-rule decomposition of `empiricalKLDiv` on `Fin (k + 1)` (Eq. (II.1)):
for any count vector $c : \mathrm{Fin}(k + 1) \to \mathbb{N}$ summing to $n \ge 1$ with
$p_{\mathrm{last}} < 1$ and $c_i = 0$ whenever $p_i = 0$,
$$V_{n, k+1, P}(c) = D_{\mathrm{bin}}(c_k / n \Vert p_k) +
\frac{n - c_k}{n} V_{n - c_k, k, P'}(c_{\text{init}}).$$ -/
theorem empiricalKLDiv_fin_succ_eq {k n : ℕ} (hn : 1 ≤ n)
    (P : StdSimplex NNReal (Fin (k + 1))) (hlast : (P.weights (Fin.last k) : ℝ) < 1)
    {c : Fin (k + 1) → ℕ} (hsum : ∑ i, c i = n)
    (hsupp : ∀ i, c i ≠ 0 → P.weights i ≠ 0) :
    empiricalKLDiv n P c =
      binaryKLDiv ((c (Fin.last k) : ℝ) / (n : ℝ)) (P.weights (Fin.last k) : ℝ) +
        (((n - c (Fin.last k) : ℕ) : ℝ) / (n : ℝ)) *
          empiricalKLDiv (n - c (Fin.last k)) (condTailSimplex P hlast)
            (fun i : Fin k ↦ c i.castSucc) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_split : (∑ i : Fin k, c i.castSucc) + c (Fin.last k) = n := by
    simpa only [Fin.sum_univ_castSucc] using hsum
  have hm_le : c (Fin.last k) ≤ n := by omega
  have hrem_cast : ((n - c (Fin.last k) : ℕ) : ℝ) = (n : ℝ) - (c (Fin.last k) : ℝ) :=
    Nat.cast_sub hm_le
  have h1p_pos : 0 < 1 - (P.weights (Fin.last k) : ℝ) := sub_pos.mpr hlast
  rw [empiricalKLDiv_eq_sum, Fin.sum_univ_castSucc, binaryKLDiv_def, empiricalKLDiv_eq_sum]
  by_cases hmn : c (Fin.last k) = n
  · have hzero_init : ∀ i : Fin k, c i.castSucc = 0 := by
      have h0 : ∑ i : Fin k, c i.castSucc = 0 := by omega
      intro i
      exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
    simp [hmn, hzero_init, div_self hn0]
  · have hm_lt : c (Fin.last k) < n := lt_of_le_of_ne hm_le hmn
    have hrem_pos : (0 : ℝ) < ((n - c (Fin.last k) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hrem_ne : ((n - c (Fin.last k) : ℕ) : ℝ) ≠ 0 := hrem_pos.ne'
    have hsub_div : 1 - (c (Fin.last k) : ℝ) / (n : ℝ) =
        ((n - c (Fin.last k) : ℕ) : ℝ) / (n : ℝ) := by
      rw [hrem_cast, sub_div, div_self hn0]
    have hsum_init_real : ∑ i : Fin k, (c i.castSucc : ℝ) =
        ((n - c (Fin.last k) : ℕ) : ℝ) := by
      have h0 : ∑ i : Fin k, c i.castSucc = n - c (Fin.last k) := by omega
      exact_mod_cast h0
    have hterm : ∀ i : Fin k,
        ((c i.castSucc : ℝ) / (n : ℝ)) *
          Real.log (((c i.castSucc : ℝ) / (n : ℝ)) / (P.weights i.castSucc : ℝ)) =
        (((n - c (Fin.last k) : ℕ) : ℝ) / (n : ℝ)) *
          (((c i.castSucc : ℝ) / ((n - c (Fin.last k) : ℕ) : ℝ)) *
            Real.log (((c i.castSucc : ℝ) / ((n - c (Fin.last k) : ℕ) : ℝ)) /
              ((condTailSimplex P hlast).weights i : ℝ))) +
        ((c i.castSucc : ℝ) / (n : ℝ)) *
          Real.log ((((n - c (Fin.last k) : ℕ) : ℝ) / (n : ℝ)) /
            (1 - (P.weights (Fin.last k) : ℝ))) := by
      intro i
      by_cases hci : c i.castSucc = 0
      · simp [hci]
      · have hpi_ne : (P.weights i.castSucc : ℝ) ≠ 0 :=
          NNReal.coe_ne_zero.mpr (hsupp i.castSucc hci)
        have hci_pos : (0 : ℝ) < (c i.castSucc : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hci)
        have hpi_pos : (0 : ℝ) < (P.weights i.castSucc : ℝ) :=
          lt_of_le_of_ne (P.weights i.castSucc).coe_nonneg (Ne.symm hpi_ne)
        simp only [condTailSimplex_apply]
        have hratio : ((c i.castSucc : ℝ) / (n : ℝ)) / (P.weights i.castSucc : ℝ) =
            (((c i.castSucc : ℝ) / ((n - c (Fin.last k) : ℕ) : ℝ)) /
              ((P.weights i.castSucc : ℝ) / (1 - (P.weights (Fin.last k) : ℝ)))) *
            ((((n - c (Fin.last k) : ℕ) : ℝ) / (n : ℝ)) /
              (1 - (P.weights (Fin.last k) : ℝ))) := by
          field_simp [hn0, hrem_ne, hpi_ne, h1p_pos.ne']
        have hlog1 : 0 < ((c i.castSucc : ℝ) / ((n - c (Fin.last k) : ℕ) : ℝ)) /
            ((P.weights i.castSucc : ℝ) / (1 - (P.weights (Fin.last k) : ℝ))) := by positivity
        have hlog2 : 0 < (((n - c (Fin.last k) : ℕ) : ℝ) / (n : ℝ)) /
            (1 - (P.weights (Fin.last k) : ℝ)) := by positivity
        rw [hratio, Real.log_mul hlog1.ne' hlog2.ne']
        field_simp [hn0, hrem_ne]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_div, hsum_init_real, ← hsub_div]
    ring

end ChainRule

end Papers.arxiv_1904_02291

end
