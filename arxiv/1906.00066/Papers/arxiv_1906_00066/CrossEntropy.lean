module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Binary Cross-Entropy and Closed-Form Optimal Score Transformation

This module defines the pointwise binary cross-entropy $H_b(p, q)$ (both real-valued and
$[0, \infty]$-valued guarding endpoints $q \in \{0, 1\}$) and the closed-form optimal
fairness-constrained score transformation $r^*(\mu; r)$, together with boundary evaluations,
interval preservation, stationarity, rank preservation, and joint continuity.

## Main declarations

- `Papers.arxiv_1906_00066.binaryCrossEntropy`,
  `Papers.arxiv_1906_00066.binaryCrossEntropyEReal`: binary cross-entropy and its $[0, \infty]$
  extended-real version guarding the boundary endpoints $q \in \{0, 1\}$.
- `Papers.arxiv_1906_00066.rStar`: closed-form optimal score transformation $r^*(\mu; r)$.
- `Papers.arxiv_1906_00066.rStar_strictMono_right`: rank-preserving property in $r$.
- `Papers.arxiv_1906_00066.continuousOn_rStar`, `Papers.arxiv_1906_00066.continuous_rStar_left`:
  joint continuity on $\mathbb{R} \times [0, 1]$ and continuity in $\mu$.

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Eq. `(eqn:crossentropy)`, Section 3 rank
preservation, Prop. `prop:rstar`, and Eq. `(eqn:r*)`).

## Formalization notes

None in this module; see `Papers/arxiv-1906.00066/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter Real Set
open scoped Topology

/-! ### Binary Cross-Entropy -/

/-- Binary cross-entropy $H_b(p, q) = -p \log q - (1 - p) \log(1 - q)$ on $\mathbb{R}$.
On $p \in [0, 1]$ and $q \in (0, 1)$ this equals `Real.binEntropy p + binaryKLDiv p q`. -/
noncomputable def binaryCrossEntropy (p q : ℝ) : ℝ :=
  -p * Real.log q - (1 - p) * Real.log (1 - q)

/-- Definitional expansion of `binaryCrossEntropy`. -/
lemma binaryCrossEntropy_def (p q : ℝ) :
    binaryCrossEntropy p q = -p * Real.log q - (1 - p) * Real.log (1 - q) := by
  unfold binaryCrossEntropy; rfl

/-- On the diagonal $q = p$, `binaryCrossEntropy p p` equals `Real.binEntropy p`. -/
@[simp] theorem binaryCrossEntropy_self (p : ℝ) :
    binaryCrossEntropy p p = Real.binEntropy p := by
  rw [binaryCrossEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

/-- Complement symmetry $H_b(1 - p, 1 - q) = H_b(p, q)$. -/
theorem binaryCrossEntropy_one_sub (p q : ℝ) :
    binaryCrossEntropy (1 - p) (1 - q) = binaryCrossEntropy p q := by
  rw [binaryCrossEntropy_def, binaryCrossEntropy_def]
  ring_nf

/-- At $q = 1/2$, $H_b(p, 1/2) = \log 2$ for every $p \in \mathbb{R}$. -/
theorem binaryCrossEntropy_half (p : ℝ) :
    binaryCrossEntropy p (1 / 2) = Real.log 2 := by
  rw [binaryCrossEntropy_def, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, one_div, Real.log_inv]
  ring

/-- Simp normal form of `binaryCrossEntropy_half`: $H_b(p, 2^{-1}) = \log 2$. -/
@[simp] theorem binaryCrossEntropy_inv_two (p : ℝ) :
    binaryCrossEntropy p 2⁻¹ = Real.log 2 := by
  rw [← one_div, binaryCrossEntropy_half]

/-- Decomposition $H_b(p, q) = H_b(p) + \mathrm{kl}(p \Vert q)$ for $q \notin \{0, 1\}$. -/
theorem binaryCrossEntropy_eq_binEntropy_add_binaryKLDiv (p : ℝ) {q : ℝ} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) :
    binaryCrossEntropy p q = Real.binEntropy p + InformationTheory.binaryKLDiv p q := by
  rw [binaryCrossEntropy_def, InformationTheory.binaryKLDiv_def,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hlog1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
    by_cases hp : p = 0
    · simp [hp]
    · rw [Real.log_div hp hq0]; ring
  have hlog2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    by_cases hp : p = 1
    · simp [hp]
    · rw [Real.log_div (sub_ne_zero.mpr (Ne.symm hp)) h1q]; ring
  linarith

/-- Gibbs inequality for binary cross-entropy: $H_b(p) \le H_b(p, q)$ for $p \in [0, 1]$,
$q \in (0, 1)$. -/
theorem binEntropy_le_binaryCrossEntropy {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Ioo 0 1) :
    Real.binEntropy p ≤ binaryCrossEntropy p q := by
  rw [binaryCrossEntropy_eq_binEntropy_add_binaryKLDiv p hq.1.ne' hq.2.ne]
  linarith [InformationTheory.binaryKLDiv_nonneg hp hq]

/-- Nonnegativity of `binaryCrossEntropy` on $[0, 1] \times (0, 1)$. -/
theorem binaryCrossEntropy_nonneg {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Ioo 0 1) :
    0 ≤ binaryCrossEntropy p q :=
  (Real.binEntropy_nonneg hp.1 hp.2).trans (binEntropy_le_binaryCrossEntropy hp hq)

/-- Joint continuity of `(p, q) ↦ binaryCrossEntropy p q` on `Set.univ ×ˢ Set.Ioo 0 1`. -/
theorem continuousOn_binaryCrossEntropy_prod :
    ContinuousOn (Function.uncurry binaryCrossEntropy) (Set.univ ×ˢ Ioo 0 1) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo 0 1
  have hlog1 : ContinuousOn (fun x : ℝ × ℝ ↦ Real.log x.2) S :=
    ContinuousOn.log continuousOn_snd fun _ hx ↦ hx.2.1.ne'
  have hlog2 : ContinuousOn (fun x : ℝ × ℝ ↦ Real.log (1 - x.2)) S :=
    ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_snd)
      fun _ hx ↦ (sub_pos.mpr hx.2.2).ne'
  have hfn : ContinuousOn
      (fun x : ℝ × ℝ ↦ -x.1 * Real.log x.2 - (1 - x.1) * Real.log (1 - x.2)) S :=
    (continuousOn_fst.neg.mul hlog1).sub (((continuousOn_const (c := (1 : ℝ))).sub
      continuousOn_fst).mul hlog2)
  exact hfn.congr fun x _ ↦ binaryCrossEntropy_def x.1 x.2

/-- Extended-real binary cross-entropy guarding endpoints $q \in \{0, 1\}$ with $0 \log 0 = 0$
and $p \log 0 = -\infty$ for $p > 0$ (and symmetrically at $q = 1$). -/
noncomputable def binaryCrossEntropyEReal (p q : ℝ) : EReal :=
  if q = 0 then (if p = 0 then 0 else ⊤)
  else if q = 1 then (if p = 1 then 0 else ⊤)
  else (binaryCrossEntropy p q : EReal)

/-- Definitional expansion of `binaryCrossEntropyEReal`. -/
lemma binaryCrossEntropyEReal_def (p q : ℝ) :
    binaryCrossEntropyEReal p q =
      if q = 0 then (if p = 0 then 0 else ⊤)
      else if q = 1 then (if p = 1 then 0 else ⊤)
      else (binaryCrossEntropy p q : EReal) := by
  unfold binaryCrossEntropyEReal; rfl

/-- On $q \in (0, 1)$, `binaryCrossEntropyEReal p q` coincides with
`(binaryCrossEntropy p q : EReal)`. -/
@[simp] theorem binaryCrossEntropyEReal_of_mem_Ioo (p : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 1) :
    binaryCrossEntropyEReal p q = (binaryCrossEntropy p q : EReal) := by
  simp [binaryCrossEntropyEReal_def, hq.1.ne', hq.2.ne]

/-- At $(0, 0)$, `binaryCrossEntropyEReal 0 0 = 0`. -/
@[simp] theorem binaryCrossEntropyEReal_zero_zero : binaryCrossEntropyEReal 0 0 = 0 := by
  simp [binaryCrossEntropyEReal_def]

/-- At $(1, 1)$, `binaryCrossEntropyEReal 1 1 = 0`. -/
@[simp] theorem binaryCrossEntropyEReal_one_one : binaryCrossEntropyEReal 1 1 = 0 := by
  simp [binaryCrossEntropyEReal_def]

/-- At $q = 0$ with $p \neq 0$, `binaryCrossEntropyEReal p 0 = ⊤`. -/
theorem binaryCrossEntropyEReal_zero_right_of_ne {p : ℝ} (hp : p ≠ 0) :
    binaryCrossEntropyEReal p 0 = ⊤ := by
  simp [binaryCrossEntropyEReal_def, hp]

/-- At $q = 1$ with $p \neq 1$, `binaryCrossEntropyEReal p 1 = ⊤`. -/
theorem binaryCrossEntropyEReal_one_right_of_ne {p : ℝ} (hp : p ≠ 1) :
    binaryCrossEntropyEReal p 1 = ⊤ := by
  simp [binaryCrossEntropyEReal_def, hp]

/-- Nonnegativity of `binaryCrossEntropyEReal` on $[0, 1] \times [0, 1]$. -/
theorem binaryCrossEntropyEReal_nonneg {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    0 ≤ binaryCrossEntropyEReal p q := by
  by_cases hq0 : q = 0
  · subst hq0; by_cases hp0 : p = 0 <;> simp [binaryCrossEntropyEReal_def, hp0]
  · by_cases hq1 : q = 1
    · subst hq1; by_cases hp1 : p = 1 <;> simp [binaryCrossEntropyEReal_def, hp1]
    · have hqIoo : q ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), lt_of_le_of_ne hq.2 hq1⟩
      rw [binaryCrossEntropyEReal_of_mem_Ioo p hqIoo]
      exact EReal.coe_nonneg.mpr (binaryCrossEntropy_nonneg hp hqIoo)

/-! ### Optimal Score Transformation `rStar` -/

/-- Closed-form optimal fairness-constrained score transformation $r^*(\mu; r)$. -/
noncomputable def rStar (μ r : ℝ) : ℝ :=
  if μ = 0 then r else (1 + μ - √((1 + μ) ^ 2 - 4 * r * μ)) / (2 * μ)

/-- Definitional expansion of `rStar`. -/
lemma rStar_def (μ r : ℝ) :
    rStar μ r = if μ = 0 then r else (1 + μ - √((1 + μ) ^ 2 - 4 * r * μ)) / (2 * μ) := by
  unfold rStar; rfl

/-- At $\mu = 0$, $r^*(0; r) = r$. -/
@[simp] theorem rStar_zero_left (r : ℝ) : rStar 0 r = r := by
  simp [rStar_def]

/-- Evaluation of `rStar` when $\mu \neq 0$. -/
theorem rStar_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) (r : ℝ) :
    rStar μ r = (1 + μ - √((1 + μ) ^ 2 - 4 * r * μ)) / (2 * μ) := by
  simp [rStar_def, hμ]

/-- For $r \in [0, 1]$, the discriminant $(1 + \mu)^2 - 4 r \mu$ is nonnegative. -/
theorem rStar_discriminant_nonneg (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    0 ≤ (1 + μ) ^ 2 - 4 * r * μ := by
  rcases le_total μ 0 with hμ | hμ
  · have : 0 ≤ -4 * r * μ := by nlinarith [hr.1]
    nlinarith [sq_nonneg (1 + μ)]
  · have : 4 * r * μ ≤ 4 * μ := by nlinarith [hr.2]
    nlinarith [sq_nonneg (1 - μ)]

/-- For $r \in (0, 1)$, the discriminant $(1 + \mu)^2 - 4 r \mu$ is strictly positive. -/
theorem rStar_discriminant_pos (μ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    0 < (1 + μ) ^ 2 - 4 * r * μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · rcases eq_or_lt_of_le hμ with rfl | hμlt
    · norm_num
    · have : 0 < -4 * r * μ := by nlinarith [hr.1, hμlt]
      nlinarith [sq_nonneg (1 + μ)]
  · have h4 : 4 * r * μ < 4 * μ := by nlinarith [hr.2]
    nlinarith [sq_nonneg (1 - μ)]

/-- Rationalized representation $r^*(\mu; r) = \frac{2r}{1 + \mu + \sqrt{(1+\mu)^2 - 4r\mu}}$
whenever $1 + \mu + \sqrt{(1+\mu)^2 - 4r\mu} \neq 0$. -/
theorem rStar_eq_div_add_sqrt {μ r : ℝ} (hr : r ∈ Icc 0 1)
    (hden : 1 + μ + √((1 + μ) ^ 2 - 4 * r * μ) ≠ 0) :
    rStar μ r = 2 * r / (1 + μ + √((1 + μ) ^ 2 - 4 * r * μ)) := by
  by_cases hμ : μ = 0
  · subst hμ
    have hsq : √((1 + (0 : ℝ)) ^ 2 - 4 * r * 0) = 1 := by norm_num
    rw [rStar_zero_left, hsq]; ring
  · rw [rStar_of_ne_zero hμ]
    have hΔ := rStar_discriminant_nonneg μ hr
    have hdiff : (1 + μ) ^ 2 - (√((1 + μ) ^ 2 - 4 * r * μ)) ^ 2 = 4 * r * μ := by
      rw [Real.sq_sqrt hΔ]; ring
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hμ) hden]
    linear_combination hdiff

/-- Exact piecewise formula for $r^*(\mu; 0)$. -/
theorem rStar_zero_right (μ : ℝ) :
    rStar μ 0 = if μ < -1 then 1 + 1 / μ else 0 := by
  by_cases hμ : μ = 0
  · subst hμ; norm_num
  · rw [rStar_of_ne_zero hμ]
    have hmul0 : 4 * (0 : ℝ) * μ = 0 := by ring
    rw [hmul0, sub_zero]
    split_ifs with hlt
    · have h1μ : 1 + μ ≤ 0 := by linarith
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos h1μ]
      field_simp [hμ]; ring
    · have h1μ : 0 ≤ 1 + μ := by linarith
      rw [Real.sqrt_sq h1μ]
      simp

/-- Exact piecewise formula for $r^*(\mu; 1)$. -/
theorem rStar_one_right (μ : ℝ) :
    rStar μ 1 = if 1 < μ then 1 / μ else 1 := by
  by_cases hμ : μ = 0
  · subst hμ; norm_num
  · rw [rStar_of_ne_zero hμ]
    have hsq : (1 + μ) ^ 2 - 4 * (1 : ℝ) * μ = (1 - μ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs]
    split_ifs with hgt
    · have h1μ : 1 - μ ≤ 0 := by linarith
      rw [abs_of_nonpos h1μ]
      field_simp [hμ]; ring
    · have h1μ : 0 ≤ 1 - μ := by linarith
      rw [abs_of_nonneg h1μ]
      field_simp [hμ]; ring

/-- Quadratic optimality equation $\mu (r^*)^2 - (1 + \mu) r^* + r = 0$. -/
theorem rStar_quadratic (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    μ * (rStar μ r) ^ 2 - (1 + μ) * rStar μ r + r = 0 := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [rStar_of_ne_zero hμ]
    set s := √((1 + μ) ^ 2 - 4 * r * μ)
    have hsq : s ^ 2 = (1 + μ) ^ 2 - 4 * r * μ := Real.sq_sqrt (rStar_discriminant_nonneg μ hr)
    have halg : μ * ((1 + μ - s) / (2 * μ)) ^ 2 - (1 + μ) * ((1 + μ - s) / (2 * μ)) + r =
        (s ^ 2 - ((1 + μ) ^ 2 - 4 * r * μ)) / (4 * μ) := by
      field_simp [hμ]; ring
    rw [halg, hsq, sub_self, zero_div]

/-- Strict interior preservation: $r \in (0, 1) \implies r^*(\mu; r) \in (0, 1)$ for all
$\mu \in \mathbb{R}$. -/
theorem rStar_mem_Ioo (μ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    rStar μ r ∈ Ioo 0 1 := by
  by_cases hμ : μ = 0
  · simpa [hμ] using hr
  · have hq_pos : 0 < rStar μ r := by
      rcases lt_or_gt_of_ne hμ with hneg | hpos
      · have hnum : 1 + μ - √((1 + μ) ^ 2 - 4 * r * μ) < 0 := by
          have : |1 + μ| < √((1 + μ) ^ 2 - 4 * r * μ) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hr.1, hneg])
          linarith [le_abs_self (1 + μ)]
        rw [rStar_of_ne_zero hμ]
        exact div_pos_of_neg_of_neg hnum (by linarith)
      · have hnum : 0 < 1 + μ - √((1 + μ) ^ 2 - 4 * r * μ) := by
          have : √((1 + μ) ^ 2 - 4 * r * μ) < 1 + μ := by
            refine (Real.sqrt_lt' (by linarith)).2 ?_
            nlinarith [hr.1, hpos]
          linarith
        rw [rStar_of_ne_zero hμ]
        exact div_pos hnum (by linarith)
    have hq_lt1 : rStar μ r < 1 := by
      rcases lt_or_gt_of_ne hμ with hneg | hpos
      · have hnum : 2 * μ < 1 + μ - √((1 + μ) ^ 2 - 4 * r * μ) := by
          have : √((1 + μ) ^ 2 - 4 * r * μ) < 1 - μ := by
            refine (Real.sqrt_lt' (by linarith)).2 ?_
            nlinarith [hr.2, hneg]
          linarith
        rw [rStar_of_ne_zero hμ]
        exact (div_lt_one_of_neg (by linarith)).2 hnum
      · have hnum : 1 + μ - √((1 + μ) ^ 2 - 4 * r * μ) < 2 * μ := by
          have : |1 - μ| < √((1 + μ) ^ 2 - 4 * r * μ) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hr.2, hpos])
          linarith [le_abs_self (1 - μ), neg_le_abs (1 - μ)]
        rw [rStar_of_ne_zero hμ]
        exact (div_lt_one (by linarith)).2 hnum
    exact ⟨hq_pos, hq_lt1⟩

/-- Closed-interval preservation: $r \in [0, 1] \implies r^*(\mu; r) \in [0, 1]$ for all
$\mu \in \mathbb{R}$. -/
theorem rStar_mem_Icc (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    rStar μ r ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [rStar_zero_right]
    split_ifs with hlt
    · have h1 : -1 ≤ 1 / μ := (le_div_iff_of_neg (by linarith)).2 (by linarith)
      have h2 : 1 / μ < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · rw [rStar_one_right]
      split_ifs with hgt
      · exact ⟨(div_pos one_pos (by linarith)).le, (div_le_one (by linarith)).2 hgt.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · have h := rStar_mem_Ioo μ ⟨hr0, hr1⟩
      exact ⟨h.1.le, h.2.le⟩

/-- Stationarity optimality condition $\frac{r}{r^*} - \frac{1 - r}{1 - r^*} - \mu = 0$ for
$r \in (0, 1)$. -/
theorem rStar_optCond (μ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    r / rStar μ r - (1 - r) / (1 - rStar μ r) - μ = 0 := by
  have hmem := rStar_mem_Ioo μ hr
  have h0 : rStar μ r ≠ 0 := hmem.1.ne'
  have h1 : 1 - rStar μ r ≠ 0 := sub_ne_zero.2 hmem.2.ne.symm
  have hq := rStar_quadratic μ ⟨hr.1.le, hr.2.le⟩
  field_simp [h0, h1]
  linarith

/-- Rank-preserving property (`20-1143.tex` Section 3): for fixed $\mu \in \mathbb{R}$,
$r \mapsto r^*(\mu; r)$ is strictly increasing on $[0, 1]$. -/
theorem rStar_strictMono_right (μ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂)
    (hr₂ : r₂ ≤ 1) : rStar μ r₁ < rStar μ r₂ := by
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · rw [rStar_of_ne_zero hneg.ne, rStar_of_ne_zero hneg.ne]
    have hΔ1 : 0 ≤ (1 + μ) ^ 2 - 4 * r₁ * μ := rStar_discriminant_nonneg μ ⟨hr₁, hlt.le.trans hr₂⟩
    have hΔ12 : (1 + μ) ^ 2 - 4 * r₁ * μ < (1 + μ) ^ 2 - 4 * r₂ * μ := by nlinarith
    have hsq : √((1 + μ) ^ 2 - 4 * r₁ * μ) < √((1 + μ) ^ 2 - 4 * r₂ * μ) :=
      Real.sqrt_lt_sqrt hΔ1 hΔ12
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr (by linarith))
  · simpa using hlt
  · rw [rStar_of_ne_zero hpos.ne', rStar_of_ne_zero hpos.ne']
    have hΔ2 : 0 ≤ (1 + μ) ^ 2 - 4 * r₂ * μ := rStar_discriminant_nonneg μ ⟨hr₁.trans hlt.le, hr₂⟩
    have hΔ21 : (1 + μ) ^ 2 - 4 * r₂ * μ < (1 + μ) ^ 2 - 4 * r₁ * μ := by nlinarith
    have hsq : √((1 + μ) ^ 2 - 4 * r₂ * μ) < √((1 + μ) ^ 2 - 4 * r₁ * μ) :=
      Real.sqrt_lt_sqrt hΔ2 hΔ21
    exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Symmetry $r^*(-\mu; 1 - r) = 1 - r^*(\mu; r)$. -/
theorem rStar_neg_one_sub (μ r : ℝ) : rStar (-μ) (1 - r) = 1 - rStar μ r := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [rStar_of_ne_zero (neg_ne_zero.mpr hμ), rStar_of_ne_zero hμ]
    have hΔ : (1 + -μ) ^ 2 - 4 * (1 - r) * -μ = (1 + μ) ^ 2 - 4 * r * μ := by ring
    rw [hΔ]; field_simp [hμ]; ring

/-- Joint continuity of $(\mu, r) \mapsto r^*(\mu; r)$ on $\mathbb{R} \times [0, 1]$. -/
theorem continuousOn_rStar :
    ContinuousOn (fun p : ℝ × ℝ ↦ rStar p.1 p.2) (Set.univ ×ˢ Icc 0 1) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Icc 0 1
  have hΔ : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.1) ^ 2 - 4 * p.2 * p.1) S :=
    (((continuousOn_const.add continuousOn_fst).pow 2).sub
      ((continuousOn_const.mul continuousOn_snd).mul continuousOn_fst))
  have hsqrt : ContinuousOn (fun p : ℝ × ℝ ↦ √((1 + p.1) ^ 2 - 4 * p.2 * p.1)) S :=
    hΔ.sqrt
  intro p hp
  by_cases hμ : p.1 = 0
  · have hden_pos : 0 < 1 + p.1 + √((1 + p.1) ^ 2 - 4 * p.2 * p.1) := by
      rw [hμ]; norm_num
    have hden_cont : Continuous (fun x : ℝ × ℝ ↦ 1 + x.1 + √((1 + x.1) ^ 2 - 4 * x.2 * x.1)) :=
      (continuous_const.add continuous_fst).add
        ((((continuous_const.add continuous_fst).pow 2).sub
          ((continuous_const.mul continuous_snd).mul continuous_fst)).sqrt)
    have hnhds : ∀ᶠ x in 𝓝 p, 1 + x.1 + √((1 + x.1) ^ 2 - 4 * x.2 * x.1) ≠ 0 :=
      hden_cont.continuousAt.eventually_ne hden_pos.ne'
    have hrat_cont : ContinuousWithinAt
        (fun x : ℝ × ℝ ↦ 2 * x.2 / (1 + x.1 + √((1 + x.1) ^ 2 - 4 * x.2 * x.1))) S p :=
      ((continuousOn_const.mul continuousOn_snd).continuousWithinAt hp).div
        (hden_cont.continuousAt.continuousWithinAt) hden_pos.ne'
    refine hrat_cont.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with x hxS hxden
      exact rStar_eq_div_add_sqrt hxS.2 hxden
    · exact rStar_eq_div_add_sqrt hp.2 hden_pos.ne'
  · have hnum_cont : ContinuousWithinAt
        (fun x : ℝ × ℝ ↦ 1 + x.1 - √((1 + x.1) ^ 2 - 4 * x.2 * x.1)) S p :=
      ((continuousOn_const.add continuousOn_fst).sub hsqrt).continuousWithinAt hp
    have hden_cont : ContinuousWithinAt (fun x : ℝ × ℝ ↦ 2 * x.1) S p :=
      (continuousOn_const.mul continuousOn_fst).continuousWithinAt hp
    have hcont : ContinuousWithinAt
        (fun x : ℝ × ℝ ↦ (1 + x.1 - √((1 + x.1) ^ 2 - 4 * x.2 * x.1)) / (2 * x.1)) S p :=
      hnum_cont.div hden_cont (mul_ne_zero two_ne_zero hμ)
    have hne : ∀ᶠ x in 𝓝[S] p, x.1 ≠ 0 :=
      nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually_ne hμ)
    refine hcont.congr_of_eventuallyEq ?_ (rStar_of_ne_zero hμ p.2)
    filter_upwards [hne] with x hx
    exact rStar_of_ne_zero hx x.2

/-- Continuity of $\mu \mapsto r^*(\mu; r)$ on $\mathbb{R}$ for $r \in [0, 1]$. -/
theorem continuous_rStar_left {r : ℝ} (hr : r ∈ Icc 0 1) : Continuous (fun μ ↦ rStar μ r) :=
  continuousOn_univ.mp <|
    continuousOn_rStar.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨trivial, hr⟩

end Papers.arxiv_1906_00066
