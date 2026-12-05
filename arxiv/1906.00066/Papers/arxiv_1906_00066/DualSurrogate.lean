module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1–78 / arXiv:1906.00066v3,
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.CrossEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dual Surrogate Integrand: Optimality, Convexity, Derivatives, and Continuity

This module defines the dual surrogate $g(\mu; r) = -H_b(r, r^*(\mu; r)) - \mu r^*(\mu; r)$ and
develops its complete analytic API: global pointwise optimality over $q \in [0, 1]$ (in `EReal`
and `ℝ`), uniqueness of the maximizer, convexity, envelope derivative $g'(\mu; r) = -r^*(\mu; r)$,
$1$-Lipschitz continuity (Lemma 19, `lem:gLipschitz`), linear growth and oscillation bounds,
joint continuity on $\mathbb{R} \times [0, 1]$, $1$-Lipschitz continuity of $r^*(\mu; r)$ in $\mu$,
the second derivative $s(\mu; r) = -\partial r^*(\mu; r) / \partial \mu \in [0, 1]$, and the
cross-entropy Lipschitz bound in $\mu$.

## Main declarations

- `Papers.arxiv_1906_00066.dualSurrogate`: dual integrand $g(\mu; r)$.
- `Papers.arxiv_1906_00066.neg_binaryCrossEntropyEReal_sub_le_dualSurrogate`,
  `Papers.arxiv_1906_00066.neg_binaryCrossEntropyEReal_sub_eq_dualSurrogate_iff`: pointwise
  global optimality and uniqueness of $r^*(\mu; r)$ over $[0, 1]$.
- `Papers.arxiv_1906_00066.convexOn_dualSurrogate`: convexity of $\mu \mapsto g(\mu; r)$.
- `Papers.arxiv_1906_00066.hasDerivAt_dualSurrogate`: envelope derivative
  $g'(\mu; r) = -r^*(\mu; r)$ at every $\mu \in \mathbb{R}$ and $r \in [0, 1]$.
- `Papers.arxiv_1906_00066.abs_dualSurrogate_sub_le`,
  `Papers.arxiv_1906_00066.abs_dualSurrogate_le`,
  `Papers.arxiv_1906_00066.dualSurrogate_ge_neg_log_two_sub_half`,
  `Papers.arxiv_1906_00066.dualSurrogate_le_max_zero_neg`,
  `Papers.arxiv_1906_00066.continuousOn_dualSurrogate`: $1$-Lipschitz (Lemma 19), linear and
  oscillation bounds, and joint continuity.
- `Papers.arxiv_1906_00066.hasDerivAt_neg_rStar`,
  `Papers.arxiv_1906_00066.rStar_antitone_left`,
  `Papers.arxiv_1906_00066.abs_rStar_sub_le`,
  `Papers.arxiv_1906_00066.sSurrogate`,
  `Papers.arxiv_1906_00066.sSurrogate_nonneg`,
  `Papers.arxiv_1906_00066.sSurrogate_le_one`,
  `Papers.arxiv_1906_00066.abs_binaryCrossEntropy_rStar_sub_le`: second derivative $s(\mu; r)$,
  $1$-Lipschitzness of $r^*(\mu; r)$ in $\mu$, and cross-entropy variation bound.

## Source correspondence

Corresponds to `arXiv:1906.00066v3` / JMLR 22 (2021) (`20-1143.tex` Prop. 1 `prop:rstar`,
Eq. `(eqn:g)`, Lemma 19 `lem:gLipschitz`, and Eqs. `(eqn:df(tlambda))`–`(eqn:d2f(tlambda))`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter Real Set
open scoped Topology

/-- Dual integrand $g(\mu; r) = -H_b(r, r^*(\mu; r)) - \mu\, r^*(\mu; r)$. -/
noncomputable def dualSurrogate (μ r : ℝ) : ℝ :=
  -binaryCrossEntropy r (rStar μ r) - μ * rStar μ r

/-- Definitional expansion of `dualSurrogate`. -/
lemma dualSurrogate_def (μ r : ℝ) :
    dualSurrogate μ r = -binaryCrossEntropy r (rStar μ r) - μ * rStar μ r := by
  unfold dualSurrogate; rfl

/-- At $\mu = 0$, $g(0; r) = -H_b(r, r) = -\mathrm{binEntropy}(r)$. -/
@[simp] theorem dualSurrogate_zero_left (r : ℝ) :
    dualSurrogate 0 r = -Real.binEntropy r := by
  simp [dualSurrogate_def]

/-- Symmetry $g(-\mu; 1 - r) - \mu = g(\mu; r)$. -/
theorem dualSurrogate_neg_one_sub (μ r : ℝ) :
    dualSurrogate (-μ) (1 - r) - μ = dualSurrogate μ r := by
  rw [dualSurrogate_def, dualSurrogate_def, rStar_neg_one_sub, binaryCrossEntropy_one_sub]
  ring

/-- For $r \in [0, 1]$, `dualSurrogate μ r` matches the guarded extended-real expression
`-binaryCrossEntropyEReal r (rStar μ r) - (μ * rStar μ r : EReal)`. -/
theorem dualSurrogate_eq_ereal (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    (dualSurrogate μ r : EReal) =
      -binaryCrossEntropyEReal r (rStar μ r) - ((μ * rStar μ r : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · by_cases hlt : μ < -1
    · have hmem : 1 + 1 / μ ∈ Ioo (0 : ℝ) 1 := by
        have h1 : -1 < 1 / μ := (lt_div_iff_of_neg (by linarith)).2 (by linarith)
        have h2 : 1 / μ < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
        exact ⟨by linarith, by linarith⟩
      rw [dualSurrogate_def, rStar_zero_right]
      simp only [hlt, ↓reduceIte]
      rw [binaryCrossEntropyEReal_of_mem_Ioo 0 hmem, ← EReal.coe_neg, ← EReal.coe_sub]
    · simp [dualSurrogate_def, rStar_zero_right, hlt]
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · by_cases hgt : 1 < μ
      · have hmem : 1 / μ ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).2 hgt⟩
        rw [dualSurrogate_def, rStar_one_right]
        simp only [hgt, ↓reduceIte]
        rw [binaryCrossEntropyEReal_of_mem_Ioo 1 hmem, ← EReal.coe_neg, ← EReal.coe_sub]
      · simp [dualSurrogate_def, rStar_one_right, hgt]
    · have hmem := rStar_mem_Ioo μ ⟨hr0, hr1⟩
      rw [dualSurrogate_def, binaryCrossEntropyEReal_of_mem_Ioo r hmem,
        ← EReal.coe_neg, ← EReal.coe_sub]

private lemma concaveOn_le_of_hasDerivAt {S : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ S φ)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hderiv : HasDerivAt φ 0 x) :
    φ y ≤ φ x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hs := hφ.slope_le_of_hasDerivAt hx hy hxy hderiv
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at hs
    linarith
  · exact le_rfl
  · have hs := hφ.le_slope_of_hasDerivAt hy hx hyx hderiv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hyx)] at hs
    linarith

private lemma neg_binaryCrossEntropy_sub_le_of_Ioo {μ r q : ℝ} (hr : r ∈ Icc 0 1)
    (hq : q ∈ Ioo 0 1) :
    -binaryCrossEntropy r q - μ * q ≤ dualSurrogate μ r := by
  let φ : ℝ → ℝ := fun t ↦ r * Real.log t + (1 - r) * Real.log (1 - t) - μ * t
  have hφ_eq : ∀ t, φ t = -binaryCrossEntropy r t - μ * t := fun t ↦ by
    dsimp [φ]; rw [binaryCrossEntropy_def]; ring
  have hφ_conc : ConcaveOn ℝ (Ioo 0 1) φ := by
    refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hc1 := strictConcaveOn_log_Ioi.concaveOn.2 hx.1 hy.1 ha hb hab
    have hc2 := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
      ha hb hab
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]; linarith
    rw [← hlin] at hc2
    simp only [smul_eq_mul] at hc1 hc2 ⊢
    have hmul1 := mul_le_mul_of_nonneg_left hc1 hr.1
    have hmul2 := mul_le_mul_of_nonneg_left hc2 (sub_nonneg.mpr hr.2)
    dsimp [φ]
    linarith
  have hφ_deriv : ∀ {t : ℝ}, t ∈ Ioo 0 1 →
      HasDerivAt φ (r / t - (1 - r) / (1 - t) - μ) t := fun {t} ht ↦ by
    have hd1 := ((Real.hasDerivAt_log ht.1.ne').const_mul r)
    have hd2 := (((Real.hasDerivAt_log (sub_pos.mpr ht.2).ne').comp t
      ((hasDerivAt_id t).const_sub (1 : ℝ))).const_mul (1 - r))
    have hd3 := (hasDerivAt_id t).const_mul μ
    exact ((hd1.fun_add hd2).fun_sub hd3).congr_deriv (by ring)
  rw [← hφ_eq q, dualSurrogate_def, ← hφ_eq (rStar μ r)]
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [rStar_zero_right]
    split_ifs with hlt
    · set q₀ := 1 + 1 / μ
      have hq₀ : q₀ ∈ Ioo (0 : ℝ) 1 := by
        have h1 : -1 < 1 / μ := (lt_div_iff_of_neg (by linarith)).2 (by linarith)
        have h2 : 1 / μ < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hd0 : (0 : ℝ) / q₀ - (1 - 0) / (1 - q₀) - μ = 0 := by
        dsimp [q₀]; field_simp [hlt.ne]; simp [inv_inv]
      have hderiv := hφ_deriv hq₀
      rw [hd0] at hderiv
      exact concaveOn_le_of_hasDerivAt hφ_conc hq₀ hq hderiv
    · have hlog : Real.log (1 - q) < -q := by
        have h1 := Real.log_lt_sub_one_of_pos (sub_pos.mpr hq.2) (by linarith [hq.1])
        linarith
      have hnonneg : 0 ≤ (1 + μ) * q := mul_nonneg (by linarith) hq.1.le
      have hφ0 : φ 0 = 0 := by dsimp [φ]; simp
      rw [hφ0]
      dsimp [φ]
      simp only [zero_mul, zero_add, sub_zero, one_mul]
      linarith
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · rw [rStar_one_right]
      split_ifs with hgt
      · set q₁ := 1 / μ
        have hq₁ : q₁ ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).2 hgt⟩
        have hd1 : (1 : ℝ) / q₁ - (1 - 1) / (1 - q₁) - μ = 0 := by
          dsimp [q₁]; rw [sub_self, zero_div, sub_zero, one_div_one_div, sub_self]
        have hderiv := hφ_deriv hq₁
        rw [hd1] at hderiv
        exact concaveOn_le_of_hasDerivAt hφ_conc hq₁ hq hderiv
      · have hlog : Real.log q < q - 1 :=
          Real.log_lt_sub_one_of_pos hq.1 hq.2.ne
        have hφ1 : φ 1 = -μ := by dsimp [φ]; simp
        rw [hφ1]
        dsimp [φ]
        simp only [one_mul, sub_self, zero_mul, add_zero]
        nlinarith [sub_nonneg.mpr hq.2.le]
    · have hqStar := rStar_mem_Ioo μ ⟨hr0, hr1⟩
      have hderiv := hφ_deriv hqStar
      rw [rStar_optCond μ ⟨hr0, hr1⟩] at hderiv
      exact concaveOn_le_of_hasDerivAt hφ_conc hqStar hq hderiv

private lemma neg_binaryCrossEntropy_sub_lt_of_Ioo_ne {μ r q : ℝ} (hr : r ∈ Icc 0 1)
    (hq : q ∈ Ioo 0 1) (hne : q ≠ rStar μ r) :
    -binaryCrossEntropy r q - μ * q < dualSurrogate μ r := by
  let φ : ℝ → ℝ := fun t ↦ r * Real.log t + (1 - r) * Real.log (1 - t) - μ * t
  have hφ_eq : ∀ t, φ t = -binaryCrossEntropy r t - μ * t := fun t ↦ by
    dsimp [φ]; rw [binaryCrossEntropy_def]; ring
  have hmid : (q + rStar μ r) / 2 ∈ Ioo 0 1 := by
    have hmem := rStar_mem_Icc μ hr
    constructor <;> linarith [hq.1, hq.2, hmem.1, hmem.2]
  have hlt_strict : ∀ {a b : ℝ}, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 → a ≠ b →
      (1 / 2 : ℝ) * φ a + (1 / 2 : ℝ) * φ b < φ ((a + b) / 2) := by
    intro a b ha hb hab
    have h1a : 0 < 1 - a := sub_pos.mpr ha.2
    have h1b : 0 < 1 - b := sub_pos.mpr hb.2
    have hl1 : (1 / 2 : ℝ) * Real.log a + (1 / 2 : ℝ) * Real.log b <
        Real.log ((a + b) / 2) := by
      have hc := strictConcaveOn_log_Ioi.2 ha.1 hb.1 hab (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      convert hc using 2; simp only [smul_eq_mul]; ring
    have hl2 : (1 / 2 : ℝ) * Real.log (1 - a) + (1 / 2 : ℝ) * Real.log (1 - b) <
        Real.log (1 - (a + b) / 2) := by
      have hc := strictConcaveOn_log_Ioi.2 h1a h1b (by intro he; exact hab (by linarith))
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      convert hc using 2; simp only [smul_eq_mul]; ring
    dsimp [φ]
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · linarith
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · linarith
      · have hmul1 := mul_lt_mul_of_pos_left hl1 hr0
        have hmul2 := mul_lt_mul_of_pos_left hl2 (sub_pos.mpr hr1)
        linarith
  by_contra! hge
  have hle := neg_binaryCrossEntropy_sub_le_of_Ioo (μ := μ) hr hq
  have heq : φ q = dualSurrogate μ r := le_antisymm (hφ_eq q ▸ hle) (hφ_eq q ▸ hge)
  by_cases hstar_in : rStar μ r ∈ Ioo 0 1
  · have hlt := hlt_strict hq hstar_in hne
    have hmid_le := neg_binaryCrossEntropy_sub_le_of_Ioo (μ := μ) hr hmid
    rw [heq, hφ_eq (rStar μ r), ← dualSurrogate_def] at hlt
    rw [← hφ_eq] at hmid_le
    linarith
  · rw [← hφ_eq q] at hle
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [rStar_zero_right] at hstar_in hne
      have hnot : ¬ μ < -1 := by
        intro hlt
        have : 1 + 1 / μ ∈ Ioo (0 : ℝ) 1 := by
          have h1 : -1 < 1 / μ := (lt_div_iff_of_neg (by linarith)).2 (by linarith)
          have h2 : 1 / μ < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
          exact ⟨by linarith, by linarith⟩
        simp only [hlt, ↓reduceIte] at hstar_in; exact hstar_in this
      simp only [hnot, ↓reduceIte] at hne
      have hds : dualSurrogate μ 0 = 0 := by
        rw [dualSurrogate_def, rStar_zero_right]; simp [hnot]
      have hlog : Real.log (1 - q) < -q := by
        have := Real.log_lt_sub_one_of_pos (sub_pos.mpr hq.2) (by linarith [hq.1])
        linarith
      have hnonneg : 0 ≤ (1 + μ) * q := mul_nonneg (by linarith) hq.1.le
      rw [hds] at heq
      dsimp [φ] at heq; simp only [zero_mul, zero_add, sub_zero, one_mul] at heq
      linarith
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · rw [rStar_one_right] at hstar_in hne
        have hnot : ¬ 1 < μ := by
          intro hgt
          have : 1 / μ ∈ Ioo (0 : ℝ) 1 :=
            ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).2 hgt⟩
          simp only [hgt, ↓reduceIte] at hstar_in; exact hstar_in this
        simp only [hnot, ↓reduceIte] at hne
        have hds : dualSurrogate μ 1 = -μ := by
          rw [dualSurrogate_def, rStar_one_right]; simp [hnot]
        have hlog : Real.log q < q - 1 := Real.log_lt_sub_one_of_pos hq.1 hq.2.ne
        rw [hds] at heq
        dsimp [φ] at heq; simp only [one_mul, sub_self, zero_mul, add_zero] at heq
        nlinarith [sub_nonneg.mpr hq.2.le]
      · exact hstar_in (rStar_mem_Ioo μ ⟨hr0, hr1⟩)

private lemma dualSurrogate_zero_neg_lt_zero {μ : ℝ} (hlt : μ < -1) :
    0 < dualSurrogate μ 0 := by
  rw [dualSurrogate_def, rStar_zero_right]
  simp only [hlt, ↓reduceIte, binaryCrossEntropy_def, neg_zero, zero_mul, zero_sub, sub_zero,
    one_mul, neg_neg]
  have hlog : Real.log (-μ) < -μ - 1 :=
    Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  have hsub : 1 - (1 + 1 / μ) = (-μ)⁻¹ := by field_simp [hlt.ne]; ring
  rw [hsub, Real.log_inv]
  have hmul : μ * (1 + 1 / μ) = μ + 1 := by
    rw [mul_add, mul_one, one_div, mul_inv_cancel₀ (by linarith)]
  linarith

private lemma neg_lt_dualSurrogate_one {μ : ℝ} (hgt : 1 < μ) :
    -μ < dualSurrogate μ 1 := by
  rw [dualSurrogate_def, rStar_one_right]
  simp only [hgt, ↓reduceIte, binaryCrossEntropy_def, neg_mul, one_mul, sub_self, zero_mul,
    sub_zero, neg_neg]
  have hlog : Real.log μ < μ - 1 := Real.log_lt_sub_one_of_pos (by linarith) hgt.ne'
  rw [one_div, Real.log_inv, mul_inv_cancel₀ (by linarith : μ ≠ 0)]
  linarith

/-- Pointwise global optimality of $r^*(\mu; r)$ over $q \in [0, 1]$ in `EReal`:
$-H_b(r, q) - \mu q \le g(\mu; r)$, with equality iff $q = r^*(\mu; r)$. -/
theorem neg_binaryCrossEntropyEReal_sub_le_dualSurrogate {μ r q : ℝ} (hr : r ∈ Icc 0 1)
    (hq : q ∈ Icc 0 1) :
    -binaryCrossEntropyEReal r q - ((μ * q : ℝ) : EReal) ≤ (dualSurrogate μ r : EReal) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hr0 : r = 0
    · subst hr0
      have hlhs : -binaryCrossEntropyEReal 0 0 - ((μ * 0 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
        simp
      rw [hlhs, EReal.coe_le_coe_iff]
      by_cases hlt : μ < -1
      · exact (dualSurrogate_zero_neg_lt_zero hlt).le
      · rw [dualSurrogate_def, rStar_zero_right]; simp [hlt]
    · rw [binaryCrossEntropyEReal_zero_right_of_ne hr0]
      simp
  · by_cases hq1 : q = 1
    · subst hq1
      by_cases hr1 : r = 1
      · subst hr1
        have hlhs : -binaryCrossEntropyEReal 1 1 - ((μ * 1 : ℝ) : EReal) = ((-μ : ℝ) : EReal) := by
          simp [← EReal.coe_neg]
        rw [hlhs, EReal.coe_le_coe_iff]
        by_cases hgt : 1 < μ
        · exact (neg_lt_dualSurrogate_one hgt).le
        · rw [dualSurrogate_def, rStar_one_right]; simp [hgt]
      · rw [binaryCrossEntropyEReal_one_right_of_ne hr1]
        simp
    · have hqIoo : q ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), lt_of_le_of_ne hq.2 hq1⟩
      rw [binaryCrossEntropyEReal_of_mem_Ioo r hqIoo, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      exact neg_binaryCrossEntropy_sub_le_of_Ioo hr hqIoo

/-- Strict pointwise optimality: equality `-binaryCrossEntropyEReal r q - μ q = dualSurrogate μ r`
holds on $[0, 1]$ if and only if $q = r^*(\mu; r)$. -/
theorem neg_binaryCrossEntropyEReal_sub_eq_dualSurrogate_iff {μ r q : ℝ} (hr : r ∈ Icc 0 1)
    (hq : q ∈ Icc 0 1) :
    -binaryCrossEntropyEReal r q - ((μ * q : ℝ) : EReal) = (dualSurrogate μ r : EReal) ↔
      q = rStar μ r := by
  refine ⟨fun heq ↦ ?_, fun hqeq ↦ hqeq ▸ (dualSurrogate_eq_ereal μ hr).symm⟩
  by_contra hne
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hr0 : r = 0
    · subst hr0
      rw [rStar_zero_right] at hne
      have hlt : μ < -1 := by
        by_contra hnot
        apply hne
        simp [hnot]
      rw [binaryCrossEntropyEReal_zero_zero, neg_zero, mul_zero, EReal.coe_zero, sub_zero,
        ← EReal.coe_zero, EReal.coe_eq_coe_iff] at heq
      linarith [dualSurrogate_zero_neg_lt_zero hlt]
    · rw [binaryCrossEntropyEReal_zero_right_of_ne hr0] at heq
      simp at heq
  · by_cases hq1 : q = 1
    · subst hq1
      by_cases hr1 : r = 1
      · subst hr1
        rw [rStar_one_right] at hne
        have hgt : 1 < μ := by
          by_contra hnot
          apply hne
          simp [hnot]
        rw [binaryCrossEntropyEReal_one_one, neg_zero, mul_one, zero_sub, ← EReal.coe_neg,
          EReal.coe_eq_coe_iff] at heq
        linarith [neg_lt_dualSurrogate_one hgt]
      · rw [binaryCrossEntropyEReal_one_right_of_ne hr1] at heq
        simp at heq
    · have hqIoo : q ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), lt_of_le_of_ne hq.2 hq1⟩
      rw [binaryCrossEntropyEReal_of_mem_Ioo r hqIoo, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff] at heq
      exact absurd heq (neg_binaryCrossEntropy_sub_lt_of_Ioo_ne hr hqIoo hne).ne

/-- Real-valued pointwise lower bound `-H_b(r, q) - μ q ≤ g(μ; r)` for $q \in (0, 1)$. -/
theorem neg_binaryCrossEntropy_sub_le_dualSurrogate {μ r q : ℝ} (hr : r ∈ Icc 0 1)
    (hq : q ∈ Ioo 0 1) :
    -binaryCrossEntropy r q - μ * q ≤ dualSurrogate μ r :=
  neg_binaryCrossEntropy_sub_le_of_Ioo hr hq

/-- Uniform linear lower bound $g(\mu; r) \ge -\log 2 - \mu / 2$ obtained at $q = 1/2$. -/
theorem neg_log_two_sub_half_le_dualSurrogate (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    -Real.log 2 - μ / 2 ≤ dualSurrogate μ r := by
  have h := neg_binaryCrossEntropy_sub_le_dualSurrogate (μ := μ) hr
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
  rw [binaryCrossEntropy_half, mul_one_div] at h
  exact h

private lemma rStar_mem_Ioo_of_not_boundary {μ r : ℝ} (hr : r ∈ Icc 0 1)
    (h0 : ¬(r = 0 ∧ rStar μ r = 0)) (h1 : ¬(r = 1 ∧ rStar μ r = 1)) :
    rStar μ r ∈ Ioo 0 1 := by
  have hq := rStar_mem_Icc μ hr
  refine ⟨lt_of_le_of_ne hq.1 ?_, lt_of_le_of_ne hq.2 ?_⟩
  · intro he
    refine h0 ⟨?_, he.symm⟩
    by_contra hrne
    rcases eq_or_lt_of_le hr.2 with rfl | hr1'
    · rw [rStar_one_right] at he
      split_ifs at he with hgt
      · exact (div_pos one_pos (by linarith)).ne he
      · norm_num at he
    · exact (rStar_mem_Ioo μ ⟨lt_of_le_of_ne hr.1 (Ne.symm hrne), hr1'⟩).1.ne he
  · intro he
    refine h1 ⟨?_, he⟩
    by_contra hrne
    rcases eq_or_lt_of_le hr.1 with rfl | hr0'
    · rw [rStar_zero_right] at he
      split_ifs at he with hlt
      · have : 1 / μ < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
        linarith
      · norm_num at he
    · exact (rStar_mem_Ioo μ ⟨hr0', lt_of_le_of_ne hr.2 hrne⟩).2.ne he

private lemma dualSurrogate_le_linear_tangent (t μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    dualSurrogate μ r - (t - μ) * rStar μ r ≤ dualSurrogate t r := by
  have hsub := neg_binaryCrossEntropyEReal_sub_le_dualSurrogate (μ := t) hr (rStar_mem_Icc μ hr)
  by_cases h0 : r = 0 ∧ rStar μ r = 0
  · rcases h0 with ⟨rfl, hrS0⟩
    have hd : dualSurrogate μ 0 = 0 := by simp [dualSurrogate_def, hrS0]
    have h1' : (0 : EReal) ≤ (dualSurrogate t 0 : EReal) := by simpa [hrS0] using hsub
    rw [hd, hrS0, mul_zero, sub_zero]
    exact EReal.coe_le_coe_iff.1 h1'
  · by_cases h1c : r = 1 ∧ rStar μ r = 1
    · rcases h1c with ⟨rfl, hrS1⟩
      have hd : dualSurrogate μ 1 = -μ := by simp [dualSurrogate_def, hrS1]
      have h1' : ((-t : ℝ) : EReal) ≤ (dualSurrogate t 1 : EReal) := by
        simpa [hrS1, ← EReal.coe_neg] using hsub
      rw [hd, hrS1]
      linarith [EReal.coe_le_coe_iff.1 h1']
    · have hqIoo := rStar_mem_Ioo_of_not_boundary hr h0 h1c
      have hl := neg_binaryCrossEntropy_sub_le_dualSurrogate (μ := t) hr hqIoo
      rw [dualSurrogate_def]
      linarith

/-- Convexity of $\mu \mapsto g(\mu; r)$ on $\mathbb{R}$ for every $r \in [0, 1]$. -/
theorem convexOn_dualSurrogate {r : ℝ} (hr : r ∈ Icc 0 1) :
    ConvexOn ℝ Set.univ (fun μ ↦ dualSurrogate μ r) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b ha hb hab ↦ ?_⟩
  set μ := a * μ₁ + b * μ₂
  have h1 := dualSurrogate_le_linear_tangent μ₁ μ hr
  have h2 := dualSurrogate_le_linear_tangent μ₂ μ hr
  simp only [smul_eq_mul]
  have hcomb : a * (dualSurrogate μ r - (μ₁ - μ) * rStar μ r) +
      b * (dualSurrogate μ r - (μ₂ - μ) * rStar μ r) = dualSurrogate μ r := by
    calc a * (dualSurrogate μ r - (μ₁ - μ) * rStar μ r) +
          b * (dualSurrogate μ r - (μ₂ - μ) * rStar μ r)
        = (a + b) * dualSurrogate μ r -
            (a * μ₁ + b * μ₂ - (a + b) * μ) * rStar μ r := by ring
      _ = dualSurrogate μ r := by rw [hab]; simp [μ]
  have hineq := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  linarith [hcomb]

/-- Envelope derivative $\frac{d}{d\mu} g(\mu; r) = -r^*(\mu; r)$ at every $\mu \in \mathbb{R}$
and $r \in [0, 1]$. -/
theorem hasDerivAt_dualSurrogate (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    HasDerivAt (fun t ↦ dualSurrogate t r) (-rStar μ r) μ := by
  have hsqueeze : ∀ t : ℝ, -rStar μ r * (t - μ) ≤ dualSurrogate t r - dualSurrogate μ r ∧
      dualSurrogate t r - dualSurrogate μ r ≤ -rStar t r * (t - μ) := fun t ↦ by
    have h1 := dualSurrogate_le_linear_tangent t μ hr
    have h2 := dualSurrogate_le_linear_tangent μ t hr
    constructor <;> linarith
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hcont := (continuous_rStar_left hr).continuousAt (x := μ)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with h hh
  have hdist : dist (μ + h) μ < δ := by simpa [Real.dist_eq] using hh
  have hdiff := hδ hdist
  rw [Real.dist_eq] at hdiff
  obtain ⟨hl, hu⟩ := hsqueeze (μ + h)
  have hsub : μ + h - μ = h := by ring
  rw [hsub] at hl hu
  have hbound : ‖dualSurrogate (μ + h) r - dualSurrogate μ r - h • (-rStar μ r)‖ ≤
      |rStar (μ + h) r - rStar μ r| * |h| := by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    rcases le_total 0 h with hh0 | hh0
    · rw [abs_of_nonneg hh0]
      constructor
      · linarith [mul_nonneg (abs_nonneg (rStar (μ + h) r - rStar μ r)) hh0]
      · have hle : (-rStar (μ + h) r - (-rStar μ r)) * h ≤
            |rStar (μ + h) r - rStar μ r| * h := by
          gcongr
          rw [show -rStar (μ + h) r - -rStar μ r = -(rStar (μ + h) r - rStar μ r) by ring]
          exact neg_le_abs _
        linarith
    · rw [abs_of_nonpos hh0]
      constructor
      · have hle : 0 ≤ |rStar (μ + h) r - rStar μ r| * (-h) :=
          mul_nonneg (abs_nonneg _) (by linarith)
        linarith
      · have hle : (-rStar (μ + h) r - (-rStar μ r)) * h ≤
            |rStar (μ + h) r - rStar μ r| * (-h) := by
          rw [show (-rStar (μ + h) r - (-rStar μ r)) * h =
            (rStar (μ + h) r - rStar μ r) * (-h) by ring]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
        linarith
  exact hbound.trans (by
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hdiff.le (abs_nonneg h))

/-- `1`-Lipschitz continuity of $\mu \mapsto g(\mu; r)$ for $r \in [0, 1]$. -/
theorem abs_dualSurrogate_sub_le (μ₁ μ₂ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    |dualSurrogate μ₁ r - dualSurrogate μ₂ r| ≤ |μ₁ - μ₂| := by
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ dualSurrogate t r) _ hlt
      (fun t _ ↦ (hasDerivAt_dualSurrogate t hr).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_dualSurrogate t hr)
    have heq : dualSurrogate μ₂ r - dualSurrogate μ₁ r = -rStar c r * (μ₂ - μ₁) :=
      ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).1 hc).symm
    have hmem := rStar_mem_Icc c hr
    rw [abs_sub_comm (dualSurrogate μ₁ r), abs_sub_comm μ₁ μ₂, heq, abs_mul, abs_neg,
      abs_of_nonneg hmem.1]
    exact (mul_le_mul_of_nonneg_right hmem.2 (abs_nonneg _)).trans_eq (one_mul _)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ dualSurrogate t r) _ hgt
      (fun t _ ↦ (hasDerivAt_dualSurrogate t hr).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_dualSurrogate t hr)
    have heq : dualSurrogate μ₁ r - dualSurrogate μ₂ r = -rStar c r * (μ₁ - μ₂) :=
      ((eq_div_iff (sub_ne_zero.mpr hgt.ne')).1 hc).symm
    have hmem := rStar_mem_Icc c hr
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hmem.1]
    exact (mul_le_mul_of_nonneg_right hmem.2 (abs_nonneg _)).trans_eq (one_mul _)

/-- Pointwise bound $|g(\mu; r)| \le \log 2 + |\mu|$ for $r \in [0, 1]$. -/
theorem abs_dualSurrogate_le (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    |dualSurrogate μ r| ≤ Real.log 2 + |μ| := by
  have hsub := abs_dualSurrogate_sub_le μ 0 hr
  rw [dualSurrogate_zero_left, sub_zero] at hsub
  have hbin : |(-Real.binEntropy r)| ≤ Real.log 2 := by
    rw [abs_neg, abs_of_nonneg (Real.binEntropy_nonneg hr.1 hr.2)]
    exact Real.binEntropy_le_log_two
  linarith [abs_sub_abs_le_abs_sub (dualSurrogate μ r) (-Real.binEntropy r)]

private lemma continuousWithinAt_dualSurrogate_right_zero (μ : ℝ) :
    ContinuousWithinAt (fun r ↦ dualSurrogate μ r) (Icc 0 1) 0 := by
  have hrS : ContinuousWithinAt (fun r ↦ rStar μ r) (Icc 0 1) 0 :=
    (continuousOn_rStar.continuousWithinAt ⟨trivial, ⟨le_rfl, zero_le_one⟩⟩).comp
      (continuousWithinAt_const.prodMk continuousWithinAt_id) fun _ hr ↦ ⟨trivial, hr⟩
  by_cases hμ : μ < -1
  · have hmem : rStar μ 0 ∈ Ioo (0 : ℝ) 1 := by
      rw [rStar_zero_right]
      simp only [hμ, ↓reduceIte]
      have h1 : -1 < 1 / μ := (lt_div_iff_of_neg (by linarith)).2 (by linarith)
      have h2 : 1 / μ < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
    have hce : ContinuousAt (Function.uncurry binaryCrossEntropy) (0, rStar μ 0) :=
      continuousOn_binaryCrossEntropy_prod.continuousAt (hopen.mem_nhds ⟨trivial, hmem⟩)
    have hcomp0 : ContinuousWithinAt (fun r ↦ binaryCrossEntropy r (rStar μ r)) (Icc 0 1) 0 :=
      hce.comp_continuousWithinAt (g := Function.uncurry binaryCrossEntropy)
        (f := fun r : ℝ ↦ (r, rStar μ r)) (continuousWithinAt_id.prodMk hrS)
    have hcomp : ContinuousWithinAt (fun r ↦ -binaryCrossEntropy r (rStar μ r) - μ * rStar μ r)
        (Icc 0 1) 0 :=
      hcomp0.neg.sub (continuousWithinAt_const.mul hrS)
    exact hcomp.congr (fun r _ ↦ dualSurrogate_def μ r) (dualSurrogate_def μ 0)
  · have hμge : -1 ≤ μ := le_of_not_gt hμ
    have hrS0 : rStar μ 0 = 0 := by rw [rStar_zero_right]; simp [hμ]
    have h2 : ContinuousWithinAt (fun r ↦ (1 - r) * Real.log (1 - rStar μ r)) (Icc 0 1) 0 := by
      have h1r : ContinuousWithinAt (fun r ↦ 1 - rStar μ r) (Icc 0 1) 0 :=
        continuousWithinAt_const.sub hrS
      have hne : 1 - rStar μ 0 ≠ 0 := by rw [hrS0]; norm_num
      have hlog : ContinuousWithinAt (fun r ↦ Real.log (1 - rStar μ r)) (Icc 0 1) 0 :=
        (Real.continuousAt_log hne).comp_continuousWithinAt (g := Real.log)
          (f := fun r : ℝ ↦ 1 - rStar μ r) h1r
      exact (continuousWithinAt_const.sub continuousWithinAt_id).mul hlog
    have h1 : Tendsto (fun r ↦ r * Real.log (rStar μ r)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have hnegMul : Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have hc : Tendsto Real.negMulLog (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (Real.negMulLog 0)) :=
          (Real.continuous_negMulLog.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [Real.negMulLog] using hc.neg
      rcases eq_or_lt_of_le hμge with rfl | hμgt
      · have hev' : (fun r : ℝ ↦ r * Real.log (rStar (-1) r)) =ᶠ[𝓝[Icc 0 1] 0]
            (fun r ↦ (1 / 2 : ℝ) * (r * Real.log r)) := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · simp
          · have hsq : rStar (-1) r = √r := by
              rw [rStar_of_ne_zero (by norm_num)]
              have h1 : (1 + (-1 : ℝ)) ^ 2 - 4 * r * (-1 : ℝ) = 4 * r := by ring
              have h4 : √(4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
              rw [h1, Real.sqrt_mul (by norm_num), h4]
              ring
            rw [hsq, Real.sqrt_eq_rpow, Real.log_rpow hr0]; ring
        simpa using (hnegMul.const_mul (1 / 2 : ℝ)).congr' hev'.symm
      · have hden_pos : 0 < 1 + μ := by linarith
        have hupper : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] 0, r * Real.log (rStar μ r) ≤ 0 := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hmem := rStar_mem_Icc μ hr
          rcases eq_or_lt_of_le hr.1 with rfl | _
          · simp
          · rcases eq_or_lt_of_le hmem.1 with h0 | _
            · rw [← h0]; simp
            · exact mul_nonpos_of_nonneg_of_nonpos hr.1 (Real.log_nonpos hmem.1 hmem.2)
        let c : ℝ := 1 / (1 + μ + √((1 + μ) ^ 2 + 4 * |μ|))
        have hc_pos : 0 < c := by positivity
        have hc_le : ∀ r ∈ Icc (0 : ℝ) 1, 0 < r → c * r ≤ rStar μ r := fun r hr _ ↦ by
          have hΔ := rStar_discriminant_nonneg μ hr
          have hden_ne : 1 + μ + √((1 + μ) ^ 2 - 4 * r * μ) ≠ 0 := by positivity
          rw [rStar_eq_div_add_sqrt hr hden_ne]
          have hΔle : (1 + μ) ^ 2 - 4 * r * μ ≤ (1 + μ) ^ 2 + 4 * |μ| := by
            have : -4 * r * μ ≤ 4 * |μ| := by
              nlinarith [hr.1, hr.2, neg_le_abs μ, le_abs_self μ]
            linarith
          have hsqle : √((1 + μ) ^ 2 - 4 * r * μ) ≤ √((1 + μ) ^ 2 + 4 * |μ|) :=
            Real.sqrt_le_sqrt hΔle
          have hden_le : 1 + μ + √((1 + μ) ^ 2 - 4 * r * μ) ≤
              2 * (1 + μ + √((1 + μ) ^ 2 + 4 * |μ|)) := by
            linarith [Real.sqrt_nonneg ((1 + μ) ^ 2 + 4 * |μ|)]
          have hcr : c * r = (2 * r) / (2 * (1 + μ + √((1 + μ) ^ 2 + 4 * |μ|))) := by
            dsimp [c]; field_simp
          rw [hcr]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        have hlower : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] 0,
            r * Real.log c + r * Real.log r ≤ r * Real.log (rStar μ r) := by
          have hlt1 : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] 0, r < 1 :=
            nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
          filter_upwards [self_mem_nhdsWithin, hlt1] with r hr hr1
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · simp
          · have hmem := rStar_mem_Ioo μ ⟨hr0, hr1⟩
            have hlog_le : Real.log (c * r) ≤ Real.log (rStar μ r) :=
              Real.log_le_log (mul_pos hc_pos hr0) (hc_le r hr hr0)
            rw [Real.log_mul hc_pos.ne' hr0.ne'] at hlog_le
            nlinarith
        have hlow_lim : Tendsto (fun r : ℝ ↦ r * Real.log c + r * Real.log r)
            (𝓝[Icc 0 1] 0) (𝓝 0) := by
          have hlin : Tendsto (fun r : ℝ ↦ r * Real.log c) (𝓝[Icc 0 1] 0) (𝓝 0) := by
            have ht : Tendsto (fun r : ℝ ↦ r * Real.log c) (𝓝 (0 : ℝ)) (𝓝 (0 * Real.log c)) :=
              tendsto_id.mul_const (Real.log c)
            simpa using ht.mono_left (nhdsWithin_le_nhds (α := ℝ))
          simpa using hlin.add hnegMul
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlower hupper
    have hsum : ContinuousWithinAt
        (fun r ↦ r * Real.log (rStar μ r) + (1 - r) * Real.log (1 - rStar μ r) -
          μ * rStar μ r) (Icc 0 1) 0 := by
      have h1' : ContinuousWithinAt (fun r ↦ r * Real.log (rStar μ r)) (Icc 0 1) 0 := by
        change Tendsto _ _ _; simpa [hrS0] using h1
      have h3' : ContinuousWithinAt (fun r ↦ μ * rStar μ r) (Icc 0 1) 0 :=
        continuousWithinAt_const.mul hrS
      exact (h1'.add h2).sub h3'
    refine hsum.congr (fun r _ ↦ ?_) ?_
    · rw [dualSurrogate_def, binaryCrossEntropy_def]; ring
    · rw [dualSurrogate_def, binaryCrossEntropy_def]; ring

private lemma continuousWithinAt_dualSurrogate_right (μ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 1) :
    ContinuousWithinAt (fun r ↦ dualSurrogate μ r) (Icc 0 1) r₀ := by
  rcases eq_or_lt_of_le hr₀.1 with rfl | hr0
  · exact continuousWithinAt_dualSurrogate_right_zero μ
  · rcases eq_or_lt_of_le hr₀.2 with rfl | hr1
    · have hc0 := continuousWithinAt_dualSurrogate_right_zero (-μ)
      have hmap : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[Icc 0 1] 1) (𝓝[Icc 0 1] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
      have hcomp := (hc0.tendsto.comp hmap).sub (tendsto_const_nhds (x := μ))
      have hlim : dualSurrogate (-μ) 0 - μ = dualSurrogate μ 1 := by
        simpa using dualSurrogate_neg_one_sub μ 1
      change Tendsto (fun r ↦ dualSurrogate μ r) (𝓝[Icc 0 1] 1) (𝓝 (dualSurrogate μ 1))
      rw [← hlim]
      exact hcomp.congr fun r ↦ dualSurrogate_neg_one_sub μ r
    · have hrS : ContinuousAt (fun r ↦ rStar μ r) r₀ :=
        ((continuousOn_rStar.continuousWithinAt ⟨trivial, hr₀⟩).comp
          (continuousWithinAt_const.prodMk continuousWithinAt_id)
          fun _ hr ↦ ⟨trivial, hr⟩).continuousAt (Icc_mem_nhds hr0 hr1)
      have hmem : rStar μ r₀ ∈ Ioo (0 : ℝ) 1 := rStar_mem_Ioo μ ⟨hr0, hr1⟩
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
      have hce : ContinuousAt (Function.uncurry binaryCrossEntropy) (r₀, rStar μ r₀) :=
        continuousOn_binaryCrossEntropy_prod.continuousAt (hopen.mem_nhds ⟨trivial, hmem⟩)
      have hcomp0 : ContinuousWithinAt (fun r ↦ binaryCrossEntropy r (rStar μ r)) (Icc 0 1) r₀ :=
        hce.comp_continuousWithinAt (g := Function.uncurry binaryCrossEntropy)
          (f := fun r : ℝ ↦ (r, rStar μ r)) (continuousWithinAt_id.prodMk hrS.continuousWithinAt)
      have hcomp : ContinuousWithinAt (fun r ↦ -binaryCrossEntropy r (rStar μ r) - μ * rStar μ r)
          (Icc 0 1) r₀ :=
        hcomp0.neg.sub (continuousWithinAt_const.mul hrS.continuousWithinAt)
      exact hcomp.congr (fun r _ ↦ dualSurrogate_def μ r) (dualSurrogate_def μ r₀)

/-- Joint continuity of $(\mu, r) \mapsto g(\mu; r)$ on $\mathbb{R} \times [0, 1]$. -/
theorem continuousOn_dualSurrogate :
    ContinuousOn (fun p : ℝ × ℝ ↦ dualSurrogate p.1 p.2) (Set.univ ×ˢ Icc 0 1) := by
  intro ⟨μ₀, r₀⟩ hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hright := Metric.continuousWithinAt_iff.1
    (continuousWithinAt_dualSurrogate_right μ₀ hp.2) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδpos, hδ⟩ := hright
  refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδpos, fun ⟨μ, r⟩ hmem hdist ↦ ?_⟩
  have hμ_dist : |μ - μ₀| < ε / 2 :=
    (le_max_left _ _ |>.trans_eq (Prod.dist_eq).symm).trans_lt
      (hdist.trans_le (min_le_left _ _))
  have hr_dist : dist r r₀ < δ :=
    (le_max_right _ _ |>.trans_eq (Prod.dist_eq).symm).trans_lt
      (hdist.trans_le (min_le_right _ _))
  have h1 : |dualSurrogate μ r - dualSurrogate μ₀ r| < ε / 2 :=
    (abs_dualSurrogate_sub_le μ μ₀ hmem.2).trans_lt hμ_dist
  have h2 : |dualSurrogate μ₀ r - dualSurrogate μ₀ r₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ hmem.2 hr_dist
  rw [Real.dist_eq]
  dsimp only
  calc |dualSurrogate μ r - dualSurrogate μ₀ r₀|
      = |(dualSurrogate μ r - dualSurrogate μ₀ r) +
          (dualSurrogate μ₀ r - dualSurrogate μ₀ r₀)| := by ring_nf
    _ ≤ |dualSurrogate μ r - dualSurrogate μ₀ r| +
          |dualSurrogate μ₀ r - dualSurrogate μ₀ r₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Derivative of $-r^*(\mu; r)$ with respect to $\mu$ for $r \in (0, 1)$, matching the Hessian
formula of `20-1143.tex:2390` Eq. `(eqn:d2f(tlambda))`. -/
theorem hasDerivAt_neg_rStar (μ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ -rStar t r)
      (if μ = 0 then r * (1 - r)
       else (1 - (1 + (1 - 2 * r) * μ) / √((1 + μ) ^ 2 - 4 * r * μ)) / (2 * μ ^ 2)) μ := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte]
    let Δ : ℝ → ℝ := fun t ↦ (1 + t) ^ 2 - 4 * r * t
    let den : ℝ → ℝ := fun t ↦ 1 + t + √(Δ t)
    have hΔ0 : Δ 0 = 1 := by simp [Δ]
    have hΔ' : HasDerivAt Δ (2 * (1 + (0 : ℝ)) - 4 * r) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + (0 : ℝ)) * 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).fun_pow 2
      have h2 : HasDerivAt (fun t : ℝ ↦ 4 * r * t) (4 * r) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 * r)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hsqrt' : HasDerivAt (fun t ↦ √(Δ t)) ((2 - 4 * r) / (2 * √1)) 0 :=
      ((Real.hasDerivAt_sqrt (by rw [hΔ0]; exact one_ne_zero)).comp 0 hΔ').congr_deriv
        (by rw [hΔ0]; ring)
    have hden' : HasDerivAt den (1 + (1 - 2 * r)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      exact (h1.fun_add hsqrt').congr_deriv (by rw [Real.sqrt_one]; ring)
    have hden0 : den 0 = 2 := by dsimp [den, Δ]; norm_num
    have hquot : HasDerivAt (fun t ↦ -(2 * r) / den t) (r * (1 - r)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (-(2 * r))).fun_div hden'
        (by rw [hden0]; norm_num)).congr_deriv (by rw [hden0]; ring)
    have hev : (fun t ↦ -rStar t r) =ᶠ[𝓝 0] (fun t ↦ -(2 * r) / den t) := by
      have hden_cont : ContinuousAt den 0 := hden'.continuousAt
      have hne : ∀ᶠ t in 𝓝 0, den t ≠ 0 := hden_cont.eventually_ne (by rw [hden0]; norm_num)
      filter_upwards [hne] with t ht
      rw [rStar_eq_div_add_sqrt ⟨hr.1.le, hr.2.le⟩ ht]; ring
    exact hquot.congr_of_eventuallyEq hev
  · simp only [hμ, ↓reduceIte]
    have hΔpos : 0 < (1 + μ) ^ 2 - 4 * r * μ := rStar_discriminant_pos μ hr
    let Δ : ℝ → ℝ := fun t ↦ (1 + t) ^ 2 - 4 * r * t
    have hΔ' : HasDerivAt Δ (2 * (1 + μ) - 4 * r) μ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + μ) * 1) μ := by
        simpa using ((hasDerivAt_id μ).const_add (1 : ℝ)).fun_pow 2
      have h2 : HasDerivAt (fun t : ℝ ↦ 4 * r * t) (4 * r) μ := by
        simpa using (hasDerivAt_id μ).const_mul (4 * r)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hsqrt' : HasDerivAt (fun t ↦ √(Δ t)) ((1 + μ - 2 * r) / √(Δ μ)) μ :=
      ((Real.hasDerivAt_sqrt hΔpos.ne').comp μ hΔ').congr_deriv (by ring)
    have hnum' : HasDerivAt (fun t ↦ √(Δ t) - 1 - t)
        ((1 + μ - 2 * r) / √(Δ μ) - 1) μ :=
      (hsqrt'.sub_const (1 : ℝ)).fun_sub (hasDerivAt_id μ)
    have hden' : HasDerivAt (fun t ↦ 2 * t) 2 μ := by
      simpa using (hasDerivAt_id μ).const_mul 2
    have hquot : HasDerivAt (fun t ↦ (√(Δ t) - 1 - t) / (2 * t))
        ((1 - (1 + (1 - 2 * r) * μ) / √(Δ μ)) / (2 * μ ^ 2)) μ := by
      refine (hnum'.fun_div hden' (mul_ne_zero two_ne_zero hμ)).congr_deriv ?_
      have hsq : (√(Δ μ)) ^ 2 = (1 + μ) ^ 2 - 4 * r * μ := Real.sq_sqrt hΔpos.le
      have hsqrt_ne : √(Δ μ) ≠ 0 := (Real.sqrt_pos.mpr hΔpos).ne'
      field_simp [hμ, hsqrt_ne]
      ring_nf
      rw [hsq]
      ring
    have hev : (fun t ↦ -rStar t r) =ᶠ[𝓝 μ] (fun t ↦ (√(Δ t) - 1 - t) / (2 * t)) := by
      filter_upwards [continuousAt_id.eventually_ne hμ] with t ht
      dsimp at ht
      rw [rStar_of_ne_zero ht]
      dsimp [Δ]; ring
    exact hquot.congr_of_eventuallyEq hev

/-- Monotone decrease of `rStar μ r` in `μ` (`20-1143.tex:274-275`): for `r ∈ [0, 1]`,
`μ₁ ≤ μ₂ → rStar μ₂ r ≤ rStar μ₁ r`. -/
theorem rStar_antitone_left {r : ℝ} (hr : r ∈ Icc 0 1) :
    Antitone (fun μ : ℝ ↦ rStar μ r) := by
  intro μ₁ μ₂ hμ
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp only [rStar_zero_right]
    split_ifs with h1 h2 h2
    · have hpos : 0 < -μ₂ := by linarith
      have hinv := one_div_le_one_div_of_le hpos (by linarith : -μ₂ ≤ -μ₁)
      have h1_neg : 1 / (-μ₁) = -(1 / μ₁) := by ring
      have h2_neg : 1 / (-μ₂) = -(1 / μ₂) := by ring
      linarith
    · exact absurd (hμ.trans_lt h1) h2
    · have hlt : -1 < 1 / μ₁ := (lt_div_iff_of_neg (by linarith)).2 (by linarith)
      linarith
    · exact le_rfl
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · simp only [rStar_one_right]
      split_ifs with h1 h2 h2
      · exact one_div_le_one_div_of_le (by linarith) hμ
      · exact (div_le_one (by linarith)).2 (by linarith)
      · exact absurd (h2.trans_le hμ) h1
      · exact le_rfl
    · have hIoo : r ∈ Ioo 0 1 := ⟨hr0, hr1⟩
      have hmono : Monotone (fun μ : ℝ ↦ -rStar μ r) := by
        refine monotone_of_deriv_nonneg (fun μ ↦ (hasDerivAt_neg_rStar μ hIoo).differentiableAt) ?_
        intro μ
        rw [(hasDerivAt_neg_rStar μ hIoo).deriv]
        split_ifs with hμ0
        · exact mul_nonneg hr0.le (sub_nonneg.mpr hr1.le)
        · have hΔ := rStar_discriminant_pos μ hIoo
          have hsq : (1 + (1 - 2 * r) * μ) ^ 2 ≤ (1 + μ) ^ 2 - 4 * r * μ := by
            have hd : (1 + μ) ^ 2 - 4 * r * μ - (1 + (1 - 2 * r) * μ) ^ 2 =
                4 * r * (1 - r) * μ ^ 2 := by ring
            have hnn : 0 ≤ 4 * r * (1 - r) * μ ^ 2 := by positivity
            linarith
          have hle_sqrt : 1 + (1 - 2 * r) * μ ≤ √((1 + μ) ^ 2 - 4 * r * μ) :=
            Real.le_sqrt_of_sq_le hsq
          have hdiv_le : (1 + (1 - 2 * r) * μ) / √((1 + μ) ^ 2 - 4 * r * μ) ≤ 1 :=
            (div_le_one (Real.sqrt_pos.mpr hΔ)).mpr hle_sqrt
          exact div_nonneg (sub_nonneg.mpr hdiv_le) (by positivity)
      linarith [hmono hμ]

/-- Universal lower bound $g(\mu; r) \ge -\log 2 - \mu / 2$ for $r \in [0, 1]$, obtained by
evaluating the variational problem at $q = 1/2$. -/
theorem dualSurrogate_ge_neg_log_two_sub_half (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    -Real.log 2 - μ / 2 ≤ dualSurrogate μ r := by
  have h := neg_binaryCrossEntropy_sub_le_dualSurrogate (μ := μ) hr
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
  rw [binaryCrossEntropy_half] at h
  linarith

/-- Universal upper bound $g(\mu; r) \le \max(0, -\mu)$ for $r \in [0, 1]$. -/
theorem dualSurrogate_le_max_zero_neg (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    dualSurrogate μ r ≤ max 0 (-μ) := by
  have hce : 0 ≤ binaryCrossEntropy r (rStar μ r) := by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [rStar_zero_right, binaryCrossEntropy_def]
      split_ifs with hμ
      · have hpos : 0 < -μ := by linarith
        have h1 : 1 < -μ := by linarith
        have hsub : 1 - (1 + 1 / μ) = (-μ)⁻¹ := by field_simp [show μ ≠ 0 by linarith]; ring
        rw [hsub, Real.log_inv]
        have hlog : 0 ≤ Real.log (-μ) := (Real.log_pos h1).le
        linarith
      · simp
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · rw [rStar_one_right, binaryCrossEntropy_def]
        split_ifs with hμ
        · have hlog : 0 ≤ Real.log μ := (Real.log_pos hμ).le
          rw [one_div, Real.log_inv]
          linarith
        · simp
      · exact binaryCrossEntropy_nonneg hr (rStar_mem_Ioo μ ⟨hr0, hr1⟩)
  have hq := rStar_mem_Icc μ hr
  rw [dualSurrogate_def]
  rcases le_total μ 0 with hμ | hμ
  · have hmul : -μ * rStar μ r ≤ -μ := by nlinarith [hq.2]
    linarith [le_max_right (0 : ℝ) (-μ)]
  · have hmul : 0 ≤ μ * rStar μ r := mul_nonneg hμ hq.1
    linarith [le_max_left (0 : ℝ) (-μ)]

/-- Exact $1$-Lipschitzness of $r^*(\mu; r)$ in $\mu$ for every $r \in [0, 1]$ (`20-1143.tex`
Appendix B, proof of Lemma 17 / `lem:primalConsistency2`):
$|r^*(\mu_1; r) - r^*(\mu_2; r)| \le |\mu_1 - \mu_2|$. -/
theorem abs_rStar_sub_le (μ₁ μ₂ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    |rStar μ₁ r - rStar μ₂ r| ≤ |μ₁ - μ₂| := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp only [rStar_zero_right]
    split_ifs with h1 h2 h2
    · have h1neg : μ₁ ≠ 0 := by linarith
      have h2neg : μ₂ ≠ 0 := by linarith
      have hdiff : (1 + 1 / μ₁) - (1 + 1 / μ₂) = (μ₂ - μ₁) / (μ₁ * μ₂) := by
        field_simp [h1neg, h2neg]; ring
      rw [hdiff, abs_div, abs_sub_comm]
      have hprod : 1 ≤ |μ₁ * μ₂| := by
        rw [abs_mul, abs_of_neg (by linarith), abs_of_neg (by linarith)]
        nlinarith
      exact div_le_self (abs_nonneg _) hprod
    · have h1lt : -1 < 1 / μ₁ := (lt_div_iff_of_neg (by linarith)).2 (by linarith)
      have hnn : 0 ≤ 1 + 1 / μ₁ := by linarith
      rw [sub_zero, abs_of_nonneg hnn, abs_of_neg (by linarith)]
      have hinv : 1 + 1 / μ₁ ≤ -1 - μ₁ := by
        have hdiff : (-1 - μ₁) - (1 + 1 / μ₁) = -(μ₁ + 1) ^ 2 / μ₁ := by
          field_simp [show μ₁ ≠ 0 by linarith]; ring
        have hnonneg : 0 ≤ -(μ₁ + 1) ^ 2 / μ₁ :=
          div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
        linarith
      linarith
    · have h2lt : -1 < 1 / μ₂ := (lt_div_iff_of_neg (by linarith)).2 (by linarith)
      have hnn : 0 ≤ 1 + 1 / μ₂ := by linarith
      rw [zero_sub, abs_neg, abs_of_nonneg hnn, abs_of_pos (by linarith)]
      have hinv : 1 + 1 / μ₂ ≤ -1 - μ₂ := by
        have hdiff : (-1 - μ₂) - (1 + 1 / μ₂) = -(μ₂ + 1) ^ 2 / μ₂ := by
          field_simp [show μ₂ ≠ 0 by linarith]; ring
        have hnonneg : 0 ≤ -(μ₂ + 1) ^ 2 / μ₂ :=
          div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
        linarith
      linarith
    · simp [abs_nonneg]
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · simp only [rStar_one_right]
      split_ifs with h1 h2 h2
      · have hdiff : 1 / μ₁ - 1 / μ₂ = (μ₂ - μ₁) / (μ₁ * μ₂) := by
          field_simp [show μ₁ ≠ 0 by linarith, show μ₂ ≠ 0 by linarith]
        rw [hdiff, abs_div, abs_sub_comm]
        have hprod : 1 ≤ |μ₁ * μ₂| := by
          rw [abs_of_pos (by positivity)]
          nlinarith
        exact div_le_self (abs_nonneg _) hprod
      · have hle1 : 1 / μ₁ ≤ 1 := (div_le_one (by linarith)).2 h1.le
        rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
        have hinv : 1 - 1 / μ₁ ≤ μ₁ - 1 := by
          have : (μ₁ - 1) - (1 - 1 / μ₁) = (μ₁ - 1) ^ 2 / μ₁ := by
            field_simp [show μ₁ ≠ 0 by linarith]
          have hnn : 0 ≤ (μ₁ - 1) ^ 2 / μ₁ := by positivity
          linarith
        linarith
      · have hle1 : 1 / μ₂ ≤ 1 := (div_le_one (by linarith)).2 h2.le
        rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
        have hinv : 1 - 1 / μ₂ ≤ μ₂ - 1 := by
          have : (μ₂ - 1) - (1 - 1 / μ₂) = (μ₂ - 1) ^ 2 / μ₂ := by
            field_simp [show μ₂ ≠ 0 by linarith]
          have hnn : 0 ≤ (μ₂ - 1) ^ 2 / μ₂ := by positivity
          linarith
        linarith
      · simp [abs_nonneg]
    · have hq₁ := rStar_mem_Ioo μ₁ ⟨hr0, hr1⟩
      have hq₂ := rStar_mem_Ioo μ₂ ⟨hr0, hr1⟩
      set q₁ := rStar μ₁ r
      set q₂ := rStar μ₂ r
      have hst₁ : μ₁ = r / q₁ - (1 - r) / (1 - q₁) := by
        linarith [rStar_optCond μ₁ ⟨hr0, hr1⟩]
      have hst₂ : μ₂ = r / q₂ - (1 - r) / (1 - q₂) := by
        linarith [rStar_optCond μ₂ ⟨hr0, hr1⟩]
      have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁.2
      have h1q₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂.2
      have hfactor : μ₂ - μ₁ =
          (q₁ - q₂) * (r / (q₁ * q₂) + (1 - r) / ((1 - q₁) * (1 - q₂))) := by
        rw [hst₁, hst₂]
        field_simp [hq₁.1.ne', hq₂.1.ne', h1q₁.ne', h1q₂.ne']
        ring
      have hc1 : 1 ≤ 1 / (q₁ * q₂) :=
        one_le_one_div (mul_pos hq₁.1 hq₂.1) (by nlinarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2])
      have hc2 : 1 ≤ 1 / ((1 - q₁) * (1 - q₂)) :=
        one_le_one_div (mul_pos h1q₁ h1q₂) (by nlinarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2])
      have hcoeff : 1 ≤ r / (q₁ * q₂) + (1 - r) / ((1 - q₁) * (1 - q₂)) := by
        have h1 : r ≤ r / (q₁ * q₂) := by
          rw [div_eq_mul_inv, ← one_div]
          exact le_mul_of_one_le_right hr0.le hc1
        have h2 : 1 - r ≤ (1 - r) / ((1 - q₁) * (1 - q₂)) := by
          rw [div_eq_mul_inv, ← one_div]
          exact le_mul_of_one_le_right (sub_nonneg.mpr hr1.le) hc2
        linarith
      rw [abs_sub_comm μ₁ μ₂, hfactor, abs_mul, abs_of_pos (zero_lt_one.trans_le hcoeff)]
      exact le_mul_of_one_le_right (abs_nonneg _) hcoeff

/-- Second derivative $s(\mu; r) = -\partial r^*(\mu; r) / \partial \mu$ of $g(\mu; r)$ extended
to all $(\mu, r) \in \mathbb{R} \times [0, 1]$ (`20-1143.tex` Assumption 9 / `ass:strongConvex`,
Eq. `(eqn:d2f(tlambda))`). -/
noncomputable def sSurrogate (μ r : ℝ) : ℝ :=
  if r = 0 then (if μ < -1 then 1 / μ ^ 2 else 0)
  else if r = 1 then (if 1 < μ then 1 / μ ^ 2 else 0)
  else if μ = 0 then r * (1 - r)
  else (1 - (1 + (1 - 2 * r) * μ) / √((1 + μ) ^ 2 - 4 * r * μ)) / (2 * μ ^ 2)

/-- Definitional expansion of `sSurrogate`. -/
lemma sSurrogate_def (μ r : ℝ) :
    sSurrogate μ r =
      if r = 0 then (if μ < -1 then 1 / μ ^ 2 else 0)
      else if r = 1 then (if 1 < μ then 1 / μ ^ 2 else 0)
      else if μ = 0 then r * (1 - r)
      else (1 - (1 + (1 - 2 * r) * μ) / √((1 + μ) ^ 2 - 4 * r * μ)) / (2 * μ ^ 2) := by
  unfold sSurrogate; rfl

/-- On $r \in (0, 1)$, `hasDerivAt_neg_rStar` has derivative `sSurrogate μ r`. -/
theorem hasDerivAt_neg_rStar_sSurrogate (μ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ -rStar t r) (sSurrogate μ r) μ := by
  simpa [sSurrogate_def, hr.1.ne', hr.2.ne] using hasDerivAt_neg_rStar μ hr

/-- At $r = 0$ and $\mu \ne -1$, `-rStar · 0` has derivative `sSurrogate μ 0`. -/
theorem hasDerivAt_neg_rStar_zero {μ : ℝ} (hμ : μ ≠ -1) :
    HasDerivAt (fun t ↦ -rStar t 0) (sSurrogate μ 0) μ := by
  simp only [sSurrogate_def, ↓reduceIte]
  rcases lt_or_gt_of_ne hμ with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hμ0 : μ ≠ 0 := by linarith
    have hev : (fun t ↦ -rStar t 0) =ᶠ[𝓝 μ] (fun t ↦ -1 - 1 / t) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      have ht' : t < -1 := Set.mem_Iio.mp ht
      simp only [rStar_zero_right, ht', ↓reduceIte]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ -1 - 1 / t) (1 / μ ^ 2) μ := by
      have hinv : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / t) (-(1 / μ ^ 2)) μ := by
        simpa [one_div] using (hasDerivAt_inv hμ0).congr_deriv (by ring)
      exact ((hasDerivAt_const μ (-1 : ℝ)).fun_sub hinv).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq hev
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hev : (fun t ↦ -rStar t 0) =ᶠ[𝓝 μ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      have ht' : -1 < t := Set.mem_Ioi.mp ht
      simp only [rStar_zero_right, not_lt.mpr ht'.le, ↓reduceIte, neg_zero]
    exact (hasDerivAt_const μ (0 : ℝ)).congr_of_eventuallyEq hev

/-- At $r = 1$ and $\mu \ne 1$, `-rStar · 1` has derivative `sSurrogate μ 1`. -/
theorem hasDerivAt_neg_rStar_one {μ : ℝ} (hμ : μ ≠ 1) :
    HasDerivAt (fun t ↦ -rStar t 1) (sSurrogate μ 1) μ := by
  simp only [sSurrogate_def, one_ne_zero, ↓reduceIte]
  rcases lt_or_gt_of_ne hμ with hlt | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]
    have hev : (fun t ↦ -rStar t 1) =ᶠ[𝓝 μ] (fun _ ↦ (-1 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      have ht' : t < 1 := Set.mem_Iio.mp ht
      simp only [rStar_one_right, not_lt.mpr ht'.le, ↓reduceIte]
    exact (hasDerivAt_const μ (-1 : ℝ)).congr_of_eventuallyEq hev
  · simp only [hgt, ↓reduceIte]
    have hμ0 : μ ≠ 0 := by linarith
    have hev : (fun t ↦ -rStar t 1) =ᶠ[𝓝 μ] (fun t ↦ -(1 / t)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      have ht' : 1 < t := Set.mem_Ioi.mp ht
      simp only [rStar_one_right, ht', ↓reduceIte]
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / μ ^ 2) μ := by
      have hinv : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / t) (-(1 / μ ^ 2)) μ := by
        simpa [one_div] using (hasDerivAt_inv hμ0).congr_deriv (by ring)
      exact hinv.fun_neg.congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq hev

/-- Nonnegativity of `sSurrogate μ r` for all $\mu \in \mathbb{R}$ and $r \in [0, 1]$. -/
theorem sSurrogate_nonneg (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) : 0 ≤ sSurrogate μ r := by
  rw [sSurrogate_def]
  split_ifs with hr0 hlt hr1 hgt hμ0
  · positivity
  · exact le_rfl
  · positivity
  · exact le_rfl
  · exact mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  · have hIoo : r ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), lt_of_le_of_ne hr.2 hr1⟩
    have hΔ := rStar_discriminant_pos μ hIoo
    have hsq : (1 + (1 - 2 * r) * μ) ^ 2 ≤ (1 + μ) ^ 2 - 4 * r * μ := by
      have hd : (1 + μ) ^ 2 - 4 * r * μ - (1 + (1 - 2 * r) * μ) ^ 2 =
          4 * r * (1 - r) * μ ^ 2 := by ring
      have hnn : 0 ≤ 4 * r * (1 - r) * μ ^ 2 := by
        have := hIoo.1.le; have := sub_nonneg.mpr hIoo.2.le; positivity
      linarith
    have hdiv_le : (1 + (1 - 2 * r) * μ) / √((1 + μ) ^ 2 - 4 * r * μ) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr hΔ)).mpr (Real.le_sqrt_of_sq_le hsq)
    exact div_nonneg (sub_nonneg.mpr hdiv_le) (by positivity)

/-- Upper bound `sSurrogate μ r ≤ 1` for all $\mu \in \mathbb{R}$ and $r \in [0, 1]$. -/
theorem sSurrogate_le_one (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) : sSurrogate μ r ≤ 1 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp only [sSurrogate_def, ↓reduceIte]
    split_ifs with hlt
    · exact (div_le_one (sq_pos_of_ne_zero (by linarith))).2 (by nlinarith)
    · exact zero_le_one
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · simp only [sSurrogate_def, one_ne_zero, ↓reduceIte]
      split_ifs with hgt
      · exact (div_le_one (sq_pos_of_ne_zero (by linarith))).2 (by nlinarith)
      · exact zero_le_one
    · have hd := hasDerivAt_neg_rStar_sSurrogate μ ⟨hr0, hr1⟩
      have hlip : ∀ t, |-rStar t r - -rStar μ r| ≤ |t - μ| := fun t ↦ by
        rw [neg_sub_neg, abs_sub_comm]
        exact abs_rStar_sub_le t μ hr
      have hslope : Tendsto (slope (fun t ↦ -rStar t r) μ) (𝓝[≠] μ) (𝓝 (sSurrogate μ r)) :=
        hasDerivAt_iff_tendsto_slope.mp hd
      refine (le_abs_self _).trans (le_of_tendsto hslope.abs ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t - μ ≠ 0 := sub_ne_zero.mpr ht
      rw [slope_def_field, abs_div]
      exact (div_le_one (abs_pos.mpr hne)).mpr (hlip t)

/-- Pointwise cross-entropy variation bound in $\mu$ (`20-1143.tex` Appendix B, Eqs.
`(eqn:primalConsistency2_1)` and `lem:primalConsistency6`): for $r \in [0, 1]$ and
$|\mu_1|, |\mu_2| \le M$,
$|H_b(r, r^*(\mu_1; r)) - H_b(r, r^*(\mu_2; r))| \le M |\mu_1 - \mu_2|$. -/
theorem abs_binaryCrossEntropy_rStar_sub_le {μ₁ μ₂ M r : ℝ} (hr : r ∈ Icc 0 1)
    (hμ₁ : |μ₁| ≤ M) (hμ₂ : |μ₂| ≤ M) :
    |binaryCrossEntropy r (rStar μ₁ r) - binaryCrossEntropy r (rStar μ₂ r)| ≤ M * |μ₁ - μ₂| := by
  have hM : 0 ≤ M := (abs_nonneg μ₁).trans hμ₁
  have hce_eq : ∀ μ : ℝ, binaryCrossEntropy r (rStar μ r) =
      -dualSurrogate μ r - μ * rStar μ r := fun μ ↦ by
    rw [dualSurrogate_def]; ring
  suffices hord : ∀ a b : ℝ, a ≤ b → |a| ≤ M → |b| ≤ M →
      |binaryCrossEntropy r (rStar b r) - binaryCrossEntropy r (rStar a r)| ≤ M * (b - a) by
    rcases le_total μ₁ μ₂ with hle | hle
    · rw [abs_sub_comm (binaryCrossEntropy _ _), abs_sub_comm μ₁ μ₂,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hord μ₁ μ₂ hle hμ₁ hμ₂
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hord μ₂ μ₁ hle hμ₂ hμ₁
  intro a b hab ha hb
  let ψ : ℝ → ℝ := fun t ↦ binaryCrossEntropy r (rStar t r)
  have hψ_cont : Continuous ψ := by
    have heq : ψ = fun t ↦ -dualSurrogate t r - t * rStar t r := funext hce_eq
    rw [heq]
    have hcont_g : Continuous (fun t ↦ dualSurrogate t r) :=
      continuousOn_dualSurrogate.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, hr⟩
    exact hcont_g.neg.sub (continuous_id.mul (continuous_rStar_left hr))
  have hbound_seg : ∀ u v : ℝ, u ≤ v → a ≤ u → v ≤ b →
      (∀ t ∈ Ioo u v, HasDerivAt ψ (t * sSurrogate t r) t) →
      |ψ v - ψ u| ≤ M * (v - u) := fun u v huv hau hvb hd ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ t * sSurrogate t r) hlt
        hψ_cont.continuousOn (fun t ht ↦ hd t ht)
      have hdiff : ψ v - ψ u = c * sSurrogate c r * (v - u) := by
        rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have hcM : |c| ≤ M := abs_le.mpr
        ⟨(abs_le.mp ha).1.trans (hau.trans hc.1.le), hc.2.le.trans (hvb.trans (abs_le.mp hb).2)⟩
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (sSurrogate_nonneg c hr),
        abs_of_nonneg (sub_nonneg.mpr huv)]
      have hcs : |c| * sSurrogate c r ≤ M :=
        (mul_le_of_le_one_right (abs_nonneg c) (sSurrogate_le_one c hr)).trans hcM
      exact mul_le_mul_of_nonneg_right hcs (sub_nonneg.mpr huv)
  have hd_of : ∀ t : ℝ, HasDerivAt (fun s ↦ -rStar s r) (sSurrogate t r) t →
      HasDerivAt ψ (t * sSurrogate t r) t := fun t hd_nr ↦ by
    have heq : ψ = fun s ↦ -dualSurrogate s r + s * (-rStar s r) :=
      funext fun s ↦ by dsimp only [ψ]; rw [hce_eq s]; ring
    rw [heq]
    have hd1 : HasDerivAt (fun s ↦ -dualSurrogate s r) (rStar t r) t := by
      simpa using (hasDerivAt_dualSurrogate t hr).fun_neg
    have hd2 : HasDerivAt (fun s ↦ s * (-rStar s r)) (1 * (-rStar t r) + t * sSurrogate t r) t :=
      (hasDerivAt_id t).mul hd_nr
    exact (hd1.add hd2).congr_deriv (by ring)
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · by_cases hk : -1 ∈ Ioo a b
    · have h1 := hbound_seg a (-1) hk.1.le le_rfl hk.2.le fun t ht ↦
        hd_of t (hasDerivAt_neg_rStar_zero ht.2.ne)
      have h2 := hbound_seg (-1) b hk.2.le hk.1.le le_rfl fun t ht ↦
        hd_of t (hasDerivAt_neg_rStar_zero ht.1.ne')
      calc |ψ b - ψ a| = |(ψ b - ψ (-1)) + (ψ (-1) - ψ a)| := by ring_nf
        _ ≤ |ψ b - ψ (-1)| + |ψ (-1) - ψ a| := abs_add_le _ _
        _ ≤ M * (b - -1) + M * (-1 - a) := add_le_add h2 h1
        _ = M * (b - a) := by ring
    · exact hbound_seg a b hab le_rfl le_rfl fun t ht ↦
        hd_of t (hasDerivAt_neg_rStar_zero fun heq ↦ hk (heq ▸ ht))
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · by_cases hk : (1 : ℝ) ∈ Ioo a b
      · have h1 := hbound_seg a 1 hk.1.le le_rfl hk.2.le fun t ht ↦
          hd_of t (hasDerivAt_neg_rStar_one ht.2.ne)
        have h2 := hbound_seg 1 b hk.2.le hk.1.le le_rfl fun t ht ↦
          hd_of t (hasDerivAt_neg_rStar_one ht.1.ne')
        calc |ψ b - ψ a| = |(ψ b - ψ 1) + (ψ 1 - ψ a)| := by ring_nf
          _ ≤ |ψ b - ψ 1| + |ψ 1 - ψ a| := abs_add_le _ _
          _ ≤ M * (b - 1) + M * (1 - a) := add_le_add h2 h1
          _ = M * (b - a) := by ring
      · exact hbound_seg a b hab le_rfl le_rfl fun t ht ↦
          hd_of t (hasDerivAt_neg_rStar_one fun heq ↦ hk (heq ▸ ht))
    · exact hbound_seg a b hab le_rfl le_rfl fun t _ ↦
        hd_of t (hasDerivAt_neg_rStar_sSurrogate t ⟨hr0, hr1⟩)

end Papers.arxiv_1906_00066
