module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Momenzadeh, S. Norouzpoor, "Study of New
   Class of q-fractional Derivative Operator and its Properties", arXiv:1905.11115v1 (submitted
   2019-05-27; source main.tex LastRevised 2020-01-29), https://arxiv.org/abs/1905.11115.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QFractional

/-!
# Generalized $(p, q)$-Fractional Integral and Caputo-Type Derivative Operators

Definitions and basic algebraic API for the generalized $(p, q)$-calculus operators introduced in
M. Momenzadeh and S. Norouzpoor, *Study of New Class of q-fractional Derivative Operator and its
Properties* (`arXiv:1905.11115v1`, Section 1):

1. **Real $q$-analogues and definite Jackson integrals**: `qNumberReal`
   ($[a]_q = \frac{1-q^a}{1-q}$) and `jacksonIntegralOn`
   ($\int_a^b f(x)\,d_q x = \int_0^b f(x)\,d_q x - \int_0^a f(x)\,d_q x$).
2. **Generalized $(p, q)$-power difference and fractional integral**: `pqSubPow`
   ($(x^p - y^p)_{q^p}^{(\alpha)}$) and `pqFracInt` ($J_{a^+, p, q}^\alpha f(x)$), together with
   its exact infinite-series representation at $a = 0$ and power-substitution conjugacy to
   `QCalculus.qFracInt`.
3. **Generalized Riemann--Liouville and Caputo $(p, q)$-fractional derivatives**: `pqDiffOp`
   ($x^{1-p} D_q$), `pqRLDeriv` ($D_{a^+, p, q}^\alpha$), and `caputoPQDeriv`
   (${}^c D_{a^+, p, q}^\alpha$).

## Main declarations

* `Papers.arxiv_1905_11115.qNumberReal`, `Papers.arxiv_1905_11115.qNumberReal_def`,
  `Papers.arxiv_1905_11115.qNumberReal_one`, `Papers.arxiv_1905_11115.qNumberReal_pos`.
* `Papers.arxiv_1905_11115.jacksonIntegralOn`,
  `Papers.arxiv_1905_11115.jacksonIntegralOn_def`,
  `Papers.arxiv_1905_11115.jacksonIntegralOn_add_adjacent`.
* `Papers.arxiv_1905_11115.pqSubPow`, `Papers.arxiv_1905_11115.pqSubPow_def`,
  `Papers.arxiv_1905_11115.pqSubPow_self`, `Papers.arxiv_1905_11115.pqSubPow_zero_right`.
* `Papers.arxiv_1905_11115.pqFracInt`, `Papers.arxiv_1905_11115.pqFracInt_def`,
  `Papers.arxiv_1905_11115.pqFracInt_zero_eq_tsum`,
  `Papers.arxiv_1905_11115.pqFracInt_zero_eq_qFracInt`,
  `Papers.arxiv_1905_11115.pqFracInt_zero_one_eq_qFracInt`.
* `Papers.arxiv_1905_11115.pqDiffOp`, `Papers.arxiv_1905_11115.pqRLDeriv`,
  `Papers.arxiv_1905_11115.caputoPQDeriv`, `Papers.arxiv_1905_11115.caputoPQDeriv_of_lt_one`.

## Source correspondence

* `main.tex` (`arXiv:1905.11115v1`, Section 1):
  - Preliminaries (Section 1, unnumbered displays, lines 83–130): `qNumberReal`,
    `jacksonIntegralOn`.
  - Eqs. (1)–(4) (lines 169–194): `pqSubPow`.
  - Eqs. (7)–(8) (lines 228–236): `pqFracInt`.
  - Eqs. (9)–(10) (lines 240–247): `pqDiffOp`, `pqRLDeriv`.
  - Definition 1, Eq. (11) (lines 250–262): `caputoPQDeriv`, `caputoPQDeriv_of_lt_one`.

## Formalization notes

* In Definition 1, Eq. (11) (line 255), the left-hand side writes `(^c D_{a^+,p,q}^\alpha f)(t)`
  while the right-hand side differentiates with respect to `x`; we evaluate both sides at `x`.
-/

@[expose] public section

namespace Papers.arxiv_1905_11115

open Filter Finset QCalculus

/-! ### Real $q$-analogues and definite Jackson integrals -/

section QNumberAndJackson

/-- Real $q$-analogue $[a]_q = \frac{1 - q^a}{1 - q}$ for $q, a \in \mathbb{R}$. -/
noncomputable def qNumberReal (q a : ℝ) : ℝ :=
  (1 - q ^ a) / (1 - q)

/-- Defining formula for `qNumberReal`. -/
theorem qNumberReal_def (q a : ℝ) : qNumberReal q a = (1 - q ^ a) / (1 - q) := rfl

/-- At $a = 1$, $[1]_q = 1$ for $q \ne 1$. -/
@[simp, grind =]
theorem qNumberReal_one {q : ℝ} (hq : q ≠ 1) : qNumberReal q 1 = 1 := by
  rw [qNumberReal_def, Real.rpow_one, div_self (sub_ne_zero.mpr hq.symm)]

/-- At $a = 0$, $[0]_q = 0$. -/
@[simp, grind =]
theorem qNumberReal_zero (q : ℝ) : qNumberReal q 0 = 0 := by
  simp [qNumberReal_def]

/-- Strict positivity $0 < [a]_q$ for $0 < q < 1$ and $0 < a$. -/
theorem qNumberReal_pos {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    0 < qNumberReal q a := by
  rw [qNumberReal_def]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 ha)) (sub_pos.mpr hq1)

/-- Nonvanishing $[a]_q \ne 0$ for $0 < q < 1$ and $0 < a$. -/
theorem qNumberReal_ne_zero {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    qNumberReal q a ≠ 0 :=
  (qNumberReal_pos hq0 hq1 ha).ne'

/-- Agreement $[n]_q = \mathrm{qInt}\,q\,n$ at natural numbers for $q \ne 1$. -/
theorem qNumberReal_natCast {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    qNumberReal q n = QAnalogue.qInt q n := by
  rw [qNumberReal_def, Real.rpow_natCast, qInt_eq_one_sub_pow_div hq]

/-- Definite Jackson $q$-integral on $[a, b]$:
$\int_a^b f(x)\,d_q x = \int_0^b f(x)\,d_q x - \int_0^a f(x)\,d_q x$. -/
noncomputable def jacksonIntegralOn {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) : 𝕜 :=
  jacksonIntegral q f b - jacksonIntegral q f a

/-- Defining formula for `jacksonIntegralOn`. -/
theorem jacksonIntegralOn_def {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    jacksonIntegralOn q f a b = jacksonIntegral q f b - jacksonIntegral q f a := rfl

/-- At lower limit $a = 0$, $\int_0^b f(x)\,d_q x$ agrees with `QCalculus.jacksonIntegral`. -/
@[simp, grind =]
theorem jacksonIntegralOn_zero_left {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) :
    jacksonIntegralOn q f 0 b = jacksonIntegral q f b := by
  simp [jacksonIntegralOn_def]

/-- Vanishing $\int_a^a f(x)\,d_q x = 0$. -/
@[simp, grind =]
theorem jacksonIntegralOn_self {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    jacksonIntegralOn q f a a = 0 := by
  simp [jacksonIntegralOn_def]

/-- Additivity on adjacent intervals:
$\int_a^b f(x)\,d_q x + \int_b^c f(x)\,d_q x = \int_a^c f(x)\,d_q x$. -/
theorem jacksonIntegralOn_add_adjacent {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) (a b c : 𝕜) :
    jacksonIntegralOn q f a b + jacksonIntegralOn q f b c = jacksonIntegralOn q f a c := by
  simp only [jacksonIntegralOn_def]; ring

/-- Left scalar multiplication for `jacksonIntegralOn`. -/
theorem jacksonIntegralOn_const_mul {𝕜 : Type*} [NormedField 𝕜]
    (q c : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    jacksonIntegralOn q (fun x ↦ c * f x) a b = c * jacksonIntegralOn q f a b := by
  simp only [jacksonIntegralOn_def, jacksonIntegral_def]
  have h1 : (∑' n : ℕ, q ^ n * (c * f (b * q ^ n))) =
      c * ∑' n : ℕ, q ^ n * f (b * q ^ n) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  have h2 : (∑' n : ℕ, q ^ n * (c * f (a * q ^ n))) =
      c * ∑' n : ℕ, q ^ n * f (a * q ^ n) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rw [h1, h2]; ring

/-- Additivity of `jacksonIntegralOn` under summability of the defining series at `a` and `b`. -/
theorem jacksonIntegralOn_add {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) {f g : 𝕜 → 𝕜} (a b : 𝕜)
    (hfa : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hga : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n))
    (hfb : Summable fun n : ℕ ↦ q ^ n * f (b * q ^ n))
    (hgb : Summable fun n : ℕ ↦ q ^ n * g (b * q ^ n)) :
    jacksonIntegralOn q (fun x ↦ f x + g x) a b =
      jacksonIntegralOn q f a b + jacksonIntegralOn q g a b := by
  simp only [jacksonIntegralOn_def, jacksonIntegral_def]
  have hb : (∑' n : ℕ, q ^ n * (f (b * q ^ n) + g (b * q ^ n))) =
      (∑' n : ℕ, q ^ n * f (b * q ^ n)) + ∑' n : ℕ, q ^ n * g (b * q ^ n) := by
    rw [← hfb.tsum_add hgb]; exact tsum_congr fun n ↦ by ring
  have ha : (∑' n : ℕ, q ^ n * (f (a * q ^ n) + g (a * q ^ n))) =
      (∑' n : ℕ, q ^ n * f (a * q ^ n)) + ∑' n : ℕ, q ^ n * g (a * q ^ n) := by
    rw [← hfa.tsum_add hga]; exact tsum_congr fun n ↦ by ring
  rw [hb, ha]; ring

/-- Subtractivity of `jacksonIntegralOn` under summability of the defining series at `a` and `b`. -/
theorem jacksonIntegralOn_sub {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) {f g : 𝕜 → 𝕜} (a b : 𝕜)
    (hfa : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hga : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n))
    (hfb : Summable fun n : ℕ ↦ q ^ n * f (b * q ^ n))
    (hgb : Summable fun n : ℕ ↦ q ^ n * g (b * q ^ n)) :
    jacksonIntegralOn q (fun x ↦ f x - g x) a b =
      jacksonIntegralOn q f a b - jacksonIntegralOn q g a b := by
  have h1 := jacksonIntegralOn_add q (f := f) (g := fun x ↦ -g x) a b hfa
    (hga.neg.congr fun n ↦ by ring) hfb (hgb.neg.congr fun n ↦ by ring)
  have h2 : jacksonIntegralOn q (fun x ↦ -g x) a b = -jacksonIntegralOn q g a b := by
    simpa only [neg_one_mul] using jacksonIntegralOn_const_mul q (-1) g a b
  simpa only [sub_eq_add_neg, h2] using h1

end QNumberAndJackson

/-! ### Generalized $(p, q)$-power difference and $(p, q)$-fractional integral -/

section PQSubPowAndFracInt

/-- Generalized $(p, q)$-power difference
$(x^p - y^p)_{q^p}^{(\alpha)} = \mathrm{qSubPow}\,(q^p)\,(x^p)\,(y^p)\,\alpha$. -/
noncomputable def pqSubPow (p q x y α : ℝ) : ℝ :=
  qSubPow (q ^ p) (x ^ p) (y ^ p) α

/-- Defining formula for `pqSubPow`. -/
theorem pqSubPow_def (p q x y α : ℝ) :
    pqSubPow p q x y α = qSubPow (q ^ p) (x ^ p) (y ^ p) α := rfl

/-- Specialization $p = 1$ to `QCalculus.qSubPow`. -/
@[simp, grind =]
theorem pqSubPow_one_left (q x y α : ℝ) : pqSubPow 1 q x y α = qSubPow q x y α := by
  simp [pqSubPow_def]

/-- Diagonal vanishing $(x^p - x^p)_{q^p}^{(\alpha)} = 0$ for $x > 0$. -/
theorem pqSubPow_self (p q : ℝ) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    pqSubPow p q x x α = 0 := by
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  simp [pqSubPow_def, qSubPow_def, hxp.not_ge, div_self hxp.ne', TauCeti.qPochhammerInf_one_left]

/-- Evaluation at $y = 0$: $(x^p - 0^p)_{q^p}^{(\alpha)} = x^{p\alpha}$ for $p > 0$ and
$x > 0$. -/
theorem pqSubPow_zero_right {p : ℝ} (hp : 0 < p) (q : ℝ) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    pqSubPow p q x 0 α = x ^ (p * α) := by
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  simp [pqSubPow_def, qSubPow_def, Real.zero_rpow hp.ne', hxp.not_ge,
    TauCeti.qPochhammerInf_zero_left, ← Real.rpow_mul hx.le]

/-- Strict positivity $0 < (x^p - y^p)_{q^p}^{(\alpha)}$ for $0 < q < 1$, $p > 0$, $0 < x$,
$0 \le y < x$, and $(q^p)^\alpha (y^p / x^p) < 1$. -/
theorem pqSubPow_pos {p q x y α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p)
    (hx : 0 < x) (hy0 : 0 ≤ y) (hyx : y < x)
    (hqα : (q ^ p) ^ α * (y ^ p / x ^ p) < 1) :
    0 < pqSubPow p q x y α := by
  rw [pqSubPow_def]
  exact qSubPow_pos (Real.rpow_pos_of_pos hq0 p) (Real.rpow_lt_one hq0.le hq1 hp)
    (Real.rpow_pos_of_pos hx p) (Real.rpow_nonneg hy0 p)
    (Real.rpow_lt_rpow hy0 hyx hp) hqα

/-- Generalized left-sided $(p, q)$-fractional integral operator
$J_{a^+, p, q}^\alpha f(x) = \frac{([p]_q)^{1-\alpha}}{\Gamma_{q^p}(\alpha)}
\int_a^x w^{p-1} f(w) (x^p - (wq)^p)_{q^p}^{(\alpha - 1)}\,d_q w$ for $\alpha \ne 0$, and
$J_{a^+, p, q}^0 f(x) = f(x)$. -/
noncomputable def pqFracInt (a p q α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if α = 0 then f x
  else ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) *
    jacksonIntegralOn q (fun w ↦ w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) a x

/-- Defining formula for `pqFracInt`. -/
theorem pqFracInt_def (a p q α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pqFracInt a p q α f x =
      if α = 0 then f x
      else ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) *
        jacksonIntegralOn q (fun w ↦ w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) a x :=
  rfl

/-- At order $\alpha = 0$, $J_{a^+, p, q}^0 f(x) = f(x)$. -/
@[simp, grind =]
theorem pqFracInt_zero_order (a p q : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pqFracInt a p q 0 f x = f x := by
  simp [pqFracInt_def]

/-- Evaluation formula for `pqFracInt` when $\alpha \ne 0$. -/
theorem pqFracInt_of_ne_zero (a p q : ℝ) {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    pqFracInt a p q α f x =
      ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) *
        jacksonIntegralOn q (fun w ↦ w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) a x := by
  simp [pqFracInt_def, hα]

/-- Vanishing at $x = 0$ when $a = 0$ and $\alpha \ne 0$: $J_{0^+, p, q}^\alpha f(0) = 0$. -/
theorem pqFracInt_zero_at_zero (p q : ℝ) {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℝ) :
    pqFracInt 0 p q α f 0 = 0 := by
  simp [pqFracInt_of_ne_zero 0 p q hα]

/-- Left scalar multiplication for `pqFracInt`. -/
theorem pqFracInt_const_mul (a p q α c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pqFracInt a p q α (fun w ↦ c * f w) x = c * pqFracInt a p q α f x := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [pqFracInt_of_ne_zero a p q hα, pqFracInt_of_ne_zero a p q hα]
    have hfun : (fun w ↦ w ^ (p - 1) * (c * f w) * pqSubPow p q x (w * q) (α - 1)) =
        fun w ↦ c * (w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) := by
      ext w; ring
    rw [hfun, jacksonIntegralOn_const_mul]; ring

private lemma rpow_rpow_inv_eq {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Power-substitution conjugacy at $a = 0$: for $0 < q < 1$, $0 < p$, $0 < \alpha$, and $0 < x$,
$J_{0^+, p, q}^\alpha f(x) = ([p]_q)^{-\alpha} I_{q^p}^\alpha (s \mapsto f(s^{1/p}))(x^p)$. -/
theorem pqFracInt_zero_eq_qFracInt {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    pqFracInt 0 p q α f x =
      (qNumberReal q p) ^ (-α) * qFracInt (q ^ p) α (fun s ↦ f (s ^ (1 / p))) (x ^ p) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qp : 0 < 1 - q ^ p := sub_pos.mpr hqp1
  have h1qp_eq : 1 - q ^ p = qNumberReal q p * (1 - q) := by
    rw [qNumberReal_def]; field_simp [h1q.ne']
  rw [pqFracInt_of_ne_zero 0 p q hα.ne', jacksonIntegralOn_zero_left, jacksonIntegral_def,
    qFracInt_of_pos hα.ne' _ hxp, jacksonIntegral_def]
  have hpre :
      (qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α * ((1 - q) * x) =
        (qNumberReal q p) ^ (-α) * ((qGammaReal (q ^ p) α)⁻¹ * ((1 - q ^ p) * x ^ p)) *
          x ^ (1 - p) := by
    rw [h1qp_eq]
    have hp_split : (qNumberReal q p) ^ (1 - α) = (qNumberReal q p) ^ (-α) * qNumberReal q p := by
      rw [← Real.rpow_add_one hpq_pos.ne']; congr 1; ring
    have hx_split : x = x ^ p * x ^ (1 - p) := by
      rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
    conv_lhs => rw [hp_split, hx_split]
    ring
  have hmul_sum :
      x ^ (1 - p) * ∑' n : ℕ,
          q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (α - 1)) =
        ∑' n : ℕ, (q ^ p) ^ n *
          (qSubPow (q ^ p) (x ^ p) (q ^ p * (x ^ p * (q ^ p) ^ n)) (α - 1) *
            f ((x ^ p * (q ^ p) ^ n) ^ (1 / p))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hxq_nn : 0 ≤ x * q ^ n := mul_nonneg hx.le (pow_nonneg hq0.le n)
    have hxq_pow : (x * q ^ n) ^ p = x ^ p * (q ^ p) ^ n := by
      rw [Real.mul_rpow hx.le (pow_nonneg hq0.le n), ← Real.rpow_natCast q n,
        ← Real.rpow_mul hq0.le, mul_comm (n : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
    have harg_f : ((x ^ p * (q ^ p) ^ n) ^ (1 / p)) = x * q ^ n := by
      rw [← hxq_pow, rpow_rpow_inv_eq hp hxq_nn]
    have harg_sub : q ^ p * (x ^ p * (q ^ p) ^ n) = (x * q ^ n * q) ^ p := by
      rw [Real.mul_rpow hxq_nn hq0.le, hxq_pow]; ring
    have hq_pow_match : x ^ (1 - p) * (q ^ n * (x * q ^ n) ^ (p - 1)) = (q ^ p) ^ n := by
      rw [Real.mul_rpow hx.le (pow_nonneg hq0.le n)]
      have hx1 : x ^ (1 - p) * x ^ (p - 1) = 1 := by
        rw [← Real.rpow_add hx, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
      have hq1' : q ^ n * (q ^ n) ^ (p - 1) = (q ^ p) ^ n := by
        rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0,
          ← Real.rpow_natCast (q ^ p) n, ← Real.rpow_mul hq0.le]
        congr 1; ring
      calc
        x ^ (1 - p) * (q ^ n * (x ^ (p - 1) * (q ^ n) ^ (p - 1)))
            = (x ^ (1 - p) * x ^ (p - 1)) * (q ^ n * (q ^ n) ^ (p - 1)) := by ring
        _ = (q ^ p) ^ n := by rw [hx1, one_mul, hq1']
    rw [harg_f, harg_sub, pqSubPow_def]
    calc
      x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
          qSubPow (q ^ p) (x ^ p) ((x * q ^ n * q) ^ p) (α - 1)))
          = (x ^ (1 - p) * (q ^ n * (x * q ^ n) ^ (p - 1))) *
              (qSubPow (q ^ p) (x ^ p) ((x * q ^ n * q) ^ p) (α - 1) * f (x * q ^ n)) := by ring
      _ = (q ^ p) ^ n * (qSubPow (q ^ p) (x ^ p) ((x * q ^ n * q) ^ p) (α - 1) *
            f (x * q ^ n)) := by
            rw [hq_pow_match]
  rw [← mul_assoc, hpre, mul_assoc _ (x ^ (1 - p)), hmul_sum]
  ring

/-- Exact infinite-series representation at $a = 0$: for $0 < q < 1$, $0 < p$, $0 < \alpha$, and
$0 < x$,
$J_{0^+, p, q}^\alpha f(x) = ([p]_q)^{-\alpha} (1 - q^p)^\alpha x^{p\alpha}
\sum_{n=0}^\infty \frac{(q^{p\alpha}; q^p)_n}{(q^p; q^p)_n} q^{pn} f(x q^n)$. -/
theorem pqFracInt_zero_eq_tsum {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    pqFracInt 0 p q α f x =
      (qNumberReal q p) ^ (-α) * (1 - q ^ p) ^ α * x ^ (p * α) *
        ∑' n : ℕ, (TauCeti.qPochhammer ((q ^ p) ^ α) (q ^ p) n /
          TauCeti.qPochhammer (q ^ p) (q ^ p) n) * (q ^ p) ^ n * f (x * q ^ n) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα f hx, qFracInt_eq_tsum hqp0 hqp1 hα _ hxp,
    ← Real.rpow_mul hx.le, ← mul_assoc, ← mul_assoc]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hxq_nn : 0 ≤ x * q ^ n := mul_nonneg hx.le (pow_nonneg hq0.le n)
  have hxq_pow : (x * q ^ n) ^ p = x ^ p * (q ^ p) ^ n := by
    rw [Real.mul_rpow hx.le (pow_nonneg hq0.le n), ← Real.rpow_natCast q n,
      ← Real.rpow_mul hq0.le, mul_comm (n : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
  rw [← hxq_pow, rpow_rpow_inv_eq hp hxq_nn]

/-- Specialization $p = 1, a = 0$ to `QCalculus.qFracInt` for $0 < q < 1$, $0 < \alpha$, and
$0 < x$. -/
theorem pqFracInt_zero_one_eq_qFracInt {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    pqFracInt 0 1 q α f x = qFracInt q α f x := by
  rw [pqFracInt_zero_eq_qFracInt hq0 hq1 one_pos hα f hx]
  simp [qNumberReal_one hq1.ne]

end PQSubPowAndFracInt

/-! ### Generalized Riemann--Liouville and Caputo $(p, q)$-fractional derivatives -/

section PQDerivatives

/-- Differential operator $(x^{1-p} D_q g)(x) = x^{1-p} \mathrm{qDeriv}\,q\,g\,x$. -/
noncomputable def pqDiffOp (p q : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ (1 - p) * qDeriv q g x

/-- Defining formula for `pqDiffOp`. -/
theorem pqDiffOp_def (p q : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pqDiffOp p q g x = x ^ (1 - p) * qDeriv q g x := rfl

/-- Specialization $p = 1$ to `QCalculus.qDeriv`. -/
@[simp, grind =]
theorem pqDiffOp_one_left (q : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pqDiffOp 1 q g x = qDeriv q g x := by
  simp [pqDiffOp_def]

/-- Power-substitution identity $(x^{1-p} D_q g)(x) = [p]_q D_{q^p}(s \mapsto g(s^{1/p}))(x^p)$
for $0 < q < 1$, $0 < p$, and $0 < x$. -/
theorem pqDiffOp_eq_qDeriv_rpow {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p)
    (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    pqDiffOp p q g x =
      qNumberReal q p * qDeriv (q ^ p) (fun s ↦ g (s ^ (1 / p))) (x ^ p) := by
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qp : 0 < 1 - q ^ p := sub_pos.mpr hqp1
  rw [pqDiffOp_def, qDeriv_of_ne_zero hx.ne', qDeriv_of_ne_zero hxp.ne']
  have harg1 : (x ^ p) ^ (1 / p) = x := rpow_rpow_inv_eq hp hx.le
  have hqx_nn : 0 ≤ q * x := mul_nonneg hq0.le hx.le
  have harg2 : (q ^ p * x ^ p) ^ (1 / p) = q * x := by
    rw [← Real.mul_rpow hq0.le hx.le, rpow_rpow_inv_eq hp hqx_nn]
  rw [harg1, harg2, qNumberReal_def]
  have hx_split : x ^ (1 - p) = x / x ^ p := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hx_split]
  field_simp [hx.ne', hxp.ne', h1q.ne', h1qp.ne']

/-- Generalized Riemann--Liouville $(p, q)$-fractional derivative of order $\alpha \ge 0$:
$(D_{a^+, p, q}^0 f)(x) = f(x)$, and for $\alpha > 0$ with $n = \lfloor \alpha \rfloor + 1$,
$(D_{a^+, p, q}^\alpha f)(x) = (x^{1-p} D_q)^n (J_{a^+, p, q}^{n-\alpha} f)(x)$. -/
noncomputable def pqRLDeriv (a p q α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if α = 0 then f x
  else Nat.iterate (pqDiffOp p q) (Nat.floor α + 1)
    (pqFracInt a p q ((Nat.floor α + 1 : ℕ) - α) f) x

/-- Defining formula for `pqRLDeriv`. -/
theorem pqRLDeriv_def (a p q α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pqRLDeriv a p q α f x =
      if α = 0 then f x
      else Nat.iterate (pqDiffOp p q) (Nat.floor α + 1)
        (pqFracInt a p q ((Nat.floor α + 1 : ℕ) - α) f) x := rfl

/-- At order $\alpha = 0$, $(D_{a^+, p, q}^0 f)(x) = f(x)$. -/
@[simp, grind =]
theorem pqRLDeriv_zero_order (a p q : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pqRLDeriv a p q 0 f x = f x := by
  simp [pqRLDeriv_def]

/-- First-order formula $(D_{a^+, p, q}^\alpha f)(x) = x^{1-p} D_q (J_{a^+, p, q}^{1-\alpha} f)(x)$
for $0 < \alpha < 1$. -/
theorem pqRLDeriv_of_lt_one (a p q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : ℝ → ℝ) (x : ℝ) :
    pqRLDeriv a p q α f x =
      x ^ (1 - p) * qDeriv q (pqFracInt a p q (1 - α) f) x := by
  have hfl : Nat.floor α = 0 := Nat.floor_eq_zero.mpr hα1
  simp [pqRLDeriv_def, hα0.ne', hfl, pqDiffOp_def]

/-- Caputo-type $(p, q)$-fractional derivative of order $\alpha$:
$({}^c D_{a^+, p, q}^\alpha f)(x) = (D_{a^+, p, q}^\alpha)(f - f(a))(x)$. -/
noncomputable def caputoPQDeriv (a p q α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  pqRLDeriv a p q α (fun w ↦ f w - f a) x

/-- Defining formula for `caputoPQDeriv`. -/
theorem caputoPQDeriv_def (a p q α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    caputoPQDeriv a p q α f x = pqRLDeriv a p q α (fun w ↦ f w - f a) x := rfl

/-- Explicit integral formula for `caputoPQDeriv` when $0 < \alpha < 1$:
$({}^c D_{a^+, p, q}^\alpha f)(x) = \frac{([p]_q)^\alpha}{\Gamma_{q^p}(1-\alpha)}
x^{1-p} D_q \int_a^x w^{p-1} [f(w) - f(a)] (x^p - (wq)^p)_{q^p}^{(-\alpha)}\,d_q w$. -/
theorem caputoPQDeriv_of_lt_one (a p q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : ℝ → ℝ) (x : ℝ) :
    caputoPQDeriv a p q α f x =
      ((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        (x ^ (1 - p) * qDeriv q (fun y ↦ jacksonIntegralOn q
          (fun w ↦ w ^ (p - 1) * (f w - f a) * pqSubPow p q y (w * q) (-α)) a y) x) := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one a p q hα0 hα1]
  have hfn : pqFracInt a p q (1 - α) (fun w ↦ f w - f a) =
      fun y ↦ ((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        jacksonIntegralOn q
          (fun w ↦ w ^ (p - 1) * (f w - f a) * pqSubPow p q y (w * q) (-α)) a y := by
    ext y
    rw [pqFracInt_of_ne_zero a p q h1α]
    congr 1
    · congr 1
      · congr 1; exact sub_sub_cancel 1 α
    · congr 1; ext w; congr 1; congr 1; ring
  by_cases hx0 : x = 0
  · rw [hx0, hfn, qDeriv_zero]
    by_cases hp1 : 1 - p = 0
    · rw [hp1, Real.rpow_zero, one_mul, one_mul, qDeriv_zero]
      exact deriv_const_mul_field (𝕜 := ℝ) (qNumberReal q p ^ α / qGammaReal (q ^ p) (1 - α))
    · rw [Real.zero_rpow hp1, zero_mul, zero_mul, mul_zero]
  · rw [hfn, qDeriv_const_mul q _ _ hx0]; ring

/-- Vanishing of `caputoPQDeriv` on constant functions for $0 < \alpha < 1$. -/
theorem caputoPQDeriv_const (a p q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (c x : ℝ) :
    caputoPQDeriv a p q α (fun _ ↦ c) x = 0 := by
  rw [caputoPQDeriv_of_lt_one a p q hα0 hα1]
  have hzero : (fun y ↦ jacksonIntegralOn q
      (fun w ↦ w ^ (p - 1) * (c - c) * pqSubPow p q y (w * q) (-α)) a y) = fun _ ↦ 0 := by
    ext y
    simp only [sub_self, mul_zero, zero_mul, jacksonIntegralOn_def, jacksonIntegral_def,
      tsum_zero, mul_zero]
  rw [hzero, qDeriv_const, mul_zero, mul_zero]

/-- Left scalar multiplication for `caputoPQDeriv` when $0 < \alpha < 1$ and $x \ne 0$. -/
theorem caputoPQDeriv_const_mul (a p q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (c : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    caputoPQDeriv a p q α (fun w ↦ c * f w) x = c * caputoPQDeriv a p q α f x := by
  rw [caputoPQDeriv_of_lt_one a p q hα0 hα1, caputoPQDeriv_of_lt_one a p q hα0 hα1]
  have hfn : (fun y ↦ jacksonIntegralOn q
      (fun w ↦ w ^ (p - 1) * (c * f w - c * f a) * pqSubPow p q y (w * q) (-α)) a y) =
      fun y ↦ c * jacksonIntegralOn q
        (fun w ↦ w ^ (p - 1) * (f w - f a) * pqSubPow p q y (w * q) (-α)) a y := by
    ext y
    have hsub : (fun w ↦ w ^ (p - 1) * (c * f w - c * f a) * pqSubPow p q y (w * q) (-α)) =
        fun w ↦ c * (w ^ (p - 1) * (f w - f a) * pqSubPow p q y (w * q) (-α)) := by
      ext w; ring
    rw [hsub, jacksonIntegralOn_const_mul]
  rw [hfn, qDeriv_const_mul q _ _ hx]; ring

end PQDerivatives

end Papers.arxiv_1905_11115
