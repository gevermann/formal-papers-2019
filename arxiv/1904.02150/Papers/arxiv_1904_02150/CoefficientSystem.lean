module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh, "Two
   Peculiar Classes of Solvable Systems Featuring 2 Dependent Variables Evolving in
   Discrete-Time via 2 Nonlinearly-Coupled First-Order Recursion Relations", arXiv:1904.02150
   (v1), https://arxiv.org/abs/1904.02150v1, DOI: https://doi.org/10.1080/14029251.2019.1640460.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_02150.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Solution of the Auxiliary Coefficient System

Complete formalization of the auxiliary two-variable discrete-time triangular coefficient system,
its exact integer-exponent divisibility properties, its general and geometric-sum closed-form
trajectories, the boundary case $k = 0$, sharpness witnesses for parameter hypotheses, and the
integer-power sign parity identities of Calogero and Payandeh (`arXiv:1904.02150v1`), proved under
standard Lean axioms.

## Main results

* `Papers.arxiv_1904_02150.neg_zpow_eq_sign_mul`,
  `Papers.arxiv_1904_02150.neg_zpow_of_even`,
  `Papers.arxiv_1904_02150.neg_zpow_of_odd`,
  `Papers.arxiv_1904_02150.remark_2_2_literal_counterexample`:
  Exact integer-power parity identities $(-z)^s = (-1)^s z^s$ ($z^s$ for even $s$, $-z^s$ for odd
  $s$) and concrete counterexample certifying the omitted exponent $s$ in the literal text.
* `Papers.arxiv_1904_02150.dvd_one_add_pow_sub_one`,
  `Papers.arxiv_1904_02150.sq_dvd_one_add_pow_sub_mul_sub_one`,
  `Papers.arxiv_1904_02150.sq_dvd_coeffSolY2Aux_alpha_exp`,
  `Papers.arxiv_1904_02150.dvd_coeffSolY2Aux_y1_exp`:
  Exact integer divisibility of every rational-looking exponent numerator in the closed-form
  trajectory formulas for arbitrary integer parameters $k, q, r \in \mathbb{Z}$.
* `Papers.arxiv_1904_02150.coeffSol_zero`,
  `Papers.arxiv_1904_02150.coeffSol_evolvesBy`,
  `Papers.arxiv_1904_02150.coeffSol_evolvesBy_of_pos`,
  `Papers.arxiv_1904_02150.evolvesBy_coeffStep_iff_eq_coeffSol`:
  Initial-value consistency, step evolution, and trajectory uniqueness for `coeffSol`, both for
  arbitrary nonzero $k \in \mathbb{Z}$ under nonzero base hypotheses and for positive $k > 0$
  with nonnegative polynomial exponents without nonzero assumptions on $\alpha$ or $y_1(0)$.
* `Papers.arxiv_1904_02150.coeffSolZeroK`,
  `Papers.arxiv_1904_02150.coeffSolZeroK_evolvesBy`,
  `Papers.arxiv_1904_02150.coeffSol_not_evolvesBy_of_k_eq_zero`,
  `Papers.arxiv_1904_02150.coeffSol_not_evolvesBy_of_beta_eq_zero`:
  Exact unconditional closed-form trajectory in the $k = 0$ boundary regime together with concrete
  counterexamples showing the sharpness of $k \neq 0$, $\beta \neq 0$, and $\alpha \neq 0$ for
  `coeffSol`.
* `Papers.arxiv_1904_02150.coeffExpU_spec`,
  `Papers.arxiv_1904_02150.coeffSol_eq_spec`,
  `Papers.arxiv_1904_02150.coeffSolSpec_evolvesBy`,
  `Papers.arxiv_1904_02150.coeffSolSpec_evolvesBy_of_pos`,
  `Papers.arxiv_1904_02150.coeffSolY2Aux_spec_resonant`:
  Reduction to the explicit geometric-sum formula `coeffSolSpec` when $q = 2k$, $r = 2(1+k)$, and
  $(\alpha/\beta)^2 \neq 1$, plus the linear-in-$\ell$ resonant companion when
  $(\alpha/\beta)^2 = 1$.

## Source correspondence

* Section 2, equations `2y12tilde` and `2y12` (`2y1`, `2y1b`, `2y1c`, `2y1d`), `main.tex`
  lines 388--435: auxiliary triangular coefficient system, closed-form trajectory `coeffSol`, and
  exact integer divisibility of all exponents when $k, q, r \in \mathbb{Z}$.
* Section 2, equations `2qrk` and `2y12Spec` (`2y1Spec`, `2y2Specb`, `2y2Specc`), `main.tex`
  lines 436--464: vanishing of $u = kr - (1+k)q$ and explicit geometric-sum evaluation
  `coeffSolSpec`.
* Remark 2.2, `main.tex` lines 546--549: parity simplification of $(-z)^s$ for $s \in \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_1904_02150

/-! ### Uniqueness of Discrete-Time Initial-Value Trajectories -/

/-- Two discrete-time trajectories governed by the same step family and sharing the same initial
value at $\ell = 0$ coincide at every discrete time $\ell \in \mathbb{N}$. -/
theorem evolvesBy_unique {α : Type*} {step : ℕ → α → α} {y z : ℕ → α}
    (hy : EvolvesBy step y) (hz : EvolvesBy step z) (h0 : y 0 = z 0) (ℓ : ℕ) :
    y ℓ = z ℓ := by
  rw [evolvesBy_iff] at hy hz
  induction ℓ with
  | zero => exact h0
  | succ n ih => rw [hy n, hz n, ih]

/-! ### Integer-Power Sign Parity Identities -/

/-- For every complex number $z$ and integer exponent $s \in \mathbb{Z}$, the integer power of
$-z$ factors as $(-z)^s = (-1)^s z^s$. -/
theorem neg_zpow_eq_sign_mul (z : ℂ) (s : ℤ) : (-z) ^ s = (-1 : ℂ) ^ s * z ^ s := by
  have hneg : -z = (-1 : ℂ) * z := by ring
  rw [hneg, mul_zpow]

/-- When $s \in \mathbb{Z}$ is even, $(-z)^s = z^s$ for every $z \in \mathbb{C}$. -/
theorem neg_zpow_of_even {s : ℤ} (hs : Even s) (z : ℂ) : (-z) ^ s = z ^ s := by
  rcases hs with ⟨m, rfl⟩
  have htwo : m + m = 2 * m := by ring
  rw [neg_zpow_eq_sign_mul, htwo, zpow_mul]
  norm_num

/-- When $s \in \mathbb{Z}$ is odd, $(-z)^s = -z^s$ for every $z \in \mathbb{C}$. -/
theorem neg_zpow_of_odd {s : ℤ} (hs : Odd s) (z : ℂ) : (-z) ^ s = -z ^ s := by
  rcases hs with ⟨m, rfl⟩
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [neg_zpow_eq_sign_mul, zpow_add₀ h1, zpow_mul]
  norm_num

/-- Concrete witness certifying that for $z = 2$, $(-z)^2 \neq z$ and $(-z)^3 \neq -z$, so the
exponent $s$ cannot be omitted on the right-hand side of $(-z)^s = \pm z^s$. -/
theorem remark_2_2_literal_counterexample :
    (-(2 : ℂ)) ^ (2 : ℤ) ≠ (2 : ℂ) ∧ (-(2 : ℂ)) ^ (3 : ℤ) ≠ -(2 : ℂ) := by
  norm_num

/-! ### Exact Integer Divisibility and Quotient Recurrences -/

private lemma ediv_add_ediv_of_dvd {a b d : ℤ} (hd : d ≠ 0) (ha : d ∣ a) (hb : d ∣ b) :
    (a + b) / d = a / d + b / d := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  rw [← mul_add, Int.mul_ediv_cancel_left _ hd, Int.mul_ediv_cancel_left _ hd,
    Int.mul_ediv_cancel_left _ hd]

/-- For every integer $k \in \mathbb{Z}$ and step $\ell \in \mathbb{N}$, $k$ divides
$(1 + k)^\ell - 1$. -/
theorem dvd_one_add_pow_sub_one (k : ℤ) (ℓ : ℕ) : k ∣ (1 + k) ^ ℓ - 1 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    have hstep : (1 + k) ^ (n + 1) - 1 = (1 + k) * ((1 + k) ^ n - 1) + k := by ring
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_right ih (1 + k)) (dvd_refl k)

/-- For every integer $k \in \mathbb{Z}$ and step $\ell \in \mathbb{N}$, $k^2$ divides
$(1 + k)^\ell - k \ell - 1$. -/
theorem sq_dvd_one_add_pow_sub_mul_sub_one (k : ℤ) (ℓ : ℕ) :
    k ^ 2 ∣ (1 + k) ^ ℓ - k * (ℓ : ℤ) - 1 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    have hstep :
        (1 + k) ^ (n + 1) - k * ↑(n + 1) - 1 =
          ((1 + k) ^ n - k * ↑n - 1) + k * ((1 + k) ^ n - 1) := by
      push_cast; ring
    rw [hstep]
    have hsecond : k ^ 2 ∣ k * ((1 + k) ^ n - 1) := by
      rcases dvd_one_add_pow_sub_one k n with ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
    exact dvd_add ih hsecond

/-- For all integers $k, q, r \in \mathbb{Z}$ and $s \in \mathbb{N}$, $k^2$ divides the
$\alpha$-exponent numerator $u ((1 + k)^s - 1) + q k s$ in `coeffSolY2Aux`. -/
theorem sq_dvd_coeffSolY2Aux_alpha_exp (k q r : ℤ) (s : ℕ) :
    k ^ 2 ∣ coeffExpU k q r * ((1 + k) ^ s - 1) + q * k * (s : ℤ) := by
  rw [coeffExpU_apply]
  have hdecomp :
      (k * r - (1 + k) * q) * ((1 + k) ^ s - 1) + q * k * (s : ℤ) =
        k * (r - q) * ((1 + k) ^ s - 1) - q * ((1 + k) ^ s - k * (s : ℤ) - 1) := by
    ring
  rw [hdecomp]
  have hfirst : k ^ 2 ∣ k * (r - q) * ((1 + k) ^ s - 1) := by
    rcases dvd_one_add_pow_sub_one k s with ⟨m, hm⟩
    exact ⟨(r - q) * m, by rw [hm]; ring⟩
  have hsecond : k ^ 2 ∣ q * ((1 + k) ^ s - k * (s : ℤ) - 1) :=
    dvd_mul_of_dvd_right (sq_dvd_one_add_pow_sub_mul_sub_one k s) q
  exact dvd_sub hfirst hsecond

/-- For all integers $k, q, r \in \mathbb{Z}$ and $s \in \mathbb{N}$, $k$ divides the
$y_1(0)$-exponent numerator $u (1 + k)^s + q$ in `coeffSolY2Aux`. -/
theorem dvd_coeffSolY2Aux_y1_exp (k q r : ℤ) (s : ℕ) :
    k ∣ coeffExpU k q r * (1 + k) ^ s + q := by
  rw [coeffExpU_apply]
  have hdecomp :
      (k * r - (1 + k) * q) * (1 + k) ^ s + q =
        k * (r * (1 + k) ^ s) - q * ((1 + k) ^ (s + 1) - 1) := by
    ring
  rw [hdecomp]
  exact dvd_sub (dvd_mul_right k _)
    (dvd_mul_of_dvd_right (dvd_one_add_pow_sub_one k (s + 1)) q)

/-- One-step recurrence for the exact integer quotient $((1 + k)^\ell - 1) / k$ when
$k \neq 0$. -/
theorem one_add_pow_sub_one_ediv_succ {k : ℤ} (hk : k ≠ 0) (ℓ : ℕ) :
    ((1 + k) ^ (ℓ + 1) - 1) / k = 1 + (1 + k) * (((1 + k) ^ ℓ - 1) / k) := by
  rcases dvd_one_add_pow_sub_one k ℓ with ⟨m, hm⟩
  have hstep : (1 + k) ^ (ℓ + 1) - 1 = k * (1 + (1 + k) * m) := by
    calc
      (1 + k) ^ (ℓ + 1) - 1 = k + (1 + k) * ((1 + k) ^ ℓ - 1) := by ring
      _ = k + (1 + k) * (k * m) := by rw [hm]
      _ = k * (1 + (1 + k) * m) := by ring
  rw [hstep, hm, Int.mul_ediv_cancel_left _ hk, Int.mul_ediv_cancel_left _ hk]

/-- One-step recurrence for the outer $\alpha$-exponent quotient
$(q ((1 + k)^\ell - k \ell - 1)) / k^2$ in `coeffSolY2` when $k \neq 0$. -/
theorem mul_one_add_pow_sub_mul_sub_one_ediv_sq_succ {k : ℤ} (hk : k ≠ 0) (q : ℤ) (ℓ : ℕ) :
    (q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1)) / k ^ 2 =
      q * (((1 + k) ^ ℓ - 1) / k) + (q * ((1 + k) ^ ℓ - k * ↑ℓ - 1)) / k ^ 2 := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rcases dvd_one_add_pow_sub_one k ℓ with ⟨m1, hm1⟩
  rcases sq_dvd_one_add_pow_sub_mul_sub_one k ℓ with ⟨m2, hm2⟩
  have hstep :
      q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1) = k ^ 2 * (q * m1 + q * m2) := by
    calc
      q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1) =
          q * k * ((1 + k) ^ ℓ - 1) + q * ((1 + k) ^ ℓ - k * ↑ℓ - 1) := by
        push_cast; ring
      _ = q * k * (k * m1) + q * (k ^ 2 * m2) := by rw [hm1, hm2]
      _ = k ^ 2 * (q * m1 + q * m2) := by ring
  have hprev : q * ((1 + k) ^ ℓ - k * ↑ℓ - 1) = k ^ 2 * (q * m2) := by
    rw [hm2]; ring
  rw [hstep, hm1, hprev, Int.mul_ediv_cancel_left _ hk2, Int.mul_ediv_cancel_left _ hk,
    Int.mul_ediv_cancel_left _ hk2]

/-- One-step recurrence for the outer $y_1(0)$-exponent quotient $(q ((1 + k)^\ell - 1)) / k$ in
`coeffSolY2` when $k \neq 0$. -/
theorem mul_one_add_pow_sub_one_ediv_succ {k : ℤ} (hk : k ≠ 0) (q : ℤ) (ℓ : ℕ) :
    (q * ((1 + k) ^ (ℓ + 1) - 1)) / k =
      (q * ((1 + k) ^ ℓ - 1)) / k + q * (1 + k) ^ ℓ := by
  rcases dvd_one_add_pow_sub_one k ℓ with ⟨m, hm⟩
  have hstep : q * ((1 + k) ^ (ℓ + 1) - 1) = k * (q * m + q * (1 + k) ^ ℓ) := by
    calc
      q * ((1 + k) ^ (ℓ + 1) - 1) = q * ((1 + k) ^ ℓ - 1) + q * k * (1 + k) ^ ℓ := by ring
      _ = q * (k * m) + q * k * (1 + k) ^ ℓ := by rw [hm]
      _ = k * (q * m + q * (1 + k) ^ ℓ) := by ring
  have hprev : q * ((1 + k) ^ ℓ - 1) = k * (q * m) := by rw [hm]; ring
  rw [hstep, hprev, Int.mul_ediv_cancel_left _ hk, Int.mul_ediv_cancel_left _ hk]

/-- Sum identity combining the outer $\alpha$-exponent at step $\ell + 1$ with the $s = \ell$
inhomogeneous $\alpha$-exponent in `coeffSolY2Aux` to yield $r (((1 + k)^\ell - 1) / k)$. -/
theorem coeffSolY2_alpha_exp_add_aux {k : ℤ} (hk : k ≠ 0) (q r : ℤ) (ℓ : ℕ) :
    (q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1)) / k ^ 2 +
        (coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) / k ^ 2 =
      r * (((1 + k) ^ ℓ - 1) / k) := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hdvd1 : k ^ 2 ∣ q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1) :=
    dvd_mul_of_dvd_right (sq_dvd_one_add_pow_sub_mul_sub_one k (ℓ + 1)) q
  have hdvd2 : k ^ 2 ∣ coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ :=
    sq_dvd_coeffSolY2Aux_alpha_exp k q r ℓ
  rw [← ediv_add_ediv_of_dvd hk2 hdvd1 hdvd2, coeffExpU_apply]
  rcases dvd_one_add_pow_sub_one k ℓ with ⟨m, hm⟩
  have hnum :
      q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1) +
          ((k * r - (1 + k) * q) * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) =
        k ^ 2 * (r * m) := by
    calc
      q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1) +
          ((k * r - (1 + k) * q) * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) =
          k * r * ((1 + k) ^ ℓ - 1) := by
        push_cast; ring
      _ = k * r * (k * m) := by rw [hm]
      _ = k ^ 2 * (r * m) := by ring
  rw [hnum, hm, Int.mul_ediv_cancel_left _ hk2, Int.mul_ediv_cancel_left _ hk]

/-- Sum identity combining the outer $y_1(0)$-exponent at step $\ell + 1$ with the $s = \ell$
inhomogeneous $y_1(0)$-exponent in `coeffSolY2Aux` to yield $r (1 + k)^\ell$. -/
theorem coeffSolY2_y1_exp_add_aux {k : ℤ} (hk : k ≠ 0) (q r : ℤ) (ℓ : ℕ) :
    (q * ((1 + k) ^ (ℓ + 1) - 1)) / k +
        (coeffExpU k q r * (1 + k) ^ ℓ + q) / k =
      r * (1 + k) ^ ℓ := by
  have hdvd1 : k ∣ q * ((1 + k) ^ (ℓ + 1) - 1) :=
    dvd_mul_of_dvd_right (dvd_one_add_pow_sub_one k (ℓ + 1)) q
  have hdvd2 : k ∣ coeffExpU k q r * (1 + k) ^ ℓ + q :=
    dvd_coeffSolY2Aux_y1_exp k q r ℓ
  rw [← ediv_add_ediv_of_dvd hk hdvd1 hdvd2, coeffExpU_apply]
  have hnum :
      q * ((1 + k) ^ (ℓ + 1) - 1) + ((k * r - (1 + k) * q) * (1 + k) ^ ℓ + q) =
        k * (r * (1 + k) ^ ℓ) := by
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ hk]

/-! ### Closed-Form Solution of the General Auxiliary Coefficient System -/

private lemma zpow_add_of_nonneg (z : ℂ) {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    z ^ (m + n) = z ^ m * z ^ n := by
  lift m to ℕ using hm
  lift n to ℕ using hn
  rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]

private lemma pow_two_mul_succ_mul_zpow_neg {β : ℂ} (hβ : β ≠ 0) (ℓ : ℕ) :
    β ^ (2 * (ℓ + 1)) * β ^ (-2 * ((ℓ : ℤ) + 1)) = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ hβ]
  have hexp : ((2 * (ℓ + 1) : ℕ) : ℤ) + -2 * ((ℓ : ℤ) + 1) = 0 := by
    push_cast; ring
  rw [hexp, zpow_zero]

private lemma one_add_pow_sub_one_nonneg {k : ℤ} (hk : 0 < k) (ℓ : ℕ) :
    0 ≤ (1 + k) ^ ℓ - 1 := by
  have hge : 1 ≤ (1 + k) ^ ℓ := one_le_pow₀ (by linarith)
  linarith

private lemma one_add_pow_sub_mul_sub_one_nonneg {k : ℤ} (hk : 0 < k) (ℓ : ℕ) :
    0 ≤ (1 + k) ^ ℓ - k * (ℓ : ℤ) - 1 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    have hstep :
        (1 + k) ^ (n + 1) - k * ↑(n + 1) - 1 =
          ((1 + k) ^ n - k * ↑n - 1) + k * ((1 + k) ^ n - 1) := by
      push_cast; ring
    rw [hstep]
    exact add_nonneg ih (mul_nonneg hk.le (one_add_pow_sub_one_nonneg hk n))

/-- At $\ell = 0$, the closed-form first component `coeffSolY1` evaluates to $y_1(0)$ without
any parameter restrictions. -/
theorem coeffSolY1_zero (α : ℂ) (k : ℤ) (y0 : ℂ × ℂ) :
    coeffSolY1 α k y0 0 = y0.1 := by
  simp

/-- At $\ell = 0$, the auxiliary sum expression `coeffSolY2Aux` evaluates to $y_2(0)$. -/
theorem coeffSolY2Aux_zero (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) :
    coeffSolY2Aux α β γ k q r y0 0 = y0.2 := by
  simp

/-- At $\ell = 0$, the closed-form second component `coeffSolY2` evaluates to $y_2(0)$ without
any parameter restrictions. -/
theorem coeffSolY2_zero (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) :
    coeffSolY2 α β γ k q r y0 0 = y0.2 := by
  simp

/-- At $\ell = 0$, the closed-form trajectory `coeffSol` matches the prescribed initial state
$y_0 = (y_1(0), y_2(0))$. -/
theorem coeffSol_zero (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) :
    coeffSol α β γ k q r y0 0 = y0 := by
  ext <;> simp

/-- For any nonzero integer $k \neq 0$ and nonzero $\alpha \in \mathbb{C}$, `coeffSolY1`
satisfies the first-component recursion $\tilde{y}_1 = \alpha y_1^{1+k}$. -/
theorem coeffSolY1_succ {α : ℂ} {k : ℤ} (hk : k ≠ 0) (hα : α ≠ 0) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY1 α k y0 (ℓ + 1) = α * coeffSolY1 α k y0 ℓ ^ (1 + k) := by
  simp only [coeffSolY1_apply]
  rw [one_add_pow_sub_one_ediv_succ hk ℓ, zpow_add₀ hα, zpow_one, mul_comm (1 + k), zpow_mul,
    pow_succ, zpow_mul, mul_zpow]
  ring

/-- When $k > 0$, all exponents in `coeffSolY1` are nonnegative, so `coeffSolY1` satisfies
$\tilde{y}_1 = \alpha y_1^{1+k}$ for arbitrary complex $\alpha$ and $y_1(0)$ (including $0$). -/
theorem coeffSolY1_succ_of_pos (α : ℂ) {k : ℤ} (hk : 0 < k) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY1 α k y0 (ℓ + 1) = α * coeffSolY1 α k y0 ℓ ^ (1 + k) := by
  simp only [coeffSolY1_apply]
  have hne : k ≠ 0 := hk.ne'
  have hq_nonneg : 0 ≤ ((1 + k) ^ ℓ - 1) / k :=
    Int.ediv_nonneg (one_add_pow_sub_one_nonneg hk ℓ) hk.le
  have hm_nonneg : 0 ≤ (1 + k) * (((1 + k) ^ ℓ - 1) / k) :=
    mul_nonneg (by linarith) hq_nonneg
  rw [one_add_pow_sub_one_ediv_succ hne ℓ, zpow_add_of_nonneg α zero_le_one hm_nonneg, zpow_one,
    mul_comm (1 + k), zpow_mul, pow_succ, zpow_mul, mul_zpow]
  ring

private lemma coeffSolY2Aux_succ (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2Aux α β γ k q r y0 (ℓ + 1) =
      coeffSolY2Aux α β γ k q r y0 ℓ +
        γ * (β ^ (-2 * ((ℓ : ℤ) + 1)) *
          α ^ ((coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) / k ^ 2) *
          y0.1 ^ ((coeffExpU k q r * (1 + k) ^ ℓ + q) / k)) := by
  simp only [coeffSolY2Aux_apply, Finset.sum_range_succ]
  ring

/-- For any nonzero integer $k \neq 0$ and nonzero $\alpha, \beta, y_1(0) \in \mathbb{C}$,
`coeffSolY2` satisfies the second-component recursion
$\tilde{y}_2 = \beta^2 y_2 y_1^q + \gamma y_1^r$. -/
theorem coeffSolY2_succ {α β γ : ℂ} {k q r : ℤ} {y0 : ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hy1 : y0.1 ≠ 0) (ℓ : ℕ) :
    coeffSolY2 α β γ k q r y0 (ℓ + 1) =
      β ^ 2 * coeffSolY2 α β γ k q r y0 ℓ * coeffSolY1 α k y0 ℓ ^ q +
        γ * coeffSolY1 α k y0 ℓ ^ r := by
  rw [coeffSolY2_apply α β γ k q r y0 (ℓ + 1), coeffSolY2Aux_succ, mul_add]
  congr 1
  · rw [coeffSolY2_apply, coeffSolY1_apply,
      mul_one_add_pow_sub_mul_sub_one_ediv_sq_succ hk q ℓ,
      mul_one_add_pow_sub_one_ediv_succ hk q ℓ, zpow_add₀ hα, zpow_add₀ hy1,
      mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (((1 + k) ^ ℓ - 1) / k) q,
      mul_comm ((1 + k) ^ ℓ) q, mul_add 2 ℓ 1, pow_add, mul_one]
    ring
  · have hrearr :
        β ^ (2 * (ℓ + 1)) * α ^ ((q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1)) / k ^ 2) *
            y0.1 ^ ((q * ((1 + k) ^ (ℓ + 1) - 1)) / k) *
            (γ * (β ^ (-2 * ((ℓ : ℤ) + 1)) *
              α ^ ((coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) / k ^ 2) *
              y0.1 ^ ((coeffExpU k q r * (1 + k) ^ ℓ + q) / k))) =
          γ * ((β ^ (2 * (ℓ + 1)) * β ^ (-2 * ((ℓ : ℤ) + 1))) *
            (α ^ ((q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1)) / k ^ 2) *
              α ^ ((coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) / k ^ 2)) *
            (y0.1 ^ ((q * ((1 + k) ^ (ℓ + 1) - 1)) / k) *
              y0.1 ^ ((coeffExpU k q r * (1 + k) ^ ℓ + q) / k))) := by
      ring
    rw [hrearr, coeffSolY1_apply, pow_two_mul_succ_mul_zpow_neg hβ ℓ, ← zpow_add₀ hα,
      ← zpow_add₀ hy1, coeffSolY2_alpha_exp_add_aux hk q r ℓ,
      coeffSolY2_y1_exp_add_aux hk q r ℓ, mul_zpow, ← zpow_mul, ← zpow_mul,
      mul_comm (((1 + k) ^ ℓ - 1) / k) r, mul_comm ((1 + k) ^ ℓ) r]
    ring

/-- Closed-form evolution theorem for the general auxiliary coefficient system: when $k \neq 0$
and $\alpha, \beta, y_1(0) \neq 0$, `coeffSol` evolves according to `coeffStep`. -/
theorem coeffSol_evolvesBy {α β γ : ℂ} {k q r : ℤ} {y0 : ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hy1 : y0.1 ≠ 0) :
    EvolvesBy (fun _ ↦ coeffStep α β γ k q r) (coeffSol α β γ k q r y0) := by
  rw [evolvesBy_iff]
  intro ℓ
  ext
  · simp only [coeffSol_fst, coeffStep_fst]
    exact coeffSolY1_succ hk hα y0 ℓ
  · simp only [coeffSol_snd, coeffStep_snd, coeffSol_fst]
    exact coeffSolY2_succ hk hα hβ hy1 ℓ

/-- Uniqueness of the general auxiliary coefficient trajectory: under $k \neq 0$ and
$\alpha, \beta, y_1(0) \neq 0$, any trajectory starting at $y_0$ and evolving by `coeffStep`
equals `coeffSol` at all discrete times $\ell \in \mathbb{N}$. -/
theorem eq_coeffSol_of_evolvesBy {α β γ : ℂ} {k q r : ℤ} {y0 : ℂ × ℂ} {y : ℕ → ℂ × ℂ}
    (hk : k ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hy1 : y0.1 ≠ 0)
    (hy0 : y 0 = y0) (hy : EvolvesBy (fun _ ↦ coeffStep α β γ k q r) y) (ℓ : ℕ) :
    y ℓ = coeffSol α β γ k q r y0 ℓ :=
  evolvesBy_unique hy (coeffSol_evolvesBy hk hα hβ hy1)
    (hy0.trans (coeffSol_zero α β γ k q r y0).symm) ℓ

/-- Complete characterization of the initial-value problem for `coeffStep` when $k \neq 0$ and
$\alpha, \beta, y_1(0) \neq 0$: a trajectory solves the recursion with initial state $y_0$ if and
only if it agrees pointwise with `coeffSol`. -/
theorem evolvesBy_coeffStep_iff_eq_coeffSol {α β γ : ℂ} {k q r : ℤ} {y0 : ℂ × ℂ}
    {y : ℕ → ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hy1 : y0.1 ≠ 0) :
    y 0 = y0 ∧ EvolvesBy (fun _ ↦ coeffStep α β γ k q r) y ↔
      ∀ ℓ, y ℓ = coeffSol α β γ k q r y0 ℓ := by
  constructor
  · rintro ⟨hy0, hy⟩ ℓ
    exact eq_coeffSol_of_evolvesBy hk hα hβ hy1 hy0 hy ℓ
  · intro h
    refine ⟨(h 0).trans (coeffSol_zero α β γ k q r y0), ?_⟩
    rw [evolvesBy_iff]
    intro ℓ
    have hstep := coeffSol_evolvesBy (γ := γ) (q := q) (r := r) hk hα hβ hy1
    rw [evolvesBy_iff] at hstep
    rw [h (ℓ + 1), h ℓ, hstep ℓ]

/-- Polynomial-exponent evolution theorem: when $k > 0$, $q \ge 0$, $u = kr - (1+k)q \ge 0$, and
$\beta \neq 0$, every exponent of $\alpha$ and $y_1(0)$ in `coeffSol` is nonnegative, so
`coeffSol` evolves by `coeffStep` with no nonzero restriction on $\alpha$ or $y_1(0)$. -/
theorem coeffSol_evolvesBy_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k q r : ℤ}
    (hk : 0 < k) (hq : 0 ≤ q) (hu : 0 ≤ coeffExpU k q r) (hβ : β ≠ 0) (y0 : ℂ × ℂ) :
    EvolvesBy (fun _ ↦ coeffStep α β γ k q r) (coeffSol α β γ k q r y0) := by
  have hne : k ≠ 0 := hk.ne'
  have hk2_nonneg : 0 ≤ k ^ 2 := sq_nonneg k
  rw [evolvesBy_iff]
  intro ℓ
  ext
  · simp only [coeffSol_fst, coeffStep_fst]
    exact coeffSolY1_succ_of_pos α hk y0 ℓ
  · simp only [coeffSol_snd, coeffStep_snd, coeffSol_fst]
    rw [coeffSolY2_apply α β γ k q r y0 (ℓ + 1), coeffSolY2Aux_succ, mul_add]
    have hE_nonneg : 0 ≤ ((1 + k) ^ ℓ - 1) / k :=
      Int.ediv_nonneg (one_add_pow_sub_one_nonneg hk ℓ) hk.le
    have hpow_nonneg : 0 ≤ (1 + k) ^ ℓ := pow_nonneg (by linarith) ℓ
    have hA_nonneg : 0 ≤ (q * ((1 + k) ^ ℓ - k * ↑ℓ - 1)) / k ^ 2 :=
      Int.ediv_nonneg (mul_nonneg hq (one_add_pow_sub_mul_sub_one_nonneg hk ℓ)) hk2_nonneg
    have hA1_nonneg : 0 ≤ (q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1)) / k ^ 2 :=
      Int.ediv_nonneg (mul_nonneg hq (one_add_pow_sub_mul_sub_one_nonneg hk (ℓ + 1))) hk2_nonneg
    have hB_nonneg : 0 ≤ (q * ((1 + k) ^ ℓ - 1)) / k :=
      Int.ediv_nonneg (mul_nonneg hq (one_add_pow_sub_one_nonneg hk ℓ)) hk.le
    have hB1_nonneg : 0 ≤ (q * ((1 + k) ^ (ℓ + 1) - 1)) / k :=
      Int.ediv_nonneg (mul_nonneg hq (one_add_pow_sub_one_nonneg hk (ℓ + 1))) hk.le
    have hC_nonneg : 0 ≤ (coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) / k ^ 2 :=
      Int.ediv_nonneg
        (add_nonneg (mul_nonneg hu (one_add_pow_sub_one_nonneg hk ℓ))
          (mul_nonneg (mul_nonneg hq hk.le) (Nat.cast_nonneg ℓ)))
        hk2_nonneg
    have hG_nonneg : 0 ≤ (coeffExpU k q r * (1 + k) ^ ℓ + q) / k :=
      Int.ediv_nonneg (add_nonneg (mul_nonneg hu hpow_nonneg) hq) hk.le
    congr 1
    · rw [coeffSolY2_apply, coeffSolY1_apply,
        mul_one_add_pow_sub_mul_sub_one_ediv_sq_succ hne q ℓ,
        mul_one_add_pow_sub_one_ediv_succ hne q ℓ,
        zpow_add_of_nonneg α (mul_nonneg hq hE_nonneg) hA_nonneg,
        zpow_add_of_nonneg y0.1 hB_nonneg (mul_nonneg hq hpow_nonneg),
        mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (((1 + k) ^ ℓ - 1) / k) q,
        mul_comm ((1 + k) ^ ℓ) q, mul_add 2 ℓ 1, pow_add, mul_one]
      ring
    · have hrearr :
          β ^ (2 * (ℓ + 1)) * α ^ ((q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1)) / k ^ 2) *
              y0.1 ^ ((q * ((1 + k) ^ (ℓ + 1) - 1)) / k) *
              (γ * (β ^ (-2 * ((ℓ : ℤ) + 1)) *
                α ^ ((coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) / k ^ 2) *
                y0.1 ^ ((coeffExpU k q r * (1 + k) ^ ℓ + q) / k))) =
            γ * ((β ^ (2 * (ℓ + 1)) * β ^ (-2 * ((ℓ : ℤ) + 1))) *
              (α ^ ((q * ((1 + k) ^ (ℓ + 1) - k * ↑(ℓ + 1) - 1)) / k ^ 2) *
                α ^ ((coeffExpU k q r * ((1 + k) ^ ℓ - 1) + q * k * ↑ℓ) / k ^ 2)) *
              (y0.1 ^ ((q * ((1 + k) ^ (ℓ + 1) - 1)) / k) *
                y0.1 ^ ((coeffExpU k q r * (1 + k) ^ ℓ + q) / k))) := by
        ring
      rw [hrearr, coeffSolY1_apply, pow_two_mul_succ_mul_zpow_neg hβ ℓ,
        ← zpow_add_of_nonneg α hA1_nonneg hC_nonneg,
        ← zpow_add_of_nonneg y0.1 hB1_nonneg hG_nonneg,
        coeffSolY2_alpha_exp_add_aux hne q r ℓ, coeffSolY2_y1_exp_add_aux hne q r ℓ,
        mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (((1 + k) ^ ℓ - 1) / k) r,
        mul_comm ((1 + k) ^ ℓ) r]
      ring

/-- Trajectory uniqueness in the positive-$k$ polynomial-exponent regime ($k > 0$, $q \ge 0$,
$u \ge 0$, $\beta \neq 0$), requiring no nonzero assumption on $\alpha$ or $y_1(0)$. -/
theorem eq_coeffSol_of_evolvesBy_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k q r : ℤ}
    (hk : 0 < k) (hq : 0 ≤ q) (hu : 0 ≤ coeffExpU k q r) (hβ : β ≠ 0)
    {y0 : ℂ × ℂ} {y : ℕ → ℂ × ℂ} (hy0 : y 0 = y0)
    (hy : EvolvesBy (fun _ ↦ coeffStep α β γ k q r) y) (ℓ : ℕ) :
    y ℓ = coeffSol α β γ k q r y0 ℓ :=
  evolvesBy_unique hy (coeffSol_evolvesBy_of_pos α γ hk hq hu hβ y0)
    (hy0.trans (coeffSol_zero α β γ k q r y0).symm) ℓ

/-! ### Boundary Regime $k = 0$ and Parameter-Sharpness Counterexamples -/

/-- Closed-form first component $y_1(\ell) = \alpha^\ell y_1(0)$ of the auxiliary coefficient
system in the linear boundary regime $k = 0$. -/
def coeffSolZeroKY1 (α : ℂ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ :=
  α ^ ℓ * y0.1

@[simp]
theorem coeffSolZeroKY1_apply (α : ℂ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolZeroKY1 α y0 ℓ = α ^ ℓ * y0.1 := by rfl

/-- Closed-form second component $y_2(\ell)$ of the auxiliary coefficient system in the boundary
regime $k = 0$ for arbitrary integer exponents $q, r \in \mathbb{Z}$. -/
noncomputable def coeffSolZeroKY2 (α β γ : ℂ) (q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ :=
  β ^ (2 * ℓ) * (α ^ (ℓ * (ℓ - 1) / 2) * y0.1 ^ ℓ) ^ q * y0.2 +
    γ * ∑ s ∈ Finset.range ℓ,
      β ^ (2 * (ℓ - 1 - s)) *
        (α ^ (ℓ * (ℓ - 1) / 2 - (s + 1) * s / 2) * y0.1 ^ (ℓ - 1 - s)) ^ q *
        (α ^ s * y0.1) ^ r

@[simp]
theorem coeffSolZeroKY2_apply (α β γ : ℂ) (q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolZeroKY2 α β γ q r y0 ℓ =
      β ^ (2 * ℓ) * (α ^ (ℓ * (ℓ - 1) / 2) * y0.1 ^ ℓ) ^ q * y0.2 +
        γ * ∑ s ∈ Finset.range ℓ,
          β ^ (2 * (ℓ - 1 - s)) *
            (α ^ (ℓ * (ℓ - 1) / 2 - (s + 1) * s / 2) * y0.1 ^ (ℓ - 1 - s)) ^ q *
            (α ^ s * y0.1) ^ r := by rfl

/-- Closed-form trajectory pair $(y_1(\ell), y_2(\ell))$ of the auxiliary coefficient system at
$k = 0$. -/
noncomputable def coeffSolZeroK (α β γ : ℂ) (q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ × ℂ :=
  (coeffSolZeroKY1 α y0 ℓ, coeffSolZeroKY2 α β γ q r y0 ℓ)

@[simp]
theorem coeffSolZeroK_fst (α β γ : ℂ) (q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    (coeffSolZeroK α β γ q r y0 ℓ).1 = coeffSolZeroKY1 α y0 ℓ := by rfl

@[simp]
theorem coeffSolZeroK_snd (α β γ : ℂ) (q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    (coeffSolZeroK α β γ q r y0 ℓ).2 = coeffSolZeroKY2 α β γ q r y0 ℓ := by rfl

/-- When $q = 0$ at $k = 0$, `coeffSolZeroKY2` simplifies to the linear-exponent convolution
$\beta^{2\ell} y_2(0) + \gamma \sum_{s=0}^{\ell-1} \beta^{2(\ell-1-s)} (\alpha^s y_1(0))^r$. -/
theorem coeffSolZeroKY2_zero_q (α β γ : ℂ) (r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolZeroKY2 α β γ 0 r y0 ℓ =
      β ^ (2 * ℓ) * y0.2 +
        γ * ∑ s ∈ Finset.range ℓ, β ^ (2 * (ℓ - 1 - s)) * (α ^ s * y0.1) ^ r := by
  simp

/-- At $\ell = 0$, the $k = 0$ closed-form trajectory `coeffSolZeroK` equals $y_0$. -/
theorem coeffSolZeroK_zero (α β γ : ℂ) (q r : ℤ) (y0 : ℂ × ℂ) :
    coeffSolZeroK α β γ q r y0 0 = y0 := by
  ext <;> simp

private lemma choose_two_succ (ℓ : ℕ) : (ℓ + 1) * ℓ / 2 = ℓ * (ℓ - 1) / 2 + ℓ := by
  cases ℓ with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by positivity)]

/-- Unconditional evolution theorem for the $k = 0$ boundary regime: for arbitrary complex
parameters $\alpha, \beta, \gamma \in \mathbb{C}$, integer exponents $q, r \in \mathbb{Z}$, and
initial data $y_0 \in \mathbb{C} \times \mathbb{C}$, `coeffSolZeroK` evolves by `coeffStep` at
$k = 0$. -/
theorem coeffSolZeroK_evolvesBy (α β γ : ℂ) (q r : ℤ) (y0 : ℂ × ℂ) :
    EvolvesBy (fun _ ↦ coeffStep α β γ 0 q r) (coeffSolZeroK α β γ q r y0) := by
  rw [evolvesBy_iff]
  intro ℓ
  ext
  · simp only [coeffSolZeroK_fst, coeffStep_fst, coeffSolZeroKY1_apply, add_zero, zpow_one,
      pow_succ]
    ring
  · simp only [coeffSolZeroK_snd, coeffStep_snd, coeffSolZeroK_fst, coeffSolZeroKY1_apply,
      coeffSolZeroKY2_apply, Finset.sum_range_succ, Nat.add_sub_cancel]
    have hhom :
        β ^ (2 * (ℓ + 1)) * (α ^ ((ℓ + 1) * ℓ / 2) * y0.1 ^ (ℓ + 1)) ^ q * y0.2 =
          β ^ 2 * (β ^ (2 * ℓ) * (α ^ (ℓ * (ℓ - 1) / 2) * y0.1 ^ ℓ) ^ q * y0.2) *
            (α ^ ℓ * y0.1) ^ q := by
      have hfac :
          α ^ ((ℓ + 1) * ℓ / 2) * y0.1 ^ (ℓ + 1) =
            (α ^ (ℓ * (ℓ - 1) / 2) * y0.1 ^ ℓ) * (α ^ ℓ * y0.1) := by
        rw [choose_two_succ ℓ, pow_add, pow_succ]
        ring
      rw [hfac, mul_zpow, mul_add 2 ℓ 1, pow_add, mul_one]
      ring
    have hsum :
        (∑ s ∈ Finset.range ℓ,
            β ^ (2 * (ℓ - s)) *
              (α ^ ((ℓ + 1) * ℓ / 2 - (s + 1) * s / 2) * y0.1 ^ (ℓ - s)) ^ q *
              (α ^ s * y0.1) ^ r) =
          ∑ s ∈ Finset.range ℓ,
            β ^ 2 * (α ^ ℓ * y0.1) ^ q *
              (β ^ (2 * (ℓ - 1 - s)) *
                (α ^ (ℓ * (ℓ - 1) / 2 - (s + 1) * s / 2) * y0.1 ^ (ℓ - 1 - s)) ^ q *
                (α ^ s * y0.1) ^ r) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hslt : s < ℓ := Finset.mem_range.mp hs
      have htri_le : (s + 1) * s / 2 ≤ ℓ * (ℓ - 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hslt (by omega))
      have htri_eq :
          (ℓ + 1) * ℓ / 2 - (s + 1) * s / 2 =
            (ℓ * (ℓ - 1) / 2 - (s + 1) * s / 2) + ℓ := by
        have hch := choose_two_succ ℓ
        omega
      have hsub_eq : ℓ - s = (ℓ - 1 - s) + 1 := by omega
      have hfac :
          α ^ ((ℓ + 1) * ℓ / 2 - (s + 1) * s / 2) * y0.1 ^ (ℓ - s) =
            (α ^ (ℓ * (ℓ - 1) / 2 - (s + 1) * s / 2) * y0.1 ^ (ℓ - 1 - s)) *
              (α ^ ℓ * y0.1) := by
        rw [htri_eq, hsub_eq, pow_add, pow_succ]
        ring
      rw [hfac, mul_zpow, hsub_eq, mul_add 2 (ℓ - 1 - s) 1, pow_add, mul_one]
      ring
    rw [hhom, hsum, ← Finset.mul_sum]
    simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, one_zpow]
    ring

/-- Uniqueness of the $k = 0$ trajectory: every trajectory with $y(0) = y_0$ evolving by
`coeffStep α β γ 0 q r` equals `coeffSolZeroK` at all $\ell \in \mathbb{N}$. -/
theorem eq_coeffSolZeroK_of_evolvesBy (α β γ : ℂ) (q r : ℤ) {y0 : ℂ × ℂ} {y : ℕ → ℂ × ℂ}
    (hy0 : y 0 = y0) (hy : EvolvesBy (fun _ ↦ coeffStep α β γ 0 q r) y) (ℓ : ℕ) :
    y ℓ = coeffSolZeroK α β γ q r y0 ℓ :=
  evolvesBy_unique hy (coeffSolZeroK_evolvesBy α β γ q r y0)
    (hy0.trans (coeffSolZeroK_zero α β γ q r y0).symm) ℓ

/-- Sharpness of $k \neq 0$ for `coeffSol`: when $k = 0$, integer division by $k$ collapses to
$0$, so `coeffSol` fails to satisfy `coeffStep` for $\alpha = 2$, $y_1(0) = 1$. -/
theorem coeffSol_not_evolvesBy_of_k_eq_zero :
    ¬ EvolvesBy (fun _ ↦ coeffStep 2 1 0 0 0 1) (coeffSol 2 1 0 0 0 1 (1, 0)) := by
  rw [evolvesBy_iff]
  intro h
  have h0 := congrArg Prod.fst (h 0)
  simp only [coeffSol_fst, coeffStep_fst, coeffSolY1_apply] at h0
  norm_num at h0

/-- Sharpness of $\beta \neq 0$ for `coeffSol`: when $\beta = 0$, the outer factor $\beta^{2\ell}$
annihilates the inhomogeneous sum in `coeffSolY2`, violating `coeffStep` at $\ell = 0$. -/
theorem coeffSol_not_evolvesBy_of_beta_eq_zero :
    ¬ EvolvesBy (fun _ ↦ coeffStep 1 0 1 1 2 4) (coeffSol 1 0 1 1 2 4 (1, 0)) := by
  rw [evolvesBy_iff]
  intro h
  have h0 := congrArg Prod.snd (h 0)
  simp only [coeffSol_snd, coeffStep_snd, coeffSol_fst, coeffSolY2_apply, coeffSolY2Aux_apply,
    coeffSolY1_apply] at h0
  norm_num at h0

/-- Sharpness of $\alpha \neq 0$ for negative $k$: at $k = -2$ and $\alpha = 0$, `coeffSol` yields
$y_1(1) = 0$ and $y_1(2) = 1$, violating $\tilde{y}_1 = \alpha y_1^{1+k}$ at $\ell = 1$. -/
theorem coeffSol_not_evolvesBy_of_alpha_eq_zero_neg_k :
    ¬ EvolvesBy (fun _ ↦ coeffStep 0 1 0 (-2) 0 0) (coeffSol 0 1 0 (-2) 0 0 (1, 0)) := by
  rw [evolvesBy_iff]
  intro h
  have h1 := congrArg Prod.fst (h 1)
  simp only [coeffSol_fst, coeffStep_fst, coeffSolY1_apply] at h1
  norm_num at h1

/-! ### Geometric-Sum Specialization $q = 2k$, $r = 2(1+k)$ and Resonant Companion -/

/-- Under the exponent specialization $q = 2k$ and $r = 2(1 + k)$, the auxiliary exponent
combination $u = kr - (1+k)q$ vanishes identically. -/
theorem coeffExpU_spec (k : ℤ) : coeffExpU k (2 * k) (2 * (1 + k)) = 0 := by
  rw [coeffExpU_apply]
  ring

/-- At $\ell = 0$, `coeffSolY2AuxSpec` evaluates to $y_2(0)$. -/
theorem coeffSolY2AuxSpec_zero (α β γ : ℂ) (y0 : ℂ × ℂ) :
    coeffSolY2AuxSpec α β γ y0 0 = y0.2 := by
  simp

/-- At $\ell = 0$, `coeffSolY2Spec` evaluates to $y_2(0)$. -/
theorem coeffSolY2Spec_zero (α β γ : ℂ) (k : ℤ) (y0 : ℂ × ℂ) :
    coeffSolY2Spec α β γ k y0 0 = y0.2 := by
  simp

/-- At $\ell = 0$, the geometric-sum trajectory `coeffSolSpec` equals the initial state $y_0$. -/
theorem coeffSolSpec_zero (α β γ : ℂ) (k : ℤ) (y0 : ℂ × ℂ) :
    coeffSolSpec α β γ k y0 0 = y0 := by
  ext <;> simp

private lemma spec_summand_eq {α β : ℂ} {k : ℤ} (hk : k ≠ 0) (hβ : β ≠ 0) (y0 : ℂ × ℂ)
    (s : ℕ) :
    β ^ (-2 * ((s : ℤ) + 1)) *
        α ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * ((1 + k) ^ s - 1) +
          2 * k * k * (s : ℤ)) / k ^ 2) *
        y0.1 ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * (1 + k) ^ s + 2 * k) / k) =
      β ^ (-2 : ℤ) * y0.1 ^ 2 * ((α / β) ^ 2) ^ s := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rw [coeffExpU_spec]
  have hexp_a : (0 * ((1 + k) ^ s - 1) + 2 * k * k * (s : ℤ)) / k ^ 2 = ((2 * s : ℕ) : ℤ) := by
    have hmul : 0 * ((1 + k) ^ s - 1) + 2 * k * k * (s : ℤ) = k ^ 2 * ((2 * s : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul, Int.mul_ediv_cancel_left _ hk2]
  have hexp_y : (0 * (1 + k) ^ s + 2 * k) / k = (2 : ℤ) := by
    have hmul : 0 * (1 + k) ^ s + 2 * k = k * 2 := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ hk]
  have hexp_b : -2 * ((s : ℤ) + 1) = (-2 : ℤ) + -((2 * s : ℕ) : ℤ) := by
    push_cast; ring
  have hbeta_s : β ^ (-((2 * s : ℕ) : ℤ)) = (β ^ (2 * s))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hexp_a, hexp_y, hexp_b, zpow_add₀ hβ, hbeta_s, zpow_natCast, zpow_two, ← pow_mul,
    div_pow, div_eq_mul_inv]
  ring

private lemma spec_outer_alpha_exp_eq {k : ℤ} (hk : k ≠ 0) (ℓ : ℕ) :
    (2 * k * ((1 + k) ^ ℓ - k * ↑ℓ - 1)) / k ^ 2 =
      (2 * ((1 + k) ^ ℓ - k * ↑ℓ - 1)) / k := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rcases sq_dvd_one_add_pow_sub_mul_sub_one k ℓ with ⟨m, hm⟩
  have h1 : 2 * k * ((1 + k) ^ ℓ - k * ↑ℓ - 1) = k ^ 2 * (2 * k * m) := by rw [hm]; ring
  have h2 : 2 * ((1 + k) ^ ℓ - k * ↑ℓ - 1) = k * (2 * k * m) := by rw [hm]; ring
  rw [h1, h2, Int.mul_ediv_cancel_left _ hk2, Int.mul_ediv_cancel_left _ hk]

private lemma spec_outer_y1_exp_eq {k : ℤ} (hk : k ≠ 0) (ℓ : ℕ) :
    (2 * k * ((1 + k) ^ ℓ - 1)) / k = 2 * ((1 + k) ^ ℓ - 1) := by
  have h1 : 2 * k * ((1 + k) ^ ℓ - 1) = k * (2 * ((1 + k) ^ ℓ - 1)) := by ring
  rw [h1, Int.mul_ediv_cancel_left _ hk]

/-- When $q = 2k$, $r = 2(1 + k)$, $k \neq 0$, $\beta \neq 0$, and $(\alpha / \beta)^2 \neq 1$,
the finite sum `coeffSolY2Aux` evaluates in closed form to the geometric-series expression
`coeffSolY2AuxSpec`. -/
theorem coeffSolY2Aux_eq_spec {α β : ℂ} (γ : ℂ) {k : ℤ} (hk : k ≠ 0) (hβ : β ≠ 0)
    (hαβ : (α / β) ^ 2 ≠ 1) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2Aux α β γ k (2 * k) (2 * (1 + k)) y0 ℓ = coeffSolY2AuxSpec α β γ y0 ℓ := by
  simp only [coeffSolY2Aux_apply, coeffSolY2AuxSpec_apply]
  have hsum :
      (∑ s ∈ Finset.range ℓ,
          β ^ (-2 * ((s : ℤ) + 1)) *
            α ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * ((1 + k) ^ s - 1) +
              2 * k * k * ↑s) / k ^ 2) *
            y0.1 ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * (1 + k) ^ s + 2 * k) / k)) =
        (β ^ (-2 : ℤ) * y0.1 ^ 2) * ∑ s ∈ Finset.range ℓ, ((α / β) ^ 2) ^ s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ spec_summand_eq hk hβ y0 s
  rw [hsum, geom_sum_eq hαβ ℓ, ← pow_mul]
  ring

/-- When $q = 2k$, $r = 2(1 + k)$, $k \neq 0$, $\beta \neq 0$, and $(\alpha / \beta)^2 \neq 1$,
the second component `coeffSolY2` reduces to `coeffSolY2Spec`. -/
theorem coeffSolY2_eq_spec {α β : ℂ} (γ : ℂ) {k : ℤ} (hk : k ≠ 0) (hβ : β ≠ 0)
    (hαβ : (α / β) ^ 2 ≠ 1) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2 α β γ k (2 * k) (2 * (1 + k)) y0 ℓ = coeffSolY2Spec α β γ k y0 ℓ := by
  simp only [coeffSolY2_apply, coeffSolY2Spec_apply]
  rw [spec_outer_alpha_exp_eq hk ℓ, spec_outer_y1_exp_eq hk ℓ,
    coeffSolY2Aux_eq_spec γ hk hβ hαβ y0 ℓ]

/-- When $q = 2k$, $r = 2(1 + k)$, $k \neq 0$, $\beta \neq 0$, and $(\alpha / \beta)^2 \neq 1$,
the general closed-form pair `coeffSol` agrees with `coeffSolSpec` for every $\ell \in \mathbb{N}$
(without requiring $\alpha \neq 0$ or $y_1(0) \neq 0$). -/
theorem coeffSol_eq_spec {α β : ℂ} (γ : ℂ) {k : ℤ} (hk : k ≠ 0) (hβ : β ≠ 0)
    (hαβ : (α / β) ^ 2 ≠ 1) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSol α β γ k (2 * k) (2 * (1 + k)) y0 ℓ = coeffSolSpec α β γ k y0 ℓ := by
  ext
  · simp only [coeffSol_fst, coeffSolSpec_fst]
  · simp only [coeffSol_snd, coeffSolSpec_snd]
    exact coeffSolY2_eq_spec γ hk hβ hαβ y0 ℓ

/-- Evolution theorem for `coeffSolSpec` for arbitrary nonzero integer $k \neq 0$ when
$\alpha, \beta, y_1(0) \neq 0$ and $(\alpha / \beta)^2 \neq 1$. -/
theorem coeffSolSpec_evolvesBy {α β γ : ℂ} {k : ℤ} {y0 : ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hy1 : y0.1 ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1) :
    EvolvesBy (fun _ ↦ coeffStep α β γ k (2 * k) (2 * (1 + k)))
      (coeffSolSpec α β γ k y0) := by
  have heq : coeffSolSpec α β γ k y0 = coeffSol α β γ k (2 * k) (2 * (1 + k)) y0 :=
    funext (fun ℓ ↦ (coeffSol_eq_spec γ hk hβ hαβ y0 ℓ).symm)
  rw [heq]
  exact coeffSol_evolvesBy hk hα hβ hy1

/-- Positive-$k$ evolution theorem for `coeffSolSpec`: when $k > 0$, $\beta \neq 0$, and
$(\alpha / \beta)^2 \neq 1$, `coeffSolSpec` evolves by `coeffStep α β γ k (2 * k) (2 * (1 + k))`
for arbitrary complex $\alpha$ and $y_0$ (including $\alpha = 0$ or $y_1(0) = 0$). -/
theorem coeffSolSpec_evolvesBy_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k : ℤ} (hk : 0 < k)
    (hβ : β ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1) (y0 : ℂ × ℂ) :
    EvolvesBy (fun _ ↦ coeffStep α β γ k (2 * k) (2 * (1 + k)))
      (coeffSolSpec α β γ k y0) := by
  have heq : coeffSolSpec α β γ k y0 = coeffSol α β γ k (2 * k) (2 * (1 + k)) y0 :=
    funext (fun ℓ ↦ (coeffSol_eq_spec γ hk.ne' hβ hαβ y0 ℓ).symm)
  rw [heq]
  exact coeffSol_evolvesBy_of_pos α γ hk (by linarith) (by rw [coeffExpU_spec]) hβ y0

/-- Initial-value uniqueness for `coeffSolSpec` for arbitrary nonzero integer $k \neq 0$ under
$\alpha, \beta, y_1(0) \neq 0$ and $(\alpha / \beta)^2 \neq 1$. -/
theorem eq_coeffSolSpec_of_evolvesBy {α β γ : ℂ} {k : ℤ} {y0 : ℂ × ℂ} {y : ℕ → ℂ × ℂ}
    (hk : k ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hy1 : y0.1 ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1)
    (hy0 : y 0 = y0)
    (hy : EvolvesBy (fun _ ↦ coeffStep α β γ k (2 * k) (2 * (1 + k))) y) (ℓ : ℕ) :
    y ℓ = coeffSolSpec α β γ k y0 ℓ :=
  evolvesBy_unique hy (coeffSolSpec_evolvesBy hk hα hβ hy1 hαβ)
    (hy0.trans (coeffSolSpec_zero α β γ k y0).symm) ℓ

/-- Initial-value uniqueness for `coeffSolSpec` when $k > 0$, $\beta \neq 0$, and
$(\alpha / \beta)^2 \neq 1$, without any nonzero restriction on $\alpha$ or $y_1(0)$. -/
theorem eq_coeffSolSpec_of_evolvesBy_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k : ℤ} (hk : 0 < k)
    (hβ : β ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1) {y0 : ℂ × ℂ} {y : ℕ → ℂ × ℂ}
    (hy0 : y 0 = y0)
    (hy : EvolvesBy (fun _ ↦ coeffStep α β γ k (2 * k) (2 * (1 + k))) y) (ℓ : ℕ) :
    y ℓ = coeffSolSpec α β γ k y0 ℓ :=
  evolvesBy_unique hy (coeffSolSpec_evolvesBy_of_pos α γ hk hβ hαβ y0)
    (hy0.trans (coeffSolSpec_zero α β γ k y0).symm) ℓ

/-- Resonant companion formula in the specialization $q = 2k$, $r = 2(1 + k)$: when $k \neq 0$,
$\beta \neq 0$, and $(\alpha / \beta)^2 = 1$, each summand in `coeffSolY2Aux` is constant and the
finite sum evaluates to $y_2(0) + \gamma \beta^{-2} y_1(0)^2 \ell$. -/
theorem coeffSolY2Aux_spec_resonant {α β : ℂ} (γ : ℂ) {k : ℤ} (hk : k ≠ 0) (hβ : β ≠ 0)
    (hαβ : (α / β) ^ 2 = 1) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2Aux α β γ k (2 * k) (2 * (1 + k)) y0 ℓ =
      y0.2 + γ * β ^ (-2 : ℤ) * y0.1 ^ 2 * (ℓ : ℂ) := by
  simp only [coeffSolY2Aux_apply]
  have hsum :
      (∑ s ∈ Finset.range ℓ,
          β ^ (-2 * ((s : ℤ) + 1)) *
            α ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * ((1 + k) ^ s - 1) +
              2 * k * k * ↑s) / k ^ 2) *
            y0.1 ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * (1 + k) ^ s + 2 * k) / k)) =
        (β ^ (-2 : ℤ) * y0.1 ^ 2) * (ℓ : ℂ) := by
    calc
      (∑ s ∈ Finset.range ℓ,
          β ^ (-2 * ((s : ℤ) + 1)) *
            α ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * ((1 + k) ^ s - 1) +
              2 * k * k * ↑s) / k ^ 2) *
            y0.1 ^ ((coeffExpU k (2 * k) (2 * (1 + k)) * (1 + k) ^ s + 2 * k) / k)) =
          ∑ s ∈ Finset.range ℓ, β ^ (-2 : ℤ) * y0.1 ^ 2 * ((α / β) ^ 2) ^ s :=
        Finset.sum_congr rfl fun s _ ↦ spec_summand_eq hk hβ y0 s
      _ = ∑ _s ∈ Finset.range ℓ, (β ^ (-2 : ℤ) * y0.1 ^ 2) := by
        simp [hαβ]
      _ = (β ^ (-2 : ℤ) * y0.1 ^ 2) * (ℓ : ℂ) := by
        simp [mul_comm]
  rw [hsum]
  ring

end Papers.arxiv_1904_02150
