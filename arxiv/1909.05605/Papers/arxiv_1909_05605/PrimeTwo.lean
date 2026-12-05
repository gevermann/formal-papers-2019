module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myunghyun Jung, Donggyun Kim, "Dynamic
   Structures of Monomials on $p$-adic Integers for Small Primes $p$", arXiv:1909.05605,
   https://arxiv.org/abs/1909.05605. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_05605.LiftsTwo

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Minimal Decompositions of Monomials on $\mathbb{Z}_2$ (Even and $1 \bmod 4$ Cases)

This module formalizes in Lean under standard Lean axioms the shared dyadic lifting-the-exponent
and shell-partition infrastructure together with the minimal decompositions of monomial maps
$f(x) = x^m$ ($m \ge 2$) on $\mathbb{Z}_2$ for even exponents and odd exponents $m \equiv 1
\pmod 4$ from Section 3 of Myunghyun Jung and Donggyun Kim, *Dynamic Structures of Monomials on
$p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`):

1. **Dyadic helpers**: $2$-adic divisibility, lifting-the-exponent congruences, odd dyadic shells
   `oddShell l i`, and the shell partition of $\mathbb{Z}_2$ shared with the $m \equiv 3 \pmod 4$
   module `Papers.arxiv_1909_05605.PrimeTwoModThree`.
2. **Even exponents $m \equiv 0 \pmod 2$**: $\mathbb{Z}_2$ decomposes into the fixed-point set
   $\{0, 1\}$ with no minimal components and attracting basins $2\mathbb{Z}_2$ around $0$ and
   $1 + 2\mathbb{Z}_2$ around $1$ (`thm_Z2_even`).
3. **Odd exponents $m \equiv 1 \pmod 4$**: for $t = v_2(m - 1) \ge 2$ and every $l \in \mathbb{N}$,
   the two distinct $1$-cycles $\{1 + 2^{l+2}\}$ and $\{-1 + 2^{l+2}\}$ at level $l + 3$ strongly
   split with constant shift valuation $B_{l+3}(x) = t - 1$, all $2^{t-1}$ lifts of each at level
   $t + l + 2$ have length $1$ and strongly grow (`prop_Z2_mod4_eq_1`), and the resulting balls
   `minCompZ2Mod4Eq1` assemble the minimal decomposition of $\mathbb{Z}_2$ (`thm_Z2_mod4_eq_1`).

## Main declarations

- `Papers.arxiv_1909_05605.signUnit`, `Papers.arxiv_1909_05605.oddShell`,
  `Papers.arxiv_1909_05605.dyadic_lte_odd_sign`,
  `Papers.arxiv_1909_05605.univ_eq_periodic_union_oddShell_union_basin`,
  `Papers.arxiv_1909_05605.isMinimalDecomposition_odd_of_shell_partition`.
- `Papers.arxiv_1909_05605.thm_Z2_even`.
- `Papers.arxiv_1909_05605.prop_Z2_mod4_eq_1`,
  `Papers.arxiv_1909_05605.minCompZ2Mod4Eq1`,
  `Papers.arxiv_1909_05605.thm_Z2_mod4_eq_1`.

## Source correspondence

- Section 3, Theorem 3.2: `thm_Z2_even`.
- Section 3, Proposition 3.3: `prop_Z2_mod4_eq_1`.
- Section 3, Theorem 3.6 (1): `minCompZ2Mod4Eq1`, `thm_Z2_mod4_eq_1`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. Dyadic Valuation, Lifting-the-Exponent, and Shell-Partition Helpers -/

section DyadicHelpers

private lemma two_dvd_iff_toZMod_eq_zero (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  simpa using (PadicInt.toZMod_eq_zero_iff_dvd x).symm

private lemma two_pow_dvd_iff_toZModPow_eq_zero (n : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  simpa using (PadicInt.toZModPow_eq_zero_iff_dvd n x).symm

private lemma toZModPow_two_eq_iff_dvd_sub_two (n : ℕ) {x y : ℤ_[2]} :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (2 : ℤ_[2]) ^ n ∣ y - x := by
  simpa using PadicInt.toZModPow_eq_iff_dvd_sub (p := 2) n

/-- Divisibility by $2^n$ in $\mathbb{Z}_2$ is equivalent to $n \le v_2(x)$. -/
lemma two_pow_dvd_iff_le_enatVal_two (n : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ x ↔ (n : ℕ∞) ≤ PadicInt.enatVal x := by
  simpa using (PadicInt.le_enatVal_iff_pow_dvd x n).symm

/-- The $2$-adic valuation of $2 \in \mathbb{Z}_2$ equals $1$. -/
lemma enatVal_two : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
  simpa using (PadicInt.enatVal_p (p := 2))

private lemma two_pow_dvd_natCast_iff (n a : ℕ) : (2 : ℤ_[2]) ^ n ∣ (a : ℤ_[2]) ↔ 2 ^ n ∣ a := by
  simpa using (PadicInt.pow_p_dvd_natCast_iff (p := 2) (n := n) (a := a))

/-- The integer $2$ does not divide $1$ in $\mathbb{Z}_2$. -/
lemma not_two_dvd_one : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
  rw [two_dvd_iff_toZMod_eq_zero, map_one]
  exact one_ne_zero

/-- Reducing $2 \in \mathbb{Z}_2$ modulo $2^n$ gives $2 \in \mathrm{ZMod}(2^n)$. -/
lemma toZModPow_two (n : ℕ) : PadicInt.toZModPow n (2 : ℤ_[2]) = 2 :=
  map_ofNat (PadicInt.toZModPow (p := 2) n) 2

/-- Divisibility of `divideByPPow 2 l y - q` by $2^n$ lifts to divisibility of $y - 2^l q$ by
$2^{l+n}$. -/
lemma dvd_sub_divideByPPow_two_iff {l n : ℕ} {y q : ℤ_[2]} (hy : (2 : ℤ_[2]) ^ l ∣ y) :
    (2 : ℤ_[2]) ^ n ∣ divideByPPow 2 l y - q ↔
      (2 : ℤ_[2]) ^ (l + n) ∣ y - (2 : ℤ_[2]) ^ l * q := by
  simpa using dvd_sub_divideByPPow_iff (p := 2) (l := l) (m := n) (q := q) (by simpa using hy)

private lemma zmod2_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

/-- Every odd residue class modulo $4$ equals $1$ or $-1$. -/
lemma zmod4_eq_one_or_neg_one_of_cast_ne_zero {u : ZMod (2 ^ 2)}
    (hu : (ZMod.cast u : ZMod 2) ≠ 0) : u = 1 ∨ u = -1 := by
  revert u hu; decide

private lemma zmod4_sq_eq_one_of_cast_ne_zero {u : ZMod (2 ^ 2)}
    (hu : (ZMod.cast u : ZMod 2) ≠ 0) : u ^ 2 = 1 := by
  revert u hu; decide

/-- A $2$-adic integer is congruent to $1$ modulo $2$ iff it is not divisible by $2$. -/
lemma toZMod_eq_one_iff_not_two_dvd (x : ℤ_[2]) :
    PadicInt.toZMod x = 1 ↔ ¬ (2 : ℤ_[2]) ∣ x := by
  rw [two_dvd_iff_toZMod_eq_zero]
  rcases zmod2_eq_zero_or_one (PadicInt.toZMod x) with h | h <;> simp [h]

/-- Every $2$-adic unit $x \in \mathbb{Z}_2$ satisfies $2 \mid x - 1$. -/
lemma two_dvd_sub_one_of_not_two_dvd {x : ℤ_[2]} (hx : ¬ (2 : ℤ_[2]) ∣ x) :
    (2 : ℤ_[2]) ∣ x - 1 := by
  rw [two_dvd_iff_toZMod_eq_zero, map_sub, map_one,
    (toZMod_eq_one_iff_not_two_dvd x).mpr hx, sub_self]

/-- Every $2$-adic integer not divisible by $2$ has valuation $0$. -/
lemma enatVal_eq_zero_of_not_two_dvd {x : ℤ_[2]} (hx : ¬ (2 : ℤ_[2]) ∣ x) :
    PadicInt.enatVal x = 0 := by
  cases hv : PadicInt.enatVal x with
  | top => exact False.elim (hx (((PadicInt.enatVal_eq_top_iff x).mp hv) ▸ dvd_zero _))
  | coe n =>
    rcases n with _ | n
    · rfl
    · exfalso; apply hx
      rw [← pow_one (2 : ℤ_[2]), two_pow_dvd_iff_le_enatVal_two, hv]
      exact Nat.cast_le.mpr (Nat.succ_pos n)

/-- Every even power of a $2$-adic unit is congruent to $1$ modulo $4$. -/
lemma toZModPow_two_even_pow_of_not_two_dvd {x : ℤ_[2]} (hx : ¬ (2 : ℤ_[2]) ∣ x)
    {e : ℕ} (he : 2 ∣ e) :
    PadicInt.toZModPow 2 (x ^ e) = 1 := by
  rcases he with ⟨q, rfl⟩
  have hcast : (ZMod.cast (PadicInt.toZModPow 2 x) : ZMod 2) ≠ 0 := by
    rw [PadicInt.cast_toZModPow_eq_toZMod (by decide : (2 : ℕ) ≠ 0)]
    exact mt (two_dvd_iff_toZMod_eq_zero x).mpr hx
  rw [pow_mul, map_pow, map_pow, zmod4_sq_eq_one_of_cast_ne_zero hcast, one_pow]

/-- For every $n \in \mathbb{N}$, $2^{n+1}$ does not divide $2^n$ in $\mathbb{Z}_2$. -/
lemma not_two_pow_succ_dvd_two_pow_two (n : ℕ) :
    ¬ (2 : ℤ_[2]) ^ (n + 1) ∣ (2 : ℤ_[2]) ^ n := by
  intro hdvd
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal ((2 : ℤ_[2]) ^ n) :=
    (two_pow_dvd_iff_le_enatVal_two (n + 1) _).mp hdvd
  rw [PadicInt.enatVal_pow, enatVal_two, mul_one] at hle
  exact Nat.not_succ_le_self n (Nat.cast_le.mp hle)

/-- If $2^{n+1} \mid s - 2^n$ in $\mathbb{Z}_2$, then $v_2(s) = n$. -/
lemma enatVal_eq_of_dvd_sub_two_pow {s : ℤ_[2]} {n : ℕ}
    (h : (2 : ℤ_[2]) ^ (n + 1) ∣ s - (2 : ℤ_[2]) ^ n) :
    PadicInt.enatVal s = (n : ℕ∞) := by
  rcases h with ⟨q, hq⟩
  have hs : s = (2 : ℤ_[2]) ^ n * (1 + 2 * q) := by
    rw [eq_add_of_sub_eq' hq, pow_succ]; ring
  have hodd : ¬ (2 : ℤ_[2]) ∣ 1 + 2 * q := by
    rw [two_dvd_iff_toZMod_eq_zero, map_add, map_one, map_mul,
      (two_dvd_iff_toZMod_eq_zero 2).mp dvd_rfl, zero_mul, add_zero]
    exact one_ne_zero
  rw [hs, PadicInt.enatVal_mul, PadicInt.enatVal_pow, enatVal_two, mul_one,
    enatVal_eq_zero_of_not_two_dvd hodd, add_zero]

/-- Multiplying a congruence $u \equiv 2^n \pmod{2^{n+1}}$ by a $2$-adic unit preserves it. -/
lemma dvd_mul_odd_sub_two_pow {u x : ℤ_[2]} {n : ℕ}
    (hu : (2 : ℤ_[2]) ^ (n + 1) ∣ u - (2 : ℤ_[2]) ^ n) (hx : ¬ (2 : ℤ_[2]) ∣ x) :
    (2 : ℤ_[2]) ^ (n + 1) ∣ u * x - (2 : ℤ_[2]) ^ n := by
  have hx1 : (2 : ℤ_[2]) ^ (n + 1) ∣ (2 : ℤ_[2]) ^ n * (x - 1) := by
    rw [pow_succ]; exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ n) (two_dvd_sub_one_of_not_two_dvd hx)
  rw [show u * x - (2 : ℤ_[2]) ^ n = (u - (2 : ℤ_[2]) ^ n) * x + (2 : ℤ_[2]) ^ n * (x - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu x) hx1

private lemma dyadic_sq_congr {r : ℕ} (hr : 2 ≤ r) (w : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (r + 2) ∣
      (1 + (2 : ℤ_[2]) ^ r * w) ^ 2 - (1 + (2 : ℤ_[2]) ^ (r + 1) * w) := by
  have heq : (1 + (2 : ℤ_[2]) ^ r * w) ^ 2 - (1 + (2 : ℤ_[2]) ^ (r + 1) * w) =
      (2 : ℤ_[2]) ^ (2 * r) * w ^ 2 := by
    rw [pow_succ, show 2 * r = r * 2 by omega, pow_mul]; ring
  rw [heq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) (by omega : r + 2 ≤ 2 * r)) (w ^ 2)

private lemma dyadic_pow_two_pow_congr {r : ℕ} (hr : 2 ≤ r) (w : ℤ_[2]) (t : ℕ) :
    (2 : ℤ_[2]) ^ (r + t + 1) ∣
      (1 + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t) - (1 + (2 : ℤ_[2]) ^ (r + t) * w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨u, hu⟩
    let B : ℤ_[2] := 1 + (2 : ℤ_[2]) ^ (r + t) * w
    have hA : (1 + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t) = B + (2 : ℤ_[2]) ^ (r + t + 1) * u :=
      eq_add_of_sub_eq' hu
    have hsq_diff : (2 : ℤ_[2]) ^ (r + t + 2) ∣
        ((1 + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t)) ^ 2 - B ^ 2 := by
      rw [hA]
      have hlin : (B + (2 : ℤ_[2]) ^ (r + t + 1) * u) ^ 2 - B ^ 2 =
          (2 : ℤ_[2]) ^ (r + t + 2) * (B * u) +
            (2 : ℤ_[2]) ^ (2 * (r + t + 1)) * u ^ 2 := by
        rw [show r + t + 2 = (r + t + 1) + 1 by omega,
          show 2 * (r + t + 1) = (r + t + 1) * 2 by omega, pow_succ, pow_mul]
        ring
      rw [hlin]
      exact dvd_add ⟨B * u, rfl⟩
        (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) (by omega)) (u ^ 2))
    have hB_step : (2 : ℤ_[2]) ^ (r + t + 2) ∣ B ^ 2 - (1 + (2 : ℤ_[2]) ^ (r + t + 1) * w) :=
      dyadic_sq_congr (by omega : 2 ≤ r + t) w
    have hpow : (1 + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ (t + 1)) =
        ((1 + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, show r + (t + 1) + 1 = r + t + 2 by omega,
      show r + (t + 1) = r + t + 1 by omega]
    convert dvd_add hsq_diff hB_step using 1
    ring

private lemma dvd_pow_sub_pow_of_dvd_sub {R : Type*} [CommRing R] {d a b : R}
    (h : d ∣ a - b) (k : ℕ) : d ∣ a ^ k - b ^ k := by
  rw [← Ideal.mem_span_singleton] at h ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    have hlin : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [hlin]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a ih) (Ideal.mul_mem_right (b ^ k) _ h)

private lemma dyadic_lte_congr {r : ℕ} (hr : 2 ≤ r) (w : ℤ_[2]) (t k : ℕ) :
    (2 : ℤ_[2]) ^ (r + t + 1) ∣
      (1 + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t * k) -
        (1 + (k : ℤ_[2]) * ((2 : ℤ_[2]) ^ (r + t) * w)) := by
  have h1 : (2 : ℤ_[2]) ^ (r + t + 1) ∣
      ((1 + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t)) ^ k - (1 + (2 : ℤ_[2]) ^ (r + t) * w) ^ k :=
    dvd_pow_sub_pow_of_dvd_sub (dyadic_pow_two_pow_congr hr w t) k
  have h2_span := Ideal.mem_span_singleton.mp
    (Ideal.one_add_mul_pow_sub_mem_span_sq ((2 : ℤ_[2]) ^ (r + t)) w k)
  rw [← pow_mul] at h2_span
  have h2 : (2 : ℤ_[2]) ^ (r + t + 1) ∣
      (1 + (2 : ℤ_[2]) ^ (r + t) * w) ^ k -
        (1 + (k : ℤ_[2]) * ((2 : ℤ_[2]) ^ (r + t) * w)) :=
    (pow_dvd_pow (2 : ℤ_[2]) (by omega : r + t + 1 ≤ (r + t) * 2)).trans h2_span
  rw [pow_mul]
  convert dvd_add h1 h2 using 1
  ring

/-- Dyadic lifting-the-exponent congruence: for $\varepsilon \in \{1, -1\}$, $r \ge 2$, $t \ge 1$,
odd $k$, and odd $w \in \mathbb{Z}_2$, we have
$(\varepsilon + 2^r w)^{2^t k} - 1 \equiv 2^{r+t} \pmod{2^{r+t+1}}$. -/
lemma dyadic_lte_odd_sign {ε w : ℤ_[2]} {r t k : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : k % 2 = 1)
    (hw : ¬ (2 : ℤ_[2]) ∣ w) :
    (2 : ℤ_[2]) ^ (r + t + 1) ∣
      ((ε + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t * k) - 1) - (2 : ℤ_[2]) ^ (r + t) := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_not_dvd : ¬ (2 : ℤ_[2]) ∣ ε := by
    rcases hε with rfl | rfl
    · exact not_two_dvd_one
    · rw [dvd_neg]; exact not_two_dvd_one
  have hεw_odd : ¬ (2 : ℤ_[2]) ∣ ε * w := fun hdvd ↦ by
    have h0 := (two_dvd_iff_toZMod_eq_zero _).mp hdvd
    rw [map_mul, (toZMod_eq_one_iff_not_two_dvd ε).mpr hε_not_dvd,
      (toZMod_eq_one_iff_not_two_dvd w).mpr hw, mul_one] at h0
    exact one_ne_zero h0
  have heven : 2 ∣ 2 ^ t * k :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : t ≠ 0)) k
  have hε_pow : ε ^ (2 ^ t * k) = 1 := by
    rcases heven with ⟨q, hq⟩
    rw [hq, pow_mul, hε_sq, one_pow]
  have hfactor : ε + (2 : ℤ_[2]) ^ r * w = ε * (1 + (2 : ℤ_[2]) ^ r * (ε * w)) := by
    calc ε + (2 : ℤ_[2]) ^ r * w
      _ = ε + ε ^ 2 * ((2 : ℤ_[2]) ^ r * w) := by rw [hε_sq, one_mul]
      _ = ε * (1 + (2 : ℤ_[2]) ^ r * (ε * w)) := by ring
  have hpow_eq : (ε + (2 : ℤ_[2]) ^ r * w) ^ (2 ^ t * k) =
      (1 + (2 : ℤ_[2]) ^ r * (ε * w)) ^ (2 ^ t * k) := by
    rw [hfactor, mul_pow, hε_pow, one_mul]
  rw [hpow_eq]
  have hlte := dyadic_lte_congr hr (ε * w) t k
  have hkw_odd : ¬ (2 : ℤ_[2]) ∣ (k : ℤ_[2]) * (ε * w) := fun hdvd ↦ by
    have h0 := (two_dvd_iff_toZMod_eq_zero _).mp hdvd
    have hk_mod : PadicInt.toZMod (k : ℤ_[2]) = 1 := by
      apply (toZMod_eq_one_iff_not_two_dvd _).mpr
      rw [← pow_one (2 : ℤ_[2]), two_pow_dvd_natCast_iff, pow_one]
      omega
    rw [map_mul, hk_mod, (toZMod_eq_one_iff_not_two_dvd _).mpr hεw_odd, mul_one] at h0
    exact one_ne_zero h0
  have hkw_sub : (2 : ℤ_[2]) ^ (r + t + 1) ∣
      (k : ℤ_[2]) * ((2 : ℤ_[2]) ^ (r + t) * (ε * w)) - (2 : ℤ_[2]) ^ (r + t) := by
    have hlin : (k : ℤ_[2]) * ((2 : ℤ_[2]) ^ (r + t) * (ε * w)) - (2 : ℤ_[2]) ^ (r + t) =
        (2 : ℤ_[2]) ^ (r + t) * ((k : ℤ_[2]) * (ε * w) - 1) := by ring
    rw [hlin, pow_succ]
    exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ (r + t)) (two_dvd_sub_one_of_not_two_dvd hkw_odd)
  convert dvd_add hlte hkw_sub using 1
  ring

/-- Every nonzero natural number factors as $2^{v_2(n)} k$ with $k$ odd. -/
lemma exists_pow_two_mul_odd_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ k : ℕ, n = 2 ^ padicValNat 2 n * k ∧ k % 2 = 1 := by
  let t := padicValNat 2 n
  have hv : PadicInt.enatVal (n : ℤ_[2]) = (t : ℕ∞) :=
    PadicInt.enatVal_natCast_eq_padicValNat hn
  have hdvd : 2 ^ t ∣ n := by
    rw [← two_pow_dvd_natCast_iff, two_pow_dvd_iff_le_enatVal_two, hv]
  have hnot_succ : ¬ 2 ^ (t + 1) ∣ n := by
    rw [← two_pow_dvd_natCast_iff, two_pow_dvd_iff_le_enatVal_two, hv]
    exact mod_cast Nat.not_succ_le_self t
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  by_contra hmod
  have h2k : 2 ∣ k := by omega
  rcases h2k with ⟨q, rfl⟩
  apply hnot_succ
  exact ⟨q, by rw [hk, pow_succ]; ring⟩

/-- A nonzero natural number divisible by $4$ has $2$-adic valuation at least $2$. -/
lemma two_le_padicValNat_of_four_dvd {n : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) :
    2 ≤ padicValNat 2 n := by
  have hv : PadicInt.enatVal (n : ℤ_[2]) = (padicValNat 2 n : ℕ∞) :=
    PadicInt.enatVal_natCast_eq_padicValNat hn
  have hle : ((2 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (n : ℤ_[2]) := by
    rw [← two_pow_dvd_iff_le_enatVal_two, two_pow_dvd_natCast_iff]
    exact h4
  rw [hv] at hle
  exact Nat.cast_le.mp hle

/-- For every $m \ge 2$, the attracting basin of $\{0\}$ under $x \mapsto x^m$ on $\mathbb{Z}_2$ is
exactly $2\mathbb{Z}_2$. -/
lemma attractingBasin_zero_monomialMap_two {m : ℕ} (hm : 2 ≤ m) :
    attractingBasin (monomialMap 2 m) {0} = padicBall 2 0 1 := by
  refine Subset.antisymm (fun x hx ↦ ?_) (prop_pZp_attracting_basin 2 hm).2.2.2
  by_contra hxnot
  have hnot_dvd : ¬ (2 : ℤ_[2]) ∣ x := by
    simpa [mem_padicBall_iff] using hxnot
  have hunit : IsUnit x := by
    by_contra hnu
    exact hnot_dvd (PadicInt.not_isUnit_iff_dvd.mp hnu)
  have hnorm1 : ‖x‖ = 1 := PadicInt.isUnit_iff.mp hunit
  have htend : Tendsto (fun n : ℕ ↦ ‖(monomialMap 2 m)^[n] x - 0‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (mem_attractingBasin_singleton_iff.mp hx)
  have hconst : (fun n : ℕ ↦ ‖(monomialMap 2 m)^[n] x - 0‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    rw [sub_zero, monomialMap_iterate, norm_pow, hnorm1, one_pow]
  rw [hconst] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Projecting a level-$L_2$ lift of a level-$l$ cycle to an intermediate level $L_1$ factors the
lift through $L_1$. -/
lemma isLiftAtLevel_proj_two {f : ℤ_[2][X]} {l L₁ L₂ k' : ℕ}
    {σ : Finset (ZMod (2 ^ l))} {τ : Finset (ZMod (2 ^ L₂))}
    (hl1 : l ≤ L₁) (hL1 : 1 ≤ L₁) (h12 : L₁ ≤ L₂) (hτ : IsLiftAtLevel f l L₂ σ k' τ) :
    ∃ k'' : ℕ, k'' ∣ k' ∧
      IsLiftAtLevel f l L₁ σ k''
        (τ.image (ZMod.castHom (pow_dvd_pow 2 h12) (ZMod (2 ^ L₁)))) ∧
      IsLiftAtLevel f L₁ L₂
        (τ.image (ZMod.castHom (pow_dvd_pow 2 h12) (ZMod (2 ^ L₁)))) k' τ := by
  rcases hτ with ⟨hle, hcyc, him⟩
  let π := ZMod.castHom (pow_dvd_pow 2 h12) (ZMod (2 ^ L₁))
  let τ' : Finset (ZMod (2 ^ L₁)) := τ.image π
  rcases hcyc.nonempty with ⟨y, hyτ⟩
  rcases hcyc.forall_mem y hyτ with ⟨hyk', -, hτ_eq⟩
  have hper : Function.IsPeriodicPt (evalModPow f L₁) k' (π y) := by
    change (evalModPow f L₁)^[k'] (π y) = π y
    rw [← castHom_evalModPow_iterate f h12 k' y, hyk']
  let k'' : ℕ := Function.minimalPeriod (evalModPow f L₁) (π y)
  have hk''_pos : 1 ≤ k'' := hper.minimalPeriod_pos hcyc.one_le_length
  have hk''_dvd : k'' ∣ k' := hper.minimalPeriod_dvd
  have hk''_le : k'' ≤ k' := Nat.le_of_dvd hcyc.one_le_length hk''_dvd
  have hτ'_eq : τ' = (Finset.range k'').image (fun j ↦ (evalModPow f L₁)^[j] (π y)) := by
    refine Finset.Subset.antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · rcases Finset.mem_image.mp ha with ⟨z, hzτ, rfl⟩
      rcases Finset.mem_image.mp (hτ_eq ▸ hzτ) with ⟨j, _, rfl⟩
      rw [castHom_evalModPow_iterate f h12 j y]
      have hmin_per : Function.IsPeriodicPt (evalModPow f L₁) k'' (π y) :=
        Function.iterate_minimalPeriod
      rw [← hmin_per.iterate_mod_apply j]
      exact Finset.mem_image.mpr ⟨j % k'', Finset.mem_range.mpr (Nat.mod_lt j hk''_pos), rfl⟩
    · rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine Finset.mem_image.mpr ⟨(evalModPow f L₂)^[j] y, ?_,
        castHom_evalModPow_iterate f h12 j y⟩
      rw [hτ_eq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le hj hk''_le), rfl⟩
  have hcyc' : IsCycleAtLevel f L₁ k'' τ' := by
    rw [hτ'_eq]
    exact isCycleAtLevel_of_minimalPeriod hL1 hk''_pos rfl
  have him' : τ'.image (ZMod.castHom (pow_dvd_pow 2 hl1) (ZMod (2 ^ l))) = σ := by
    rw [← him, Finset.image_image]
    refine Finset.image_congr fun z _ ↦ ?_
    rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) L₂) z with ⟨x, rfl⟩
    dsimp only [Function.comp_apply, π]
    rw [ZMod.castHom_apply, ZMod.castHom_apply, PadicInt.cast_toZModPow L₁ L₂ h12,
      ZMod.castHom_apply, PadicInt.cast_toZModPow l L₁ hl1, PadicInt.cast_toZModPow l L₂ hle]
  exact ⟨k'', hk''_dvd, ⟨hl1, hcyc', him'⟩, ⟨h12, hcyc, rfl⟩⟩

/-- Transport of `lifts_of_stronglySplitsAtLevel` across an arithmetic target level equality
$L = l + s$. -/
lemma lifts_stronglySplits_at_target {f : ℤ_[2][X]} {l L k s : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hl : 2 ≤ l) (hss : StronglySplitsAtLevel f l k σ)
    (hs : 1 ≤ s) (hL : L = l + s)
    (hval : ∀ x ∈ cycleCylinder l σ, cycleValB f l k x = (s : ℕ∞)) :
    ∃ Lset : Finset (Finset (ZMod (2 ^ L))),
      Lset.card = 2 ^ s ∧
      (Lset : Set (Finset (ZMod (2 ^ L)))).PairwiseDisjoint id ∧
      (Lset : Set (Finset (ZMod (2 ^ L)))).PairwiseDisjoint (cycleCylinder L) ∧
      cycleCylinder l σ = ⋃ τ ∈ Lset, cycleCylinder L τ ∧
      (∀ k' τ, IsLiftAtLevel f l L σ k' τ ↔ k' = k ∧ τ ∈ Lset) ∧
      (∀ τ ∈ Lset, IsLiftAtLevel f l L σ k τ ∧
        StronglyGrowsAtLevel f L k τ ∧
        Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder L τ)) := by
  subst hL
  exact (lifts_of_stronglySplitsAtLevel hl hss hs hval).2

private lemma cycleCylinder_singleton_toZModPow (L : ℕ) (c : ℤ_[2]) :
    cycleCylinder L {PadicInt.toZModPow L c} = padicBall 2 c L := by
  ext x
  rw [mem_cycleCylinder_iff, Finset.mem_singleton, mem_padicBall_iff_toZModPow]

/-- The cylinder of a pair of reductions modulo $2^L$ is the union of the two level-$L$ balls. -/
lemma cycleCylinder_pair_toZModPow (L : ℕ) (c₁ c₂ : ℤ_[2]) :
    cycleCylinder L {PadicInt.toZModPow L c₁, PadicInt.toZModPow L c₂} =
      padicBall 2 c₁ L ∪ padicBall 2 c₂ L := by
  ext x
  simp only [mem_cycleCylinder_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
    mem_padicBall_iff_toZModPow]

/-- The two shell residues $1 + 2^{l+2}$ and $-1 + 2^{l+2}$ are distinct modulo $2^{l+3}$. -/
lemma shellResidues_ne (l : ℕ) :
    (1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3))) ≠ (-1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3))) := by
  intro heq
  have hsub : ((1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3))) - (-1 + 2 ^ (l + 2))) = 0 :=
    sub_eq_zero.mpr heq
  have htwo : ((2 : ℕ) : ZMod (2 ^ (l + 3))) = 0 := by
    convert hsub using 1
    ring
  have hdvd : 2 ^ (l + 3) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 ^ (l + 3))).mp htwo
  have hle : 2 ^ (l + 3) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < 2 ^ (l + 3) := by
    calc 2 < 2 ^ 3 := by decide
      _ ≤ 2 ^ (l + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Sign unit $(-1)^i \in \{1, -1\} \subset \mathbb{Z}_2$ indexing the two odd dyadic shells. -/
noncomputable def signUnit (i : Fin 2) : ℤ_[2] :=
  if i = 0 then 1 else -1

/-- Unfolding lemma for `signUnit`. -/
lemma signUnit_def (i : Fin 2) : signUnit i = if i = 0 then 1 else -1 := rfl

@[simp, grind =]
lemma signUnit_zero : signUnit 0 = 1 := rfl

@[simp, grind =]
lemma signUnit_one : signUnit 1 = -1 := rfl

/-- Every `signUnit i` equals $1$ or $-1$. -/
lemma signUnit_eq_one_or_neg_one (i : Fin 2) :
    signUnit i = 1 ∨ signUnit i = -1 := by
  rw [signUnit_def]; split_ifs <;> simp

/-- Odd dyadic shell $(-1)^i + 2^{l+2} + 2^{l+3}\mathbb{Z}_2 \subseteq \mathbb{Z}_2$. -/
noncomputable def oddShell (l : ℕ) (i : Fin 2) : Set ℤ_[2] :=
  padicBall 2 (signUnit i + (2 : ℤ_[2]) ^ (l + 2)) (l + 3)

/-- Unfolding lemma for `oddShell`. -/
lemma oddShell_def (l : ℕ) (i : Fin 2) :
    oddShell l i = padicBall 2 (signUnit i + (2 : ℤ_[2]) ^ (l + 2)) (l + 3) := rfl

/-- Characterization of `oddShell l i` as a level-$(l + 3)$ singleton cycle cylinder. -/
lemma oddShell_eq_cycleCylinder (l : ℕ) (i : Fin 2) :
    oddShell l i =
      cycleCylinder (l + 3)
        {if i = 0 then (1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3))) else -1 + 2 ^ (l + 2)} := by
  rw [oddShell_def, ← cycleCylinder_singleton_toZModPow]
  congr 2
  rw [signUnit_def]
  split_ifs <;> simp [toZModPow_two]

private lemma mem_oddShell_iff_enatVal {l : ℕ} {i : Fin 2} {x : ℤ_[2]} :
    x ∈ oddShell l i ↔ PadicInt.enatVal (x - signUnit i) = ((l + 2 : ℕ) : ℕ∞) := by
  rw [oddShell_def, mem_padicBall_iff]
  constructor
  · intro hdvd
    have hsub : (2 : ℤ_[2]) ^ (l + 3) ∣ (x - signUnit i) - (2 : ℤ_[2]) ^ (l + 2) := by
      convert hdvd using 1; ring
    exact enatVal_eq_of_dvd_sub_two_pow hsub
  · intro hv
    have hdvd_l2 : (2 : ℤ_[2]) ^ (l + 2) ∣ x - signUnit i := by
      rw [two_pow_dvd_iff_le_enatVal_two, hv]
    let u := divideByPPow 2 (l + 2) (x - signUnit i)
    have hmul : (2 : ℤ_[2]) ^ (l + 2) * u = x - signUnit i := pow_mul_divideByPPow hdvd_l2
    have hval_u : PadicInt.enatVal u = 0 := by
      have heq := enatVal_divideByPPow hdvd_l2
      rw [hv] at heq
      change ((l + 2 : ℕ) : ℕ∞) = ((l + 2 : ℕ) : ℕ∞) + PadicInt.enatVal u at heq
      cases hvu : PadicInt.enatVal u with
      | top => rw [hvu, add_top] at heq; exact False.elim (ENat.natCast_ne_top _ heq)
      | coe n =>
        rw [hvu, ← Nat.cast_add] at heq
        have hn : n = 0 := by have := Nat.cast_injective heq; omega
        simp [hn]
    have hu_odd : ¬ (2 : ℤ_[2]) ∣ u := fun h2u ↦ by
      have hle : (1 : ℕ∞) ≤ PadicInt.enatVal u := by
        rw [← pow_one (2 : ℤ_[2])] at h2u
        exact (two_pow_dvd_iff_le_enatVal_two 1 u).mp h2u
      rw [hval_u] at hle
      exact absurd (Nat.cast_le.mp hle) (by decide)
    rcases two_dvd_sub_one_of_not_two_dvd hu_odd with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    calc x - (signUnit i + (2 : ℤ_[2]) ^ (l + 2))
      _ = (x - signUnit i) - (2 : ℤ_[2]) ^ (l + 2) := by ring
      _ = (2 : ℤ_[2]) ^ (l + 2) * (u - 1) := by rw [← hmul]; ring
      _ = (2 : ℤ_[2]) ^ (l + 3) * z := by rw [hz, pow_succ]; ring

/-- Every element of `oddShell l i` is not divisible by $2$ in $\mathbb{Z}_2$. -/
lemma not_two_dvd_of_mem_oddShell {l : ℕ} {i : Fin 2} {x : ℤ_[2]} (hx : x ∈ oddShell l i) :
    ¬ (2 : ℤ_[2]) ∣ x := by
  intro h2x
  rw [mem_oddShell_iff_enatVal] at hx
  have h2sub : (2 : ℤ_[2]) ∣ x - signUnit i := by
    have hpow : (2 : ℤ_[2]) ^ (l + 2) ∣ x - signUnit i := by
      rw [two_pow_dvd_iff_le_enatVal_two, hx]
    exact (dvd_pow_self (2 : ℤ_[2]) (by omega)).trans hpow
  have h2sign : (2 : ℤ_[2]) ∣ signUnit i := by
    convert dvd_sub h2x h2sub using 1; ring
  rcases signUnit_eq_one_or_neg_one i with hs | hs <;> rw [hs] at h2sign
  · exact not_two_dvd_one h2sign
  · rw [dvd_neg] at h2sign; exact not_two_dvd_one h2sign

/-- The odd dyadic shells `oddShell l i` ($(l, i) \in \mathbb{N} \times \mathrm{Fin}(2)$) are
pairwise disjoint. -/
lemma pairwise_disjoint_oddShell :
    Pairwise (fun p q : ℕ × Fin 2 ↦ Disjoint (oddShell p.1 p.2) (oddShell q.1 q.2)) := by
  rintro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_oddShell_iff_enatVal] at hx₁ hx₂
  dsimp only at hx₁ hx₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hl : l₁ + 2 = l₂ + 2 := Nat.cast_injective (hx₁.symm.trans hx₂)
    exact hne (Prod.ext (by omega) rfl)
  · have hdiff : (x - signUnit i₁) - (x - signUnit i₂) =
        if i₁ = 0 then (-2 : ℤ_[2]) else 2 := by
      fin_cases i₁ <;> fin_cases i₂
      · exact False.elim (hi rfl)
      · simp; ring
      · simp; ring
      · exact False.elim (hi rfl)
    have hv_diff : PadicInt.enatVal ((x - signUnit i₁) - (x - signUnit i₂)) = 1 := by
      rw [hdiff]
      split_ifs
      · rw [show (-2 : ℤ_[2]) = -(2 : ℤ_[2]) by ring, PadicInt.enatVal_neg, enatVal_two]
      · exact enatVal_two
    have hge : ((2 : ℕ) : ℕ∞) ≤ PadicInt.enatVal ((x - signUnit i₁) - (x - signUnit i₂)) := by
      refine le_trans ?_ (PadicInt.enatVal_sub_ge_min _ _)
      rw [hx₁, hx₂]
      exact le_min (Nat.cast_le.mpr (Nat.le_add_left 2 l₁))
        (Nat.cast_le.mpr (Nat.le_add_left 2 l₂))
    rw [hv_diff] at hge
    change ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) at hge
    exact absurd (Nat.cast_le.mp hge) (by decide)

/-- Each `oddShell l i` is disjoint from $\{0, 1, -1\}$ and from $2\mathbb{Z}_2 \setminus \{0\}$. -/
lemma oddShell_disjoint_periodic_and_basin (l : ℕ) (i : Fin 2) :
    Disjoint ({0, 1, -1} : Set ℤ_[2]) (oddShell l i) ∧
      Disjoint (oddShell l i) (padicBall 2 0 1 \ {0}) := by
  refine ⟨Set.disjoint_left.mpr fun x hxP hxS ↦ ?_,
    Set.disjoint_left.mpr fun x hxS hxB ↦
      not_two_dvd_of_mem_oddShell hxS (by simpa using hxB.1)⟩
  rcases hxP with rfl | rfl | rfl
  · exact not_two_dvd_of_mem_oddShell hxS (dvd_zero _)
  · rw [mem_oddShell_iff_enatVal] at hxS
    rcases signUnit_eq_one_or_neg_one i with hs | hs <;> rw [hs] at hxS
    · rw [sub_self, PadicInt.enatVal_zero] at hxS
      exact ENat.top_ne_natCast (l + 2) hxS
    · rw [show (1 : ℤ_[2]) - -1 = 2 by ring, enatVal_two] at hxS
      have h1 : 1 = l + 2 := Nat.cast_injective (by simpa using hxS)
      omega
  · rw [mem_oddShell_iff_enatVal] at hxS
    rcases signUnit_eq_one_or_neg_one i with hs | hs <;> rw [hs] at hxS
    · rw [show (-1 : ℤ_[2]) - 1 = -(2 : ℤ_[2]) by ring, PadicInt.enatVal_neg, enatVal_two] at hxS
      have h1 : 1 = l + 2 := Nat.cast_injective (by simpa using hxS)
      omega
    · rw [sub_self, PadicInt.enatVal_zero] at hxS
      exact ENat.top_ne_natCast (l + 2) hxS

/-- Partition of $\mathbb{Z}_2$ into $\{0, 1, -1\}$, the odd shells `oddShell l i`, and the
punctured attracting basin $2\mathbb{Z}_2 \setminus \{0\}$. -/
lemma univ_eq_periodic_union_oddShell_union_basin :
    ({0, 1, -1} : Set ℤ_[2]) ∪ (⋃ p : ℕ × Fin 2, oddShell p.1 p.2) ∪
      (padicBall 2 0 1 \ {0}) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_iUnion, Set.mem_sdiff, mem_padicBall_iff, sub_zero]
  by_cases h2x : (2 : ℤ_[2]) ∣ x
  · by_cases hx0 : x = 0
    · exact Or.inl (Or.inl (Or.inl hx0))
    · exact Or.inr ⟨h2x, hx0⟩
  · have hcast : (ZMod.cast (PadicInt.toZModPow 2 x) : ZMod 2) ≠ 0 := by
      rw [PadicInt.cast_toZModPow_eq_toZMod (by decide : (2 : ℕ) ≠ 0)]
      exact mt (two_dvd_iff_toZMod_eq_zero x).mpr h2x
    rcases zmod4_eq_one_or_neg_one_of_cast_ne_zero hcast with h1 | hm1
    · by_cases hx1 : x = 1
      · exact Or.inl (Or.inl (Or.inr (Or.inl hx1)))
      · have h4 : (2 : ℤ_[2]) ^ 2 ∣ x - 1 := by
          rw [two_pow_dvd_iff_toZModPow_eq_zero, map_sub, map_one, h1, sub_self]
        have hle2 : ((2 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (x - 1) :=
          (two_pow_dvd_iff_le_enatVal_two 2 _).mp h4
        have hne_top : PadicInt.enatVal (x - 1) ≠ ⊤ :=
          (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hx1)
        cases hv : PadicInt.enatVal (x - 1) with
        | top => exact False.elim (hne_top hv)
        | coe n =>
          rw [hv] at hle2
          have hn2 : 2 ≤ n := Nat.cast_le.mp hle2
          refine Or.inl (Or.inr ⟨(n - 2, 0), ?_⟩)
          rw [mem_oddShell_iff_enatVal, signUnit_zero, hv, show n - 2 + 2 = n by omega]
    · by_cases hxm1 : x = -1
      · exact Or.inl (Or.inl (Or.inr (Or.inr hxm1)))
      · have h4 : (2 : ℤ_[2]) ^ 2 ∣ x - (-1) := by
          rw [two_pow_dvd_iff_toZModPow_eq_zero, map_sub, map_neg, map_one, hm1, sub_self]
        have hle2 : ((2 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (x - (-1)) :=
          (two_pow_dvd_iff_le_enatVal_two 2 _).mp h4
        have hne_top : PadicInt.enatVal (x - (-1)) ≠ ⊤ :=
          (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxm1)
        cases hv : PadicInt.enatVal (x - (-1)) with
        | top => exact False.elim (hne_top hv)
        | coe n =>
          rw [hv] at hle2
          have hn2 : 2 ≤ n := Nat.cast_le.mp hle2
          refine Or.inl (Or.inr ⟨(n - 2, 1), ?_⟩)
          rw [mem_oddShell_iff_enatVal, signUnit_one, hv, show n - 2 + 2 = n by omega]

/-- If $\{0, 1, -1\}$ is the periodic-point set of $x \mapsto x^m$ for odd $m \ge 2$, then it is
also the fixed-point set. -/
lemma fixedPts_monomialMap_two_odd_of_periodicPts_eq {m : ℕ} (hm : 2 ≤ m)
    (hodd : m % 2 = 1)
    (hper : ({0, 1, -1} : Set ℤ_[2]) = Function.periodicPts (monomialMap 2 m)) :
    {x : ℤ_[2] | Function.IsFixedPt (monomialMap 2 m) x} = {0, 1, -1} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [hper]
    exact ⟨1, zero_lt_one, hx⟩
  · rcases hx with rfl | rfl | rfl
    · exact zero_pow (by omega : m ≠ 0)
    · exact one_pow m
    · change (-1 : ℤ_[2]) ^ m = -1
      exact (Nat.odd_iff.mpr hodd).neg_one_pow

private lemma range_iterate_fixedPt {f : ℤ_[2] → ℤ_[2]} {x : ℤ_[2]}
    (hfix : Function.IsFixedPt f x) :
    (Set.range fun n : ℕ ↦ f^[n] x) = {x} := by
  ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩

/-- Assembles the minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_2$ for odd $m \ge 2$
from a shell-by-shell partition of each `oddShell l i` into clopen finite-ball minimal pieces. -/
lemma isMinimalDecomposition_odd_of_shell_partition {m : ℕ} (hm : 2 ≤ m) (hodd : m % 2 = 1)
    {A : Type*} (M : ℕ → A → Fin 2 → Set ℤ_[2])
    (hpart : ∀ (l : ℕ) (i : Fin 2),
      (⋃ a : A, M l a i) = oddShell l i ∧
      Pairwise (fun a₁ a₂ : A ↦ Disjoint (M l a₁ i) (M l a₂ i)) ∧
      (∀ a : A, Dynamics.IsMinimalSubset (monomialMap 2 m) (M l a i)))
    (hballs : ∀ l a i,
      IsClopen (M l a i) ∧ ∃ s : Finset (ℤ_[2] × ℕ), M l a i = ⋃ b ∈ s, padicBall 2 b.1 b.2) :
    IsMinimalDecomposition (monomialMap 2 m) ({0, 1, -1} : Set ℤ_[2])
      (fun idx : ℕ × A × Fin 2 ↦ M idx.1 idx.2.1 idx.2.2) (padicBall 2 0 1 \ {0}) ∧
    {x : ℤ_[2] | Function.IsFixedPt (monomialMap 2 m) x} = {0, 1, -1} ∧
    attractingBasin (monomialMap 2 m) {0} = padicBall 2 0 1 := by
  have hbas0 : attractingBasin (monomialMap 2 m) {0} = padicBall 2 0 1 :=
    attractingBasin_zero_monomialMap_two hm
  have hunion_M :
      (⋃ idx : ℕ × A × Fin 2, M idx.1 idx.2.1 idx.2.2) = ⋃ p : ℕ × Fin 2, oddShell p.1 p.2 := by
    ext x
    simp only [Set.mem_iUnion, Prod.exists]
    refine ⟨fun ⟨l, a, i, hx⟩ ↦ ⟨l, i, ?_⟩, fun ⟨l, i, hx⟩ ↦ ?_⟩
    · rw [← (hpart l i).1]; exact Set.mem_iUnion.mpr ⟨a, hx⟩
    · rw [← (hpart l i).1, Set.mem_iUnion] at hx
      rcases hx with ⟨a, hxa⟩; exact ⟨l, a, i, hxa⟩
  have hfix0 : Function.IsFixedPt (monomialMap 2 m) 0 := zero_pow (by omega : m ≠ 0)
  have hfix1 : Function.IsFixedPt (monomialMap 2 m) 1 := one_pow m
  have hfixm1 : Function.IsFixedPt (monomialMap 2 m) (-1) := by
    change (-1 : ℤ_[2]) ^ m = -1
    exact (Nat.odd_iff.mpr hodd).neg_one_pow
  have hdecomp : IsMinimalDecomposition (monomialMap 2 m) ({0, 1, -1} : Set ℤ_[2])
      (fun idx : ℕ × A × Fin 2 ↦ M idx.1 idx.2.1 idx.2.2) (padicBall 2 0 1 \ {0}) := by
    apply isMinimalDecomposition_of_components
    · rw [hunion_M]; exact univ_eq_periodic_union_oddShell_union_basin
    · rw [hunion_M, Set.disjoint_iUnion_right]
      exact fun p ↦ (oddShell_disjoint_periodic_and_basin p.1 p.2).1
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl | rfl) ⟨hxB, hne0⟩
      · exact hne0 rfl
      · exact not_two_dvd_one (by simpa using hxB)
      · have h21 : (2 : ℤ_[2]) ∣ -1 := by simpa using hxB
        rw [dvd_neg] at h21; exact not_two_dvd_one h21
    · rw [hunion_M, Set.disjoint_iUnion_left]
      exact fun p ↦ (oddShell_disjoint_periodic_and_basin p.1 p.2).2
    · rintro ⟨l₁, a₁, i₁⟩ ⟨l₂, a₂, i₂⟩ hne
      by_cases hli : (l₁, i₁) = (l₂, i₂)
      · injection hli with hl hi; subst hl hi
        exact (hpart l₁ i₁).2.1 (fun ha ↦ hne (by subst ha; rfl))
      · have hsub₁ : M l₁ a₁ i₁ ⊆ oddShell l₁ i₁ := by
          rw [← (hpart l₁ i₁).1]; exact Set.subset_iUnion (fun a ↦ M l₁ a i₁) a₁
        have hsub₂ : M l₂ a₂ i₂ ⊆ oddShell l₂ i₂ := by
          rw [← (hpart l₂ i₂).1]; exact Set.subset_iUnion (fun a ↦ M l₂ a i₂) a₂
        exact (pairwise_disjoint_oddShell hli).mono hsub₁ hsub₂
    · rintro x (rfl | rfl | rfl)
      · exact ⟨1, zero_lt_one, hfix0⟩
      · exact ⟨1, zero_lt_one, hfix1⟩
      · exact ⟨1, zero_lt_one, hfixm1⟩
    · rintro x (rfl | rfl | rfl)
      · rw [hfix0.eq]; exact Set.mem_insert 0 _
      · rw [hfix1.eq]; exact Set.mem_insert_of_mem 0 (Set.mem_insert 1 _)
      · rw [hfixm1.eq]; exact Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 rfl)
    · exact ((Set.finite_singleton (-1)).insert 1).insert 0
    · rintro ⟨l, a, i⟩
      exact ⟨(hballs l a i).1, (hballs l a i).2, (hpart l i).2.2 a⟩
    · intro x hx
      exact Or.inl ⟨0, Set.mem_insert 0 _, by rw [range_iterate_fixedPt hfix0, hbas0]; exact hx.1⟩
  exact ⟨hdecomp, fixedPts_monomialMap_two_odd_of_periodicPts_eq hm hodd hdecomp.2.2.2.1.1, hbas0⟩

end DyadicHelpers

/-! ### 2. Minimal Decomposition for Even Exponents $m \equiv 0 \pmod 2$ -/

section EvenExponents

private lemma padicBall_zero_one_disjoint_two :
    Disjoint (padicBall 2 0 1) (padicBall 2 1 1) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have h0 : PadicInt.toZMod x = 0 :=
    (two_dvd_iff_toZMod_eq_zero x).mp (by simpa using hx0)
  have h1 : PadicInt.toZMod (x - 1) = 0 :=
    (two_dvd_iff_toZMod_eq_zero (x - 1)).mp hx1
  rw [map_sub, map_one, h0, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

private lemma padicBall_zero_union_one_eq_univ :
    padicBall 2 0 1 ∪ padicBall 2 1 1 = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_union, mem_padicBall_iff, sub_zero]
  rcases zmod2_eq_zero_or_one (PadicInt.toZMod x) with h0 | h1
  · exact Or.inl ((two_dvd_iff_toZMod_eq_zero x).mpr h0)
  · refine Or.inr ((two_dvd_iff_toZMod_eq_zero (x - 1)).mpr ?_)
    rw [map_sub, map_one, h1, sub_self]

/-- For an even exponent $m \ge 2$, the monomial map $x \mapsto x^m$ on $\mathbb{Z}_2$ has no
minimal components, its fixed-point set (and periodic-point set) is $\{0, 1\}$, and its minimal
decomposition partitions $\mathbb{Z}_2$ into $\{0, 1\}$ and the remainder
$(2\mathbb{Z}_2 \setminus \{0\}) \cup ((1 + 2\mathbb{Z}_2) \setminus \{1\})$, with exact singleton
attracting basins $2\mathbb{Z}_2$ around $0$ and $1 + 2\mathbb{Z}_2$ around $1$. -/
theorem thm_Z2_even {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) :
    IsMinimalDecomposition (monomialMap 2 m) ({0, 1} : Set ℤ_[2]) PEmpty.elim
      ((padicBall 2 0 1 \ {0}) ∪ (padicBall 2 1 1 \ {1})) ∧
    {x : ℤ_[2] | Function.IsFixedPt (monomialMap 2 m) x} = {0, 1} ∧
    attractingBasin (monomialMap 2 m) {0} = padicBall 2 0 1 ∧
    attractingBasin (monomialMap 2 m) {1} = padicBall 2 1 1 := by
  have hfix0 : Function.IsFixedPt (monomialMap 2 m) 0 := zero_pow (by omega : m ≠ 0)
  have hfix1 : Function.IsFixedPt (monomialMap 2 m) 1 := one_pow m
  have hgt1 : GrowsTailsAtLevelTwo (monomialPoly 2 m) 1 1 {PadicInt.toZModPow 1 1} := by
    rw [growsTailsAtLevelTwo_iff_exists]
    refine ⟨isCycleAtLevel_singleton_iff.mpr ⟨le_rfl, ?_⟩, 1,
      by simp [mem_cycleCylinder_iff], ?_⟩
    · rw [evalModPow_monomialPoly, map_one, one_pow]
    · rw [cycleMultiplier_one, eval_derivative_monomialPoly, one_pow, mul_one]
      apply (two_dvd_iff_toZMod_eq_zero _).mp
      rw [← pow_one (2 : ℤ_[2]), two_pow_dvd_natCast_iff, pow_one]
      omega
  have hsub1 : padicBall 2 1 1 ⊆ attractingBasin (monomialMap 2 m) {1} := by
    have h := padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevelTwo
      (f := monomialPoly 2 m) (l := 1) (z := 1)
      (by rw [eval_monomialPoly]; exact hfix1) hgt1
    rwa [eval_monomialPoly] at h
  have hbas0 : attractingBasin (monomialMap 2 m) {0} = padicBall 2 0 1 :=
    attractingBasin_zero_monomialMap_two hm
  have hdisj_bas :
      Disjoint (attractingBasin (monomialMap 2 m) {0})
        (attractingBasin (monomialMap 2 m) {1}) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have ht0 := mem_attractingBasin_singleton_iff.mp hx0
    have ht1 := mem_attractingBasin_singleton_iff.mp hx1
    exact zero_ne_one (tendsto_nhds_unique ht0 ht1)
  have hbas1 : attractingBasin (monomialMap 2 m) {1} = padicBall 2 1 1 := by
    refine Subset.antisymm (fun x hx1 ↦ ?_) hsub1
    have hx_univ : x ∈ padicBall 2 0 1 ∪ padicBall 2 1 1 :=
      padicBall_zero_union_one_eq_univ.symm ▸ Set.mem_univ x
    rcases hx_univ with hx0 | hx1'
    · rw [← hbas0] at hx0
      exact False.elim (Set.disjoint_left.mp hdisj_bas hx0 hx1)
    · exact hx1'
  have hdisj_balls := padicBall_zero_one_disjoint_two
  have h0_not_1 : (0 : ℤ_[2]) ∉ padicBall 2 1 1 :=
    Set.disjoint_left.mp hdisj_balls (center_mem_padicBall 2 0 1)
  have h1_not_0 : (1 : ℤ_[2]) ∉ padicBall 2 0 1 :=
    Set.disjoint_right.mp hdisj_balls (center_mem_padicBall 2 1 1)
  have hdecomp : IsMinimalDecomposition (monomialMap 2 m) ({0, 1} : Set ℤ_[2]) PEmpty.elim
      ((padicBall 2 0 1 \ {0}) ∪ (padicBall 2 1 1 \ {1})) := by
    apply isMinimalDecomposition_of_components
    · rw [Set.iUnion_of_empty, Set.union_empty]
      ext x
      have hx : x ∈ padicBall 2 0 1 ∪ padicBall 2 1 1 :=
        padicBall_zero_union_one_eq_univ.symm ▸ Set.mem_univ x
      simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_sdiff]
      by_cases hx0 : x = 0
      · exact Or.inl (Or.inl hx0)
      · by_cases hx1 : x = 1
        · exact Or.inl (Or.inr hx1)
        · rcases hx with h0 | h1
          · exact Or.inr (Or.inl ⟨h0, hx0⟩)
          · exact Or.inr (Or.inr ⟨h1, hx1⟩)
    · rw [Set.iUnion_of_empty]; exact disjoint_bot_right
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) (⟨h0, hne0⟩ | ⟨h1, hne1⟩)
      · exact hne0 rfl
      · exact h0_not_1 h1
      · exact h1_not_0 h0
      · exact hne1 rfl
    · rw [Set.iUnion_of_empty]; exact disjoint_bot_left
    · intro i; exact i.elim
    · rintro x (rfl | rfl)
      · exact ⟨1, zero_lt_one, hfix0⟩
      · exact ⟨1, zero_lt_one, hfix1⟩
    · rintro x (rfl | rfl)
      · rw [hfix0.eq]; exact Set.mem_insert 0 _
      · rw [hfix1.eq]; exact Set.mem_insert_of_mem 0 rfl
    · exact (Set.finite_singleton 1).insert 0
    · intro i; exact i.elim
    · rintro x (⟨hx0, -⟩ | ⟨hx1, -⟩)
      · exact Or.inl ⟨0, Set.mem_insert 0 _, by rw [range_iterate_fixedPt hfix0, hbas0]; exact hx0⟩
      · exact Or.inl ⟨1, Set.mem_insert_of_mem 0 rfl,
          by rw [range_iterate_fixedPt hfix1, hbas1]; exact hx1⟩
  have hfix_eq : {x : ℤ_[2] | Function.IsFixedPt (monomialMap 2 m) x} = {0, 1} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [hdecomp.2.2.2.1.1]
      exact ⟨1, zero_lt_one, hx⟩
    · rcases hx with rfl | rfl
      · exact hfix0
      · exact hfix1
  exact ⟨hdecomp, hfix_eq, hbas0, hbas1⟩

end EvenExponents

/-! ### 3. Strongly Splitting Cycles and Minimal Decomposition for $m \equiv 1 \pmod 4$ -/

section Mod4Eq1

private lemma shell_stronglySplits_and_valB_mod4_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 1)
    (l : ℕ) (i : Fin 2) :
    let t := padicValNat 2 (m - 1)
    let c : ZMod (2 ^ (l + 3)) := if i = 0 then 1 + 2 ^ (l + 2) else -1 + 2 ^ (l + 2)
    StronglySplitsAtLevel (monomialPoly 2 m) (l + 3) 1 {c} ∧
      ∀ x ∈ cycleCylinder (l + 3) {c},
        cycleValB (monomialPoly 2 m) (l + 3) 1 x = ((t - 1 : ℕ) : ℕ∞) := by
  intro t c
  have hm1_ne : m - 1 ≠ 0 := by omega
  have h4_dvd : 4 ∣ m - 1 := by omega
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd hm1_ne h4_dvd
  rcases exists_pow_two_mul_odd_of_ne_zero hm1_ne with ⟨k, hk_eq, hk_odd⟩
  change m - 1 = 2 ^ t * k at hk_eq
  have hm_eq : m = 2 ^ t * k + 1 := by omega
  have hcyl_eq : cycleCylinder (l + 3) {c} = oddShell l i := (oddShell_eq_cycleCylinder l i).symm
  have hdiff_congr : ∀ x ∈ cycleCylinder (l + 3) {c},
      (2 : ℤ_[2]) ^ (t + l + 3) ∣ (x ^ m - x) - (2 : ℤ_[2]) ^ (t + l + 2) := by
    intro x hx
    rw [hcyl_eq] at hx
    have hx_odd_raw : ¬ (2 : ℤ_[2]) ∣ x := not_two_dvd_of_mem_oddShell hx
    rw [oddShell_def, mem_padicBall_iff_exists] at hx
    rcases hx with ⟨z, rfl⟩
    simp only [Nat.cast_ofNat] at hx_odd_raw ⊢
    let w : ℤ_[2] := 1 + 2 * z
    have hx_form : signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * z =
        signUnit i + (2 : ℤ_[2]) ^ (l + 2) * w := by
      dsimp [w]; rw [pow_succ]; ring
    have hw_odd : ¬ (2 : ℤ_[2]) ∣ w := by
      dsimp [w]
      rw [two_dvd_iff_toZMod_eq_zero, map_add, map_one, map_mul,
        (two_dvd_iff_toZMod_eq_zero 2).mp dvd_rfl, zero_mul, add_zero]
      exact one_ne_zero
    have hx_odd : ¬ (2 : ℤ_[2]) ∣ signUnit i + (2 : ℤ_[2]) ^ (l + 2) * w := by
      rwa [← hx_form]
    have hlte := dyadic_lte_odd_sign (signUnit_eq_one_or_neg_one i)
      (by omega : 2 ≤ l + 2) (by omega : 1 ≤ t) hk_odd hw_odd
    rw [show l + 2 + t + 1 = t + l + 3 by omega, show l + 2 + t = t + l + 2 by omega] at hlte
    have hmul := dvd_mul_odd_sub_two_pow hlte hx_odd
    rw [hx_form, hm_eq, pow_succ (signUnit i + (2 : ℤ_[2]) ^ (l + 2) * w)]
    convert hmul using 1
    ring
  have hcyc : IsCycleAtLevel (monomialPoly 2 m) (l + 3) 1 {c} := by
    rw [isCycleAtLevel_singleton_iff]
    refine ⟨by omega, ?_⟩
    let c0 : ℤ_[2] := signUnit i + (2 : ℤ_[2]) ^ (l + 2)
    have hc_eq : c = PadicInt.toZModPow (l + 3) c0 := by
      dsimp [c, c0]; rw [signUnit_def]; split_ifs <;> simp [toZModPow_two]
    have hc0_mem : c0 ∈ cycleCylinder (l + 3) {c} := by
      rw [hcyl_eq, oddShell_def]; exact center_mem_padicBall 2 c0 (l + 3)
    have hdvd_c0 : (2 : ℤ_[2]) ^ (l + 3) ∣ c0 ^ m - c0 := by
      have h1 : (2 : ℤ_[2]) ^ (l + 3) ∣ (c0 ^ m - c0) - (2 : ℤ_[2]) ^ (t + l + 2) :=
        (pow_dvd_pow (2 : ℤ_[2]) (by omega : l + 3 ≤ t + l + 3)).trans (hdiff_congr c0 hc0_mem)
      have h2 : (2 : ℤ_[2]) ^ (l + 3) ∣ (2 : ℤ_[2]) ^ (t + l + 2) :=
        pow_dvd_pow (2 : ℤ_[2]) (by omega : l + 3 ≤ t + l + 2)
      simpa using dvd_add h1 h2
    rw [hc_eq, evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply,
      toZModPow_two_eq_iff_dvd_sub_two, dvd_sub_comm]
    exact hdvd_c0
  have hvalB : ∀ x ∈ cycleCylinder (l + 3) {c},
      cycleValB (monomialPoly 2 m) (l + 3) 1 x = ((t - 1 : ℕ) : ℕ∞) := by
    intro x hx
    have hsub_shift : (2 : ℤ_[2]) ^ ((t - 1) + 1) ∣
        cycleShift (monomialPoly 2 m) (l + 3) 1 x - (2 : ℤ_[2]) ^ (t - 1) := by
      rw [cycleShift_def,
        dvd_sub_divideByPPow_two_iff (by simpa using dvd_iterate_sub_of_mem_cycleCylinder hcyc hx)]
      rw [Function.iterate_one, eval_monomialPoly_apply, monomialMap_apply, ← pow_add,
        show (l + 3) + ((t - 1) + 1) = t + l + 3 by omega,
        show (l + 3) + (t - 1) = t + l + 2 by omega]
      exact hdiff_congr x hx
    exact enatVal_eq_of_dvd_sub_two_pow hsub_shift
  refine ⟨⟨hcyc, fun x hx ↦ ⟨?_, ?_⟩⟩, hvalB⟩
  · rw [cycleMultiplier_one, eval_derivative_monomialPoly]
    have hx_odd : ¬ (2 : ℤ_[2]) ∣ x := not_two_dvd_of_mem_oddShell (hcyl_eq ▸ hx)
    have hm_mod4 : PadicInt.toZModPow 2 (m : ℤ_[2]) = 1 := by
      have h4m : (2 : ℤ_[2]) ^ 2 ∣ (m : ℤ_[2]) - 1 := by
        have hcast : ((m - 1 : ℕ) : ℤ_[2]) = (m : ℤ_[2]) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [← hcast, two_pow_dvd_natCast_iff]
        exact h4_dvd
      rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := 2) 2), ← map_sub]
      exact (two_pow_dvd_iff_toZModPow_eq_zero 2 _).mp h4m
    have hx_pow_mod4 : PadicInt.toZModPow 2 (x ^ (m - 1)) = 1 :=
      toZModPow_two_even_pow_of_not_two_dvd hx_odd (by omega : 2 ∣ m - 1)
    rw [map_mul, hm_mod4, hx_pow_mod4, mul_one]
  · rw [← two_dvd_iff_toZMod_eq_zero, ← pow_one (2 : ℤ_[2]), two_pow_dvd_iff_le_enatVal_two]
    change (1 : ℕ∞) ≤ cycleValB (monomialPoly 2 m) (l + 3) 1 x
    rw [hvalB x hx]
    exact Nat.cast_le.mpr (by omega)

/-- For an exponent $m \ge 2$ with $m \equiv 1 \pmod 4$ and $t = v_2(m - 1)$, we have $t \ge 2$,
$v_2(m - 1) = t$ in $\mathbb{Z}_2$, and for every $l \in \mathbb{N}$ the two distinct $1$-cycles
$\{1 + 2^{l+2}\}$ and $\{-1 + 2^{l+2}\}$ at level $l + 3$ strongly split with shift valuation
$B_{l+3}(x) = t - 1$ on their cylinders, while all $2^{t-1}$ lifts of each at level $t + l + 2$
have length $1$ and strongly grow. -/
theorem prop_Z2_mod4_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 1) :
    let t := padicValNat 2 (m - 1)
    2 ≤ t ∧
    PadicInt.enatVal ((m : ℤ_[2]) - 1) = (t : ℕ∞) ∧
    ∀ l : ℕ,
      let c₁ : ZMod (2 ^ (l + 3)) := 1 + 2 ^ (l + 2)
      let c₂ : ZMod (2 ^ (l + 3)) := -1 + 2 ^ (l + 2)
      c₁ ≠ c₂ ∧
      StronglySplitsAtLevel (monomialPoly 2 m) (l + 3) 1 {c₁} ∧
      StronglySplitsAtLevel (monomialPoly 2 m) (l + 3) 1 {c₂} ∧
      (∀ x ∈ cycleCylinder (l + 3) {c₁},
        cycleValB (monomialPoly 2 m) (l + 3) 1 x = ((t - 1 : ℕ) : ℕ∞)) ∧
      (∀ x ∈ cycleCylinder (l + 3) {c₂},
        cycleValB (monomialPoly 2 m) (l + 3) 1 x = ((t - 1 : ℕ) : ℕ∞)) ∧
      (∃ L₁ : Finset (Finset (ZMod (2 ^ (t + l + 2)))),
        L₁.card = 2 ^ (t - 1) ∧
        (∀ k' τ,
          IsLiftAtLevel (monomialPoly 2 m) (l + 3) (t + l + 2) {c₁} k' τ ↔
            k' = 1 ∧ τ ∈ L₁) ∧
        (∀ τ ∈ L₁, StronglyGrowsAtLevel (monomialPoly 2 m) (t + l + 2) 1 τ)) ∧
      (∃ L₂ : Finset (Finset (ZMod (2 ^ (t + l + 2)))),
        L₂.card = 2 ^ (t - 1) ∧
        (∀ k' τ,
          IsLiftAtLevel (monomialPoly 2 m) (l + 3) (t + l + 2) {c₂} k' τ ↔
            k' = 1 ∧ τ ∈ L₂) ∧
        (∀ τ ∈ L₂, StronglyGrowsAtLevel (monomialPoly 2 m) (t + l + 2) 1 τ)) := by
  intro t
  have hm1_ne : m - 1 ≠ 0 := by omega
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd hm1_ne (by omega)
  have hval_m1 : PadicInt.enatVal ((m : ℤ_[2]) - 1) = (t : ℕ∞) := by
    have hcast : ((m - 1 : ℕ) : ℤ_[2]) = (m : ℤ_[2]) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← hcast, PadicInt.enatVal_natCast_eq_padicValNat hm1_ne]
  refine ⟨ht2, hval_m1, fun l ↦ ?_⟩
  rcases shell_stronglySplits_and_valB_mod4_eq_1 hm hm4 l 0 with ⟨hss₁, hval₁⟩
  rcases shell_stronglySplits_and_valB_mod4_eq_1 hm hm4 l 1 with ⟨hss₂, hval₂⟩
  simp only [↓reduceIte, Fin.one_eq_zero_iff] at hss₁ hval₁ hss₂ hval₂
  rcases lifts_stronglySplits_at_target (L := t + l + 2) (by omega : 2 ≤ l + 3) hss₁
    (by omega : 1 ≤ t - 1) (by omega : t + l + 2 = (l + 3) + (t - 1)) hval₁ with
    ⟨L₁, hcard₁, -, -, -, hiff₁, hsg₁⟩
  rcases lifts_stronglySplits_at_target (L := t + l + 2) (by omega : 2 ≤ l + 3) hss₂
    (by omega : 1 ≤ t - 1) (by omega : t + l + 2 = (l + 3) + (t - 1)) hval₂ with
    ⟨L₂, hcard₂, -, -, -, hiff₂, hsg₂⟩
  exact ⟨shellResidues_ne l, hss₁, hss₂, hval₁, hval₂,
    ⟨L₁, hcard₁, hiff₁, fun τ hτ ↦ (hsg₁ τ hτ).2.1⟩,
    ⟨L₂, hcard₂, hiff₂, fun τ hτ ↦ (hsg₂ τ hτ).2.1⟩⟩

/-- Minimal component $M_{l,a,i} \subseteq \mathbb{Z}_2$ of $x \mapsto x^m$ when $m \equiv 1
\pmod 4$ and $t = v_2(m - 1)$:
$1 + 2^{l+2} + 2^{l+3} a + 2^{t+l+2} \mathbb{Z}_2$ for $i = 0$, and
$-1 + 2^{l+2} + 2^{l+3} a + 2^{t+l+2} \mathbb{Z}_2$ for $i = 1$. -/
noncomputable def minCompZ2Mod4Eq1 (t l : ℕ) (a : Fin (2 ^ (t - 1))) (i : Fin 2) : Set ℤ_[2] :=
  if i = 0 then
    padicBall 2 (1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])) (t + l + 2)
  else
    padicBall 2 (-1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])) (t + l + 2)

/-- Unfolding lemma for `minCompZ2Mod4Eq1`. -/
lemma minCompZ2Mod4Eq1_def (t l : ℕ) (a : Fin (2 ^ (t - 1))) (i : Fin 2) :
    minCompZ2Mod4Eq1 t l a i =
      if i = 0 then
        padicBall 2
          (1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])) (t + l + 2)
      else
        padicBall 2
          (-1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])) (t + l + 2) :=
  rfl

@[simp, grind =]
lemma minCompZ2Mod4Eq1_zero (t l : ℕ) (a : Fin (2 ^ (t - 1))) :
    minCompZ2Mod4Eq1 t l a 0 =
      padicBall 2
        (1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])) (t + l + 2) :=
  rfl

@[simp, grind =]
lemma minCompZ2Mod4Eq1_one (t l : ℕ) (a : Fin (2 ^ (t - 1))) :
    minCompZ2Mod4Eq1 t l a 1 =
      padicBall 2
        (-1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])) (t + l + 2) :=
  rfl

private lemma minCompZ2Mod4Eq1_eq_signUnit (t l : ℕ) (a : Fin (2 ^ (t - 1))) (i : Fin 2) :
    minCompZ2Mod4Eq1 t l a i =
      padicBall 2
        (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2]))
        (t + l + 2) := by
  rw [minCompZ2Mod4Eq1_def, signUnit_def]
  split_ifs <;> rfl

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_2$ for $m \ge 2$ with
$m \equiv 1 \pmod 4$: with $t = v_2(m - 1)$, $\mathbb{Z}_2$ decomposes into the fixed-point set
$\{0, 1, -1\}$, the pairwise-disjoint minimal balls `minCompZ2Mod4Eq1 t l a i`
($(l, a, i) \in \mathbb{N} \times \mathrm{Fin}(2^{t-1}) \times \mathrm{Fin}(2)$), and the
remainder $2\mathbb{Z}_2 \setminus \{0\}$ of the attracting basin $2\mathbb{Z}_2$ of $\{0\}$. -/
theorem thm_Z2_mod4_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 1) :
    let t := padicValNat 2 (m - 1)
    IsMinimalDecomposition (monomialMap 2 m) ({0, 1, -1} : Set ℤ_[2])
      (fun idx : ℕ × Fin (2 ^ (t - 1)) × Fin 2 ↦
        minCompZ2Mod4Eq1 t idx.1 idx.2.1 idx.2.2)
      (padicBall 2 0 1 \ {0}) ∧
    {x : ℤ_[2] | Function.IsFixedPt (monomialMap 2 m) x} = {0, 1, -1} ∧
    attractingBasin (monomialMap 2 m) {0} = padicBall 2 0 1 := by
  intro t
  have hm1_ne : m - 1 ≠ 0 := by omega
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd hm1_ne (by omega)
  have hshell_part : ∀ (l : ℕ) (i : Fin 2),
      (⋃ a : Fin (2 ^ (t - 1)), minCompZ2Mod4Eq1 t l a i) = oddShell l i ∧
      Pairwise (fun a₁ a₂ : Fin (2 ^ (t - 1)) ↦
        Disjoint (minCompZ2Mod4Eq1 t l a₁ i) (minCompZ2Mod4Eq1 t l a₂ i)) ∧
      (∀ a : Fin (2 ^ (t - 1)), Dynamics.IsMinimalSubset (monomialMap 2 m)
        (minCompZ2Mod4Eq1 t l a i)) := by
    intro l i
    rcases shell_stronglySplits_and_valB_mod4_eq_1 hm hm4 l i with ⟨hss, hval⟩
    rcases lifts_stronglySplits_at_target (L := t + l + 2) (by omega : 2 ≤ l + 3) hss
      (by omega : 1 ≤ t - 1) (by omega : t + l + 2 = (l + 3) + (t - 1)) hval with
      ⟨Lset, _, _, _, hcyl_eq, _, hsg⟩
    have hsub : ∀ a : Fin (2 ^ (t - 1)), minCompZ2Mod4Eq1 t l a i ⊆ oddShell l i := by
      intro a x hx
      rw [minCompZ2Mod4Eq1_eq_signUnit, mem_padicBall_iff] at hx
      rw [oddShell_def, mem_padicBall_iff]
      have h1 : (2 : ℤ_[2]) ^ (l + 3) ∣
          x - (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])) :=
        (pow_dvd_pow (2 : ℤ_[2]) (by omega : l + 3 ≤ t + l + 2)).trans hx
      convert dvd_add h1 ⟨(a.val : ℤ_[2]), rfl⟩ using 1
      ring
    have hcov : oddShell l i ⊆ ⋃ a : Fin (2 ^ (t - 1)), minCompZ2Mod4Eq1 t l a i := by
      intro x hx
      rw [oddShell_def, mem_padicBall_iff_exists] at hx
      rcases hx with ⟨z, rfl⟩
      have : NeZero (2 ^ (t - 1)) := ⟨(pow_pos (by decide : 0 < 2) (t - 1)).ne'⟩
      let r : ZMod (2 ^ (t - 1)) := PadicInt.toZModPow (t - 1) z
      let a : Fin (2 ^ (t - 1)) := ⟨r.val, r.val_lt⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      rw [minCompZ2Mod4Eq1_eq_signUnit, mem_padicBall_iff]
      have hzr : (2 : ℤ_[2]) ^ (t - 1) ∣ z - (a.val : ℤ_[2]) := by
        rw [← toZModPow_two_eq_iff_dvd_sub_two, map_natCast]
        dsimp [a, r]
        exact ZMod.natCast_zmod_val _
      rcases hzr with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hsub_z : z - (a.val : ℤ_[2]) = (2 : ℤ_[2]) ^ (t - 1) * q := hq
      simp only [Nat.cast_ofNat]
      calc signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * z -
            (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2]))
        _ = (2 : ℤ_[2]) ^ (l + 3) * (z - (a.val : ℤ_[2])) := by ring
        _ = (2 : ℤ_[2]) ^ (l + 3) * ((2 : ℤ_[2]) ^ (t - 1) * q) := by rw [hsub_z]
        _ = (2 : ℤ_[2]) ^ ((l + 3) + (t - 1)) * q := by rw [pow_add]; ring
        _ = (2 : ℤ_[2]) ^ (t + l + 2) * q := by rw [show (l + 3) + (t - 1) = t + l + 2 by omega]
    have hpwd : Pairwise (fun a₁ a₂ : Fin (2 ^ (t - 1)) ↦
        Disjoint (minCompZ2Mod4Eq1 t l a₁ i) (minCompZ2Mod4Eq1 t l a₂ i)) := by
      intro a₁ a₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [minCompZ2Mod4Eq1_eq_signUnit, mem_padicBall_iff] at hx₁ hx₂
      have hdiff : (2 : ℤ_[2]) ^ (t + l + 2) ∣
          (2 : ℤ_[2]) ^ (l + 3) * ((a₂.val : ℤ_[2]) - (a₁.val : ℤ_[2])) := by
        convert dvd_sub hx₁ hx₂ using 1; ring
      rw [show t + l + 2 = (l + 3) + (t - 1) by omega, pow_add] at hdiff
      have hdvd_a : (2 : ℤ_[2]) ^ (t - 1) ∣ (a₂.val : ℤ_[2]) - (a₁.val : ℤ_[2]) :=
        (mul_dvd_mul_iff_left (pow_ne_zero (l + 3) (NeZero.ne (2 : ℤ_[2])))).mp hdiff
      have hzmod_eq : ((a₁.val : ℕ) : ZMod (2 ^ (t - 1))) = (a₂.val : ZMod (2 ^ (t - 1))) := by
        have h := (toZModPow_two_eq_iff_dvd_sub_two (t - 1)).mpr hdvd_a
        simpa using h
      have : NeZero (2 ^ (t - 1)) := ⟨(pow_pos (by decide : 0 < 2) (t - 1)).ne'⟩
      have hval_eq := congrArg ZMod.val hzmod_eq
      rw [ZMod.val_natCast_of_lt a₁.isLt, ZMod.val_natCast_of_lt a₂.isLt] at hval_eq
      exact hne (Fin.ext hval_eq)
    have hmin : ∀ a : Fin (2 ^ (t - 1)), Dynamics.IsMinimalSubset (monomialMap 2 m)
        (minCompZ2Mod4Eq1 t l a i) := by
      intro a
      let ca : ℤ_[2] :=
        signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])
      have hca_shell : ca ∈ oddShell l i :=
        hsub a (by rw [minCompZ2Mod4Eq1_eq_signUnit]; exact center_mem_padicBall 2 ca (t + l + 2))
      rw [oddShell_eq_cycleCylinder, hcyl_eq, Set.mem_iUnion₂] at hca_shell
      rcases hca_shell with ⟨τ, hτL, hca_τ⟩
      rcases hsg τ hτL with ⟨hlift_τ, _, hmin_τ⟩
      rw [eval_monomialPoly] at hmin_τ
      rcases Finset.card_eq_one.mp hlift_τ.2.1.card_eq with ⟨u, rfl⟩
      have hu_eq : u = PadicInt.toZModPow (t + l + 2) ca :=
        (Finset.mem_singleton.mp hca_τ).symm
      subst hu_eq
      rw [cycleCylinder_singleton_toZModPow] at hmin_τ
      rwa [minCompZ2Mod4Eq1_eq_signUnit]
    exact ⟨Subset.antisymm (Set.iUnion_subset hsub) hcov, hpwd, hmin⟩
  exact isMinimalDecomposition_odd_of_shell_partition hm (by omega : m % 2 = 1)
    (minCompZ2Mod4Eq1 t) hshell_part fun l a i ↦ by
      let ca : ℤ_[2] :=
        signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * (a.val : ℤ_[2])
      exact ⟨by rw [minCompZ2Mod4Eq1_eq_signUnit]; exact isClopen_padicBall 2 ca (t + l + 2),
        {(ca, t + l + 2)}, by rw [minCompZ2Mod4Eq1_eq_signUnit]; simp [ca]⟩

end Mod4Eq1

end Papers.arxiv_1909_05605
