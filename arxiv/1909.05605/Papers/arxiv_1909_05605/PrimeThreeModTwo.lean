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

public import Papers.arxiv_1909_05605.PrimeThree

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Minimal Decompositions of Monomials on $\mathbb{Z}_3$ ($m \equiv 2 \pmod 3$)

This module completes Section 4 of Myunghyun Jung and Donggyun Kim, *Dynamic Structures of
Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`), under standard Lean
axioms for exponents $m \ge 2$ with $m \equiv 2 \pmod 3$ ($m \equiv 2, 5 \pmod 6$):

1. **$3$-adic unit inversion and paired-ball shell partitions**: every point of $\pm 1 +
   3\mathbb{Z}_3$ is a $3$-adic unit whose multiplicative inverse `Ring.inverse` preserves
   $\pm 1 + 3\mathbb{Z}_3$, preserves the valuation $v_3(x \mp 1)$, and swaps the leading
   $3$-adic digits $1 \leftrightarrow 2$, giving a pairwise-disjoint paired-ball partition of
   $(\pm 1 + 3\mathbb{Z}_3) \setminus \{\pm 1\}$.
2. **Growing $2$-cycles (`prop_Z3_mod6_eq_2`, `prop_Z3_mod6_eq_5`)**: with $t = \nu_3(m + 1) \ge
   1$, the polynomial $X^m$ has $3^{t - 1}$ (when $m \equiv 2 \pmod 6$) or $2 \cdot 3^{t - 1}$
   (when $m \equiv 5 \pmod 6$) growing $2$-cycles at every level $L \ge t + 1$, and every lift at
   level $t + l + 1$ of $\{\pm 1 + 3^{l+1}, \pm 1 + 2 \cdot 3^{l+1}\}$ has length $2$ and grows
   forever.
3. **Minimal decompositions (`minCompZ3Mod6Eq2`, `minCompZ3Mod6Eq5`, `thm_Z3_mod6_eq_2`,
   `thm_Z3_mod6_eq_5`)**: complete decompositions of $\mathbb{Z}_3$ into fixed points, infinitely
   many pairwise-disjoint two-ball minimal components of radius $3^{-(t + l + 1)}$, and the
   attracting-basin remainder.

## Main declarations

- `Papers.arxiv_1909_05605.prop_Z3_mod6_eq_2`, `Papers.arxiv_1909_05605.prop_Z3_mod6_eq_5`.
- `Papers.arxiv_1909_05605.minCompZ3Mod6Eq2`,
  `Papers.arxiv_1909_05605.isUnit_center_minCompZ3Mod6Eq2`,
  `Papers.arxiv_1909_05605.mul_inverse_center_minCompZ3Mod6Eq2`,
  `Papers.arxiv_1909_05605.minCompZ3Mod6Eq5`,
  `Papers.arxiv_1909_05605.isUnit_center_minCompZ3Mod6Eq5`,
  `Papers.arxiv_1909_05605.mul_inverse_center_minCompZ3Mod6Eq5`.
- `Papers.arxiv_1909_05605.thm_Z3_mod6_eq_2`, `Papers.arxiv_1909_05605.thm_Z3_mod6_eq_5`.

## Source correspondence

- Section 4, Proposition 4.4: `prop_Z3_mod6_eq_2`,
  `prop_Z3_mod6_eq_5`.
- Section 4, Theorem 4.5 (1)--(2) ($m \equiv 2, 5 \pmod 6$): `minCompZ3Mod6Eq2`,
  `minCompZ3Mod6Eq5`, `thm_Z3_mod6_eq_2`, `thm_Z3_mod6_eq_5`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. $3$-adic Unit Inversion, Paired Subballs, and $m \equiv 2 \pmod 3$ Valuations -/

section ModThreeTwoHelpers

private lemma three_dvd_iff_toZMod_zero_mod2 (x : ℤ_[3]) :
    (3 : ℤ_[3]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  simpa using (PadicInt.toZMod_eq_zero_iff_dvd (p := 3) x).symm

private lemma three_pow_dvd_iff_le_val_mod2 (n : ℕ) (x : ℤ_[3]) :
    (3 : ℤ_[3]) ^ n ∣ x ↔ (n : ℕ∞) ≤ PadicInt.enatVal x := by
  simpa using (PadicInt.le_enatVal_iff_pow_dvd (p := 3) x n).symm

private lemma toZModPow_three_eq_iff_sub_mod2 (n : ℕ) {x y : ℤ_[3]} :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (3 : ℤ_[3]) ^ n ∣ y - x := by
  simpa using PadicInt.toZModPow_eq_iff_dvd_sub (p := 3) n (x := x) (y := y)

private lemma isUnit_of_mem_ball_sign_Z3 {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1)
    (hx : x ∈ padicBall 3 ε 1) : IsUnit x := by
  by_contra hnu
  have h3x : (3 : ℤ_[3]) ∣ x := PadicInt.not_isUnit_iff_dvd.mp hnu
  have hx0 : PadicInt.toZMod x = 0 := (three_dvd_iff_toZMod_zero_mod2 x).mp h3x
  have hxε := mem_padicBall_three_one_iff_toZMod.mp hx
  rw [hx0] at hxε
  rcases hε with rfl | rfl <;> simp at hxε

private lemma enatVal_eq_zero_of_isUnit_Z3 {x : ℤ_[3]} (hx : IsUnit x) :
    PadicInt.enatVal x = 0 := by
  have hndvd : ¬ (3 : ℤ_[3]) ∣ x := fun h ↦
    (PadicInt.not_isUnit_iff_dvd.mpr h) hx
  exact enatVal_eq_natCast_iff_dvd_Z3.mpr ⟨by simp, by simpa using hndvd⟩

private lemma ring_inverse_mem_ball_sign_Z3 {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1)
    (hx : x ∈ padicBall 3 ε 1) : Ring.inverse x ∈ padicBall 3 ε 1 := by
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx
  have hmul : x * Ring.inverse x = 1 := Ring.mul_inverse_cancel x hux
  have hmod := congrArg (PadicInt.toZMod (p := 3)) hmul
  rw [map_mul, map_one, mem_padicBall_three_one_iff_toZMod.mp hx] at hmod
  rw [mem_padicBall_three_one_iff_toZMod]
  rcases hε with rfl | rfl
  · rw [map_one, one_mul] at hmod; rwa [map_one]
  · rw [map_neg, map_one] at hmod ⊢
    have hneg : -PadicInt.toZMod (Ring.inverse x) = 1 := by simpa using hmod
    exact neg_eq_iff_eq_neg.mp hneg

private lemma mem_padicBall_ring_inverse_iff_Z3 {x c : ℤ_[3]} {L : ℕ}
    (hx : IsUnit x) (hc : IsUnit c) :
    x ∈ padicBall 3 (Ring.inverse c) L ↔ Ring.inverse x ∈ padicBall 3 c L := by
  have hxc : x * Ring.inverse x = 1 := Ring.mul_inverse_cancel x hx
  have hcc : c * Ring.inverse c = 1 := Ring.mul_inverse_cancel c hc
  rw [mem_padicBall_iff, mem_padicBall_iff]
  constructor
  · intro h
    have hlin : Ring.inverse x - c = -(Ring.inverse x * c) * (x - Ring.inverse c) := by
      linear_combination -(Ring.inverse x) * hcc + c * hxc
    rw [hlin]
    exact dvd_mul_of_dvd_right h _
  · intro h
    have hlin : x - Ring.inverse c = -(x * Ring.inverse c) * (Ring.inverse x - c) := by
      linear_combination (Ring.inverse c) * hxc - x * hcc
    rw [hlin]
    exact dvd_mul_of_dvd_right h _

private lemma enatVal_ring_inverse_sub_sign_Z3 {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1)
    (hx : x ∈ padicBall 3 ε 1) :
    PadicInt.enatVal (Ring.inverse x - ε) = PadicInt.enatVal (x - ε) := by
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_u : IsUnit (-ε) := by rcases hε with rfl | rfl <;> [exact isUnit_one.neg; simp]
  have hid : x * (Ring.inverse x - ε) = (-ε) * (x - ε) := by
    have hmul : x * Ring.inverse x = 1 := Ring.mul_inverse_cancel x hux
    linear_combination hmul - hε_sq
  have hv := congrArg PadicInt.enatVal hid
  rw [PadicInt.enatVal_mul, PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z3 hux,
    enatVal_eq_zero_of_isUnit_Z3 hε_u, zero_add, zero_add] at hv
  exact hv

private lemma ring_inverse_mem_shell_two_of_one_Z3 {ε x : ℤ_[3]} {l : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hx : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1)) (l + 2)) :
    Ring.inverse x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hx_ball : x ∈ padicBall 3 ε 1 := by
    have hv := enatVal_sub_eq_of_mem_shell_ball_Z3 (i := 0) (by simpa using hx)
    rw [mem_padicBall_iff_enatVal, hv]
    exact_mod_cast (by omega : 1 ≤ l + 1)
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx_ball
  rcases mem_padicBall_iff_exists.mp hx with ⟨q, rfl⟩
  simp only [Nat.cast_ofNat] at hux ⊢
  have hprod : (3 : ℤ_[3]) ^ (l + 2) ∣
      1 - (ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * q) *
        (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) := by
    have hexp : 1 - (ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * q) *
          (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) =
        (3 : ℤ_[3]) ^ (l + 2) * (-ε - q * (ε + (3 : ℤ_[3]) ^ (l + 1) * 2)) -
          (3 : ℤ_[3]) ^ (2 * l + 2) * 2 := by
      rw [show l + 2 = (l + 1) + 1 by omega, pow_succ,
        show 2 * l + 2 = (l + 1) + (l + 1) by omega, pow_add]
      linear_combination -hε_sq
    rw [hexp]
    exact dvd_sub (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ_[3]) (by omega : l + 2 ≤ 2 * l + 2)) 2)
  rw [mem_padicBall_iff]
  simp only [Nat.cast_ofNat]
  have hmul : Ring.inverse (ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * q) *
      (ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * q) = 1 :=
    Ring.inverse_mul_cancel _ hux
  have hlin : Ring.inverse (ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * q) -
        (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) =
      Ring.inverse (ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * q) *
        (1 - (ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * q) *
          (ε + (3 : ℤ_[3]) ^ (l + 1) * 2)) := by
    linear_combination (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) * hmul
  rw [hlin]
  exact dvd_mul_of_dvd_right hprod _

private lemma ring_inverse_mem_shell_one_of_two_Z3 {ε x : ℤ_[3]} {l : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hx : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2)) :
    Ring.inverse x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1)) (l + 2) := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hx_ball : x ∈ padicBall 3 ε 1 := by
    have hv := enatVal_sub_eq_of_mem_shell_ball_Z3 (i := 1) (by simpa using hx)
    rw [mem_padicBall_iff_enatVal, hv]
    exact_mod_cast (by omega : 1 ≤ l + 1)
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx_ball
  rcases mem_padicBall_iff_exists.mp hx with ⟨q, rfl⟩
  simp only [Nat.cast_ofNat] at hux ⊢
  have hprod : (3 : ℤ_[3]) ^ (l + 2) ∣
      1 - (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * q) *
        (ε + (3 : ℤ_[3]) ^ (l + 1)) := by
    have hexp : 1 - (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * q) *
          (ε + (3 : ℤ_[3]) ^ (l + 1)) =
        (3 : ℤ_[3]) ^ (l + 2) * (-ε - q * (ε + (3 : ℤ_[3]) ^ (l + 1))) -
          (3 : ℤ_[3]) ^ (2 * l + 2) * 2 := by
      rw [show l + 2 = (l + 1) + 1 by omega, pow_succ,
        show 2 * l + 2 = (l + 1) + (l + 1) by omega, pow_add]
      linear_combination -hε_sq
    rw [hexp]
    exact dvd_sub (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ_[3]) (by omega : l + 2 ≤ 2 * l + 2)) 2)
  rw [mem_padicBall_iff]
  simp only [Nat.cast_ofNat]
  have hmul : Ring.inverse (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * q) *
      (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * q) = 1 :=
    Ring.inverse_mul_cancel _ hux
  have hlin : Ring.inverse (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * q) -
        (ε + (3 : ℤ_[3]) ^ (l + 1)) =
      Ring.inverse (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * q) *
        (1 - (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * q) *
          (ε + (3 : ℤ_[3]) ^ (l + 1))) := by
    linear_combination (ε + (3 : ℤ_[3]) ^ (l + 1)) * hmul
  rw [hlin]
  exact dvd_mul_of_dvd_right hprod _

private lemma disjoint_shell_one_two_Z3 (ε : ℤ_[3]) (l : ℕ) :
    Disjoint (padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1)) (l + 2))
      (padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2)) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_padicBall_iff] at hx₁ hx₂
  have hdiff : (3 : ℤ_[3]) ^ (l + 2) ∣ (3 : ℤ_[3]) ^ (l + 1) := by
    convert dvd_sub hx₁ hx₂ using 1
    ring
  rw [show l + 2 = (l + 1) + 1 by omega, pow_succ] at hdiff
  have hdiff' : (3 : ℤ_[3]) ^ (l + 1) * 3 ∣ (3 : ℤ_[3]) ^ (l + 1) * 1 := by
    simpa [mul_one] using hdiff
  have h31 : (3 : ℤ_[3]) ∣ 1 :=
    (mul_dvd_mul_iff_left (pow_ne_zero (l + 1) (by simp : (3 : ℤ_[3]) ≠ 0))).mp hdiff'
  have h0 := (three_dvd_iff_toZMod_zero_mod2 1).mp h31
  simp at h0

private noncomputable def mod2Center (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1))) : ℤ_[3] :=
  ε + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])

private lemma mod2Center_mem_shell_one (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    mod2Center ε t l a ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1)) (l + 2) := by
  rw [mod2Center, mem_padicBall_iff]
  exact ⟨(a.val : ℤ_[3]), by ring⟩

private lemma padicBall_mod2Center_eq_punctured (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    padicBall 3 (mod2Center ε t l a) (t + l + 1) = puncturedSubballZ3 ε t l a 0 := by
  rw [puncturedSubballZ3_def, mod2Center]
  simp

private lemma isUnit_mod2Center {ε : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (t l : ℕ)
    (a : Fin (3 ^ (t - 1))) : IsUnit (mod2Center ε t l a) := by
  apply isUnit_of_mem_ball_sign_Z3 hε
  have hv := enatVal_sub_eq_of_mem_shell_ball_Z3 (i := 0)
    (by simpa using mod2Center_mem_shell_one ε t l a)
  rw [mem_padicBall_iff_enatVal, hv]
  exact_mod_cast (by omega : 1 ≤ l + 1)

private noncomputable def pairedSubballZ3 (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    Set ℤ_[3] :=
  padicBall 3 (mod2Center ε t l a) (t + l + 1) ∪
    padicBall 3 (Ring.inverse (mod2Center ε t l a)) (t + l + 1)

private lemma enatVal_sub_eq_of_mem_pairedSubballZ3 {ε x : ℤ_[3]} {t l : ℕ}
    (hε : ε = 1 ∨ ε = -1) (ht : 1 ≤ t) {a : Fin (3 ^ (t - 1))}
    (hx : x ∈ pairedSubballZ3 ε t l a) :
    PadicInt.enatVal (x - ε) = ((l + 1 : ℕ) : ℕ∞) := by
  rcases hx with hx1 | hx2
  · rw [padicBall_mod2Center_eq_punctured] at hx1
    exact enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hx1
  · have huc := isUnit_mod2Center hε t l a
    have hinv_shell : Ring.inverse (mod2Center ε t l a) ∈
        padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) :=
      ring_inverse_mem_shell_two_of_one_Z3 hε (mod2Center_mem_shell_one ε t l a)
    have hball_eq : padicBall 3 (Ring.inverse (mod2Center ε t l a)) (l + 2) =
        padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) :=
      padicBall_eq_of_mem hinv_shell
    have hx_l2 : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) :=
      hball_eq ▸ padicBall_anti (by omega : l + 2 ≤ t + l + 1) hx2
    exact enatVal_sub_eq_of_mem_shell_ball_Z3 (i := 1) (by simpa using hx_l2)

private lemma pairwise_disjoint_pairedSubballZ3 {ε : ℤ_[3]} {t : ℕ}
    (hε : ε = 1 ∨ ε = -1) (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (3 ^ (t - 1)) ↦
      Disjoint (pairedSubballZ3 ε t p.1 p.2) (pairedSubballZ3 ε t q.1 q.2)) := by
  rintro ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ hne
  dsimp only
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hl_eq : l₁ = l₂ := by
    have hv₁ := enatVal_sub_eq_of_mem_pairedSubballZ3 hε ht hx₁
    have hv₂ := enatVal_sub_eq_of_mem_pairedSubballZ3 hε ht hx₂
    have hsucc : l₁ + 1 = l₂ + 1 := by exact_mod_cast hv₁.symm.trans hv₂
    omega
  subst hl_eq
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (by subst h; rfl)
  have hne_p : (l₁, a₁, (0 : Fin 2)) ≠ (l₁, a₂, (0 : Fin 2)) := fun h ↦ by
    injection h with _ h2; injection h2 with ha _; exact ha_ne ha
  have hdisj_p := pairwise_disjoint_puncturedSubballZ3 ε ht hne_p
  have hx_ball : x ∈ padicBall 3 ε 1 := by
    rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_pairedSubballZ3 hε ht hx₁]
    exact_mod_cast (by omega : 1 ≤ l₁ + 1)
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx_ball
  rcases hx₁ with h₁ | h₁ <;> rcases hx₂ with h₂ | h₂
  · rw [padicBall_mod2Center_eq_punctured] at h₁ h₂
    exact Set.disjoint_left.mp hdisj_p h₁ h₂
  · have hx_s1 : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l₁ + 1)) (l₁ + 2) := by
      rw [← padicBall_eq_of_mem (mod2Center_mem_shell_one ε t l₁ a₁)]
      exact padicBall_anti (by omega : l₁ + 2 ≤ t + l₁ + 1) h₁
    have hx_s2 : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l₁ + 1) * 2) (l₁ + 2) := by
      rw [← padicBall_eq_of_mem
        (ring_inverse_mem_shell_two_of_one_Z3 hε (mod2Center_mem_shell_one ε t l₁ a₂))]
      exact padicBall_anti (by omega : l₁ + 2 ≤ t + l₁ + 1) h₂
    exact Set.disjoint_left.mp (disjoint_shell_one_two_Z3 ε l₁) hx_s1 hx_s2
  · have hx_s1 : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l₁ + 1)) (l₁ + 2) := by
      rw [← padicBall_eq_of_mem (mod2Center_mem_shell_one ε t l₁ a₂)]
      exact padicBall_anti (by omega : l₁ + 2 ≤ t + l₁ + 1) h₂
    have hx_s2 : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l₁ + 1) * 2) (l₁ + 2) := by
      rw [← padicBall_eq_of_mem
        (ring_inverse_mem_shell_two_of_one_Z3 hε (mod2Center_mem_shell_one ε t l₁ a₁))]
      exact padicBall_anti (by omega : l₁ + 2 ≤ t + l₁ + 1) h₁
    exact Set.disjoint_left.mp (disjoint_shell_one_two_Z3 ε l₁) hx_s1 hx_s2
  · rw [mem_padicBall_ring_inverse_iff_Z3 hux (isUnit_mod2Center hε t l₁ a₁),
      padicBall_mod2Center_eq_punctured] at h₁
    rw [mem_padicBall_ring_inverse_iff_Z3 hux (isUnit_mod2Center hε t l₁ a₂),
      padicBall_mod2Center_eq_punctured] at h₂
    exact Set.disjoint_left.mp hdisj_p h₁ h₂

private lemma biUnion_pairedSubballZ3 {ε : ℤ_[3]} {t : ℕ}
    (hε : ε = 1 ∨ ε = -1) (ht : 1 ≤ t) :
    (⋃ idx : ℕ × Fin (3 ^ (t - 1)), pairedSubballZ3 ε t idx.1 idx.2) =
      padicBall 3 ε 1 \ {ε} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxB, hxne⟩ ↦ ?_)
  · rcases Set.mem_iUnion.mp hx with ⟨⟨l, a⟩, hxa⟩
    have hv := enatVal_sub_eq_of_mem_pairedSubballZ3 hε ht hxa
    refine ⟨?_, fun hxε ↦ ?_⟩
    · rw [mem_padicBall_iff_enatVal, hv]; exact_mod_cast (by omega : 1 ≤ l + 1)
    · rw [Set.mem_singleton_iff] at hxε
      rw [hxε, sub_self, PadicInt.enatVal_zero] at hv
      exact ENat.natCast_ne_top _ hv.symm
  · have hmem : x ∈ padicBall 3 ε 1 \ {ε} := ⟨hxB, hxne⟩
    rw [← biUnion_puncturedSubballZ3 ε ht, Set.mem_iUnion] at hmem
    rcases hmem with ⟨l, hmem⟩
    rw [Set.mem_iUnion] at hmem
    rcases hmem with ⟨a, hmem⟩
    rw [Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, hxi⟩
    fin_cases i
    · refine Set.mem_iUnion.mpr ⟨(l, a), Or.inl ?_⟩
      rwa [padicBall_mod2Center_eq_punctured]
    · have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hxB
      have hinv_ball : Ring.inverse x ∈ padicBall 3 ε 1 := ring_inverse_mem_ball_sign_Z3 hε hxB
      have hv_inv : PadicInt.enatVal (Ring.inverse x - ε) = ((l + 1 : ℕ) : ℕ∞) := by
        rw [enatVal_ring_inverse_sub_sign_Z3 hε hxB]
        exact enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hxi
      have hinv_ne : Ring.inverse x ≠ ε := fun h ↦ by
        rw [h, sub_self, PadicInt.enatVal_zero] at hv_inv
        exact ENat.natCast_ne_top _ hv_inv.symm
      have hx_s2 : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) := by
        have hc2 : ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]) ∈
            padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) := by
          rw [mem_padicBall_iff]; exact ⟨(a.val : ℤ_[3]), by ring⟩
        rw [← padicBall_eq_of_mem hc2]
        have hxi' : x ∈ padicBall 3
            (ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
            (t + l + 1) := by
          rw [puncturedSubballZ3_def] at hxi; simpa using hxi
        exact padicBall_anti (by omega : l + 2 ≤ t + l + 1) hxi'
      have hinv_s1 : Ring.inverse x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1)) (l + 2) :=
        ring_inverse_mem_shell_one_of_two_Z3 hε hx_s2
      have hinv_mem : Ring.inverse x ∈ padicBall 3 ε 1 \ {ε} := ⟨hinv_ball, hinv_ne⟩
      rw [← biUnion_puncturedSubballZ3 ε ht, Set.mem_iUnion] at hinv_mem
      rcases hinv_mem with ⟨l', hinv_mem⟩
      rw [Set.mem_iUnion] at hinv_mem
      rcases hinv_mem with ⟨a', hinv_mem⟩
      rw [Set.mem_iUnion] at hinv_mem
      rcases hinv_mem with ⟨i', hinv_sub⟩
      have hl' : l' = l := by
        have hv' := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hinv_sub
        have hsucc : l' + 1 = l + 1 := by exact_mod_cast hv'.symm.trans hv_inv
        omega
      subst l'
      have hi'0 : i' = 0 := by
        fin_cases i'
        · rfl
        · exfalso
          have hc2 : ε + (3 : ℤ_[3]) ^ (l + 1) * 2 + (3 : ℤ_[3]) ^ (l + 2) * (a'.val : ℤ_[3]) ∈
              padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) := by
            rw [mem_padicBall_iff]; exact ⟨(a'.val : ℤ_[3]), by ring⟩
          have hinv_s2 : Ring.inverse x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * 2) (l + 2) := by
            rw [← padicBall_eq_of_mem hc2]
            rw [puncturedSubballZ3_def] at hinv_sub
            exact padicBall_anti (by omega : l + 2 ≤ t + l + 1) (by simpa using hinv_sub)
          exact Set.disjoint_left.mp (disjoint_shell_one_two_Z3 ε l) hinv_s1 hinv_s2
      subst hi'0
      rw [← padicBall_mod2Center_eq_punctured,
        ← mem_padicBall_ring_inverse_iff_Z3 hux (isUnit_mod2Center hε t l a')] at hinv_sub
      exact Set.mem_iUnion.mpr ⟨(l, a'), Or.inr hinv_sub⟩

private lemma enatVal_pow_m_sub_ring_inverse_mod3_eq_2 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 2)
    {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm1 : ε ^ (m + 1) = 1)
    (hx : x ∈ padicBall 3 ε 1) (hxne : x ≠ ε) :
    PadicInt.enatVal (x ^ m - Ring.inverse x) =
      PadicInt.enatVal (x - ε) + (padicValNat 3 (m + 1) : ℕ∞) := by
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx
  rcases exists_pow_three_mul_not_dvd_of_ne_zero (by omega : m + 1 ≠ 0) with ⟨k, hk_eq, hk3⟩
  rw [hk_eq] at hεm1
  have hfac : x * (x ^ m - Ring.inverse x) = x ^ (3 ^ padicValNat 3 (m + 1) * k) - 1 := by
    rw [← hk_eq, mul_sub, ← pow_succ', Ring.mul_inverse_cancel x hux]
  have hv := congrArg PadicInt.enatVal hfac
  rw [PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z3 hux, zero_add] at hv
  rw [hv]
  exact enatVal_pow_sub_one_of_sign_Z3 hε hx hxne hk3 hεm1

private lemma enatVal_pow_m_sq_sub_self_mod3_eq_2 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 2)
    {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm1 : ε ^ (m + 1) = 1)
    (hx : x ∈ padicBall 3 ε 1) (hxne : x ≠ ε) :
    PadicInt.enatVal (x ^ (m ^ 2) - x) =
      PadicInt.enatVal (x - ε) + (padicValNat 3 (m + 1) : ℕ∞) := by
  rcases exists_pow_three_mul_not_dvd_of_ne_zero (by omega : m + 1 ≠ 0) with ⟨k, hk_eq, hk3⟩
  have hm1_ndvd : ¬ 3 ∣ (m - 1) := by omega
  have hk2_ndvd : ¬ 3 ∣ (k * (m - 1)) := fun h ↦ by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h1 | h2
    · exact hk3 h1
    · exact hm1_ndvd h2
  have hmsq : m ^ 2 = 3 ^ padicValNat 3 (m + 1) * (k * (m - 1)) + 1 := by
    have h1 : (m + 1) * (m - 1) = 3 ^ padicValNat 3 (m + 1) * (k * (m - 1)) := by
      conv_lhs => rw [hk_eq]
      rw [mul_assoc]
    zify [(by omega : 1 ≤ m)] at h1 ⊢
    linear_combination h1
  have hε2 : ε ^ (3 ^ padicValNat 3 (m + 1) * (k * (m - 1))) = 1 := by
    rw [← mul_assoc]
    conv_lhs => rw [← hk_eq]
    rw [pow_mul, hεm1, one_pow]
  conv_lhs => rw [hmsq]
  exact enatVal_pow_succ_sub_self_Z3 hε hx hxne hk2_ndvd hε2

private lemma enatVal_pow_m_sub_self_mod3_eq_2 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 2)
    {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm1 : ε ^ (m + 1) = 1)
    (hx : x ∈ padicBall 3 ε 1) (hxne : x ≠ ε) :
    PadicInt.enatVal (x ^ m - x) = PadicInt.enatVal (x - ε) := by
  have ht1 : 1 ≤ padicValNat 3 (m + 1) := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hxplus_u : IsUnit (x + ε) := by
    by_contra hnu
    have h0 := (three_dvd_iff_toZMod_zero_mod2 _).mp (PadicInt.not_isUnit_iff_dvd.mp hnu)
    rw [map_add, mem_padicBall_three_one_iff_toZMod.mp hx] at h0
    rcases hε with rfl | rfl
    · rw [map_one] at h0; exact (by decide : (1 : ZMod 3) + 1 ≠ 0) h0
    · rw [map_neg, map_one] at h0; exact (by decide : (-1 : ZMod 3) + (-1) ≠ 0) h0
  have hinv_sub : PadicInt.enatVal (Ring.inverse x - x) = PadicInt.enatVal (x - ε) := by
    have hfac : x * (Ring.inverse x - x) = -(x + ε) * (x - ε) := by
      have hmul : x * Ring.inverse x = 1 := Ring.mul_inverse_cancel x hux
      linear_combination hmul - hε_sq
    have hv := congrArg PadicInt.enatVal hfac
    rw [PadicInt.enatVal_mul, PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z3 hux,
      enatVal_eq_zero_of_isUnit_Z3 hxplus_u.neg, zero_add, zero_add] at hv
    exact hv
  have hne_top : PadicInt.enatVal (x - ε) ≠ ⊤ :=
    (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne)
  have hlt : PadicInt.enatVal (Ring.inverse x - x) <
      PadicInt.enatVal (x ^ m - Ring.inverse x) := by
    rw [hinv_sub, enatVal_pow_m_sub_ring_inverse_mod3_eq_2 hm hm3 hε hεm1 hx hxne]
    cases hv : PadicInt.enatVal (x - ε) with
    | top => exact False.elim (hne_top hv)
    | coe r =>
      rw [← Nat.cast_add]
      exact Nat.cast_lt.mpr (by omega)
  rw [show x ^ m - x = (Ring.inverse x - x) + (x ^ m - Ring.inverse x) by ring,
    PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hinv_sub]

private lemma cycleCylinder_pair_toZModPow_Z3 (L : ℕ) (c₁ c₂ : ℤ_[3]) :
    cycleCylinder L {PadicInt.toZModPow L c₁, PadicInt.toZModPow L c₂} =
      padicBall 3 c₁ L ∪ padicBall 3 c₂ L := by
  ext x
  rw [mem_cycleCylinder_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
    mem_padicBall_iff_toZModPow, mem_padicBall_iff_toZModPow]

private lemma growsAtLevel_pair_of_enatVal_mod3_eq_2 {m L : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 2)
    (hL : 1 ≤ L) {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm1 : ε ^ (m + 1) = 1)
    (hx : x ∈ padicBall 3 ε 1) (hxne : x ≠ ε)
    (hv : PadicInt.enatVal (x ^ (m ^ 2) - x) = (L : ℕ∞)) :
    let u := PadicInt.toZModPow L x
    let v := PadicInt.toZModPow L (Ring.inverse x)
    GrowsAtLevel (monomialPoly 3 m) L 2 {u, v} ∧
      evalModPow (monomialPoly 3 m) L u = v ∧
      evalModPow (monomialPoly 3 m) L v = u := by
  intro u v
  have ht1 : 1 ≤ padicValNat 3 (m + 1) := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hux : IsUnit x := isUnit_of_mem_ball_sign_Z3 hε hx
  have hv_inv : PadicInt.enatVal (x ^ m - Ring.inverse x) = (L : ℕ∞) := by
    rw [enatVal_pow_m_sub_ring_inverse_mod3_eq_2 hm hm3 hε hεm1 hx hxne,
      ← enatVal_pow_m_sq_sub_self_mod3_eq_2 hm hm3 hε hεm1 hx hxne, hv]
  have hdvd_inv : (3 : ℤ_[3]) ^ L ∣ x ^ m - Ring.inverse x :=
    (enatVal_eq_natCast_iff_dvd_Z3.mp hv_inv).1
  rcases enatVal_eq_natCast_iff_dvd_Z3.mp hv with ⟨hdvd_sq, hndvd_sq⟩
  have hfu : evalModPow (monomialPoly 3 m) L u = v := by
    dsimp only [u, v]
    rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply]
    exact ((toZModPow_three_eq_iff_sub_mod2 L).mpr hdvd_inv).symm
  have hfv : evalModPow (monomialPoly 3 m) L v = u := by
    rw [← hfu]
    dsimp only [u]
    rw [evalModPow_toZModPow, evalModPow_toZModPow, eval_monomialPoly_apply,
      eval_monomialPoly_apply, monomialMap_apply, monomialMap_apply, ← pow_mul, ← sq]
    exact ((toZModPow_three_eq_iff_sub_mod2 L).mpr hdvd_sq).symm
  have huv_ne : u ≠ v := fun huv ↦ by
    have hdv_fx : (3 : ℤ_[3]) ^ L ∣ x ^ m - x := by
      have hfu_eq : PadicInt.toZModPow L x = PadicInt.toZModPow L (x ^ m) := by
        simpa [u, evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply] using
          huv.trans hfu.symm
      exact (toZModPow_three_eq_iff_sub_mod2 L).mp hfu_eq
    have hle : (L : ℕ∞) ≤ PadicInt.enatVal (x ^ m - x) :=
      (three_pow_dvd_iff_le_val_mod2 L _).mp hdv_fx
    rw [enatVal_pow_m_sub_self_mod3_eq_2 hm hm3 hε hεm1 hx hxne] at hle
    have hveq := enatVal_pow_m_sq_sub_self_mod3_eq_2 hm hm3 hε hεm1 hx hxne
    rw [hv] at hveq
    have hne_top : PadicInt.enatVal (x - ε) ≠ ⊤ :=
      (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne)
    cases hr : PadicInt.enatVal (x - ε) with
    | top => exact hne_top hr
    | coe r =>
      rw [hr] at hle hveq
      have h1 : L ≤ r := Nat.cast_le.mp hle
      have h2 : L = r + padicValNat 3 (m + 1) := by exact_mod_cast hveq
      omega
  have hcyc : IsCycleAtLevel (monomialPoly 3 m) L 2 {u, v} :=
    isCycleAtLevel_pair_iff.mpr ⟨hL, huv_ne, hfu, hfv⟩
  refine ⟨?_, hfu, hfv⟩
  rw [growsAtLevel_iff_exists]
  refine ⟨hcyc, x, by simp [u], ?_, ?_⟩
  · have hmult : cycleMultiplier (monomialPoly 3 m) 2 x =
        (m : ℤ_[3]) ^ 2 * (x ^ (m + 1)) ^ (m - 1) := by
      rw [cycleMultiplier_two, eval_derivative_monomialPoly, eval_derivative_monomialPoly,
        eval_monomialPoly_apply, monomialMap_apply, ← pow_mul, mul_comm m (m - 1)]
      calc (m : ℤ_[3]) * x ^ (m - 1) * ((m : ℤ_[3]) * x ^ ((m - 1) * m))
        _ = (m : ℤ_[3]) ^ 2 * (x ^ (m - 1) * x ^ ((m - 1) * m)) := by ring
        _ = (m : ℤ_[3]) ^ 2 * x ^ ((m - 1) + (m - 1) * m) := by rw [pow_add]
        _ = (m : ℤ_[3]) ^ 2 * (x ^ (m + 1)) ^ (m - 1) := by
          rw [← pow_mul, show (m - 1) + (m - 1) * m = (m + 1) * (m - 1) by ring]
    rw [hmult, map_mul, map_pow, map_pow, map_pow, map_natCast,
      mem_padicBall_three_one_iff_toZMod.mp hx, ← map_pow, hεm1, map_one, one_pow, mul_one,
      ← ZMod.natCast_mod m 3, hm3]
    decide
  · intro h0
    apply hndvd_sq
    have h3 : (3 : ℤ_[3]) ∣ cycleShift (monomialPoly 3 m) L 2 x :=
      (three_dvd_iff_toZMod_zero_mod2 _).mpr h0
    have hmul := mul_dvd_mul_left ((3 : ℤ_[3]) ^ L) h3
    have hps := pow_mul_cycleShift hcyc (x := x) (by simp [u])
    simp only [Nat.cast_ofNat, eval_monomialPoly, monomialMap_iterate] at hps
    rwa [← pow_succ, hps] at hmul

private lemma isLiftAtLevel_growsForever_mod3_eq_2 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 2)
    {ε : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm1 : ε ^ (m + 1) = 1) (l : ℕ) :
    let t := padicValNat 3 (m + 1)
    let c₁ : ZMod (3 ^ (l + 2)) := PadicInt.toZModPow (l + 2) (ε + (3 : ℤ_[3]) ^ (l + 1))
    let c₂ : ZMod (3 ^ (l + 2)) := PadicInt.toZModPow (l + 2) (ε + (3 : ℤ_[3]) ^ (l + 1) * 2)
    ∀ (k' : ℕ) (τ : Finset (ZMod (3 ^ (t + l + 1)))),
      IsLiftAtLevel (monomialPoly 3 m) (l + 2) (t + l + 1) {c₁, c₂} k' τ →
        k' = 2 ∧ GrowsForeverFromLevel (monomialPoly 3 m) (t + l + 1) 2 τ := by
  intro t c₁ c₂ k' τ ⟨hle, hcyc, him⟩
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  rcases hcyc.nonempty with ⟨y, hyτ⟩
  rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 3) (t + l + 1)) y with ⟨x, rfl⟩
  have hproj : PadicInt.toZModPow (l + 2) x = c₁ ∨ PadicInt.toZModPow (l + 2) x = c₂ := by
    have hmem : ZMod.castHom (pow_dvd_pow 3 hle) (ZMod (3 ^ (l + 2)))
        (PadicInt.toZModPow (t + l + 1) x) ∈ ({c₁, c₂} : Finset (ZMod (3 ^ (l + 2)))) :=
      him ▸ Finset.mem_image_of_mem _ hyτ
    rw [Finset.mem_insert, Finset.mem_singleton, ZMod.castHom_apply,
      PadicInt.cast_toZModPow (l + 2) (t + l + 1) hle] at hmem
    exact hmem
  have hv_x : PadicInt.enatVal (x - ε) = ((l + 1 : ℕ) : ℕ∞) := by
    rcases hproj with h1 | h2
    · exact enatVal_sub_eq_of_mem_shell_ball_Z3 (i := 0)
        (by simpa using mem_padicBall_iff_toZModPow.mpr h1)
    · exact enatVal_sub_eq_of_mem_shell_ball_Z3 (i := 1)
        (by simpa using mem_padicBall_iff_toZModPow.mpr h2)
  have hx_ball : x ∈ padicBall 3 ε 1 := by
    rw [mem_padicBall_iff_enatVal, hv_x]; exact_mod_cast (by omega : 1 ≤ l + 1)
  have hxne : x ≠ ε := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_x
    exact ENat.natCast_ne_top _ hv_x.symm
  have hv_sq : PadicInt.enatVal (x ^ (m ^ 2) - x) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_pow_m_sq_sub_self_mod3_eq_2 hm hm3 hε hεm1 hx_ball hxne, hv_x, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  rcases growsAtLevel_pair_of_enatVal_mod3_eq_2 hm hm3 (by omega) hε hεm1 hx_ball hxne hv_sq
    with ⟨hg, hfu, hfv⟩
  have hmin_y : Function.minimalPeriod (evalModPow (monomialPoly 3 m) (t + l + 1))
      (PadicInt.toZModPow (t + l + 1) x) = 2 :=
    hg.1.minimalPeriod_eq (by simp)
  have hk'2 : k' = 2 := (hcyc.minimalPeriod_eq hyτ).symm.trans hmin_y
  subst hk'2
  have hτ_eq : τ = {PadicInt.toZModPow (t + l + 1) x,
      PadicInt.toZModPow (t + l + 1) (Ring.inverse x)} := by
    have h1 := (hcyc.forall_mem _ hyτ).2.2
    have h2 := (hg.1.forall_mem (PadicInt.toZModPow (t + l + 1) x) (by simp)).2.2
    exact h1.trans h2.symm
  subst hτ_eq
  exact ⟨rfl, growsForeverFromLevel_of_growsAtLevel le_rfl (by omega : 2 ≤ t + l + 1) hg⟩

private noncomputable def pairCycleZ3 (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    Finset (ZMod (3 ^ (t + l + 1))) :=
  {PadicInt.toZModPow (t + l + 1) (mod2Center ε t l a),
    PadicInt.toZModPow (t + l + 1) (Ring.inverse (mod2Center ε t l a))}

private lemma growsAtLevel_two_of_pairCycleZ3 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 2)
    {ε : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm1 : ε ^ (m + 1) = 1) (l : ℕ)
    (a : Fin (3 ^ (padicValNat 3 (m + 1) - 1))) :
    let t := padicValNat 3 (m + 1)
    GrowsAtLevel (monomialPoly 3 m) (t + l + 1) 2 (pairCycleZ3 ε t l a) := by
  intro t
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  let c := mod2Center ε t l a
  have hv_c : PadicInt.enatVal (c - ε) = ((l + 1 : ℕ) : ℕ∞) :=
    enatVal_sub_eq_of_mem_shell_ball_Z3 (i := 0) (by simpa using mod2Center_mem_shell_one ε t l a)
  have hc_ball : c ∈ padicBall 3 ε 1 := by
    rw [mem_padicBall_iff_enatVal, hv_c]; exact_mod_cast (by omega : 1 ≤ l + 1)
  have hc_ne : c ≠ ε := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_c
    exact ENat.natCast_ne_top _ hv_c.symm
  have hv_sq : PadicInt.enatVal (c ^ (m ^ 2) - c) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_pow_m_sq_sub_self_mod3_eq_2 hm hm3 hε hεm1 hc_ball hc_ne, hv_c, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  exact (growsAtLevel_pair_of_enatVal_mod3_eq_2 hm hm3 (by omega) hε hεm1 hc_ball hc_ne hv_sq).1

private lemma exists_pairCycleZ3_of_growsAtLevel_two {m l : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 2)
    {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm1 : ε ^ (m + 1) = 1)
    {σ : Finset (ZMod (3 ^ (padicValNat 3 (m + 1) + l + 1)))}
    (hx_ball : x ∈ padicBall 3 ε 1)
    (hx_cyl : x ∈ cycleCylinder (padicValNat 3 (m + 1) + l + 1) σ)
    (hg : GrowsAtLevel (monomialPoly 3 m) (padicValNat 3 (m + 1) + l + 1) 2 σ) :
    let t := padicValNat 3 (m + 1)
    ∃ a : Fin (3 ^ (t - 1)), σ = pairCycleZ3 ε t l a := by
  intro t
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hb0 : PadicInt.toZMod (cycleShift (monomialPoly 3 m) (t + l + 1) 2 x) ≠ 0 :=
    (hg.2 x hx_cyl).2
  have hval_b : cycleValB (monomialPoly 3 m) (t + l + 1) 2 x = 0 :=
    enatVal_eq_natCast_iff_dvd_Z3.mpr ⟨by simp, by
      simpa [three_dvd_iff_toZMod_zero_mod2] using hb0⟩
  have hv_sq : PadicInt.enatVal (x ^ (m ^ 2) - x) = ((t + l + 1 : ℕ) : ℕ∞) := by
    have h := enatVal_iterate_sub_eq_add_cycleValB hg.1 hx_cyl
    rw [hval_b, add_zero, eval_monomialPoly, monomialMap_iterate] at h
    exact h
  have hxne : x ≠ ε := fun hxeq ↦ by
    have hfix2 : x ^ (m ^ 2) = x := by
      have hmsq : m ^ 2 = (m + 1) * (m - 1) + 1 := by
        zify [(by omega : 1 ≤ m)]; ring
      rw [hxeq, hmsq, pow_succ', pow_mul, hεm1, one_pow, mul_one]
    rw [hfix2, sub_self, PadicInt.enatVal_zero] at hv_sq
    exact ENat.natCast_ne_top _ hv_sq.symm
  have hx_mem : x ∈ padicBall 3 ε 1 \ {ε} := ⟨hx_ball, hxne⟩
  rw [← biUnion_pairedSubballZ3 hε ht1, Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨⟨l', a⟩, hxa⟩
  have hv_sub := enatVal_sub_eq_of_mem_pairedSubballZ3 hε ht1 hxa
  have hveq : PadicInt.enatVal (x ^ (m ^ 2) - x) = ((l' + 1 + t : ℕ) : ℕ∞) := by
    rw [enatVal_pow_m_sq_sub_self_mod3_eq_2 hm hm3 hε hεm1 hx_ball hxne, hv_sub, ← Nat.cast_add]
  have hl' : l' = l := by
    have hcast : l' + 1 + t = t + l + 1 := by exact_mod_cast hveq.symm.trans hv_sq
    omega
  subst l'
  refine ⟨a, ?_⟩
  have hg_a := growsAtLevel_two_of_pairCycleZ3 hm hm3 hε hεm1 l a
  have hx_in_pair : PadicInt.toZModPow (t + l + 1) x ∈ pairCycleZ3 ε t l a := by
    change x ∈ cycleCylinder (t + l + 1) (pairCycleZ3 ε t l a)
    rw [pairCycleZ3, cycleCylinder_pair_toZModPow_Z3]
    exact hxa
  rcases hg.1.eq_or_disjoint hg_a.1 with ⟨heq, _⟩ | hdisj
  · exact heq
  · exact False.elim (Finset.disjoint_left.mp hdisj hx_cyl hx_in_pair)

end ModThreeTwoHelpers

/-! ### 2. Propositions for $m \equiv 2, 5 \pmod 6$ -/

section PropModThreeTwo

/-- For $m \ge 2$ with $m \equiv 2 \pmod 6$ and $t = \nu_3(m + 1)$, we have $t \ge 1$, the monomial
polynomial $X^m$ has exactly $3^{t - 1}$ growing $2$-cycles at every level $L \ge t + 1$, and
every lift at level $t + l + 1$ of $\{1 + 3^{l+1}, 1 + 2 \cdot 3^{l+1}\}$ has length $2$ and
grows forever. -/
theorem prop_Z3_mod6_eq_2 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 2) :
    let t := padicValNat 3 (m + 1)
    1 ≤ t ∧
    (∀ L : ℕ, t + 1 ≤ L →
      {σ : Finset (ZMod (3 ^ L)) | GrowsAtLevel (monomialPoly 3 m) L 2 σ}.ncard =
        3 ^ (t - 1)) ∧
    (∀ l : ℕ,
      let c₁ : ZMod (3 ^ (l + 2)) := PadicInt.toZModPow (l + 2) (1 + (3 : ℤ_[3]) ^ (l + 1))
      let c₂ : ZMod (3 ^ (l + 2)) := PadicInt.toZModPow (l + 2) (1 + (3 : ℤ_[3]) ^ (l + 1) * 2)
      ∀ (k' : ℕ) (τ : Finset (ZMod (3 ^ (t + l + 1)))),
        IsLiftAtLevel (monomialPoly 3 m) (l + 2) (t + l + 1) {c₁, c₂} k' τ →
          k' = 2 ∧ GrowsForeverFromLevel (monomialPoly 3 m) (t + l + 1) 2 τ) := by
  intro t
  have hm3 : m % 3 = 2 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hmsq_even : Even (m ^ 2) := by
    refine ⟨m * (m / 2), ?_⟩
    have h2 : m = 2 * (m / 2) := by omega
    nlinarith
  refine ⟨ht1, fun L hL ↦ ?_, fun l ↦
    isLiftAtLevel_growsForever_mod3_eq_2 hm hm3 (Or.inl rfl) (one_pow _) l⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  let φ : Fin (3 ^ (t - 1)) → Finset (ZMod (3 ^ (t + l + 1))) := fun a ↦ pairCycleZ3 1 t l a
  have hset : {σ : Finset (ZMod (3 ^ (t + l + 1))) |
      GrowsAtLevel (monomialPoly 3 m) (t + l + 1) 2 σ} = Set.range φ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range, φ]
    constructor
    · intro hg
      rcases hg.1.nonempty with ⟨u, hu⟩
      rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 3) (t + l + 1)) u with ⟨x, rfl⟩
      have hx_cyl : x ∈ cycleCylinder (t + l + 1) σ := hu
      have ha1 := (hg.2 x hx_cyl).1
      have hx_ne0 : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
        rw [cycleMultiplier_two, eval_derivative_monomialPoly, map_mul, map_mul, map_pow, hx0,
          zero_pow (by omega : m - 1 ≠ 0), mul_zero, zero_mul] at ha1
        exact zero_ne_one ha1
      have hx_ball : x ∈ padicBall 3 1 1 := by
        rcases zmod_three_cases (PadicInt.toZMod x) with h0 | h1 | hn1
        · exact False.elim (hx_ne0 h0)
        · rw [mem_padicBall_three_one_iff_toZMod, map_one]; exact h1
        · exfalso
          have hdvd : (3 : ℤ_[3]) ^ (t + l + 1) ∣ x ^ (m ^ 2) - x := by
            have h := dvd_iterate_sub_of_mem_cycleCylinder hg.1 hx_cyl
            rw [eval_monomialPoly, monomialMap_iterate] at h
            simpa using h
          have hdvd1 : (3 : ℤ_[3]) ∣ x ^ (m ^ 2) - x :=
            (dvd_pow_self (3 : ℤ_[3]) (by omega)).trans hdvd
          have h0 := (three_dvd_iff_toZMod_zero_mod2 _).mp hdvd1
          rw [map_sub, map_pow, hn1, hmsq_even.neg_one_pow] at h0
          exact (by decide : (1 : ZMod 3) - (-1) ≠ 0) h0
      rcases exists_pairCycleZ3_of_growsAtLevel_two hm hm3 (Or.inl rfl) (one_pow _) hx_ball
        hx_cyl hg with ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact growsAtLevel_two_of_pairCycleZ3 hm hm3 (Or.inl rfl) (one_pow _) l a
  have hinj : Function.Injective φ := fun a₁ a₂ hφ ↦ by
    by_contra hne
    have hcyl : pairedSubballZ3 1 t l a₁ = pairedSubballZ3 1 t l a₂ := by
      dsimp only [pairedSubballZ3]
      rw [← cycleCylinder_pair_toZModPow_Z3, ← cycleCylinder_pair_toZModPow_Z3]
      exact congrArg (cycleCylinder (t + l + 1)) hφ
    have hne' : (l, a₁) ≠ (l, a₂) := fun h ↦ by injection h with _ ha; exact hne ha
    have hmem : mod2Center 1 t l a₁ ∈ pairedSubballZ3 1 t l a₁ :=
      Or.inl (center_mem_padicBall 3 _ _)
    exact Set.disjoint_left.mp (pairwise_disjoint_pairedSubballZ3 (Or.inl rfl) ht1 hne')
      hmem (hcyl ▸ hmem)
  rw [hset, Set.ncard_range_of_injective hinj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For $m \ge 2$ with $m \equiv 5 \pmod 6$ and $t = \nu_3(m + 1)$, we have $t \ge 1$, the monomial
polynomial $X^m$ has exactly $2 \cdot 3^{t - 1}$ growing $2$-cycles at every level $L \ge t + 1$,
and every lift at level $t + l + 1$ of $\{\pm 1 + 3^{l+1}, \pm 1 + 2 \cdot 3^{l+1}\}$ has length
$2$ and grows forever. -/
theorem prop_Z3_mod6_eq_5 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 5) :
    let t := padicValNat 3 (m + 1)
    1 ≤ t ∧
    (∀ L : ℕ, t + 1 ≤ L →
      {σ : Finset (ZMod (3 ^ L)) | GrowsAtLevel (monomialPoly 3 m) L 2 σ}.ncard =
        2 * 3 ^ (t - 1)) ∧
    (∀ (l : ℕ) (j : Fin 2),
      let c₁ : ZMod (3 ^ (l + 2)) :=
        PadicInt.toZModPow (l + 2) (signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1))
      let c₂ : ZMod (3 ^ (l + 2)) :=
        PadicInt.toZModPow (l + 2) (signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) * 2)
      ∀ (k' : ℕ) (τ : Finset (ZMod (3 ^ (t + l + 1)))),
        IsLiftAtLevel (monomialPoly 3 m) (l + 2) (t + l + 1) {c₁, c₂} k' τ →
          k' = 2 ∧ GrowsForeverFromLevel (monomialPoly 3 m) (t + l + 1) 2 τ) := by
  intro t
  have hm3 : m % 3 = 2 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hm1_even : Even (m + 1) := ⟨(m + 1) / 2, by omega⟩
  have hsign_pow : ∀ j : Fin 2, (signUnitZ3 j) ^ (m + 1) = 1 := fun j ↦ by
    fin_cases j
    · simp
    · simpa using hm1_even.neg_one_pow
  refine ⟨ht1, fun L hL ↦ ?_, fun l j ↦
    isLiftAtLevel_growsForever_mod3_eq_2 hm hm3 (signUnitZ3_eq_one_or_neg_one j) (hsign_pow j) l⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  let φ : Fin (3 ^ (t - 1)) × Fin 2 → Finset (ZMod (3 ^ (t + l + 1))) :=
    fun p ↦ pairCycleZ3 (signUnitZ3 p.2) t l p.1
  have hset : {σ : Finset (ZMod (3 ^ (t + l + 1))) |
      GrowsAtLevel (monomialPoly 3 m) (t + l + 1) 2 σ} = Set.range φ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, φ]
    constructor
    · intro hg
      rcases hg.1.nonempty with ⟨u, hu⟩
      rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 3) (t + l + 1)) u with ⟨x, rfl⟩
      have hx_cyl : x ∈ cycleCylinder (t + l + 1) σ := hu
      have ha1 := (hg.2 x hx_cyl).1
      have hx_ne0 : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
        rw [cycleMultiplier_two, eval_derivative_monomialPoly, map_mul, map_mul, map_pow, hx0,
          zero_pow (by omega : m - 1 ≠ 0), mul_zero, zero_mul] at ha1
        exact zero_ne_one ha1
      have hj_ex : ∃ j : Fin 2, x ∈ padicBall 3 (signUnitZ3 j) 1 := by
        rcases zmod_three_cases (PadicInt.toZMod x) with h0 | h1 | hn1
        · exact False.elim (hx_ne0 h0)
        · exact ⟨0, by rw [mem_padicBall_three_one_iff_toZMod, signUnitZ3_zero, map_one]; exact h1⟩
        · exact ⟨1, by
            rw [mem_padicBall_three_one_iff_toZMod, signUnitZ3_one, map_neg, map_one]; exact hn1⟩
      rcases hj_ex with ⟨j, hx_ball⟩
      rcases exists_pairCycleZ3_of_growsAtLevel_two hm hm3 (signUnitZ3_eq_one_or_neg_one j)
        (hsign_pow j) hx_ball hx_cyl hg with ⟨a, rfl⟩
      exact ⟨a, j, rfl⟩
    · rintro ⟨a, j, rfl⟩
      exact growsAtLevel_two_of_pairCycleZ3 hm hm3 (signUnitZ3_eq_one_or_neg_one j)
        (hsign_pow j) l a
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hφ
    have hcyl : pairedSubballZ3 (signUnitZ3 j₁) t l a₁ =
        pairedSubballZ3 (signUnitZ3 j₂) t l a₂ := by
      dsimp only [pairedSubballZ3]
      rw [← cycleCylinder_pair_toZModPow_Z3, ← cycleCylinder_pair_toZModPow_Z3]
      exact congrArg (cycleCylinder (t + l + 1)) hφ
    let c₁ := mod2Center (signUnitZ3 j₁) t l a₁
    have hc₁_mem₁ : c₁ ∈ pairedSubballZ3 (signUnitZ3 j₁) t l a₁ :=
      Or.inl (center_mem_padicBall 3 _ _)
    have hc₁_mem₂ : c₁ ∈ pairedSubballZ3 (signUnitZ3 j₂) t l a₂ := hcyl ▸ hc₁_mem₁
    have hj_eq : j₁ = j₂ := by
      have hv₁ := enatVal_sub_eq_of_mem_pairedSubballZ3 (signUnitZ3_eq_one_or_neg_one j₁) ht1
        hc₁_mem₁
      have hv₂ := enatVal_sub_eq_of_mem_pairedSubballZ3 (signUnitZ3_eq_one_or_neg_one j₂) ht1
        hc₁_mem₂
      have hb₁ : c₁ ∈ padicBall 3 (signUnitZ3 j₁) 1 := by
        rw [mem_padicBall_iff_enatVal, hv₁]; exact_mod_cast (by omega : 1 ≤ l + 1)
      have hb₂ : c₁ ∈ padicBall 3 (signUnitZ3 j₂) 1 := by
        rw [mem_padicBall_iff_enatVal, hv₂]; exact_mod_cast (by omega : 1 ≤ l + 1)
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exact False.elim (Set.disjoint_left.mp disjoint_balls_Z3_1n1 hb₁ hb₂)
      · exact False.elim (Set.disjoint_right.mp disjoint_balls_Z3_1n1 hb₁ hb₂)
      · rfl
    subst hj_eq
    by_contra hne
    have hne' : (l, a₁) ≠ (l, a₂) := fun h ↦ by
      injection h with _ ha; exact hne (by subst ha; rfl)
    exact Set.disjoint_left.mp
      (pairwise_disjoint_pairedSubballZ3 (signUnitZ3_eq_one_or_neg_one j₁) ht1 hne')
      hc₁_mem₁ hc₁_mem₂
  rw [hset, Set.ncard_range_of_injective hinj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  ring

end PropModThreeTwo

/-! ### 3. Minimal Decompositions for $m \equiv 2, 5 \pmod 6$ -/

section ThmModThreeTwo

/-- Minimal component $M_{l,a} = (c + 3^{t+l+1}\mathbb{Z}_3) \cup (c^{-1} + 3^{t+l+1}\mathbb{Z}_3)$
(with $c = 1 + 3^{l+1} + 3^{l+2} a$) of $x \mapsto x^m$ on $\mathbb{Z}_3$ when $m \equiv 2 \pmod 6$
and $t = \nu_3(m + 1)$. -/
noncomputable def minCompZ3Mod6Eq2 (t l : ℕ) (a : Fin (3 ^ (t - 1))) : Set ℤ_[3] :=
  let c : ℤ_[3] := 1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])
  padicBall 3 c (t + l + 1) ∪ padicBall 3 (Ring.inverse c) (t + l + 1)

lemma minCompZ3Mod6Eq2_def (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    minCompZ3Mod6Eq2 t l a =
      let c : ℤ_[3] := 1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])
      padicBall 3 c (t + l + 1) ∪ padicBall 3 (Ring.inverse c) (t + l + 1) := rfl

private lemma minCompZ3Mod6Eq2_eq_paired (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    minCompZ3Mod6Eq2 t l a = pairedSubballZ3 1 t l a := rfl

/-- Every center $c = 1 + 3^{l+1} + 3^{l+2} a \in \mathbb{Z}_3$ appearing in `minCompZ3Mod6Eq2` is
a $3$-adic unit, ensuring `Ring.inverse c` is its genuine multiplicative inverse in
$\mathbb{Z}_3$. -/
theorem isUnit_center_minCompZ3Mod6Eq2 (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    IsUnit (1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])) :=
  isUnit_mod2Center (Or.inl rfl) t l a

/-- Explicit multiplicative-inverse identities $c \cdot c^{-1} = 1$ and $c^{-1} \cdot c = 1$ for
every center $c$ appearing in `minCompZ3Mod6Eq2`. -/
theorem mul_inverse_center_minCompZ3Mod6Eq2 (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    let c : ℤ_[3] := 1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])
    c * Ring.inverse c = 1 ∧ Ring.inverse c * c = 1 :=
  let hc := isUnit_center_minCompZ3Mod6Eq2 t l a
  ⟨Ring.mul_inverse_cancel _ hc, Ring.inverse_mul_cancel _ hc⟩

/-- Minimal component $M_{l,a,j} = (c + 3^{t+l+1}\mathbb{Z}_3) \cup (c^{-1} +
3^{t+l+1}\mathbb{Z}_3)$ (with $c = (-1)^j + 3^{l+1} + 3^{l+2} a$) of $x \mapsto x^m$ on
$\mathbb{Z}_3$ when $m \equiv 5 \pmod 6$ and $t = \nu_3(m + 1)$. -/
noncomputable def minCompZ3Mod6Eq5 (t l : ℕ) (a : Fin (3 ^ (t - 1))) (j : Fin 2) : Set ℤ_[3] :=
  let c : ℤ_[3] := signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])
  padicBall 3 c (t + l + 1) ∪ padicBall 3 (Ring.inverse c) (t + l + 1)

lemma minCompZ3Mod6Eq5_def (t l : ℕ) (a : Fin (3 ^ (t - 1))) (j : Fin 2) :
    minCompZ3Mod6Eq5 t l a j =
      let c : ℤ_[3] :=
        signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])
      padicBall 3 c (t + l + 1) ∪ padicBall 3 (Ring.inverse c) (t + l + 1) := rfl

@[simp, grind =]
lemma minCompZ3Mod6Eq5_zero (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    minCompZ3Mod6Eq5 t l a 0 =
      padicBall 3 (1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
        (t + l + 1) ∪
      padicBall 3
        (Ring.inverse (1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])))
        (t + l + 1) := by
  rw [minCompZ3Mod6Eq5_def, signUnitZ3_zero]

@[simp, grind =]
lemma minCompZ3Mod6Eq5_one (t l : ℕ) (a : Fin (3 ^ (t - 1))) :
    minCompZ3Mod6Eq5 t l a 1 =
      padicBall 3 (-1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
        (t + l + 1) ∪
      padicBall 3
        (Ring.inverse (-1 + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])))
        (t + l + 1) := by
  rw [minCompZ3Mod6Eq5_def, signUnitZ3_one]

private lemma minCompZ3Mod6Eq5_eq_paired (t l : ℕ) (a : Fin (3 ^ (t - 1))) (j : Fin 2) :
    minCompZ3Mod6Eq5 t l a j = pairedSubballZ3 (signUnitZ3 j) t l a := rfl

/-- Every center $c = (-1)^j + 3^{l+1} + 3^{l+2} a \in \mathbb{Z}_3$ appearing in
`minCompZ3Mod6Eq5` is a $3$-adic unit, ensuring `Ring.inverse c` is its genuine multiplicative
inverse in $\mathbb{Z}_3$. -/
theorem isUnit_center_minCompZ3Mod6Eq5 (t l : ℕ) (a : Fin (3 ^ (t - 1))) (j : Fin 2) :
    IsUnit (signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])) :=
  isUnit_mod2Center (signUnitZ3_eq_one_or_neg_one j) t l a

/-- Explicit multiplicative-inverse identities $c \cdot c^{-1} = 1$ and $c^{-1} \cdot c = 1$ for
every center $c$ appearing in `minCompZ3Mod6Eq5`. -/
theorem mul_inverse_center_minCompZ3Mod6Eq5 (t l : ℕ) (a : Fin (3 ^ (t - 1))) (j : Fin 2) :
    let c : ℤ_[3] :=
      signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])
    c * Ring.inverse c = 1 ∧ Ring.inverse c * c = 1 :=
  let hc := isUnit_center_minCompZ3Mod6Eq5 t l a j
  ⟨Ring.mul_inverse_cancel _ hc, Ring.inverse_mul_cancel _ hc⟩

private lemma biUnion_minCompZ3Mod6Eq5 {t : ℕ} (ht : 1 ≤ t) :
    (⋃ idx : ℕ × Fin (3 ^ (t - 1)) × Fin 2, minCompZ3Mod6Eq5 t idx.1 idx.2.1 idx.2.2) =
      (padicBall 3 1 1 \ {1}) ∪ (padicBall 3 (-1) 1 \ {-1}) := by
  rw [← biUnion_pairedSubballZ3 (Or.inl rfl) ht, ← biUnion_pairedSubballZ3 (Or.inr rfl) ht]
  ext x
  simp only [minCompZ3Mod6Eq5_eq_paired, Set.mem_iUnion, Set.mem_union, Prod.exists]
  constructor
  · rintro ⟨l, a, j, hx⟩
    fin_cases j
    · exact Or.inl ⟨l, a, by simpa using hx⟩
    · exact Or.inr ⟨l, a, by simpa using hx⟩
  · rintro (⟨l, a, hx⟩ | ⟨l, a, hx⟩)
    · exact ⟨l, a, 0, by simpa using hx⟩
    · exact ⟨l, a, 1, by simpa using hx⟩

private lemma pairwise_disjoint_minCompZ3Mod6Eq5 {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (3 ^ (t - 1)) × Fin 2 ↦
      Disjoint (minCompZ3Mod6Eq5 t p.1 p.2.1 p.2.2) (minCompZ3Mod6Eq5 t q.1 q.2.1 q.2.2)) := by
  rintro ⟨l₁, a₁, j₁⟩ ⟨l₂, a₂, j₂⟩ hne
  dsimp only
  rw [minCompZ3Mod6Eq5_eq_paired, minCompZ3Mod6Eq5_eq_paired]
  by_cases hj : j₁ = j₂
  · subst hj
    have hne' : (l₁, a₁) ≠ (l₂, a₂) := fun h ↦ by
      injection h with hl ha; exact hne (by subst hl ha; rfl)
    have hd := @pairwise_disjoint_pairedSubballZ3 (signUnitZ3 j₁) t
      (signUnitZ3_eq_one_or_neg_one j₁) ht (l₁, a₁) (l₂, a₂) hne'
    exact hd
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hb₁ : x ∈ padicBall 3 (signUnitZ3 j₁) 1 := by
      rw [mem_padicBall_iff_enatVal,
        enatVal_sub_eq_of_mem_pairedSubballZ3 (signUnitZ3_eq_one_or_neg_one j₁) ht hx₁]
      exact_mod_cast (by omega : 1 ≤ l₁ + 1)
    have hb₂ : x ∈ padicBall 3 (signUnitZ3 j₂) 1 := by
      rw [mem_padicBall_iff_enatVal,
        enatVal_sub_eq_of_mem_pairedSubballZ3 (signUnitZ3_eq_one_or_neg_one j₂) ht hx₂]
      exact_mod_cast (by omega : 1 ≤ l₂ + 1)
    fin_cases j₁ <;> fin_cases j₂
    · exact hj rfl
    · exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 hb₁ hb₂
    · exact Set.disjoint_right.mp disjoint_balls_Z3_1n1 hb₁ hb₂
    · exact hj rfl

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_3$ for $m \ge 2$ with
$m \equiv 2 \pmod 6$: with $t = \nu_3(m + 1)$, $\mathbb{Z}_3$ decomposes into the fixed-point set
$\{0, 1\}$, the pairwise-disjoint minimal two-ball unions `minCompZ3Mod6Eq2 t l a`, and the
attracting-basin remainder $(3\mathbb{Z}_3 \setminus \{0\}) \cup (2 + 3\mathbb{Z}_3)$, where
$3\mathbb{Z}_3$ is the attracting basin of $\{0\}$ and $2 + 3\mathbb{Z}_3$ lies in the attracting
basin of $1 + 3\mathbb{Z}_3$. -/
theorem thm_Z3_mod6_eq_2 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 2) :
    let t := padicValNat 3 (m + 1)
    IsMinimalDecomposition (monomialMap 3 m) ({0, 1} : Set ℤ_[3])
      (fun idx : ℕ × Fin (3 ^ (t - 1)) ↦ minCompZ3Mod6Eq2 t idx.1 idx.2)
      ((padicBall 3 0 1 \ {0}) ∪ padicBall 3 2 1) ∧
    {x : ℤ_[3] | Function.IsFixedPt (monomialMap 3 m) x} = {0, 1} ∧
    attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 ∧
    padicBall 3 2 1 ⊆ attractingBasin (monomialMap 3 m) (padicBall 3 1 1) := by
  classical
  intro t
  have hm3 : m % 3 = 2 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hm_even : Even m := ⟨m / 2, by omega⟩
  have hfix0 : Function.IsFixedPt (monomialMap 3 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 3 m) 1 := one_pow m
  have hbas0 : attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 :=
    attractingBasin_zero_Z3 hm
  have hbas21 : padicBall 3 2 1 ⊆ attractingBasin (monomialMap 3 m) (padicBall 3 1 1) := by
    intro x hx
    rw [padicBall_two_eq_neg_one_Z3] at hx
    exact mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 1) (mapsTo_monomialMap_ball_one_Z3 m)
      (by simpa using monomialMap_mem_ball_one_of_even_Z3 hm_even hx)
  let P : Set ℤ_[3] := {0, 1}
  let M : ℕ × Fin (3 ^ (t - 1)) → Set ℤ_[3] := fun idx ↦ minCompZ3Mod6Eq2 t idx.1 idx.2
  let B : Set ℤ_[3] := (padicBall 3 0 1 \ {0}) ∪ padicBall 3 2 1
  have hunionM : (⋃ idx, M idx) = padicBall 3 1 1 \ {1} :=
    biUnion_pairedSubballZ3 (Or.inl rfl) ht1
  have huniv : P ∪ (⋃ idx, M idx) ∪ B = Set.univ := by
    rw [hunionM, ← univ_eq_union_balls_Z3]
    ext x
    simp only [P, B, padicBall_two_eq_neg_one_Z3, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 3 0 1 := fun h ↦ h ▸ center_mem_padicBall 3 0 1
    have h1 : x = 1 → x ∈ padicBall 3 1 1 := fun h ↦ h ▸ center_mem_padicBall 3 1 1
    tauto
  have hPM : Disjoint P (⋃ idx, M idx) := by
    rw [hunionM, Set.disjoint_left]
    rintro x (rfl | rfl) ⟨hx1, hne1⟩
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 0 1) hx1
    · exact hne1 rfl
  have hPB : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) (⟨hx0, hne0⟩ | hx2)
    · exact hne0 rfl
    · rw [padicBall_two_eq_neg_one_Z3] at hx2
      exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 0 1) hx2
    · exact Set.disjoint_right.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 1 1) hx0
    · rw [padicBall_two_eq_neg_one_Z3] at hx2
      exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 1 1) hx2
  have hMB : Disjoint (⋃ idx, M idx) B := by
    rw [hunionM, Set.disjoint_left]
    rintro x ⟨hx1, _⟩ (⟨hx0, _⟩ | hx2)
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 hx0 hx1
    · rw [padicBall_two_eq_neg_one_Z3] at hx2
      exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 hx1 hx2
  have hMpair : Pairwise (fun p q ↦ Disjoint (M p) (M q)) :=
    pairwise_disjoint_pairedSubballZ3 (Or.inl rfl) ht1
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 3 m) y := by
    rintro y (rfl | rfl)
    exacts [hfix0, hfix1]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[3] × ℕ), M idx = ⋃ cl ∈ S, padicBall 3 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 3 m) (M idx) := by
    rintro ⟨l, a⟩
    let c := mod2Center 1 t l a
    have hg := growsAtLevel_two_of_pairCycleZ3 hm hm3 (Or.inl rfl) (one_pow _) l a
    have hmin : Dynamics.IsMinimalSubset (monomialMap 3 m) (M (l, a)) := by
      have h := isMinimalSubset_of_growsAtLevel le_rfl (by omega : 2 ≤ t + l + 1) hg
      rwa [eval_monomialPoly, pairCycleZ3, cycleCylinder_pair_toZModPow_Z3] at h
    exact ⟨(isClopen_padicBall 3 c (t + l + 1)).union
        (isClopen_padicBall 3 (Ring.inverse c) (t + l + 1)),
      ⟨{(c, t + l + 1), (Ring.inverse c, t + l + 1)}, by
        ext x; simp [M, minCompZ3Mod6Eq2_def, c, mod2Center]⟩,
      hmin⟩
  have hdec : IsMinimalDecomposition (monomialMap 3 m) P M B :=
    isMinimalDecomposition_of_components huniv hPM hPB hMB hMpair
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) hM
      (fun x hxB ↦ by
        rcases hxB with ⟨hx0, _⟩ | hx2
        · exact Or.inl ⟨0, by simp [P], by
            rw [range_iterate_of_isFixedPt_Z3 hfix0, hbas0]; exact hx0⟩
        · rw [padicBall_two_eq_neg_one_Z3] at hx2
          have hfx : monomialMap 3 m x ∈ padicBall 3 1 1 :=
            monomialMap_mem_ball_one_of_even_Z3 hm_even hx2
          by_cases hfx1 : monomialMap 3 m x = 1
          · refine Or.inl ⟨1, by simp [P], ?_⟩
            rw [range_iterate_of_isFixedPt_Z3 hfix1, preimage_subset_attractingBasin, hfx1]
            exact mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 0)
              (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy ⊢; rw [hy]; exact hfix1.eq) rfl
          · have hfx_mem : monomialMap 3 m x ∈ ⋃ idx, M idx := by
              rw [hunionM]; exact ⟨hfx, hfx1⟩
            rcases Set.mem_iUnion.mp hfx_mem with ⟨idx, hidx⟩
            exact Or.inr ⟨idx, mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 1)
              (hM idx).2.2.mapsTo (by simpa using hidx)⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z3 hdec hPfix, hbas0, hbas21⟩

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_3$ for $m \ge 2$ with
$m \equiv 5 \pmod 6$: with $t = \nu_3(m + 1)$, $\mathbb{Z}_3$ decomposes into the fixed-point set
$\{0, 1, -1\}$, the pairwise-disjoint minimal two-ball unions `minCompZ3Mod6Eq5 t l a j`, and the
attracting-basin remainder $3\mathbb{Z}_3 \setminus \{0\}$ of $\{0\}$. -/
theorem thm_Z3_mod6_eq_5 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 5) :
    let t := padicValNat 3 (m + 1)
    IsMinimalDecomposition (monomialMap 3 m) ({0, 1, -1} : Set ℤ_[3])
      (fun idx : ℕ × Fin (3 ^ (t - 1)) × Fin 2 ↦ minCompZ3Mod6Eq5 t idx.1 idx.2.1 idx.2.2)
      (padicBall 3 0 1 \ {0}) ∧
    {x : ℤ_[3] | Function.IsFixedPt (monomialMap 3 m) x} = {0, 1, -1} ∧
    attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 := by
  classical
  intro t
  have hm3 : m % 3 = 2 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm1_even : Even (m + 1) := ⟨(m + 1) / 2, by omega⟩
  have hsign_pow : ∀ j : Fin 2, (signUnitZ3 j) ^ (m + 1) = 1 := fun j ↦ by
    fin_cases j
    · simp
    · simpa using hm1_even.neg_one_pow
  have hfix0 : Function.IsFixedPt (monomialMap 3 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 3 m) 1 := one_pow m
  have hfixn1 : Function.IsFixedPt (monomialMap 3 m) (-1) := hodd.neg_one_pow
  have hbas0 : attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 :=
    attractingBasin_zero_Z3 hm
  let P : Set ℤ_[3] := {0, 1, -1}
  let M : ℕ × Fin (3 ^ (t - 1)) × Fin 2 → Set ℤ_[3] :=
    fun idx ↦ minCompZ3Mod6Eq5 t idx.1 idx.2.1 idx.2.2
  let B : Set ℤ_[3] := padicBall 3 0 1 \ {0}
  have hunionM : (⋃ idx, M idx) = (padicBall 3 1 1 \ {1}) ∪ (padicBall 3 (-1) 1 \ {-1}) :=
    biUnion_minCompZ3Mod6Eq5 ht1
  have huniv : P ∪ (⋃ idx, M idx) ∪ B = Set.univ := by
    rw [hunionM, ← univ_eq_union_balls_Z3]
    ext x
    simp only [P, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 3 0 1 := fun h ↦ h ▸ center_mem_padicBall 3 0 1
    have h1 : x = 1 → x ∈ padicBall 3 1 1 := fun h ↦ h ▸ center_mem_padicBall 3 1 1
    have hn1 : x = -1 → x ∈ padicBall 3 (-1) 1 := fun h ↦ h ▸ center_mem_padicBall 3 (-1) 1
    tauto
  have hPM : Disjoint P (⋃ idx, M idx) := by
    rw [hunionM, Set.disjoint_left]
    rintro x (rfl | rfl | rfl) (⟨hx1, hne1⟩ | ⟨hxn1, hnen1⟩)
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 0 1) hx1
    · exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 0 1) hxn1
    · exact hne1 rfl
    · exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 1 1) hxn1
    · exact Set.disjoint_right.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 (-1) 1) hx1
    · exact hnen1 rfl
  have hPB : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl | rfl) ⟨hx0, hne0⟩
    · exact hne0 rfl
    · exact Set.disjoint_right.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 1 1) hx0
    · exact Set.disjoint_right.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 (-1) 1) hx0
  have hMB : Disjoint (⋃ idx, M idx) B := by
    rw [hunionM, Set.disjoint_left]
    rintro x (⟨hx1, _⟩ | ⟨hxn1, _⟩) ⟨hx0, _⟩
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 hx0 hx1
    · exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 hx0 hxn1
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 3 m) y := by
    rintro y (rfl | rfl | rfl)
    exacts [hfix0, hfix1, hfixn1]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[3] × ℕ), M idx = ⋃ cl ∈ S, padicBall 3 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 3 m) (M idx) := by
    rintro ⟨l, a, j⟩
    let c := mod2Center (signUnitZ3 j) t l a
    have hg := growsAtLevel_two_of_pairCycleZ3 hm hm3
      (signUnitZ3_eq_one_or_neg_one j) (hsign_pow j) l a
    have hmin : Dynamics.IsMinimalSubset (monomialMap 3 m) (M (l, a, j)) := by
      have h := isMinimalSubset_of_growsAtLevel le_rfl (by omega : 2 ≤ t + l + 1) hg
      rwa [eval_monomialPoly, pairCycleZ3, cycleCylinder_pair_toZModPow_Z3] at h
    exact ⟨(isClopen_padicBall 3 c (t + l + 1)).union
        (isClopen_padicBall 3 (Ring.inverse c) (t + l + 1)),
      ⟨{(c, t + l + 1), (Ring.inverse c, t + l + 1)}, by
        ext x; simp [M, minCompZ3Mod6Eq5_def, c, mod2Center]⟩,
      hmin⟩
  have hdec : IsMinimalDecomposition (monomialMap 3 m) P M B :=
    isMinimalDecomposition_of_components huniv hPM hPB hMB (pairwise_disjoint_minCompZ3Mod6Eq5 ht1)
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) hM
      (fun x hxB ↦ Or.inl ⟨0, by simp [P], by
        rw [range_iterate_of_isFixedPt_Z3 hfix0, hbas0]; exact hxB.1⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z3 hdec hPfix, hbas0⟩

end ThmModThreeTwo

end Papers.arxiv_1909_05605
