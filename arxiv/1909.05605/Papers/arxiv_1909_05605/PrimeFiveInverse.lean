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

public import Papers.arxiv_1909_05605.PrimeFive

import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Growing $2$-Cycles on $\mathbb{Z}_5$ ($m \equiv -1 \pmod 5$)

This module formalizes under standard Lean axioms the paired-subball machinery and $m \equiv -1
\pmod 5$ growing-cycle counts from Section 5 of Myunghyun Jung and Donggyun Kim, *Dynamic
Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`); the
corresponding Fan--Liao minimal decompositions and the Theorem 5.5(2) counterexample are formalized
in `Papers.arxiv_1909_05605.PrimeFiveInverseDecomp`.

## Main declarations

- `Papers.arxiv_1909_05605.invCenter5`,
  `Papers.arxiv_1909_05605.fin2ToFin4`,
  `Papers.arxiv_1909_05605.pairedSameBall5`,
  `Papers.arxiv_1909_05605.pairedCrossBall5`,
  `Papers.arxiv_1909_05605.pairCycleSame5`,
  `Papers.arxiv_1909_05605.pairCycleCross5`,
  `Papers.arxiv_1909_05605.rootInv5`.
- `Papers.arxiv_1909_05605.prop_Z5_mod10_eq_4`,
  `Papers.arxiv_1909_05605.prop_Z5_mod10_eq_9`: exact growing $2$-cycle counts ($2 \cdot 5^{t-1}$
  and $8 \cdot 5^{t-1}$ at every level $L \ge t + 1$, where $t = \nu_5(m + 1)$).

## Source correspondence

- Section 5, Proposition 5.4 (1)--(2):
  `prop_Z5_mod10_eq_4`, `prop_Z5_mod10_eq_9`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. $5$-adic Unit Inversion, Paired Subballs, and $m \equiv -1 \pmod 5$ Valuations -/

section ModFiveInverseHelpers

private lemma five_dvd_iff_toZMod_zero (x : ℤ_[5]) : (5 : ℤ_[5]) ∣ x ↔ PadicInt.toZMod x = 0 :=
  (PadicInt.toZMod_eq_zero_iff_dvd (p := 5) x).symm

private lemma five_pow_dvd_iff_le_val (n : ℕ) (x : ℤ_[5]) :
    (5 : ℤ_[5]) ^ n ∣ x ↔ (n : ℕ∞) ≤ PadicInt.enatVal x := by
  simpa using (PadicInt.le_enatVal_iff_pow_dvd (p := 5) x n).symm

private lemma zmod_five_cases_inv (r : ZMod 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  revert r; decide

private lemma zmod_five_pow_four_inv {r : ZMod 5} (hr : r ≠ 0) : r ^ 4 = 1 := by revert r hr; decide

private lemma zmod_five_pow_mod_four_inv {r : ZMod 5} (hr : r ≠ 0) (m : ℕ) :
    r ^ m = r ^ (m % 4) := by
  conv_lhs =>
    rw [← Nat.div_add_mod m 4, pow_add, pow_mul, zmod_five_pow_four_inv hr, one_pow, one_mul]

private lemma exists_pow_five_mul_not_dvd_inv {n : ℕ} (hn : n ≠ 0) :
    ∃ k : ℕ, n = 5 ^ padicValNat 5 n * k ∧ ¬ 5 ∣ k := by
  let t := padicValNat 5 n
  have hv := PadicInt.enatVal_natCast_eq_padicValNat (p := 5) hn
  have hiff : ∀ r, (5 : ℤ_[5]) ^ r ∣ (n : ℤ_[5]) ↔ 5 ^ r ∣ n := fun r ↦ by
    simpa using PadicInt.pow_p_dvd_natCast_iff (p := 5) r n
  rcases (hiff t).mp ((five_pow_dvd_iff_le_val t _).mpr (by rw [hv])) with ⟨k, hk⟩
  refine ⟨k, hk, fun ⟨q, hq⟩ ↦ Nat.not_succ_le_self t (Nat.cast_le (α := ℕ∞).mp ?_)⟩
  change ((t + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞)
  rw [← hv, ← five_pow_dvd_iff_le_val, hiff]; exact ⟨q, by rw [hk, hq, pow_succ]; ring⟩

lemma one_le_padicValNat_five_inv {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) :
    1 ≤ padicValNat 5 n := by
  have hv := PadicInt.enatVal_natCast_eq_padicValNat (p := 5) hn
  exact Nat.cast_le.mp (show ((1 : ℕ) : ℕ∞) ≤ (padicValNat 5 n : ℕ∞) by
    rw [← hv, ← five_pow_dvd_iff_le_val, pow_one]
    simpa using (PadicInt.pow_p_dvd_natCast_iff (p := 5) 1 n).mpr h5)

private lemma isUnit_of_mul_one_Z5 {a b : ℤ_[5]} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

private lemma ring_inverse_eq_of_mul_one_Z5 {a b : ℤ_[5]} (h : a * b = 1) : Ring.inverse a = b := by
  calc Ring.inverse a = Ring.inverse a * (a * b) := by rw [h, mul_one]
    _ = (Ring.inverse a * a) * b := (mul_assoc _ _ _).symm
    _ = b := by rw [Ring.inverse_mul_cancel a (isUnit_of_mul_one_Z5 h), one_mul]

private lemma toZMod_ne_zero_of_pow_four_eq_one {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) :
    PadicInt.toZMod ζ ≠ 0 := fun h0 ↦ one_ne_zero <| by
  calc (1 : ZMod 5) = PadicInt.toZMod (ζ ^ 4) := by rw [hζ4, map_one]
    _ = (PadicInt.toZMod ζ) ^ 4 := map_pow _ _ _
    _ = 0 := by rw [h0]; decide

lemma isUnit_of_toZMod_ne_zero_Z5 {x : ℤ_[5]} (hx : PadicInt.toZMod x ≠ 0) : IsUnit x :=
  by_contra fun hnu ↦ hx ((five_dvd_iff_toZMod_zero x).mp (PadicInt.not_isUnit_iff_dvd.mp hnu))

private lemma isUnit_of_mem_ball_root_Z5 {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1)
    (hx : x ∈ padicBall 5 ζ 1) : IsUnit x :=
  isUnit_of_toZMod_ne_zero_Z5
    (mem_padicBall_five_one_iff_toZMod.mp hx ▸ toZMod_ne_zero_of_pow_four_eq_one hζ4)

private lemma enatVal_eq_zero_of_isUnit_Z5 {x : ℤ_[5]} (hx : IsUnit x) : PadicInt.enatVal x = 0 :=
  enatVal_eq_natCast_iff_dvd.mpr
    ⟨by simp, by simpa using fun h ↦ PadicInt.not_isUnit_iff_dvd.mpr h hx⟩

private lemma toZMod_ring_inverse_Z5 {x : ℤ_[5]} (hx : IsUnit x) :
    PadicInt.toZMod (Ring.inverse x) = (PadicInt.toZMod x)⁻¹ := by
  have h := congrArg PadicInt.toZMod (Ring.mul_inverse_cancel x hx); rw [map_mul, map_one] at h
  have hx0 : PadicInt.toZMod x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h; exact zero_ne_one h
  exact mul_left_cancel₀ hx0 (h.trans (mul_inv_cancel₀ hx0).symm)

private lemma scale_inverse_invol_Z5 {s x : ℤ_[5]} (hs : s ^ 2 = 1) (hx : IsUnit x) :
    s * Ring.inverse (s * Ring.inverse x) = x := by
  have hprod : (s * Ring.inverse x) * (s * x) = 1 := by
    calc (s * Ring.inverse x) * (s * x) = s ^ 2 * (Ring.inverse x * x) := by ring
      _ = 1 := by rw [hs, Ring.inverse_mul_cancel x hx, one_mul]
  rw [ring_inverse_eq_of_mul_one_Z5 hprod]; calc s * (s * x) = s ^ 2 * x := by ring
    _ = x := by rw [hs, one_mul]

private lemma mem_padicBall_scale_inverse_iff_Z5 {s x c : ℤ_[5]} {L : ℕ}
    (hx : IsUnit x) (hc : IsUnit c) :
    x ∈ padicBall 5 (s * Ring.inverse c) L ↔ s * Ring.inverse x ∈ padicBall 5 c L := by
  have hxc := Ring.mul_inverse_cancel x hx; have hcc := Ring.mul_inverse_cancel c hc
  rw [mem_padicBall_iff, mem_padicBall_iff]
  exact ⟨fun h ↦ by
    rw [show s * Ring.inverse x - c = -(Ring.inverse x * c) * (x - s * Ring.inverse c) by
      linear_combination -s * Ring.inverse x * hcc + c * hxc]
    exact dvd_mul_of_dvd_right h _,
   fun h ↦ by
    rw [show x - s * Ring.inverse c = -(x * Ring.inverse c) * (s * Ring.inverse x - c) by
      linear_combination -x * hcc + s * Ring.inverse c * hxc]
    exact dvd_mul_of_dvd_right h _⟩

private lemma scale_inverse_mem_ball_root_Z5 {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1)
    (hx : x ∈ padicBall 5 ζ 1) : ζ ^ 2 * Ring.inverse x ∈ padicBall 5 ζ 1 := by
  rw [mem_padicBall_five_one_iff_toZMod, map_mul, map_pow,
    toZMod_ring_inverse_Z5 (isUnit_of_mem_ball_root_Z5 hζ4 hx),
    mem_padicBall_five_one_iff_toZMod.mp hx, sq, mul_assoc,
    mul_inv_cancel₀ (toZMod_ne_zero_of_pow_four_eq_one hζ4), mul_one]

private lemma enatVal_scale_inverse_sub_root_Z5 {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1)
    (hx : x ∈ padicBall 5 ζ 1) :
    PadicInt.enatVal (ζ ^ 2 * Ring.inverse x - ζ) = PadicInt.enatVal (x - ζ) := by
  have hux := isUnit_of_mem_ball_root_Z5 hζ4 hx
  have huζ : IsUnit (-ζ) := (isUnit_of_mul_one_Z5 (b := ζ ^ 3) (by rw [← pow_succ', hζ4])).neg
  have hv := congrArg PadicInt.enatVal (show x * (ζ ^ 2 * Ring.inverse x - ζ) = (-ζ) * (x - ζ) by
    have hmul := Ring.mul_inverse_cancel x hux; linear_combination ζ ^ 2 * hmul)
  rwa [PadicInt.enatVal_mul, PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z5 hux,
    enatVal_eq_zero_of_isUnit_Z5 huζ, zero_add, zero_add] at hv

private lemma scale_inverse_mem_shell_Z5 {ζ x : ℤ_[5]} {l d : ℕ} (hζ4 : ζ ^ 4 = 1)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hx : x ∈ padicBall 5 (ζ + (5 : ℤ_[5]) ^ (l + 1) * (d : ℤ_[5])) (l + 2)) :
    ζ ^ 2 * Ring.inverse x ∈
      padicBall 5 (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((5 - d : ℕ) : ℤ_[5])) (l + 2) := by
  rcases mem_padicBall_iff_exists.mp hx with ⟨q, rfl⟩; simp only [Nat.cast_ofNat]
  set y : ℤ_[5] := ζ + (5 : ℤ_[5]) ^ (l + 1) * (d : ℤ_[5]) + (5 : ℤ_[5]) ^ (l + 2) * q
  set z : ℤ_[5] := ζ + (5 : ℤ_[5]) ^ (l + 1) * ((5 - d : ℕ) : ℤ_[5])
  have hy_ball : y ∈ padicBall 5 ζ 1 := by
    rw [mem_padicBall_iff, pow_one]
    have hs : (5 : ℤ_[5]) ∣ (5 : ℤ_[5]) ^ (l + 1) * (d : ℤ_[5]) + (5 : ℤ_[5]) ^ (l + 2) * q :=
      dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    convert hs using 1; dsimp only [y]; ring
  have hcast : ((5 - d : ℕ) : ℤ_[5]) = 5 - (d : ℤ_[5]) := by
    rw [Nat.cast_sub (by omega : d ≤ 5), Nat.cast_ofNat]
  have hprod : (5 : ℤ_[5]) ^ (l + 2) ∣ ζ ^ 2 - y * z := by
    rw [show ζ ^ 2 - y * z = (5 : ℤ_[5]) ^ (l + 2) * (-ζ - q * z) -
        (5 : ℤ_[5]) ^ (2 * l + 2) * ((d : ℤ_[5]) * (5 - (d : ℤ_[5]))) by
      dsimp only [y, z]; rw [hcast, show l + 2 = (l + 1) + 1 by omega, pow_succ,
        show 2 * l + 2 = (l + 1) + (l + 1) by omega, pow_add]; ring]
    exact dvd_sub (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ_[5]) (by omega : l + 2 ≤ 2 * l + 2)) _)
  rw [mem_padicBall_iff]; simp only [Nat.cast_ofNat]
  have hmul := Ring.inverse_mul_cancel y (isUnit_of_mem_ball_root_Z5 hζ4 hy_ball)
  rw [show ζ ^ 2 * Ring.inverse y - z = Ring.inverse y * (ζ ^ 2 - y * z) by
    linear_combination z * hmul]
  exact dvd_mul_of_dvd_right hprod _

private lemma disjoint_shell_Z5 (ζ : ℤ_[5]) (l : ℕ) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 4) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 4) (hne : d₁ ≠ d₂) :
    Disjoint (padicBall 5 (ζ + (5 : ℤ_[5]) ^ (l + 1) * (d₁ : ℤ_[5])) (l + 2))
      (padicBall 5 (ζ + (5 : ℤ_[5]) ^ (l + 1) * (d₂ : ℤ_[5])) (l + 2)) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_padicBall_iff] at hx₁ hx₂
  have hdiff : (5 : ℤ_[5]) ^ (l + 2) ∣ (5 : ℤ_[5]) ^ (l + 1) * ((d₁ : ℤ_[5]) - (d₂ : ℤ_[5])) := by
    convert dvd_sub hx₂ hx₁ using 1; ring
  rw [show l + 2 = (l + 1) + 1 by omega, pow_succ] at hdiff
  have h0 := (five_dvd_iff_toZMod_zero _).mp
    ((mul_dvd_mul_iff_left (pow_ne_zero (l + 1) (by norm_num : (5 : ℤ_[5]) ≠ 0))).mp hdiff)
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact hne hval

/-- Canonical center $\zeta + 5^{l+1}(i + 1) + 5^{l+2} a \in \mathbb{Z}_5$ of a punctured
subball around a fourth root of unity $\zeta$. -/
noncomputable def invCenter5 (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    ℤ_[5] :=
  ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
    (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])

lemma invCenter5_def (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    invCenter5 ζ t l a i =
      ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
        (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5]) := rfl

private lemma puncturedSubball_eq_invCenter5 (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1)))
    (i : Fin 4) : puncturedSubball ζ t l a i = padicBall 5 (invCenter5 ζ t l a i) (t + l + 1) := rfl

private lemma invCenter5_mem_ball_one (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    invCenter5 ζ t l a i ∈ padicBall 5 ζ 1 := by
  rw [mem_padicBall_iff, pow_one, invCenter5]
  have hsum : (5 : ℤ_[5]) ∣ (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5]) :=
    dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  convert hsum using 1; ring

private lemma invCenter5_mem_shell (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    invCenter5 ζ t l a i ∈
      padicBall 5 (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5])) (l + 2) :=
  ⟨(a.val : ℤ_[5]), by dsimp only [invCenter5]; ring⟩

lemma isUnit_invCenter5 {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (t l : ℕ)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) : IsUnit (invCenter5 ζ t l a i) :=
  isUnit_of_mem_ball_root_Z5 hζ4 (invCenter5_mem_ball_one ζ t l a i)

private lemma puncturedSubball_subset_shell (ζ : ℤ_[5]) {t : ℕ} (ht : 1 ≤ t) (l : ℕ)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    puncturedSubball ζ t l a i ⊆
      padicBall 5 (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5])) (l + 2) := fun _ hx ↦ by
  rw [puncturedSubball_eq_invCenter5] at hx
  rw [← padicBall_eq_of_mem (invCenter5_mem_shell ζ t l a i)]
  exact padicBall_anti (by omega : l + 2 ≤ t + l + 1) hx

/-- Canonical inclusion `Fin 2 → Fin 4` preserving the underlying natural-number index. -/
def fin2ToFin4 (i : Fin 2) : Fin 4 := ⟨i.val, by omega⟩

lemma fin2ToFin4_def (i : Fin 2) : fin2ToFin4 i = ⟨i.val, by omega⟩ := rfl

/-- Paired level-$(t + l + 1)$ two-ball union $(c + 5^{t+l+1}\mathbb{Z}_5) \cup (\zeta^2 c^{-1}
+ 5^{t+l+1}\mathbb{Z}_5)$ inside the punctured ball $(\zeta + 5\mathbb{Z}_5) \setminus
\{\zeta\}$. -/
noncomputable def pairedSameBall5 (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1)))
    (i : Fin 2) : Set ℤ_[5] :=
  let c := invCenter5 ζ t l a (fin2ToFin4 i)
  padicBall 5 c (t + l + 1) ∪ padicBall 5 (ζ ^ 2 * Ring.inverse c) (t + l + 1)

lemma pairedSameBall5_def (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) :
    pairedSameBall5 ζ t l a i =
      let c := invCenter5 ζ t l a (fin2ToFin4 i)
      padicBall 5 c (t + l + 1) ∪ padicBall 5 (ζ ^ 2 * Ring.inverse c) (t + l + 1) := rfl

private lemma enatVal_sub_eq_of_mem_pairedSameBall5 {ζ x : ℤ_[5]} {t l : ℕ}
    (hζ4 : ζ ^ 4 = 1) (ht : 1 ≤ t) {a : Fin (5 ^ (t - 1))} {i : Fin 2}
    (hx : x ∈ pairedSameBall5 ζ t l a i) :
    PadicInt.enatVal (x - ζ) = ((l + 1 : ℕ) : ℕ∞) := by
  rcases hx with hx1 | hx2
  · exact enatVal_sub_eq_of_mem_puncturedSubball ht hx1
  · have hsub : x ∈ padicBall 5 ζ 1 := by
      rw [← padicBall_eq_of_mem (scale_inverse_mem_ball_root_Z5 hζ4
        (invCenter5_mem_ball_one ζ t l a (fin2ToFin4 i)))]
      exact padicBall_anti (by omega : 1 ≤ t + l + 1) hx2
    rw [← enatVal_scale_inverse_sub_root_Z5 hζ4 hsub]
    exact enatVal_sub_eq_of_mem_puncturedSubball ht <| by
      rw [puncturedSubball_eq_invCenter5, ← mem_padicBall_scale_inverse_iff_Z5
        (isUnit_of_mem_ball_root_Z5 hζ4 hsub) (isUnit_invCenter5 hζ4 t l a (fin2ToFin4 i))]
      exact hx2

private lemma pairedSameBall5_subset_ball_one {ζ : ℤ_[5]} {t l : ℕ} (hζ4 : ζ ^ 4 = 1) (ht : 1 ≤ t)
    (a : Fin (5 ^ (t - 1))) (i : Fin 2) :
    pairedSameBall5 ζ t l a i ⊆ padicBall 5 ζ 1 := fun _ hx ↦ by
  rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_pairedSameBall5 hζ4 ht hx]
  exact_mod_cast (by omega : 1 ≤ l + 1)

lemma pairwise_disjoint_pairedSameBall5 {ζ : ℤ_[5]} {t : ℕ}
    (hζ4 : ζ ^ 4 = 1) (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (5 ^ (t - 1)) × Fin 2 ↦
      Disjoint (pairedSameBall5 ζ t p.1 p.2.1 p.2.2) (pairedSameBall5 ζ t q.1 q.2.1 q.2.2)) := by
  rintro ⟨l₁, a₁, i₁⟩ ⟨l₂, a₂, i₂⟩ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hl_eq : l₁ = l₂ := by
    have hsucc : l₁ + 1 = l₂ + 1 := by
      exact_mod_cast (enatVal_sub_eq_of_mem_pairedSameBall5 hζ4 ht hx₁).symm.trans
        (enatVal_sub_eq_of_mem_pairedSameBall5 hζ4 ht hx₂)
    omega
  subst hl_eq
  have hdp := pairwise_disjoint_puncturedSubball ζ ht (show (l₁, a₁, fin2ToFin4 i₁) ≠
      (l₁, a₂, fin2ToFin4 i₂) from fun h ↦ hne <| by
    have h2 := congrArg Prod.snd h; have ha := congrArg Prod.fst h2
    have hi : i₁ = i₂ := Fin.ext (congrArg (fun k : Fin 4 ↦ k.val) (congrArg Prod.snd h2))
    subst ha hi; rfl)
  have hux := isUnit_of_mem_ball_root_Z5 hζ4 (pairedSameBall5_subset_ball_one hζ4 ht a₁ i₁ hx₁)
  have hcross : ∀ b₁ b₂ (j₁ j₂ : Fin 2),
      x ∈ padicBall 5 (invCenter5 ζ t l₁ b₁ (fin2ToFin4 j₁)) (t + l₁ + 1) →
      x ∈ padicBall 5 (ζ ^ 2 * Ring.inverse (invCenter5 ζ t l₁ b₂ (fin2ToFin4 j₂))) (t + l₁ + 1) →
      False := fun b₁ b₂ j₁ j₂ h₁ h₂ ↦ by
    have hs1 := puncturedSubball_subset_shell ζ ht l₁ b₁ (fin2ToFin4 j₁) h₁
    have hinv2 := scale_inverse_mem_shell_Z5 hζ4 (by omega) (by omega)
      (invCenter5_mem_shell ζ t l₁ b₂ (fin2ToFin4 j₂))
    dsimp only [fin2ToFin4] at hs1 hinv2
    exact Set.disjoint_left.mp
      (disjoint_shell_Z5 ζ l₁ (d₁ := j₁.val + 1) (d₂ := 5 - (j₂.val + 1))
        (by omega) (by omega) (by omega) (by omega) (by omega)) hs1
      (by rw [← padicBall_eq_of_mem hinv2]; exact padicBall_anti (by omega) h₂)
  rcases hx₁ with h₁ | h₁ <;> rcases hx₂ with h₂ | h₂
  · exact Set.disjoint_left.mp hdp h₁ h₂
  · exact hcross a₁ a₂ i₁ i₂ h₁ h₂
  · exact hcross a₂ a₁ i₂ i₁ h₂ h₁
  · exact Set.disjoint_left.mp hdp
      ((mem_padicBall_scale_inverse_iff_Z5 hux (isUnit_invCenter5 hζ4 t l₁ a₁ _)).mp h₁)
      ((mem_padicBall_scale_inverse_iff_Z5 hux (isUnit_invCenter5 hζ4 t l₁ a₂ _)).mp h₂)

lemma biUnion_pairedSameBall5 {ζ : ℤ_[5]} {t : ℕ} (hζ4 : ζ ^ 4 = 1) (ht : 1 ≤ t) :
    (⋃ idx : ℕ × Fin (5 ^ (t - 1)) × Fin 2, pairedSameBall5 ζ t idx.1 idx.2.1 idx.2.2) =
      padicBall 5 ζ 1 \ {ζ} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxB, hxne⟩ ↦ ?_)
  · rcases Set.mem_iUnion.mp hx with ⟨⟨l, a, i⟩, hxa⟩
    have hv := enatVal_sub_eq_of_mem_pairedSameBall5 hζ4 ht hxa
    refine ⟨pairedSameBall5_subset_ball_one hζ4 ht a i hxa, fun hxζ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hxζ; rw [hxζ, sub_self, PadicInt.enatVal_zero] at hv
    exact ENat.natCast_ne_top _ hv.symm
  · have hmem : x ∈ padicBall 5 ζ 1 \ {ζ} := ⟨hxB, hxne⟩
    rw [← biUnion_puncturedSubball ζ ht] at hmem
    simp only [Set.mem_iUnion] at hmem; rcases hmem with ⟨l, a, i, hxi⟩
    by_cases hi2 : i.val < 2
    · exact Set.mem_iUnion.mpr ⟨(l, a, ⟨i.val, hi2⟩), Or.inl hxi⟩
    · have hux := isUnit_of_mem_ball_root_Z5 hζ4 hxB
      have hv_inv : PadicInt.enatVal (ζ ^ 2 * Ring.inverse x - ζ) = ((l + 1 : ℕ) : ℕ∞) := by
        rw [enatVal_scale_inverse_sub_root_Z5 hζ4 hxB]
        exact enatVal_sub_eq_of_mem_puncturedSubball ht hxi
      have hinv_mem : ζ ^ 2 * Ring.inverse x ∈ padicBall 5 ζ 1 \ {ζ} :=
        ⟨scale_inverse_mem_ball_root_Z5 hζ4 hxB, fun h ↦ by
          rw [Set.mem_singleton_iff] at h; rw [h, sub_self, PadicInt.enatVal_zero] at hv_inv
          exact ENat.natCast_ne_top _ hv_inv.symm⟩
      rw [← biUnion_puncturedSubball ζ ht] at hinv_mem
      simp only [Set.mem_iUnion] at hinv_mem; rcases hinv_mem with ⟨l', a', i', hinv_sub⟩
      have hl' : l' = l := by
        have hsucc : l' + 1 = l + 1 := by
          exact_mod_cast (enatVal_sub_eq_of_mem_puncturedSubball ht hinv_sub).symm.trans hv_inv
        omega
      subst l'
      have hi'_eq : i'.val + 1 = 5 - (i.val + 1) := by_contra fun hne ↦
        Set.disjoint_left.mp
          (disjoint_shell_Z5 ζ l (by omega) (by omega) (by omega) (by omega) hne)
          (puncturedSubball_subset_shell ζ ht l a' i' hinv_sub)
          (scale_inverse_mem_shell_Z5 hζ4 (by omega) (by omega)
            (puncturedSubball_subset_shell ζ ht l a i hxi))
      have hi'2 : i'.val < 2 := by omega
      have hfin_eq : fin2ToFin4 ⟨i'.val, hi'2⟩ = i' := Fin.ext rfl
      rw [puncturedSubball_eq_invCenter5, ← hfin_eq, ← mem_padicBall_scale_inverse_iff_Z5 hux
        (isUnit_invCenter5 hζ4 t l a' (fin2ToFin4 ⟨i'.val, hi'2⟩))] at hinv_sub
      exact Set.mem_iUnion.mpr ⟨(l, a', ⟨i'.val, hi'2⟩), Or.inr hinv_sub⟩

/-- Cross-ball level-$(t + l + 1)$ union $(c + 5^{t+l+1}\mathbb{Z}_5) \cup (c^{-1} +
5^{t+l+1}\mathbb{Z}_5)$ pairing a subball near $\mathfrak{i}$ with its inverse near
$-\mathfrak{i}$. -/
noncomputable def pairedCrossBall5 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    Set ℤ_[5] :=
  let c := invCenter5 padicFiveI t l a i
  padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1)

lemma pairedCrossBall5_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    pairedCrossBall5 t l a i =
      let c := invCenter5 padicFiveI t l a i
      padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1) := rfl

private lemma neg_padicFiveI_pow_four : (-padicFiveI) ^ 4 = 1 := by
  rw [show (-padicFiveI) ^ 4 = padicFiveI ^ 4 by ring, padicFiveI_pow_four]

private lemma ring_inverse_mem_ball_swap_i {x : ℤ_[5]} :
    (x ∈ padicBall 5 padicFiveI 1 → Ring.inverse x ∈ padicBall 5 (-padicFiveI) 1) ∧
    (x ∈ padicBall 5 (-padicFiveI) 1 → Ring.inverse x ∈ padicBall 5 padicFiveI 1) :=
  ⟨fun hx ↦ by
    rw [mem_padicBall_five_one_iff_toZMod,
      toZMod_ring_inverse_Z5 (isUnit_of_mem_ball_root_Z5 padicFiveI_pow_four hx),
      mem_padicBall_five_one_iff_toZMod.mp hx, toZMod_padicFiveI, toZMod_neg_padicFiveI]
    exact inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 5) * 3 = 1),
   fun hx ↦ by
    rw [mem_padicBall_five_one_iff_toZMod,
      toZMod_ring_inverse_Z5 (isUnit_of_mem_ball_root_Z5 neg_padicFiveI_pow_four hx),
      mem_padicBall_five_one_iff_toZMod.mp hx, toZMod_neg_padicFiveI, toZMod_padicFiveI]
    exact inv_eq_of_mul_eq_one_right (by decide : (3 : ZMod 5) * 2 = 1)⟩

private lemma padicBall_inv_subset_neg_i {t l : ℕ} (ht : 1 ≤ t) (a : Fin (5 ^ (t - 1)))
    (i : Fin 4) :
    padicBall 5 (Ring.inverse (invCenter5 padicFiveI t l a i)) (t + l + 1) ⊆
      padicBall 5 (-padicFiveI) 1 := fun _ hx ↦ by
  rw [← padicBall_eq_of_mem (ring_inverse_mem_ball_swap_i.1
    (invCenter5_mem_ball_one padicFiveI t l a i))]
  exact padicBall_anti (by omega : 1 ≤ t + l + 1) hx

private lemma mem_inv_ball_iff_punctured {x : ℤ_[5]} {t l : ℕ} (hux : IsUnit x)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    x ∈ padicBall 5 (Ring.inverse (invCenter5 padicFiveI t l a i)) (t + l + 1) ↔
      Ring.inverse x ∈ puncturedSubball padicFiveI t l a i := by
  simpa only [one_mul, puncturedSubball_eq_invCenter5] using
    mem_padicBall_scale_inverse_iff_Z5 (s := 1) (L := t + l + 1) hux
      (isUnit_invCenter5 padicFiveI_pow_four t l a i)

private lemma pairedCrossBall5_subset_balls {t l : ℕ} (ht : 1 ≤ t) (a : Fin (5 ^ (t - 1)))
    (i : Fin 4) :
    pairedCrossBall5 t l a i ⊆ padicBall 5 padicFiveI 1 ∪ padicBall 5 (-padicFiveI) 1 := by
  rintro x (hx1 | hx2)
  · left; rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht hx1]
    exact_mod_cast (by omega : 1 ≤ l + 1)
  · exact Or.inr (padicBall_inv_subset_neg_i ht a i hx2)

private lemma pairwise_disjoint_pairedCrossBall5 {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (5 ^ (t - 1)) × Fin 4 ↦
      Disjoint (pairedCrossBall5 t p.1 p.2.1 p.2.2) (pairedCrossBall5 t q.1 q.2.1 q.2.2)) := by
  rintro ⟨l₁, a₁, i₁⟩ ⟨l₂, a₂, i₂⟩ hne
  have hdp := pairwise_disjoint_puncturedSubball padicFiveI ht hne
  have hdisj_i : Disjoint (padicBall 5 padicFiveI 1) (padicBall 5 (-padicFiveI) 1) :=
    disjoint_padicBall_five_one (by rw [toZMod_padicFiveI, toZMod_neg_padicFiveI]; decide)
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases hx₁ with h₁ | h₁ <;> rcases hx₂ with h₂ | h₂
  · exact Set.disjoint_left.mp hdp h₁ h₂
  · exact Set.disjoint_left.mp hdisj_i (by
      rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht h₁]
      exact_mod_cast (by omega : 1 ≤ l₁ + 1)) (padicBall_inv_subset_neg_i ht a₂ i₂ h₂)
  · exact Set.disjoint_right.mp hdisj_i (padicBall_inv_subset_neg_i ht a₁ i₁ h₁) (by
      rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht h₂]
      exact_mod_cast (by omega : 1 ≤ l₂ + 1))
  · have hux := isUnit_of_mem_ball_root_Z5 neg_padicFiveI_pow_four
      (padicBall_inv_subset_neg_i ht a₁ i₁ h₁)
    exact Set.disjoint_left.mp hdp
      ((mem_inv_ball_iff_punctured hux a₁ i₁).mp h₁) ((mem_inv_ball_iff_punctured hux a₂ i₂).mp h₂)

lemma biUnion_pairedCrossBall5 {t : ℕ} (ht : 1 ≤ t) :
    (⋃ idx : ℕ × Fin (5 ^ (t - 1)) × Fin 4, pairedCrossBall5 t idx.1 idx.2.1 idx.2.2) =
      (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
  have hmul_i : (-padicFiveI) * padicFiveI = 1 := by
    calc (-padicFiveI) * padicFiveI = -(padicFiveI ^ 2) := by ring
      _ = 1 := by rw [padicFiveI_sq, neg_neg]
  have hbi_inv :
      (⋃ (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4),
          padicBall 5 (Ring.inverse (invCenter5 padicFiveI t l a i)) (t + l + 1)) =
        padicBall 5 (-padicFiveI) 1 \ {-padicFiveI} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxB, hxne⟩ ↦ ?_)
    · simp only [Set.mem_iUnion] at hx; rcases hx with ⟨l, a, i, hx⟩
      have hx_neg := padicBall_inv_subset_neg_i ht a i hx
      have hinv_sub := (mem_inv_ball_iff_punctured
        (isUnit_of_mem_ball_root_Z5 neg_padicFiveI_pow_four hx_neg) a i).mp hx
      refine ⟨hx_neg, fun hxeq ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hxeq
      have hhv := enatVal_sub_eq_of_mem_puncturedSubball ht hinv_sub
      rw [hxeq, ring_inverse_eq_of_mul_one_Z5 hmul_i, sub_self, PadicInt.enatVal_zero] at hhv
      exact ENat.natCast_ne_top _ hhv.symm
    · have hux := isUnit_of_mem_ball_root_Z5 neg_padicFiveI_pow_four hxB
      have hinv_mem : Ring.inverse x ∈ padicBall 5 padicFiveI 1 \ {padicFiveI} :=
        ⟨ring_inverse_mem_ball_swap_i.2 hxB, fun h ↦ hxne <| by
          have h1 := scale_inverse_invol_Z5 (s := 1) (one_pow 2) hux
          simp only [one_mul] at h1; rw [Set.mem_singleton_iff, ← h1, h]
          exact ring_inverse_eq_of_mul_one_Z5 (mul_comm (-padicFiveI) padicFiveI ▸ hmul_i)⟩
      rw [← biUnion_puncturedSubball padicFiveI ht] at hinv_mem
      simp only [Set.mem_iUnion] at hinv_mem ⊢; rcases hinv_mem with ⟨l, a, i, hinv_sub⟩
      exact ⟨l, a, i, (mem_inv_ball_iff_punctured hux a i).mpr hinv_sub⟩
  rw [← biUnion_puncturedSubball padicFiveI ht, ← hbi_inv]
  ext x; simp only [pairedCrossBall5, Set.mem_iUnion, Set.mem_union, Prod.exists,
    puncturedSubball_eq_invCenter5]
  exact ⟨fun ⟨l, a, i, h⟩ ↦ h.imp (fun h ↦ ⟨l, a, i, h⟩) (fun h ↦ ⟨l, a, i, h⟩),
    fun h ↦ h.elim (fun ⟨l, a, i, h⟩ ↦ ⟨l, a, i, Or.inl h⟩)
      (fun ⟨l, a, i, h⟩ ↦ ⟨l, a, i, Or.inr h⟩)⟩

private lemma cycleCylinder_pair_toZModPow_inv (L : ℕ) (c₁ c₂ : ℤ_[5]) :
    cycleCylinder L {PadicInt.toZModPow L c₁, PadicInt.toZModPow L c₂} =
      padicBall 5 c₁ L ∪ padicBall 5 c₂ L := by
  ext x
  simp only [mem_cycleCylinder_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
    mem_padicBall_iff_toZModPow]

private lemma monomialPoly_eval_iter_two_inv (m : ℕ) (x : ℤ_[5]) :
    (fun y ↦ (monomialPoly 5 m).eval y)^[2] x = x ^ (m ^ 2) := by
  rw [eval_monomialPoly, monomialMap_iterate]

private lemma enatVal_pow_sub_scale_of_root_Z5 {ζ s x : ℤ_[5]} {t k : ℕ}
    (hζ4 : ζ ^ 4 = 1) (hs2 : s ^ 2 = 1) (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ)
    (hk : ¬ 5 ∣ k) (hζe : ζ ^ (5 ^ t * k) = s) :
    PadicInt.enatVal (x ^ (5 ^ t * k) - s) = PadicInt.enatVal (x - ζ) + (t : ℕ∞) := by
  have hge1 : (1 : ℕ∞) ≤ PadicInt.enatVal (x - ζ) := mem_padicBall_iff_enatVal.mp hx
  have hne_top : PadicInt.enatVal (x - ζ) ≠ ⊤ :=
    (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne)
  let r : ℕ := (PadicInt.enatVal (x - ζ)).toNat
  have hr_eq : PadicInt.enatVal (x - ζ) = (r : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hr1 : 1 ≤ r := by exact_mod_cast (hr_eq ▸ hge1)
  rcases enatVal_eq_natCast_iff_dvd.mp hr_eq with ⟨hdvd_r, hndvd_r1⟩
  let u : ℤ_[5] := divideByPPow 5 r (x - ζ)
  have hu_mul : (5 : ℤ_[5]) ^ r * u = x - ζ := pow_mul_divideByPPow hdvd_r
  have hu_ndvd : ¬ (5 : ℤ_[5]) ∣ u := fun hdu ↦ hndvd_r1 <| by
    rw [pow_succ, ← hu_mul]; exact mul_dvd_mul_left _ hdu
  have hζu_ndvd : ¬ (5 : ℤ_[5]) ∣ ζ ^ 3 * u := fun ⟨q, hq⟩ ↦ hu_ndvd ⟨ζ * q, by
    calc u = ζ ^ 4 * u := by rw [hζ4, one_mul]
      _ = ζ * (ζ ^ 3 * u) := by ring
      _ = 5 * (ζ * q) := by rw [hq]; ring⟩
  have hx_eq : x = ζ * (1 + (5 : ℤ_[5]) ^ r * (ζ ^ 3 * u)) := by
    calc x = ζ + (x - ζ) := by ring
      _ = ζ + ζ ^ 4 * ((5 : ℤ_[5]) ^ r * u) := by rw [hζ4, one_mul, hu_mul]
      _ = ζ * (1 + (5 : ℤ_[5]) ^ r * (ζ ^ 3 * u)) := by ring
  have hus : IsUnit s := isUnit_of_mul_one_Z5 (by simpa [sq] using hs2)
  have hfac : x ^ (5 ^ t * k) - s =
      s * ((1 + (5 : ℤ_[5]) ^ r * (ζ ^ 3 * u)) ^ (5 ^ t * k) - 1) := by
    conv_lhs => rw [hx_eq, mul_pow, hζe]
    ring
  rw [hr_eq, hfac, PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z5 hus, zero_add,
    enatVal_one_add_five_pow_mul_pow_five_pow_mul_sub_one hr1 hk hζu_ndvd, Nat.cast_add]

private lemma enatVal_pow_m_sub_scale_inverse_Z5 {m : ℕ} (hm : 2 ≤ m)
    {ζ s x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hs2 : s ^ 2 = 1) (hζm1 : ζ ^ (m + 1) = s)
    (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ) :
    PadicInt.enatVal (x ^ m - s * Ring.inverse x) =
      PadicInt.enatVal (x - ζ) + (padicValNat 5 (m + 1) : ℕ∞) := by
  set t := padicValNat 5 (m + 1)
  have hux := isUnit_of_mem_ball_root_Z5 hζ4 hx
  rcases exists_pow_five_mul_not_dvd_inv (by omega : m + 1 ≠ 0) with ⟨k, hk_eq, hk5⟩
  change m + 1 = 5 ^ t * k at hk_eq
  rw [hk_eq] at hζm1
  have hfac : x * (x ^ m - s * Ring.inverse x) = x ^ (5 ^ t * k) - s := by
    rw [← hk_eq, mul_sub, ← pow_succ']
    have hmul := Ring.mul_inverse_cancel x hux; linear_combination -s * hmul
  have hv := congrArg PadicInt.enatVal hfac
  rw [PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z5 hux, zero_add] at hv
  rw [hv]; exact enatVal_pow_sub_scale_of_root_Z5 hζ4 hs2 hx hxne hk5 hζm1

private lemma enatVal_pow_m_sq_sub_self_mod5_eq_4 {m : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 4)
    {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm2 : ζ ^ (m ^ 2 - 1) = 1)
    (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ) :
    PadicInt.enatVal (x ^ (m ^ 2) - x) =
      PadicInt.enatVal (x - ζ) + (padicValNat 5 (m + 1) : ℕ∞) := by
  set t := padicValNat 5 (m + 1)
  have hux := isUnit_of_mem_ball_root_Z5 hζ4 hx
  rcases exists_pow_five_mul_not_dvd_inv (by omega : m + 1 ≠ 0) with ⟨k, hk_eq, hk5⟩
  change m + 1 = 5 ^ t * k at hk_eq
  have hk2_ndvd : ¬ 5 ∣ (k * (m - 1)) := fun h ↦
    ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h).elim hk5 (by omega)
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  have hmsq_sub : m ^ 2 - 1 = 5 ^ t * (k * (m - 1)) := by
    have h1 : (m + 1) * (m - 1) = m ^ 2 - 1 := by
      zify [(by omega : 1 ≤ m), (by omega : 1 ≤ m ^ 2)]; ring
    calc m ^ 2 - 1 = (m + 1) * (m - 1) := h1.symm
      _ = 5 ^ t * (k * (m - 1)) := by rw [hk_eq, mul_assoc]
  have hfac : x ^ (m ^ 2) - x = x * (x ^ (5 ^ t * (k * (m - 1))) - 1) := by
    have hmsq : m ^ 2 = 5 ^ t * (k * (m - 1)) + 1 := by omega
    conv_lhs => rw [hmsq, pow_succ']
    ring
  rw [hmsq_sub] at hζm2
  rw [hfac, PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z5 hux, zero_add]
  exact enatVal_pow_sub_scale_of_root_Z5 hζ4 (one_pow 2) hx hxne hk2_ndvd hζm2

private lemma growsAtLevel_pair_inv_Z5 {m L : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 4)
    (hL : 1 ≤ L) {ζ s x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hs2 : s ^ 2 = 1)
    (hζm1 : ζ ^ (m + 1) = s) (hζm2 : ζ ^ (m ^ 2 - 1) = 1)
    (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ)
    (hv : PadicInt.enatVal (x ^ (m ^ 2) - x) = (L : ℕ∞)) :
    GrowsAtLevel (monomialPoly 5 m) L 2
      {PadicInt.toZModPow L x, PadicInt.toZModPow L (s * Ring.inverse x)} := by
  let u := PadicInt.toZModPow L x
  let v := PadicInt.toZModPow L (s * Ring.inverse x)
  have ht1 : 1 ≤ padicValNat 5 (m + 1) := one_le_padicValNat_five_inv (by omega) (by omega)
  have hux := isUnit_of_mem_ball_root_Z5 hζ4 hx
  have hdvd_inv : (5 : ℤ_[5]) ^ L ∣ x ^ m - s * Ring.inverse x := by
    refine (enatVal_eq_natCast_iff_dvd.mp ?_).1
    rw [enatVal_pow_m_sub_scale_inverse_Z5 hm hζ4 hs2 hζm1 hx hxne,
      ← enatVal_pow_m_sq_sub_self_mod5_eq_4 hm hm5 hζ4 hζm2 hx hxne, hv]
  rcases enatVal_eq_natCast_iff_dvd.mp hv with ⟨hdvd_sq, hndvd_sq⟩
  have hfu : evalModPow (monomialPoly 5 m) L u = v := by
    rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply]
    exact ((PadicInt.toZModPow_eq_iff_dvd_sub L).mpr hdvd_inv).symm
  have hfv : evalModPow (monomialPoly 5 m) L v = u := by
    rw [← hfu, evalModPow_toZModPow, evalModPow_toZModPow, eval_monomialPoly_apply,
      eval_monomialPoly_apply, monomialMap_apply, monomialMap_apply, ← pow_mul, ← sq]
    exact ((PadicInt.toZModPow_eq_iff_dvd_sub L).mpr hdvd_sq).symm
  have huv_ne : u ≠ v := fun huv ↦ by
    have hdvd_sx := (PadicInt.toZModPow_eq_iff_dvd_sub L).mp huv
    have hle := (five_pow_dvd_iff_le_val L _).mp hdvd_sx
    have hs_cases : s = ζ ^ 2 ∨ s = -(ζ ^ 2) :=
      (mul_eq_zero.mp (by calc (s - ζ ^ 2) * (s + ζ ^ 2) = s ^ 2 - ζ ^ 4 := by ring
        _ = 0 := by rw [hs2, hζ4, sub_self])).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
    have hζ0 := toZMod_ne_zero_of_pow_four_eq_one hζ4
    rcases hs_cases with rfl | rfl
    · have hplus_u : IsUnit (-(x + ζ)) := (isUnit_of_toZMod_ne_zero_Z5 <| by
        rw [map_add, mem_padicBall_five_one_iff_toZMod.mp hx, ← two_mul]
        exact mul_ne_zero (by decide : (2 : ZMod 5) ≠ 0) hζ0).neg
      have hfac : x * (ζ ^ 2 * Ring.inverse x - x) = -(x + ζ) * (x - ζ) := by
        have hmul := Ring.mul_inverse_cancel x hux; linear_combination ζ ^ 2 * hmul
      have hval_sx : PadicInt.enatVal (ζ ^ 2 * Ring.inverse x - x) = PadicInt.enatVal (x - ζ) := by
        have h := congrArg PadicInt.enatVal hfac
        rwa [PadicInt.enatVal_mul, PadicInt.enatVal_mul, enatVal_eq_zero_of_isUnit_Z5 hux,
          enatVal_eq_zero_of_isUnit_Z5 hplus_u, zero_add, zero_add] at h
      rw [hval_sx] at hle
      have hveq := enatVal_pow_m_sq_sub_self_mod5_eq_4 hm hm5 hζ4 hζm2 hx hxne
      rw [hv] at hveq
      cases hr : PadicInt.enatVal (x - ζ) with
      | top => exact (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne) hr
      | coe r =>
        rw [hr] at hle hveq
        have h1 : L ≤ r := Nat.cast_le.mp hle
        have h2 : L = r + padicValNat 5 (m + 1) := by exact_mod_cast hveq
        omega
    · have h0 := (five_dvd_iff_toZMod_zero _).mp
        ((dvd_pow_self (5 : ℤ_[5]) (by omega : L ≠ 0)).trans hdvd_sx)
      have hfac : x * (-(ζ ^ 2) * Ring.inverse x - x) = -(ζ ^ 2 + x ^ 2) := by
        have hmul := Ring.mul_inverse_cancel x hux; linear_combination -(ζ ^ 2) * hmul
      have hprod0 := congrArg PadicInt.toZMod hfac
      rw [map_mul, h0, mul_zero, map_neg, map_add, map_pow, map_pow,
        mem_padicBall_five_one_iff_toZMod.mp hx, ← two_mul] at hprod0
      exact neg_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero 2 hζ0)) hprod0.symm
  have hcyc : IsCycleAtLevel (monomialPoly 5 m) L 2 {u, v} :=
    isCycleAtLevel_pair_iff.mpr ⟨hL, huv_ne, hfu, hfv⟩
  rw [growsAtLevel_iff_exists]
  refine ⟨hcyc, x, by simp, ?_, fun h0 ↦ hndvd_sq ?_⟩
  · rw [cycleMultiplier_monomialPoly 5 m 2, map_mul, map_natCast, map_pow,
      mem_padicBall_five_one_iff_toZMod.mp hx, ← map_pow, hζm2, map_one, mul_one,
      ← ZMod.natCast_mod (m ^ 2) 5, show m ^ 2 % 5 = 1 by rw [sq, Nat.mul_mod, hm5]]; simp
  · have hmul := mul_dvd_mul_left ((5 : ℤ_[5]) ^ L) ((five_dvd_iff_toZMod_zero _).mpr h0)
    have hps := pow_mul_cycleShift hcyc (x := x) (by simp [u])
    rw [monomialPoly_eval_iter_two_inv] at hps; simp only [Nat.cast_ofNat] at hps
    rwa [← pow_succ, hps] at hmul

/-- Level-$(t + l + 1)$ residue pair $\{c, \zeta^2 c^{-1}\} \bmod 5^{t+l+1}$ underlying
`pairedSameBall5 ζ t l a i`. -/
noncomputable def pairCycleSame5 (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1)))
    (i : Fin 2) : Finset (ZMod (5 ^ (t + l + 1))) :=
  let c := invCenter5 ζ t l a (fin2ToFin4 i)
  {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (ζ ^ 2 * Ring.inverse c)}

lemma pairCycleSame5_def (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) :
    pairCycleSame5 ζ t l a i =
      let c := invCenter5 ζ t l a (fin2ToFin4 i)
      {PadicInt.toZModPow (t + l + 1) c,
        PadicInt.toZModPow (t + l + 1) (ζ ^ 2 * Ring.inverse c)} := rfl

/-- Level-$(t + l + 1)$ residue pair $\{c, c^{-1}\} \bmod 5^{t+l+1}$ underlying
`pairedCrossBall5 t l a i`. -/
noncomputable def pairCycleCross5 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    Finset (ZMod (5 ^ (t + l + 1))) :=
  let c := invCenter5 padicFiveI t l a i
  {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (Ring.inverse c)}

lemma pairCycleCross5_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    pairCycleCross5 t l a i =
      let c := invCenter5 padicFiveI t l a i
      {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (Ring.inverse c)} := rfl

private lemma growsAtLevel_two_of_invCenter5 {m : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 4)
    {ζ s : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hs2 : s ^ 2 = 1) (hζm1 : ζ ^ (m + 1) = s)
    (hζm2 : ζ ^ (m ^ 2 - 1) = 1) (l : ℕ) (a : Fin (5 ^ (padicValNat 5 (m + 1) - 1)))
    (i : Fin 4) :
    let t := padicValNat 5 (m + 1)
    let c := invCenter5 ζ t l a i
    GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 2
      {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (s * Ring.inverse c)} := by
  intro t c
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  have hv_c := enatVal_sub_eq_of_mem_puncturedSubball ht1
    (center_mem_padicBall 5 c (t + l + 1) : c ∈ puncturedSubball ζ t l a i)
  have hc_ball := invCenter5_mem_ball_one ζ t l a i
  have hc_ne : c ≠ ζ := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_c; exact ENat.natCast_ne_top _ hv_c.symm
  have hv_sq : PadicInt.enatVal (c ^ (m ^ 2) - c) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_pow_m_sq_sub_self_mod5_eq_4 hm hm5 hζ4 hζm2 hc_ball hc_ne, hv_c, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  exact growsAtLevel_pair_inv_Z5 hm hm5 (by omega) hζ4 hs2 hζm1 hζm2 hc_ball hc_ne hv_sq

lemma growsAtLevel_two_of_pairCycleSame5 {m : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 4)
    {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm1 : ζ ^ (m + 1) = ζ ^ 2)
    (hζm2 : ζ ^ (m ^ 2 - 1) = 1) (l : ℕ)
    (a : Fin (5 ^ (padicValNat 5 (m + 1) - 1))) (i : Fin 2) :
    GrowsAtLevel (monomialPoly 5 m) (padicValNat 5 (m + 1) + l + 1) 2
      (pairCycleSame5 ζ (padicValNat 5 (m + 1)) l a i) :=
  growsAtLevel_two_of_invCenter5 hm hm5 hζ4 (by rw [← pow_mul]; exact hζ4) hζm1 hζm2 l a _

lemma growsAtLevel_two_of_pairCycleCross5 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 19)
    (l : ℕ) (a : Fin (5 ^ (padicValNat 5 (m + 1) - 1))) (i : Fin 4) :
    GrowsAtLevel (monomialPoly 5 m) (padicValNat 5 (m + 1) + l + 1) 2
      (pairCycleCross5 (padicValNat 5 (m + 1)) l a i) := by
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  have hsq : m ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, show m % 4 = 3 by omega]
  have him1 : padicFiveI ^ (m + 1) = 1 := by
    rw [padicFiveI_pow_mod_four, show (m + 1) % 4 = 0 by omega, pow_zero]
  have him2 : padicFiveI ^ (m ^ 2 - 1) = 1 := by
    rw [padicFiveI_pow_mod_four, show (m ^ 2 - 1) % 4 = 0 by omega, pow_zero]
  simpa only [pairCycleCross5, one_mul] using
    growsAtLevel_two_of_invCenter5 hm (by omega) padicFiveI_pow_four (one_pow 2) him1 him2 l a i

private lemma toZMod_ne_zero_of_growsAtLevel_two {m L : ℕ} (hm : 2 ≤ m)
    {σ : Finset (ZMod (5 ^ L))} {x : ℤ_[5]} (hx_cyl : x ∈ cycleCylinder L σ)
    (hg : GrowsAtLevel (monomialPoly 5 m) L 2 σ) : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
  have ha1 := (hg.2 x hx_cyl).1
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  rw [cycleMultiplier_monomialPoly 5 m 2, map_mul, map_pow, hx0,
    zero_pow (by omega : m ^ 2 - 1 ≠ 0), mul_zero] at ha1
  exact zero_ne_one ha1

private lemma enatVal_sub_eq_of_growsAtLevel_two_Z5 {m l : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 4)
    {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm2 : ζ ^ (m ^ 2 - 1) = 1)
    {σ : Finset (ZMod (5 ^ (padicValNat 5 (m + 1) + l + 1)))}
    (hx_ball : x ∈ padicBall 5 ζ 1)
    (hx_cyl : x ∈ cycleCylinder (padicValNat 5 (m + 1) + l + 1) σ)
    (hg : GrowsAtLevel (monomialPoly 5 m) (padicValNat 5 (m + 1) + l + 1) 2 σ) :
    x ≠ ζ ∧ PadicInt.enatVal (x - ζ) = ((l + 1 : ℕ) : ℕ∞) := by
  set t := padicValNat 5 (m + 1)
  have hval_b : cycleValB (monomialPoly 5 m) (t + l + 1) 2 x = 0 :=
    enatVal_eq_natCast_iff_dvd.mpr
      ⟨by simp, by simpa [five_dvd_iff_toZMod_zero] using (hg.2 x hx_cyl).2⟩
  have hv_sq : PadicInt.enatVal (x ^ (m ^ 2) - x) = ((t + l + 1 : ℕ) : ℕ∞) := by
    have h := enatVal_iterate_sub_eq_add_cycleValB hg.1 hx_cyl
    rwa [monomialPoly_eval_iter_two_inv, hval_b, add_zero] at h
  have hxne : x ≠ ζ := fun hxeq ↦ by
    have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
    have hfix2 : x ^ (m ^ 2) = x := by
      rw [hxeq, show m ^ 2 = (m ^ 2 - 1) + 1 by omega, pow_succ', hζm2, mul_one]
    rw [hfix2, sub_self, PadicInt.enatVal_zero] at hv_sq; exact ENat.natCast_ne_top _ hv_sq.symm
  refine ⟨hxne, ?_⟩
  have hveq := (enatVal_pow_m_sq_sub_self_mod5_eq_4 hm hm5 hζ4 hζm2 hx_ball hxne).symm.trans hv_sq
  cases hr : PadicInt.enatVal (x - ζ) with
  | top => exact False.elim ((PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne) hr)
  | coe r =>
    rw [hr, ← Nat.cast_add] at hveq
    have hrt : r + t = t + l + 1 := by exact_mod_cast hveq
    exact congrArg Nat.cast (by omega)

private lemma exists_pairCycleSame5_of_growsAtLevel_two {m l : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 4)
    {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm1 : ζ ^ (m + 1) = ζ ^ 2)
    (hζm2 : ζ ^ (m ^ 2 - 1) = 1)
    {σ : Finset (ZMod (5 ^ (padicValNat 5 (m + 1) + l + 1)))}
    (hx_ball : x ∈ padicBall 5 ζ 1)
    (hx_cyl : x ∈ cycleCylinder (padicValNat 5 (m + 1) + l + 1) σ)
    (hg : GrowsAtLevel (monomialPoly 5 m) (padicValNat 5 (m + 1) + l + 1) 2 σ) :
    let t := padicValNat 5 (m + 1)
    ∃ (a : Fin (5 ^ (t - 1))) (i : Fin 2), σ = pairCycleSame5 ζ t l a i := by
  intro t
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  rcases enatVal_sub_eq_of_growsAtLevel_two_Z5 hm hm5 hζ4 hζm2 hx_ball hx_cyl hg with ⟨hxne, hvx⟩
  have hx_mem : x ∈ padicBall 5 ζ 1 \ {ζ} := ⟨hx_ball, hxne⟩
  rw [← biUnion_pairedSameBall5 hζ4 ht1, Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨⟨l', a, i⟩, hxa⟩
  have hl' : l' = l := by
    have hsucc : l' + 1 = l + 1 := by
      exact_mod_cast (enatVal_sub_eq_of_mem_pairedSameBall5 hζ4 ht1 hxa).symm.trans hvx
    omega
  subst l'
  refine ⟨a, i, (hg.1.eq_or_disjoint
    (growsAtLevel_two_of_pairCycleSame5 hm hm5 hζ4 hζm1 hζm2 l a i).1).elim (fun h ↦ h.1)
    (fun hd ↦ False.elim (Finset.disjoint_left.mp hd hx_cyl <| by
      change x ∈ cycleCylinder (t + l + 1) (pairCycleSame5 ζ t l a i)
      rwa [pairCycleSame5, cycleCylinder_pair_toZModPow_inv]))⟩

private lemma exists_pairCycleCross5_of_growsAtLevel_two {m l : ℕ} (hm : 2 ≤ m)
    (hm20 : m % 20 = 19) {x : ℤ_[5]}
    {σ : Finset (ZMod (5 ^ (padicValNat 5 (m + 1) + l + 1)))}
    (hx_ball : x ∈ padicBall 5 padicFiveI 1)
    (hx_cyl : x ∈ cycleCylinder (padicValNat 5 (m + 1) + l + 1) σ)
    (hg : GrowsAtLevel (monomialPoly 5 m) (padicValNat 5 (m + 1) + l + 1) 2 σ) :
    let t := padicValNat 5 (m + 1)
    ∃ (a : Fin (5 ^ (t - 1))) (i : Fin 4), σ = pairCycleCross5 t l a i := by
  intro t
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  have him2 : padicFiveI ^ (m ^ 2 - 1) = 1 := by
    have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
    have hsq : m ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, show m % 4 = 3 by omega]
    rw [padicFiveI_pow_mod_four, show (m ^ 2 - 1) % 4 = 0 by omega, pow_zero]
  rcases enatVal_sub_eq_of_growsAtLevel_two_Z5 hm (by omega) padicFiveI_pow_four him2
    hx_ball hx_cyl hg with ⟨hxne, hvx⟩
  have hx_mem : x ∈ padicBall 5 padicFiveI 1 \ {padicFiveI} := ⟨hx_ball, hxne⟩
  rw [← biUnion_puncturedSubball padicFiveI ht1] at hx_mem
  simp only [Set.mem_iUnion] at hx_mem; rcases hx_mem with ⟨l', a, i, hx_sub⟩
  have hl' : l' = l := by
    have hsucc : l' + 1 = l + 1 := by
      exact_mod_cast (enatVal_sub_eq_of_mem_puncturedSubball ht1 hx_sub).symm.trans hvx
    omega
  subst l'
  refine ⟨a, i, (hg.1.eq_or_disjoint
    (growsAtLevel_two_of_pairCycleCross5 hm hm20 l a i).1).elim (fun h ↦ h.1)
    (fun hd ↦ False.elim (Finset.disjoint_left.mp hd hx_cyl <| by
      change x ∈ cycleCylinder (t + l + 1) (pairCycleCross5 t l a i)
      rw [pairCycleCross5, cycleCylinder_pair_toZModPow_inv]; exact Or.inl hx_sub))⟩

/-- The four nonzero fourth roots of unity $1, -1, \mathfrak{i}, -\mathfrak{i} \in \mathbb{Z}_5$
indexed by `Fin 4`. -/
noncomputable def rootInv5 (j : Fin 4) : ℤ_[5] :=
  match j.val with | 0 => 1 | 1 => -1 | 2 => padicFiveI | _ => -padicFiveI

lemma rootInv5_def (j : Fin 4) :
    rootInv5 j = match j.val with | 0 => 1 | 1 => -1 | 2 => padicFiveI | _ => -padicFiveI := rfl

lemma rootInv5_pow_four (j : Fin 4) : rootInv5 j ^ 4 = 1 := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · exact one_pow 4
  · change (-1 : ℤ_[5]) ^ 4 = 1; norm_num
  · exact padicFiveI_pow_four
  · exact neg_padicFiveI_pow_four
  · omega

private lemma toZMod_rootInv5 (j : Fin 4) :
    PadicInt.toZMod (rootInv5 j) =
      match j.val with | 0 => 1 | 1 => 4 | 2 => 2 | _ => 3 := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · exact map_one _
  · change PadicInt.toZMod (-1 : ℤ_[5]) = 4; rw [map_neg, map_one]; decide
  · exact toZMod_padicFiveI
  · exact toZMod_neg_padicFiveI
  · omega

private lemma disjoint_padicBall_rootInv5 :
    Pairwise (fun j₁ j₂ : Fin 4 ↦
      Disjoint (padicBall 5 (rootInv5 j₁) 1) (padicBall 5 (rootInv5 j₂) 1)) := fun j₁ j₂ hne ↦
  disjoint_padicBall_five_one fun heq ↦ hne <| by
    rw [toZMod_rootInv5, toZMod_rootInv5] at heq
    rcases j₁ with ⟨_ | _ | _ | _ | k₁, hk₁⟩ <;> rcases j₂ with ⟨_ | _ | _ | _ | k₂, hk₂⟩
    all_goals first | rfl | omega | (exfalso; dsimp only at heq; revert heq; decide)

lemma rootInv5_pow_m_add_one {m : ℕ} (hm20 : m % 20 = 9) (j : Fin 4) :
    rootInv5 j ^ (m + 1) = rootInv5 j ^ 2 := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · simp [rootInv5]
  · change (-1 : ℤ_[5]) ^ (m + 1) = (-1 : ℤ_[5]) ^ 2
    have hev : Even (m + 1) := ⟨(m + 1) / 2, by omega⟩
    rw [hev.neg_one_pow]; norm_num
  · change padicFiveI ^ (m + 1) = padicFiveI ^ 2
    rw [padicFiveI_pow_mod_four, show (m + 1) % 4 = 2 by omega]
  · change (-padicFiveI) ^ (m + 1) = (-padicFiveI) ^ 2
    rw [neg_padicFiveI_pow_mod_four, show (m + 1) % 4 = 2 by omega]
  · omega

lemma rootInv5_fin2_pow_m_add_one {m : ℕ} (hm2 : m % 2 = 1) (j : Fin 2) :
    rootInv5 (fin2ToFin4 j) ^ (m + 1) = rootInv5 (fin2ToFin4 j) ^ 2 := by
  rcases j with ⟨_ | _ | k, hk⟩
  · simp [rootInv5, fin2ToFin4]
  · change (-1 : ℤ_[5]) ^ (m + 1) = (-1 : ℤ_[5]) ^ 2
    have hev : Even (m + 1) := ⟨(m + 1) / 2, by omega⟩
    rw [hev.neg_one_pow]; norm_num
  · omega

lemma pow_m_sq_sub_one_of_odd_Z5 {m : ℕ} (hm : 2 ≤ m) (hm2 : m % 2 = 1) {ζ : ℤ_[5]}
    (hζ4 : ζ ^ 4 = 1) : ζ ^ (m ^ 2 - 1) = 1 := by
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  have hsq : m ^ 2 % 4 = 1 := by
    rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with h | h <;> rw [sq, Nat.mul_mod, h]
  rcases (by omega : 4 ∣ m ^ 2 - 1) with ⟨q, hq⟩; rw [hq, pow_mul, hζ4, one_pow]

lemma pairwise_disjoint_rootInv5_paired {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (5 ^ (t - 1)) × Fin 2 × Fin 4 ↦
      Disjoint (pairedSameBall5 (rootInv5 p.2.2.2) t p.1 p.2.1 p.2.2.1)
        (pairedSameBall5 (rootInv5 q.2.2.2) t q.1 q.2.1 q.2.2.1)) := by
  rintro ⟨l₁, a₁, i₁, j₁⟩ ⟨l₂, a₂, i₂, j₂⟩ hne
  by_cases hj : j₁ = j₂
  · subst hj
    exact @pairwise_disjoint_pairedSameBall5 (rootInv5 j₁) t (rootInv5_pow_four j₁) ht
      (l₁, a₁, i₁) (l₂, a₂, i₂) (fun h ↦ hne <| by
        have hl := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        have ha := congrArg Prod.fst h2; have hi := congrArg Prod.snd h2; subst hl ha hi; rfl)
  · exact (disjoint_padicBall_rootInv5 hj).mono
      (pairedSameBall5_subset_ball_one (rootInv5_pow_four j₁) ht a₁ i₁)
      (pairedSameBall5_subset_ball_one (rootInv5_pow_four j₂) ht a₂ i₂)

lemma pairwise_disjoint_mod19_sum {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : (ℕ × Fin (5 ^ (t - 1)) × Fin 2 × Fin 2) ⊕
        (ℕ × Fin (5 ^ (t - 1)) × Fin 4) ↦
      Disjoint
        (Sum.elim
          (fun idx ↦ pairedSameBall5 (rootInv5 (fin2ToFin4 idx.2.2.2)) t idx.1 idx.2.1 idx.2.2.1)
          (fun idx ↦ pairedCrossBall5 t idx.1 idx.2.1 idx.2.2) p)
        (Sum.elim
          (fun idx ↦ pairedSameBall5 (rootInv5 (fin2ToFin4 idx.2.2.2)) t idx.1 idx.2.1 idx.2.2.1)
          (fun idx ↦ pairedCrossBall5 t idx.1 idx.2.1 idx.2.2) q)) := by
  have hdi : ∀ j : Fin 2, Disjoint (padicBall 5 (rootInv5 (fin2ToFin4 j)) 1)
      (padicBall 5 padicFiveI 1 ∪ padicBall 5 (-padicFiveI) 1) := fun j ↦
    Set.disjoint_union_right.mpr
      ⟨@disjoint_padicBall_rootInv5 (fin2ToFin4 j) 2 (fun h ↦ by
        have hv : j.val = 2 := congrArg Fin.val h; omega),
       @disjoint_padicBall_rootInv5 (fin2ToFin4 j) 3 (fun h ↦ by
        have hv : j.val = 3 := congrArg Fin.val h; omega)⟩
  rintro (⟨l₁, a₁, i₁, j₁⟩ | ⟨l₁, a₁, i₁⟩) (⟨l₂, a₂, i₂, j₂⟩ | ⟨l₂, a₂, i₂⟩) hne
  · simp only [Sum.elim_inl]
    exact @pairwise_disjoint_rootInv5_paired t ht (l₁, a₁, i₁, fin2ToFin4 j₁)
      (l₂, a₂, i₂, fin2ToFin4 j₂) fun h ↦ hne <| by
        have hl := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        have ha := congrArg Prod.fst h2; have h3 := congrArg Prod.snd h2
        have hi := congrArg Prod.fst h3
        have hj : j₁ = j₂ := Fin.ext (congrArg (fun k : Fin 4 ↦ k.val) (congrArg Prod.snd h3))
        subst hl ha hi hj; rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    exact (hdi j₁).mono (pairedSameBall5_subset_ball_one (rootInv5_pow_four _) ht a₁ i₁)
      (pairedCrossBall5_subset_balls ht a₂ i₂)
  · simp only [Sum.elim_inl, Sum.elim_inr]
    exact (hdi j₂).symm.mono (pairedCrossBall5_subset_balls ht a₁ i₁)
      (pairedSameBall5_subset_ball_one (rootInv5_pow_four _) ht a₂ i₂)
  · simp only [Sum.elim_inr]
    exact @pairwise_disjoint_pairedCrossBall5 t ht (l₁, a₁, i₁) (l₂, a₂, i₂)
      (fun h ↦ hne (congrArg Sum.inr h))

private lemma inj_of_pairwise_disjoint_cyl {α : Type*} {L : ℕ} {φ : α → Finset (ZMod (5 ^ L))}
    (hne : ∀ a, (cycleCylinder L (φ a)).Nonempty)
    (hdisj : Pairwise fun a b ↦ Disjoint (cycleCylinder L (φ a)) (cycleCylinder L (φ b))) :
    Function.Injective φ := fun a _ hab ↦ by_contra fun hne_ab ↦
  let ⟨_, hx⟩ := hne a; Set.disjoint_left.mp (hdisj hne_ab) hx (hab ▸ hx)

end ModFiveInverseHelpers

/-! ### 2. Growing-Cycle Counts for $m \equiv -1 \pmod 5$ -/

section PropModFiveInverse

/-- For $m \ge 2$ with $m \equiv 4 \pmod{10}$ and $t = \nu_5(m + 1)$, the monomial polynomial
$X^m$ over $\mathbb{Z}_5$ has exactly $2 \cdot 5^{t - 1}$ growing $2$-cycles at every level
$L \ge t + 1$. -/
theorem prop_Z5_mod10_eq_4 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 4) {L : ℕ}
    (hL : padicValNat 5 (m + 1) + 1 ≤ L) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 2 σ}.ncard =
      2 * 5 ^ (padicValNat 5 (m + 1) - 1) := by
  set t := padicValNat 5 (m + 1)
  have hm5 : m % 5 = 4 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  have hm2_div4 : 4 ∣ m ^ 2 := by
    rcases (by omega : 2 ∣ m) with ⟨q, hq⟩; exact ⟨q ^ 2, by rw [hq]; ring⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  let φ : Fin (5 ^ (t - 1)) × Fin 2 → Finset (ZMod (5 ^ (t + l + 1))) :=
    fun p ↦ pairCycleSame5 1 t l p.1 p.2
  have hset : {σ : Finset (ZMod (5 ^ (t + l + 1))) |
      GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 2 σ} = Set.range φ := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, φ]
    refine ⟨fun hg ↦ ?_, fun ⟨a, i, h⟩ ↦ h ▸
      growsAtLevel_two_of_pairCycleSame5 hm hm5 (one_pow 4) (by norm_num) (one_pow _) l a i⟩
    rcases hg.1.nonempty with ⟨u, hu⟩
    rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 5) (t + l + 1)) u with ⟨x, rfl⟩
    have hx_ne0 := toZMod_ne_zero_of_growsAtLevel_two hm hu hg
    have hx_ball : x ∈ padicBall 5 1 1 := by
      have hdvd := dvd_iterate_sub_of_mem_cycleCylinder hg.1 hu
      rw [monomialPoly_eval_iter_two_inv] at hdvd
      have hdvd' : (5 : ℤ_[5]) ^ (t + l + 1) ∣ x ^ (m ^ 2) - x := by
        simpa only [Nat.cast_ofNat] using hdvd
      have h0 := (five_dvd_iff_toZMod_zero _).mp
        ((dvd_pow_self (5 : ℤ_[5]) (by omega : t + l + 1 ≠ 0)).trans hdvd')
      rw [map_sub, map_pow, sub_eq_zero] at h0
      rcases hm2_div4 with ⟨q, hq⟩
      rw [hq, pow_mul, zmod_five_pow_four_inv hx_ne0, one_pow] at h0
      rw [mem_padicBall_five_one_iff_toZMod, map_one]; exact h0.symm
    rcases exists_pairCycleSame5_of_growsAtLevel_two hm hm5 (one_pow 4) (by norm_num)
      (one_pow _) hx_ball hu hg with ⟨a, i, rfl⟩
    exact ⟨a, i, rfl⟩
  have hinj : Function.Injective φ := inj_of_pairwise_disjoint_cyl
    (fun ⟨a, i⟩ ↦ ⟨invCenter5 1 t l a (fin2ToFin4 i), by
      simp only [φ, pairCycleSame5, cycleCylinder_pair_toZModPow_inv]
      exact Or.inl (center_mem_padicBall 5 _ _)⟩)
    (fun ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ hne ↦ by
      simp only [φ, pairCycleSame5, cycleCylinder_pair_toZModPow_inv]
      exact @pairwise_disjoint_pairedSameBall5 1 t (one_pow 4) ht1 (l, a₁, i₁) (l, a₂, i₂)
        (fun h ↦ hne (congrArg Prod.snd h)))
  rw [hset, Set.ncard_range_of_injective hinj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring

/-- For $m \ge 2$ with $m \equiv 9 \pmod{10}$ and $t = \nu_5(m + 1)$, the monomial polynomial
$X^m$ over $\mathbb{Z}_5$ has exactly $8 \cdot 5^{t - 1}$ growing $2$-cycles at every level
$L \ge t + 1$. -/
theorem prop_Z5_mod10_eq_9 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 9) {L : ℕ}
    (hL : padicValNat 5 (m + 1) + 1 ≤ L) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 2 σ}.ncard =
      8 * 5 ^ (padicValNat 5 (m + 1) - 1) := by
  set t := padicValNat 5 (m + 1)
  have hm5 : m % 5 = 4 := by omega
  have hm2 : m % 2 = 1 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  rcases (by omega : m % 20 = 9 ∨ m % 20 = 19) with hm20 | hm20
  · let φ : Fin (5 ^ (t - 1)) × Fin 2 × Fin 4 → Finset (ZMod (5 ^ (t + l + 1))) :=
      fun p ↦ pairCycleSame5 (rootInv5 p.2.2) t l p.1 p.2.1
    have hset : {σ : Finset (ZMod (5 ^ (t + l + 1))) |
        GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 2 σ} = Set.range φ := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, φ]
      refine ⟨fun hg ↦ ?_, fun ⟨a, i, j, h⟩ ↦ h ▸
        growsAtLevel_two_of_pairCycleSame5 hm hm5 (rootInv5_pow_four j)
          (rootInv5_pow_m_add_one hm20 j) (pow_m_sq_sub_one_of_odd_Z5 hm hm2 (rootInv5_pow_four j))
          l a i⟩
      rcases hg.1.nonempty with ⟨u, hu⟩
      rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 5) (t + l + 1)) u with ⟨x, rfl⟩
      have hx_ne0 := toZMod_ne_zero_of_growsAtLevel_two hm hu hg
      have ⟨j, hx_ball⟩ : ∃ j : Fin 4, x ∈ padicBall 5 (rootInv5 j) 1 := by
        rcases zmod_five_cases_inv (PadicInt.toZMod x) with h0 | h1 | h2 | h3 | h4
        · exact False.elim (hx_ne0 h0)
        · exact ⟨0, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_rootInv5]; exact h1⟩
        · exact ⟨2, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_rootInv5]; exact h2⟩
        · exact ⟨3, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_rootInv5]; exact h3⟩
        · exact ⟨1, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_rootInv5]; exact h4⟩
      rcases exists_pairCycleSame5_of_growsAtLevel_two hm hm5 (rootInv5_pow_four j)
        (rootInv5_pow_m_add_one hm20 j) (pow_m_sq_sub_one_of_odd_Z5 hm hm2 (rootInv5_pow_four j))
        hx_ball hu hg with ⟨a, i, rfl⟩
      exact ⟨a, i, j, rfl⟩
    have hinj : Function.Injective φ := inj_of_pairwise_disjoint_cyl
      (fun ⟨a, i, j⟩ ↦ ⟨invCenter5 (rootInv5 j) t l a (fin2ToFin4 i), by
        simp only [φ, pairCycleSame5, cycleCylinder_pair_toZModPow_inv]
        exact Or.inl (center_mem_padicBall 5 _ _)⟩)
      (fun ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩ hne ↦ by
        simp only [φ, pairCycleSame5, cycleCylinder_pair_toZModPow_inv]
        exact @pairwise_disjoint_rootInv5_paired t ht1 (l, a₁, i₁, j₁) (l, a₂, i₂, j₂)
          (fun h ↦ hne (congrArg Prod.snd h)))
    rw [hset, Set.ncard_range_of_injective hinj]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring
  · let φ : (Fin (5 ^ (t - 1)) × Fin 2 × Fin 2) ⊕ (Fin (5 ^ (t - 1)) × Fin 4) →
        Finset (ZMod (5 ^ (t + l + 1))) :=
      Sum.elim (fun p ↦ pairCycleSame5 (rootInv5 (fin2ToFin4 p.2.2)) t l p.1 p.2.1)
        (fun p ↦ pairCycleCross5 t l p.1 p.2)
    have hset : {σ : Finset (ZMod (5 ^ (t + l + 1))) |
        GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 2 σ} = Set.range φ := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun hg ↦ ?_, fun ⟨p, h⟩ ↦ h ▸ by
        rcases p with ⟨a, i, j⟩ | ⟨a, i⟩
        · exact growsAtLevel_two_of_pairCycleSame5 hm hm5 (rootInv5_pow_four _)
            (rootInv5_fin2_pow_m_add_one hm2 j)
            (pow_m_sq_sub_one_of_odd_Z5 hm hm2 (rootInv5_pow_four _)) l a i
        · exact growsAtLevel_two_of_pairCycleCross5 hm hm20 l a i⟩
      rcases hg.1.nonempty with ⟨u, hu⟩
      rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 5) (t + l + 1)) u with ⟨x, rfl⟩
      have hx_ne0 := toZMod_ne_zero_of_growsAtLevel_two hm hu hg
      have hsame : ∀ j : Fin 2, x ∈ padicBall 5 (rootInv5 (fin2ToFin4 j)) 1 →
          ∃ p, φ p = σ := fun j hxb ↦ by
        rcases exists_pairCycleSame5_of_growsAtLevel_two hm hm5 (rootInv5_pow_four _)
          (rootInv5_fin2_pow_m_add_one hm2 j)
          (pow_m_sq_sub_one_of_odd_Z5 hm hm2 (rootInv5_pow_four _)) hxb hu hg with ⟨a, i, rfl⟩
        exact ⟨Sum.inl (a, i, j), rfl⟩
      have hcross : ∀ w, w ∈ padicBall 5 padicFiveI 1 → w ∈ cycleCylinder (t + l + 1) σ →
          ∃ p, φ p = σ := fun w hwb hwc ↦ by
        rcases exists_pairCycleCross5_of_growsAtLevel_two hm hm20 hwb hwc hg with ⟨a, i, rfl⟩
        exact ⟨Sum.inr (a, i), rfl⟩
      rcases zmod_five_cases_inv (PadicInt.toZMod x) with h0 | h1 | h2 | h3 | h4
      · exact False.elim (hx_ne0 h0)
      · exact hsame 0 (by rw [mem_padicBall_five_one_iff_toZMod, toZMod_rootInv5]; exact h1)
      · exact hcross x (by rw [mem_padicBall_five_one_iff_toZMod, toZMod_padicFiveI]; exact h2) hu
      · exact hcross (x ^ m) (by
          rw [mem_padicBall_five_one_iff_toZMod, toZMod_padicFiveI, map_pow, h3,
            zmod_five_pow_mod_four_inv (by decide : (3 : ZMod 5) ≠ 0), show m % 4 = 3 by omega]
          decide) (by
          rw [mem_cycleCylinder_iff, ← monomialMap_apply, ← eval_monomialPoly_apply,
            ← evalModPow_toZModPow, (hg.1.forall_mem _ hu).2.2]
          exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩)
      · exact hsame 1 (by rw [mem_padicBall_five_one_iff_toZMod, toZMod_rootInv5]; exact h4)
    have hinj : Function.Injective φ := inj_of_pairwise_disjoint_cyl
      (fun p ↦ by
        rcases p with ⟨a, i, j⟩ | ⟨a, i⟩
        · exact ⟨invCenter5 (rootInv5 (fin2ToFin4 j)) t l a (fin2ToFin4 i), by
            simp only [φ, Sum.elim_inl, pairCycleSame5, cycleCylinder_pair_toZModPow_inv]
            exact Or.inl (center_mem_padicBall 5 _ _)⟩
        · exact ⟨invCenter5 padicFiveI t l a i, by
            simp only [φ, Sum.elim_inr, pairCycleCross5, cycleCylinder_pair_toZModPow_inv]
            exact Or.inl (center_mem_padicBall 5 _ _)⟩)
      (fun p q hne ↦ by
        let lift := Sum.map (fun r : Fin (5 ^ (t - 1)) × Fin 2 × Fin 2 ↦ (l, r))
          (fun r : Fin (5 ^ (t - 1)) × Fin 4 ↦ (l, r))
        have hne' : lift p ≠ lift q := fun h ↦ hne <| by
          rcases p with p | p <;> rcases q with q | q <;> cases h
          · exact congrArg Sum.inl rfl
          · exact congrArg Sum.inr rfl
        have hd := @pairwise_disjoint_mod19_sum t ht1 (lift p) (lift q) hne'
        rcases p with ⟨a₁, i₁, j₁⟩ | ⟨a₁, i₁⟩ <;> rcases q with ⟨a₂, i₂, j₂⟩ | ⟨a₂, i₂⟩ <;>
          simpa only [φ, lift, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
            pairCycleSame5, pairCycleCross5, cycleCylinder_pair_toZModPow_inv,
            pairedSameBall5, pairedCrossBall5] using hd)
    rw [hset, Set.ncard_range_of_injective hinj]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring

end PropModFiveInverse


end Papers.arxiv_1909_05605
