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

public import Papers.arxiv_1909_05605.PrimeTwo
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Minimal Decomposition of Monomials on $\mathbb{Z}_2$ for $m \equiv 3 \pmod 4$

This module formalizes in Lean under standard Lean axioms the weakly growing cycle analysis and
minimal decomposition of monomial maps $f(x) = x^m$ ($m \ge 2$, $m \equiv 3 \pmod 4$) on the ring
of $2$-adic integers $\mathbb{Z}_2$ from Section 3 of Myunghyun Jung and Donggyun Kim, *Dynamic
Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`):

1. **Weakly growing $1$-cycles and level-$(t + l + 3)$ lifts**: for $t = v_2(m + 1) \ge 2$ and
   every $l \in \mathbb{N}$, the two distinct $1$-cycles $\{1 + 2^{l+2}\}$ and $\{-1 + 2^{l+2}\}$
   are the exact weakly growing $1$-cycles at level $l + 3$, and all $2^{t-1}$ lifts of each at
   level $t + l + 3$ have length $2$ and strongly grow (`prop_Z2_mod4_eq_3`).
2. **Minimal decomposition**: the two-ball unions `minCompZ2Mod4Eq3` (with guarded unit centers
   `isUnit_center_Z2Mod4Eq3` and explicit inverse identities `mul_inverse_center_Z2Mod4Eq3`)
   assemble the minimal decomposition of $\mathbb{Z}_2$ together with the fixed-point set
   $\{0, 1, -1\}$ and the punctured attracting basin $2\mathbb{Z}_2 \setminus \{0\}$
   (`thm_Z2_mod4_eq_3`).

## Main declarations

- `Papers.arxiv_1909_05605.prop_Z2_mod4_eq_3`.
- `Papers.arxiv_1909_05605.minCompZ2Mod4Eq3`,
  `Papers.arxiv_1909_05605.isUnit_center_Z2Mod4Eq3`,
  `Papers.arxiv_1909_05605.mul_inverse_center_Z2Mod4Eq3`,
  `Papers.arxiv_1909_05605.thm_Z2_mod4_eq_3`.

## Source correspondence

- Section 3, Proposition 3.5: `prop_Z2_mod4_eq_3`.
- Section 3, Theorem 3.6 (2): `minCompZ2Mod4Eq3`, `isUnit_center_Z2Mod4Eq3`,
  `mul_inverse_center_Z2Mod4Eq3`, `thm_Z2_mod4_eq_3`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### Weakly Growing Cycles and Minimal Decomposition for $m \equiv 3 \pmod 4$ -/

section Mod4Eq3

private lemma two_dvd_iff_toZMod_eq_zero (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  simpa using (PadicInt.toZMod_eq_zero_iff_dvd x).symm

private lemma toZModPow_two_eq_iff_dvd_sub_two (n : ℕ) {x y : ℤ_[2]} :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (2 : ℤ_[2]) ^ n ∣ y - x := by
  simpa using PadicInt.toZModPow_eq_iff_dvd_sub (p := 2) n

private lemma enatVal_monomial_sub_of_mod4_eq_3 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 3)
    {ε w : ℤ_[2]} {n : ℕ} (hε : ε = 1 ∨ ε = -1) (hn : 2 ≤ n) (hw : ¬ (2 : ℤ_[2]) ∣ w) :
    PadicInt.enatVal ((ε + (2 : ℤ_[2]) ^ n * w) ^ m - (ε + (2 : ℤ_[2]) ^ n * w)) =
      ((n + 1 : ℕ) : ℕ∞) := by
  have hodd_m : Odd m := Nat.odd_iff.mpr (by omega)
  have hε_pow_m : ε ^ m = ε := by
    rcases hε with rfl | rfl
    · exact one_pow m
    · exact hodd_m.neg_one_pow
  have hε_pow_m1 : ε ^ (m - 1) = 1 := by
    rcases hε with rfl | rfl
    · exact one_pow (m - 1)
    · exact (Nat.even_iff.mpr (by omega : (m - 1) % 2 = 0)).neg_one_pow
  have htay := Ideal.mem_span_singleton.mp
    (Polynomial.eval_add_mul_sub_mem_span_sq (monomialPoly 2 m) ε ((2 : ℤ_[2]) ^ n) w)
  rw [eval_monomialPoly_apply, eval_monomialPoly_apply, monomialMap_apply, monomialMap_apply,
    eval_derivative_monomialPoly, hε_pow_m, hε_pow_m1, mul_one, ← pow_mul] at htay
  have h2n : (2 : ℤ_[2]) ^ (n + 2) ∣
      ((ε + (2 : ℤ_[2]) ^ n * w) ^ m - (ε + (2 : ℤ_[2]) ^ n * w)) -
        ((m : ℤ_[2]) - 1) * ((2 : ℤ_[2]) ^ n * w) := by
    have hdvd : (2 : ℤ_[2]) ^ (n + 2) ∣
        (ε + (2 : ℤ_[2]) ^ n * w) ^ m - (ε + (m : ℤ_[2]) * ((2 : ℤ_[2]) ^ n * w)) :=
      (pow_dvd_pow (2 : ℤ_[2]) (by omega : n + 2 ≤ n * 2)).trans htay
    convert hdvd using 1; ring
  let q : ℕ := (m - 1) / 2
  have hq_eq : m - 1 = 2 * q := by omega
  have hq_odd : q % 2 = 1 := by omega
  have hqw_odd : ¬ (2 : ℤ_[2]) ∣ (q : ℤ_[2]) * w := fun hdvd ↦ by
    have h0 := (two_dvd_iff_toZMod_eq_zero _).mp hdvd
    have hq_mod : PadicInt.toZMod (q : ℤ_[2]) = 1 := by
      apply (toZMod_eq_one_iff_not_two_dvd _).mpr
      have hndvd : ¬ 2 ^ 1 ∣ q := by omega
      simpa using mt (PadicInt.pow_p_dvd_natCast_iff (p := 2) (n := 1) (a := q)).mp hndvd
    rw [map_mul, hq_mod, (toZMod_eq_one_iff_not_two_dvd w).mpr hw, mul_one] at h0
    exact one_ne_zero h0
  have hlin_term : ((m : ℤ_[2]) - 1) * ((2 : ℤ_[2]) ^ n * w) =
      (2 : ℤ_[2]) ^ (n + 1) * ((q : ℤ_[2]) * w) := by
    have hm1_cast : (m : ℤ_[2]) - 1 = ((m - 1 : ℕ) : ℤ_[2]) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hm1_cast, hq_eq, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; ring
  rw [hlin_term] at h2n
  rcases h2n with ⟨u, hu⟩
  have hsum : (ε + (2 : ℤ_[2]) ^ n * w) ^ m - (ε + (2 : ℤ_[2]) ^ n * w) =
      (2 : ℤ_[2]) ^ (n + 1) * ((q : ℤ_[2]) * w + 2 * u) := by
    have h1 := eq_add_of_sub_eq' hu
    rw [h1, show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
  have hunit_odd : ¬ (2 : ℤ_[2]) ∣ (q : ℤ_[2]) * w + 2 * u := by
    rw [two_dvd_iff_toZMod_eq_zero, map_add, map_mul PadicInt.toZMod 2 u,
      (two_dvd_iff_toZMod_eq_zero 2).mp dvd_rfl, zero_mul, add_zero,
      (toZMod_eq_one_iff_not_two_dvd _).mpr hqw_odd]
    exact one_ne_zero
  rw [hsum, PadicInt.enatVal_mul, PadicInt.enatVal_pow, enatVal_two, mul_one,
    enatVal_eq_zero_of_not_two_dvd hunit_odd, add_zero]

private lemma shell_weaklyGrows_iff_mod4_eq_3 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 3)
    (l : ℕ) (σ : Finset (ZMod (2 ^ (l + 3)))) :
    WeaklyGrowsAtLevel (monomialPoly 2 m) (l + 3) 1 σ ↔
      σ = {1 + 2 ^ (l + 2)} ∨ σ = {-1 + 2 ^ (l + 2)} := by
  constructor
  · intro hwg
    rcases Finset.card_eq_one.mp hwg.1.card_eq with ⟨a, rfl⟩
    let x : ℤ_[2] := (a.val : ℤ_[2])
    have hx_cyl : x ∈ cycleCylinder (l + 3) {a} := by simp [x, mem_cycleCylinder_iff]
    rcases hwg.2 x hx_cyl with ⟨ha_mult, hb_shift⟩
    have hx_odd : ¬ (2 : ℤ_[2]) ∣ x := by
      intro h2x
      have hdiv_pow : (2 : ℤ_[2]) ∣ (m : ℤ_[2]) * x ^ (m - 1) :=
        dvd_mul_of_dvd_right (dvd_pow h2x (by omega : m - 1 ≠ 0)) _
      have h0 : PadicInt.toZMod (cycleMultiplier (monomialPoly 2 m) 1 x) = 0 := by
        rw [cycleMultiplier_one, eval_derivative_monomialPoly]
        exact (two_dvd_iff_toZMod_eq_zero _).mp hdiv_pow
      rw [← PadicInt.cast_toZModPow_eq_toZMod (by decide : (2 : ℕ) ≠ 0), ha_mult] at h0
      exact absurd h0 (by decide)
    have hcast_ne0 : (ZMod.cast (PadicInt.toZModPow 2 x) : ZMod 2) ≠ 0 := by
      rw [PadicInt.cast_toZModPow_eq_toZMod (by decide : (2 : ℕ) ≠ 0)]
      exact mt (two_dvd_iff_toZMod_eq_zero x).mpr hx_odd
    let ε : ℤ_[2] := if PadicInt.toZModPow 2 x = 1 then 1 else -1
    have hε_cases : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
    have h4_sub : (2 : ℤ_[2]) ^ 2 ∣ x - ε := by
      rw [← toZModPow_two_eq_iff_dvd_sub_two, eq_comm]
      rcases zmod4_eq_one_or_neg_one_of_cast_ne_zero hcast_ne0 with h1 | hm1
      · simp [ε, h1]
      · have hne1 : PadicInt.toZModPow 2 x ≠ 1 := by rw [hm1]; decide
        dsimp [ε]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, hm1, map_neg, map_one]
    have hx_ne_ε : ¬ (2 : ℤ_[2]) ^ (l + 3) ∣ x - ε := by
      intro hdvd_ε
      have hε_cyl : ε ∈ cycleCylinder (l + 3) {a} := by
        have hmod : PadicInt.toZModPow (l + 3) ε = PadicInt.toZModPow (l + 3) x :=
          (toZModPow_two_eq_iff_dvd_sub_two (l + 3)).mpr hdvd_ε
        rw [mem_cycleCylinder_iff, hmod]
        exact hx_cyl
      have hε_fix : (monomialPoly 2 m).eval ε - ε = 0 := by
        rw [eval_monomialPoly_apply, monomialMap_apply]
        rcases hε_cases with h1 | hm1
        · rw [h1, one_pow, sub_self]
        · rw [hm1, (Nat.odd_iff.mpr (by omega : m % 2 = 1)).neg_one_pow, sub_self]
      have hshift0 : cycleShift (monomialPoly 2 m) (l + 3) 1 ε = 0 := by
        rw [cycleShift_def, Function.iterate_one, hε_fix]
        calc divideByPPow 2 (l + 3) 0
          _ = divideByPPow 2 (l + 3) (((2 : ℕ) : ℤ_[2]) ^ (l + 3) * 0) := by simp
          _ = 0 := divideByPPow_pow_mul 2 (l + 3) 0
      have hb0 := (hwg.2 ε hε_cyl).2
      rw [hshift0, map_zero] at hb0
      exact zero_ne_one hb0
    have hlt_val : PadicInt.enatVal (x - ε) < ((l + 3 : ℕ) : ℕ∞) := by
      by_contra hnot
      push Not at hnot
      exact hx_ne_ε ((two_pow_dvd_iff_le_enatVal_two (l + 3) _).mpr hnot)
    have hge2 : ((2 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (x - ε) :=
      (two_pow_dvd_iff_le_enatVal_two 2 _).mp h4_sub
    cases hv : PadicInt.enatVal (x - ε) with
    | top =>
      rw [hv] at hlt_val
      exact False.elim (not_top_lt hlt_val)
    | coe n =>
      rw [hv] at hlt_val hge2
      have hn_lt : n < l + 3 := Nat.cast_lt.mp hlt_val
      have hn_ge2 : 2 ≤ n := Nat.cast_le.mp hge2
      have hdvd_n : (2 : ℤ_[2]) ^ n ∣ x - ε := by
        rw [two_pow_dvd_iff_le_enatVal_two, hv]
      let w : ℤ_[2] := divideByPPow 2 n (x - ε)
      have hx_eq : x = ε + (2 : ℤ_[2]) ^ n * w :=
        eq_add_of_sub_eq' (pow_mul_divideByPPow hdvd_n).symm
      have hw_val0 : PadicInt.enatVal w = 0 := by
        have heq := enatVal_divideByPPow hdvd_n
        rw [hv] at heq
        change (n : ℕ∞) = (n : ℕ∞) + PadicInt.enatVal w at heq
        cases hvw : PadicInt.enatVal w with
        | top => rw [hvw, add_top] at heq; exact False.elim (ENat.natCast_ne_top _ heq)
        | coe q =>
          rw [hvw, ← Nat.cast_add] at heq
          have hq : q = 0 := by have := Nat.cast_injective heq; omega
          simp [hq]
      have hw_odd : ¬ (2 : ℤ_[2]) ∣ w := fun h2w ↦ by
        have hle1 : (1 : ℕ∞) ≤ PadicInt.enatVal w := by
          rw [← pow_one (2 : ℤ_[2])] at h2w
          exact (two_pow_dvd_iff_le_enatVal_two 1 w).mp h2w
        rw [hw_val0] at hle1
        exact absurd (Nat.cast_le.mp hle1) (by decide)
      have hv_xm : PadicInt.enatVal (x ^ m - x) = ((n + 1 : ℕ) : ℕ∞) := by
        rw [hx_eq]
        exact enatVal_monomial_sub_of_mod4_eq_3 hm hm4 hε_cases hn_ge2 hw_odd
      have hdvd_xm : (2 : ℤ_[2]) ^ (l + 3) ∣ x ^ m - x := by
        simpa [eval_monomialPoly_apply] using
          dvd_iterate_sub_of_mem_cycleCylinder hwg.1 hx_cyl
      have hle_n1 : l + 3 ≤ n + 1 := by
        have hle := (two_pow_dvd_iff_le_enatVal_two (l + 3) (x ^ m - x)).mp hdvd_xm
        rw [hv_xm] at hle
        exact Nat.cast_le.mp hle
      have hn_eq : n = l + 2 := by omega
      subst hn_eq
      rcases two_dvd_sub_one_of_not_two_dvd hw_odd with ⟨z, hz⟩
      have hdvd_c : (2 : ℤ_[2]) ^ (l + 3) ∣ x - (ε + (2 : ℤ_[2]) ^ (l + 2)) :=
        ⟨z, by rw [hx_eq, show ε + (2 : ℤ_[2]) ^ (l + 2) * w - (ε + (2 : ℤ_[2]) ^ (l + 2)) =
          (2 : ℤ_[2]) ^ (l + 2) * (w - 1) by ring, hz, pow_succ]; ring⟩
      have ha_eq : a = PadicInt.toZModPow (l + 3) (ε + (2 : ℤ_[2]) ^ (l + 2)) := by
        have hxa : PadicInt.toZModPow (l + 3) x = a := by simp [x]
        rw [← hxa]
        exact ((toZModPow_two_eq_iff_dvd_sub_two (l + 3)).mpr hdvd_c).symm
      rcases hε_cases with h1 | hm1
      · left; rw [ha_eq, h1]; simp [toZModPow_two]
      · right; rw [ha_eq, hm1]; simp [toZModPow_two]
  · intro hσ
    have hprove : ∀ i : Fin 2,
        WeaklyGrowsAtLevel (monomialPoly 2 m) (l + 3) 1
          {if i = 0 then (1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3))) else -1 + 2 ^ (l + 2)} := by
      intro i
      rw [weaklyGrowsAtLevel_iff_exists (by omega : 2 ≤ l + 3)]
      let c0 : ℤ_[2] := signUnit i + (2 : ℤ_[2]) ^ (l + 2)
      have hc0_val : PadicInt.enatVal (c0 ^ m - c0) = ((l + 3 : ℕ) : ℕ∞) := by
        have hc0_eq : c0 = signUnit i + (2 : ℤ_[2]) ^ (l + 2) * 1 := by simp [c0]
        rw [hc0_eq]
        exact enatVal_monomial_sub_of_mod4_eq_3 hm hm4 (signUnit_eq_one_or_neg_one i)
          (by omega : 2 ≤ l + 2) not_two_dvd_one
      have hdvd_c0 : (2 : ℤ_[2]) ^ (l + 3) ∣ c0 ^ m - c0 := by
        rw [two_pow_dvd_iff_le_enatVal_two, hc0_val]
      have hcyc : IsCycleAtLevel (monomialPoly 2 m) (l + 3) 1
          {if i = 0 then (1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3))) else -1 + 2 ^ (l + 2)} := by
        rw [isCycleAtLevel_singleton_iff]
        refine ⟨by omega, ?_⟩
        have hc_mod : (if i = 0 then (1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3)))
            else -1 + 2 ^ (l + 2)) = PadicInt.toZModPow (l + 3) c0 := by
          dsimp [c0]; rw [signUnit_def]; split_ifs <;> simp [toZModPow_two]
        rw [hc_mod, evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply,
          toZModPow_two_eq_iff_dvd_sub_two, dvd_sub_comm]
        exact hdvd_c0
      have hc0_shell : c0 ∈ oddShell l i := by
        rw [oddShell_def]; exact center_mem_padicBall 2 c0 (l + 3)
      have hc0_cyl : c0 ∈ cycleCylinder (l + 3)
          {if i = 0 then (1 + 2 ^ (l + 2) : ZMod (2 ^ (l + 3))) else -1 + 2 ^ (l + 2)} := by
        rwa [← oddShell_eq_cycleCylinder]
      refine ⟨hcyc, c0, hc0_cyl, ?_, ?_⟩
      · rw [cycleMultiplier_one, eval_derivative_monomialPoly]
        have hc0_odd : ¬ (2 : ℤ_[2]) ∣ c0 := not_two_dvd_of_mem_oddShell hc0_shell
        have hm_mod4 : PadicInt.toZModPow 2 (m : ℤ_[2]) = 3 := by
          have h4m : (2 : ℤ_[2]) ^ 2 ∣ (m : ℤ_[2]) - 3 := by
            have hcast : ((m - 3 : ℕ) : ℤ_[2]) = (m : ℤ_[2]) - 3 := by
              rw [Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_ofNat]
            rw [← hcast]
            simpa using (PadicInt.pow_p_dvd_natCast_iff (p := 2) (n := 2) (a := m - 3)).mpr
              (by omega)
          rw [← map_ofNat (PadicInt.toZModPow (p := 2) 2) 3]
          exact ((toZModPow_two_eq_iff_dvd_sub_two 2).mpr h4m).symm
        have hc0_pow_mod4 : PadicInt.toZModPow 2 (c0 ^ (m - 1)) = 1 :=
          toZModPow_two_even_pow_of_not_two_dvd hc0_odd (by omega : 2 ∣ m - 1)
        rw [map_mul, hm_mod4, hc0_pow_mod4, mul_one]
      · have hvalB0 : cycleValB (monomialPoly 2 m) (l + 3) 1 c0 = 0 := by
          have heq := enatVal_iterate_sub_eq_add_cycleValB hcyc hc0_cyl
          rw [Function.iterate_one, eval_monomialPoly_apply, monomialMap_apply, hc0_val] at heq
          cases hvb : cycleValB (monomialPoly 2 m) (l + 3) 1 c0 with
          | top => rw [hvb, add_top] at heq; exact False.elim (ENat.natCast_ne_top _ heq)
          | coe q =>
            rw [hvb, ← Nat.cast_add] at heq
            have hq : q = 0 := by have := Nat.cast_injective heq; omega
            simp [hq]
        apply (toZMod_eq_one_iff_not_two_dvd _).mpr
        intro h2s
        have hle1 : (1 : ℕ∞) ≤ cycleValB (monomialPoly 2 m) (l + 3) 1 c0 := by
          rw [← pow_one (2 : ℤ_[2])] at h2s
          exact (two_pow_dvd_iff_le_enatVal_two 1 _).mp h2s
        rw [hvalB0] at hle1
        exact absurd (Nat.cast_le.mp hle1) (by decide)
    rcases hσ with rfl | rfl
    · simpa using hprove 0
    · simpa using hprove 1

private lemma shell_lift_stronglySplits_and_valB_mod4_eq_3 {m : ℕ} (hm : 2 ≤ m)
    (hm4 : m % 4 = 3) (l : ℕ) (i : Fin 2) :
    let t := padicValNat 2 (m + 1)
    let σ₀ : Finset (ZMod (2 ^ (l + 3))) :=
      {if i = 0 then 1 + 2 ^ (l + 2) else -1 + 2 ^ (l + 2)}
    IsLiftOfCycle (monomialPoly 2 m) (l + 3) σ₀ 2 (cycleLiftSet (l + 3) σ₀) ∧
      StronglySplitsAtLevel (monomialPoly 2 m) (l + 4) 2 (cycleLiftSet (l + 3) σ₀) ∧
      (∀ k' τ, IsLiftOfCycle (monomialPoly 2 m) (l + 3) σ₀ k' τ →
        τ = cycleLiftSet (l + 3) σ₀ ∧ k' = 2) ∧
      (∀ x ∈ cycleCylinder (l + 4) (cycleLiftSet (l + 3) σ₀),
        cycleValB (monomialPoly 2 m) (l + 4) 2 x = ((t - 1 : ℕ) : ℕ∞)) := by
  intro t σ₀
  have hm1_ne : m + 1 ≠ 0 := by omega
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd hm1_ne (by omega)
  rcases exists_pow_two_mul_odd_of_ne_zero hm1_ne with ⟨k, hk_eq, hk_odd⟩
  change m + 1 = 2 ^ t * k at hk_eq
  have hk_pos : 1 ≤ k := by omega
  have hwg : WeaklyGrowsAtLevel (monomialPoly 2 m) (l + 3) 1 σ₀ := by
    rw [shell_weaklyGrows_iff_mod4_eq_3 hm hm4 l σ₀]
    dsimp [σ₀]; split_ifs <;> simp
  rcases stronglySplitsAtLevel_of_weaklyGrowsAtLevel (by omega : 2 ≤ l + 3) hwg with
    ⟨hlift4, hss4, huniq4⟩
  rw [mul_one] at hlift4 hss4 huniq4
  refine ⟨hlift4, hss4, huniq4, fun x hx ↦ ?_⟩
  have hx_shell : x ∈ oddShell l i := by
    rw [cycleCylinder_cycleLiftSet] at hx
    rwa [oddShell_eq_cycleCylinder]
  have hx_odd_raw : ¬ (2 : ℤ_[2]) ∣ x := not_two_dvd_of_mem_oddShell hx_shell
  rw [oddShell_def, mem_padicBall_iff_exists] at hx_shell
  rcases hx_shell with ⟨z, rfl⟩
  simp only [Nat.cast_ofNat] at hx hx_odd_raw ⊢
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
  let k₂ : ℕ := k * (2 ^ (t - 1) * k - 1)
  have h2t1_even : 2 ∣ 2 ^ (t - 1) := dvd_pow_self 2 (by omega : t - 1 ≠ 0)
  have h2t1_pos : 2 ≤ 2 ^ (t - 1) * k := by
    rcases h2t1_even with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := by
      by_contra hu0
      have : 2 ^ (t - 1) = 0 := by omega
      exact (pow_ne_zero _ (by decide)) this
    nlinarith
  have hk₂_odd : k₂ % 2 = 1 := by
    have hfactor2_odd : (2 ^ (t - 1) * k - 1) % 2 = 1 := by
      rcases dvd_mul_of_dvd_left h2t1_even k with ⟨v, hv⟩
      omega
    dsimp [k₂]
    rw [Nat.mul_mod, hk_odd, hfactor2_odd]
  have hm_sq : m ^ 2 = 2 ^ (t + 1) * k₂ + 1 := by
    have hm_eq : m = 2 ^ t * k - 1 := by omega
    have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    have h2t1 : 2 ^ (t + 1) = 4 * 2 ^ (t - 1) := by
      rw [pow_succ, h2t]; ring
    dsimp [k₂]
    zify [(by omega : 1 ≤ 2 ^ (t - 1) * k), (by omega : 1 ≤ 2 ^ t * k)] at hm_eq h2t h2t1 ⊢
    rw [hm_eq, h2t, h2t1]
    ring
  have hlte := dyadic_lte_odd_sign (signUnit_eq_one_or_neg_one i)
    (by omega : 2 ≤ l + 2) (by omega : 1 ≤ t + 1) hk₂_odd hw_odd
  rw [show l + 2 + (t + 1) + 1 = t + l + 4 by omega,
    show l + 2 + (t + 1) = t + l + 3 by omega] at hlte
  have hmul := dvd_mul_odd_sub_two_pow hlte hx_odd
  have hiter2 : (2 : ℤ_[2]) ^ (t + l + 4) ∣
      ((fun y ↦ (monomialPoly 2 m).eval y)^[2]
        (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * z) -
        (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * z)) -
        (2 : ℤ_[2]) ^ (t + l + 3) := by
    rw [eval_monomialPoly, monomialMap_iterate, hx_form, hm_sq,
      pow_succ (signUnit i + (2 : ℤ_[2]) ^ (l + 2) * w)]
    convert hmul using 1
    ring
  have hdvd4 : (2 : ℤ_[2]) ^ (l + 4) ∣
      (fun y ↦ (monomialPoly 2 m).eval y)^[2]
        (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * z) -
        (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * z) := by
    simpa [show l + 3 + 1 = l + 4 by omega] using dvd_iterate_sub_of_mem_cycleCylinder hss4.1 hx
  have hsub_shift : (2 : ℤ_[2]) ^ ((t - 1) + 1) ∣
      cycleShift (monomialPoly 2 m) (l + 4) 2
        (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) * z) -
        (2 : ℤ_[2]) ^ (t - 1) := by
    rw [cycleShift_def, dvd_sub_divideByPPow_two_iff hdvd4,
      ← pow_add, show (l + 4) + ((t - 1) + 1) = t + l + 4 by omega,
      show (l + 4) + (t - 1) = t + l + 3 by omega]
    exact hiter2
  exact enatVal_eq_of_dvd_sub_two_pow hsub_shift

private lemma lifts_mod4_eq_3_at_target {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 3)
    (l : ℕ) (i : Fin 2) :
    let t := padicValNat 2 (m + 1)
    let σ₀ : Finset (ZMod (2 ^ (l + 3))) :=
      {if i = 0 then 1 + 2 ^ (l + 2) else -1 + 2 ^ (l + 2)}
    ∃ Lset : Finset (Finset (ZMod (2 ^ (t + l + 3)))),
      Lset.card = 2 ^ (t - 1) ∧
      (Lset : Set (Finset (ZMod (2 ^ (t + l + 3))))).PairwiseDisjoint
        (cycleCylinder (t + l + 3)) ∧
      oddShell l i = ⋃ τ ∈ Lset, cycleCylinder (t + l + 3) τ ∧
      (∀ k' τ, IsLiftAtLevel (monomialPoly 2 m) (l + 3) (t + l + 3) σ₀ k' τ ↔
        k' = 2 ∧ τ ∈ Lset) ∧
      (∀ τ ∈ Lset, IsLiftAtLevel (monomialPoly 2 m) (l + 3) (t + l + 3) σ₀ 2 τ ∧
        StronglyGrowsAtLevel (monomialPoly 2 m) (t + l + 3) 2 τ ∧
        Dynamics.IsMinimalSubset (monomialMap 2 m) (cycleCylinder (t + l + 3) τ)) := by
  intro t σ₀
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd (by omega : m + 1 ≠ 0) (by omega)
  have hwg : WeaklyGrowsAtLevel (monomialPoly 2 m) (l + 3) 1 σ₀ := by
    rw [shell_weaklyGrows_iff_mod4_eq_3 hm hm4 l σ₀]
    dsimp [σ₀]; split_ifs <;> simp
  rcases shell_lift_stronglySplits_and_valB_mod4_eq_3 hm hm4 l i with
    ⟨hlift4, hss4, huniq4, hval4⟩
  rcases lifts_stronglySplits_at_target (L := t + l + 3) (by omega : 2 ≤ l + 4) hss4
    (by omega : 1 ≤ t - 1) (by omega : t + l + 3 = (l + 4) + (t - 1)) hval4 with
    ⟨Lset, hcard, _, hpwd_cyl, hcyl_eq, hiff4, hsg4⟩
  have hlift_iff : ∀ k' τ,
      IsLiftAtLevel (monomialPoly 2 m) (l + 3) (t + l + 3) σ₀ k' τ ↔
        IsLiftAtLevel (monomialPoly 2 m) (l + 4) (t + l + 3) (cycleLiftSet (l + 3) σ₀) k' τ := by
    intro k' τ
    constructor
    · intro hτ
      rcases isLiftAtLevel_proj_two (by omega : l + 3 ≤ l + 4) (by omega : 1 ≤ l + 4)
        (by omega : l + 4 ≤ t + l + 3) hτ with ⟨k'', -, h34, h4L⟩
      have h34_step := (isLiftAtLevel_succ_iff_isLiftOfCycle hwg.1).mp h34
      rcases huniq4 k'' _ h34_step with ⟨hτ'_eq, -⟩
      rwa [← hτ'_eq]
    · intro h4L
      exact ((isLiftAtLevel_succ_iff_isLiftOfCycle hwg.1).mpr hlift4).trans h4L
  refine ⟨Lset, hcard, hpwd_cyl, ?_, fun k' τ ↦ by rw [hlift_iff, hiff4], fun τ hτ ↦ ?_⟩
  · rw [oddShell_eq_cycleCylinder, ← cycleCylinder_cycleLiftSet (l + 3) σ₀]
    exact hcyl_eq
  · rcases hsg4 τ hτ with ⟨hl4, hsg_τ, hmin_τ⟩
    rw [eval_monomialPoly] at hmin_τ
    exact ⟨(hlift_iff 2 τ).mpr hl4, hsg_τ, hmin_τ⟩

/-- For an exponent $m \ge 2$ with $m \equiv 3 \pmod 4$ and $t = v_2(m + 1)$, we have $t \ge 2$,
$v_2(m + 1) = t$ in $\mathbb{Z}_2$, and for every $l \in \mathbb{N}$ the two distinct $1$-cycles
$\{1 + 2^{l+2}\}$ and $\{-1 + 2^{l+2}\}$ are the exact weakly growing $1$-cycles of $X^m$ at level
$l + 3$, while all $2^{t-1}$ lifts of each at level $t + l + 3$ have length $2$ and strongly grow.
-/
theorem prop_Z2_mod4_eq_3 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 3) :
    let t := padicValNat 2 (m + 1)
    2 ≤ t ∧
    PadicInt.enatVal ((m : ℤ_[2]) + 1) = (t : ℕ∞) ∧
    ∀ l : ℕ,
      let c₁ : ZMod (2 ^ (l + 3)) := 1 + 2 ^ (l + 2)
      let c₂ : ZMod (2 ^ (l + 3)) := -1 + 2 ^ (l + 2)
      c₁ ≠ c₂ ∧
      {σ : Finset (ZMod (2 ^ (l + 3))) |
        WeaklyGrowsAtLevel (monomialPoly 2 m) (l + 3) 1 σ} = {{c₁}, {c₂}} ∧
      (∃ L₁ : Finset (Finset (ZMod (2 ^ (t + l + 3)))),
        L₁.card = 2 ^ (t - 1) ∧
        (∀ k' τ,
          IsLiftAtLevel (monomialPoly 2 m) (l + 3) (t + l + 3) {c₁} k' τ ↔
            k' = 2 ∧ τ ∈ L₁) ∧
        (∀ τ ∈ L₁, StronglyGrowsAtLevel (monomialPoly 2 m) (t + l + 3) 2 τ)) ∧
      (∃ L₂ : Finset (Finset (ZMod (2 ^ (t + l + 3)))),
        L₂.card = 2 ^ (t - 1) ∧
        (∀ k' τ,
          IsLiftAtLevel (monomialPoly 2 m) (l + 3) (t + l + 3) {c₂} k' τ ↔
            k' = 2 ∧ τ ∈ L₂) ∧
        (∀ τ ∈ L₂, StronglyGrowsAtLevel (monomialPoly 2 m) (t + l + 3) 2 τ)) := by
  intro t
  have hm1_ne : m + 1 ≠ 0 := by omega
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd hm1_ne (by omega)
  have hval_m1 : PadicInt.enatVal ((m : ℤ_[2]) + 1) = (t : ℕ∞) := by
    have hcast : (m : ℤ_[2]) + 1 = ((m + 1 : ℕ) : ℤ_[2]) := by push_cast; rfl
    rw [hcast, PadicInt.enatVal_natCast_eq_padicValNat hm1_ne]
  refine ⟨ht2, hval_m1, fun l ↦ ?_⟩
  have hset_eq : {σ : Finset (ZMod (2 ^ (l + 3))) |
      WeaklyGrowsAtLevel (monomialPoly 2 m) (l + 3) 1 σ} =
        {{1 + 2 ^ (l + 2)}, {-1 + 2 ^ (l + 2)}} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact shell_weaklyGrows_iff_mod4_eq_3 hm hm4 l σ
  rcases lifts_mod4_eq_3_at_target hm hm4 l 0 with ⟨L₁, hcard₁, -, -, hiff₁, hsg₁⟩
  rcases lifts_mod4_eq_3_at_target hm hm4 l 1 with ⟨L₂, hcard₂, -, -, hiff₂, hsg₂⟩
  simp only [↓reduceIte, Fin.one_eq_zero_iff] at hiff₁ hsg₁ hiff₂ hsg₂
  exact ⟨shellResidues_ne l, hset_eq,
    ⟨L₁, hcard₁, hiff₁, fun τ hτ ↦ (hsg₁ τ hτ).2.1⟩,
    ⟨L₂, hcard₂, hiff₂, fun τ hτ ↦ (hsg₂ τ hτ).2.1⟩⟩

/-- Minimal component $M_{l,a,i} \subseteq \mathbb{Z}_2$ of $x \mapsto x^m$ when $m \equiv 3
\pmod 4$ and $t = v_2(m + 1)$: for $c = (-1)^i + 2^{l+2} + 2^{l+4} a$, the union of the two
level-$(t + l + 3)$ balls centered at $c$ and at $c^{-1} + 2^{t+l+2}$. -/
noncomputable def minCompZ2Mod4Eq3 (t l : ℕ) (a : Fin (2 ^ (t - 1))) (i : Fin 2) : Set ℤ_[2] :=
  let c : ℤ_[2] :=
    (if i = 0 then (1 : ℤ_[2]) else -1) +
      (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])
  padicBall 2 c (t + l + 3) ∪
    padicBall 2 (Ring.inverse c + (2 : ℤ_[2]) ^ (t + l + 2)) (t + l + 3)

/-- Unfolding lemma for `minCompZ2Mod4Eq3`. -/
lemma minCompZ2Mod4Eq3_def (t l : ℕ) (a : Fin (2 ^ (t - 1))) (i : Fin 2) :
    minCompZ2Mod4Eq3 t l a i =
      let c : ℤ_[2] :=
        (if i = 0 then (1 : ℤ_[2]) else -1) +
          (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])
      padicBall 2 c (t + l + 3) ∪
        padicBall 2 (Ring.inverse c + (2 : ℤ_[2]) ^ (t + l + 2)) (t + l + 3) :=
  rfl

@[simp, grind =]
lemma minCompZ2Mod4Eq3_zero (t l : ℕ) (a : Fin (2 ^ (t - 1))) :
    minCompZ2Mod4Eq3 t l a 0 =
      padicBall 2
        (1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])) (t + l + 3) ∪
      padicBall 2
        (Ring.inverse (1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])) +
          (2 : ℤ_[2]) ^ (t + l + 2)) (t + l + 3) :=
  rfl

@[simp, grind =]
lemma minCompZ2Mod4Eq3_one (t l : ℕ) (a : Fin (2 ^ (t - 1))) :
    minCompZ2Mod4Eq3 t l a 1 =
      padicBall 2
        (-1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])) (t + l + 3) ∪
      padicBall 2
        (Ring.inverse (-1 + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])) +
          (2 : ℤ_[2]) ^ (t + l + 2)) (t + l + 3) :=
  rfl

/-- Every center $c = (-1)^i + 2^{l+2} + 2^{l+4} a \in \mathbb{Z}_2$ appearing in
`minCompZ2Mod4Eq3` is a $2$-adic unit, ensuring `Ring.inverse c` is its genuine multiplicative
inverse in $\mathbb{Z}_2$. -/
theorem isUnit_center_Z2Mod4Eq3 (t l : ℕ) (a : Fin (2 ^ (t - 1))) (i : Fin 2) :
    IsUnit
      ((if i = 0 then (1 : ℤ_[2]) else -1) +
        (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])) := by
  by_contra hnu
  have hdvd : (2 : ℤ_[2]) ∣
      (if i = 0 then (1 : ℤ_[2]) else -1) +
        (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2]) :=
    PadicInt.not_isUnit_iff_dvd.mp hnu
  have h0 := (two_dvd_iff_toZMod_eq_zero _).mp hdvd
  have h20 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := (two_dvd_iff_toZMod_eq_zero 2).mp dvd_rfl
  have hpow1 : PadicInt.toZMod ((2 : ℤ_[2]) ^ (l + 2)) = 0 := by
    rw [map_pow, h20, zero_pow (by omega)]
  have hpow2 : PadicInt.toZMod ((2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])) = 0 := by
    rw [map_mul, map_pow, h20, zero_pow (by omega), zero_mul]
  rw [map_add, map_add, hpow1, hpow2, add_zero, add_zero] at h0
  split_ifs at h0
  · rw [map_one] at h0; exact one_ne_zero h0
  · rw [map_neg, map_one, neg_eq_zero] at h0; exact one_ne_zero h0

/-- Explicit multiplicative-inverse identities $c \cdot c^{-1} = 1$ and $c^{-1} \cdot c = 1$ for
every center $c$ appearing in `minCompZ2Mod4Eq3`. -/
theorem mul_inverse_center_Z2Mod4Eq3 (t l : ℕ) (a : Fin (2 ^ (t - 1))) (i : Fin 2) :
    let c : ℤ_[2] :=
      (if i = 0 then (1 : ℤ_[2]) else -1) +
        (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])
    c * Ring.inverse c = 1 ∧ Ring.inverse c * c = 1 :=
  let hc := isUnit_center_Z2Mod4Eq3 t l a i
  ⟨Ring.mul_inverse_cancel _ hc, Ring.inverse_mul_cancel _ hc⟩

private lemma center_pow_sub_inverse_add_pow_mod4_eq_3 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 3)
    (l : ℕ) (a : Fin (2 ^ (padicValNat 2 (m + 1) - 1))) (i : Fin 2) :
    let t := padicValNat 2 (m + 1)
    let c : ℤ_[2] :=
      signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])
    (2 : ℤ_[2]) ^ (t + l + 3) ∣ c ^ m - (Ring.inverse c + (2 : ℤ_[2]) ^ (t + l + 2)) ∧
      (2 : ℤ_[2]) ^ (l + 4) ∣
        Ring.inverse c - (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3)) := by
  intro t c
  have hm1_ne : m + 1 ≠ 0 := by omega
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd hm1_ne (by omega)
  rcases exists_pow_two_mul_odd_of_ne_zero hm1_ne with ⟨k, hk_eq, hk_odd⟩
  change m + 1 = 2 ^ t * k at hk_eq
  have hc_unit : IsUnit c := by
    dsimp [c]; rw [signUnit_def]; exact isUnit_center_Z2Mod4Eq3 t l a i
  have hmul_inv : Ring.inverse c * c = 1 := Ring.inverse_mul_cancel c hc_unit
  let w : ℤ_[2] := 1 + 4 * (a.val : ℤ_[2])
  have hc_form : c = signUnit i + (2 : ℤ_[2]) ^ (l + 2) * w := by
    dsimp [c, w]
    rw [show l + 4 = (l + 2) + 2 by omega, pow_add]
    ring
  have hw_odd : ¬ (2 : ℤ_[2]) ∣ w := by
    dsimp [w]
    rw [two_dvd_iff_toZMod_eq_zero, map_add, map_one, show (4 : ℤ_[2]) = 2 * 2 by ring,
      map_mul, map_mul, (two_dvd_iff_toZMod_eq_zero 2).mp dvd_rfl, zero_mul, zero_mul, add_zero]
    exact one_ne_zero
  have hlte := dyadic_lte_odd_sign (signUnit_eq_one_or_neg_one i)
    (by omega : 2 ≤ l + 2) (by omega : 1 ≤ t) hk_odd hw_odd
  rw [← hk_eq, ← hc_form, show l + 2 + t + 1 = t + l + 3 by omega,
    show l + 2 + t = t + l + 2 by omega, pow_succ' c m] at hlte
  have hinv_odd : ¬ (2 : ℤ_[2]) ∣ Ring.inverse c := fun h2inv ↦
    not_two_dvd_one (hmul_inv ▸ dvd_mul_of_dvd_left h2inv c)
  have h1 : (2 : ℤ_[2]) ^ (t + l + 3) ∣
      Ring.inverse c * ((c * c ^ m - 1) - (2 : ℤ_[2]) ^ (t + l + 2)) :=
    dvd_mul_of_dvd_right hlte (Ring.inverse c)
  have h2 : (2 : ℤ_[2]) ^ (t + l + 3) ∣
      (2 : ℤ_[2]) ^ (t + l + 2) * (Ring.inverse c - 1) := by
    rw [show t + l + 3 = (t + l + 2) + 1 by omega, pow_succ]
    exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ (t + l + 2)) (two_dvd_sub_one_of_not_two_dvd hinv_odd)
  have hpow_congr : (2 : ℤ_[2]) ^ (t + l + 3) ∣
      c ^ m - (Ring.inverse c + (2 : ℤ_[2]) ^ (t + l + 2)) := by
    have hlin : c ^ m - (Ring.inverse c + (2 : ℤ_[2]) ^ (t + l + 2)) =
        Ring.inverse c * ((c * c ^ m - 1) - (2 : ℤ_[2]) ^ (t + l + 2)) +
          (2 : ℤ_[2]) ^ (t + l + 2) * (Ring.inverse c - 1) := by
      have hccm : Ring.inverse c * (c * c ^ m) = c ^ m := by
        rw [← mul_assoc, hmul_inv, one_mul]
      rw [mul_sub, mul_sub, mul_one, hccm]
      ring
    rw [hlin]
    exact dvd_add h1 h2
  have hε_sq : (signUnit i) ^ 2 = 1 := by
    rcases signUnit_eq_one_or_neg_one i with hs | hs <;> simp [hs]
  have hprod_approx : (2 : ℤ_[2]) ^ (l + 4) ∣
      c * (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3)) - 1 := by
    dsimp [c]
    have hlin : (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])) *
          (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3)) - 1 =
        (2 : ℤ_[2]) ^ (l + 4) *
          (signUnit i +
            (a.val : ℤ_[2]) * (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3))) +
          (2 : ℤ_[2]) ^ (2 * l + 4) * 3 := by
      rw [show l + 3 = (l + 2) + 1 by omega, show l + 4 = (l + 2) + 2 by omega,
        show 2 * l + 4 = (l + 2) * 2 by omega, pow_succ, pow_add, pow_mul]
      linear_combination hε_sq
    rw [hlin]
    exact dvd_add ⟨_, rfl⟩
      (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) (by omega : l + 4 ≤ 2 * l + 4)) 3)
  have hinv_congr : (2 : ℤ_[2]) ^ (l + 4) ∣
      Ring.inverse c - (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3)) := by
    have hmul_p := dvd_mul_of_dvd_right hprod_approx (Ring.inverse c)
    have hlin : Ring.inverse c - (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3)) =
        -(Ring.inverse c *
          (c * (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3)) - 1)) := by
      have hrc : Ring.inverse c *
          (c * (signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3))) =
          signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 3) := by
        rw [← mul_assoc, hmul_inv, one_mul]
      rw [mul_sub, mul_one, hrc]
      ring
    rw [hlin, dvd_neg]
    exact hmul_p
  exact ⟨hpow_congr, hinv_congr⟩

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_2$ for $m \ge 2$ with
$m \equiv 3 \pmod 4$: with $t = v_2(m + 1)$, $\mathbb{Z}_2$ decomposes into the fixed-point set
$\{0, 1, -1\}$, the pairwise-disjoint minimal two-ball unions `minCompZ2Mod4Eq3 t l a i`
($(l, a, i) \in \mathbb{N} \times \mathrm{Fin}(2^{t-1}) \times \mathrm{Fin}(2)$), and the
remainder $2\mathbb{Z}_2 \setminus \{0\}$ of the attracting basin $2\mathbb{Z}_2$ of $\{0\}$. -/
theorem thm_Z2_mod4_eq_3 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 3) :
    let t := padicValNat 2 (m + 1)
    IsMinimalDecomposition (monomialMap 2 m) ({0, 1, -1} : Set ℤ_[2])
      (fun idx : ℕ × Fin (2 ^ (t - 1)) × Fin 2 ↦
        minCompZ2Mod4Eq3 t idx.1 idx.2.1 idx.2.2)
      (padicBall 2 0 1 \ {0}) ∧
    {x : ℤ_[2] | Function.IsFixedPt (monomialMap 2 m) x} = {0, 1, -1} ∧
    attractingBasin (monomialMap 2 m) {0} = padicBall 2 0 1 := by
  classical
  intro t
  have hm1_ne : m + 1 ≠ 0 := by omega
  have ht2 : 2 ≤ t := two_le_padicValNat_of_four_dvd hm1_ne (by omega)
  have hshell_part : ∀ (l : ℕ) (i : Fin 2),
      (⋃ a : Fin (2 ^ (t - 1)), minCompZ2Mod4Eq3 t l a i) = oddShell l i ∧
      Pairwise (fun a₁ a₂ : Fin (2 ^ (t - 1)) ↦
        Disjoint (minCompZ2Mod4Eq3 t l a₁ i) (minCompZ2Mod4Eq3 t l a₂ i)) ∧
      (∀ a : Fin (2 ^ (t - 1)), Dynamics.IsMinimalSubset (monomialMap 2 m)
        (minCompZ2Mod4Eq3 t l a i)) := by
    intro l i
    rcases lifts_mod4_eq_3_at_target hm hm4 l i with
      ⟨Lset, hcard_L, hpwd_cyl, hcyl_eq, _, hsg_L⟩
    let cOf : Fin (2 ^ (t - 1)) → ℤ_[2] := fun a ↦
      signUnit i + (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])
    have hcomp_eq : ∀ a : Fin (2 ^ (t - 1)),
        minCompZ2Mod4Eq3 t l a i =
          padicBall 2 (cOf a) (t + l + 3) ∪
            padicBall 2 (Ring.inverse (cOf a) + (2 : ℤ_[2]) ^ (t + l + 2)) (t + l + 3) := by
      intro a
      rw [minCompZ2Mod4Eq3_def]
      dsimp [cOf]
      rw [signUnit_def]
    have hc_in_shell : ∀ a : Fin (2 ^ (t - 1)), cOf a ∈ oddShell l i := by
      intro a
      rw [oddShell_def, mem_padicBall_iff]
      refine ⟨2 * (a.val : ℤ_[2]), ?_⟩
      dsimp [cOf]
      rw [show l + 4 = (l + 3) + 1 by omega, pow_succ]
      ring
    have hex_τ : ∀ a : Fin (2 ^ (t - 1)),
        ∃ τ ∈ Lset, cycleCylinder (t + l + 3) τ = minCompZ2Mod4Eq3 t l a i := by
      intro a
      have hmem := hc_in_shell a
      rw [hcyl_eq, Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨τ, hτL, hca_τ⟩
      rcases hsg_L τ hτL with ⟨hlift_τ, _, _⟩
      let u₀ := PadicInt.toZModPow (t + l + 3) (cOf a)
      have hu₀ : u₀ ∈ τ := hca_τ
      have hτ_orb := (hlift_τ.2.1.forall_mem u₀ hu₀).2.2
      have hτ_pair : τ = {u₀, evalModPow (monomialPoly 2 m) (t + l + 3) u₀} := by
        rw [hτ_orb]
        ext z
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨j, hj, hjz⟩ ↦ by
            interval_cases j
            · exact Or.inl hjz.symm
            · exact Or.inr hjz.symm,
          fun hz ↦ hz.elim (fun h0 ↦ ⟨0, by omega, h0.symm⟩) (fun h1 ↦ ⟨1, by omega, h1.symm⟩)⟩
      rcases center_pow_sub_inverse_add_pow_mod4_eq_3 hm hm4 l a i with ⟨hpow_c, -⟩
      have heval_u₀ : evalModPow (monomialPoly 2 m) (t + l + 3) u₀ =
          PadicInt.toZModPow (t + l + 3) (Ring.inverse (cOf a) + (2 : ℤ_[2]) ^ (t + l + 2)) := by
        dsimp [u₀]
        rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply,
          toZModPow_two_eq_iff_dvd_sub_two, dvd_sub_comm]
        exact hpow_c
      refine ⟨τ, hτL, ?_⟩
      rw [hτ_pair, heval_u₀, cycleCylinder_pair_toZModPow, hcomp_eq]
    choose τOf hτOf_mem hτOf_cyl using hex_τ
    have hc_not_other : ∀ {a₁ a₂ : Fin (2 ^ (t - 1))},
        cOf a₁ ∈ minCompZ2Mod4Eq3 t l a₂ i → a₁ = a₂ := by
      intro a₁ a₂ hmem
      rw [hcomp_eq] at hmem
      rcases hmem with hb₁ | hb₂
      · rw [mem_padicBall_iff] at hb₁
        have hdiff : (2 : ℤ_[2]) ^ (t + l + 3) ∣
            (2 : ℤ_[2]) ^ (l + 4) * ((a₁.val : ℤ_[2]) - (a₂.val : ℤ_[2])) := by
          convert hb₁ using 1; dsimp [cOf]; ring
        rw [show t + l + 3 = (l + 4) + (t - 1) by omega, pow_add] at hdiff
        have hdvd_a : (2 : ℤ_[2]) ^ (t - 1) ∣ (a₁.val : ℤ_[2]) - (a₂.val : ℤ_[2]) :=
          (mul_dvd_mul_iff_left (pow_ne_zero (l + 4) (NeZero.ne (2 : ℤ_[2])))).mp hdiff
        have hzmod_eq : ((a₂.val : ℕ) : ZMod (2 ^ (t - 1))) = (a₁.val : ZMod (2 ^ (t - 1))) := by
          have h := (toZModPow_two_eq_iff_dvd_sub_two (t - 1)).mpr hdvd_a
          simpa using h
        have : NeZero (2 ^ (t - 1)) := ⟨(pow_pos (by decide : 0 < 2) (t - 1)).ne'⟩
        have hval_eq := congrArg ZMod.val hzmod_eq
        rw [ZMod.val_natCast_of_lt a₂.isLt, ZMod.val_natCast_of_lt a₁.isLt] at hval_eq
        exact Fin.ext hval_eq.symm
      · exfalso
        rw [mem_padicBall_iff] at hb₂
        have hdvd_l4 : (2 : ℤ_[2]) ^ (l + 4) ∣
            cOf a₁ - (Ring.inverse (cOf a₂) + (2 : ℤ_[2]) ^ (t + l + 2)) :=
          (pow_dvd_pow (2 : ℤ_[2]) (by omega : l + 4 ≤ t + l + 3)).trans hb₂
        rcases center_pow_sub_inverse_add_pow_mod4_eq_3 hm hm4 l a₂ i with ⟨-, hinv_c₂⟩
        have hdvd_pow : (2 : ℤ_[2]) ^ (l + 4) ∣ (2 : ℤ_[2]) ^ (t + l + 2) :=
          pow_dvd_pow (2 : ℤ_[2]) (by omega : l + 4 ≤ t + l + 2)
        have hdvd_c₁ : (2 : ℤ_[2]) ^ (l + 4) ∣
            cOf a₁ - (signUnit i + (2 : ℤ_[2]) ^ (l + 2)) :=
          ⟨(a₁.val : ℤ_[2]), by dsimp [cOf]; ring⟩
        have hdvd_2l3 : (2 : ℤ_[2]) ^ (l + 4) ∣ (2 : ℤ_[2]) ^ (l + 3) := by
          have hsum := dvd_add (dvd_add hdvd_l4 hinv_c₂) hdvd_pow
          have hdiff := dvd_sub hdvd_c₁ hsum
          convert hdiff using 1
          ring
        exact not_two_pow_succ_dvd_two_pow_two (l + 3) hdvd_2l3
    have hinj_τ : Function.Injective τOf := fun a₁ a₂ hτ_eq ↦ by
      apply hc_not_other
      rw [← hτOf_cyl a₂, ← hτ_eq, hτOf_cyl a₁, hcomp_eq]
      exact Or.inl (center_mem_padicBall 2 (cOf a₁) (t + l + 3))
    have him_eq : Finset.univ.image τOf = Lset := by
      refine Finset.eq_of_subset_of_card_le (fun τ hτ ↦ ?_) ?_
      · rcases Finset.mem_image.mp hτ with ⟨a, _, rfl⟩
        exact hτOf_mem a
      · rw [hcard_L, Finset.card_image_of_injective _ hinj_τ, Finset.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcyl_eq, ← him_eq]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨τOf a, ⟨a, rfl⟩, ?_⟩, ?_⟩
      · change x ∈ cycleCylinder (t + l + 3) (τOf a)
        rwa [hτOf_cyl a]
      · rintro ⟨τ, ⟨a, rfl⟩, hx⟩
        change x ∈ cycleCylinder (t + l + 3) (τOf a) at hx
        exact ⟨a, by rwa [← hτOf_cyl a]⟩
    · intro a₁ a₂ hne
      rw [← hτOf_cyl a₁, ← hτOf_cyl a₂]
      exact hpwd_cyl (hτOf_mem a₁) (hτOf_mem a₂) (hinj_τ.ne hne)
    · intro a
      rw [← hτOf_cyl a]
      exact (hsg_L (τOf a) (hτOf_mem a)).2.2
  exact isMinimalDecomposition_odd_of_shell_partition hm (by omega : m % 2 = 1)
    (minCompZ2Mod4Eq3 t) hshell_part fun l a i ↦ by
      let ca : ℤ_[2] :=
        (if i = 0 then (1 : ℤ_[2]) else -1) +
          (2 : ℤ_[2]) ^ (l + 2) + (2 : ℤ_[2]) ^ (l + 4) * (a.val : ℤ_[2])
      let cb : ℤ_[2] := Ring.inverse ca + (2 : ℤ_[2]) ^ (t + l + 2)
      exact ⟨by
          rw [minCompZ2Mod4Eq3_def]
          exact (isClopen_padicBall 2 ca (t + l + 3)).union (isClopen_padicBall 2 cb (t + l + 3)),
        {(ca, t + l + 3), (cb, t + l + 3)}, by
          rw [minCompZ2Mod4Eq3_def]
          ext x; simp [ca, cb]⟩

end Mod4Eq3

end Papers.arxiv_1909_05605
