module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Dular, "Cycles of Sums of Integers",
   arXiv:1905.01765, https://arxiv.org/abs/1905.01765. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_01765.Basic
public import Papers.arxiv_1905_01765.WieferichAndBinomial

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisibility by the Order of 2 and Prime-Power Period Lifting

This module formalizes Section 4 (divisibility of `P(m, n)` by the multiplicative order of `2`)
and the lifting results of Section 5 (Theorem 5.1, Proposition 5.2, Proposition 5.3, and
Corollary 5.4) of Bruno Dular's *Cycles of Sums of Integers* (`arXiv:1905.01765v2`, May 2020,
*The Fibonacci Quarterly*, vol. 58 no. 2, 126–139).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Main declarations

- `prop_div_order`: for odd `m > 2` and `n > 0`, `orderTwo m ∣ period m n`.
- `thm_induction_one`, `thm_induction_two`, `thm_induction_three`: lifting behavior of
  `period (p ^ k) n` as `k` increases for any prime `p`.
- `period_two_three`, `period_two_pow_three`, `prop_exception_three`: `P(2, 3) = 3` and
  `P(2 ^ k, 3) = 6` for `k > 1`, showing `k ≥ 2` is sharp in `thm_induction_two`.
- `prop_period_p_sq`, `cor_period_prime_pow_of_not_dvd`: for odd non-Wieferich primes `p` not
  dividing `n`, `P(p ^ 2, n) = p * P(p, n)`, `P(p ^ 3, n) = p ^ 2 * P(p, n)`, and
  `P(p ^ k, n) = p ^ (k - 1) * P(p, n)`.

## Source correspondence

- `main.tex` (Proposition 4.3): `prop_div_order`.
- `main.tex` (Theorem 5.1): `thm_induction_one` (1), `thm_induction_two` (2),
  `thm_induction_three` (3).
- `main.tex` (Proposition 5.2): `period_two_three`, `period_two_pow_three`,
  `prop_exception_three`.
- `main.tex` (Proposition 5.3 and Corollary 5.4): `prop_period_p_sq`,
  `cor_period_prime_pow_of_not_dvd`.
-/

public section

namespace Papers.arxiv_1905_01765

/-! ### 1. Divisibility by the Order of `2` -/

/-- If `m` is odd, then `2` is a unit in `ZMod m`. -/
theorem isUnit_two_zmod_of_odd {m : ℕ} (hodd : Odd m) : IsUnit (2 : ZMod m) := by
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
  exact ⟨ZMod.unitOfCoprime 2 hcop, ZMod.coe_unitOfCoprime 2 hcop⟩

/-- If `m > 2` is odd and `n > 0`, then `orderTwo m` divides `period m n`. -/
theorem prop_div_order {m n : ℕ} [NeZero n] (hm : 2 < m) (hodd : Odd m) :
    orderTwo m ∣ period m n := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  obtain ⟨N, _, hper⟩ := exists_prePeriod_period (n := n) hm_pos
  have heq := congr_arg (sumComponents m n) (hper (basicTuple m n) N le_rfl)
  rw [sumComponents_iterate_T, sumComponents_iterate_T, sumComponents_basicTuple, mul_one,
    mul_one, pow_add] at heq
  have hu : IsUnit ((2 : ZMod m) ^ N) := (isUnit_two_zmod_of_odd hodd).pow N
  have h2P : (2 : ZMod m) ^ period m n = 1 := hu.mul_left_cancel (by simpa using heq)
  exact (orderTwo_dvd_iff_pow_eq_one m (period m n)).mpr h2P

/-! ### 2. Lifting Iterates and Induction Along Prime Powers -/

private theorem period_dvd_iff_iterate_eq_of_basic_tail {m n N Q : ℕ} [NeZero n]
    (hm : 0 < m) (hN : 0 < N) (hQ : 0 < Q)
    (hmem : (T m n)^[N] (basicTuple m n) ∈ inCycleSet m n) :
    period m n ∣ Q ↔
      (T m n)^[Q] ((T m n)^[N] (basicTuple m n)) = (T m n)^[N] (basicTuple m n) := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate (iterate_period_eq_of_mem_inCycleSet hm hmem) r
  · intro hfix
    refine period_dvd_of_basic_eventually_periodic hm hQ hN fun k hk => ?_
    calc
      (T m n)^[k + Q] (basicTuple m n)
          = (T m n)^[(k - N) + (Q + N)] (basicTuple m n) := by congr 1; omega
      _ = (T m n)^[k - N] ((T m n)^[Q] ((T m n)^[N] (basicTuple m n))) := by
            rw [Function.iterate_add_apply, Function.iterate_add_apply]
      _ = (T m n)^[k - N] ((T m n)^[N] (basicTuple m n)) := by rw [hfix]
      _ = (T m n)^[k] (basicTuple m n) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]

/-- If `q ∣ m` with `0 < m` and `modMap q m n hqm b = 0`, then `b = q • u` for some tuple `u`. -/
theorem exists_smul_of_modMap_eq_zero {q m n : ℕ} (hqm : q ∣ m) (hm : 0 < m)
    {b : Fin n → ZMod m} (hb : modMap q m n hqm b = 0) :
    ∃ u : Fin n → ZMod m, b = (q : ZMod m) • u := by
  have : NeZero m := ⟨hm.ne'⟩
  have hdvd := (modMap_eq_zero_iff_dvd hqm hm b).mp hb
  refine ⟨fun i => (((b i).val / q : ℕ) : ZMod m), ?_⟩
  ext i
  rw [Pi.smul_apply, smul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i),
    ZMod.natCast_zmod_val]

private theorem smul_eq_zero_iff_modMap_eq_zero {q d n : ℕ} (hq : 0 < q) (hd : 0 < d)
    (x : Fin n → ZMod (q * d)) :
    (q : ZMod (q * d)) • x = 0 ↔
      modMap d (q * d) n (dvd_mul_left d q) x = 0 := by
  have hqd : 0 < q * d := Nat.mul_pos hq hd
  have : NeZero (q * d) := ⟨hqd.ne'⟩
  rw [modMap_eq_zero_iff_dvd (dvd_mul_left d q) hqd x, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val (x i)]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, Nat.mul_dvd_mul_iff_left hq]

private theorem modMap_mem_inCycleSet_of_smul_mem {q d n : ℕ} [NeZero n] (hq : 0 < q)
    (hd : 0 < d) {u : Fin n → ZMod (q * d)}
    (hu : (q : ZMod (q * d)) • u ∈ inCycleSet (q * d) n) :
    modMap d (q * d) n (dvd_mul_left d q) u ∈ inCycleSet d n := by
  have hqd : 0 < q * d := Nat.mul_pos hq hd
  let P := period (q * d) n
  have hP : 0 < P := period_pos hqd
  have hfix := iterate_period_eq_of_mem_inCycleSet hqd hu
  rw [T_iterate_smul] at hfix
  have hsub : (q : ZMod (q * d)) • ((T (q * d) n)^[P] u - u) = 0 := by
    rw [smul_sub, hfix, sub_self]
  have hmod := (smul_eq_zero_iff_modMap_eq_zero hq hd _).mp hsub
  rw [map_sub, modMap_iterate_T, sub_eq_zero] at hmod
  exact mem_inCycleSet_iff.mpr ⟨P, hP, hmod⟩

private theorem iterate_smul_eq_of_modMap_mem_inCycleSet {q d n L : ℕ} [NeZero n]
    (hq : 0 < q) (hd : 0 < d) (hL : 0 < L) (hdvd : period d n ∣ L)
    {u : Fin n → ZMod (q * d)}
    (hu : modMap d (q * d) n (dvd_mul_left d q) u ∈ inCycleSet d n) :
    (T (q * d) n)^[L] ((q : ZMod (q * d)) • u) = (q : ZMod (q * d)) • u := by
  have hcdvd : cycleLength d n (modMap d (q * d) n (dvd_mul_left d q) u) ∣ L :=
    dvd_trans (cycleLength_dvd_period hd _) hdvd
  have hfix := (cycleLength_dvd_iff_iterate_eq_of_mem_inCycleSet hu hL).mp hcdvd
  have hmod : modMap d (q * d) n (dvd_mul_left d q) ((T (q * d) n)^[L] u - u) = 0 := by
    rw [map_sub, modMap_iterate_T, hfix, sub_self]
  have hsmul := (smul_eq_zero_iff_modMap_eq_zero hq hd _).mpr hmod
  rw [smul_sub, sub_eq_zero] at hsmul
  rwa [T_iterate_smul]

private theorem iterate_smul_eq_of_eq_mul {m q d n L : ℕ} [NeZero n]
    (hm : m = q * d) (hq : 0 < q) (hd : 0 < d) (hL : 0 < L) (hdvd : period d n ∣ L)
    {u : Fin n → ZMod m} (hu : (q : ZMod m) • u ∈ inCycleSet m n) :
    (T m n)^[L] ((q : ZMod m) • u) = (q : ZMod m) • u := by
  subst hm
  exact iterate_smul_eq_of_modMap_mem_inCycleSet hq hd hL hdvd
    (modMap_mem_inCycleSet_of_smul_mem hq hd hu)

private theorem T_iterate_mul_of_step {m n L : ℕ} [NeZero n] {a w : Fin n → ZMod m}
    (ha : (T m n)^[L] a = a + w) (hw : (T m n)^[L] w = w) (j : ℕ) :
    (T m n)^[j * L] a = a + (j : ZMod m) • w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, add_comm (j * L) L, Function.iterate_add_apply, ih, T_iterate_add,
      T_iterate_smul, ha, hw, Nat.cast_succ, add_smul, one_smul, add_assoc, add_comm w]

/-- For any prime `p` and `k ≥ 1`, `P(p ^ (k + 1), n)` equals either `P(p ^ k, n)` or
`p * P(p ^ k, n)`. -/
theorem thm_induction_one {p k n : ℕ} [NeZero n] (hp : p.Prime) (hk : 1 ≤ k) :
    period (p ^ (k + 1)) n = period (p ^ k) n ∨
      period (p ^ (k + 1)) n = p * period (p ^ k) n := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
  let L := period (p ^ k) n
  let L₁ := period (p ^ (k + 1)) n
  have hL_pos : 0 < L := period_pos hpk_pos
  have hdvd1 : L ∣ L₁ := prop_div (pow_dvd_pow p (Nat.le_succ k)) hpk1_pos
  obtain ⟨N, hN, hmemN⟩ :=
    exists_iterate_mem_inCycleSet hpk1_pos (basicTuple (p ^ (k + 1)) n)
  let a := (T (p ^ (k + 1)) n)^[N] (basicTuple (p ^ (k + 1)) n)
  have ha : a ∈ inCycleSet (p ^ (k + 1)) n := (hmemN N le_rfl).1
  have hdiv_pk : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
  have ha_pk : modMap (p ^ k) (p ^ (k + 1)) n hdiv_pk a ∈ inCycleSet (p ^ k) n :=
    modMap_mem_inCycleSet hdiv_pk ha
  have hmodL : modMap (p ^ k) (p ^ (k + 1)) n hdiv_pk ((T (p ^ (k + 1)) n)^[L] a - a) = 0 := by
    rw [map_sub, modMap_iterate_T, iterate_period_eq_of_mem_inCycleSet hpk_pos ha_pk, sub_self]
  obtain ⟨u, hu⟩ := exists_smul_of_modMap_eq_zero hdiv_pk hpk1_pos hmodL
  have hw_mem : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • u ∈ inCycleSet (p ^ (k + 1)) n := by
    rw [← hu]
    exact sub_mem_inCycleSet (iterate_T_mem_inCycleSet L ha) ha
  have hp_dvd_L : period p n ∣ L := prop_div (dvd_pow_self p (by omega)) hpk_pos
  have hw_step :
      (T (p ^ (k + 1)) n)^[L] (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • u) =
        ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • u :=
    iterate_smul_eq_of_eq_mul (pow_succ p k) hpk_pos hp.pos hL_pos hp_dvd_L hw_mem
  have ha_step : (T (p ^ (k + 1)) n)^[L] a = a + ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • u := by
    rw [← hu, add_sub_cancel]
  have hpL : (T (p ^ (k + 1)) n)^[p * L] a = a := by
    rw [T_iterate_mul_of_step ha_step hw_step p, smul_smul, ← Nat.cast_mul, mul_comm p (p ^ k),
      ← pow_succ, ZMod.natCast_self, zero_smul, add_zero]
  have hdvd2 : L₁ ∣ p * L :=
    (period_dvd_iff_iterate_eq_of_basic_tail hpk1_pos hN (Nat.mul_pos hp.pos hL_pos) ha).mpr hpL
  obtain ⟨c, hc⟩ := hdvd1
  have hc_dvd : c ∣ p := by
    rw [hc, mul_comm L c] at hdvd2
    exact (Nat.mul_dvd_mul_iff_right hL_pos).mp hdvd2
  rcases hp.eq_one_or_self_of_dvd c hc_dvd with rfl | rfl
  · exact Or.inl (by dsimp [L₁, L] at hc; omega)
  · exact Or.inr (by dsimp [L₁, L] at hc; rw [hc, mul_comm])

/-- For any prime `p` and `k ≥ 2`, if `P(p ^ (k + 1), n) = p * P(p ^ k, n)`, then
`P(p ^ (k + 2), n) = p * P(p ^ (k + 1), n)`. -/
theorem thm_induction_two {p k n : ℕ} [NeZero n] (hp : p.Prime) (hk : 2 ≤ k)
    (hstep : period (p ^ (k + 1)) n = p * period (p ^ k) n) :
    period (p ^ (k + 2)) n = p * period (p ^ (k + 1)) n := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
  have hpk2_pos : 0 < p ^ (k + 2) := pow_pos hp.pos (k + 2)
  let L := period (p ^ k) n
  let L₁ := period (p ^ (k + 1)) n
  let L₂ := period (p ^ (k + 2)) n
  have hL_pos : 0 < L := period_pos hpk_pos
  rcases thm_induction_one (n := n) hp (by omega : 1 ≤ k + 1) with hL2_eq | hL2_mul
  · exfalso
    obtain ⟨N, hN, hmemN⟩ :=
      exists_iterate_mem_inCycleSet hpk2_pos (basicTuple (p ^ (k + 2)) n)
    let a := (T (p ^ (k + 2)) n)^[N] (basicTuple (p ^ (k + 2)) n)
    have ha : a ∈ inCycleSet (p ^ (k + 2)) n := (hmemN N le_rfl).1
    have hdiv_pk : p ^ k ∣ p ^ (k + 2) := pow_dvd_pow p (by omega)
    have ha_pk : modMap (p ^ k) (p ^ (k + 2)) n hdiv_pk a ∈ inCycleSet (p ^ k) n :=
      modMap_mem_inCycleSet hdiv_pk ha
    have hmodL : modMap (p ^ k) (p ^ (k + 2)) n hdiv_pk ((T (p ^ (k + 2)) n)^[L] a - a) = 0 := by
      rw [map_sub, modMap_iterate_T, iterate_period_eq_of_mem_inCycleSet hpk_pos ha_pk, sub_self]
    obtain ⟨u, hu⟩ := exists_smul_of_modMap_eq_zero hdiv_pk hpk2_pos hmodL
    have hw_mem : ((p ^ k : ℕ) : ZMod (p ^ (k + 2))) • u ∈ inCycleSet (p ^ (k + 2)) n := by
      rw [← hu]
      exact sub_mem_inCycleSet (iterate_T_mem_inCycleSet L ha) ha
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hp2_dvd_L : period (p ^ 2) n ∣ L := prop_div (pow_dvd_pow p hk) hpk_pos
    have hw_step :
        (T (p ^ (k + 2)) n)^[L] (((p ^ k : ℕ) : ZMod (p ^ (k + 2))) • u) =
          ((p ^ k : ℕ) : ZMod (p ^ (k + 2))) • u :=
      iterate_smul_eq_of_eq_mul (pow_add p k 2) hpk_pos hp2_pos hL_pos hp2_dvd_L hw_mem
    have ha_step : (T (p ^ (k + 2)) n)^[L] a = a + ((p ^ k : ℕ) : ZMod (p ^ (k + 2))) • u := by
      rw [← hu, add_sub_cancel]
    have hpL_step :
        (T (p ^ (k + 2)) n)^[p * L] a = a + ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) • u := by
      rw [T_iterate_mul_of_step ha_step hw_step p, smul_smul, ← Nat.cast_mul, mul_comm p (p ^ k),
        ← pow_succ]
    have ha_fix_pL : (T (p ^ (k + 2)) n)^[p * L] a = a := by
      rw [← hstep, ← hL2_eq]
      exact iterate_period_eq_of_mem_inCycleSet hpk2_pos ha
    have hsmul_zero : ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) • u = 0 := by
      have := ha_fix_pL.symm.trans hpL_step
      exact add_eq_left.mp this.symm
    have hp_dvd_u : ∀ i, p ∣ (u i).val := by
      have : NeZero (p ^ (k + 2)) := ⟨hpk2_pos.ne'⟩
      intro i
      have hi := congr_fun hsmul_zero i
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      conv_lhs at hi => rw [← ZMod.natCast_zmod_val (u i)]
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hi
      refine (Nat.mul_dvd_mul_iff_left hpk1_pos).mp ?_
      rw [← pow_succ]
      exact hi
    have hdiv_pk1 : p ^ (k + 1) ∣ p ^ (k + 2) := pow_dvd_pow p (Nat.le_succ (k + 1))
    have hmod_pk1 :
        modMap (p ^ (k + 1)) (p ^ (k + 2)) n hdiv_pk1 ((T (p ^ (k + 2)) n)^[L] a - a) = 0 := by
      have : NeZero (p ^ (k + 2)) := ⟨hpk2_pos.ne'⟩
      rw [hu, modMap_eq_zero_iff_dvd hdiv_pk1 hpk2_pos]
      intro i
      rw [Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← ZMod.natCast_zmod_val (u i)]
      rw [← Nat.cast_mul, ZMod.val_natCast]
      obtain ⟨c, hc⟩ := hp_dvd_u i
      have hdvd_prod : p ^ (k + 1) ∣ p ^ k * (u i).val := by
        rw [hc, pow_succ]
        exact ⟨c, by ring⟩
      exact Nat.dvd_mod_iff hdiv_pk1 |>.mpr hdvd_prod
    let a₁ := (T (p ^ (k + 1)) n)^[N] (basicTuple (p ^ (k + 1)) n)
    have ha₁_eq : modMap (p ^ (k + 1)) (p ^ (k + 2)) n hdiv_pk1 a = a₁ := by
      simp [a, a₁, modMap_iterate_T, modMap_basicTuple]
    have ha₁_mem : a₁ ∈ inCycleSet (p ^ (k + 1)) n := by
      rw [← ha₁_eq]
      exact modMap_mem_inCycleSet hdiv_pk1 ha
    have ha₁_fix : (T (p ^ (k + 1)) n)^[L] a₁ = a₁ := by
      rw [map_sub, modMap_iterate_T, ha₁_eq, sub_eq_zero] at hmod_pk1
      exact hmod_pk1
    have hL1_dvd_L : L₁ ∣ L :=
      (period_dvd_iff_iterate_eq_of_basic_tail hpk1_pos hN hL_pos ha₁_mem).mpr ha₁_fix
    have hle : p * L ≤ L := Nat.le_of_dvd hL_pos (hstep ▸ hL1_dvd_L)
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  · exact hL2_mul

/-- If `p` is prime, `N ≥ 2`, and `P(p ^ (N + 1), n) = p * P(p ^ N, n)`, then
`P(p ^ (N + k), n) = p ^ k * P(p ^ N, n)` for all `k : ℕ`. -/
theorem thm_induction_three {p N n : ℕ} [NeZero n] (hp : p.Prime) (hN : 2 ≤ N)
    (hstep : period (p ^ (N + 1)) n = p * period (p ^ N) n) (k : ℕ) :
    period (p ^ (N + k)) n = p ^ k * period (p ^ N) n := by
  have hconj : ∀ j : ℕ,
      period (p ^ (N + j)) n = p ^ j * period (p ^ N) n ∧
        period (p ^ (N + j + 1)) n = p * period (p ^ (N + j)) n := by
    intro j
    induction j with
    | zero => simpa using hstep
    | succ j ih =>
      refine ⟨?_, ?_⟩
      · rw [show N + (j + 1) = N + j + 1 by ring, ih.2, ih.1, pow_succ', mul_assoc]
      · exact thm_induction_two hp (le_trans hN (Nat.le_add_right N j)) ih.2
  exact (hconj k).1

/-! ### 3. Sharpness at `p = 2, n = 3`: `P(2, 3) = 3` and `P(2 ^ k, 3) = 6` -/

/-- The period of `T` on `Fin 3 → ZMod 2` is `3`. -/
theorem period_two_three : period 2 3 = 3 := by
  have h14 : (T 2 3)^[4] (basicTuple 2 3) = (T 2 3)^[1] (basicTuple 2 3) := by
    ext i
    fin_cases i <;> decide
  have hper : ∀ t ≥ 1, (T 2 3)^[t + 3] (basicTuple 2 3) = (T 2 3)^[t] (basicTuple 2 3) := by
    intro t ht
    calc
      (T 2 3)^[t + 3] (basicTuple 2 3)
          = (T 2 3)^[(t - 1) + 4] (basicTuple 2 3) := by congr 1; omega
      _ = (T 2 3)^[t - 1] ((T 2 3)^[4] (basicTuple 2 3)) := Function.iterate_add_apply _ _ _ _
      _ = (T 2 3)^[t - 1] ((T 2 3)^[1] (basicTuple 2 3)) := by rw [h14]
      _ = (T 2 3)^[t] (basicTuple 2 3) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
  have hdvd : period 2 3 ∣ 3 :=
    period_dvd_of_basic_eventually_periodic (by decide) (by decide) (by decide) hper
  have hle : period 2 3 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < period 2 3 := period_pos (by decide)
  have hmem : (T 2 3)^[1] (basicTuple 2 3) ∈ inCycleSet 2 3 :=
    iterate_mem_inCycleSet_of_eventually_periodic (by decide) hper le_rfl
  have hfix := iterate_period_eq_of_mem_inCycleSet (by decide) hmem
  interval_cases hP : period 2 3
  · have h21 : (T 2 3)^[2] (basicTuple 2 3) 1 = (T 2 3)^[1] (basicTuple 2 3) 1 :=
      congr_fun hfix 1
    revert h21
    decide
  · exact absurd hdvd (by decide)
  · rfl

private theorem period_four_three : period 4 3 = 6 := by
  have h1 : 4 = 2 ^ (1 + 1) := rfl
  rcases thm_induction_one (n := 3) Nat.prime_two (le_refl 1) with heq | hmul
  · exfalso
    rw [pow_one, period_two_three] at heq
    have h28 : (T 4 3)^[8] (basicTuple 4 3) = (T 4 3)^[2] (basicTuple 4 3) := by
      ext i
      fin_cases i <;> decide
    have hper : ∀ t ≥ 2, (T 4 3)^[t + 6] (basicTuple 4 3) = (T 4 3)^[t] (basicTuple 4 3) := by
      intro t ht
      calc
        (T 4 3)^[t + 6] (basicTuple 4 3)
            = (T 4 3)^[(t - 2) + 8] (basicTuple 4 3) := by congr 1; omega
        _ = (T 4 3)^[t - 2] ((T 4 3)^[8] (basicTuple 4 3)) := Function.iterate_add_apply _ _ _ _
        _ = (T 4 3)^[t - 2] ((T 4 3)^[2] (basicTuple 4 3)) := by rw [h28]
        _ = (T 4 3)^[t] (basicTuple 4 3) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
    have hmem : (T 4 3)^[2] (basicTuple 4 3) ∈ inCycleSet 4 3 :=
      iterate_mem_inCycleSet_of_eventually_periodic (by decide) hper le_rfl
    have hfix := iterate_period_eq_of_mem_inCycleSet (by decide : 0 < 4) hmem
    rw [h1, heq] at hfix
    have h52 : (T 4 3)^[5] (basicTuple 4 3) 0 = (T 4 3)^[2] (basicTuple 4 3) 0 :=
      congr_fun hfix 0
    revert h52
    decide
  · simpa [pow_one, period_two_three] using hmul

private theorem T_six_basicTuple_three (m : ℕ) :
    (T m 3)^[6] (basicTuple m 3) = basicTuple m 3 + (21 : ZMod m) • (fun _ => 1) := by
  ext i
  rw [prop_dev, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, basicTuple_apply,
      show Nat.choose 6 0 = 1 by decide, show Nat.choose 6 1 = 6 by decide,
      show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide,
      show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 5 = 6 by decide,
      show Nat.choose 6 6 = 1 by decide,
      show ∀ a b : Fin 3, (a + b = 0) ↔ (a.val + b.val) % 3 = 0 by decide,
      Nat.cast_ofNat] <;>
    norm_num

private theorem T_iterate_const_one (m n r : ℕ) [NeZero n] :
    (T m n)^[r] (fun _ : Fin n => (1 : ZMod m)) =
      ((2 : ZMod m) ^ r) • (fun _ : Fin n => (1 : ZMod m)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_smul]
    ext i
    simp [T_apply, pow_succ]
    ring

/-- For every integer `k > 1`, the period of `T` on `Fin 3 → ZMod (2 ^ k)` is `6`. -/
theorem period_two_pow_three {k : ℕ} (hk : 1 < k) : period (2 ^ k) 3 = 6 := by
  have hm_pos : 0 < 2 ^ k := pow_pos (by decide) k
  have hdvd_low : 6 ∣ period (2 ^ k) 3 := by
    rw [← period_four_three]
    exact prop_div (show 2 ^ 2 ∣ 2 ^ k from pow_dvd_pow 2 hk) hm_pos
  have hdvd_high : period (2 ^ k) 3 ∣ 6 := by
    refine period_dvd_of_basic_eventually_periodic hm_pos (by decide) (by omega : 0 < k)
      fun r hr => ?_
    rw [Function.iterate_add_apply, T_six_basicTuple_three, T_iterate_add, T_iterate_smul,
      T_iterate_const_one]
    have h2r : (2 : ZMod (2 ^ k)) ^ r = 0 := by
      have hcast : ((2 ^ r : ℕ) : ZMod (2 ^ k)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 hr)
      simpa using hcast
    rw [h2r, zero_smul, smul_zero, add_zero]
  exact Nat.dvd_antisymm hdvd_high hdvd_low

/-- Combined statement: `P(2, 3) = 3` and `P(2 ^ k, 3) = 6` for all `k > 1`. -/
theorem prop_exception_three : period 2 3 = 3 ∧ ∀ k > 1, period (2 ^ k) 3 = 6 :=
  ⟨period_two_three, fun _ hk => period_two_pow_three hk⟩

/-! ### 4. Prime-Power Periods in the Separable Case `¬ p ∣ n` -/

private theorem not_dvd_period_of_not_dvd {p n : ℕ} [NeZero n] (hp : p.Prime) (hpn : ¬ p ∣ n) :
    ¬ p ∣ period p n := by
  have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hpn
  have hK : 0 < n.totient := Nat.totient_pos.mpr (NeZero.pos n)
  have hdvd : period p n ∣ p ^ n.totient - 1 :=
    prop_prime_div_one hp hK (Nat.ModEq.pow_totient hcop)
  intro hpP
  have h1 : p ∣ p ^ n.totient - 1 := dvd_trans hpP hdvd
  have h2 : p ∣ p ^ n.totient := dvd_pow_self p hK.ne'
  have hle : 1 ≤ p ^ n.totient := Nat.one_le_pow _ _ hp.pos
  have hsub := Nat.dvd_sub h2 h1
  rw [Nat.sub_sub_self hle] at hsub
  exact hp.not_dvd_one hsub

/-- For an odd non-Wieferich prime `p` and `n > 0` not divisible by `p`,
`P(p ^ 2, n) = p * P(p, n)` and `P(p ^ 3, n) = p ^ 2 * P(p, n)`. -/
theorem prop_period_p_sq {p n : ℕ} [NeZero n] (hp : p.Prime) (hp2 : 2 < p)
    (hnw : ¬ IsWieferichPrime p) (hpn : ¬ p ∣ n) :
    period (p ^ 2) n = p * period p n ∧ period (p ^ 3) n = p ^ 2 * period p n := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2.ne'
  have hnot_dvd : ¬ p ∣ period p n := not_dvd_period_of_not_dvd hp hpn
  have hp2_eq : period (p ^ 2) n = p * period p n := by
    have hod2 : orderTwo (p ^ 2) ∣ period (p ^ 2) n :=
      prop_div_order (by nlinarith) hp_odd.pow
    rw [orderTwo_pow_of_not_wieferich hp hp2 hnw (by decide : 1 ≤ 2)] at hod2
    have hp_dvd_P2 : p ∣ period (p ^ 2) n :=
      dvd_trans ⟨orderTwo p, by simp⟩ hod2
    rcases thm_induction_one (n := n) hp (le_refl 1) with heq | hmul
    · rw [pow_one] at heq
      exact absurd (heq ▸ hp_dvd_P2) hnot_dvd
    · simpa [pow_one] using hmul
  refine ⟨hp2_eq, ?_⟩
  have h2_lt_p3 : 2 < p ^ 3 := by
    have : 2 < p ^ 2 := by nlinarith
    nlinarith [pow_succ p 2]
  have hod3 : orderTwo (p ^ 3) ∣ period (p ^ 3) n :=
    prop_div_order h2_lt_p3 hp_odd.pow
  rw [orderTwo_pow_of_not_wieferich hp hp2 hnw (by decide : 1 ≤ 3)] at hod3
  have hp2_dvd_P3 : p ^ 2 ∣ period (p ^ 3) n :=
    dvd_trans ⟨orderTwo p, rfl⟩ hod3
  rcases thm_induction_one (n := n) hp (by decide : 1 ≤ 2) with heq | hmul
  · exfalso
    rw [heq, hp2_eq, sq] at hp2_dvd_P3
    exact hnot_dvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_dvd_P3)
  · rw [hmul, hp2_eq, sq, mul_assoc]

/-- For an odd non-Wieferich prime `p`, `n > 0` not divisible by `p`, and `k ≥ 1`,
`P(p ^ k, n) = p ^ (k - 1) * P(p, n)`. -/
theorem cor_period_prime_pow_of_not_dvd {p k n : ℕ} [NeZero n] (hp : p.Prime) (hp2 : 2 < p)
    (hnw : ¬ IsWieferichPrime p) (hpn : ¬ p ∣ n) (hk : 1 ≤ k) :
    period (p ^ k) n = p ^ (k - 1) * period p n := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · obtain ⟨h2, h3⟩ := prop_period_p_sq (n := n) hp hp2 hnw hpn
    have hstep : period (p ^ (2 + 1)) n = p * period (p ^ 2) n := by
      rw [h3, h2, sq, mul_assoc]
    have hind := thm_induction_three hp (le_refl 2) hstep (k - 2)
    rw [Nat.add_sub_cancel' hk2, h2, ← mul_assoc, ← pow_succ,
      show k - 2 + 1 = k - 1 by omega] at hind
    exact hind

end Papers.arxiv_1905_01765
