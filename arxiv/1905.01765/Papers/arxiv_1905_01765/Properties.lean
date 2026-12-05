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

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1905_01765.PrimePowers

/-!
# Explicit Period Formulas (Additional Results)

This module proves explicit formulas for the period function `P(m, n)` for `n = 1, 2, 3`,
for `n = p, 2p`, and for `n = p ^ k * (p ^ n ± 1)`. These additional period formulas appeared
in an earlier May 2019 arXiv preprint of Bruno Dular's *Cycles of Sums of Integers* and were
omitted from the revised `arXiv:1905.01765v2` (*The Fibonacci Quarterly*, May 2020, vol. 58
no. 2, 126–139); they are retained here as self-contained consequences of Sections 1–5.

All results are proved unconditionally under standard Lean axioms (`0` `sorry`,
`0` custom axioms).

## Main declarations

- `prop_period_one_eq`, `prop_period_two_eq`, `prop_period_one`: for odd `m > 2`,
  `period m 1 = orderTwo m` and `period m 2 = orderTwo m`.
- `prop_two_p_eq`, `prop_p_eq`, `prop_two_p`: for an odd prime `p > 2`,
  `period p (2 * p) = p * orderTwo p` and `period p p = p * orderTwo p`.
- `prop_period_three`: for an odd prime `p > 2`, `period p 3 = Nat.lcm (orderTwo p) 6`.
- `prop_sum_diff_power_p_one`, `prop_sum_diff_power_p_two`, `prop_sum_diff_power_p`:
  for a prime `p`, `k ≥ 0`, and `n ≥ 1` (`1 < n` when `p = 2`),
  `period p (p ^ k * (p ^ n - 1)) = p ^ k * (p ^ n - 1)` and
  `period p (p ^ k * (p ^ n + 1)) = p ^ k * (p ^ (2 * n) - 1)`.
-/

public section

namespace Papers.arxiv_1905_01765

/-! ### 1. Local Arithmetic Helpers -/

private theorem fin_ofNat_add_local (n : ℕ) [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  open Fin.NatCast in
  simp [Fin.ofNat_eq_cast]


private theorem fin_ofNat_eq_of_modEq_local {n a b : ℕ} [NeZero n] (h : a ≡ b [MOD n]) :
    Fin.ofNat n a = Fin.ofNat n b := by
  open Fin.NatCast in
  simp only [Fin.ofNat_eq_cast, Fin.ext_iff, Fin.val_natCast]
  exact h


private theorem period_congr_right {m n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂) :
    period m n₁ = period m n₂ := by
  subst h
  rfl

/-! ### 2. Periods for `n = 1, 2` and `n = p, 2p` -/

/-- For odd `m > 2`, `P(m, 1) = O(m)`. -/
theorem prop_period_one_eq {m : ℕ} (hm : 2 < m) (hodd : Odd m) :
    period m 1 = orderTwo m := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have hO_pos : 0 < orderTwo m := orderTwo_pos hodd
  have hT_pow : ∀ k : ℕ, (T m 1)^[k] (basicTuple m 1) = fun _ => (2 : ZMod m) ^ k := by
    intro k
    induction k with
    | zero =>
      ext i
      fin_cases i
      simp
    | succ k ih =>
      ext i
      fin_cases i
      rw [Function.iterate_succ_apply', T_apply, ih]
      simp [two_mul, pow_succ']
  have hdvd1 : period m 1 ∣ orderTwo m := by
    refine period_dvd_of_basic_eventually_periodic hm_pos hO_pos Nat.one_pos fun k _ => ?_
    rw [hT_pow, hT_pow, pow_add, pow_orderTwo_eq_one, mul_one]
  exact Nat.dvd_antisymm hdvd1 (prop_div_order hm hodd)

/-- For odd `m > 2`, `P(m, 2) = O(m)`. -/
theorem prop_period_two_eq {m : ℕ} (hm : 2 < m) (hodd : Odd m) :
    period m 2 = orderTwo m := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have hO_pos : 0 < orderTwo m := orderTwo_pos hodd
  have hT_pow : ∀ k : ℕ, (T m 2)^[k + 1] (basicTuple m 2) = fun _ => (2 : ZMod m) ^ k := by
    intro k
    induction k with
    | zero =>
      ext i
      fin_cases i <;> simp
    | succ k ih =>
      ext i
      fin_cases i <;>
        (rw [Function.iterate_succ_apply', T_apply, ih]; simp [two_mul, pow_succ'])
  have hdvd1 : period m 2 ∣ orderTwo m := by
    refine period_dvd_of_basic_eventually_periodic hm_pos hO_pos Nat.one_pos fun k hk => ?_
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [show t + 1 + orderTwo m = (t + orderTwo m) + 1 by omega, hT_pow, hT_pow, pow_add,
      pow_orderTwo_eq_one, mul_one]
  exact Nat.dvd_antisymm hdvd1 (prop_div_order hm hodd)

/-- If `m > 2` is odd, then `P(m, 1) = O(m)` and `P(m, 2) = O(m)`. -/
theorem prop_period_one {m : ℕ} (hm : 2 < m) (hodd : Odd m) :
    period m 1 = orderTwo m ∧ period m 2 = orderTwo m :=
  ⟨prop_period_one_eq hm hodd, prop_period_two_eq hm hodd⟩

/-- If `p > 2` is prime, then `P(p, 2 * p) = p * O(p)`. -/
theorem prop_two_p_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    have : NeZero (2 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
    period p (2 * p) = p * orderTwo p := by
  have : NeZero (2 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  have : NeZero (p ^ 1 * 2) := ⟨mul_ne_zero (pow_ne_zero 1 hp.ne_zero) (by decide)⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2.ne'
  have hndvd : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hscale : period p (p ^ 1 * 2) = p ^ 1 * period p 2 :=
    prop_base_case_one_mul (p := p) (k := 1) (n' := 2) hp hndvd (Or.inl hp2.ne')
  have heq : period p (2 * p) = period p (p ^ 1 * 2) := period_congr_right (by ring)
  change period p (2 * p) = p * orderTwo p
  rw [heq, hscale, pow_one, prop_period_two_eq hp2 hodd]

/-- If `p > 2` is prime, then `P(p, p) = p * O(p)`. -/
theorem prop_p_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    have : NeZero p := ⟨hp.ne_zero⟩
    period p p = p * orderTwo p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 1 * 1) := ⟨mul_ne_zero (pow_ne_zero 1 hp.ne_zero) one_ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2.ne'
  have hndvd : ¬ p ∣ 1 := fun h => by
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  have hscale : period p (p ^ 1 * 1) = p ^ 1 * period p 1 :=
    prop_base_case_one_mul (p := p) (k := 1) (n' := 1) hp hndvd (Or.inl hp2.ne')
  have heq : period p p = period p (p ^ 1 * 1) := period_congr_right (by ring)
  change period p p = p * orderTwo p
  rw [heq, hscale, pow_one, prop_period_one_eq hp2 hodd]

/-- If `p > 2` is prime, then `P(p, 2 * p) = p * O(p)` and `P(p, p) = p * O(p)`. -/
theorem prop_two_p {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    have : NeZero (2 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    period p (2 * p) = p * orderTwo p ∧ period p p = p * orderTwo p :=
  ⟨prop_two_p_eq hp hp2, prop_p_eq hp hp2⟩

/-! ### 3. Period for `n = 3` -/

private def jacobsthalInt : ℕ → ℤ
  | 0 => 0
  | r + 1 => 2 * jacobsthalInt r + (-1 : ℤ) ^ r

private theorem three_mul_jacobsthalInt (r : ℕ) :
    3 * jacobsthalInt r = (2 : ℤ) ^ r - (-1 : ℤ) ^ r := by
  induction r with
  | zero => simp [jacobsthalInt]
  | succ r ih =>
    simp only [jacobsthalInt]
    have h1 : 3 * (2 * jacobsthalInt r + (-1 : ℤ) ^ r) =
        2 * (3 * jacobsthalInt r) + 3 * (-1 : ℤ) ^ r := by ring
    rw [h1, ih, pow_succ, pow_succ]
    ring

private theorem T_iterate_three_formula (m : ℕ) (r : ℕ) :
    (T m 3)^[r] (basicTuple m 3) =
      (jacobsthalInt r : ZMod m) • (fun _ : Fin 3 => (1 : ZMod m)) +
        (-1 : ZMod m) ^ r • ((leftShift m 3)^[2 * r] (basicTuple m 3)) := by
  induction r with
  | zero =>
    ext i
    simp [jacobsthalInt]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, map_smul]
    have hTconst : T m 3 (fun _ : Fin 3 => (1 : ZMod m)) = (2 : ZMod m) • (fun _ => 1) := by
      ext i
      simp [one_add_one_eq_two]
    have hTe3 : ∀ k : ℕ,
        T m 3 ((leftShift m 3)^[k] (basicTuple m 3)) =
          (fun _ : Fin 3 => (1 : ZMod m)) - (leftShift m 3)^[k + 2] (basicTuple m 3) := by
      intro k
      ext i
      simp only [T_apply, leftShift_iterate_apply, Pi.sub_apply]
      have h1 : i + 1 + Fin.ofNat 3 k = i + Fin.ofNat 3 k + 1 := by
        rw [add_assoc, add_comm (1 : Fin 3), ← add_assoc]
      have h2 : i + Fin.ofNat 3 (k + 2) = i + Fin.ofNat 3 k + 2 := by
        rw [fin_ofNat_add_local, add_assoc]
        rfl
      rw [h1, h2]
      generalize i + Fin.ofNat 3 k = x
      fin_cases x <;> simp
    rw [hTconst, hTe3 (2 * r)]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one,
      jacobsthalInt, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_neg,
      Int.cast_one, show 2 * (r + 1) = 2 * r + 2 by omega, pow_succ]
    ring

private theorem neg_one_ne_one_zmod {m : ℕ} (hm : 2 < m) : (-1 : ZMod m) ≠ 1 := by
  have : NeZero m := ⟨(Nat.zero_lt_of_lt hm).ne'⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by
    have : (1 : ZMod m) + 1 = 0 := by
      calc
        (1 : ZMod m) + 1 = (-1 : ZMod m) + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (not_le_of_gt hm)

private theorem T_iterate_three_lcm_eq {p : ℕ} (hp : p.Prime) :
    (T p 3)^[Nat.lcm (orderTwo p) 6] (basicTuple p 3) = basicTuple p 3 := by
  let L := Nat.lcm (orderTwo p) 6
  change (T p 3)^[L] (basicTuple p 3) = basicTuple p 3
  rw [T_iterate_three_formula]
  have h6 : 6 ∣ L := Nat.dvd_lcm_right (orderTwo p) 6
  have h2 : 2 ∣ L := (by decide : 2 ∣ 6).trans h6
  have h3 : 3 ∣ L := (by decide : 3 ∣ 6).trans h6
  have hO : orderTwo p ∣ L := Nat.dvd_lcm_left (orderTwo p) 6
  have hneg : (-1 : ZMod p) ^ L = 1 := by
    obtain ⟨t, ht⟩ := h2
    rw [ht, pow_mul]
    norm_num
  have hshift : (leftShift p 3)^[2 * L] (basicTuple p 3) = basicTuple p 3 := by
    obtain ⟨t, ht⟩ := h3
    rw [ht, show 2 * (3 * t) = 3 * (2 * t) by ring, Function.iterate_mul]
    exact Function.IsFixedPt.iterate (leftShift_iterate_n p 3 (basicTuple p 3)) (2 * t)
  have hjac : (jacobsthalInt L : ZMod p) = 0 := by
    by_cases hp3 : p = 3
    · subst hp3
      have h3jac := three_mul_jacobsthalInt L
      have hnegZ : (-1 : ℤ) ^ L = 1 := by
        obtain ⟨t, ht⟩ := h2
        rw [ht, pow_mul]
        norm_num
      rw [hnegZ] at h3jac
      obtain ⟨t, ht⟩ := h6
      have h9dvd : (9 : ℤ) ∣ (2 : ℤ) ^ L - 1 := by
        rw [ht, pow_mul]
        have h64 : ((2 : ℤ) ^ 6) ^ t - 1 = (64 : ℤ) ^ t - 1 := by norm_num
        rw [h64]
        have hd : (64 - 1 : ℤ) ∣ (64 : ℤ) ^ t - 1 ^ t := sub_dvd_pow_sub_pow 64 1 t
        rw [one_pow] at hd
        exact (by decide : (9 : ℤ) ∣ 64 - 1).trans hd
      rw [← h3jac] at h9dvd
      obtain ⟨c, hc⟩ := h9dvd
      have h3dvd : (3 : ℤ) ∣ jacobsthalInt L := ⟨c, by omega⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3dvd
    · have h3ne : (3 : ZMod p) ≠ 0 := by
        intro h30
        have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h30)
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
      have hmul0 : (3 : ZMod p) * (jacobsthalInt L : ZMod p) = 0 := by
        have hcast : ((3 * jacobsthalInt L : ℤ) : ZMod p) =
            (((2 : ℤ) ^ L - (-1 : ℤ) ^ L : ℤ) : ZMod p) :=
          congr_arg Int.cast (three_mul_jacobsthalInt L)
        push_cast at hcast
        rw [hcast, hneg, (orderTwo_dvd_iff_pow_eq_one p L).mp hO, sub_self]
      have : Fact p.Prime := ⟨hp⟩
      exact (mul_eq_zero.mp hmul0).resolve_left h3ne
  rw [hjac, hneg, hshift, zero_smul, one_smul, zero_add]

private theorem basicTuple_three_mem_inCycleSet {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    basicTuple p 3 ∈ inCycleSet p 3 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2.ne'
  refine ⟨Nat.lcm (orderTwo p) 6, Nat.lcm_pos (orderTwo_pos hodd) (by decide), ?_⟩
  exact T_iterate_three_lcm_eq hp

/-- Explicit period formula for `n = 3`: for any odd prime `p > 2`,
`P(p, 3) = Nat.lcm (O(p)) 6`. -/
theorem prop_period_three {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    period p 3 = Nat.lcm (orderTwo p) 6 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2.ne'
  have hL_pos : 0 < Nat.lcm (orderTwo p) 6 := Nat.lcm_pos (orderTwo_pos hodd) (by decide)
  have hmem : basicTuple p 3 ∈ inCycleSet p 3 := basicTuple_three_mem_inCycleSet hp hp2
  -- First, `period p 3 ∣ Nat.lcm (orderTwo p) 6` because `(T p 3)^[L] e = e`:
  have hfixL : (T p 3)^[Nat.lcm (orderTwo p) 6] (basicTuple p 3) = basicTuple p 3 :=
    T_iterate_three_lcm_eq hp
  have hdvd_L : period p 3 ∣ Nat.lcm (orderTwo p) 6 := by
    rw [period_eq_cycleLength_basicTuple hp.pos]
    exact cycleLength_dvd_of_iterate_eq_of_mem_inCycleSet hmem hL_pos hfixL
  -- Second, `Nat.lcm (orderTwo p) 6 ∣ period p 3`:
  -- We already know `orderTwo p ∣ period p 3`; it remains to show `2 ∣ P` and `3 ∣ P`.
  have hO_dvd : orderTwo p ∣ period p 3 := prop_div_order hp2 hodd
  have hfixP : (T p 3)^[period p 3] (basicTuple p 3) = basicTuple p 3 :=
    iterate_period_eq_of_mem_inCycleSet hp.pos hmem
  rw [T_iterate_three_formula] at hfixP
  -- Evaluate `hfixP` at `0, 1, 2 : Fin 3`:
  have h0 := congr_fun hfixP 0
  have h1 := congr_fun hfixP 1
  have h2 := congr_fun hfixP 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, leftShift_iterate_apply,
    basicTuple_zero, basicTuple_of_ne_zero p 3 (by decide : (1 : Fin 3) ≠ 0),
    basicTuple_of_ne_zero p 3 (by decide : (2 : Fin 3) ≠ 0), zero_add] at h0 h1 h2
  have h3_dvd : 3 ∣ period p 3 := by
    have hshift0 : Fin.ofNat 3 (2 * period p 3) = 0 := by
      generalize hfin : Fin.ofNat 3 (2 * period p 3) = x
      fin_cases x
      · rfl
      · exfalso
        have hfin1 : Fin.ofNat 3 (2 * period p 3) = 1 := hfin
        rw [hfin1] at h0 h1
        simp only [basicTuple_of_ne_zero p 3 (by decide : (1 : Fin 3) ≠ 0),
          show (1 : Fin 3) + 1 = 2 by decide,
          basicTuple_of_ne_zero p 3 (by decide : (2 : Fin 3) ≠ 0),
          mul_zero, add_zero] at h0 h1
        have h10 : (1 : ZMod p) = 0 := by
          rw [← h0, h1]
        have : Fact p.Prime := ⟨hp⟩
        exact one_ne_zero h10
      · exfalso
        have hfin2 : Fin.ofNat 3 (2 * period p 3) = 2 := hfin
        rw [hfin2] at h0 h2
        simp only [basicTuple_of_ne_zero p 3 (by decide : (2 : Fin 3) ≠ 0),
          show (2 : Fin 3) + 2 = 1 by decide,
          basicTuple_of_ne_zero p 3 (by decide : (1 : Fin 3) ≠ 0),
          mul_zero, add_zero] at h0 h2
        have h10 : (1 : ZMod p) = 0 := by
          rw [← h0, h2]
        have : Fact p.Prime := ⟨hp⟩
        exact one_ne_zero h10
    have hmod3 : (2 * period p 3) % 3 = 0 := by
      have := congr_arg Fin.val hshift0
      simpa [Fin.val_ofNat] using this
    have h3dvd2P : 3 ∣ 2 * period p 3 := Nat.dvd_of_mod_eq_zero hmod3
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) h3dvd2P)
  have h2_dvd : 2 ∣ period p 3 := by
    have hshift0 : Fin.ofNat 3 (2 * period p 3) = 0 := by
      obtain ⟨t, ht⟩ := h3_dvd
      ext
      simp only [Fin.val_ofNat, Fin.val_zero, ht]
      omega
    rw [hshift0] at h0 h1
    simp only [basicTuple_zero, add_zero,
      basicTuple_of_ne_zero p 3 (by decide : (1 : Fin 3) ≠ 0), mul_one, mul_zero] at h0 h1
    rw [h1, zero_add] at h0
    by_contra hnot2
    have hoddP : Odd (period p 3) :=
      Nat.not_even_iff_odd.mp (fun hev => hnot2 (even_iff_two_dvd.mp hev))
    rw [hoddP.neg_one_pow] at h0
    exact neg_one_ne_one_zmod hp2 h0
  have h6_dvd : 6 ∣ period p 3 :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd
  exact Nat.dvd_antisymm hdvd_L (Nat.lcm_dvd hO_dvd h6_dvd)

/-! ### 4. Periods for `n = p ^ k * (p ^ m - 1)` and `n = p ^ k * (p ^ m + 1)` -/

private theorem prop_dev_basicTuple_of_lt {p N r : ℕ} [NeZero N] (hr : r < N) (i : Fin N) :
    (T p N)^[r] (basicTuple p N) i =
      if (-i).val ≤ r then (r.choose (-i).val : ZMod p) else 0 := by
  rw [prop_dev]
  by_cases hle : (-i).val ≤ r
  · rw [ite_eq_left_iff.mpr (fun h => absurd hle h), Finset.sum_eq_single (-i).val]
    · have hi : i + Fin.ofNat N (-i).val = 0 := by
        open Fin.NatCast in
        simp [Fin.ofNat_eq_cast]
      rw [hi, basicTuple_zero, mul_one]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have hj_lt : j < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hr
      have hne0 : i + Fin.ofNat N j ≠ 0 := by
        intro h0
        apply hne
        have hfeq : Fin.ofNat N j = -i := eq_neg_of_add_eq_zero_right h0
        have hval : (Fin.ofNat N j).val = (-i).val := congr_arg Fin.val hfeq
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt hj_lt] at hval
        exact hval
      rw [basicTuple_of_ne_zero p N hne0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj_lt : j < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hr
    have hne0 : i + Fin.ofNat N j ≠ 0 := by
      intro h0
      apply hle
      have hfeq : Fin.ofNat N j = -i := eq_neg_of_add_eq_zero_right h0
      have hval : (Fin.ofNat N j).val = (-i).val := congr_arg Fin.val hfeq
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt hj_lt] at hval
      omega
    rw [basicTuple_of_ne_zero p N hne0, mul_zero]

private theorem period_prime_pow_sub_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h2 : p = 2 → 1 < n) :
    have : NeZero (p ^ n - 1) :=
      ⟨Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt (by omega))⟩
    period p (p ^ n - 1) = p ^ n - 1 := by
  have hpow_gt2 : 2 < p ^ n := by
    by_cases hp2 : p = 2
    · subst hp2
      have h1n : 2 ≤ n := h2 rfl
      calc
        2 < 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h1n
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      calc
        2 < 3 := by decide
        _ ≤ p ^ 1 := by simpa using hp3
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hN_gt1 : 1 < p ^ n - 1 := by omega
  let N := p ^ n - 1
  have : NeZero N := ⟨by omega⟩
  have hmod : p ^ n ≡ 1 [MOD N] := by
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega)]
  have hdvd : period p N ∣ N := prop_prime_div_one hp (by omega) hmod
  have hP_pos : 0 < period p N := period_pos hp.pos
  have hP_le : period p N ≤ N := Nat.le_of_dvd (by omega) hdvd
  -- Also `T p N (basicTuple p N) ∈ inCycleSet p N` since `(T p N)^[p ^ n] = T p N`
  have hTpN : (T p N)^[p ^ n] (basicTuple p N) = T p N (basicTuple p N) := by
    have hH : (leftShift p N) ^ (p ^ n) = leftShift p N := by
      ext a i
      rw [pow_apply_eq_iterate, leftShift_iterate_apply, leftShift_apply,
        fin_ofNat_eq_of_modEq_local hmod]
      rfl
    have hT : (T p N) ^ (p ^ n) = T p N := by
      rw [lem_I_add_H p N n hp, hH, T_eq_id_add_leftShift]
    rw [← pow_apply_eq_iterate, hT]
  have hTe_mem : T p N (basicTuple p N) ∈ inCycleSet p N := by
    refine ⟨N, by omega, ?_⟩
    change (T p N)^[N] (T p N (basicTuple p N)) = T p N (basicTuple p N)
    rw [← Function.iterate_succ_apply, show N.succ = p ^ n by omega, hTpN]
  have hfix : (T p N)^[period p N] (T p N (basicTuple p N)) = T p N (basicTuple p N) :=
    iterate_period_eq_of_mem_inCycleSet hp.pos hTe_mem
  rw [← Function.iterate_succ_apply] at hfix
  by_contra hne
  have hP_lt : period p N < N := lt_of_le_of_ne hP_le hne
  -- Handle `period p N = 1` separately (covers `N = 2` where `P + 1 = N`).
  rcases eq_or_ne (period p N) 1 with hP1 | hPgt1
  · -- If `period p N = 1`, then `T^2 e = T e`, so `T e = 0` by `T_fixed_eq_zero`!
    rw [hP1] at hfix
    have hTe0 : T p N (basicTuple p N) = 0 := T_fixed_eq_zero hfix
    have h0 := congr_fun hTe0 0
    rw [T_apply, basicTuple_zero, Pi.zero_apply] at h0
    have h1ne : (1 : Fin N) ≠ 0 := by
      intro h10
      have h1val : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hN_gt1
      rw [h10, Fin.val_zero] at h1val
      exact Nat.zero_ne_one h1val
    rw [zero_add, basicTuple_of_ne_zero p N h1ne, add_zero] at h0
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero h0
  · -- Now `2 ≤ period p N` and `period p N ∣ N` and `period p N < N`, so `2 * period p N ≤ N`,
    -- hence `period p N + 1 < N`!
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      by_contra hqlt
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl
      · omega
      · rw [mul_one] at hq
        exact hne hq.symm
    have hP2 : 2 ≤ period p N := by omega
    have hP_succ_lt : period p N + 1 < N := by
      have hmul : 2 * period p N ≤ N := calc
        2 * period p N = period p N * 2 := mul_comm _ _
        _ ≤ period p N * q := Nat.mul_le_mul_left (period p N) hq2
        _ = N := hq.symm
      omega
    -- Evaluate `hfix : (T p N)^[P + 1] e = T e` at `i = -Fin.ofNat N (P + 1)`:
    let i : Fin N := -Fin.ofNat N (period p N + 1)
    have hni_val : (-i).val = period p N + 1 := by
      simp [i, Nat.mod_eq_of_lt hP_succ_lt]
    have hlhs : (T p N)^[period p N + 1] (basicTuple p N) i = 1 := by
      rw [prop_dev_basicTuple_of_lt hP_succ_lt i, hni_val,
        ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.choose_self, Nat.cast_one]
    have hrhs : T p N (basicTuple p N) i = 0 := by
      have h1lt : 1 < N := hN_gt1
      have hr1 := prop_dev_basicTuple_of_lt (p := p) h1lt i
      rw [Function.iterate_one] at hr1
      rw [hr1, hni_val, ite_eq_right_iff.mpr (by omega)]
    have h10 : (1 : ZMod p) = 0 := by
      rw [← hlhs, hfix, hrhs]
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero h10

private theorem period_prime_pow_add_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    have : NeZero (p ^ n + 1) := ⟨Nat.succ_ne_zero _⟩
    period p (p ^ n + 1) = p ^ (2 * n) - 1 := by
  have hpn_ge2 : 2 ≤ p ^ n := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  let N := p ^ n + 1
  have hN_ge3 : 3 ≤ N := by omega
  have h1_lt_N : 1 < N := by omega
  have h2_lt_N : 2 < N := by omega
  have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  have hmod : (p ^ n : ℤ) ≡ -1 [ZMOD N] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    dsimp [N]
    ring
  have hdvd_raw : period p N ∣ N * (p ^ n - 1) := prop_prime_div_neg_one hp (by omega) hmod
  have hprod_eq : N * (p ^ n - 1) = p ^ (2 * n) - 1 := by
    dsimp [N]
    have h1 : (p ^ n + 1) * (p ^ n - 1) = p ^ n * p ^ n - 1 := by
      zify [show 1 ≤ p ^ n by omega, show 1 ≤ p ^ n * p ^ n by nlinarith]
      ring
    rw [h1, ← pow_add, two_mul]
  rw [hprod_eq] at hdvd_raw
  -- Set up `Hinv = (leftShift p N) ^ (p ^ n)` satisfying `Hinv * leftShift p N = 1` and
  -- `(T p N) ^ (p ^ n) = Hinv * T p N`
  let Hinv : Module.End (ZMod p) (Fin N → ZMod p) := (leftShift p N) ^ (p ^ n)
  have hHinv_mul : Hinv * leftShift p N = 1 := by
    change (leftShift p N) ^ (p ^ n) * leftShift p N = 1
    rw [← pow_succ, show p ^ n + 1 = N from rfl, leftShift_pow_n]
  have hTpN : (T p N) ^ (p ^ n) = Hinv * T p N := by
    rw [lem_I_add_H p N n hp, T_eq_id_add_leftShift, ← Module.End.one_eq_id, mul_add, mul_one,
      hHinv_mul, add_comm]
  have hcomm : Commute Hinv (T p N) := by
    change Commute ((leftShift p N) ^ (p ^ n)) (T p N)
    refine Commute.pow_left ?_ (p ^ n)
    change (leftShift p N) * (T p N) = (T p N) * (leftShift p N)
    exact leftShift_comp_T p N
  have hstep_T : ∀ a : Fin N → ZMod p,
      (T p N)^[p ^ n - 1] (T p N a) = Hinv (T p N a) := by
    intro a
    rw [← Function.iterate_succ_apply, show (p ^ n - 1).succ = p ^ n by omega,
      ← pow_apply_eq_iterate, hTpN]
    rfl
  have hstep_T_mul : ∀ q : ℕ, ∀ a : Fin N → ZMod p,
      (T p N)^[q * (p ^ n - 1)] (T p N a) = (Hinv ^ q) (T p N a) := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      rw [Nat.succ_mul, Function.iterate_add_apply, hstep_T]
      have hcomm_iter : (T p N)^[q * (p ^ n - 1)] (Hinv (T p N a)) =
          Hinv ((T p N)^[q * (p ^ n - 1)] (T p N a)) := by
        have hc := (hcomm.pow_right (q * (p ^ n - 1))).eq
        have h := DFunLike.congr_fun hc (T p N a)
        simpa [mul_apply_eq_comp, pow_apply_eq_iterate] using h.symm
      rw [hcomm_iter, ih, pow_succ', mul_apply_eq_comp]
  have hHinv_N : Hinv ^ N = 1 := by
    change ((leftShift p N) ^ (p ^ n)) ^ N = 1
    rw [← pow_mul, mul_comm, pow_mul, leftShift_pow_n, one_pow]
  have hTe_mem : T p N (basicTuple p N) ∈ inCycleSet p N := by
    refine ⟨p ^ (2 * n) - 1, ?_, ?_⟩
    · have : 1 < p ^ (2 * n) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    · change (T p N)^[p ^ (2 * n) - 1] (T p N (basicTuple p N)) = T p N (basicTuple p N)
      rw [← hprod_eq, hstep_T_mul, hHinv_N]
      rfl
  -- Now let `P = period p N`. We have `(T p N)^[P] (T p N e) = T p N e`.
  have hfix : (T p N)^[period p N] (T p N (basicTuple p N)) = T p N (basicTuple p N) :=
    iterate_period_eq_of_mem_inCycleSet hp.pos hTe_mem
  -- Decompose `P = q * (p ^ n - 1) + r` with `0 ≤ r < p ^ n - 1`.
  have hpn1_pos : 0 < p ^ n - 1 := by omega
  let q := period p N / (p ^ n - 1)
  let r := period p N % (p ^ n - 1)
  have hP_eq : period p N = r + q * (p ^ n - 1) := by
    dsimp only [q, r]
    rw [add_comm, mul_comm]
    exact (Nat.div_add_mod (period p N) (p ^ n - 1)).symm
  have hr_lt : r < p ^ n - 1 := Nat.mod_lt (period p N) hpn1_pos
  have hHinv_q : (Hinv ^ q) ((T p N)^[r + 1] (basicTuple p N)) = T p N (basicTuple p N) := by
    have h1 := hfix
    rw [hP_eq, Function.iterate_add_apply, hstep_T_mul] at h1
    have hcomm_r : (T p N)^[r] ((Hinv ^ q) (T p N (basicTuple p N))) =
        (Hinv ^ q) ((T p N)^[r] (T p N (basicTuple p N))) := by
      have hc := ((hcomm.pow_left q).pow_right r).eq
      have h := DFunLike.congr_fun hc (T p N (basicTuple p N))
      simpa [mul_apply_eq_comp, pow_apply_eq_iterate] using h.symm
    rw [hcomm_r, ← Function.iterate_succ_apply] at h1
    exact h1
  -- Apply `(leftShift p N) ^ q` to both sides: since `(leftShift p N) * Hinv = 1`, we get
  -- `(T p N)^[r + 1] e = (leftShift p N)^[q] (T p N e)`.
  have hH_Hinv : leftShift p N * Hinv = 1 := by
    change leftShift p N * (leftShift p N) ^ (p ^ n) = 1
    rw [← pow_succ', show p ^ n + 1 = N from rfl, leftShift_pow_n]
  have hTr1_eq : (T p N)^[r + 1] (basicTuple p N) =
      (leftShift p N)^[q] (T p N (basicTuple p N)) := by
    have h := congr_arg (fun x => ((leftShift p N) ^ q) x) hHinv_q
    have hmul1 : ((leftShift p N) ^ q) * (Hinv ^ q) = 1 := by
      rw [← (Commute.pow_right (Commute.refl _) (p ^ n)).mul_pow, hH_Hinv, one_pow]
    have hlhs : ((leftShift p N) ^ q) ((Hinv ^ q) ((T p N)^[r + 1] (basicTuple p N))) =
        (T p N)^[r + 1] (basicTuple p N) := by
      change (((leftShift p N) ^ q) * (Hinv ^ q)) ((T p N)^[r + 1] (basicTuple p N)) = _
      rw [hmul1]
      rfl
    rw [hlhs, pow_apply_eq_iterate] at h
    exact h
  -- First prove `r = 0`:
  -- The RHS `(leftShift p N)^[q] (T e)` is supported on `{-Fin.ofNat N q, -Fin.ofNat N q - 1}`.
  -- The LHS `(T p N)^[r + 1] e` (`r + 1 < N`) is `1 ≠ 0` at `0` and `-Fin.ofNat N (r + 1)`.
  have hsupp_rhs : ∀ i : Fin N,
      (leftShift p N)^[q] (T p N (basicTuple p N)) i ≠ 0 →
        i = -Fin.ofNat N q ∨ i = -Fin.ofNat N q - 1 := by
    intro i hi
    rw [leftShift_iterate_apply, T_apply] at hi
    by_contra hneither
    push Not at hneither
    have hne1 : i + Fin.ofNat N q ≠ 0 := fun h => hneither.1 (eq_neg_of_add_eq_zero_left h)
    have hne2 : i + Fin.ofNat N q + 1 ≠ 0 := by
      intro h
      apply hneither.2
      have hsub : i + Fin.ofNat N q = -1 := eq_neg_of_add_eq_zero_left h
      calc
        i = i + Fin.ofNat N q - Fin.ofNat N q := (add_sub_cancel_right i _).symm
        _ = -1 - Fin.ofNat N q := by rw [hsub]
        _ = -Fin.ofNat N q - 1 := by rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg]
    rw [basicTuple_of_ne_zero p N hne1, basicTuple_of_ne_zero p N hne2, add_zero] at hi
    exact hi rfl
  have hr1_lt : r + 1 < N := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hval0 : (T p N)^[r + 1] (basicTuple p N) 0 ≠ 0 := by
    rw [prop_dev_basicTuple_of_lt hr1_lt 0]
    simp
  have hval_r1 : (T p N)^[r + 1] (basicTuple p N) (-Fin.ofNat N (r + 1)) ≠ 0 := by
    rw [prop_dev_basicTuple_of_lt hr1_lt (-Fin.ofNat N (r + 1))]
    simp [Nat.mod_eq_of_lt hr1_lt]
  rw [hTr1_eq] at hval0 hval_r1
  have h0_mem := hsupp_rhs 0 hval0
  have hr1_mem := hsupp_rhs (-Fin.ofNat N (r + 1)) hval_r1
  have hr0 : r = 0 := by
    -- From `h0_mem` and `hr1_mem`, `-Fin.ofNat N (r + 1)` is in `{0, 1, -1}`!
    have hcases : -Fin.ofNat N (r + 1) = 0 ∨ -Fin.ofNat N (r + 1) = 1 ∨
        -Fin.ofNat N (r + 1) = -1 := by
      rcases h0_mem with h0a | h0b <;> rcases hr1_mem with hra | hrb
      · exact Or.inl (hra.trans h0a.symm)
      · exact Or.inr (Or.inr (by rw [hrb, ← h0a, zero_sub]))
      · exact Or.inr (Or.inl (by
          have : -Fin.ofNat N q = 1 := eq_of_sub_eq_zero h0b.symm
          exact hra.trans this))
      · exact Or.inl (hrb.trans h0b.symm)
    rcases hcases with hc | hc | hc
    · exfalso
      have hpos : Fin.ofNat N (r + 1) = 0 := neg_eq_zero.mp hc
      have hval := congr_arg Fin.val hpos
      simp [Nat.mod_eq_of_lt hr1_lt] at hval
    · exfalso
      -- `-Fin.ofNat N (r + 1) = 1` means `Fin.ofNat N (r + 1) + 1 = 0`, so `r + 2 = N = p ^ n + 1`,
      -- i.e. `r = p ^ n - 1`, contradicting `r < p ^ n - 1`!
      have hsum0 : Fin.ofNat N (r + 1) + 1 = 0 := by
        rw [← neg_neg (Fin.ofNat N (r + 1)), hc]
        simp
      have hsum_val : (r + 2) % N = 0 := by
        have h1 : (Fin.ofNat N (r + 1) + 1).val = 0 := congr_arg Fin.val hsum0
        have h2 : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt h1_lt_N
        rw [Fin.val_add, h2, Fin.val_ofNat, Nat.mod_eq_of_lt hr1_lt] at h1
        simpa [add_assoc] using h1
      have hr2_lt : r + 2 < N := by omega
      rw [Nat.mod_eq_of_lt hr2_lt] at hsum_val
      omega
    · have h1 : Fin.ofNat N (r + 1) = 1 := neg_inj.mp hc
      have hval : (Fin.ofNat N (r + 1)).val = (1 : Fin N).val := congr_arg Fin.val h1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt hr1_lt,
        show (1 : Fin N).val = 1 from Nat.mod_eq_of_lt h1_lt_N] at hval
      omega
  -- Now `r = 0`, so `(leftShift p N)^[q] (T e) = T e`!
  -- Show `N ∣ q` by comparing the support `{0, -1}` of `T e` with `{-q, -q - 1}`!
  rw [hr0, zero_add, Function.iterate_one] at hTr1_eq
  have hN_dvd_q : N ∣ q := by
    have hq0 : Fin.ofNat N q = 0 := by
      -- Both `0` and `-1` are in the support of `T e = (leftShift p N)^[q] (T e)`.
      have hneg1_val : T p N (basicTuple p N) (-1 : Fin N) ≠ 0 := by
        rw [T_apply, neg_add_cancel, basicTuple_zero]
        have hne0 : (-1 : Fin N) ≠ 0 := by
          intro h
          have : (1 : Fin N) = 0 := neg_eq_zero.mp h
          have h1v : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt h1_lt_N
          rw [this, Fin.val_zero] at h1v
          exact Nat.zero_ne_one h1v
        rw [basicTuple_of_ne_zero p N hne0, zero_add]
        exact one_ne_zero
      rw [hTr1_eq] at hneg1_val
      have hneg1_mem := hsupp_rhs (-1) hneg1_val
      rcases h0_mem with h0a | h0b
      · exact neg_eq_zero.mp h0a.symm
      · exfalso
        have hq_eq : -Fin.ofNat N q = 1 := eq_of_sub_eq_zero h0b.symm
        rcases hneg1_mem with ha | hb
        · rw [hq_eq] at ha
          -- `-1 = 1` in `Fin N`, impossible since `N ≥ 3`
          have h20 : (2 : Fin N) = 0 := by
            calc
              (2 : Fin N) = 1 + 1 := by
                ext
                simp [Fin.val_add, Nat.mod_eq_of_lt h1_lt_N, Nat.mod_eq_of_lt h2_lt_N]
              _ = (-1 : Fin N) + 1 := by rw [ha]
              _ = 0 := neg_add_cancel 1
          have h2v : (2 : Fin N).val = 2 := Nat.mod_eq_of_lt h2_lt_N
          rw [h20, Fin.val_zero] at h2v
          omega
        · rw [hq_eq, sub_self] at hb
          have h10 : (1 : Fin N) = 0 := neg_eq_zero.mp hb
          have h1v : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt h1_lt_N
          rw [h10, Fin.val_zero] at h1v
          exact Nat.zero_ne_one h1v
    have hqmod : q % N = 0 := by
      have := congr_arg Fin.val hq0
      simpa [Fin.val_ofNat] using this
    exact Nat.dvd_of_mod_eq_zero hqmod
  have hdvd_lower : p ^ (2 * n) - 1 ∣ period p N := by
    rw [← hprod_eq, hP_eq, hr0, zero_add]
    exact Nat.mul_dvd_mul_right hN_dvd_q (p ^ n - 1)
  exact Nat.dvd_antisymm hdvd_raw hdvd_lower

/-- Explicit period formula for `n = p ^ k * (p ^ m - 1)`: if `p` is prime, `k ≥ 0`, and `n ≥ 1`
(`1 < n` if `p = 2`), then `P(p, p ^ k * (p ^ n - 1)) = p ^ k * (p ^ n - 1)`. -/
theorem prop_sum_diff_power_p_one {p k n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h2 : p = 2 → 1 < n) :
    have : NeZero (p ^ k * (p ^ n - 1)) :=
      ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero)
        (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt (by omega)))⟩
    period p (p ^ k * (p ^ n - 1)) = p ^ k * (p ^ n - 1) := by
  have hpow_gt2 : 2 < p ^ n := by
    by_cases hp2 : p = 2
    · subst hp2
      calc
        2 < 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (h2 rfl)
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      calc
        2 < 3 := by decide
        _ ≤ p ^ 1 := by simpa using hp3
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hN_gt1 : 1 < p ^ n - 1 := by omega
  have : NeZero (p ^ n - 1) := ⟨by omega⟩
  have : NeZero (p ^ k * (p ^ n - 1)) :=
    ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero) (by omega)⟩
  have hndvd : ¬ p ∣ p ^ n - 1 := by
    intro hdiv
    have hpdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpdvd hdiv
      rwa [Nat.sub_sub_self (by omega)] at hsub
    exact hp.not_dvd_one h1
  have hscale : period p (p ^ k * (p ^ n - 1)) = p ^ k * period p (p ^ n - 1) :=
    prop_base_case_one_mul hp hndvd (Or.inr (Or.inl hN_gt1))
  have hbase : period p (p ^ n - 1) = p ^ n - 1 := period_prime_pow_sub_one hp hn h2
  change period p (p ^ k * (p ^ n - 1)) = p ^ k * (p ^ n - 1)
  rw [hscale, hbase]

/-- Explicit period formula for `n = p ^ k * (p ^ m + 1)`: if `p` is prime, `k ≥ 0`, and `n ≥ 1`,
then `P(p, p ^ k * (p ^ n + 1)) = p ^ k * (p ^ (2 * n) - 1)`. -/
theorem prop_sum_diff_power_p_two {p k n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    have : NeZero (p ^ k * (p ^ n + 1)) :=
      ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero) (Nat.succ_ne_zero _)⟩
    period p (p ^ k * (p ^ n + 1)) = p ^ k * (p ^ (2 * n) - 1) := by
  have hpn_ge2 : 2 ≤ p ^ n := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hN_gt1 : 1 < p ^ n + 1 := by omega
  have : NeZero (p ^ n + 1) := ⟨Nat.succ_ne_zero _⟩
  have : NeZero (p ^ k * (p ^ n + 1)) :=
    ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero) (Nat.succ_ne_zero _)⟩
  have hndvd : ¬ p ∣ p ^ n + 1 := by
    intro hdiv
    have hpdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_right hpdvd).mp hdiv)
  have hscale : period p (p ^ k * (p ^ n + 1)) = p ^ k * period p (p ^ n + 1) :=
    prop_base_case_one_mul hp hndvd (Or.inr (Or.inl hN_gt1))
  have hbase : period p (p ^ n + 1) = p ^ (2 * n) - 1 := period_prime_pow_add_one hp hn
  change period p (p ^ k * (p ^ n + 1)) = p ^ k * (p ^ (2 * n) - 1)
  rw [hscale, hbase]

/-- Combined explicit period formulas for `p ^ k * (p ^ n ± 1)`: for any prime `p`, `k ≥ 0`,
and `n ≥ 1` (`1 < n` when `p = 2`), both `P(p, p ^ k * (p ^ n - 1)) = p ^ k * (p ^ n - 1)`
and `P(p, p ^ k * (p ^ n + 1)) = p ^ k * (p ^ (2 * n) - 1)`. -/
theorem prop_sum_diff_power_p {p k n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h2 : p = 2 → 1 < n) :
    have : NeZero (p ^ k * (p ^ n - 1)) :=
      ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero)
        (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt (by omega)))⟩
    have : NeZero (p ^ k * (p ^ n + 1)) :=
      ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero) (Nat.succ_ne_zero _)⟩
    period p (p ^ k * (p ^ n - 1)) = p ^ k * (p ^ n - 1) ∧
      period p (p ^ k * (p ^ n + 1)) = p ^ k * (p ^ (2 * n) - 1) :=
  ⟨prop_sum_diff_power_p_one hp hn h2, prop_sum_diff_power_p_two hp hn⟩

end Papers.arxiv_1905_01765
