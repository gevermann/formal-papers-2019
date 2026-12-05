module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Dular, "Cycles of Sums of Integers",
   arXiv:1905.01765, https://arxiv.org/abs/1905.01765. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Basic Theory of T-Sequences and Period Multiplicativity

This module formalizes Sections 1–3 of Bruno Dular's *Cycles of Sums of Integers*
(`arXiv:1905.01765v2`, May 2020, *The Fibonacci Quarterly*, vol. 58 no. 2, 126–139). We study the
cyclic-sum operator `T` on `Fin n → ZMod m`, cycle lengths, the set `inCycleSet m n` of tuples
belonging to a cycle, the period function `P(m, n)`, the binomial expansion of iterates `T^[k]`,
vanishing sequences over powers of `2`, the prime-power identity `T ^ (p ^ k) = I + H ^ (p ^ k)`
modulo a prime `p`, divisibility properties of `P(m, n)`, and multiplicativity of `P(m, n)` over
pairwise coprime moduli.

All results are proved unconditionally under standard Lean axioms (`0` `sorry`,
`0` custom axioms).

## Main declarations

- `T`, `basicTuple`, `leftShift`, `sumComponents`, `modMap`: the cyclic-sum linear endomorphism,
  the basic tuple `(1, 0, ..., 0)`, the left-shift map, the component-sum map, and modular
  reduction along `d ∣ m`.
- `HasCycleLength`, `cycleLength`, `inCycleSet`, `period`: cycle length predicate, minimal
  cycle length, the set of periodic tuples, and the period function `P(m, n)`.
- `period_eq_cycleLength_basicTuple`, `cycleLength_dvd_period`: `P(m, n)` equals the cycle
  length of `basicTuple m n` and is a multiple of every tuple's cycle length.
- `prop_dev`: binomial expansion of `(T m n)^[k] a`.
- `Vanishes`, `thm_power_two_vanishes`, `thm_power_two_period`, `thm_power_two_reciprocal`:
  characterization of vanishing sequences and the power-of-two theorem.
- `lem_I_add_H`, `prop_prime_div_one`, `prop_prime_div_neg_one`: prime-power endomorphism
  identity and period divisibility criteria modulo a prime.
- `prop_div`, `thm_multiplicity_coprime`, `thm_multiplicity`: divisibility `P(d, n) ∣ P(m, n)`
  for `d ∣ m` and LCM multiplicativity for pairwise coprime moduli.

## Source correspondence

- `main.tex` (Definition 1.1, Remark 1.2): `T`, `basicTuple`, `modMap`, `modMap_T`,
  `modMap_basicTuple`.
- `main.tex` (Definition 1.3): `HasCycleLength`, `cycleLength`, `inCycleSet`,
  `modMap_mem_inCycleSet`.
- `main.tex` (Definition 1.4, Proposition 1.5): `period`, `period_eq_cycleLength_basicTuple`,
  `cycleLength_dvd_period`, `period_ten_four`.
- `main.tex` (Proposition 2.1, Definition 2.2, Theorem 2.3): `prop_dev`, `Vanishes`,
  `thm_power_two_vanishes`, `thm_power_two_period`, `thm_power_two_reciprocal`.
- `main.tex` (Lemma 2.4, Proposition 2.5): `leftShift`, `T_eq_id_add_leftShift`, `lem_I_add_H`,
  `prop_prime_div_one`, `prop_prime_div_neg_one`.
- `main.tex` (Proposition 3.1, Theorem 3.2): `prop_div`, `thm_multiplicity_coprime`,
  `thm_multiplicity`.
-/

@[expose] public section

namespace Papers.arxiv_1905_01765

/-! ### 1. Cyclic-Sum Map, Basic Tuple, Left Shift, and Modular Reduction -/

/-- The cyclic-sum linear map `T : (Fin n → ZMod m) →ₗ[ZMod m] (Fin n → ZMod m)` sending
`a` to `fun i => a i + a (i + 1)` with indices modulo `n`. -/
def T (m n : ℕ) [NeZero n] : (Fin n → ZMod m) →ₗ[ZMod m] (Fin n → ZMod m) where
  toFun a i := a i + a (i + 1)
  map_add' a b := by
    ext i
    dsimp
    ring
  map_smul' c a := by
    ext i
    dsimp
    ring

/-- Pointwise evaluation of `T`. -/
@[simp, grind =]
theorem T_apply (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) (i : Fin n) :
    T m n a i = a i + a (i + 1) :=
  rfl

/-- Iterates of `T` commute with vector addition. -/
theorem T_iterate_add (m n : ℕ) [NeZero n] (k : ℕ) (a b : Fin n → ZMod m) :
    (T m n)^[k] (a + b) = (T m n)^[k] a + (T m n)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply', ih, map_add]

/-- Iterates of `T` commute with scalar multiplication. -/
theorem T_iterate_smul (m n : ℕ) [NeZero n] (k : ℕ) (c : ZMod m) (a : Fin n → ZMod m) :
    (T m n)^[k] (c • a) = c • (T m n)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply', ih, map_smul]

/-- Iterates of `T` commute with negation. -/
theorem T_iterate_neg (m n : ℕ) [NeZero n] (k : ℕ) (a : Fin n → ZMod m) :
    (T m n)^[k] (-a) = -(T m n)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply', ih, map_neg]

/-- Iterates of `T` commute with subtraction. -/
theorem T_iterate_sub (m n : ℕ) [NeZero n] (k : ℕ) (a b : Fin n → ZMod m) :
    (T m n)^[k] (a - b) = (T m n)^[k] a - (T m n)^[k] b := by
  rw [sub_eq_add_neg, T_iterate_add, T_iterate_neg, ← sub_eq_add_neg]

/-- Iterates of `T` fix the zero tuple. -/
theorem T_iterate_zero (m n : ℕ) [NeZero n] (k : ℕ) :
    (T m n)^[k] (0 : Fin n → ZMod m) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- The only fixed point of `T` is `0`. -/
theorem T_fixed_eq_zero {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} (h : T m n a = a) :
    a = 0 := by
  ext j
  have hj := congr_fun h (j - 1)
  rw [T_apply, sub_add_cancel] at hj
  exact add_eq_left.mp hj

/-- The basic tuple `(1, 0, ..., 0)` in `Fin n → ZMod m`. -/
def basicTuple (m n : ℕ) [NeZero n] : Fin n → ZMod m :=
  fun i => if i = 0 then 1 else 0

/-- Evaluation of `basicTuple` at index `i`. -/
theorem basicTuple_apply (m n : ℕ) [NeZero n] (i : Fin n) :
    basicTuple m n i = if i = 0 then 1 else 0 :=
  rfl

/-- At index `0`, `basicTuple` takes the value `1`. -/
@[simp]
theorem basicTuple_zero (m n : ℕ) [NeZero n] :
    basicTuple m n 0 = 1 := by
  simp [basicTuple_apply]

/-- At every nonzero index, `basicTuple` takes the value `0`. -/
@[simp]
theorem basicTuple_of_ne_zero (m n : ℕ) [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    basicTuple m n i = 0 := by
  simp [basicTuple_apply, hi]

/-- The left-shift linear endomorphism sending `a` to `fun i => a (i + 1)`. -/
def leftShift (m n : ℕ) [NeZero n] : (Fin n → ZMod m) →ₗ[ZMod m] (Fin n → ZMod m) where
  toFun a i := a (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `leftShift`. -/
@[simp, grind =]
theorem leftShift_apply (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) (i : Fin n) :
    leftShift m n a i = a (i + 1) :=
  rfl

/-- Decomposition `T = I + H` in `Module.End (ZMod m) (Fin n → ZMod m)`. -/
theorem T_eq_id_add_leftShift (m n : ℕ) [NeZero n] :
    T m n = LinearMap.id + leftShift m n := by
  ext a i
  simp

/-- `leftShift` and `T` commute as linear endomorphisms. -/
theorem leftShift_comp_T (m n : ℕ) [NeZero n] :
    (leftShift m n).comp (T m n) = (T m n).comp (leftShift m n) := by
  ext a i
  simp

/-- Iterates of `leftShift` commute with iterates of `T`. -/
theorem leftShift_iterate_comm_T_iterate (m n : ℕ) [NeZero n] (j k : ℕ)
    (a : Fin n → ZMod m) :
    (leftShift m n)^[j] ((T m n)^[k] a) = (T m n)^[k] ((leftShift m n)^[j] a) := by
  have hcomm : Function.Commute (leftShift m n) (T m n) := fun x => by
    change (leftShift m n).comp (T m n) x = (T m n).comp (leftShift m n) x
    rw [leftShift_comp_T]
  exact (hcomm.iterate_iterate j k).eq a

private theorem fin_ofNat_add (n : ℕ) [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  open Fin.NatCast in
  simp [Fin.ofNat_eq_cast]

private theorem fin_ofNat_self (n : ℕ) [NeZero n] : Fin.ofNat n n = 0 := by
  open Fin.NatCast in
  simp

private theorem fin_ofNat_val_eq_self {n : ℕ} [NeZero n] (i : Fin n) :
    Fin.ofNat n i.val = i := by
  open Fin.NatCast in
  simp [Fin.ofNat_eq_cast]

private theorem fin_ofNat_eq_of_modEq {n a b : ℕ} [NeZero n] (h : a ≡ b [MOD n]) :
    Fin.ofNat n a = Fin.ofNat n b := by
  open Fin.NatCast in
  simp only [Fin.ofNat_eq_cast, Fin.ext_iff, Fin.val_natCast]
  exact h

/-- Pointwise formula for iterates of `leftShift`. -/
theorem leftShift_iterate_apply (m n : ℕ) [NeZero n] (k : ℕ) (a : Fin n → ZMod m)
    (i : Fin n) :
    (leftShift m n)^[k] a i = a (i + Fin.ofNat n k) := by
  induction k generalizing i with
  | zero =>
    open Fin.NatCast in
    simp [Fin.ofNat_eq_cast]
  | succ k ih =>
    rw [Function.iterate_succ_apply', leftShift_apply, ih (i + 1), fin_ofNat_add,
      add_assoc, add_comm (1 : Fin n)]
    rfl

/-- Applying `leftShift` `n` times is the identity endomorphism. -/
theorem leftShift_pow_n (m n : ℕ) [NeZero n] :
    (leftShift m n) ^ n = 1 := by
  ext a i
  rw [pow_apply_eq_iterate, leftShift_iterate_apply, fin_ofNat_self, add_zero]
  rfl

/-- Iterating `leftShift` `n` times fixes every tuple. -/
theorem leftShift_iterate_n (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) :
    (leftShift m n)^[n] a = a := by
  rw [← pow_apply_eq_iterate, leftShift_pow_n]
  rfl

/-- Every tuple is a linear combination of left-shifts of `basicTuple`. -/
theorem tuple_eq_sum_leftShift_basicTuple (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) :
    a = ∑ i : Fin n, a i • (leftShift m n)^[(-i).val] (basicTuple m n) := by
  ext k
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul, leftShift_iterate_apply, fin_ofNat_val_eq_self,
    basicTuple_apply, add_neg_eq_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Ne.symm hik]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Sum of components of a tuple in `Fin n → ZMod m`. -/
def sumComponents (m n : ℕ) : (Fin n → ZMod m) →ₗ[ZMod m] ZMod m where
  toFun a := ∑ i : Fin n, a i
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

/-- Evaluation of `sumComponents`. -/
@[simp]
theorem sumComponents_apply (m n : ℕ) (a : Fin n → ZMod m) :
    sumComponents m n a = ∑ i : Fin n, a i :=
  rfl

/-- The component sum of `basicTuple` is `1`. -/
theorem sumComponents_basicTuple (m n : ℕ) [NeZero n] :
    sumComponents m n (basicTuple m n) = 1 := by
  rw [sumComponents_apply, Finset.sum_eq_single (0 : Fin n)]
  · exact basicTuple_zero m n
  · intro i _ hi
    exact basicTuple_of_ne_zero m n hi
  · intro h0
    exact (h0 (Finset.mem_univ 0)).elim

/-- Applying `T` doubles the component sum. -/
theorem sumComponents_T (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) :
    sumComponents m n (T m n a) = 2 * sumComponents m n a := by
  simp only [sumComponents_apply, T_apply, Finset.sum_add_distrib, two_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) a

/-- Iterating `T` `k` times scales the component sum by `2 ^ k`. -/
theorem sumComponents_iterate_T (m n : ℕ) [NeZero n] (k : ℕ) (a : Fin n → ZMod m) :
    sumComponents m n ((T m n)^[k] a) = (2 : ZMod m) ^ k * sumComponents m n a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', sumComponents_T, ih, pow_succ', mul_assoc]

/-- Reduction modulo `d` when `d ∣ m`, acting componentwise on `Fin n → ZMod m`. -/
def modMap (d m n : ℕ) (hd : d ∣ m) : (Fin n → ZMod m) →+ (Fin n → ZMod d) where
  toFun a i := ZMod.castHom hd (ZMod d) (a i)
  map_zero' := by
    ext i
    exact (ZMod.castHom hd (ZMod d)).map_zero
  map_add' a b := by
    ext i
    exact (ZMod.castHom hd (ZMod d)).map_add (a i) (b i)

/-- Pointwise evaluation of `modMap`. -/
@[simp, grind =]
theorem modMap_apply (d m n : ℕ) (hd : d ∣ m) (a : Fin n → ZMod m) (i : Fin n) :
    modMap d m n hd a i = ZMod.castHom hd (ZMod d) (a i) :=
  rfl

/-- `modMap` intertwines `T m n` and `T d n`. -/
theorem modMap_T (d m n : ℕ) [NeZero n] (hd : d ∣ m) (a : Fin n → ZMod m) :
    modMap d m n hd (T m n a) = T d n (modMap d m n hd a) := by
  ext i
  simp only [modMap_apply, T_apply, map_add]

/-- `modMap` intertwines iterates of `T m n` and `T d n`. -/
theorem modMap_iterate_T (d m n : ℕ) [NeZero n] (hd : d ∣ m) (k : ℕ)
    (a : Fin n → ZMod m) :
    modMap d m n hd ((T m n)^[k] a) = (T d n)^[k] (modMap d m n hd a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', modMap_T, ih, Function.iterate_succ_apply']

/-- `modMap` sends `basicTuple m n` to `basicTuple d n`. -/
@[simp]
theorem modMap_basicTuple (d m n : ℕ) [NeZero n] (hd : d ∣ m) :
    modMap d m n hd (basicTuple m n) = basicTuple d n := by
  ext i
  simp only [modMap_apply, basicTuple_apply]
  split_ifs
  · exact (ZMod.castHom hd (ZMod d)).map_one
  · exact (ZMod.castHom hd (ZMod d)).map_zero

/-- For `0 < m` and `d ∣ m`, `modMap d m n hd a = 0` iff `d` divides every `ZMod.val (a i)`. -/
theorem modMap_eq_zero_iff_dvd {d m n : ℕ} (hd : d ∣ m) (hm : 0 < m)
    (a : Fin n → ZMod m) :
    modMap d m n hd a = 0 ↔ ∀ i, d ∣ (a i).val := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [modMap_apply, Pi.zero_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val (a i)]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

/-- Two tuples modulo `p * q` (`p, q` coprime and positive) are equal iff their reductions
modulo `p` and modulo `q` are both equal. -/
theorem eq_of_modMap_eq_of_coprime {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) {a b : Fin n → ZMod (p * q)}
    (hpa : modMap p (p * q) n (dvd_mul_right p q) a =
      modMap p (p * q) n (dvd_mul_right p q) b)
    (hqb : modMap q (p * q) n (dvd_mul_left q p) a =
      modMap q (p * q) n (dvd_mul_left q p) b) :
    a = b := by
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  have : NeZero (p * q) := ⟨hpq.ne'⟩
  have hpsub : modMap p (p * q) n (dvd_mul_right p q) (a - b) = 0 := by
    rw [map_sub, sub_eq_zero, hpa]
  have hqsub : modMap q (p * q) n (dvd_mul_left q p) (a - b) = 0 := by
    rw [map_sub, sub_eq_zero, hqb]
  have hdp := (modMap_eq_zero_iff_dvd (dvd_mul_right p q) hpq (a - b)).mp hpsub
  have hdq := (modMap_eq_zero_iff_dvd (dvd_mul_left q p) hpq (a - b)).mp hqsub
  rw [← sub_eq_zero]
  ext i
  have hdvd : p * q ∣ ((a - b) i).val := hcop.mul_dvd_of_dvd_of_dvd (hdp i) (hdq i)
  exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))

/-! ### 2. Cycle Lengths, Periodic Cycles, and the Period Function -/

/-- `HasCycleLength m n a P` holds when `P > 0` is the minimal eventual period of the
T-sequence generated by `a` in `Fin n → ZMod m` in the divisibility sense. -/
def HasCycleLength (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) (P : ℕ) : Prop :=
  0 < P ∧
    (∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a) ∧
      (∀ Q > 0, (∃ N > 0, ∀ k ≥ N, (T m n)^[k + Q] a = (T m n)^[k] a) → P ∣ Q)

/-- Definitional characterization of `HasCycleLength`. -/
theorem hasCycleLength_def (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) (P : ℕ) :
    HasCycleLength m n a P ↔
      0 < P ∧
        (∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a) ∧
          (∀ Q > 0, (∃ N > 0, ∀ k ≥ N, (T m n)^[k + Q] a = (T m n)^[k] a) → P ∣ Q) :=
  Iff.rfl

theorem HasCycleLength.pos {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} {P : ℕ}
    (h : HasCycleLength m n a P) : 0 < P :=
  h.1

theorem HasCycleLength.eventually_periodic {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} {P : ℕ}
    (h : HasCycleLength m n a P) : ∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a :=
  h.2.1

theorem HasCycleLength.dvd_of_eventually_periodic {m n : ℕ} [NeZero n] {a : Fin n → ZMod m}
    {P Q N : ℕ} (h : HasCycleLength m n a P) (hQ : 0 < Q) (hN : 0 < N)
    (hper : ∀ k ≥ N, (T m n)^[k + Q] a = (T m n)^[k] a) : P ∣ Q :=
  h.2.2 Q hQ ⟨N, hN, hper⟩

theorem HasCycleLength.unique {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} {P₁ P₂ : ℕ}
    (h₁ : HasCycleLength m n a P₁) (h₂ : HasCycleLength m n a P₂) : P₁ = P₂ :=
  Nat.dvd_antisymm
    (h₁.2.2 P₂ h₂.1 h₂.2.1)
    (h₂.2.2 P₁ h₁.1 h₁.2.1)

private theorem iterate_add_mul_eq_of_ge {α : Type*} {f : α → α} {a : α} {N P : ℕ}
    (hper : ∀ k ≥ N, f^[k + P] a = f^[k] a) :
    ∀ m k, N ≤ k → f^[k + P * m] a = f^[k] a
  | 0, _, _ => by simp
  | m + 1, k, hk => by
    rw [Nat.mul_succ, ← add_assoc, hper (k + P * m) (le_trans hk (Nat.le_add_right _ _)),
      iterate_add_mul_eq_of_ge hper m k hk]

private theorem eventually_periodic_of_iterate_eq {α : Type*} {f : α → α} {a : α} {N P : ℕ}
    (hstep : f^[N + P] a = f^[N] a) :
    ∀ k ≥ N, f^[k + P] a = f^[k] a := by
  intro k hk
  calc
    f^[k + P] a = f^[(k - N) + (N + P)] a := by congr 1; omega
    _ = f^[k - N] (f^[N + P] a) := Function.iterate_add_apply f (k - N) (N + P) a
    _ = f^[k - N] (f^[N] a) := by rw [hstep]
    _ = f^[(k - N) + N] a := (Function.iterate_add_apply f (k - N) N a).symm
    _ = f^[k] a := by congr 1; omega

private theorem exists_eventually_periodic_of_pos (m n : ℕ) [NeZero n] (hm : 0 < m)
    (a : Fin n → ZMod m) :
    ∃ P > 0, ∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (T m n)^[k + 1] a)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, i + 1, Nat.succ_pos i,
      eventually_periodic_of_iterate_eq ?_⟩
    rw [show i + 1 + (j - i) = j + 1 by omega, heq]
  · refine ⟨i - j, Nat.sub_pos_of_lt hlt, j + 1, Nat.succ_pos j,
      eventually_periodic_of_iterate_eq ?_⟩
    rw [show j + 1 + (i - j) = i + 1 by omega, ← heq]

/-- The cycle length of the T-sequence generated by `a` in `Fin n → ZMod m`, defined as the
smallest positive integer `P` for which `(T m n)^[k + P] a = (T m n)^[k] a` for all
sufficiently large `k`. -/
noncomputable def cycleLength (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) : ℕ :=
  sInf {P : ℕ | 0 < P ∧ ∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a}

/-- Definitional characterization of `cycleLength`. -/
theorem cycleLength_def (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) :
    cycleLength m n a =
      sInf {P : ℕ | 0 < P ∧ ∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a} :=
  rfl

private theorem hasCycleLength_of_isLeast {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} {P : ℕ}
    (hP : 0 < P) (hN : ∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a)
    (hmin : ∀ Q, 0 < Q → (∃ N > 0, ∀ k ≥ N, (T m n)^[k + Q] a = (T m n)^[k] a) → P ≤ Q) :
    HasCycleLength m n a P := by
  refine ⟨hP, hN, fun Q hQ hQN => ?_⟩
  rcases hN with ⟨N₁, hN₁, hper₁⟩
  rcases hQN with ⟨N₂, hN₂, hper₂⟩
  by_contra hnot
  have hr_pos : 0 < Q % P := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hnot)
  have hle : P ≤ Q % P := hmin (Q % P) hr_pos ⟨max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _),
    fun k hk => by
      have hk1 : N₁ ≤ k + Q % P := le_trans (le_max_left _ _) (le_trans hk (Nat.le_add_right _ _))
      have hk2 : N₂ ≤ k := le_trans (le_max_right _ _) hk
      have hmul := iterate_add_mul_eq_of_ge hper₁ (Q / P) (k + Q % P) hk1
      rw [add_assoc, add_comm (Q % P) (P * (Q / P)), Nat.div_add_mod] at hmul
      rw [← hmul, hper₂ k hk2]⟩
  exact absurd hle (Nat.mod_lt Q hP).not_ge

/-- For `0 < m`, `cycleLength m n a` satisfies `HasCycleLength m n a`. -/
theorem hasCycleLength_cycleLength {m n : ℕ} [NeZero n] (hm : 0 < m)
    (a : Fin n → ZMod m) :
    HasCycleLength m n a (cycleLength m n a) := by
  have hne : {P : ℕ | 0 < P ∧ ∃ N > 0, ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a}.Nonempty :=
    let ⟨P, hP, hN⟩ := exists_eventually_periodic_of_pos m n hm a
    ⟨P, hP, hN⟩
  have hmem := Nat.sInf_mem hne
  exact hasCycleLength_of_isLeast hmem.1 hmem.2 fun Q hQ hQN => Nat.sInf_le ⟨hQ, hQN⟩

/-- Any `P` satisfying `HasCycleLength m n a P` equals `cycleLength m n a`. -/
theorem HasCycleLength.eq_cycleLength {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} {P : ℕ}
    (h : HasCycleLength m n a P) : P = cycleLength m n a := by
  have hne : {Q : ℕ | 0 < Q ∧ ∃ N > 0, ∀ k ≥ N, (T m n)^[k + Q] a = (T m n)^[k] a}.Nonempty :=
    ⟨P, h.1, h.2.1⟩
  have hmem := Nat.sInf_mem hne
  have hc : HasCycleLength m n a (cycleLength m n a) :=
    hasCycleLength_of_isLeast hmem.1 hmem.2 fun Q hQ hQN => Nat.sInf_le ⟨hQ, hQN⟩
  exact h.unique hc

/-- For `0 < m`, `cycleLength m n a` is positive. -/
theorem cycleLength_pos {m n : ℕ} [NeZero n] (hm : 0 < m) (a : Fin n → ZMod m) :
    0 < cycleLength m n a :=
  (hasCycleLength_cycleLength hm a).pos

/-- Any positive eventual period of `a` is divisible by `cycleLength m n a`. -/
theorem cycleLength_dvd_of_eventually_periodic {m n : ℕ} [NeZero n] (a : Fin n → ZMod m)
    {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (hper : ∀ k ≥ N, (T m n)^[k + Q] a = (T m n)^[k] a) :
    cycleLength m n a ∣ Q := by
  have hne : {R : ℕ | 0 < R ∧ ∃ M > 0, ∀ k ≥ M, (T m n)^[k + R] a = (T m n)^[k] a}.Nonempty :=
    ⟨Q, hQ, N, hN, hper⟩
  have hmem := Nat.sInf_mem hne
  have hc : HasCycleLength m n a (cycleLength m n a) :=
    hasCycleLength_of_isLeast hmem.1 hmem.2 fun R hR hRN => Nat.sInf_le ⟨hR, hRN⟩
  exact hc.dvd_of_eventually_periodic hQ hN hper

/-- For `0 < m`, there exists a positive pre-period `N` for `cycleLength m n a`. -/
theorem exists_prePeriod_cycleLength {m n : ℕ} [NeZero n] (hm : 0 < m)
    (a : Fin n → ZMod m) :
    ∃ N > 0, ∀ k ≥ N, (T m n)^[k + cycleLength m n a] a = (T m n)^[k] a :=
  (hasCycleLength_cycleLength hm a).eventually_periodic

/-- The zero tuple has cycle length `1`. -/
@[simp]
theorem cycleLength_zero (m n : ℕ) [NeZero n] : cycleLength m n 0 = 1 := by
  have h : HasCycleLength m n 0 1 := by
    refine ⟨Nat.one_pos, ⟨1, Nat.one_pos, fun k _ => ?_⟩, fun Q _ _ => one_dvd Q⟩
    simp
  exact h.eq_cycleLength.symm

/-- Modulo `1`, every tuple has cycle length `1`. -/
@[simp]
theorem cycleLength_mod_one (n : ℕ) [NeZero n] (a : Fin n → ZMod 1) :
    cycleLength 1 n a = 1 := by
  rw [Subsingleton.elim a 0, cycleLength_zero]

/-- `inCycleSet m n` (`𝒞_m^n`) is the subset of `Fin n → ZMod m` consisting of all tuples
that belong to a cycle of `T m n`. -/
def inCycleSet (m n : ℕ) [NeZero n] : Set (Fin n → ZMod m) :=
  Function.periodicPts (T m n)

/-- Definitional characterization of `inCycleSet`. -/
theorem inCycleSet_def (m n : ℕ) [NeZero n] :
    inCycleSet m n = Function.periodicPts (T m n) :=
  rfl

/-- A tuple belongs to `inCycleSet m n` iff it is fixed by some positive iterate `(T m n)^[P]`. -/
theorem mem_inCycleSet_iff {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} :
    a ∈ inCycleSet m n ↔ ∃ P > 0, (T m n)^[P] a = a :=
  Iff.rfl

/-- A tuple belongs to `inCycleSet m n` iff it appears in the periodic tail of some T-sequence. -/
theorem mem_inCycleSet_iff_exists_tail {m n : ℕ} [NeZero n] {a : Fin n → ZMod m} :
    a ∈ inCycleSet m n ↔
      ∃ (b : Fin n → ZMod m) (N P : ℕ),
        0 < N ∧ 0 < P ∧ (∀ k ≥ N, (T m n)^[k + P] b = (T m n)^[k] b) ∧
          ∃ k ≥ N, a = (T m n)^[k] b := by
  constructor
  · rintro ⟨P, hP, hPa⟩
    dsimp [Function.IsPeriodicPt, Function.IsFixedPt] at hPa
    refine ⟨a, 1, P, Nat.one_pos, hP, fun k _ => ?_, P, hP, hPa.symm⟩
    rw [Function.iterate_add_apply, hPa]
  · rintro ⟨b, N, P, _, hP, hper, k, hk, rfl⟩
    refine ⟨P, hP, ?_⟩
    dsimp [Function.IsPeriodicPt, Function.IsFixedPt]
    rw [← Function.iterate_add_apply, add_comm, hper k hk]

/-- Any tuple appearing in the periodic tail of `a` lies in `inCycleSet m n`. -/
theorem iterate_mem_inCycleSet_of_eventually_periodic {m n : ℕ} [NeZero n]
    {a : Fin n → ZMod m} {N P : ℕ} (hP : 0 < P)
    (hper : ∀ k ≥ N, (T m n)^[k + P] a = (T m n)^[k] a) {k : ℕ} (hk : N ≤ k) :
    (T m n)^[k] a ∈ inCycleSet m n := by
  refine ⟨P, hP, ?_⟩
  dsimp [Function.IsPeriodicPt, Function.IsFixedPt]
  rw [← Function.iterate_add_apply, add_comm, hper k hk]

/-- For `0 < m`, every T-sequence eventually enters `inCycleSet m n` and repeats with period
`cycleLength m n a`. -/
theorem exists_iterate_mem_inCycleSet {m n : ℕ} [NeZero n] (hm : 0 < m)
    (a : Fin n → ZMod m) :
    ∃ N > 0, ∀ k ≥ N,
      (T m n)^[k] a ∈ inCycleSet m n ∧
        (T m n)^[k + cycleLength m n a] a = (T m n)^[k] a := by
  obtain ⟨N, hN, hper⟩ := exists_prePeriod_cycleLength hm a
  exact ⟨N, hN, fun k hk =>
    ⟨iterate_mem_inCycleSet_of_eventually_periodic (cycleLength_pos hm a) hper hk, hper k hk⟩⟩

/-- Modular reduction sends `inCycleSet m n` into `inCycleSet d n` whenever `d ∣ m`. -/
theorem modMap_mem_inCycleSet {d m n : ℕ} [NeZero n] (hd : d ∣ m) {a : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) :
    modMap d m n hd a ∈ inCycleSet d n := by
  have hsc : Function.Semiconj (modMap d m n hd) (T m n) (T d n) :=
    modMap_T d m n hd
  exact hsc.mapsTo_periodicPts ha

/-- `T m n` restricts to a bijection on `inCycleSet m n`. -/
theorem bijOn_T_inCycleSet (m n : ℕ) [NeZero n] :
    Set.BijOn (T m n) (inCycleSet m n) (inCycleSet m n) :=
  Function.bijOn_periodicPts (T m n)

/-- `0` belongs to `inCycleSet m n`. -/
theorem zero_mem_inCycleSet (m n : ℕ) [NeZero n] :
    (0 : Fin n → ZMod m) ∈ inCycleSet m n :=
  ⟨1, Nat.one_pos, map_zero (T m n)⟩

/-- `inCycleSet m n` is closed under addition. -/
theorem add_mem_inCycleSet {m n : ℕ} [NeZero n] {a b : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) (hb : b ∈ inCycleSet m n) :
    a + b ∈ inCycleSet m n := by
  rcases ha with ⟨P₁, hP₁, haP⟩
  rcases hb with ⟨P₂, hP₂, hbP⟩
  refine ⟨P₁ * P₂, Nat.mul_pos hP₁ hP₂, ?_⟩
  dsimp [Function.IsPeriodicPt, Function.IsFixedPt]
  have h1 : (T m n)^[P₁ * P₂] a = a := by
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate haP P₂
  have h2 : (T m n)^[P₁ * P₂] b = b := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.IsFixedPt.iterate hbP P₁
  rw [T_iterate_add, h1, h2]

/-- `inCycleSet m n` is closed under negation. -/
theorem neg_mem_inCycleSet {m n : ℕ} [NeZero n] {a : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) :
    -a ∈ inCycleSet m n := by
  rcases ha with ⟨P, hP, haP⟩
  refine ⟨P, hP, ?_⟩
  dsimp [Function.IsPeriodicPt, Function.IsFixedPt] at haP ⊢
  rw [T_iterate_neg, haP]

/-- `inCycleSet m n` is closed under subtraction. -/
theorem sub_mem_inCycleSet {m n : ℕ} [NeZero n] {a b : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) (hb : b ∈ inCycleSet m n) :
    a - b ∈ inCycleSet m n := by
  rw [sub_eq_add_neg]
  exact add_mem_inCycleSet ha (neg_mem_inCycleSet hb)

/-- `inCycleSet m n` is closed under scalar multiplication. -/
theorem smul_mem_inCycleSet {m n : ℕ} [NeZero n] (c : ZMod m) {a : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) :
    c • a ∈ inCycleSet m n := by
  rcases ha with ⟨P, hP, haP⟩
  refine ⟨P, hP, ?_⟩
  dsimp [Function.IsPeriodicPt, Function.IsFixedPt] at haP ⊢
  rw [T_iterate_smul, haP]

/-- `inCycleSet m n` is invariant under `T m n`. -/
theorem T_mem_inCycleSet {m n : ℕ} [NeZero n] {a : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) :
    T m n a ∈ inCycleSet m n :=
  (bijOn_T_inCycleSet m n).mapsTo ha

/-- `inCycleSet m n` is invariant under iterates of `T m n`. -/
theorem iterate_T_mem_inCycleSet {m n : ℕ} [NeZero n] (k : ℕ) {a : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) :
    (T m n)^[k] a ∈ inCycleSet m n := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_mem_inCycleSet ih

/-- `inCycleSet m n` is invariant under `leftShift m n`. -/
theorem leftShift_mem_inCycleSet {m n : ℕ} [NeZero n] {a : Fin n → ZMod m}
    (ha : a ∈ inCycleSet m n) :
    leftShift m n a ∈ inCycleSet m n := by
  rcases ha with ⟨P, hP, haP⟩
  refine ⟨P, hP, ?_⟩
  dsimp [Function.IsPeriodicPt, Function.IsFixedPt] at haP ⊢
  rw [← Function.iterate_one (leftShift m n), ← leftShift_iterate_comm_T_iterate,
    Function.iterate_one, haP]

/-- If `a ∈ inCycleSet m n`, then `(T m n)^[cycleLength m n a] a = a`. -/
theorem iterate_cycleLength_eq_of_mem_inCycleSet {m n : ℕ} [NeZero n]
    {a : Fin n → ZMod m} (ha : a ∈ inCycleSet m n) :
    (T m n)^[cycleLength m n a] a = a := by
  rcases ha with ⟨P, hP, haP⟩
  have hper : ∀ k ≥ 1, (T m n)^[k + P] a = (T m n)^[k] a := fun k _ => by
    dsimp [Function.IsPeriodicPt, Function.IsFixedPt] at haP
    rw [Function.iterate_add_apply, haP]
  have hne : {Q : ℕ | 0 < Q ∧ ∃ N > 0, ∀ k ≥ N, (T m n)^[k + Q] a = (T m n)^[k] a}.Nonempty :=
    ⟨P, hP, 1, Nat.one_pos, hper⟩
  obtain ⟨N, _, hperC⟩ := (Nat.sInf_mem hne).2
  have hNP : (T m n)^[N * P] a = a := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.IsFixedPt.iterate haP N
  have hstep := hperC (N * P) (Nat.le_mul_of_pos_right N hP)
  rw [add_comm (N * P) _, Function.iterate_add_apply, hNP] at hstep
  exact hstep

/-- For `a ∈ inCycleSet m n` and `Q > 0`, `cycleLength m n a ∣ Q ↔ (T m n)^[Q] a = a`. -/
theorem cycleLength_dvd_iff_iterate_eq_of_mem_inCycleSet {m n : ℕ} [NeZero n]
    {a : Fin n → ZMod m} (ha : a ∈ inCycleSet m n) {Q : ℕ} (hQ : 0 < Q) :
    cycleLength m n a ∣ Q ↔ (T m n)^[Q] a = a := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate (iterate_cycleLength_eq_of_mem_inCycleSet ha) r
  · intro hQa
    exact cycleLength_dvd_of_eventually_periodic a hQ Nat.one_pos fun k _ => by
      rw [Function.iterate_add_apply, hQa]

/-- For `a ∈ inCycleSet m n` and `Q > 0` with `(T m n)^[Q] a = a`, `cycleLength m n a ∣ Q`. -/
theorem cycleLength_dvd_of_iterate_eq_of_mem_inCycleSet {m n : ℕ} [NeZero n]
    {a : Fin n → ZMod m} (ha : a ∈ inCycleSet m n) {Q : ℕ} (hQ : 0 < Q)
    (hQa : (T m n)^[Q] a = a) :
    cycleLength m n a ∣ Q :=
  (cycleLength_dvd_iff_iterate_eq_of_mem_inCycleSet ha hQ).mpr hQa

/-- The period function `P(m, n)`, defined as the maximum cycle length over all T-sequences
in `Fin n → ZMod m`. -/
noncomputable def period (m n : ℕ) [NeZero n] : ℕ :=
  sSup {P : ℕ | ∃ a : Fin n → ZMod m, HasCycleLength m n a P}

/-- Definitional characterization of `period`. -/
theorem period_def (m n : ℕ) [NeZero n] :
    period m n = sSup {P : ℕ | ∃ a : Fin n → ZMod m, HasCycleLength m n a P} :=
  rfl

private theorem T_iterate_sum_leftShift_basicTuple (m n : ℕ) [NeZero n] (t : ℕ)
    (a : Fin n → ZMod m) :
    (T m n)^[t] a =
      ∑ i : Fin n, a i • (leftShift m n)^[(-i).val] ((T m n)^[t] (basicTuple m n)) := by
  conv_lhs => rw [tuple_eq_sum_leftShift_basicTuple m n a]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, T_iterate_add, ih,
      T_iterate_smul, leftShift_iterate_comm_T_iterate]

/-- For `0 < m`, every tuple's cycle length divides the cycle length of `basicTuple m n`. -/
theorem cycleLength_dvd_cycleLength_basicTuple {m n : ℕ} [NeZero n] (hm : 0 < m)
    (a : Fin n → ZMod m) :
    cycleLength m n a ∣ cycleLength m n (basicTuple m n) := by
  obtain ⟨N, hN, hper⟩ := exists_prePeriod_cycleLength hm (basicTuple m n)
  let P := cycleLength m n (basicTuple m n)
  have hP : 0 < P := cycleLength_pos hm (basicTuple m n)
  refine cycleLength_dvd_of_eventually_periodic a hP hN fun k hk => ?_
  rw [T_iterate_sum_leftShift_basicTuple m n (k + P) a,
    T_iterate_sum_leftShift_basicTuple m n k a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hper k hk]

/-- `P(m, n)` equals the cycle length of `basicTuple m n` whenever `0 < m`. -/
theorem period_eq_cycleLength_basicTuple {m n : ℕ} [NeZero n] (hm : 0 < m) :
    period m n = cycleLength m n (basicTuple m n) := by
  let S : Set ℕ := {P : ℕ | ∃ a : Fin n → ZMod m, HasCycleLength m n a P}
  have he : cycleLength m n (basicTuple m n) ∈ S :=
    ⟨basicTuple m n, hasCycleLength_cycleLength hm (basicTuple m n)⟩
  have hbdd : ∀ P ∈ S, P ≤ cycleLength m n (basicTuple m n) := by
    rintro P ⟨a, ha⟩
    rw [ha.eq_cycleLength]
    exact Nat.le_of_dvd (cycleLength_pos hm (basicTuple m n))
      (cycleLength_dvd_cycleLength_basicTuple hm a)
  exact le_antisymm (csSup_le ⟨_, he⟩ hbdd) (le_csSup ⟨_, hbdd⟩ he)

/-- Cycle lengths of all T-sequences in `Fin n → ZMod m` divide `P(m, n)`. -/
theorem cycleLength_dvd_period {m n : ℕ} [NeZero n] (hm : 0 < m) (a : Fin n → ZMod m) :
    cycleLength m n a ∣ period m n := by
  rw [period_eq_cycleLength_basicTuple hm]
  exact cycleLength_dvd_cycleLength_basicTuple hm a

/-- For `0 < m`, `period m n` is positive. -/
theorem period_pos {m n : ℕ} [NeZero n] (hm : 0 < m) : 0 < period m n := by
  rw [period_eq_cycleLength_basicTuple hm]
  exact cycleLength_pos hm (basicTuple m n)

/-- `period m n` is the cycle length of `basicTuple m n` whenever `0 < m`. -/
theorem hasCycleLength_period {m n : ℕ} [NeZero n] (hm : 0 < m) :
    HasCycleLength m n (basicTuple m n) (period m n) := by
  rw [period_eq_cycleLength_basicTuple hm]
  exact hasCycleLength_cycleLength hm (basicTuple m n)

/-- Any positive eventual period of `basicTuple m n` is divisible by `period m n`. -/
theorem period_dvd_of_basic_eventually_periodic {m n : ℕ} [NeZero n] (hm : 0 < m)
    {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (hper : ∀ k ≥ N, (T m n)^[k + Q] (basicTuple m n) = (T m n)^[k] (basicTuple m n)) :
    period m n ∣ Q := by
  rw [period_eq_cycleLength_basicTuple hm]
  exact cycleLength_dvd_of_eventually_periodic (basicTuple m n) hQ hN hper

/-- There is a single positive pre-period `N` that works uniformly for all tuples in
`Fin n → ZMod m` with period `P(m, n)`. -/
theorem exists_prePeriod_period {m n : ℕ} [NeZero n] (hm : 0 < m) :
    ∃ N > 0, ∀ (a : Fin n → ZMod m), ∀ k ≥ N,
      (T m n)^[k + period m n] a = (T m n)^[k] a := by
  obtain ⟨N, hN, hper⟩ := HasCycleLength.eventually_periodic (hasCycleLength_period (n := n) hm)
  refine ⟨N, hN, fun a k hk => ?_⟩
  rw [T_iterate_sum_leftShift_basicTuple m n (k + period m n) a,
    T_iterate_sum_leftShift_basicTuple m n k a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hper k hk]

/-- Every tuple in `inCycleSet m n` is fixed by `(T m n)^[period m n]`. -/
theorem iterate_period_eq_of_mem_inCycleSet {m n : ℕ} [NeZero n] (hm : 0 < m)
    {a : Fin n → ZMod m} (ha : a ∈ inCycleSet m n) :
    (T m n)^[period m n] a = a :=
  (cycleLength_dvd_iff_iterate_eq_of_mem_inCycleSet ha (period_pos hm)).mp
    (cycleLength_dvd_period hm a)

/-- For `0 < m`, `a ∈ inCycleSet m n` iff `(T m n)^[period m n] a = a`. -/
theorem mem_inCycleSet_iff_iterate_period_eq {m n : ℕ} [NeZero n] (hm : 0 < m)
    {a : Fin n → ZMod m} :
    a ∈ inCycleSet m n ↔ (T m n)^[period m n] a = a :=
  ⟨iterate_period_eq_of_mem_inCycleSet hm, fun h => ⟨period m n, period_pos hm, h⟩⟩

/-- Modulo `1`, the period is `1`. -/
@[simp]
theorem period_one (n : ℕ) [NeZero n] : period 1 n = 1 := by
  rw [period_eq_cycleLength_basicTuple Nat.one_pos, cycleLength_mod_one]

/-- Concrete verification of the paper's introductory example: `P(10, 4) = 4`. -/
theorem period_ten_four : period 10 4 = 4 := by
  have h48 : (T 10 4)^[8] (basicTuple 10 4) = (T 10 4)^[4] (basicTuple 10 4) := by
    ext i
    fin_cases i <;> decide
  have hper : ∀ k ≥ 4, (T 10 4)^[k + 4] (basicTuple 10 4) = (T 10 4)^[k] (basicTuple 10 4) :=
    eventually_periodic_of_iterate_eq h48
  have hdvd : period 10 4 ∣ 4 :=
    period_dvd_of_basic_eventually_periodic (by decide) (by decide) (by decide) hper
  have hle : period 10 4 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < period 10 4 := period_pos (by decide)
  have hcyc : (T 10 4)^[4] (basicTuple 10 4) ∈ inCycleSet 10 4 :=
    iterate_mem_inCycleSet_of_eventually_periodic (by decide) hper le_rfl
  have hfix : (T 10 4)^[period 10 4] ((T 10 4)^[4] (basicTuple 10 4)) =
      (T 10 4)^[4] (basicTuple 10 4) :=
    iterate_period_eq_of_mem_inCycleSet (by decide) hcyc
  interval_cases hP : period 10 4
  · have h54 : (T 10 4)^[5] (basicTuple 10 4) 0 = (T 10 4)^[4] (basicTuple 10 4) 0 :=
      congr_fun hfix 0
    revert h54
    decide
  · have h64 : (T 10 4)^[6] (basicTuple 10 4) 0 = (T 10 4)^[4] (basicTuple 10 4) 0 :=
      congr_fun hfix 0
    revert h64
    decide
  · exact absurd hdvd (by decide)
  · rfl

/-! ### 3. Binomial Expansion, Vanishing Sequences, and Prime-Power Identities -/

/-- Binomial expansion of `(T m n)^[k] a` at index `i`. -/
theorem prop_dev (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) (k : ℕ) (i : Fin n) :
    (T m n)^[k] a i =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ZMod m) * a (i + Fin.ofNat n j) := by
  induction k generalizing i with
  | zero =>
    open Fin.NatCast in
    simp [Fin.ofNat_eq_cast]
  | succ k ih =>
    rw [Function.iterate_succ_apply', T_apply, ih i, ih (i + 1)]
    have hshift (j : ℕ) : (i + 1) + Fin.ofNat n j = i + Fin.ofNat n (j + 1) := by
      rw [fin_ofNat_add, add_assoc, add_comm (1 : Fin n)]
      rfl
    simp_rw [hshift]
    rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k]
    have hcomb :
        (∑ j ∈ Finset.range k, (k.choose (j + 1) : ZMod m) * a (i + Fin.ofNat n (j + 1))) +
          ∑ j ∈ Finset.range k, (k.choose j : ZMod m) * a (i + Fin.ofNat n (j + 1)) =
            ∑ j ∈ Finset.range k,
              ((k + 1).choose (j + 1) : ZMod m) * a (i + Fin.ofNat n (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, ← Nat.cast_add, add_comm (k.choose (j + 1)), ← Nat.choose_succ_succ]
    calc
      (∑ j ∈ Finset.range k, (k.choose (j + 1) : ZMod m) * a (i + Fin.ofNat n (j + 1))) +
          (k.choose 0 : ZMod m) * a (i + Fin.ofNat n 0) +
          ((∑ j ∈ Finset.range k, (k.choose j : ZMod m) * a (i + Fin.ofNat n (j + 1))) +
            (k.choose k : ZMod m) * a (i + Fin.ofNat n (k + 1)))
          = ((k + 1).choose 0 : ZMod m) * a (i + Fin.ofNat n 0) +
              ((∑ j ∈ Finset.range k, (k.choose (j + 1) : ZMod m) * a (i + Fin.ofNat n (j + 1))) +
                ∑ j ∈ Finset.range k, (k.choose j : ZMod m) * a (i + Fin.ofNat n (j + 1))) +
              ((k + 1).choose (k + 1) : ZMod m) * a (i + Fin.ofNat n (k + 1)) := by
            simp only [Nat.choose_zero_right, Nat.choose_self]
            ring
      _ = ((k + 1).choose 0 : ZMod m) * a (i + Fin.ofNat n 0) +
            (∑ j ∈ Finset.range k,
              ((k + 1).choose (j + 1) : ZMod m) * a (i + Fin.ofNat n (j + 1))) +
            ((k + 1).choose (k + 1) : ZMod m) * a (i + Fin.ofNat n (k + 1)) := by
            rw [hcomb]
      _ = ∑ j ∈ Finset.range (k + 2),
            ((k + 1).choose j : ZMod m) * a (i + Fin.ofNat n j) := by
            rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ' _ k]
            ring

/-- A T-sequence generated by `a` vanishes if `(T m n)^[k] a = 0` for some `k > 0`. -/
def Vanishes (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) : Prop :=
  ∃ k > 0, (T m n)^[k] a = 0

/-- Definitional characterization of `Vanishes`. -/
theorem vanishes_def (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) :
    Vanishes m n a ↔ ∃ k > 0, (T m n)^[k] a = 0 :=
  Iff.rfl

/-- A tuple vanishes iff it has cycle length `1`. -/
theorem vanishes_iff_hasCycleLength_one (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) :
    Vanishes m n a ↔ HasCycleLength m n a 1 := by
  constructor
  · rintro ⟨N, hN, hzero⟩
    refine ⟨Nat.one_pos, ⟨N, hN, fun k hk => ?_⟩, fun Q _ _ => one_dvd Q⟩
    have hzero_k (r : ℕ) (hr : N ≤ r) : (T m n)^[r] a = 0 := by
      rw [← Nat.sub_add_cancel hr, Function.iterate_add_apply, hzero, T_iterate_zero]
    rw [hzero_k (k + 1) (by omega), hzero_k k hk]
  · rintro ⟨_, ⟨N, hN, hper⟩, _⟩
    refine ⟨N, hN, T_fixed_eq_zero ?_⟩
    simpa [Function.iterate_succ_apply'] using hper N le_rfl

/-- For `0 < m`, `Vanishes m n a ↔ cycleLength m n a = 1`. -/
theorem vanishes_iff_cycleLength_eq_one {m n : ℕ} [NeZero n] (hm : 0 < m)
    (a : Fin n → ZMod m) :
    Vanishes m n a ↔ cycleLength m n a = 1 := by
  rw [vanishes_iff_hasCycleLength_one]
  exact ⟨fun h => h.eq_cycleLength.symm, fun h => h ▸ hasCycleLength_cycleLength hm a⟩

/-- For `0 < m`, every T-sequence in `Fin n → ZMod m` vanishes iff `P(m, n) = 1`. -/
theorem forall_vanishes_iff_period_eq_one {m n : ℕ} [NeZero n] (hm : 0 < m) :
    (∀ a : Fin n → ZMod m, Vanishes m n a) ↔ period m n = 1 := by
  constructor
  · intro h
    rw [period_eq_cycleLength_basicTuple hm, ← vanishes_iff_cycleLength_eq_one hm]
    exact h (basicTuple m n)
  · intro hp a
    rw [vanishes_iff_cycleLength_eq_one hm]
    exact Nat.dvd_one.mp (hp ▸ cycleLength_dvd_period hm a)

/-- When `P(m, n) = 1` (`0 < m`), the only tuple in `inCycleSet m n` is `0`. -/
theorem inCycleSet_eq_singleton_zero_of_period_eq_one {m n : ℕ} [NeZero n] (hm : 0 < m)
    (hp : period m n = 1) :
    inCycleSet m n = {0} := by
  ext a
  rw [mem_inCycleSet_iff_iterate_period_eq hm, hp, Function.iterate_one, Set.mem_singleton_iff]
  exact ⟨T_fixed_eq_zero, fun ha => ha.symm ▸ map_zero (T m n)⟩

private theorem thm_power_two_vanishes_base (l : ℕ) (a : Fin (2 ^ l) → ZMod 2) :
    (T 2 (2 ^ l))^[2 ^ l] a = 0 := by
  ext i
  rw [prop_dev, Pi.zero_apply, Finset.sum_range_succ]
  nth_rw 1 [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := l))]
  rw [Finset.sum_range_succ']
  have hmid :
      ∑ j ∈ Finset.range (2 ^ l - 1),
        (((2 ^ l).choose (j + 1) : ZMod 2) * a (i + Fin.ofNat (2 ^ l) (j + 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hdvd : 2 ∣ (2 ^ l).choose (j + 1) :=
      Nat.prime_two.dvd_choose_pow (Nat.succ_ne_zero j) (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
  rw [hmid, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
    fin_ofNat_self, add_zero]
  open Fin.NatCast in
  simp only [Fin.ofNat_eq_cast, Nat.cast_zero, add_zero]
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Every T-sequence over `ZMod (2 ^ n)` of length `2 ^ l` vanishes. -/
theorem thm_power_two_vanishes (n l : ℕ) (a : Fin (2 ^ l) → ZMod (2 ^ n)) :
    Vanishes (2 ^ n) (2 ^ l) a := by
  induction n with
  | zero =>
    have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    exact ⟨1, Nat.one_pos, Subsingleton.elim _ 0⟩
  | succ n ih =>
    rcases n with _ | n
    · exact ⟨2 ^ l, pow_pos (by decide) l, thm_power_two_vanishes_base l a⟩
    · have hd : 2 ^ (n + 1) ∣ 2 ^ (n + 2) := pow_dvd_pow 2 (Nat.le_succ (n + 1))
      obtain ⟨k, hk, hkz⟩ := ih (modMap (2 ^ (n + 1)) (2 ^ (n + 2)) (2 ^ l) hd a)
      rw [← modMap_iterate_T] at hkz
      have hpos : 0 < 2 ^ (n + 2) := pow_pos (by decide) (n + 2)
      have hdvd := (modMap_eq_zero_iff_dvd hd hpos _).mp hkz
      let u : Fin (2 ^ l) → ZMod (2 ^ (n + 2)) :=
        fun i => (((T (2 ^ (n + 2)) (2 ^ l))^[k] a i).val / 2 ^ (n + 1) : ℕ)
      have h2pow : ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 2))) =
          (2 : ZMod (2 ^ (n + 2))) ^ (n + 1) := by
        norm_cast
      have hu : (T (2 ^ (n + 2)) (2 ^ l))^[k] a = (2 ^ (n + 1) : ZMod (2 ^ (n + 2))) • u := by
        ext i
        have : NeZero (2 ^ (n + 2)) := ⟨hpos.ne'⟩
        rw [Pi.smul_apply, smul_eq_mul, ← h2pow, ← Nat.cast_mul,
          Nat.mul_div_cancel' (hdvd i), ZMod.natCast_zmod_val]
      have h2d : 2 ∣ 2 ^ (n + 2) := dvd_pow_self 2 (Nat.succ_ne_zero (n + 1))
      have h2l : (T 2 (2 ^ l))^[2 ^ l] (modMap 2 (2 ^ (n + 2)) (2 ^ l) h2d u) = 0 :=
        thm_power_two_vanishes_base l _
      rw [← modMap_iterate_T] at h2l
      have h2dvd := (modMap_eq_zero_iff_dvd h2d hpos _).mp h2l
      refine ⟨k + 2 ^ l, Nat.add_pos_left hk _, ?_⟩
      rw [add_comm k (2 ^ l), Function.iterate_add_apply, hu, T_iterate_smul]
      ext i
      have : NeZero (2 ^ (n + 2)) := ⟨hpos.ne'⟩
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      conv_lhs => rw [← ZMod.natCast_zmod_val ((T (2 ^ (n + 2)) (2 ^ l))^[2 ^ l] u i)]
      rcases h2dvd i with ⟨q, hq⟩
      rw [hq, ← h2pow, ← Nat.cast_mul, ← mul_assoc, ← pow_succ, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right _ _

/-- `P(2 ^ n, 2 ^ l) = 1` for all `n, l : ℕ`. -/
theorem thm_power_two_period (n l : ℕ) : period (2 ^ n) (2 ^ l) = 1 :=
  (forall_vanishes_iff_period_eq_one (pow_pos (by decide) n)).mp (thm_power_two_vanishes n l)

/-- Reciprocally, if every T-sequence in `Fin n → ZMod m` vanishes, then `m` is a power of `2`. -/
theorem thm_power_two_reciprocal {m n : ℕ} [NeZero n]
    (hvan : ∀ a : Fin n → ZMod m, Vanishes m n a) :
    ∃ r : ℕ, m = 2 ^ r := by
  obtain ⟨k, _, hzero⟩ := hvan (basicTuple m n)
  have hsum : ((2 ^ k : ℕ) : ZMod m) = 0 := by
    have h0 : sumComponents m n ((T m n)^[k] (basicTuple m n)) = sumComponents m n 0 :=
      congr_arg (sumComponents m n) hzero
    rw [sumComponents_iterate_T, sumComponents_basicTuple, mul_one, map_zero] at h0
    norm_cast at h0
  obtain ⟨r, _, rfl⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hsum)
  exact ⟨r, rfl⟩

/-- For a prime `p`, `(T p n) ^ (p ^ k) = LinearMap.id + (leftShift p n) ^ (p ^ k)` as
linear endomorphisms of `Fin n → ZMod p`. -/
theorem lem_I_add_H (p n k : ℕ) [NeZero n] (hp : p.Prime) :
    (T p n) ^ (p ^ k) = LinearMap.id + (leftShift p n) ^ (p ^ k) := by
  have hcomm : Commute (1 : Module.End (ZMod p) (Fin n → ZMod p)) (leftShift p n) :=
    Commute.one_left (leftShift p n)
  have hexp := hcomm.add_pow_prime_pow_eq' hp k
  have hp_zero : (p : Module.End (ZMod p) (Fin n → ZMod p)) = 0 := by
    ext a i
    change ((p : ℕ) • a) i = 0
    simp [← Nat.cast_smul_eq_nsmul (ZMod p)]
  rw [T_eq_id_add_leftShift, ← Module.End.one_eq_id, hexp, one_pow, hp_zero, zero_mul, add_zero]

/-- Pointwise iterate form of `lem_I_add_H`: `(T p n)^[p ^ k] a = a + (leftShift p n)^[p ^ k] a`. -/
theorem lem_I_add_H_apply (p n k : ℕ) [NeZero n] (hp : p.Prime) (a : Fin n → ZMod p) :
    (T p n)^[p ^ k] a = a + (leftShift p n)^[p ^ k] a := by
  have h := DFunLike.congr_fun (lem_I_add_H p n k hp) a
  simpa [pow_apply_eq_iterate] using h

/-- If `p` is prime, `K > 0`, and `p ^ K ≡ 1 [MOD n]`, then `P(p, n)` divides `p ^ K - 1`. -/
theorem prop_prime_div_one {p n K : ℕ} [NeZero n] (hp : p.Prime) (hK : 0 < K)
    (hmod : p ^ K ≡ 1 [MOD n]) :
    period p n ∣ p ^ K - 1 := by
  have hH : (leftShift p n) ^ (p ^ K) = leftShift p n := by
    ext a i
    rw [pow_apply_eq_iterate, leftShift_iterate_apply, leftShift_apply,
      fin_ofNat_eq_of_modEq hmod]
    rfl
  have hT : (T p n) ^ (p ^ K) = T p n := by
    rw [lem_I_add_H p n K hp, hH, T_eq_id_add_leftShift]
  have hpow : 1 < p ^ K := one_lt_pow₀ hp.one_lt hK.ne'
  refine period_dvd_of_basic_eventually_periodic hp.pos (Nat.sub_pos_of_lt hpow) Nat.one_pos
    fun k hk => ?_
  have hk_eq : k + (p ^ K - 1) = (k - 1) + p ^ K := by omega
  have hTpK : (T p n)^[p ^ K] (basicTuple p n) = T p n (basicTuple p n) := by
    rw [← pow_apply_eq_iterate, hT]
  rw [hk_eq, Function.iterate_add_apply, hTpK]
  change (T p n)^[k - 1] ((T p n)^[1] (basicTuple p n)) = (T p n)^[k] (basicTuple p n)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]

/-- If `p` is prime, `K > 0`, and `(p ^ K : ℤ) ≡ -1 [ZMOD n]`, then `P(p, n)` divides
`n * (p ^ K - 1)`. -/
theorem prop_prime_div_neg_one {p n K : ℕ} [NeZero n] (hp : p.Prime) (hK : 0 < K)
    (hmod : (p ^ K : ℤ) ≡ -1 [ZMOD n]) :
    period p n ∣ n * (p ^ K - 1) := by
  have hdvd : n ∣ p ^ K + 1 := by
    have hdiv := dvd_neg.mpr (Int.modEq_iff_dvd.mp hmod)
    have hcast : -(-1 - (p ^ K : ℤ)) = ((p ^ K + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast] at hdiv
    exact Int.natCast_dvd_natCast.mp hdiv
  let Hinv : Module.End (ZMod p) (Fin n → ZMod p) := (leftShift p n) ^ (p ^ K)
  have hHinv_mul : Hinv * leftShift p n = 1 := by
    change (leftShift p n) ^ (p ^ K) * leftShift p n = 1
    rw [← pow_succ]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, pow_mul, leftShift_pow_n, one_pow]
  have hTpK : (T p n) ^ (p ^ K) = Hinv * T p n := by
    rw [lem_I_add_H p n K hp, T_eq_id_add_leftShift, ← Module.End.one_eq_id, mul_add, mul_one,
      hHinv_mul, add_comm]
  have hcomm : Commute Hinv (T p n) := by
    change Commute ((leftShift p n) ^ (p ^ K)) (T p n)
    refine Commute.pow_left ?_ (p ^ K)
    change (leftShift p n) * (T p n) = (T p n) * (leftShift p n)
    exact leftShift_comp_T p n
  have hHinv_n : Hinv ^ n = 1 := by
    change ((leftShift p n) ^ (p ^ K)) ^ n = 1
    rw [← pow_mul, mul_comm, pow_mul, leftShift_pow_n, one_pow]
  have hTnpK : (T p n) ^ (n * p ^ K) = (T p n) ^ n := by
    rw [mul_comm, pow_mul, hTpK, hcomm.mul_pow, hHinv_n, one_mul]
  have hn_pos : 0 < n := NeZero.pos n
  have hpow : 1 < p ^ K := one_lt_pow₀ hp.one_lt hK.ne'
  have hQ_pos : 0 < n * (p ^ K - 1) := Nat.mul_pos hn_pos (Nat.sub_pos_of_lt hpow)
  refine period_dvd_of_basic_eventually_periodic hp.pos hQ_pos hn_pos fun k hk => ?_
  have hk_eq : k + n * (p ^ K - 1) = (k - n) + n * p ^ K := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have hle : n ≤ n * p ^ K := Nat.le_mul_of_pos_right n (by omega)
    omega
  have hT_iter : (T p n)^[n * p ^ K] (basicTuple p n) = (T p n)^[n] (basicTuple p n) := by
    rw [← pow_apply_eq_iterate, hTnpK, pow_apply_eq_iterate]
  rw [hk_eq, Function.iterate_add_apply, hT_iter, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hk]

/-! ### 4. Divisibility and Multiplicativity of the Period Function -/

/-- If `d ∣ m` (`0 < m`), then `P(d, n) ∣ P(m, n)`. -/
theorem prop_div {d m n : ℕ} [NeZero n] (hd : d ∣ m) (hm : 0 < m) :
    period d n ∣ period m n := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  obtain ⟨N, hN, hper⟩ := HasCycleLength.eventually_periodic (hasCycleLength_period (n := n) hm)
  refine period_dvd_of_basic_eventually_periodic hd_pos (period_pos hm) hN fun k hk => ?_
  have h := congr_arg (modMap d m n hd) (hper k hk)
  simpa [modMap_iterate_T, modMap_basicTuple] using h

/-- For coprime positive integers `p, q`, `P(p * q, n) = Nat.lcm (P(p, n)) (P(q, n))`. -/
theorem thm_multiplicity_coprime {p q n : ℕ} [NeZero n] (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    period (p * q) n = Nat.lcm (period p n) (period q n) := by
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  let L := Nat.lcm (period p n) (period q n)
  have hL_pos : 0 < L := Nat.lcm_pos (period_pos hp) (period_pos hq)
  have hlcm_dvd : L ∣ period (p * q) n :=
    Nat.lcm_dvd (prop_div (dvd_mul_right p q) hpq) (prop_div (dvd_mul_left q p) hpq)
  obtain ⟨N₁, hN₁, hper₁⟩ := HasCycleLength.eventually_periodic (hasCycleLength_period (n := n) hp)
  obtain ⟨N₂, hN₂, hper₂⟩ := HasCycleLength.eventually_periodic (hasCycleLength_period (n := n) hq)
  have hL_per :
      ∀ k ≥ max N₁ N₂,
        (T (p * q) n)^[k + L] (basicTuple (p * q) n) =
          (T (p * q) n)^[k] (basicTuple (p * q) n) := by
    intro k hk
    refine eq_of_modMap_eq_of_coprime hp hq hcop ?_ ?_
    · simp only [modMap_iterate_T, modMap_basicTuple]
      rcases Nat.dvd_lcm_left (period p n) (period q n) with ⟨r, hr⟩
      dsimp only [L]
      rw [hr]
      exact iterate_add_mul_eq_of_ge hper₁ r k (le_trans (le_max_left _ _) hk)
    · simp only [modMap_iterate_T, modMap_basicTuple]
      rcases Nat.dvd_lcm_right (period p n) (period q n) with ⟨r, hr⟩
      dsimp only [L]
      rw [hr]
      exact iterate_add_mul_eq_of_ge hper₂ r k (le_trans (le_max_right _ _) hk)
  have hdvd_L : period (p * q) n ∣ L :=
    period_dvd_of_basic_eventually_periodic hpq hL_pos (lt_of_lt_of_le hN₁ (le_max_left _ _))
      hL_per
  exact Nat.dvd_antisymm hdvd_L hlcm_dvd

/-- Multiplicativity of `P(·, n)` over any finite set of pairwise coprime positive moduli. -/
theorem thm_multiplicity {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) [NeZero n]
    (hf_pos : ∀ i ∈ s, 0 < f i)
    (hf_cop : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j))) :
    period (∏ i ∈ s, f i) n = s.lcm (fun i => period (f i) n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_pos_s : ∀ i ∈ s, 0 < f i := fun i hi => hf_pos i (Finset.mem_insert_of_mem hi)
    have hf_cop_s : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)) :=
      hf_cop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have ha_pos : 0 < f a := hf_pos a (Finset.mem_insert_self a s)
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf_pos_s
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hf_cop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    rw [Finset.prod_insert ha, Finset.lcm_insert, lcm_eq_nat_lcm,
      thm_multiplicity_coprime ha_pos hprod_pos hcop, ih hf_pos_s hf_cop_s]

end Papers.arxiv_1905_01765
