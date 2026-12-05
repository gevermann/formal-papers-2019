module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Stepanov's Method for Sumsets Contained in Roots of Unity

This module formalizes Hanson and Petridis's Stepanov-method bound for sumsets in `ZMod p`
contained in the subgroup of `d`-th roots of unity together with `0`.

Let `p` be a prime, let `d` properly divide `p - 1`, and let `A, B ⊆ ZMod p` satisfy
`A + B ⊆ {z : ZMod p | z ^ d = 1} ∪ {0}`. Then
`A.card * B.card ≤ d + (B ∩ -A).card`.
In particular, when `0 ∉ A + B`, we obtain `A.card * B.card ≤ d`.

The proof enumerates `A` (assuming `2 ≤ A.card ≤ B.card` after handling `A.card ≤ 1` and
applying symmetry), solves a Vandermonde linear system to annihilate the top `A.card - 1`
coefficients of an auxiliary polynomial `F(X) = -1 + ∑ c_k (X + a_k) ^ (d + A.card - 1)` of
exact degree `d`, and uses Taylor expansions (equivalently Hasse derivatives) to establish
root multiplicity at least `A.card - 1` on `B ∩ -A` and at least `A.card` on `B \ (-A)`.

## Main declarations

All declarations below reside inside `namespace Papers.arxiv_1905_09134`:

- `ZMod.card_mul_card_le_add_card_inter_neg`:
  for prime `p`, proper divisor `d` of `p - 1`, and `A, B : Finset (ZMod p)` with
  `∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1 ∨ a + b = 0`, we have
  `A.card * B.card ≤ d + (B ∩ -A).card`.
- `ZMod.card_mul_card_le_add_card_inter_neg_of_add_subset`:
  equivalent sumset-inclusion formulation with
  `A + B ⊆ Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0)`.
- `ZMod.card_mul_card_le_of_add_pow_eq_one`:
  specialization when `∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1`, giving `A.card * B.card ≤ d`.
- `ZMod.exists_card_mul_card_eq_add_card_inter_neg_five`:
  equality attainment witness in `ZMod 5` with `d = 2`, `A = {0, 1}`, `B = {0, 4}`.
- `ZMod.exists_card_mul_card_gt_of_eq_sub_one_five`:
  sharpness witness in `ZMod 5` showing that dropping `d < p - 1` (`d = 4`) breaks the bound.

## Source correspondence

Corresponds to Brandon Hanson and Giorgis Petridis,
*Refined Estimates Concerning Sumsets Contained in the Roots of Unity* (arXiv:1905.09134v3),
`main.tex`, Theorem 1.2 (lines 188–191) and Section 2 (`Proof of Theorem 1.2`, lines 239–265):
`ZMod.card_mul_card_le_add_card_inter_neg`,
`ZMod.card_mul_card_le_add_card_inter_neg_of_add_subset`,
`ZMod.card_mul_card_le_of_add_pow_eq_one`.
-/

public section

namespace Papers.arxiv_1905_09134

open scoped Pointwise

namespace ZMod

section Helpers

open Polynomial

private lemma pos_of_dvd_prime_sub_one {p d : ℕ} [Fact p.Prime] (hd_dvd : d ∣ p - 1) :
    0 < d := by
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  rcases hd_dvd with ⟨k, hk⟩
  by_contra h0
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
  rw [hd0, zero_mul] at hk
  omega

private lemma card_inter_neg_comm {p : ℕ} (A B : Finset (ZMod p)) :
    (B ∩ -A).card = (A ∩ -B).card := by
  refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_inter, Finset.mem_neg'] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x _ y _ hxy
    exact neg_inj.mp hxy
  · intro y hy
    rw [Finset.mem_inter, Finset.mem_neg'] at hy
    refine ⟨-y, ?_, neg_neg y⟩
    rw [Finset.mem_inter, Finset.mem_neg']
    exact ⟨hy.2, by simpa using hy.1⟩

private lemma card_filter_pow_eq_one_le {p d : ℕ} [Fact p.Prime] (hd : 0 < d) :
    (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1)).card ≤ d := by
  let f : (ZMod p)[X] := X ^ d - C 1
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hd (1 : ZMod p)
  have hsub : (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1)).val ≤ f.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro z hz
    rw [Finset.mem_val, Finset.mem_filter] at hz
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp [f, hz.2]
  calc (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1)).card
      = Multiset.card (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1)).val := rfl
    _ ≤ Multiset.card f.roots := Multiset.card_le_card hsub
    _ ≤ d := Polynomial.card_roots_X_pow_sub_C hd 1

private lemma card_filter_pow_eq_one_or_zero_le {p d : ℕ} [Fact p.Prime] (hd : 0 < d) :
    (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0)).card ≤ d + 1 := by
  have hsub : Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0) ⊆
      Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1) ∪ {0} := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    rcases hz.2 with h1 | h0
    · exact Or.inl ⟨Finset.mem_univ z, h1⟩
    · exact Or.inr h0
  calc (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0)).card
      ≤ (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1) ∪ {0}).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1)).card + ({0} : Finset (ZMod p)).card :=
        Finset.card_union_le _ _
    _ ≤ d + 1 := by
        simpa using Nat.add_le_add_right (card_filter_pow_eq_one_le (p := p) hd) 1

private lemma card_sdiff_neg_le_of_singleton {p d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (a : ZMod p) (B : Finset (ZMod p))
    (hB : ∀ b ∈ B, (a + b) ^ d = 1 ∨ a + b = 0) :
    (B \ -{a}).card ≤ d := by
  have hle : (B \ -{a}).card ≤ (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1)).card := by
    refine Finset.card_le_card_of_injOn (fun b ↦ a + b) ?_ ?_
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_neg', Finset.mem_singleton] at hb
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hB b hb.1 with h1 | h0
      · exact h1
      · exfalso
        apply hb.2
        exact neg_eq_of_add_eq_zero_right (by rwa [add_comm] at h0)
    · intro b₁ _ b₂ _ h
      exact add_left_cancel h
  exact hle.trans (card_filter_pow_eq_one_le hd)

private lemma exists_vandermonde_weights {p M : ℕ} [Fact p.Prime]
    (a : Fin M → ZMod p) (ha : Function.Injective a) :
    ∃ c : Fin M → ZMod p,
      ∀ l : Fin M, ∑ k : Fin M, c k * (a k) ^ (l : ℕ) = if (l : ℕ) = M - 1 then 1 else 0 := by
  let V : Matrix (Fin M) (Fin M) (ZMod p) := Matrix.vandermonde a
  have hdet : IsUnit V.det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr ha).isUnit
  let e : Fin M → ZMod p := fun l ↦ if (l : ℕ) = M - 1 then 1 else 0
  refine ⟨Matrix.vecMul e V⁻¹, fun l ↦ ?_⟩
  have hmul : Matrix.vecMul (Matrix.vecMul e V⁻¹) V = e := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul V hdet, Matrix.vecMul_one]
  have hl := congr_fun hmul l
  simpa [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply, e] using hl

private lemma sum_weights_add_pow {p M : ℕ} (a c : Fin M → ZMod p)
    (hc : ∀ l : Fin M, ∑ k : Fin M, c k * (a k) ^ (l : ℕ) = if (l : ℕ) = M - 1 then 1 else 0)
    (b : ZMod p) {t : ℕ} (ht : t < M) :
    ∑ k : Fin M, c k * (b + a k) ^ t = if t = M - 1 then 1 else 0 := by
  have hbin : ∀ k : Fin M,
      c k * (b + a k) ^ t =
        ∑ i ∈ Finset.range (t + 1),
          ((t.choose i : ZMod p) * b ^ (t - i)) * (c k * (a k) ^ i) := by
    intro k
    rw [add_comm b (a k), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc ∑ k : Fin M, c k * (b + a k) ^ t
      = ∑ k : Fin M, ∑ i ∈ Finset.range (t + 1),
          ((t.choose i : ZMod p) * b ^ (t - i)) * (c k * (a k) ^ i) :=
        Finset.sum_congr rfl fun k _ ↦ hbin k
    _ = ∑ i ∈ Finset.range (t + 1),
          ((t.choose i : ZMod p) * b ^ (t - i)) * ∑ k : Fin M, c k * (a k) ^ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (t + 1),
          ((t.choose i : ZMod p) * b ^ (t - i)) * (if i = M - 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiM : i < M := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ht
        rw [hc ⟨i, hiM⟩]
    _ = if t = M - 1 then 1 else 0 := by
        by_cases htm : t = M - 1
        · subst htm
          rw [ite_eq_left rfl, Finset.sum_eq_single (M - 1)]
          · simp
          · intro i _ hi
            simp [hi]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem
        · rw [ite_eq_right htm]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hine : i ≠ M - 1 := by omega
          simp [hine]

private lemma choose_ne_zero_zmod {p D d : ℕ} [Fact p.Prime] (hdD : d ≤ D) (hDp : D < p) :
    (D.choose d : ZMod p) ≠ 0 := by
  intro hzero
  have hp_dvd : p ∣ D.choose d := (ZMod.natCast_eq_zero_iff (D.choose d) p).mp hzero
  have hfac : D.choose d ∣ D.factorial := by
    refine ⟨d.factorial * (D - d).factorial, ?_⟩
    have hmul := Nat.choose_mul_factorial_mul_factorial hdD
    linarith
  have hp_dvd_fac : p ∣ D.factorial := dvd_trans hp_dvd hfac
  have hp_le : p ≤ D := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hp_dvd_fac
  omega

private lemma pow_add_one_eq_self_of_pow_eq_one_or_zero {R : Type*} [CommRing R] {d : ℕ}
    {z : R} (hz : z ^ d = 1 ∨ z = 0) : z ^ (d + 1) = z := by
  rcases hz with h1 | h0
  · rw [pow_succ, h1, one_mul]
  · rw [h0, zero_pow (Nat.succ_ne_zero d)]

private lemma le_rootMultiplicity_of_taylor_coeff_eq_zero {R : Type*} [CommRing R]
    {f : R[X]} (hf : f ≠ 0) {b : R} {n : ℕ}
    (h : ∀ j < n, (Polynomial.taylor b f).coeff j = 0) :
    n ≤ f.rootMultiplicity b := by
  rw [Polynomial.rootMultiplicity_eq_rootMultiplicity]
  have hcomp_ne : f.comp (X + C b) ≠ 0 := by
    rw [← Polynomial.taylor_apply]
    exact mt (Polynomial.taylor_eq_zero b f).mp hf
  rw [Polynomial.le_rootMultiplicity_iff hcomp_ne, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
  intro j hj
  simpa [Polynomial.taylor_apply] using h j hj

private lemma coeff_neg_one_add_sum_pow {R : Type*} [CommRing R] {M D m : ℕ} (hm : 0 < m)
    (c r : Fin M → R) :
    ((-C (1 : R) + ∑ k : Fin M, C (c k) * (X + C (r k)) ^ D) : R[X]).coeff m =
      (D.choose m : R) * ∑ k : Fin M, c k * (r k) ^ (D - m) := by
  have hC1 : (C (1 : R)).coeff m = 0 := Polynomial.coeff_C_of_ne_zero hm.ne'
  rw [Polynomial.coeff_add, Polynomial.coeff_neg, hC1, neg_zero, zero_add]
  rw [← Polynomial.lcoeff_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  ring

private lemma sum_weights_add_pow_of_eq_pow {p M D j : ℕ} (a c : Fin M → ZMod p)
    (hc : ∀ l : Fin M, ∑ k : Fin M, c k * (a k) ^ (l : ℕ) = if (l : ℕ) = M - 1 then 1 else 0)
    (b : ZMod p) (hj : 0 < j) (hjM : j < M)
    (hpow : ∀ k : Fin M, (b + a k) ^ (D - j) = (b + a k) ^ (M - 1 - j)) :
    ∑ k : Fin M, c k * (b + a k) ^ (D - j) = 0 := by
  calc ∑ k : Fin M, c k * (b + a k) ^ (D - j)
      = ∑ k : Fin M, c k * (b + a k) ^ (M - 1 - j) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hpow k]
    _ = 0 := by
        have hlt : M - 1 - j < M := by omega
        have hne : M - 1 - j ≠ M - 1 := by omega
        have h := sum_weights_add_pow a c hc b hlt
        simpa [hne] using h

private lemma stepanov_poly_ne_zero_and_natDegree_le {p d M : ℕ} [Fact p.Prime]
    (hd_pos : 0 < d) (hM2 : 2 ≤ M) (hDp : d + M - 1 < p)
    (a c : Fin M → ZMod p)
    (hc : ∀ l : Fin M, ∑ k : Fin M, c k * (a k) ^ (l : ℕ) = if (l : ℕ) = M - 1 then 1 else 0) :
    let F : (ZMod p)[X] := -C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ (d + M - 1)
    F ≠ 0 ∧ F.natDegree ≤ d := by
  set D : ℕ := d + M - 1
  intro F
  have hF_coeff : ∀ m : ℕ, 0 < m →
      F.coeff m = (D.choose m : ZMod p) * ∑ k : Fin M, c k * (a k) ^ (D - m) :=
    fun m hm ↦ coeff_neg_one_add_sum_pow hm c a
  have hF_coeff_d_ne : F.coeff d ≠ 0 := by
    rw [hF_coeff d hd_pos, show D - d = M - 1 by omega]
    have hsum_eq : ∑ k : Fin M, c k * (a k) ^ (M - 1) = 1 := by
      have h := hc ⟨M - 1, by omega⟩
      simpa using h
    rw [hsum_eq, mul_one]
    exact choose_ne_zero_zmod (by omega) hDp
  have hF_ne : F ≠ 0 := by
    intro h0
    apply hF_coeff_d_ne
    rw [h0, Polynomial.coeff_zero]
  have hF_natDeg_le : F.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    by_cases hmD : D < m
    · rw [hF_coeff m (by omega), Nat.choose_eq_zero_of_lt hmD, Nat.cast_zero, zero_mul]
    · have hlt : D - m < M - 1 := by omega
      rw [hF_coeff m (by omega)]
      have hsum_zero : ∑ k : Fin M, c k * (a k) ^ (D - m) = 0 := by
        have h := hc ⟨D - m, by omega⟩
        simpa [hlt.ne] using h
      rw [hsum_zero, mul_zero]
  exact ⟨hF_ne, hF_natDeg_le⟩

private lemma stepanov_poly_taylor_coeff_pos {p M D : ℕ} (a c : Fin M → ZMod p)
    (b : ZMod p) {j : ℕ} (hj : 0 < j) :
    (Polynomial.taylor b
      (-C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ D : (ZMod p)[X])).coeff j =
      (D.choose j : ZMod p) * ∑ k : Fin M, c k * (b + a k) ^ (D - j) := by
  have htaylor :
      Polynomial.taylor b (-C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ D : (ZMod p)[X]) =
        -C 1 + ∑ k : Fin M, C (c k) * (X + C (b + a k)) ^ D := by
    simp only [map_add, map_neg, map_sum, Polynomial.taylor_C, Polynomial.taylor_mul,
      Polynomial.taylor_pow, Polynomial.taylor_X]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [add_assoc, ← map_add]
  rw [htaylor]
  exact coeff_neg_one_add_sum_pow hj c (fun k ↦ b + a k)

private lemma stepanov_poly_eval_eq_zero {p d M : ℕ} (hM2 : 2 ≤ M)
    (a c : Fin M → ZMod p)
    (hc : ∀ l : Fin M, ∑ k : Fin M, c k * (a k) ^ (l : ℕ) = if (l : ℕ) = M - 1 then 1 else 0)
    (b : ZMod p) (hb : ∀ k : Fin M, (b + a k) ^ d = 1 ∨ b + a k = 0) :
    (-C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ (d + M - 1) : (ZMod p)[X]).eval b = 0 := by
  set D : ℕ := d + M - 1
  have hD_split : D = (d + 1) + (M - 2) := by omega
  have hpow : ∀ k : Fin M, (b + a k) ^ D = (b + a k) ^ (M - 1) := by
    intro k
    rw [hD_split, pow_add, pow_add_one_eq_self_of_pow_eq_one_or_zero (hb k), ← pow_succ']
    congr 1
    omega
  have heval :
      (-C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ D : (ZMod p)[X]).eval b =
        -1 + ∑ k : Fin M, c k * (b + a k) ^ D := by
    rw [show ((-C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ D : (ZMod p)[X]).eval b) =
        Polynomial.evalRingHom b (-C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ D) from rfl]
    simp only [map_add, map_neg, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [heval]
  have hsum_one : ∑ k : Fin M, c k * (b + a k) ^ D = 1 := by
    calc ∑ k : Fin M, c k * (b + a k) ^ D
        = ∑ k : Fin M, c k * (b + a k) ^ (M - 1) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hpow k]
      _ = 1 := by
          have h := sum_weights_add_pow a c hc b (t := M - 1) (by omega)
          simpa using h
  rw [hsum_one, neg_add_cancel]

private lemma stepanov_main_case {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1)
    {A B : Finset (ZMod p)} (hA2 : 2 ≤ A.card) (hAB : A.card ≤ B.card)
    (hsum : ∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1 ∨ a + b = 0) :
    A.card * B.card ≤ d + (B ∩ -A).card := by
  have hd_pos : 0 < d := pos_of_dvd_prime_sub_one hd_dvd
  have h2d_le : 2 * d ≤ p - 1 := by
    rcases hd_dvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k ≤ 1 := by omega
      interval_cases k
      · simp at hk; omega
      · simp at hk; omega
    calc 2 * d = d * 2 := Nat.mul_comm 2 d
      _ ≤ d * k := Nat.mul_le_mul_left d hk2
      _ = p - 1 := hk.symm
  set M : ℕ := A.card with hM_def
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hM_le : M ≤ d + 1 := by
    have hmap : A.card ≤ (Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0)).card := by
      refine Finset.card_le_card_of_injOn (fun a ↦ a + b₀) ?_ fun _ _ _ _ h ↦ add_right_cancel h
      intro a ha
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hsum a ha b₀ hb₀⟩
    exact hmap.trans (card_filter_pow_eq_one_or_zero_le hd_pos)
  set D : ℕ := d + M - 1 with hD_def
  have hD_lt_p : D < p := by omega
  let eA : Fin M ≃ A := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let a : Fin M → ZMod p := fun k ↦ (eA k).1
  have ha_mem : ∀ k : Fin M, a k ∈ A := fun k ↦ (eA k).2
  have ha_inj : Function.Injective a := Subtype.val_injective.comp eA.injective
  obtain ⟨c, hc⟩ := exists_vandermonde_weights a ha_inj
  let F : (ZMod p)[X] := -C 1 + ∑ k : Fin M, C (c k) * (X + C (a k)) ^ D
  obtain ⟨hF_ne, hF_natDeg_le⟩ :=
    stepanov_poly_ne_zero_and_natDegree_le hd_pos hA2 hD_lt_p a c hc
  have hF_eval_zero : ∀ b ∈ B, F.eval b = 0 := fun b hb ↦
    stepanov_poly_eval_eq_zero hA2 a c hc b fun k ↦ by
      simpa [add_comm] using hsum (a k) (ha_mem k) b hb
  have hmult_all : ∀ b ∈ B, M - 1 ≤ F.rootMultiplicity b := by
    intro b hb
    refine le_rootMultiplicity_of_taylor_coeff_eq_zero hF_ne fun j hj ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0; rw [Polynomial.taylor_coeff_zero]; exact hF_eval_zero b hb
    · rw [stepanov_poly_taylor_coeff_pos a c b (Nat.pos_of_ne_zero hj0)]
      have hDj_split : D - j = (d + 1) + (M - 2 - j) := by omega
      have hzero := sum_weights_add_pow_of_eq_pow a c hc b (Nat.pos_of_ne_zero hj0) (by omega)
        fun k ↦ by
          have hab : (b + a k) ^ d = 1 ∨ b + a k = 0 := by
            simpa [add_comm] using hsum (a k) (ha_mem k) b hb
          rw [hDj_split, pow_add, pow_add_one_eq_self_of_pow_eq_one_or_zero hab, ← pow_succ']
          congr 1; omega
      rw [hzero, mul_zero]
  have hmult_sdiff : ∀ b ∈ B \ -A, M ≤ F.rootMultiplicity b := by
    intro b hb
    rw [Finset.mem_sdiff, Finset.mem_neg'] at hb
    refine le_rootMultiplicity_of_taylor_coeff_eq_zero hF_ne fun j hj ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0; rw [Polynomial.taylor_coeff_zero]; exact hF_eval_zero b hb.1
    · rw [stepanov_poly_taylor_coeff_pos a c b (Nat.pos_of_ne_zero hj0)]
      have hDj_split : D - j = d + (M - 1 - j) := by omega
      have hzero := sum_weights_add_pow_of_eq_pow a c hc b (Nat.pos_of_ne_zero hj0) hj fun k ↦ by
        have hab_ne : b + a k ≠ 0 := by
          intro h0
          exact hb.2 (neg_eq_of_add_eq_zero_right h0 ▸ ha_mem k)
        have hab_pow : (b + a k) ^ d = 1 := by
          rcases hsum (a k) (ha_mem k) b hb.1 with h1 | h0
          · rwa [add_comm] at h1
          · exact absurd (by rwa [add_comm] at h0) hab_ne
        rw [hDj_split, pow_add, hab_pow, one_mul]
      rw [hzero, mul_zero]
  have hB_sub_roots : B ⊆ F.roots.toFinset := fun b hb ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF_ne, Polynomial.IsRoot.def]
    exact hF_eval_zero b hb
  have hsum_roots_le : ∑ b ∈ B, F.rootMultiplicity b ≤ d := by
    calc ∑ b ∈ B, F.rootMultiplicity b
        = ∑ b ∈ B, F.roots.count b :=
          Finset.sum_congr rfl fun _ _ ↦ (Polynomial.count_roots F).symm
      _ ≤ ∑ b ∈ F.roots.toFinset, F.roots.count b :=
          Finset.sum_le_sum_of_subset hB_sub_roots
      _ = Multiset.card F.roots := Multiset.toFinset_sum_count_eq F.roots
      _ ≤ F.natDegree := Polynomial.card_roots' F
      _ ≤ d := hF_natDeg_le
  have hB_union : (B ∩ -A) ∪ (B \ -A) = B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB_disj : Disjoint (B ∩ -A) (B \ -A) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hlower :
      (M - 1) * (B ∩ -A).card + M * (B \ -A).card ≤ ∑ b ∈ B, F.rootMultiplicity b := by
    rw [show ∑ b ∈ B, F.rootMultiplicity b =
        ∑ b ∈ B ∩ -A, F.rootMultiplicity b + ∑ b ∈ B \ -A, F.rootMultiplicity b by
      rw [← Finset.sum_union hB_disj, hB_union]]
    refine Nat.add_le_add ?_ ?_
    · calc (M - 1) * (B ∩ -A).card
          = ∑ _b ∈ B ∩ -A, (M - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ B ∩ -A, F.rootMultiplicity b :=
            Finset.sum_le_sum fun b hb ↦ hmult_all b (Finset.mem_inter.mp hb).1
    · calc M * (B \ -A).card
          = ∑ _b ∈ B \ -A, M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ B \ -A, F.rootMultiplicity b :=
            Finset.sum_le_sum fun b hb ↦ hmult_sdiff b hb
  have hcard_split : (B \ -A).card + (B ∩ -A).card = B.card :=
    Finset.card_sdiff_add_card_inter B (-A)
  have hbound : (M - 1) * (B ∩ -A).card + M * (B \ -A).card ≤ d :=
    hlower.trans hsum_roots_le
  have hrewrite :
      M * B.card = (M - 1) * (B ∩ -A).card + M * (B \ -A).card + (B ∩ -A).card := by
    have h1 : M * (B ∩ -A).card = (M - 1) * (B ∩ -A).card + (B ∩ -A).card := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega]
      ring
    calc M * B.card
        = M * ((B \ -A).card + (B ∩ -A).card) := by rw [hcard_split]
      _ = M * (B \ -A).card + M * (B ∩ -A).card := Nat.mul_add _ _ _
      _ = (M - 1) * (B ∩ -A).card + M * (B \ -A).card + (B ∩ -A).card := by omega
  omega

end Helpers

section MainTheorems

/-- Let `p` be a prime and let `d` properly divide `p - 1`. If `A, B ⊆ ZMod p` satisfy
`(a + b) ^ d = 1 ∨ a + b = 0` for all `a ∈ A` and `b ∈ B`, then
`A.card * B.card ≤ d + (B ∩ -A).card`. -/
theorem card_mul_card_le_add_card_inter_neg {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1)
    {A B : Finset (ZMod p)}
    (hsum : ∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1 ∨ a + b = 0) :
    A.card * B.card ≤ d + (B ∩ -A).card := by
  have hd_pos : 0 < d := pos_of_dvd_prime_sub_one hd_dvd
  by_cases hA0 : A.card = 0
  · simp [hA0]
  by_cases hB0 : B.card = 0
  · simp [hB0]
  by_cases hA1 : A.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
    have hsdiff : (B \ -{a}).card ≤ d :=
      card_sdiff_neg_le_of_singleton hd_pos a B fun b hb ↦ hsum a (Finset.mem_singleton_self a) b hb
    have hsplit : (B \ -{a}).card + (B ∩ -{a}).card = B.card :=
      Finset.card_sdiff_add_card_inter B (-{a})
    simp only [Finset.card_singleton, one_mul]
    omega
  by_cases hB1 : B.card = 1
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
    have hsdiff : (A \ -{b}).card ≤ d :=
      card_sdiff_neg_le_of_singleton hd_pos b A fun a ha ↦ by
        simpa [add_comm] using hsum a ha b (Finset.mem_singleton_self b)
    have hsplit : (A \ -{b}).card + (A ∩ -{b}).card = A.card :=
      Finset.card_sdiff_add_card_inter A (-{b})
    have hcomm : ({b} ∩ -A).card = (A ∩ -{b}).card := card_inter_neg_comm A {b}
    simp only [Finset.card_singleton, mul_one]
    omega
  have hA2 : 2 ≤ A.card := by omega
  have hB2 : 2 ≤ B.card := by omega
  rcases le_total A.card B.card with hAB | hBA
  · exact stepanov_main_case hd_dvd hd_lt hA2 hAB hsum
  · have hsum' : ∀ b ∈ B, ∀ a ∈ A, (b + a) ^ d = 1 ∨ b + a = 0 := by
      intro b hb a ha
      simpa [add_comm] using hsum a ha b hb
    have hres := stepanov_main_case hd_dvd hd_lt hB2 hBA hsum'
    rw [mul_comm, card_inter_neg_comm A B]
    exact hres

/-- Sumset-inclusion form of `ZMod.card_mul_card_le_add_card_inter_neg`: if `p` is prime, `d`
properly divides `p - 1`, and `A + B ⊆ Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0)`,
then `A.card * B.card ≤ d + (B ∩ -A).card`. -/
theorem card_mul_card_le_add_card_inter_neg_of_add_subset {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1)
    {A B : Finset (ZMod p)}
    (hsub : A + B ⊆ Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0)) :
    A.card * B.card ≤ d + (B ∩ -A).card := by
  refine card_mul_card_le_add_card_inter_neg hd_dvd hd_lt fun a ha b hb ↦ ?_
  have hmem : a + b ∈ Finset.univ.filter (fun z : ZMod p ↦ z ^ d = 1 ∨ z = 0) :=
    hsub (Finset.add_mem_add ha hb)
  exact (Finset.mem_filter.mp hmem).2

/-- Zero-free specialization: if `p` is prime, `d` properly divides `p - 1`, and every sum `a + b`
for `a ∈ A`, `b ∈ B` satisfies `(a + b) ^ d = 1`, then `A.card * B.card ≤ d`. -/
theorem card_mul_card_le_of_add_pow_eq_one {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1)
    {A B : Finset (ZMod p)}
    (hsum : ∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1) :
    A.card * B.card ≤ d := by
  have hd_pos : 0 < d := pos_of_dvd_prime_sub_one hd_dvd
  have hinter : B ∩ -A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    rw [Finset.mem_inter, Finset.mem_neg'] at hb
    have hpow := hsum (-b) hb.2 b hb.1
    rw [neg_add_cancel, zero_pow hd_pos.ne'] at hpow
    exact zero_ne_one hpow
  have hle := card_mul_card_le_add_card_inter_neg hd_dvd hd_lt
    (fun a ha b hb ↦ Or.inl (hsum a ha b hb))
  simpa [hinter] using hle

/-- Equality attainment witness in `ZMod 5` with `d = 2`: taking `A = {0, 1}` and `B = {0, 4}`,
every sum `a + b` satisfies `(a + b) ^ 2 = 1 ∨ a + b = 0` and
`A.card * B.card = 4 = 2 + (B ∩ -A).card`. -/
theorem exists_card_mul_card_eq_add_card_inter_neg_five :
    ∃ A B : Finset (ZMod 5),
      (∀ a ∈ A, ∀ b ∈ B, (a + b) ^ 2 = 1 ∨ a + b = 0) ∧
        A.card * B.card = 2 + (B ∩ -A).card := by
  refine ⟨{0, 1}, {0, 4}, ?_, ?_⟩
  · decide
  · decide

/-- Sharpness witness in `ZMod 5` showing that proper divisibility `d < p - 1` is necessary:
for `d = 4 = 5 - 1`, `A = {0, 1, 2}`, and `B = {0, 1, 2}`, every sum satisfies
`(a + b) ^ 4 = 1 ∨ a + b = 0`, while `A.card * B.card = 9 > 5 = 4 + (B ∩ -A).card`. -/
theorem exists_card_mul_card_gt_of_eq_sub_one_five :
    ∃ A B : Finset (ZMod 5),
      (∀ a ∈ A, ∀ b ∈ B, (a + b) ^ 4 = 1 ∨ a + b = 0) ∧
        4 + (B ∩ -A).card < A.card * B.card := by
  refine ⟨{0, 1, 2}, {0, 1, 2}, ?_, ?_⟩
  · decide
  · decide

end MainTheorems

end ZMod

end Papers.arxiv_1905_09134
