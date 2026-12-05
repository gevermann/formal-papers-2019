module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Toniann Pitassi, and Adi
   Shraibman, "On the Communication Complexity of High-Dimensional Permutations",
   lipics-itcs-2019-54, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_itcs_2019_54.Basic

import Mathlib.Tactic.FinCases

/-!
# Characterization of `α_k(f_{k,T}^{ℤ₂ⁿ})` via Forbidden Coordinate Patterns

This module formalizes Section 3.2 of Linial, Pitassi, and Shraibman (ITCS 2019), including
Theorem 19, its inequalities relating `α_3(f_3^{ℤ₂ⁿ})` to the density Hales-Jewett number
`HJ(n, 4)` and the `ℤ₄ⁿ` cap-set number, and its extension to arbitrary `k ≥ 3`.

## Main definitions

* `Papers.lipics_itcs_2019_54.IsPatternFree`: `X`-freeness of a subset `W ⊆ (Fin n → α)` for
  a `k`-ary forbidden pattern `X ⊆ (Fin k → α)`.
* `Papers.lipics_itcs_2019_54.maxPatternFree`: maximum cardinality of an `X`-free subset of
  `Fin n → α`.
* `Papers.lipics_itcs_2019_54.linialX3`: the 8-element set `X ⊂ (Fin 3 → ZMod 4)` of
  Theorem 19.
* `Papers.lipics_itcs_2019_54.halesJewettPattern`, `Papers.lipics_itcs_2019_54.capSetZ4`:
  the density Hales-Jewett pattern `Y_s` and the `ℤ₄` arithmetic-triple pattern `Z`.
* `Papers.lipics_itcs_2019_54.linialXk`: the general `k`-ary pattern
  `X_k ⊂ (Fin (m + 1) → Fin (2 ^ m))` for `k = m + 1`.

## Main results

* `Papers.lipics_itcs_2019_54.alpha_groupSumFunc_indep_target`: `α_k(f_{k,T}^G)` is independent
  of the target `T ∈ G`.
* `Papers.lipics_itcs_2019_54.theorem19`: `α_3(f_{3,T}^{ℤ₂ⁿ})` equals the maximum size of a
  `linialX3`-free subset of `Fin n → ZMod 4`.
* `Papers.lipics_itcs_2019_54.theorem19_le_halesJewett`: `α_3(f_{3,T}^{ℤ₂ⁿ}) ≤ HJ(n, 4)`.
* `Papers.lipics_itcs_2019_54.capSetZ4_le_theorem19`: the max `ℤ₄ⁿ` cap-set size is at most
  `α_3(f_{3,T}^{ℤ₂ⁿ})`.
* `Papers.lipics_itcs_2019_54.theorem19_general_k`: general `k = m + 1` characterization of
  `α_k(f_{k,T}^{ℤ₂ⁿ})` as `maxPatternFree (linialXk m) n`, showing that `linialXk m` contains
  all diagonals and `(0, 1, 2, 4, …, 2^(m-1))`.
-/

public section

namespace Papers.lipics_itcs_2019_54

open Cslib.Communication

/-! ### Target-independence of `α` and `χ` for `f_{k,T}^G` -/

/-- Shifting the last coordinate by `T₁ - T₂` yields a bijection preserving cylinder intersections
between `(f_{k, T₁}^G)⁻¹(true)` and `(f_{k, T₂}^G)⁻¹(true)`. -/
theorem alpha_groupSumFunc_indep_target {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (T₁ T₂ : G) :
    alpha (groupSumFunc k T₁) = alpha (groupSumFunc k T₂) := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let shift (d : G) (x : Fin k → G) : Fin k → G := Function.update x i₀ (x i₀ + d)
  have hshift_inv (d : G) (x : Fin k → G) : shift (-d) (shift d x) = x := by
    funext j
    by_cases h : j = i₀
    · subst h; simp [shift]
    · simp [shift, h]
  have hshift_inj (d : G) : Function.Injective (shift d) :=
    Function.LeftInverse.injective (hshift_inv d)
  have hshift_cyl (d : G) {S : Set (Fin k → G)} (hS : NOF.IsCylinderIntersection S) :
      NOF.IsCylinderIntersection (shift d '' S) := by
    rcases hS with ⟨D, hD, rfl⟩
    refine ⟨fun i => shift d '' D i, fun i x a => ?_, ?_⟩
    · constructor
      · rintro ⟨y, hy, hyx⟩
        refine ⟨Function.update y i (if i = i₀ then x i₀ - d else x i),
          (hD i y _).mpr hy, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj
          by_cases hi : j = i₀
          · subst hi; simp [shift]
          · simp [shift, hi]
        · have hc := congrFun hyx j
          rw [Function.update_of_ne hj] at hc
          by_cases hj0 : j = i₀
          · subst hj0; simpa [shift, hj] using hc
          · simpa [shift, hj, hj0] using hc
      · rintro ⟨y, hy, hyx⟩
        refine ⟨Function.update y i (if i = i₀ then a - d else a), (hD i y _).mpr hy, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj
          by_cases hi : j = i₀
          · subst hi; simp [shift]
          · simp [shift, hi]
        · have hc := congrFun hyx j
          by_cases hj0 : j = i₀
          · subst hj0; simpa [shift, hj] using hc
          · simpa [shift, hj, hj0] using hc
    · ext x
      simp only [Set.mem_image, Set.mem_iInter]
      constructor
      · rintro ⟨y, hy, rfl⟩ i
        exact ⟨y, hy i, rfl⟩
      · intro hx
        refine ⟨shift (-d) x, fun i => ?_, ?_⟩
        · obtain ⟨y, hy, hyx⟩ := hx i
          have : y = shift (-d) x := by
            have := congrArg (shift (-d)) hyx
            rwa [hshift_inv] at this
          rwa [← this]
        · simpa [neg_neg] using hshift_inv (-d) x
  have hle : ∀ S₁ S₂ : G, alpha (groupSumFunc k S₁) ≤ alpha (groupSumFunc k S₂) := by
    intro S₁ S₂
    have : Nonempty (Fin k) := ⟨i₀⟩
    obtain ⟨C, ⟨hCyl, hSub⟩, hcard⟩ := exists_card_eq_alpha (groupSumFunc k S₁)
    rw [← hcard]
    let d := S₂ - S₁
    let C' : Finset (Fin k → G) := C.image (shift d)
    have hcard' : C'.card = C.card := Finset.card_image_of_injective C (hshift_inj d)
    rw [← hcard']
    refine card_le_alpha ⟨?_, ?_⟩
    · rw [Finset.coe_image]
      exact hshift_cyl d hCyl
    · intro x hx
      rw [Finset.coe_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hfy : groupSumFunc k S₁ y = true := hSub hy
      change groupSumFunc k S₂ (shift d y) = true
      rw [groupSumFunc_eq_true_iff] at hfy ⊢
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hfy ⊢
      have herase : ∑ j ∈ Finset.univ.erase i₀, shift d y j =
          ∑ j ∈ Finset.univ.erase i₀, y j :=
        Finset.sum_congr rfl fun j hj => by simp [shift, (Finset.mem_erase.mp hj).1]
      rw [herase]
      simp only [shift, Function.update_self, d]
      have hre : y i₀ + (S₂ - S₁) + ∑ j ∈ Finset.univ.erase i₀, y j =
          (y i₀ + ∑ j ∈ Finset.univ.erase i₀, y j) + (S₂ - S₁) := by abel
      rw [hre, hfy, add_sub_cancel]
  exact le_antisymm (hle T₁ T₂) (hle T₂ T₁)

/-! ### General `X`-free Sets -/

/-- A subset `W ⊆ (Fin n → α)` is `X`-free (for `X ⊆ (Fin k → α)`) if for every tuple of `k`
pairwise distinct elements `w : Fin k → (Fin n → α)` in `W`, there is some coordinate `i : Fin n`
at which `(fun j => w j i) ∉ X`. -/
@[expose] def IsPatternFree {k n : ℕ} {α : Type*} (X : Set (Fin k → α))
    (W : Set (Fin n → α)) : Prop :=
  ∀ w : Fin k → (Fin n → α), (∀ j, w j ∈ W) → Function.Injective w →
    ∃ i : Fin n, (fun j => w j i) ∉ X

lemma IsPatternFree.mono_pattern {k n : ℕ} {α : Type*} {X Y : Set (Fin k → α)} (hXY : X ⊆ Y)
    {W : Set (Fin n → α)} (hW : IsPatternFree Y W) :
    IsPatternFree X W := by
  intro w hw hinj
  obtain ⟨i, hi⟩ := hW w hw hinj
  exact ⟨i, fun h => hi (hXY h)⟩

/-- Maximum cardinality of an `X`-free subset of `Fin n → α`. -/
noncomputable def maxPatternFree {k : ℕ} {α : Type*}
    (X : Set (Fin k → α)) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ W : Finset (Fin n → α), IsPatternFree X (W : Set (Fin n → α)) ∧ W.card = m}

lemma maxPatternFree_bddAbove {k : ℕ} {α : Type*} [Finite α] (X : Set (Fin k → α)) (n : ℕ) :
    BddAbove {m : ℕ | ∃ W : Finset (Fin n → α),
      IsPatternFree X (W : Set (Fin n → α)) ∧ W.card = m} := by
  let _ : Fintype α := Fintype.ofFinite α
  refine ⟨Fintype.card (Fin n → α), ?_⟩
  rintro m ⟨W, -, rfl⟩
  exact W.card_le_univ

lemma card_le_maxPatternFree {k : ℕ} {α : Type*} [Finite α] {X : Set (Fin k → α)} {n : ℕ}
    {W : Finset (Fin n → α)} (hW : IsPatternFree X (W : Set (Fin n → α))) :
    W.card ≤ maxPatternFree X n :=
  le_csSup (maxPatternFree_bddAbove X n) ⟨W, hW, rfl⟩

lemma exists_card_eq_maxPatternFree {k : ℕ} {α : Type*} [Finite α]
    (X : Set (Fin k → α)) (n : ℕ) (hk : 1 ≤ k) :
    ∃ W : Finset (Fin n → α),
      IsPatternFree X (W : Set (Fin n → α)) ∧ W.card = maxPatternFree X n := by
  have hne : {m : ℕ | ∃ W : Finset (Fin n → α),
      IsPatternFree X (W : Set (Fin n → α)) ∧ W.card = m}.Nonempty := by
    refine ⟨0, ∅, fun w hw _ => ?_, rfl⟩
    exact absurd (hw ⟨0, hk⟩) (by simp)
  exact Nat.sSup_mem hne (maxPatternFree_bddAbove X n)

lemma maxPatternFree_anti {k : ℕ} {α : Type*} [Finite α] {X Y : Set (Fin k → α)}
    (hXY : X ⊆ Y) (n : ℕ) (hk : 1 ≤ k) :
    maxPatternFree Y n ≤ maxPatternFree X n := by
  obtain ⟨W, hW, hcard⟩ := exists_card_eq_maxPatternFree Y n hk
  rw [← hcard]
  exact card_le_maxPatternFree (hW.mono_pattern hXY)

/-! ### Theorem 19: Characterization of `α_3(f_{3,T}^{ℤ₂ⁿ})` -/

/-- The 8-element pattern `X ⊂ (Fin 3 → ZMod 4)` from Theorem 19:
`{(0,0,0), (1,1,1), (2,2,2), (3,3,3), (0,1,2), (1,0,3), (2,3,0), (3,2,1)}`. -/
@[expose] def linialX3 : Set (Fin 3 → ZMod 4) :=
  { ![0, 0, 0], ![1, 1, 1], ![2, 2, 2], ![3, 3, 3],
    ![0, 1, 2], ![1, 0, 3], ![2, 3, 0], ![3, 2, 1] }

/-- Coordinate characterization of membership in the 8-element pattern `linialX3`. -/
lemma mem_linialX3_iff (t : Fin 3 → ZMod 4) :
    t ∈ linialX3 ↔
      (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0) ∨ (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 1) ∨
      (t 0 = 2 ∧ t 1 = 2 ∧ t 2 = 2) ∨ (t 0 = 3 ∧ t 1 = 3 ∧ t 2 = 3) ∨
      (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 2) ∨ (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 3) ∨
      (t 0 = 2 ∧ t 1 = 3 ∧ t 2 = 0) ∨ (t 0 = 3 ∧ t 1 = 2 ∧ t 2 = 1) := by
  have heq : ∀ a b c : ZMod 4, t = ![a, b, c] ↔ t 0 = a ∧ t 1 = b ∧ t 2 = c := fun a b c => by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩; funext j; fin_cases j <;> assumption
  simp only [linialX3, Set.mem_insert_iff, Set.mem_singleton_iff, heq]

/-- Coordinatewise bijection `ψ₁ : ZMod 2 × ZMod 2 ≃ ZMod 4` from the proof of Theorem 19:
`(0,0) ↦ 0, (0,1) ↦ 1, (1,0) ↦ 2, (1,1) ↦ 3`. -/
@[expose] def psi1 : ZMod 2 × ZMod 2 ≃ ZMod 4 where
  toFun p := (2 * p.1.val + p.2.val : ℕ)
  invFun a := ((a.val / 2 : ℕ), (a.val % 2 : ℕ))
  left_inv := by
    rintro ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> rfl
  right_inv := by
    intro a
    fin_cases a <;> rfl

private lemma eq_vec3_iff {α : Type*} (f : Fin 3 → α) (a b c : α) :
    f = ![a, b, c] ↔ f 0 = a ∧ f 1 = b ∧ f 2 = c := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext j; fin_cases j <;> assumption

private lemma psi1_triple_mem_linialX3_iff (p : Fin 3 → ZMod 2 × ZMod 2) :
    (fun j => psi1 (p j)) ∈ linialX3 ↔
      ∃ d : ZMod 2, p 1 = (p 0 |>.1, (p 0).2 + d) ∧ p 2 = ((p 0).1 + d, (p 0).2) := by
  constructor
  · intro h
    simp only [linialX3, Set.mem_insert_iff, Set.mem_singleton_iff, eq_vec3_iff] at h
    have h00 : psi1 (0, 0) = 0 := rfl
    have h01 : psi1 (0, 1) = 1 := rfl
    have h10 : psi1 (1, 0) = 2 := rfl
    have h11 : psi1 (1, 1) = 3 := rfl
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have hp0 : p 0 = (0, 0) := psi1.injective (h0.trans h00.symm)
      have hp1 : p 1 = (0, 0) := psi1.injective (h1.trans h00.symm)
      have hp2 : p 2 = (0, 0) := psi1.injective (h2.trans h00.symm)
      exact ⟨0, by simp [hp0, hp1], by simp [hp0, hp2]⟩
    · have hp0 : p 0 = (0, 1) := psi1.injective (h0.trans h01.symm)
      have hp1 : p 1 = (0, 1) := psi1.injective (h1.trans h01.symm)
      have hp2 : p 2 = (0, 1) := psi1.injective (h2.trans h01.symm)
      exact ⟨0, by simp [hp0, hp1], by simp [hp0, hp2]⟩
    · have hp0 : p 0 = (1, 0) := psi1.injective (h0.trans h10.symm)
      have hp1 : p 1 = (1, 0) := psi1.injective (h1.trans h10.symm)
      have hp2 : p 2 = (1, 0) := psi1.injective (h2.trans h10.symm)
      exact ⟨0, by simp [hp0, hp1], by simp [hp0, hp2]⟩
    · have hp0 : p 0 = (1, 1) := psi1.injective (h0.trans h11.symm)
      have hp1 : p 1 = (1, 1) := psi1.injective (h1.trans h11.symm)
      have hp2 : p 2 = (1, 1) := psi1.injective (h2.trans h11.symm)
      exact ⟨0, by simp [hp0, hp1], by simp [hp0, hp2]⟩
    · have hp0 : p 0 = (0, 0) := psi1.injective (h0.trans h00.symm)
      have hp1 : p 1 = (0, 1) := psi1.injective (h1.trans h01.symm)
      have hp2 : p 2 = (1, 0) := psi1.injective (h2.trans h10.symm)
      exact ⟨1, by simp [hp0, hp1], by simp [hp0, hp2]⟩
    · have hp0 : p 0 = (0, 1) := psi1.injective (h0.trans h01.symm)
      have hp1 : p 1 = (0, 0) := psi1.injective (h1.trans h00.symm)
      have hp2 : p 2 = (1, 1) := psi1.injective (h2.trans h11.symm)
      exact ⟨1, by rw [hp0, hp1]; decide, by rw [hp0, hp2]; decide⟩
    · have hp0 : p 0 = (1, 0) := psi1.injective (h0.trans h10.symm)
      have hp1 : p 1 = (1, 1) := psi1.injective (h1.trans h11.symm)
      have hp2 : p 2 = (0, 0) := psi1.injective (h2.trans h00.symm)
      exact ⟨1, by rw [hp0, hp1]; decide, by rw [hp0, hp2]; decide⟩
    · have hp0 : p 0 = (1, 1) := psi1.injective (h0.trans h11.symm)
      have hp1 : p 1 = (1, 0) := psi1.injective (h1.trans h10.symm)
      have hp2 : p 2 = (0, 1) := psi1.injective (h2.trans h01.symm)
      exact ⟨1, by rw [hp0, hp1]; decide, by rw [hp0, hp2]; decide⟩
  · rintro ⟨d, h1, h2⟩
    rcases h0 : p 0 with ⟨x0, y0⟩
    rw [h0] at h1 h2
    simp only [linialX3, Set.mem_insert_iff, Set.mem_singleton_iff, eq_vec3_iff, h0, h1, h2]
    fin_cases x0 <;> fin_cases y0 <;> fin_cases d <;> decide

/-- Bijection between `(f_{3, 0}^{ℤ₂ⁿ})⁻¹(true)` and `Fin n → ZMod 4` via `ψ₁` on the first two
coordinates. -/
@[expose] def z2TripleToZ4 (n : ℕ) (x : Fin 3 → (Fin n → ZMod 2)) : Fin n → ZMod 4 :=
  fun i => psi1 (x 0 i, x 1 i)

/-- Inverse lifting a vector `w : Fin n → ZMod 4` to a `1`-input of `f_{3, 0}^{ℤ₂ⁿ}`. -/
@[expose] def z4ToZ2Triple (n : ℕ) (w : Fin n → ZMod 4) : Fin 3 → (Fin n → ZMod 2) :=
  ![fun i => (psi1.symm (w i)).1,
    fun i => (psi1.symm (w i)).2,
    fun i => (psi1.symm (w i)).1 + (psi1.symm (w i)).2]

private lemma z4ToZ2Triple_eval (n : ℕ) (w : Fin n → ZMod 4) :
    groupSumFunc 3 (0 : Fin n → ZMod 2) (z4ToZ2Triple n w) = true := by
  rw [groupSumFunc_eq_true_iff]
  funext i
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply, z4ToZ2Triple,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  generalize (psi1.symm (w i)).1 = a
  generalize (psi1.symm (w i)).2 = b
  fin_cases a <;> fin_cases b <;> rfl

private lemma z2TripleToZ4_z4ToZ2Triple (n : ℕ) (w : Fin n → ZMod 4) :
    z2TripleToZ4 n (z4ToZ2Triple n w) = w := by
  funext i
  simp [z2TripleToZ4, z4ToZ2Triple]

private lemma z4ToZ2Triple_z2TripleToZ4 {n : ℕ} {x : Fin 3 → (Fin n → ZMod 2)}
    (hx : groupSumFunc 3 (0 : Fin n → ZMod 2) x = true) :
    z4ToZ2Triple n (z2TripleToZ4 n x) = x := by
  rw [groupSumFunc_eq_true_iff] at hx
  funext j i
  have hsum : x 0 i + x 1 i + x 2 i = 0 := by
    have := congrFun hx i
    simpa [Fin.sum_univ_three] using this
  have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
  fin_cases j
  · simp [z4ToZ2Triple, z2TripleToZ4]
  · simp [z4ToZ2Triple, z2TripleToZ4]
  · simp only [z4ToZ2Triple, z2TripleToZ4, Equiv.symm_apply_apply]
    change x 0 i + x 1 i = x 2 i
    calc x 0 i + x 1 i = (x 0 i + x 1 i) + (x 2 i + x 2 i) := by rw [hz2, add_zero]
      _ = (x 0 i + x 1 i + x 2 i) + x 2 i := by abel
      _ = x 2 i := by rw [hsum, zero_add]

/-- Theorem 19: For every `n : ℕ` and target `T : Fin n → ZMod 2`,
`α_3(f_{3,T}^{ℤ₂ⁿ})` equals the largest cardinality of an `X`-free subset of `ℤ₄ⁿ`, where
`X = {(0,0,0), (1,1,1), (2,2,2), (3,3,3), (0,1,2), (1,0,3), (2,3,0), (3,2,1)}`. -/
theorem theorem19 (n : ℕ) (T : Fin n → ZMod 2) :
    alpha (groupSumFunc 3 T) = maxPatternFree linialX3 n := by
  classical
  rw [alpha_groupSumFunc_indep_target (by decide : 1 ≤ 3) T 0]
  have hperm := isPermutation_groupSumFunc (G := Fin n → ZMod 2) 3 0
  have hstar_iff : ∀ W : Set (Fin n → ZMod 4),
      IsStarFree (z4ToZ2Triple n '' W) ↔ IsPatternFree linialX3 W := by
    intro W
    constructor
    · intro hfree w hw hinj
      by_contra hall
      push Not at hall
      have hd_ex : ∀ i : Fin n, ∃ d : ZMod 2,
          psi1.symm (w 1 i) = ((psi1.symm (w 0 i)).1, (psi1.symm (w 0 i)).2 + d) ∧
          psi1.symm (w 2 i) = ((psi1.symm (w 0 i)).1 + d, (psi1.symm (w 0 i)).2) := by
        intro i
        have hi := hall i
        have h' : (fun j => psi1 (psi1.symm (w j i))) ∈ linialX3 := by simpa using hi
        exact (psi1_triple_mem_linialX3_iff (fun j => psi1.symm (w j i))).mp h'
      choose d hd1 hd2 using hd_ex
      have hd_ne : d ≠ 0 := by
        intro hd0
        have h01 : w 0 = w 1 := by
          funext i
          have h1 := hd1 i
          rw [hd0] at h1
          simp only [Pi.zero_apply, add_zero, Prod.mk.eta] at h1
          exact (psi1.symm.injective h1).symm
        exact absurd (hinj h01) (by decide)
      let x0 : Fin n → ZMod 2 := fun i => (psi1.symm (w 0 i)).1
      let y0 : Fin n → ZMod 2 := fun i => (psi1.symm (w 0 i)).2
      let center : Fin 3 → (Fin n → ZMod 2) := ![x0, y0, x0 + y0 + d]
      let offset : Fin 3 → (Fin n → ZMod 2) := ![x0 + d, y0 + d, x0 + y0]
      apply hfree
      refine ⟨center, offset, ?_, ?_⟩
      · intro j
        fin_cases j
        · intro heq; apply hd_ne
          funext i
          have := congrFun heq i
          simp only [center, offset] at this
          exact add_left_cancel (a := x0 i) (by simpa using this.symm)
        · intro heq; apply hd_ne
          funext i
          have := congrFun heq i
          simp only [center, offset] at this
          exact add_left_cancel (a := y0 i) (by simpa using this.symm)
        · intro heq; apply hd_ne
          funext i
          have := congrFun heq i
          simp only [center, offset] at this
          exact add_left_cancel (a := x0 i + y0 i) (by simpa using this)
      · intro j
        fin_cases j
        · refine ⟨w 2, hw 2, ?_⟩
          funext r i
          have h2 := hd2 i
          fin_cases r
          · simp [z4ToZ2Triple, center, offset, x0, h2]
          · simp [z4ToZ2Triple, center, offset, y0, h2]
          · simp [z4ToZ2Triple, center, offset, x0, y0, h2]
            abel
        · refine ⟨w 1, hw 1, ?_⟩
          funext r i
          have h1 := hd1 i
          fin_cases r
          · simp [z4ToZ2Triple, center, offset, x0, h1]
          · simp [z4ToZ2Triple, center, offset, y0, h1]
          · simp [z4ToZ2Triple, center, offset, x0, y0, h1]
            abel
        · refine ⟨w 0, hw 0, ?_⟩
          funext r i
          fin_cases r <;> simp [z4ToZ2Triple, center, offset, x0, y0]
    · intro hpat ⟨center, offset, hne, hmem⟩
      choose w hw hweq using hmem
      have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
      let d : Fin n → ZMod 2 := center 0 + center 1 + center 2
      have hcoord : ∀ j : Fin 3, offset j = center j + d := by
        intro j
        have hev := z4ToZ2Triple_eval n (w j)
        rw [hweq j, groupSumFunc_eq_true_iff] at hev
        funext i
        have hi := congrFun hev i
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply] at hi
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue] at hi
          have hadd : offset 0 i + (center 1 i + center 2 i) = 0 := by
            simpa [add_assoc] using hi
          have heq : offset 0 i = center 1 i + center 2 i := by
            calc offset 0 i
                = offset 0 i + ((center 1 i + center 2 i) + (center 1 i + center 2 i)) :=
                  by rw [hz2, add_zero]
              _ = (offset 0 i + (center 1 i + center 2 i)) + (center 1 i + center 2 i) := by abel
              _ = center 1 i + center 2 i := by rw [hadd, zero_add]
          simp only [d, Pi.add_apply]
          calc offset 0 i = (center 0 i + center 0 i) + (center 1 i + center 2 i) := by
                rw [hz2, zero_add, heq]
            _ = center 0 i + (center 0 i + center 1 i + center 2 i) := by abel
        · simp only [Fin.mk_one, Fin.isValue] at hi
          have hadd : offset 1 i + (center 0 i + center 2 i) = 0 := by
            calc offset 1 i + (center 0 i + center 2 i)
                = center 0 i + offset 1 i + center 2 i := by abel
              _ = 0 := hi
          have heq : offset 1 i = center 0 i + center 2 i := by
            calc offset 1 i
                = offset 1 i + ((center 0 i + center 2 i) + (center 0 i + center 2 i)) :=
                  by rw [hz2, add_zero]
              _ = (offset 1 i + (center 0 i + center 2 i)) + (center 0 i + center 2 i) := by abel
              _ = center 0 i + center 2 i := by rw [hadd, zero_add]
          simp only [d, Pi.add_apply]
          calc offset 1 i = (center 1 i + center 1 i) + (center 0 i + center 2 i) := by
                rw [hz2, zero_add, heq]
            _ = center 1 i + (center 0 i + center 1 i + center 2 i) := by abel
        · simp only [Fin.reduceFinMk, Fin.isValue] at hi
          have hadd : offset 2 i + (center 0 i + center 1 i) = 0 := by
            calc offset 2 i + (center 0 i + center 1 i)
                = center 0 i + center 1 i + offset 2 i := by abel
              _ = 0 := hi
          have heq : offset 2 i = center 0 i + center 1 i := by
            calc offset 2 i
                = offset 2 i + ((center 0 i + center 1 i) + (center 0 i + center 1 i)) :=
                  by rw [hz2, add_zero]
              _ = (offset 2 i + (center 0 i + center 1 i)) + (center 0 i + center 1 i) := by abel
              _ = center 0 i + center 1 i := by rw [hadd, zero_add]
          simp only [d, Pi.add_apply]
          calc offset 2 i = (center 2 i + center 2 i) + (center 0 i + center 1 i) := by
                rw [hz2, zero_add, heq]
            _ = center 2 i + (center 0 i + center 1 i + center 2 i) := by abel
      have hd_ne : d ≠ 0 := by
        intro hd0
        apply hne 0
        rw [hcoord 0, hd0, add_zero]
      -- Order the three points as `(w 2, w 1, w 0)` matching `(x, y), (x, y+d), (x+d, y)`
      let u : Fin 3 → (Fin n → ZMod 4) := ![w 2, w 1, w 0]
      have hu_mem : ∀ j, u j ∈ W := by
        intro j; fin_cases j <;> simp [u, hw]
      have hu_eq : ∀ j : Fin 3, ∀ i : Fin n,
          psi1.symm (u j i) =
            match j with
            | 0 => (center 0 i, center 1 i)
            | 1 => (center 0 i, center 1 i + d i)
            | 2 => (center 0 i + d i, center 1 i) := by
        intro j i
        fin_cases j
        · have h20 := congrFun (congrFun (hweq 2) 0) i
          have h21 := congrFun (congrFun (hweq 2) 1) i
          simp only [z4ToZ2Triple, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
            Matrix.cons_val_zero, Matrix.cons_val_one] at h20 h21
          exact Prod.ext h20 h21
        · have h10 := congrFun (congrFun (hweq 1) 0) i
          have h11 := congrFun (congrFun (hweq 1) 1) i
          simp only [z4ToZ2Triple, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
          rw [hcoord 1] at h11
          exact Prod.ext h10 h11
        · have h00 := congrFun (congrFun (hweq 0) 0) i
          have h01 := congrFun (congrFun (hweq 0) 1) i
          simp only [z4ToZ2Triple, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
          rw [hcoord 0] at h00
          exact Prod.ext h00 h01
      have hu_inj : Function.Injective u := by
        intro a b hab
        by_contra hne_ab
        apply hd_ne
        funext i
        have hpsi : psi1.symm (u a i) = psi1.symm (u b i) := by rw [hab]
        rw [hu_eq a i, hu_eq b i] at hpsi
        fin_cases a <;> fin_cases b <;> simp only [Prod.mk.injEq] at hpsi
        · exact absurd rfl hne_ab
        · exact (add_left_cancel (a := center 1 i) (by simpa using hpsi.2.symm))
        · exact (add_left_cancel (a := center 0 i) (by simpa using hpsi.1.symm))
        · exact (add_left_cancel (a := center 1 i) (by simpa using hpsi.2))
        · exact absurd rfl hne_ab
        · exact (add_left_cancel (a := center 0 i) (by simpa using hpsi.1.symm))
        · exact (add_left_cancel (a := center 0 i) (by simpa using hpsi.1))
        · exact (add_left_cancel (a := center 0 i) (by simpa using hpsi.1))
        · exact absurd rfl hne_ab
      obtain ⟨i, hi⟩ := hpat u hu_mem hu_inj
      apply hi
      have hmemX : (fun j => psi1 (psi1.symm (u j i))) ∈ linialX3 := by
        rw [psi1_triple_mem_linialX3_iff]
        refine ⟨d i, ?_, ?_⟩
        · rw [hu_eq 1 i, hu_eq 0 i]
        · rw [hu_eq 2 i, hu_eq 0 i]
      simpa using hmemX
  apply le_antisymm
  · obtain ⟨C, ⟨hCyl, hSub⟩, hcard⟩ :=
      exists_card_eq_alpha (groupSumFunc 3 (0 : Fin n → ZMod 2))
    rw [← hcard]
    let W : Finset (Fin n → ZMod 4) := C.image (z2TripleToZ4 n)
    have hW_img : z4ToZ2Triple n '' (W : Set (Fin n → ZMod 4)) = (C : Set _) := by
      ext x
      simp only [W, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [z4ToZ2Triple_z2TripleToZ4 (hSub hy)]
        exact hy
      · intro hx
        exact ⟨z2TripleToZ4 n x, ⟨x, hx, rfl⟩, z4ToZ2Triple_z2TripleToZ4 (hSub hx)⟩
    have hcardW : W.card = C.card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      rw [← z4ToZ2Triple_z2TripleToZ4 (hSub hx), ← z4ToZ2Triple_z2TripleToZ4 (hSub hy), hxy]
    rw [← hcardW]
    refine card_le_maxPatternFree ((hstar_iff W).mp ?_)
    rw [hW_img]
    exact (isCylinderIntersection_iff_isStarFree (hperm 0) hSub).mp hCyl
  · obtain ⟨W, hW, hcard⟩ := exists_card_eq_maxPatternFree linialX3 n (by decide)
    rw [← hcard]
    let C : Finset (Fin 3 → (Fin n → ZMod 2)) := W.image (z4ToZ2Triple n)
    have hinj : Function.Injective (z4ToZ2Triple n) :=
      Function.LeftInverse.injective (z2TripleToZ4_z4ToZ2Triple n)
    have hcardC : C.card = W.card := Finset.card_image_of_injective W hinj
    rw [← hcardC]
    have hSub : (C : Set _) ⊆ {x | groupSumFunc 3 (0 : Fin n → ZMod 2) x = true} := by
      intro x hx
      rw [Finset.coe_image] at hx
      rcases hx with ⟨w, -, rfl⟩
      exact z4ToZ2Triple_eval n w
    refine card_le_alpha ⟨(isCylinderIntersection_iff_isStarFree (hperm 0) hSub).mpr ?_, hSub⟩
    rw [Finset.coe_image]
    exact (hstar_iff W).mpr hW

/-! ### Connections to Density Hales-Jewett and Cap Sets in `ℤ₄ⁿ` -/

/-- The density Hales-Jewett pattern `Y_s ⊂ (Fin s → Fin s)` consisting of the combinatorial line
`(0, 1, …, s - 1)` and all constant tuples `(i, …, i)`. -/
def halesJewettPattern (s : ℕ) : Set (Fin s → Fin s) :=
  {id} ∪ {t | ∃ a : Fin s, t = fun _ => a}

/-- The density Hales-Jewett number `HJ(n, s)`: largest size of a `Y_s`-free subset of
`Fin n → Fin s`. -/
noncomputable def halesJewettNum (n s : ℕ) : ℕ :=
  maxPatternFree (halesJewettPattern s) n

/-- The `ℤ₄` cap-set pattern `Z ⊂ (Fin 3 → ZMod 4)` of arithmetic triples `a + c = 2 b`. -/
def capSetZ4Pattern : Set (Fin 3 → ZMod 4) :=
  {t | t 0 + t 2 = 2 * t 1}

/-- Section 3.2 (line 245): `α_3(f_{3,T}^{ℤ₂ⁿ}) ≤ HJ(n, 4)`. -/
theorem theorem19_le_halesJewett (n : ℕ) (T : Fin n → ZMod 2) :
    alpha (groupSumFunc 3 T) ≤ halesJewettNum n 4 := by
  classical
  rw [theorem19 n T, halesJewettNum]
  obtain ⟨W, hW, hcard⟩ := exists_card_eq_maxPatternFree linialX3 n (by decide)
  rw [← hcard]
  let e1 : ZMod 4 ≃ Fin 4 :=
    { toFun := fun x => ⟨x.val, x.val_lt⟩
      invFun := fun x => (x.val : ZMod 4)
      left_inv := fun x => by fin_cases x <;> rfl
      right_inv := fun x => by fin_cases x <;> rfl }
  let e : (Fin n → ZMod 4) ≃ (Fin n → Fin 4) := Equiv.piCongrRight fun _ => e1
  let W' : Finset (Fin n → Fin 4) := W.image e
  have hcard' : W'.card = W.card := Finset.card_image_of_injective W e.injective
  rw [← hcard']
  refine card_le_maxPatternFree fun w hw hinj => ?_
  let u : Fin 3 → (Fin n → ZMod 4) := fun j => e.symm (w ⟨j.val, by omega⟩)
  have hu_mem : ∀ j : Fin 3, u j ∈ (W : Set (Fin n → ZMod 4)) := by
    intro j
    have hmem := hw ⟨j.val, by omega⟩
    rw [Finset.coe_image] at hmem
    rcases hmem with ⟨v, hv, hvEq⟩
    have : e.symm (w ⟨j.val, by omega⟩) = v := by rw [← hvEq]; simp
    simpa [u, this] using hv
  have hu_inj : Function.Injective u := by
    intro a b hab
    have h1 := e.symm.injective hab
    have h2 := hinj h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  obtain ⟨i, hi⟩ := hW u hu_mem hu_inj
  refine ⟨i, fun hY => hi ?_⟩
  rcases hY with hline | ⟨a, hconst⟩
  · have h012 : (fun j : Fin 3 => u j i) = ![0, 1, 2] := by
      funext j
      have hj := congrFun hline ⟨j.val, by omega⟩
      fin_cases j
      · change e1.symm (w 0 i) = 0
        exact (congrArg e1.symm hj).trans rfl
      · change e1.symm (w 1 i) = 1
        exact (congrArg e1.symm hj).trans rfl
      · change e1.symm (w 2 i) = 2
        exact (congrArg e1.symm hj).trans rfl
    rw [h012]; simp [linialX3]
  · have hdiag : (fun j : Fin 3 => u j i) = fun _ => e1.symm a := by
      funext j
      have hj := congrFun hconst ⟨j.val, by omega⟩
      simp [u, e, hj]
    rw [hdiag]
    have hconst3 : (fun _ : Fin 3 => e1.symm a) = ![e1.symm a, e1.symm a, e1.symm a] := by
      funext j; fin_cases j <;> rfl
    rw [hconst3]
    fin_cases a <;> (simp only [e1, Equiv.coe_fn_symm_mk]; simp [linialX3])

/-- Section 3.2 (line 247): `linialX3 ⊆ capSetZ4Pattern`, so the maximum cap-set size in `ℤ₄ⁿ`
is at most `α_3(f_{3,T}^{ℤ₂ⁿ})`. -/
theorem capSetZ4_le_theorem19 (n : ℕ) (T : Fin n → ZMod 2) :
    maxPatternFree capSetZ4Pattern n ≤ alpha (groupSumFunc 3 T) := by
  rw [theorem19 n T]
  refine maxPatternFree_anti (fun t ht => ?_) n (by decide)
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [capSetZ4Pattern, Set.mem_ofPred_eq]; decide)

/-! ### General `k ≥ 3` Extension of Theorem 19 (lines 249–251) -/

/-- Binary encoding `(Fin m → ZMod 2) ≃ Fin (2 ^ m)` sending `b` to `∑ r, b r * 2 ^ r`. -/
@[expose] def bitsToFin (m : ℕ) : (Fin m → ZMod 2) ≃ Fin (2 ^ m) where
  toFun b := ⟨∑ r : Fin m, (b r).val * 2 ^ r.val, by
    have hbound : ∀ (d : ℕ) (f : Fin d → ZMod 2),
        (∑ r : Fin d, (f r).val * 2 ^ r.val) < 2 ^ d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro f
        rw [Fin.sum_univ_succ]
        have htail : ∑ r : Fin d, (f r.succ).val * 2 ^ r.succ.val =
            2 * ∑ r : Fin d, (f r.succ).val * 2 ^ r.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.val_succ, pow_succ']; ring
        rw [htail, Fin.val_zero, pow_zero, mul_one, pow_succ']
        have h0 : (f 0).val ≤ 1 := by
          have := (f 0).val_lt; omega
        have hih := ih (fun r => f r.succ)
        omega
    exact hbound m b⟩
  invFun a r := if a.val.testBit r.val then 1 else 0
  left_inv := by
    intro b
    funext r
    have hbit : ∀ (d : ℕ) (f : Fin d → ZMod 2) (i : Fin d),
        (∑ q : Fin d, (f q).val * 2 ^ q.val).testBit i.val = (f i == 1) := by
      intro d
      induction d with
      | zero => intro _ i; exact i.elim0
      | succ d ih =>
        intro f i
        rw [Fin.sum_univ_succ]
        have htail : ∑ q : Fin d, (f q.succ).val * 2 ^ q.succ.val =
            2 * ∑ q : Fin d, (f q.succ).val * 2 ^ q.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Fin.val_succ, pow_succ']; ring
        rw [htail, Fin.val_zero, pow_zero, mul_one]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.val_zero, Nat.testBit_zero]
          rw [Nat.add_mul_mod_self_left]
          generalize f 0 = x
          fin_cases x <;> rfl
        · simp only [Fin.val_succ, Nat.testBit_succ]
          have hdiv : ((f 0).val + 2 * ∑ q : Fin d, (f q.succ).val * 2 ^ q.val) / 2 =
              ∑ q : Fin d, (f q.succ).val * 2 ^ q.val := by
            have h0 : (f 0).val < 2 := (f 0).val_lt
            omega
          rw [hdiv]
          exact ih (fun q => f q.succ) j
    have hb := hbit m b r
    dsimp only
    rw [hb]
    generalize b r = x
    fin_cases x <;> rfl
  right_inv := by
    intro a
    ext
    dsimp only
    have hrec : ∀ (d n : ℕ), n < 2 ^ d →
        (∑ r : Fin d, ((if n.testBit r.val then (1 : ZMod 2) else 0).val) * 2 ^ r.val) = n := by
      intro d
      induction d with
      | zero => intro n hn; simp; omega
      | succ d ih =>
        intro n hn
        rw [Fin.sum_univ_succ]
        have htail : ∑ r : Fin d,
            (if n.testBit r.succ.val then (1 : ZMod 2) else 0).val * 2 ^ r.succ.val =
            2 * ∑ r : Fin d,
              (if (n / 2).testBit r.val then (1 : ZMod 2) else 0).val * 2 ^ r.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.val_succ, Nat.testBit_succ, pow_succ']; ring
        have hih := ih (n / 2) (by rw [pow_succ'] at hn; omega)
        rw [htail, hih, Fin.val_zero, Nat.testBit_zero, pow_zero, mul_one]
        have h1 : (1 : ZMod 2).val = 1 := rfl
        have h0v : (0 : ZMod 2).val = 0 := rfl
        by_cases hmod : n % 2 = 1
        · simp [hmod, h1]; omega
        · have h0 : n % 2 = 0 := by omega
          simp [h0, h0v]; omega
    exact hrec m a.val a.isLt

/-- General `k = m + 1` forbidden pattern `X_k ⊂ (Fin (m + 1) → Fin (2 ^ m))` (lines 249–251):
triples/tuples whose preimage under `bitsToFin m` is of the form
`(b, update b 0 (b 0 + d), …, update b (m-1) (b (m-1) + d))` for some `d ∈ ZMod 2`. -/
@[expose] def linialXk (m : ℕ) : Set (Fin (m + 1) → Fin (2 ^ m)) :=
  {t | ∃ (b : Fin m → ZMod 2) (d : ZMod 2),
    t (Fin.last m) = bitsToFin m b ∧
      ∀ r : Fin m, t r.castSucc = bitsToFin m (Function.update b r (b r + d))}

/-- Section 3.2 (line 251): `linialXk m` contains every diagonal `(a, …, a)` and the tuple
whose `r`-th coordinate is `2 ^ r` (with last coordinate `0`). -/
theorem mem_linialXk_diag (m : ℕ) (a : Fin (2 ^ m)) :
    (fun _ : Fin (m + 1) => a) ∈ linialXk m := by
  refine ⟨(bitsToFin m).symm a, 0, by simp, fun r => ?_⟩
  simp

theorem mem_linialXk_powers (m : ℕ) :
    Fin.lastCases ⟨0, by positivity⟩
      (fun r : Fin m => ⟨2 ^ r.val, Nat.pow_lt_pow_right (by decide) r.isLt⟩) ∈ linialXk m := by
  refine ⟨0, 1, ?_, fun r => ?_⟩
  · ext; simp [bitsToFin]
  · ext
    simp only [Fin.lastCases_castSucc, bitsToFin, Equiv.coe_fn_mk, Pi.zero_apply, zero_add]
    rw [Finset.sum_eq_single r]
    · have h1 : (1 : ZMod 2).val = 1 := rfl
      simp [h1]
    · intro q _ hqr
      simp [Function.update_of_ne hqr]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- General `k = m + 1` extension of Theorem 19 (line 249): for every `m ≥ 2` (`k = m + 1 ≥ 3`),
`n : ℕ`, and `T : Fin n → ZMod 2`, `α_k(f_{k,T}^{ℤ₂ⁿ})` equals `maxPatternFree (linialXk m) n`. -/
theorem theorem19_general_k {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (T : Fin n → ZMod 2) :
    alpha (groupSumFunc (m + 1) T) = maxPatternFree (linialXk m) n := by
  classical
  rw [alpha_groupSumFunc_indep_target (by omega : 1 ≤ m + 1) T 0]
  have hperm := isPermutation_groupSumFunc (G := Fin n → ZMod 2) (m + 1) 0
  let enc (x : Fin (m + 1) → (Fin n → ZMod 2)) : Fin n → Fin (2 ^ m) :=
    fun i => bitsToFin m (fun r : Fin m => x r.castSucc i)
  let dec (w : Fin n → Fin (2 ^ m)) : Fin (m + 1) → (Fin n → ZMod 2) :=
    Fin.lastCases
      (fun i => ∑ r : Fin m, (bitsToFin m).symm (w i) r)
      (fun r i => (bitsToFin m).symm (w i) r)
  have hdec_eval : ∀ w : Fin n → Fin (2 ^ m),
      groupSumFunc (m + 1) (0 : Fin n → ZMod 2) (dec w) = true := by
    intro w
    rw [groupSumFunc_eq_true_iff]
    funext i
    rw [Fin.sum_univ_castSucc]
    simp only [Pi.add_apply, Pi.zero_apply, dec, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hsum : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
    have hEq : (∑ r : Fin m, (bitsToFin m).symm (w i) r) +
        (∑ r : Fin m, (bitsToFin m).symm (w i) r) = 0 := hsum _
    simpa [Finset.sum_apply] using hEq
  have henc_dec : ∀ w : Fin n → Fin (2 ^ m), enc (dec w) = w := by
    intro w; funext i; simp [enc, dec]
  have hdec_enc : ∀ {x : Fin (m + 1) → (Fin n → ZMod 2)},
      groupSumFunc (m + 1) (0 : Fin n → ZMod 2) x = true → dec (enc x) = x := by
    intro x hx
    rw [groupSumFunc_eq_true_iff] at hx
    funext j i
    refine Fin.lastCases ?_ (fun r => ?_) j
    · simp only [dec, enc, Fin.lastCases_last, Equiv.symm_apply_apply]
      have hxi := congrFun hx i
      rw [Fin.sum_univ_castSucc] at hxi
      simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply] at hxi
      have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
      set s := ∑ r : Fin m, x r.castSucc i
      set t := x (Fin.last m) i
      calc s = s + (t + t) := by rw [hz2, add_zero]
        _ = (s + t) + t := by abel
        _ = t := by rw [hxi, zero_add]
    · simp [dec, enc]
  have hstar_iff : ∀ W : Set (Fin n → Fin (2 ^ m)),
      IsStarFree (dec '' W) ↔ IsPatternFree (linialXk m) W := by
    intro W
    constructor
    · intro hfree w hw hinj
      by_contra hall
      push Not at hall
      have hbd : ∀ i : Fin n, ∃ (b : Fin m → ZMod 2) (d : ZMod 2),
          w (Fin.last m) i = bitsToFin m b ∧
          ∀ r : Fin m, w r.castSucc i = bitsToFin m (Function.update b r (b r + d)) := hall
      choose b d hlast hcast using hbd
      have hd_ne : d ≠ 0 := by
        intro hd0
        have hEq : w ⟨0, by omega⟩ = w (Fin.last m) := by
          funext i
          have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).castSucc := rfl
          rw [h0, hcast i ⟨0, by omega⟩, hlast i, hd0]
          simp
        have hfin := hinj hEq
        have := congrArg Fin.val hfin
        simp only [Fin.val_last] at this
        omega
      let center : Fin (m + 1) → (Fin n → ZMod 2) :=
        Fin.lastCases (fun i => (∑ r : Fin m, b i r) + d i) (fun r i => b i r)
      let offset : Fin (m + 1) → (Fin n → ZMod 2) :=
        Fin.lastCases (fun i => ∑ r : Fin m, b i r) (fun r i => b i r + d i)
      apply hfree
      refine ⟨center, offset, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun r => ?_) j
        · intro heq; apply hd_ne
          funext i
          have hi := congrFun heq i
          simp only [center, offset, Fin.lastCases_last] at hi
          exact add_left_cancel (a := ∑ r : Fin m, b i r) (by simpa using hi)
        · intro heq; apply hd_ne
          funext i
          have hi := congrFun heq i
          simp only [center, offset, Fin.lastCases_castSucc] at hi
          exact add_left_cancel (a := b i r) (by simpa using hi.symm)
      · intro j
        refine ⟨w j, hw j, ?_⟩
        refine Fin.lastCases ?_ (fun r => ?_) j
        · funext q i
          refine Fin.lastCases ?_ (fun s => ?_) q
          · simp only [dec, Fin.lastCases_last, hlast i, Equiv.symm_apply_apply,
              Function.update_self, offset]
          · simp only [dec, Fin.lastCases_castSucc, hlast i, Equiv.symm_apply_apply,
              Function.update_of_ne (Fin.castSucc_ne_last s), center]
        · funext q i
          refine Fin.lastCases ?_ (fun s => ?_) q
          · simp only [dec, Fin.lastCases_last, hcast i r, Equiv.symm_apply_apply,
              Function.update_of_ne (Fin.castSucc_ne_last r).symm, center]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            have her : ∑ s ∈ Finset.univ.erase r, Function.update (b i) r (b i r + d i) s =
                ∑ s ∈ Finset.univ.erase r, b i s :=
              Finset.sum_congr rfl fun s hs => Function.update_of_ne (Finset.mem_erase.mp hs).1 _ _
            rw [her, Function.update_self]
            abel
          · by_cases hsr : s = r
            · subst hsr
              simp [dec, hcast i s, offset]
            · have hne : s.castSucc ≠ r.castSucc := fun h => hsr (Fin.castSucc_injective m h)
              simp [dec, hcast i r, Function.update_of_ne hsr, Function.update_of_ne hne, center]
    · intro hpat ⟨center, offset, hne, hmem⟩
      choose w hw hweq using hmem
      let d : Fin n → ZMod 2 := ∑ j : Fin (m + 1), center j
      have hcoord : ∀ j : Fin (m + 1), offset j = center j + d := by
        intro j
        have hev := hdec_eval (w j)
        rw [hweq j, groupSumFunc_eq_true_iff] at hev
        funext i
        have hi := congrFun hev i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hi
        simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply, Function.update_self] at hi
        have her : ∑ q ∈ Finset.univ.erase j, Function.update center j (offset j) q i =
            ∑ q ∈ Finset.univ.erase j, center q i :=
          Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
        rw [her] at hi
        have hd_i : d i = center j i + ∑ q ∈ Finset.univ.erase j, center q i := by
          simp only [d, Finset.sum_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
        set s := ∑ q ∈ Finset.univ.erase j, center q i
        have heq : offset j i = s := by
          calc offset j i = offset j i + (s + s) := by rw [hz2, add_zero]
            _ = (offset j i + s) + s := by abel
            _ = s := by rw [hi, zero_add]
        simp only [Pi.add_apply, hd_i]
        calc offset j i = (center j i + center j i) + s := by rw [hz2, zero_add, heq]
          _ = center j i + (center j i + s) := by abel
      have hd_ne : d ≠ 0 := by
        intro hd0
        apply hne (Fin.last m)
        rw [hcoord (Fin.last m), hd0, add_zero]
      have hw_last : ∀ i : Fin n,
          w (Fin.last m) i = bitsToFin m (fun r : Fin m => center r.castSucc i) := by
        intro i
        have := congrFun (congrArg enc (hweq (Fin.last m))) i
        rw [henc_dec] at this
        rw [this]
        dsimp only [enc]
        congr 1; funext r
        simp
      have hw_cast : ∀ (r : Fin m) (i : Fin n),
          w r.castSucc i = bitsToFin m
            (Function.update (fun q : Fin m => center q.castSucc i) r
              (center r.castSucc i + d i)) := by
        intro r i
        have := congrFun (congrArg enc (hweq r.castSucc)) i
        rw [henc_dec] at this
        rw [this]
        dsimp only [enc]
        congr 1; funext q
        by_cases hqr : q = r
        · subst hqr
          simp [Function.update_self, hcoord q.castSucc]
        · have hne' : q.castSucc ≠ r.castSucc := fun h => hqr (Fin.castSucc_injective m h)
          simp [Function.update_of_ne hqr, Function.update_of_ne hne']
      have hw_inj : Function.Injective w := by
        intro a b hab
        by_contra hne_ab
        apply hd_ne
        funext i
        have hi : w a i = w b i := congrFun hab i
        refine Fin.lastCases ?_ (fun r => ?_) a hne_ab hi
        · refine Fin.lastCases (fun h => absurd rfl h) (fun s _ h => ?_) b
          rw [hw_last i, hw_cast s i] at h
          have hfun := (bitsToFin m).injective h
          have hs := congrFun hfun s
          simp only [Function.update_self] at hs
          exact add_left_cancel (a := center s.castSucc i) (by simpa using hs.symm)
        · refine Fin.lastCases (fun _ h => ?_) (fun s hne_rs h => ?_) b
          · rw [hw_cast r i, hw_last i] at h
            have hfun := (bitsToFin m).injective h
            have hr := congrFun hfun r
            simp only [Function.update_self] at hr
            exact add_left_cancel (a := center r.castSucc i) (by simpa using hr)
          · have hrs : r ≠ s := fun h => hne_rs (by rw [h])
            rw [hw_cast r i, hw_cast s i] at h
            have hfun := (bitsToFin m).injective h
            have hr := congrFun hfun r
            simp only [Function.update_self, Function.update_of_ne hrs] at hr
            exact add_left_cancel (a := center r.castSucc i) (by simpa using hr)
      obtain ⟨i, hi⟩ := hpat w hw hw_inj
      exact hi ⟨fun r => center r.castSucc i, d i, hw_last i, fun r => hw_cast r i⟩
  apply le_antisymm
  · obtain ⟨C, ⟨hCyl, hSub⟩, hcard⟩ :=
      exists_card_eq_alpha (groupSumFunc (m + 1) (0 : Fin n → ZMod 2))
    rw [← hcard]
    let W : Finset (Fin n → Fin (2 ^ m)) := C.image enc
    have hW_img : dec '' (W : Set (Fin n → Fin (2 ^ m))) = (C : Set _) := by
      ext x
      simp only [W, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hdec_enc (hSub hy)]; exact hy
      · intro hx
        exact ⟨enc x, ⟨x, hx, rfl⟩, hdec_enc (hSub hx)⟩
    have hcardW : W.card = C.card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      rw [← hdec_enc (hSub hx), ← hdec_enc (hSub hy), hxy]
    rw [← hcardW]
    refine card_le_maxPatternFree ((hstar_iff W).mp ?_)
    rw [hW_img]
    exact (isCylinderIntersection_iff_isStarFree (hperm (Fin.last m)) hSub).mp hCyl
  · obtain ⟨W, hW, hcard⟩ := exists_card_eq_maxPatternFree (linialXk m) n (by omega)
    rw [← hcard]
    let C : Finset (Fin (m + 1) → (Fin n → ZMod 2)) := W.image dec
    have hinj : Function.Injective dec := Function.LeftInverse.injective henc_dec
    have hcardC : C.card = W.card := Finset.card_image_of_injective W hinj
    rw [← hcardC]
    have hSub : (C : Set _) ⊆ {x | groupSumFunc (m + 1) (0 : Fin n → ZMod 2) x = true} := by
      intro x hx
      rw [Finset.coe_image] at hx
      rcases hx with ⟨w, -, rfl⟩
      exact hdec_eval w
    refine card_le_alpha ⟨(isCylinderIntersection_iff_isStarFree (hperm (Fin.last m)) hSub).mpr ?_,
      hSub⟩
    rw [Finset.coe_image]
    exact (hstar_iff W).mpr hW

end Papers.lipics_itcs_2019_54
