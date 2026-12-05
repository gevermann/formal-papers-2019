module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kedar Tatwawadi, Shubham Chandak, "Tutorial
   on algebraic deletion correction codes", arXiv:1906.07887 (v1),
   https://arxiv.org/abs/1906.07887. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AlonDeletionCode
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Adversarial Deletion Balls, Run Counts, and Repetition Codes

This module formalizes Section 2 of Kedar Tatwawadi and Shubham Chandak,
*Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`):
1. The $e$-deletion descendant ball $D_e(u)$ (`deletionBall`) and its connection to
   `TauCeti.delSubBall u e 0` and single-coordinate deletions `TauCeti.deleteAt`.
2. Contiguous symbol run counts `runCount` and the exact cardinality theorem
   $|D_1(u^n)| = \mathrm{runs}(u^n)$ (`ncard_deletionBall_one_eq_runCount`), together with
   concrete examples (`01101`, `00000`, `0010111`).
3. Adversarial $e$-deletion error-correcting codes (`IsEDeletionCode`), equivalence with
   `Set.IsDeletionCode`, and $(e + 1)$-fold repetition codes (`repetitionCode`).

## Main declarations

* `deletionBall`, `mem_deletionBall_iff`, `deletionBall_eq_delSubBall_zero`,
  `deletionBall_one_eq_range`: $e$-deletion descendant ball $D_e(u)$.
* `runCount`, `ncard_deletionBall_one_eq_runCount`: number of contiguous runs and exact size
  $|D_1(u^n)| = \mathrm{runs}(u^n)$.
* `IsEDeletionCode`, `isEDeletionCode_iff_isDeletionCode`: disjoint-descendant-ball definition
  of $e$-deletion correction and equivalence with `Set.IsDeletionCode`.
* `repeatWord`, `repetitionCode`, `isEDeletionCode_repetitionCode`, `ncard_repetitionCode`:
  $(e + 1)$-fold repetition codes and their $e$-deletion correction property.

## Source correspondence

* `main.tex` (Section 2, lines 83–113):
  * Definition (lines 86–87): `deletionBall`, `mem_deletionBall_iff`.
  * Examples (lines 90–91, 100): `ncard_deletionBall_one_example_one`,
    `ncard_deletionBall_one_example_zero`, `runCount_example_seven`.
  * Lemma (lines 95–97): `ncard_deletionBall_one_eq_runCount`.
  * Definition (lines 102–103): `IsEDeletionCode`, `isEDeletionCode_iff_isDeletionCode`.
  * Section 2.1 (lines 107–113): `repeatWord`, `repetitionCode`,
    `isEDeletionCode_repetitionCode`, `ncard_repetitionCode`.
-/

public section

open PaperLib

namespace Papers.arxiv_1906_07887

/-! ### Deletion descendant balls -/

/-- The `e`-deletion descendant ball $D_e(u)$: all length-`(n - e)` words obtained by deleting
`e` coordinates from `u : Fin n → α`. -/
def deletionBall {n : ℕ} {α : Type*} (u : Fin n → α) (e : ℕ) : Set (Fin (n - e) → α) :=
  {y | ∃ (_ : e ≤ n) (ι : Fin (n - e) ↪o Fin n), u ∘ ι = y}

theorem mem_deletionBall_iff {n : ℕ} {α : Type*} (u : Fin n → α) (e : ℕ)
    (y : Fin (n - e) → α) :
    y ∈ deletionBall u e ↔ ∃ (_ : e ≤ n) (ι : Fin (n - e) ↪o Fin n), u ∘ ι = y :=
  Iff.rfl

/-- `deletionBall u e` coincides with `TauCeti.delSubBall u e 0` when `[DecidableEq α]`. -/
theorem deletionBall_eq_delSubBall_zero {n : ℕ} {α : Type*} [DecidableEq α]
    (u : Fin n → α) (e : ℕ) :
    deletionBall u e = TauCeti.delSubBall u e 0 := by
  ext y
  simp only [mem_deletionBall_iff, TauCeti.mem_delSubBall_def, nonpos_iff_eq_zero,
    hammingDist_eq_zero]

/-- For `n ≥ 1`, the 1-deletion descendant ball `deletionBall u 1` equals
`Set.range (TauCeti.deleteAt u)`. -/
theorem deletionBall_one_eq_range {m : ℕ} {α : Type*} (u : Fin (m + 1) → α) :
    deletionBall u 1 = Set.range (TauCeti.deleteAt u) := by
  ext y
  simp only [mem_deletionBall_iff, Set.mem_range]
  constructor
  · rintro ⟨_, ι, rfl⟩
    classical
    let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
    have hscard : s.card = m := by simp [s]
    have hcompl : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hscard, Nat.add_sub_cancel_left]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨d, funext fun i ↦ ?_⟩
    have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
      intro j
      rw [Finset.mem_compl, Finset.mem_singleton]
      intro h
      have h1 : d ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j)
      have h2 : d ∈ Finset.univ \ s := hd ▸ Finset.mem_singleton_self d
      exact (Finset.mem_sdiff.mp h2).2 h1
    have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
    have heq := congrFun (Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono) i
    rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb,
      Fin.succAboveOrderEmb_apply] at heq
    simp only [Function.comp_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ, heq]
  · rintro ⟨d, rfl⟩
    exact ⟨Nat.le_add_left 1 m, d.succAboveOrderEmb, rfl⟩

/-- The 1-deletion descendant ball of the empty word is empty. -/
theorem deletionBall_zero_one_eq_empty {α : Type*} (u : Fin 0 → α) :
    deletionBall u 1 = ∅ := by
  ext y
  simp only [mem_deletionBall_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro h
  omega

/-! ### Run counts and size of 1-deletion balls -/

/-- Number of maximal contiguous constant runs in a word `u : Fin n → α`. -/
def runCount {n : ℕ} {α : Type*} [DecidableEq α] (u : Fin n → α) : ℕ :=
  match n with
  | 0 => 0
  | m + 1 => 1 + (Finset.univ.filter fun k : Fin m ↦ u k.castSucc ≠ u k.succ).card

@[simp]
theorem runCount_zero {α : Type*} [DecidableEq α] (u : Fin 0 → α) :
    runCount u = 0 := by
  simp [runCount]

theorem runCount_succ {m : ℕ} {α : Type*} [DecidableEq α] (u : Fin (m + 1) → α) :
    runCount u = 1 + (Finset.univ.filter fun k : Fin m ↦ u k.castSucc ≠ u k.succ).card := by
  simp [runCount]

private lemma eq_of_deleteAt_eq_of_lt {m : ℕ} {α : Type*} (u : Fin (m + 1) → α)
    {d₁ d₂ : Fin (m + 1)} (_hd : d₁ < d₂)
    (hdel : TauCeti.deleteAt u d₁ = TauCeti.deleteAt u d₂)
    {k : Fin m} (hk1 : d₁.val ≤ k.val) (hk2 : k.val < d₂.val) :
    u k.castSucc = u k.succ := by
  have hk := congrFun hdel k
  simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hk
  have h1 : d₁ ≤ k.castSucc := Fin.le_def.mpr hk1
  have h2 : k.castSucc < d₂ := Fin.lt_def.mpr hk2
  rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2] at hk
  exact hk.symm

private lemma deleteAt_eq_of_run_const {m : ℕ} {α : Type*} (u : Fin (m + 1) → α)
    {a b : Fin (m + 1)} (hab : a ≤ b)
    (hconst : ∀ k : Fin m, a.val ≤ k.val → k.val < b.val → u k.castSucc = u k.succ) :
    TauCeti.deleteAt u a = TauCeti.deleteAt u b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this
    rfl
  | succ d ih =>
    have ha_lt : a.val < m := by omega
    let k : Fin m := ⟨a.val, ha_lt⟩
    have hka : k.castSucc = a := Fin.ext rfl
    have hks_le : k.succ ≤ b := Fin.le_def.mpr (by simp [k]; omega)
    have hbd : b.val = k.succ.val + d := by simp [k]; omega
    have hxk : u k.castSucc = u k.succ := hconst k (by simp [k]) (by simp [k]; omega)
    rw [← hka, TauCeti.deleteAt_eq_deleteAt_of_adj_eq u k hxk]
    exact ih hks_le (fun j hj1 hj2 ↦ hconst j (by simp [k] at hj1; omega) hj2) hbd

/-- **Lemma (Section 2, lines 95–97)**: The size of the 1-deletion descendant ball $D_1(u^n)$
equals the number of runs in $u^n$. -/
theorem ncard_deletionBall_one_eq_runCount {n : ℕ} {α : Type*} [DecidableEq α]
    (u : Fin n → α) :
    (deletionBall u 1).ncard = runCount u := by
  cases n with
  | zero =>
    rw [deletionBall_zero_one_eq_empty, Set.ncard_empty, runCount_zero]
  | succ m =>
    rw [deletionBall_one_eq_range, runCount_succ]
    classical
    let heads : Finset (Fin (m + 1)) :=
      insert 0 ((Finset.univ.filter fun k : Fin m ↦ u k.castSucc ≠ u k.succ).image Fin.succ)
    have hheads_card : heads.card =
        1 + (Finset.univ.filter fun k : Fin m ↦ u k.castSucc ≠ u k.succ).card := by
      have h0 : (0 : Fin (m + 1)) ∉
          (Finset.univ.filter fun k : Fin m ↦ u k.castSucc ≠ u k.succ).image Fin.succ := by
        simp [Fin.succ_ne_zero]
      rw [Finset.card_insert_of_notMem h0,
        Finset.card_image_of_injective _ (Fin.succ_injective m), add_comm]
    have himg : Set.range (TauCeti.deleteAt u) = (heads.image (TauCeti.deleteAt u) : Set _) := by
      ext y
      simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨d, rfl⟩
        let prev : Finset (Fin (m + 1)) :=
          heads.filter fun h : Fin (m + 1) ↦ h ≤ d
        have h0_mem : (0 : Fin (m + 1)) ∈ prev :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Fin.zero_le d⟩
        let h₀ := prev.max' ⟨0, h0_mem⟩
        have hh₀_mem := Finset.max'_mem prev ⟨0, h0_mem⟩
        rw [Finset.mem_filter] at hh₀_mem
        refine ⟨h₀, hh₀_mem.1, deleteAt_eq_of_run_const u hh₀_mem.2 fun k hk1 hk2 ↦ ?_⟩
        by_contra hne
        have hsucc_mem : k.succ ∈ heads :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        have hsucc_le : k.succ ≤ d := Fin.le_def.mpr (Nat.succ_le_of_lt hk2)
        have hsucc_prev : k.succ ∈ prev := Finset.mem_filter.mpr ⟨hsucc_mem, hsucc_le⟩
        have hle := Finset.le_max' prev k.succ hsucc_prev
        have : k.val + 1 ≤ h₀.val := Fin.le_def.mp hle
        omega
      · rintro ⟨h, _, rfl⟩
        exact ⟨h, rfl⟩
    have hinj : Set.InjOn (TauCeti.deleteAt u) (heads : Set (Fin (m + 1))) := by
      intro d₁ hd₁ d₂ hd₂ hdel
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd₂_ne : d₂ ≠ 0 := (pos_of_gt hlt).ne'
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hd₂
        rcases hd₂ with rfl | ⟨k, hk, rfl⟩
        · exact hd₂_ne rfl
        · rw [Finset.mem_filter] at hk
          have hk1 : d₁.val ≤ k.val := Nat.lt_succ_iff.mp (Fin.lt_def.mp hlt)
          exact hk.2 (eq_of_deleteAt_eq_of_lt u hlt hdel hk1 (Nat.lt_succ_self k.val))
      · have hd₁_ne : d₁ ≠ 0 := (pos_of_gt hgt).ne'
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hd₁
        rcases hd₁ with rfl | ⟨k, hk, rfl⟩
        · exact hd₁_ne rfl
        · rw [Finset.mem_filter] at hk
          have hk1 : d₂.val ≤ k.val := Nat.lt_succ_iff.mp (Fin.lt_def.mp hgt)
          exact hk.2 (eq_of_deleteAt_eq_of_lt u hgt hdel.symm hk1 (Nat.lt_succ_self k.val))
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hheads_card]

/-- Example from Section 2 (line 90): `01101` has 4 1-deletion descendants. -/
theorem ncard_deletionBall_one_example_one :
    (deletionBall (![0, 1, 1, 0, 1] : Fin 5 → ZMod 2) 1).ncard = 4 := by
  rw [ncard_deletionBall_one_eq_runCount]
  decide

/-- Example from Section 2 (line 91): `00000` has 1 1-deletion descendant. -/
theorem ncard_deletionBall_one_example_zero :
    (deletionBall (![0, 0, 0, 0, 0] : Fin 5 → ZMod 2) 1).ncard = 1 := by
  rw [ncard_deletionBall_one_eq_runCount]
  decide

/-- Example from Section 2 (line 100): `0010111` has 4 runs and 4 1-deletion descendants. -/
theorem runCount_example_seven :
    runCount (![0, 0, 1, 0, 1, 1, 1] : Fin 7 → ZMod 2) = 4 ∧
      (deletionBall (![0, 0, 1, 0, 1, 1, 1] : Fin 7 → ZMod 2) 1).ncard = 4 := by
  rw [ncard_deletionBall_one_eq_runCount]
  decide

/-! ### Adversarial $e$-deletion codes and repetition coding -/

/-- **Definition (Section 2, lines 102–103)**: A subset $C \subseteq \alpha^n$ is an
$e$-deletion error-correcting code if any two distinct codewords have disjoint $e$-deletion
descendant balls: $D_e(u) \cap D_e(v) = \emptyset$. -/
def IsEDeletionCode {n : ℕ} {α : Type*} (C : Set (Fin n → α)) (e : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Disjoint (deletionBall u e) (deletionBall v e)

theorem isEDeletionCode_def {n : ℕ} {α : Type*} (C : Set (Fin n → α)) (e : ℕ) :
    IsEDeletionCode C e ↔
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Disjoint (deletionBall u e) (deletionBall v e) :=
  Iff.rfl

private lemma sublist_ofFn_of_orderEmb {m n : ℕ} {α : Type*} (u : Fin n → α)
    (ι : Fin m ↪o Fin n) :
    List.Sublist (List.ofFn (u ∘ ι)) (List.ofFn u) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => exact Fin.elim0 (ι 0)
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases Fin.eq_zero_or_eq_succ (ι 0) with h0 | ⟨k₀, hk₀⟩
      · have hpos : ∀ j : Fin m, 0 < (ι j.succ).val := by
          intro j
          have hlt := ι.strictMono (Fin.succ_pos j)
          rw [h0] at hlt
          exact Fin.lt_def.mp hlt
        let ι' : Fin m ↪o Fin n :=
          OrderEmbedding.ofStrictMono
            (fun j ↦ (ι j.succ).pred (fun h ↦ by
              have hp := hpos j
              rw [h] at hp
              exact Nat.lt_irrefl 0 hp))
            (fun j₁ j₂ h ↦ by
              rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
              have h1 := hpos j₁
              have h2 := hpos j₂
              have hlt : (ι j₁.succ).val < (ι j₂.succ).val :=
                ι.strictMono (Fin.succ_lt_succ_iff.mpr h)
              omega)
        rw [List.ofFn_succ, List.ofFn_succ]
        simp only [Function.comp_apply, h0]
        refine List.Sublist.cons_cons (u 0) ?_
        have hcomp : (u ∘ Fin.succ) ∘ ι' = (fun j : Fin m ↦ u (ι j.succ)) :=
          funext fun j ↦ congrArg u (Fin.succ_pred (ι j.succ) (fun h ↦ by
            have hp := hpos j
            rw [h] at hp
            exact Nat.lt_irrefl 0 hp))
        rw [← hcomp]
        exact ih (u ∘ Fin.succ) ι'
      · have hne0 : ∀ j : Fin (m + 1), ι j ≠ 0 := by
          intro j h
          have hle := ι.monotone (Fin.zero_le j)
          rw [hk₀, h] at hle
          exact Fin.succ_ne_zero k₀ (Fin.ext (Nat.le_zero.mp hle))
        let ι' : Fin (m + 1) ↪o Fin n :=
          OrderEmbedding.ofStrictMono
            (fun j ↦ (ι j).pred (hne0 j))
            (fun j₁ j₂ h ↦ by
              have hpos1 : 0 < (ι j₁).val := by
                have hle := ι.monotone (Fin.zero_le j₁)
                rw [hk₀] at hle
                exact lt_of_lt_of_le (Nat.succ_pos k₀.val) hle
              have hpos2 : 0 < (ι j₂).val := by
                have hle := ι.monotone (Fin.zero_le j₂)
                rw [hk₀] at hle
                exact lt_of_lt_of_le (Nat.succ_pos k₀.val) hle
              rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
              have hlt : (ι j₁).val < (ι j₂).val := ι.strictMono h
              omega)
        rw [List.ofFn_succ (f := u)]
        refine List.Sublist.cons (u 0) ?_
        have hcomp : (u ∘ Fin.succ) ∘ ι' = u ∘ ι :=
          funext fun j ↦ congrArg u (Fin.succ_pred (ι j) (hne0 j))
        rw [← hcomp]
        exact ih (u ∘ Fin.succ) ι'

private lemma exists_orderEmb_of_sublist_ofFn {m n : ℕ} {α : Type*} (u : Fin n → α)
    (y : Fin m → α) (hsub : List.Sublist (List.ofFn y) (List.ofFn u)) :
    ∃ ι : Fin m ↪o Fin n, u ∘ ι = y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨RelEmbedding.refl _, funext fun i ↦ Fin.elim0 i⟩
    | succ m =>
      simp only [List.ofFn_zero, List.sublist_nil, List.ofFn_eq_nil_iff] at hsub
      exact absurd hsub (Nat.succ_ne_zero m)
  | succ n ih =>
    cases m with
    | zero =>
      refine ⟨⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun {i} ↦ Fin.elim0 i⟩,
        funext fun i ↦ Fin.elim0 i⟩
    | succ m =>
      rw [List.ofFn_succ, List.ofFn_succ] at hsub
      generalize hy0 : y 0 = a at hsub
      generalize hu0 : u 0 = b at hsub
      cases hsub with
      | cons _ hrest =>
        rw [← hy0, ← List.ofFn_succ] at hrest
        obtain ⟨ι, hι⟩ := ih (u ∘ Fin.succ) y hrest
        refine ⟨ι.trans (OrderEmbedding.ofStrictMono Fin.succ
          (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)), ?_⟩
        ext j
        exact congrFun hι j
      | cons_cons _ hrest =>
        obtain ⟨ι, hι⟩ := ih (u ∘ Fin.succ) (y ∘ Fin.succ) hrest
        let ι' : Fin (m + 1) ↪o Fin (n + 1) :=
          OrderEmbedding.ofStrictMono (Fin.cases 0 (fun j ↦ (ι j).succ))
            (fun j₁ j₂ h ↦ by
              cases j₁ using Fin.cases with
              | zero =>
                cases j₂ using Fin.cases with
                | zero => exact absurd h (lt_irrefl 0)
                | succ j₂ => exact Fin.succ_pos (ι j₂)
              | succ j₁ =>
                cases j₂ using Fin.cases with
                | zero => exact absurd h (not_lt_of_gt (Fin.succ_pos j₁))
                | succ j₂ =>
                  exact Fin.succ_lt_succ_iff.mpr (ι.strictMono (Fin.succ_lt_succ_iff.mp h)))
        refine ⟨ι', ?_⟩
        ext j
        cases j using Fin.cases with
        | zero => exact hu0.trans hy0.symm
        | succ j => exact congrFun hι j

/-- For `e ≤ n`, `IsEDeletionCode C e` is equivalent to `Set.IsDeletionCode C e`. -/
theorem isEDeletionCode_iff_isDeletionCode {n : ℕ} {α : Type*}
    (C : Set (Fin n → α)) {e : ℕ} (he : e ≤ n) :
    IsEDeletionCode C e ↔ Set.IsDeletionCode C e := by
  rw [IsEDeletionCode, Set.IsDeletionCode]
  constructor
  · intro h u hu v hv y hylen hyu hyv
    by_contra hne
    have hdisj := h u hu v hv hne
    let yf : Fin (n - e) → α := fun i ↦ y[i.val]'(by omega)
    have hy_eq : List.ofFn yf = y := by
      apply List.ext_getElem (by simp [hylen])
      intro i hi1 hi2
      simp [yf]
    obtain ⟨ιu, hιu⟩ := exists_orderEmb_of_sublist_ofFn u yf (hy_eq.symm ▸ hyu)
    obtain ⟨ιv, hιv⟩ := exists_orderEmb_of_sublist_ofFn v yf (hy_eq.symm ▸ hyv)
    exact Set.disjoint_left.mp hdisj ⟨he, ιu, hιu⟩ ⟨he, ιv, hιv⟩
  · intro h u hu v hv hne
    rw [Set.disjoint_left]
    rintro y ⟨_, ιu, rfl⟩ ⟨_, ιv, hιv⟩
    have hyu : List.Sublist (List.ofFn (u ∘ ιu)) (List.ofFn u) :=
      sublist_ofFn_of_orderEmb u ιu
    have hyv : List.Sublist (List.ofFn (u ∘ ιu)) (List.ofFn v) :=
      hιv ▸ sublist_ofFn_of_orderEmb v ιv
    exact hne (h u hu v hv (List.ofFn (u ∘ ιu)) (by simp) hyu hyv)

private def repeatIdx {k : ℕ} (r : ℕ) (i : Fin (k * r)) : Fin k :=
  ⟨i.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ i.isLt)⟩

/-- Repeat each symbol of `x : Fin k → α` `r` times to form a word of length `k * r`. -/
def repeatWord {k : ℕ} {α : Type*} (r : ℕ) (x : Fin k → α) : Fin (k * r) → α :=
  fun i ↦ x (repeatIdx r i)

@[simp]
theorem repeatWord_apply {k : ℕ} {α : Type*} (r : ℕ) (x : Fin k → α) (i : Fin (k * r)) :
    repeatWord r x i =
      x ⟨i.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ i.isLt)⟩ := by
  simp [repeatWord, repeatIdx]

/-- The `(e + 1)`-fold repetition code of message length `k` over alphabet `α`
(Section 2.1, lines 107–113). -/
def repetitionCode (e k : ℕ) (α : Type*) : Set (Fin (k * (e + 1)) → α) :=
  Set.range (repeatWord (e + 1))

private lemma orderEmb_fin_bounds {m s : ℕ} (ι : Fin m ↪o Fin (m + s)) (j : Fin m) :
    j.val ≤ (ι j).val ∧ (ι j).val ≤ j.val + s := by
  constructor
  · obtain ⟨v, hv⟩ := j
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have hv_lt : v < m := Nat.lt_of_succ_lt hv
      have h1 := ih hv_lt
      have hlt : (ι ⟨v, hv_lt⟩).val < (ι ⟨v + 1, hv⟩).val :=
        ι.strictMono (show (⟨v, hv_lt⟩ : Fin m) < ⟨v + 1, hv⟩ from Nat.lt_succ_self v)
      dsimp only at h1 ⊢
      omega
  · obtain ⟨v, hv⟩ := j
    obtain ⟨d, hd⟩ : ∃ d, m = v + 1 + d := ⟨m - 1 - v, by omega⟩
    induction d generalizing v with
    | zero =>
      have hlt : (ι ⟨v, hv⟩).val < m + s := (ι ⟨v, hv⟩).isLt
      dsimp only
      omega
    | succ d ih =>
      have hv1 : v + 1 < m := by omega
      have h1 := ih (v + 1) hv1 (by omega)
      have hlt : (ι ⟨v, hv⟩).val < (ι ⟨v + 1, hv1⟩).val :=
        ι.strictMono (show (⟨v, hv⟩ : Fin m) < ⟨v + 1, hv1⟩ from Nat.lt_succ_self v)
      dsimp only at h1 ⊢
      omega

/-- **Section 2.1 (lines 111–113)**: Repeating every symbol `e + 1` times yields an
`e`-deletion error-correcting code. -/
theorem isEDeletionCode_repetitionCode (e k : ℕ) (α : Type*) :
    IsEDeletionCode (repetitionCode e k α) e := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
  rw [Set.disjoint_left]
  rintro y ⟨he, ιu, rfl⟩ ⟨_, ιv, hιv⟩
  apply hne
  ext i
  let c : Fin k := repeatIdx (e + 1) i
  have hlen : k * (e + 1) - e + e = k * (e + 1) := Nat.sub_add_cancel he
  let ιu' : Fin (k * (e + 1) - e) ↪o Fin ((k * (e + 1) - e) + e) :=
    ιu.trans (Fin.castOrderIso hlen.symm).toOrderEmbedding
  let ιv' : Fin (k * (e + 1) - e) ↪o Fin ((k * (e + 1) - e) + e) :=
    ιv.trans (Fin.castOrderIso hlen.symm).toOrderEmbedding
  let j : Fin (k * (e + 1) - e) := ⟨c.val * (e + 1), by
    have hc : c.val + 1 ≤ k := c.isLt
    have hmul : (c.val + 1) * (e + 1) ≤ k * (e + 1) := Nat.mul_le_mul_right _ hc
    have hmul' : c.val * (e + 1) + e < k * (e + 1) := by nlinarith
    omega⟩
  have hju := orderEmb_fin_bounds ιu' j
  have hjv := orderEmb_fin_bounds ιv' j
  have hdiv_u : (ιu j).val / (e + 1) = c.val := by
    have hlo : c.val * (e + 1) ≤ (ιu j).val := hju.1
    have hhi : (ιu j).val < (c.val + 1) * (e + 1) := by
      have : (ιu j).val ≤ c.val * (e + 1) + e := hju.2
      nlinarith
    exact Nat.div_eq_of_lt_le hlo hhi
  have hdiv_v : (ιv j).val / (e + 1) = c.val := by
    have hlo : c.val * (e + 1) ≤ (ιv j).val := hjv.1
    have hhi : (ιv j).val < (c.val + 1) * (e + 1) := by
      have : (ιv j).val ≤ c.val * (e + 1) + e := hjv.2
      nlinarith
    exact Nat.div_eq_of_lt_le hlo hhi
  have hval := congrFun hιv j
  simp only [Function.comp_apply, repeatWord_apply] at hval
  have hcu : (⟨(ιu j).val / (e + 1),
      Nat.div_lt_of_lt_mul (Nat.mul_comm k (e + 1) ▸ (ιu j).isLt)⟩ : Fin k) = c :=
    Fin.ext hdiv_u
  have hcv : (⟨(ιv j).val / (e + 1),
      Nat.div_lt_of_lt_mul (Nat.mul_comm k (e + 1) ▸ (ιv j).isLt)⟩ : Fin k) = c :=
    Fin.ext hdiv_v
  rw [hcu, hcv] at hval
  simp only [repeatWord_apply]
  exact hval.symm

/-- The `(e + 1)`-fold repetition code of message length `k` over a finite alphabet `α`
has cardinality `(Fintype.card α) ^ k` (rate `1 / (e + 1)`). -/
theorem ncard_repetitionCode (e k : ℕ) (α : Type*) [Fintype α] :
    (repetitionCode e k α).ncard = (Fintype.card α) ^ k := by
  have hinj : Function.Injective (@repeatWord k α (e + 1)) := by
    intro u v h
    ext c
    let idx : Fin (k * (e + 1)) := ⟨c.val * (e + 1), by
      have hc : c.val + 1 ≤ k := c.isLt
      nlinarith⟩
    have hidx := congrFun h idx
    simp only [repeatWord_apply] at hidx
    have hdiv : idx.val / (e + 1) = c.val := by
      simp only [idx]
      exact Nat.mul_div_cancel c.val (Nat.succ_pos e)
    have hfin : (⟨idx.val / (e + 1),
        Nat.div_lt_of_lt_mul (Nat.mul_comm k (e + 1) ▸ idx.isLt)⟩ : Fin k) = c :=
      Fin.ext hdiv
    rw [hfin] at hidx
    exact hidx
  rw [repetitionCode, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

end Papers.arxiv_1906_07887
