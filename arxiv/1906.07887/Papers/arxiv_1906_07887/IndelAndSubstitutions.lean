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
public import PaperLib.InformationTheory.Coding.Insdel
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1906_07887.DeletionBall
public import Papers.arxiv_1906_07887.VTCodes

import Mathlib.Tactic.Ring

/-!
# General Indel Correction and Modified VT Codes for 1-Insertion, 1-Deletion, and 1-Substitution

This module formalizes Section 4 of Kedar Tatwawadi and Shubham Chandak,
*Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`), verified under
standard Lean axioms:
1. General insertion-deletion (indel) error sequences (`SingleDeletionStep`,
   `SingleInsertionStep`, `HasDelInsSeq`), Levenshtein's general equivalence theorem showing that
   any $s$-deletion code corrects any combination of $s_1$ deletions and $s_2$ insertions with
   $s_1 + s_2 \le s$ (`isDeletionCode_corrects_del_ins`, Lemma 3), and the paper's direct
   overlapping-deletion proof for $s = 1$ (`isEDeletionCode_one_corrects_one_insertion`).
2. Modified binary Varshamov–Tenengolts codes
   $\hat{VT}_a(n) = \{x \in \mathbb{F}_2^n \mid \sum_{i=1}^n i x_i \equiv a \pmod{2n + 1}\}$
   (`vtHatCode`) and their simultaneous correction of:
   - a single deletion (`vtHatCode_single_deletion_unique`, `isEDeletionCode_vtHatCode`),
   - a single insertion (`vtHatCode_single_insertion_unique`, `vtHatInsertDecode`,
     `vtHatInsertDecode_insertAt`), and
   - a single substitution / bit-flip (`vtHatSubSyndrome`, `vtHatSubSyndrome_flipAt_of_eq_one`,
     `vtHatSubSyndrome_flipAt_of_eq_zero`, `vtHatSubDecode`, `vtHatSubDecode_self`,
     `vtHatSubDecode_flipAt`, `vtHatCode_single_substitution_unique`).

## Main declarations

* `SingleDeletionStep`, `SingleInsertionStep`, `HasDelInsSeq`, `HasDelInsSeq.to_hasInsdelSeq`:
  inductive predicates for single-character deletions, insertions, and mixed $(s_1, s_2)$-indel
  sequences.
* `isDeletionCode_corrects_del_ins`: **Lemma 3 (Section 4.1, lines 246–248)** — every
  $s$-deletion error-correcting code corrects any $s_1$ deletions and $s_2$ insertions with
  $s_1 + s_2 \le s$.
* `isEDeletionCode_one_corrects_one_insertion`: **Section 4.1 (lines 251–255)** — direct proof
  that every $1$-deletion error-correcting code corrects $1$ insertion.
* `vtHatCode`, `mem_vtHatCode_iff`: modified VT code $\hat{VT}_a(n)$ modulo $2n + 1$.
* `vtHatCode_single_deletion_unique`, `isEDeletionCode_vtHatCode`: **Section 4.2, item 2** —
  1-deletion uniqueness and error correction for $\hat{VT}_a(n)$.
* `vtHatCode_single_insertion_unique`, `vtHatInsertDecode`, `vtHatInsertDecode_insertAt`:
  **Section 4.2, item 3** — 1-insertion uniqueness and syndrome-check decoder for $\hat{VT}_a(n)$.
* `vtHatSubSyndrome`, `vtHatSubSyndrome_flipAt_of_eq_one`, `vtHatSubSyndrome_flipAt_of_eq_zero`,
  `vtHatSubDecode`, `vtHatSubDecode_self`, `vtHatSubDecode_flipAt`,
  `vtHatCode_single_substitution_unique`: **Section 4.2, item 4** — syndrome formulas and
  explicit 1-substitution decoder for $\hat{VT}_a(n)$.
* `vtHatSub_formula_counterexample`: concrete counterexample ($n = 2, a = 0, x = 00, p = 1$) to
  the typographical formula $S = 2n - p$ in `main.tex:276` for a $0 \to 1$ bit-flip.

## Source correspondence

* `main.tex` (Section 4, lines 242–286):
  * Section 4.1, Lemma 3 (lines 245–248): `HasDelInsSeq`, `HasDelInsSeq.to_hasInsdelSeq`,
    `isDeletionCode_corrects_del_ins`.
  * Section 4.1, $s = 1$ proof (lines 251–255): `isEDeletionCode_one_corrects_one_insertion`.
  * Section 4.2, definition (lines 263–266): `vtHatCode`, `mem_vtHatCode_iff`.
  * Section 4.2, item 2 (line 271): `vtHatCode_single_deletion_unique`,
    `isEDeletionCode_vtHatCode`.
  * Section 4.2, item 3 (line 272): `vtHatCode_single_insertion_unique`, `vtHatInsertDecode`,
    `vtHatInsertDecode_insertAt`.
  * Section 4.2, item 4 (lines 273–284): `vtHatSubSyndrome`,
    `vtHatSubSyndrome_flipAt_of_eq_one`, `vtHatSubSyndrome_flipAt_of_eq_zero`,
    `vtHatSubDecode`, `vtHatSubDecode_self`, `vtHatSubDecode_flipAt`,
    `vtHatCode_single_substitution_unique`, `vtHatSub_formula_counterexample`
    (repaired from the displayed $2n - p$ typo at line 276; see `README.md`).
-/

public section

open PaperLib

namespace Papers.arxiv_1906_07887

/-! ### Section 4.1: General indel error codes -/

/-- A single-character deletion step transforming `u` into `v`. -/
inductive SingleDeletionStep {α : Type*} : List α → List α → Prop
  | delete (a : α) (u : List α) : SingleDeletionStep (a :: u) u
  | cons (a : α) {u v : List α} (h : SingleDeletionStep u v) :
      SingleDeletionStep (a :: u) (a :: v)

/-- A single-character insertion step transforming `u` into `v`. -/
inductive SingleInsertionStep {α : Type*} : List α → List α → Prop
  | insert (a : α) (u : List α) : SingleInsertionStep u (a :: u)
  | cons (a : α) {u v : List α} (h : SingleInsertionStep u v) :
      SingleInsertionStep (a :: u) (a :: v)

theorem SingleDeletionStep.to_singleInsdelStep {α : Type*} {u v : List α}
    (h : SingleDeletionStep u v) : List.SingleInsdelStep u v := by
  induction h with
  | delete a u => exact .delete a u
  | cons a _ ih => exact .cons a ih

theorem SingleInsertionStep.to_singleInsdelStep {α : Type*} {u v : List α}
    (h : SingleInsertionStep u v) : List.SingleInsdelStep u v := by
  induction h with
  | insert a u => exact .insert a u
  | cons a _ ih => exact .cons a ih

/-- `HasDelInsSeq u v s₁ s₂` holds when `u` can transform into `v` through `s₁` single-character
deletions and `s₂` single-character insertions. -/
inductive HasDelInsSeq {α : Type*} : List α → List α → ℕ → ℕ → Prop
  | refl (u : List α) : HasDelInsSeq u u 0 0
  | del {u v w : List α} {s₁ s₂ : ℕ}
      (hstep : SingleDeletionStep u v) (hrest : HasDelInsSeq v w s₁ s₂) :
      HasDelInsSeq u w (s₁ + 1) s₂
  | ins {u v w : List α} {s₁ s₂ : ℕ}
      (hstep : SingleInsertionStep u v) (hrest : HasDelInsSeq v w s₁ s₂) :
      HasDelInsSeq u w s₁ (s₂ + 1)

@[simp]
theorem hasDelInsSeq_zero_zero_iff {α : Type*} {u v : List α} :
    HasDelInsSeq u v 0 0 ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .refl u⟩

/-- Any sequence of `s₁` deletions and `s₂` insertions yields an `(s₁ + s₂)`-step pure
insertion-deletion sequence. -/
theorem HasDelInsSeq.to_hasInsdelSeq {α : Type*} {u v : List α} {s₁ s₂ : ℕ}
    (h : HasDelInsSeq u v s₁ s₂) : List.HasInsdelSeq u v (s₁ + s₂) := by
  induction h with
  | refl u => exact .refl u
  | del hstep _ ih =>
    rw [Nat.add_right_comm]
    exact .step hstep.to_singleInsdelStep ih
  | ins hstep _ ih =>
    rw [← Nat.add_assoc]
    exact .step hstep.to_singleInsdelStep ih

/-- **Lemma 3 (Section 4.1, lines 246–248)**: Any $s$-deletion error-correcting code $C$
(with $s \le n$) can simultaneously correct any $s_1$ deletions and $s_2$ insertions whenever
$s_1 + s_2 \le s$, without knowing $(s_1, s_2)$ in advance. -/
theorem isDeletionCode_corrects_del_ins {n s : ℕ} {α : Type*}
    {C : Set (Fin n → α)} (hs : s ≤ n) (hC : IsEDeletionCode C s)
    {s₁ s₂ s₁' s₂' : ℕ} (hsum : s₁ + s₂ ≤ s) (hsum' : s₁' + s₂' ≤ s)
    {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C) {z : List α}
    (hxz : HasDelInsSeq (List.ofFn x) z s₁ s₂)
    (hyz : HasDelInsSeq (List.ofFn y) z s₁' s₂') :
    x = y := by
  classical
  have hdel : Set.IsDeletionCode C s := (isEDeletionCode_iff_isDeletionCode C hs).mp hC
  have hlcs := (Set.isDeletionCode_iff_lcsLength hs).mp hdel
  by_contra hne
  have h1 := hlcs x hx y hy hne
  have h2 : n ≤ _root_.List.lcsLength (_root_.List.ofFn x) (_root_.List.ofFn y) + s :=
    (List.exists_hasInsdelSeq_le_iff_lcsLength (by simp) (by simp)).mp
      ⟨z, s₁ + s₂, s₁' + s₂', hsum, hsum', hxz.to_hasInsdelSeq, hyz.to_hasInsdelSeq⟩
  omega

private lemma succAbove_comm_of_lt {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) (k : Fin m) :
    i.succAbove ((⟨j.val - 1, by omega⟩ : Fin (m + 1)).succAbove k) =
      j.succAbove ((⟨i.val, by omega⟩ : Fin (m + 1)).succAbove k) := by
  let i' : Fin (m + 1) := ⟨i.val, by omega⟩
  let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
  have hij_val : i.val < j.val := Fin.lt_def.mp hij
  ext
  rcases lt_or_ge k.val i.val with hki | hik
  · have h1 : k.castSucc < j' := Fin.lt_def.mpr (by dsimp [j']; omega)
    have h2 : k.castSucc < i' := Fin.lt_def.mpr (by dsimp [i']; omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    have h3 : k.castSucc.castSucc < i :=
      Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have h4 : k.castSucc.castSucc < j :=
      Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succAbove_of_castSucc_lt _ _ h4]
  · rcases lt_or_ge k.val j'.val with hkj | hjk
    · have h1 : k.castSucc < j' := Fin.lt_def.mpr hkj
      have h2 : i' ≤ k.castSucc := Fin.le_def.mpr (by dsimp [i']; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      have h3 : i ≤ k.castSucc.castSucc :=
        Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
      have h4 : k.succ.castSucc < j := by
        refine Fin.lt_def.mpr ?_
        simp only [Fin.val_castSucc, Fin.val_succ]
        dsimp [j'] at hkj
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ h3, Fin.succAbove_of_castSucc_lt _ _ h4]
      simp only [Fin.val_succ, Fin.val_castSucc]
    · have h1 : j' ≤ k.castSucc := Fin.le_def.mpr hjk
      have h2 : i' ≤ k.castSucc := Fin.le_def.mpr (by dsimp [i', j'] at *; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      have h3 : i ≤ k.succ.castSucc :=
        Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have h4 : j ≤ k.succ.castSucc := by
        refine Fin.le_def.mpr ?_
        simp only [Fin.val_castSucc, Fin.val_succ]
        dsimp [j'] at hjk
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ h3, Fin.succAbove_of_le_castSucc _ _ h4]

private lemma deleteAt_comm_of_lt {m : ℕ} {α : Type*} (z : Fin (m + 2) → α)
    {i j : Fin (m + 2)} (hij : i < j) :
    TauCeti.deleteAt (TauCeti.deleteAt z i) ⟨j.val - 1, by omega⟩ =
      TauCeti.deleteAt (TauCeti.deleteAt z j) ⟨i.val, by omega⟩ := by
  ext k
  simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, succAbove_comm_of_lt hij k]

private lemma isEDeletionCode_one_corrects_one_insertion_of_lt {n : ℕ} {α : Type*}
    {C : Set (Fin n → α)} (hC : IsEDeletionCode C 1)
    {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C)
    {i j : Fin (n + 1)} {a b : α} (hij : i < j)
    (hins : insertAt x i a = insertAt y j b) :
    x = y := by
  have hij_val : i.val < j.val := Fin.lt_def.mp hij
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let i' : Fin (m + 1) := ⟨i.val, by omega⟩
  let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
  have hdel_eq : TauCeti.deleteAt x j' = TauCeti.deleteAt y i' := by
    calc TauCeti.deleteAt x j'
      _ = TauCeti.deleteAt (TauCeti.deleteAt (insertAt x i a) i) j' := by rw [deleteAt_insertAt]
      _ = TauCeti.deleteAt (TauCeti.deleteAt (insertAt y j b) i) j' := by rw [hins]
      _ = TauCeti.deleteAt (TauCeti.deleteAt (insertAt y j b) j) i' :=
          deleteAt_comm_of_lt (insertAt y j b) hij
      _ = TauCeti.deleteAt y i' := by rw [deleteAt_insertAt]
  by_contra hne
  have hdisj := (isEDeletionCode_def C 1).mp hC x hx y hy hne
  have hx_mem : TauCeti.deleteAt x j' ∈ deletionBall x 1 := by
    rw [deletionBall_one_eq_range]
    exact ⟨j', rfl⟩
  have hy_mem : TauCeti.deleteAt x j' ∈ deletionBall y 1 := by
    rw [hdel_eq, deletionBall_one_eq_range]
    exact ⟨i', rfl⟩
  exact Set.disjoint_left.mp hdisj hx_mem hy_mem

/-- **Section 4.1 (lines 251–255)**: Direct proof that any $1$-deletion error-correcting code $C$
corrects a single insertion error: if inserting symbols at positions $i$ and $j$ into $x, y \in C$
yields the same $(n + 1)$-word, then deleting both $i$ and $j$ produces a common $(n - 1)$-word in
$D_1(x) \cap D_1(y)$ when $i \ne j$, forcing $x = y$. -/
theorem isEDeletionCode_one_corrects_one_insertion {n : ℕ} {α : Type*}
    {C : Set (Fin n → α)} (hC : IsEDeletionCode C 1)
    {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C)
    {i j : Fin (n + 1)} {a b : α} (hins : insertAt x i a = insertAt y j b) :
    x = y := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact isEDeletionCode_one_corrects_one_insertion_of_lt hC hx hy hlt hins
  · calc x = TauCeti.deleteAt (insertAt x i a) i := (deleteAt_insertAt x i a).symm
      _ = TauCeti.deleteAt (insertAt y i b) i := by rw [hins]
      _ = y := deleteAt_insertAt y i b
  · exact (isEDeletionCode_one_corrects_one_insertion_of_lt hC hy hx hgt hins.symm).symm

/-! ### Section 4.2: Modified VT codes $\hat{VT}_a(n)$ -/

/-- **Section 4.2 (lines 263–266)**: Modified binary Varshamov–Tenengolts code
$\hat{VT}_a(n) = \{x \in \mathbb{F}_2^n \mid \sum_{i=1}^n i x_i \equiv a \pmod{2n + 1}\}$. -/
def vtHatCode (n : ℕ) (a : ZMod (2 * n + 1)) : Set (Fin n → ZMod 2) :=
  {x | (TauCeti.vtSyndrome 1 x : ZMod (2 * n + 1)) = a}

@[simp]
theorem mem_vtHatCode_iff (n : ℕ) (a : ZMod (2 * n + 1)) (x : Fin n → ZMod 2) :
    x ∈ vtHatCode n a ↔ (TauCeti.vtSyndrome 1 x : ZMod (2 * n + 1)) = a :=
  Iff.rfl

private lemma vtSyndrome_sub_bounds_of_deleteAt_eq_of_le {m : ℕ}
    {x x' : Fin (m + 1) → ZMod 2} {d₁ d₂ : Fin (m + 1)} (hd : d₁ ≤ d₂)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    -(m + 1 : ℤ) ≤ (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) ∧
      (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) ≤ 2 * m + 1 := by
  rw [TauCeti.vtSyndrome_one_eq, TauCeti.vtSyndrome_one_eq]
  push_cast
  rw [Fin.sum_univ_succAbove (fun i : Fin (m + 1) ↦ ((i.val + 1 : ℤ) * ((x i).val : ℤ))) d₁,
    Fin.sum_univ_succAbove (fun i : Fin (m + 1) ↦ ((i.val + 1 : ℤ) * ((x' i).val : ℤ))) d₂]
  have hy : ∀ j : Fin m, ((x (d₁.succAbove j)).val : ℤ) = ((x' (d₂.succAbove j)).val : ℤ) := by
    intro j
    have hj := congrFun hdel j
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hj
    rw [hj]
  let term (j : Fin m) : ℤ :=
    ((d₁.succAbove j).val + 1 : ℤ) * ((x (d₁.succAbove j)).val : ℤ) -
      ((d₂.succAbove j).val + 1 : ℤ) * ((x' (d₂.succAbove j)).val : ℤ)
  have hterm : ∀ j : Fin m, 0 ≤ term j ∧ term j ≤ 1 := by
    intro j
    dsimp only [term]
    rw [hy j]
    have hv0 : (0 : ℤ) ≤ ((x' (d₂.succAbove j)).val : ℤ) := Int.natCast_nonneg _
    have hv1 : ((x' (d₂.succAbove j)).val : ℤ) ≤ 1 := by
      have := ZMod.val_lt (x' (d₂.succAbove j))
      omega
    have hidx : (d₂.succAbove j).val ≤ (d₁.succAbove j).val ∧
        (d₁.succAbove j).val ≤ (d₂.succAbove j).val + 1 := by
      by_cases hjd2 : j.castSucc < d₂
      · have h2 : (d₂.succAbove j).val = j.val := by
          rw [Fin.succAbove_of_castSucc_lt _ _ hjd2, Fin.val_castSucc]
        by_cases hjd1 : j.castSucc < d₁
        · have h1 : (d₁.succAbove j).val = j.val := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hjd1, Fin.val_castSucc]
          omega
        · rw [not_lt] at hjd1
          have h1 : (d₁.succAbove j).val = j.val + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ hjd1, Fin.val_succ]
          omega
      · rw [not_lt] at hjd2
        have h1 : (d₁.succAbove j).val = j.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (hd.trans hjd2), Fin.val_succ]
        have h2 : (d₂.succAbove j).val = j.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ hjd2, Fin.val_succ]
        omega
    have hdiff : ((d₁.succAbove j).val + 1 : ℤ) * ((x' (d₂.succAbove j)).val : ℤ) -
        ((d₂.succAbove j).val + 1 : ℤ) * ((x' (d₂.succAbove j)).val : ℤ) =
        (((d₁.succAbove j).val : ℤ) - ((d₂.succAbove j).val : ℤ)) *
          ((x' (d₂.succAbove j)).val : ℤ) := by
      ring
    rw [hdiff]
    exact ⟨mul_nonneg (by omega) hv0, by nlinarith⟩
  have hsum_lo : (0 : ℤ) ≤ ∑ j : Fin m, term j :=
    Finset.sum_nonneg fun j _ ↦ (hterm j).1
  have hsum_hi : (∑ j : Fin m, term j) ≤ m := by
    calc ∑ j : Fin m, term j
      _ ≤ ∑ _ : Fin m, (1 : ℤ) := Finset.sum_le_sum fun j _ ↦ (hterm j).2
      _ = m := by simp
  dsimp only [term] at hsum_lo hsum_hi
  rw [Finset.sum_sub_distrib] at hsum_lo hsum_hi
  have hd1_lo : (0 : ℤ) ≤ (d₁.val + 1 : ℤ) * ((x d₁).val : ℤ) :=
    mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hd1_hi : (d₁.val + 1 : ℤ) * ((x d₁).val : ℤ) ≤ m + 1 := by
    have hd1 : d₁.val < m + 1 := d₁.isLt
    have hv : ((x d₁).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x d₁); omega
    nlinarith
  have hd2_lo : (0 : ℤ) ≤ (d₂.val + 1 : ℤ) * ((x' d₂).val : ℤ) :=
    mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hd2_hi : (d₂.val + 1 : ℤ) * ((x' d₂).val : ℤ) ≤ m + 1 := by
    have hd2 : d₂.val < m + 1 := d₂.isLt
    have hv : ((x' d₂).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x' d₂); omega
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma vtSyndrome_eq_of_deleteAt_eq_of_mod {n : ℕ} {x x' : Fin n → ZMod 2}
    (hmod : (TauCeti.vtSyndrome 1 x : ZMod (2 * n + 1)) =
      (TauCeti.vtSyndrome 1 x' : ZMod (2 * n + 1)))
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    TauCeti.vtSyndrome 1 x = TauCeti.vtSyndrome 1 x' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d₁.pos.ne'
  have hbounds : -(2 * m + 1 : ℤ) ≤ (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) ∧
      (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) ≤ 2 * m + 1 := by
    rcases le_total d₁ d₂ with hd | hd
    · have h := vtSyndrome_sub_bounds_of_deleteAt_eq_of_le hd hdel
      omega
    · have h := vtSyndrome_sub_bounds_of_deleteAt_eq_of_le hd hdel.symm
      omega
  rw [← sub_eq_zero] at hmod
  have hcast :
      (((TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) : ℤ) :
        ZMod (2 * (m + 1) + 1)) = 0 := by
    push_cast
    exact hmod
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  push_cast at hk
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  have hdiff0 : (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) = 0 := by
    simp [hk, hk0]
  omega

/-- **Section 4.2, item 2 (line 271)**: Taking modulus $2n + 1 \ge n + 1$ preserves 1-deletion
uniqueness: if two words in $\hat{VT}_a(n)$ agree after one deletion each, they are equal. -/
theorem vtHatCode_single_deletion_unique {n : ℕ} {a : ZMod (2 * n + 1)}
    {x x' : Fin n → ZMod 2} (hx : x ∈ vtHatCode n a) (hx' : x' ∈ vtHatCode n a)
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    x = x' := by
  rw [mem_vtHatCode_iff] at hx hx'
  have hsyn : TauCeti.vtSyndrome 1 x = TauCeti.vtSyndrome 1 x' :=
    vtSyndrome_eq_of_deleteAt_eq_of_mod (hx.trans hx'.symm) hdel
  let a₀ : ZMod (n + 1) := (TauCeti.vtSyndrome 1 x : ZMod (n + 1))
  have hx0 : x ∈ TauCeti.vtCode n a₀ := rfl
  have hx'0 : x' ∈ TauCeti.vtCode n a₀ := by
    rw [TauCeti.mem_vtCode_iff, ← hsyn]
  exact TauCeti.vtCode_single_deletion_unique hx0 hx'0 hdel

/-- **Section 4.2, item 2 (line 271)**: The modified VT code $\hat{VT}_a(n)$ is a $1$-deletion
error-correcting code for every $n$ and $a \in \mathbb{Z}/(2n + 1)\mathbb{Z}$. -/
theorem isEDeletionCode_vtHatCode (n : ℕ) (a : ZMod (2 * n + 1)) :
    IsEDeletionCode (vtHatCode n a) 1 := by
  cases n with
  | zero =>
    rw [isEDeletionCode_def]
    intro u _ v _ hne
    exact absurd (Subsingleton.elim u v) hne
  | succ m =>
    rw [isEDeletionCode_def]
    intro x hx y hy hne
    rw [Set.disjoint_left]
    intro z hxz hyz
    rw [deletionBall_one_eq_range] at hxz hyz
    obtain ⟨d₁, rfl⟩ := hxz
    obtain ⟨d₂, hd₂⟩ := hyz
    exact hne (vtHatCode_single_deletion_unique hx hy hd₂.symm)

/-- **Section 4.2, item 3 (line 272)**: Uniqueness of 1-insertion correction in $\hat{VT}_a(n)$:
if two words in $\hat{VT}_a(n)$ yield the same $(n + 1)$-word after one insertion each, they are
equal. -/
theorem vtHatCode_single_insertion_unique {n : ℕ} {a : ZMod (2 * n + 1)}
    {x x' : Fin n → ZMod 2} (hx : x ∈ vtHatCode n a) (hx' : x' ∈ vtHatCode n a)
    {i j : Fin (n + 1)} {b b' : ZMod 2}
    (hins : insertAt x i b = insertAt x' j b') :
    x = x' :=
  isEDeletionCode_one_corrects_one_insertion (isEDeletionCode_vtHatCode n a) hx hx' hins

/-- **Section 4.2, item 3 (line 272)**: Explicit 1-insertion decoder for $\hat{VT}_a(n)$
searching candidate deletion positions $i \in \{0, \dots, n\}$ for a descendant satisfying the
$\hat{VT}_a(n)$ syndrome check modulo $2n + 1$. -/
def vtHatInsertDecode (n : ℕ) (a : ZMod (2 * n + 1)) (y : Fin (n + 1) → ZMod 2) :
    Fin n → ZMod 2 :=
  let pred : Fin (n + 1) → Bool := fun i ↦
    decide ((TauCeti.vtSyndrome 1 (TauCeti.deleteAt y i) : ZMod (2 * n + 1)) = a)
  match (List.finRange (n + 1)).find? pred with
  | some i => TauCeti.deleteAt y i
  | none => TauCeti.deleteAt y 0

/-- **Section 4.2, item 3 (line 272)**: `vtHatInsertDecode` uniquely recovers any codeword
`x ∈ vtHatCode n a` after inserting any bit `b` at any position `i`. -/
theorem vtHatInsertDecode_insertAt {n : ℕ} {a : ZMod (2 * n + 1)}
    {x : Fin n → ZMod 2} (hx : x ∈ vtHatCode n a) (i : Fin (n + 1)) (b : ZMod 2) :
    vtHatInsertDecode n a (insertAt x i b) = x := by
  let y := insertAt x i b
  let pred : Fin (n + 1) → Bool := fun j ↦
    decide ((TauCeti.vtSyndrome 1 (TauCeti.deleteAt y j) : ZMod (2 * n + 1)) = a)
  have hpi : pred i = true := by
    simp only [pred, y, deleteAt_insertAt, decide_eq_true_eq]
    exact hx
  cases hfind : (List.finRange (n + 1)).find? pred with
  | none =>
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    rw [hpi] at hnone
    exact absurd hnone (by decide)
  | some j =>
    have hpj : pred j = true := List.find?_some hfind
    have hj_mem : TauCeti.deleteAt y j ∈ vtHatCode n a := by
      rw [mem_vtHatCode_iff]
      exact of_decide_eq_true hpj
    have hdec : vtHatInsertDecode n a y = TauCeti.deleteAt y j := by
      simp [vtHatInsertDecode, pred, hfind]
    rw [hdec]
    have hins : insertAt (TauCeti.deleteAt y j) j (y j) = insertAt x i b := by
      rw [insertAt_deleteAt]
    exact vtHatCode_single_insertion_unique hj_mem hx hins

/-- **Section 4.2, item 4 (lines 275, 281)**: Substitution syndrome
$S = a - \sum_{i=1}^n i \hat{x}_i \pmod{2n + 1}$ for $\hat{VT}_a(n)$. -/
def vtHatSubSyndrome (n : ℕ) (a : ZMod (2 * n + 1)) (y : Fin n → ZMod 2) :
    ZMod (2 * n + 1) :=
  a - (TauCeti.vtSyndrome 1 y : ZMod (2 * n + 1))

/-- **Section 4.2, item 4 (lines 279–283)**: A single $1 \to 0$ bit-flip at 0-indexed position
`p` (1-indexed $p + 1 \in [1, n]$) in `x ∈ vtHatCode n a` yields syndrome
$S \equiv p + 1 \pmod{2n + 1}$ with representative `p.val + 1 ∈ [1, n]`. -/
theorem vtHatSubSyndrome_flipAt_of_eq_one {n : ℕ} {a : ZMod (2 * n + 1)}
    {x : Fin n → ZMod 2} (hx : x ∈ vtHatCode n a) {p : Fin n} (hp : x p = 1) :
    vtHatSubSyndrome n a (TauCeti.flipAt x p) = ((p.val + 1 : ℕ) : ZMod (2 * n + 1)) ∧
      (vtHatSubSyndrome n a (TauCeti.flipAt x p)).val = p.val + 1 := by
  have hdiff := TauCeti.vtSyndrome_flipAt_sub x p
  rw [hp] at hdiff
  have hv1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  rw [hv1] at hdiff
  have hnat : TauCeti.vtSyndrome 1 x =
      TauCeti.vtSyndrome 1 (TauCeti.flipAt x p) + (p.val + 1) := by
    omega
  rw [mem_vtHatCode_iff] at hx
  have hsyn : vtHatSubSyndrome n a (TauCeti.flipAt x p) =
      ((p.val + 1 : ℕ) : ZMod (2 * n + 1)) := by
    rw [vtHatSubSyndrome, ← hx, hnat]
    push_cast
    ring
  refine ⟨hsyn, ?_⟩
  have hlt : p.val + 1 < 2 * n + 1 := by have := p.isLt; omega
  rw [hsyn, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- **Section 4.2, item 4 (lines 273–277, corrected from $2n - p$)**: A single $0 \to 1$ bit-flip
at 0-indexed position `p` (1-indexed $p + 1 \in [1, n]$) in `x ∈ vtHatCode n a` yields syndrome
$S \equiv 2n + 1 - (p + 1) \pmod{2n + 1}$ with representative `2 * n - p.val ∈ [n + 1, 2 * n]`. -/
theorem vtHatSubSyndrome_flipAt_of_eq_zero {n : ℕ} {a : ZMod (2 * n + 1)}
    {x : Fin n → ZMod 2} (hx : x ∈ vtHatCode n a) {p : Fin n} (hp : x p = 0) :
    vtHatSubSyndrome n a (TauCeti.flipAt x p) =
        ((2 * n + 1 - (p.val + 1) : ℕ) : ZMod (2 * n + 1)) ∧
      (vtHatSubSyndrome n a (TauCeti.flipAt x p)).val = 2 * n - p.val := by
  have hdiff := TauCeti.vtSyndrome_flipAt_sub x p
  rw [hp] at hdiff
  have hv0 : ((0 : ZMod 2).val : ℤ) = 0 := rfl
  rw [hv0] at hdiff
  have hnat : TauCeti.vtSyndrome 1 (TauCeti.flipAt x p) =
      TauCeti.vtSyndrome 1 x + (p.val + 1) := by
    omega
  rw [mem_vtHatCode_iff] at hx
  have hle : p.val + 1 ≤ 2 * n + 1 := by have := p.isLt; omega
  have hsub_add : (2 * n + 1 - (p.val + 1)) + (p.val + 1) = 2 * n + 1 :=
    Nat.sub_add_cancel hle
  have hcast_zero : (((2 * n + 1 - (p.val + 1) : ℕ) : ZMod (2 * n + 1)) +
      ((p.val + 1 : ℕ) : ZMod (2 * n + 1))) = 0 := by
    norm_cast
    rw [hsub_add]
    exact ZMod.natCast_self (2 * n + 1)
  have hsyn : vtHatSubSyndrome n a (TauCeti.flipAt x p) =
      ((2 * n + 1 - (p.val + 1) : ℕ) : ZMod (2 * n + 1)) := by
    rw [vtHatSubSyndrome, ← hx, hnat, Nat.cast_add]
    linear_combination -hcast_zero
  refine ⟨hsyn, ?_⟩
  have hlt : 2 * n + 1 - (p.val + 1) < 2 * n + 1 := by have := p.isLt; omega
  rw [hsyn, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

/-- **Section 4.2, item 4 (lines 273–284)**: Explicit 1-substitution decoder for $\hat{VT}_a(n)$:
if $S = 0$, return $y$; if $1 \le S \le n$, flip position $S - 1$ ($1 \to 0$ error); otherwise
($n + 1 \le S \le 2n$), flip position $2n - S$ ($0 \to 1$ error). -/
def vtHatSubDecode (n : ℕ) (a : ZMod (2 * n + 1)) (y : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  let s := (vtHatSubSyndrome n a y).val
  if h0 : s = 0 then
    y
  else if h1 : s ≤ n then
    TauCeti.flipAt y ⟨s - 1, by omega⟩
  else
    TauCeti.flipAt y ⟨2 * n - s, by have := ZMod.val_lt (vtHatSubSyndrome n a y); omega⟩

/-- `vtHatSubDecode` leaves every codeword `x ∈ vtHatCode n a` unchanged. -/
theorem vtHatSubDecode_self {n : ℕ} {a : ZMod (2 * n + 1)} {x : Fin n → ZMod 2}
    (hx : x ∈ vtHatCode n a) :
    vtHatSubDecode n a x = x := by
  rw [mem_vtHatCode_iff] at hx
  have hs0 : vtHatSubSyndrome n a x = 0 := by
    rw [vtHatSubSyndrome, hx, sub_self]
  simp [vtHatSubDecode, hs0]

/-- **Section 4.2, item 4 (line 284)**: `vtHatSubDecode` recovers any codeword
`x ∈ vtHatCode n a` after a single bit-flip at any position `p : Fin n`. -/
theorem vtHatSubDecode_flipAt {n : ℕ} {a : ZMod (2 * n + 1)} {x : Fin n → ZMod 2}
    (hx : x ∈ vtHatCode n a) (p : Fin n) :
    vtHatSubDecode n a (TauCeti.flipAt x p) = x := by
  have hp_lt : p.val < n := p.isLt
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (x p) with hp0 | hp1
  · obtain ⟨_, hsval⟩ := vtHatSubSyndrome_flipAt_of_eq_zero hx hp0
    dsimp only [vtHatSubDecode]
    split_ifs with hzero hle
    · omega
    · omega
    · have hp_eq : (⟨2 * n - (vtHatSubSyndrome n a (TauCeti.flipAt x p)).val,
          by omega⟩ : Fin n) = p :=
        Fin.ext (by dsimp; omega)
      rw [hp_eq, TauCeti.flipAt_flipAt]
  · obtain ⟨_, hsval⟩ := vtHatSubSyndrome_flipAt_of_eq_one hx hp1
    dsimp only [vtHatSubDecode]
    split_ifs with hzero hle
    · omega
    · have hp_eq : (⟨(vtHatSubSyndrome n a (TauCeti.flipAt x p)).val - 1,
          by omega⟩ : Fin n) = p :=
        Fin.ext (by dsimp; omega)
      rw [hp_eq, TauCeti.flipAt_flipAt]
    · omega

/-- **Section 4.2, item 4 (line 284)**: Uniqueness of 1-substitution correction in
$\hat{VT}_a(n)$: distinct codewords have disjoint Hamming balls of radius $1$. -/
theorem vtHatCode_single_substitution_unique {n : ℕ} {a : ZMod (2 * n + 1)}
    {x x' : Fin n → ZMod 2} (hx : x ∈ vtHatCode n a) (hx' : x' ∈ vtHatCode n a)
    {y : Fin n → ZMod 2}
    (hy : y = x ∨ ∃ p : Fin n, y = TauCeti.flipAt x p)
    (hy' : y = x' ∨ ∃ q : Fin n, y = TauCeti.flipAt x' q) :
    x = x' := by
  have h1 : vtHatSubDecode n a y = x := by
    rcases hy with rfl | ⟨p, rfl⟩
    · exact vtHatSubDecode_self hx
    · exact vtHatSubDecode_flipAt hx p
  have h2 : vtHatSubDecode n a y = x' := by
    rcases hy' with rfl | ⟨q, rfl⟩
    · exact vtHatSubDecode_self hx'
    · exact vtHatSubDecode_flipAt hx' q
  exact h1.symm.trans h2

/-- **Source erratum counterexample (`main.tex`, Section 4.2, line 276)**: For $n = 2$, $a = 0$,
$x = (0, 0) \in \hat{VT}_0(2)$, and a $0 \to 1$ bit-flip at 1-indexed position $p = 1$ (0-indexed
`p = 0`), the true syndrome modulo $2n + 1 = 5$ is $S = 2n + 1 - 1 = 4$, whereas the formula
$S = 2n - p$ in line 276 evaluates to $2 \cdot 2 - 1 = 3 \not\equiv 4 \pmod 5$. -/
theorem vtHatSub_formula_counterexample :
    vtHatSubSyndrome 2 0 (TauCeti.flipAt (![0, 0] : Fin 2 → ZMod 2) 0) = 4 ∧
      ((2 * 2 - 1 : ℕ) : ZMod 5) = 3 ∧
      (4 : ZMod 5) ≠ 3 := by
  decide

end Papers.arxiv_1906_07887
