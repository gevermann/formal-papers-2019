module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "The Scott model of PCF in
   univalent type theory", arXiv:1904.09810 (v4), https://arxiv.org/abs/1904.09810. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_1904_09810.DomainTheory

/-!
# Constructive Issues with Partiality and the Flat Poset

This module formalizes the flat poset `Flat α` (`α_⊥ ≃ α ⊕ PUnit`) and proves constructively
(without classical axioms) that assuming `0`-directed completeness of `Flat ℕ` (`ℕ_⊥`) implies
Bishop's Limited Principle of Omniscience (`LPO`).

## Main declarations

* `Papers.arxiv_1904_09810.Flat`: the flat pointed poset adding a fresh bottom element `bot`
  below pairwise incomparable elements `of a`.
* `Papers.arxiv_1904_09810.Flat.equivSum`: canonical equivalence `Flat α ≃ α ⊕ PUnit`.
* `Papers.arxiv_1904_09810.LPO` and `Papers.arxiv_1904_09810.LPOProp`: type-valued and
  `Prop`-valued formulations of Bishop's Limited Principle of Omniscience.
* `Papers.arxiv_1904_09810.lpoOfIsDirectedCompleteFlatNat`,
  `Papers.arxiv_1904_09810.lpoOfDirectedCompleteFlatNat`,
  `Papers.arxiv_1904_09810.lpoProp_of_isDirectedComplete_flatNat`, and
  `Papers.arxiv_1904_09810.lpoProp_of_directedComplete_flatNat`: `0`-directed completeness of
  `Flat ℕ` implies `LPO` and `LPOProp`.

## Source correspondence

Formalizes Section 3 (`arxiv.tex:662-734`) of Tom de Jong,
*The Scott model of PCF in univalent type theory* (`arXiv:1904.09810v4`):

* Flat poset `\mathbb{N}_\bot \equiv (\mathbb{N} + \mathbf{1}, \leq_\bot)`:
  `Papers.arxiv_1904_09810.Flat`, `Papers.arxiv_1904_09810.Flat.equivSum`,
  `Papers.arxiv_1904_09810.Flat.instPartialOrder`,
  `Papers.arxiv_1904_09810.Flat.instOrderBot`.
* Equation `(LPO)` (`arxiv.tex:698`): `Papers.arxiv_1904_09810.LPO`,
  `Papers.arxiv_1904_09810.LPOProp`.
* Lemma 17 (`arxiv.tex:704`, directed completeness of `\mathbb{N}_\bot` implies LPO):
  `Papers.arxiv_1904_09810.lpoOfIsDirectedCompleteFlatNat`,
  `Papers.arxiv_1904_09810.lpoOfDirectedCompleteFlatNat`,
  `Papers.arxiv_1904_09810.lpoProp_of_isDirectedComplete_flatNat`,
  `Papers.arxiv_1904_09810.lpoProp_of_directedComplete_flatNat`.
-/

@[expose] public section

namespace Papers.arxiv_1904_09810

/-! ### The flat pointed poset -/

/-- The flat pointed poset `Flat α`, adjoining a least element `bot` to pairwise incomparable
elements `of a` for `a : α`. -/
inductive Flat.{u} (α : Type u) : Type u
  /-- The adjoined least element `⊥`. -/
  | bot : Flat α
  /-- Inclusion of an element of `α` into `Flat α`. -/
  | of (a : α) : Flat α
  deriving DecidableEq

namespace Flat

section Basic

universe u
variable {α : Type u}

/-- Canonical equivalence between `Flat α` and `α ⊕ PUnit`, matching the representation
`α_⊥ ≡ α + 1`. -/
def equivSum : Flat α ≃ α ⊕ PUnit where
  toFun
    | .bot => .inr PUnit.unit
    | .of a => .inl a
  invFun
    | .inl a => .of a
    | .inr _ => .bot
  left_inv x := by cases x <;> rfl
  right_inv s := by
    cases s with
    | inl _ => rfl
    | inr u => cases u; rfl

@[simp]
theorem equivSum_bot : equivSum (.bot : Flat α) = .inr PUnit.unit :=
  rfl

@[simp]
theorem equivSum_of (a : α) : equivSum (.of a : Flat α) = .inl a :=
  rfl

@[simp]
theorem equivSum_symm_inl (a : α) : equivSum.symm (.inl a : α ⊕ PUnit) = .of a :=
  rfl

@[simp]
theorem equivSum_symm_inr (u : PUnit) : equivSum.symm (.inr u : α ⊕ PUnit) = .bot :=
  rfl

/-- Underlying relation of the flat partial order on `Flat α`. -/
def Le : Flat α → Flat α → Prop
  | .bot, _ => True
  | .of _, .bot => False
  | .of a, .of b => a = b

private theorem le_refl' (x : Flat α) : Le x x := by
  cases x <;> trivial

private theorem le_trans' {x y z : Flat α} (hxy : Le x y) (hyz : Le y z) : Le x z := by
  cases x with
  | bot => trivial
  | of a =>
    cases y with
    | bot => exact False.elim hxy
    | of b =>
      cases z with
      | bot => exact False.elim hyz
      | of c => exact hxy.trans hyz

private theorem le_antisymm' {x y : Flat α} (hxy : Le x y) (hyx : Le y x) : x = y := by
  cases x with
  | bot =>
    cases y with
    | bot => rfl
    | of _ => exact False.elim hyx
  | of a =>
    cases y with
    | bot => exact False.elim hxy
    | of b => exact congrArg Flat.of hxy

/-- The flat partial order on `Flat α`: `bot` is below every element, and `of a ≤ of b` iff
`a = b`. -/
instance instPartialOrder : PartialOrder (Flat α) where
  le := Le
  le_refl := by exact le_refl'
  le_trans _ _ _ := by exact le_trans'
  le_antisymm _ _ := by exact le_antisymm'

/-- `Flat.bot` is the least element of `Flat α`. -/
instance instOrderBot : OrderBot (Flat α) where
  bot := .bot
  bot_le _ := trivial

@[simp]
theorem bot_eq : (⊥ : Flat α) = .bot :=
  rfl

@[simp]
theorem bot_le' (x : Flat α) : (.bot : Flat α) ≤ x :=
  trivial

@[simp]
theorem of_le_of_iff {a b : α} : (.of a : Flat α) ≤ .of b ↔ a = b :=
  Iff.rfl

/-- An element `Flat.of a` never lies below `Flat.bot`. -/
theorem not_of_le_bot (a : α) : ¬ ((.of a : Flat α) ≤ .bot) :=
  id

@[simp]
theorem le_bot_iff {x : Flat α} : x ≤ (.bot : Flat α) ↔ x = .bot :=
  match x with
  | .bot => ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  | .of _ => ⟨fun h ↦ False.elim h, fun h ↦ by cases h⟩

end Basic

end Flat

/-! ### Bishop's Limited Principle of Omniscience and `Flat ℕ` -/

/-- Bishop's Limited Principle of Omniscience (type-valued formulation): for every binary
sequence `α : ℕ → Fin 2`, either `α n = 0` for all `n` or there is an explicit `k` with
`α k = 1`. -/
def LPO : Type :=
  ∀ α : ℕ → Fin 2, PLift (∀ n : ℕ, α n = 0) ⊕ { k : ℕ // α k = 1 }

/-- Propositional (`Prop`-valued) formulation of Bishop's Limited Principle of Omniscience. -/
def LPOProp : Prop :=
  ∀ α : ℕ → Fin 2, (∀ n : ℕ, α n = 0) ∨ (∃ k : ℕ, α k = 1)

theorem lpoProp_def :
    LPOProp ↔ ∀ α : ℕ → Fin 2, (∀ n : ℕ, α n = 0) ∨ (∃ k : ℕ, α k = 1) :=
  Iff.rfl

/-- Constructive case split on `x : Fin 2` into `x = 0` or `x = 1`. -/
private def fin2Cases (x : Fin 2) : PLift (x = 0) ⊕ PLift (x = 1) :=
  match x with
  | ⟨0, _⟩ => .inl ⟨rfl⟩
  | ⟨1, _⟩ => .inr ⟨rfl⟩

private theorem zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 :=
  fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)

private theorem flat_of_inj {α : Type*} {a b : α} (h : (Flat.of a : Flat α) = .of b) : a = b :=
  match h with
  | rfl => rfl

/-- Step Combinator for `firstOneSeq`. -/
private def firstOneStep (α : ℕ → Fin 2) (n : ℕ) : Flat ℕ → Flat ℕ
  | .of k => .of k
  | .bot =>
    match fin2Cases (α n) with
    | .inl _ => .bot
    | .inr _ => .of n

/-- Constructive search sequence `β : ℕ → Flat ℕ` returning `Flat.of k` for the least `k ≤ n`
with `α k = 1`, or `Flat.bot` if no such `k ≤ n` exists. -/
private def firstOneSeq (α : ℕ → Fin 2) : ℕ → Flat ℕ
  | 0 => firstOneStep α 0 .bot
  | n + 1 => firstOneStep α (n + 1) (firstOneSeq α n)

private theorem le_firstOneStep (α : ℕ → Fin 2) (n : ℕ) : ∀ x : Flat ℕ, x ≤ firstOneStep α n x
  | .bot => Flat.bot_le' _
  | .of _ => le_rfl

private theorem firstOneSeq_step_le (α : ℕ → Fin 2) (n : ℕ) :
    firstOneSeq α n ≤ firstOneSeq α (n + 1) :=
  le_firstOneStep α (n + 1) (firstOneSeq α n)

private theorem monotone_firstOneSeq (α : ℕ → Fin 2) : Monotone (firstOneSeq α) := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (firstOneSeq_step_le α m)

private theorem nat_le_add_right : ∀ a b : ℕ, a ≤ a + b
  | _, 0 => Nat.le.refl
  | a, b + 1 => Nat.le.step (nat_le_add_right a b)

private theorem nat_le_add_left (a b : ℕ) : a ≤ b + a := by
  induction b with
  | zero => exact (Nat.zero_add a).symm ▸ Nat.le.refl
  | succ m ih => exact (Nat.succ_add m a).symm ▸ Nat.le.step ih

private theorem isDirectedFamily_firstOneSeq (α : ℕ → Fin 2) :
    IsDirectedFamily (firstOneSeq α) :=
  ⟨⟨0⟩, fun i j ↦
    ⟨i + j,
     monotone_firstOneSeq α (nat_le_add_right i j),
     monotone_firstOneSeq α (nat_le_add_left j i)⟩⟩

private theorem alpha_eq_one_of_firstOneStep_bot (α : ℕ → Fin 2) (n k : ℕ)
    (h : firstOneStep α n .bot = .of k) : α k = 1 :=
  match hc : fin2Cases (α n) with
  | .inl _ => by
    have hbot : firstOneStep α n .bot = .bot :=
      congrArg (fun s ↦ match s with | .inl _ => Flat.bot | .inr _ => Flat.of n) hc
    have hbad : Flat.bot = Flat.of k := hbot.symm.trans h
    cases hbad
  | .inr h1 => by
    have hof : firstOneStep α n .bot = .of n :=
      congrArg (fun s ↦ match s with | .inl _ => Flat.bot | .inr _ => Flat.of n) hc
    have hnk : n = k := flat_of_inj (hof.symm.trans h)
    exact hnk ▸ h1.down

private theorem alpha_eq_one_of_firstOneSeq_eq_of (α : ℕ → Fin 2) :
    ∀ {n k : ℕ}, firstOneSeq α n = .of k → α k = 1
  | 0, k, h => alpha_eq_one_of_firstOneStep_bot α 0 k h
  | n + 1, k, h =>
    match hprev : firstOneSeq α n with
    | .of m => by
      have hstep : firstOneSeq α (n + 1) = .of m :=
        congrArg (firstOneStep α (n + 1)) hprev
      have hmk : m = k := flat_of_inj (hstep.symm.trans h)
      exact hmk ▸ alpha_eq_one_of_firstOneSeq_eq_of α hprev
    | .bot => by
      have hstep : firstOneSeq α (n + 1) = firstOneStep α (n + 1) .bot :=
        congrArg (firstOneStep α (n + 1)) hprev
      exact alpha_eq_one_of_firstOneStep_bot α (n + 1) k (hstep.symm.trans h)

private theorem firstOneStep_ne_bot_of_alpha_eq_one (α : ℕ → Fin 2) (n : ℕ) (hn : α n = 1) :
    ∀ x : Flat ℕ, firstOneStep α n x ≠ .bot
  | .of k => fun hbot ↦ by cases hbot
  | .bot =>
    match hc : fin2Cases (α n) with
    | .inl h0 => False.elim (zero_ne_one_fin2 (h0.down.symm.trans hn))
    | .inr _ => fun hbot ↦ by
      have hof : firstOneStep α n .bot = .of n :=
        congrArg (fun s ↦ match s with | .inl _ => Flat.bot | .inr _ => Flat.of n) hc
      have hbad : Flat.of n = Flat.bot := hof.symm.trans hbot
      cases hbad

private theorem firstOneSeq_ne_bot_of_alpha_eq_one (α : ℕ → Fin 2) (n : ℕ) (hn : α n = 1) :
    firstOneSeq α n ≠ .bot :=
  match n, hn with
  | 0, hn => firstOneStep_ne_bot_of_alpha_eq_one α 0 hn .bot
  | m + 1, hn => firstOneStep_ne_bot_of_alpha_eq_one α (m + 1) hn (firstOneSeq α m)

/-- If the flat poset `Flat ℕ` (equipped with its flat partial order) is `0`-directed complete,
then Bishop's Limited Principle of Omniscience (`LPO`) holds constructively. -/
@[no_expose]
def lpoOfIsDirectedCompleteFlatNat (h : IsDirectedComplete.{0} (Flat ℕ)) : LPO :=
  fun α ↦
    let hdir : IsDirectedFamily (firstOneSeq α) := isDirectedFamily_firstOneSeq α
    let s : Flat ℕ := @IsDirectedComplete.dirSup (Flat ℕ) _ h ℕ (firstOneSeq α) hdir
    let hs : IsLubFamily (firstOneSeq α) s :=
      @IsDirectedComplete.isLub_dirSup (Flat ℕ) _ h ℕ (firstOneSeq α) hdir
    match s, hs with
    | .bot, hs =>
      Sum.inl ⟨fun n ↦
        match fin2Cases (α n) with
        | .inl h0 => h0.down
        | .inr h1 =>
          let hbot : firstOneSeq α n = .bot := Flat.le_bot_iff.mp (hs.1 n)
          False.elim (firstOneSeq_ne_bot_of_alpha_eq_one α n h1.down hbot)⟩
    | .of k, hs =>
      match fin2Cases (α k) with
      | .inr h1 => Sum.inr ⟨k, h1.down⟩
      | .inl h0 =>
        False.elim
          (let hall_bot : ∀ n : ℕ, firstOneSeq α n ≤ .bot := fun n ↦
            match hbn : firstOneSeq α n, hs.1 n with
            | .bot, _ => Flat.bot_le' .bot
            | .of m, hns =>
              let hm1 : α m = 1 := alpha_eq_one_of_firstOneSeq_eq_of α hbn
              let hmk : m = k := Flat.of_le_of_iff.mp (hbn ▸ hns)
              False.elim (zero_ne_one_fin2 (h0.down.symm.trans (hmk ▸ hm1)))
           Flat.not_of_le_bot k (hs.2 .bot hall_bot))

/-- If `Flat ℕ` carries a `DirectedComplete.{0}` structure extending its flat partial order,
then Bishop's Limited Principle of Omniscience (`LPO`) holds constructively. -/
@[no_expose]
def lpoOfDirectedCompleteFlatNat (h : DirectedComplete.{0} (Flat ℕ))
    (hpo : h.toPartialOrder = Flat.instPartialOrder := by rfl) : LPO :=
  lpoOfIsDirectedCompleteFlatNat
    (match h, hpo with
     | { toPartialOrder := _, dirSup := d, isLub_dirSup := hl }, rfl =>
       { dirSup := d, isLub_dirSup := hl })

/-- Propositional corollary: `0`-directed completeness of `Flat ℕ` implies `LPOProp`. -/
theorem lpoProp_of_directedComplete_flatNat (h : DirectedComplete.{0} (Flat ℕ))
    (hpo : h.toPartialOrder = Flat.instPartialOrder := by rfl) : LPOProp := by
  intro α
  cases lpoOfDirectedCompleteFlatNat h hpo α with
  | inl h0 => exact Or.inl h0.down
  | inr h1 => exact Or.inr ⟨h1.1, h1.2⟩

/-- Propositional corollary on `IsDirectedComplete.{0} (Flat ℕ)`: `0`-directed completeness of
the flat poset `Flat ℕ` implies `LPOProp`. -/
theorem lpoProp_of_isDirectedComplete_flatNat (h : IsDirectedComplete.{0} (Flat ℕ)) :
    LPOProp := by
  intro α
  cases lpoOfIsDirectedCompleteFlatNat h α with
  | inl h0 => exact Or.inl h0.down
  | inr h1 => exact Or.inr ⟨h1.1, h1.2⟩

end Papers.arxiv_1904_09810
