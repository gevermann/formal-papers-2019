module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jane Chandlee, Remi Eyraud, Jeffrey Heinz,
   Adam Jardine, Jonathan Rawski, "Learning with Partially Ordered Representations",
   arXiv:1906.07886, https://arxiv.org/abs/1906.07886. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_07886.Structures

import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

/-!
# Conventional Word Models and Substring/Subsequence Characterizations

This module formalizes Section 2.1, Section 2.2 (conventional successor and precedence word
models), the `S_{ab,ba}` connectedness example, and Propositions 1 and 2 of Chandlee, Eyraud,
Heinz, Jardine, and Rawski, *"Learning with Partially Ordered Representations"*
(`arXiv:1906.07886`, `main.tex:206-226, 358-386, 506-524, 594-619`).

## Main definitions

- `Papers.arxiv_1906_07886.WordOrderRel`, `Papers.arxiv_1906_07886.wordOrderLang`:
  relational signature `Γ = ⟨D; order, [R_σ]_{σ ∈ α}⟩` with one binary order relation and unary
  symbol-labeling relations (`main.tex:358, 380`).
- `Papers.arxiv_1906_07886.successorStruct`, `Papers.arxiv_1906_07886.successorModel`,
  `Papers.arxiv_1906_07886.successorClass`: the conventional successor word model `M^⊳`
  (`main.tex:358-360`).
- `Papers.arxiv_1906_07886.precedenceStruct`, `Papers.arxiv_1906_07886.precedenceModel`,
  `Papers.arxiv_1906_07886.precedenceClass`: the conventional precedence word model `M^<`
  (`main.tex:380-381`).
- `Papers.arxiv_1906_07886.disconnectedExampleABBA`: the disconnected 4-element structure
  `S_{ab,ba}` (`main.tex:506-524`).

## Main results

- `Papers.arxiv_1906_07886.isInfix_iff_isSubfactor_successorStruct` and
  `Papers.arxiv_1906_07886.isInfix_iff_successorClass_le`: Proposition 1 (`lemma:sub-fact`,
  `main.tex:596-612`), substrings coincide with subfactors under `M^⊳`.
- `Papers.arxiv_1906_07886.sublist_iff_isSubfactor_precedenceStruct` and
  `Papers.arxiv_1906_07886.sublist_iff_precedenceClass_le`: Proposition 2 (`main.tex:614-619`),
  subsequences coincide with subfactors under `M^<`.
- `Papers.arxiv_1906_07886.not_isConnected_disconnectedExampleABBA` and
  `Papers.arxiv_1906_07886.not_exists_equiv_disconnectedExampleABBA`: verification of the
  `S_{ab,ba}` example (`main.tex:506-524`).
-/

public section

namespace Papers.arxiv_1906_07886

open FirstOrder Language Structure

universe u

/-! ### Conventional Word Signature -/

/-- Relation symbols for a conventional word model signature `⟨D; order, [R_σ]_{σ ∈ α}⟩`
(`main.tex:358, 380`). -/
inductive WordOrderRel (α : Type u) : ℕ → Type u
  /-- Binary order relation (`⊳` for successor models, `<` for precedence models). -/
  | order : WordOrderRel α 2
  /-- Unary label relation `R_σ` for symbol `σ : α`. -/
  | symbol : α → WordOrderRel α 1

/-- The relational first-order signature for conventional word models over alphabet `α`
(`Γ^⊳` / `Γ^<`, `main.tex:358, 380`). -/
@[expose]
def wordOrderLang (α : Type u) : FirstOrder.Language.{0, u} where
  Functions _ := PEmpty
  Relations := WordOrderRel α

instance instIsRelationalWordOrderLang (α : Type u) : (wordOrderLang α).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

instance instFiniteRelationsWordOrderLang (α : Type u) [Finite α] :
    Finite (Σ n, (wordOrderLang α).Relations n) := by
  let toOpt : (Σ n, (wordOrderLang α).Relations n) → Option α := fun p =>
    match p with
    | ⟨2, WordOrderRel.order⟩ => none
    | ⟨1, WordOrderRel.symbol a⟩ => some a
  have hinj : Function.Injective toOpt := by
    rintro ⟨_, r₁⟩ ⟨_, r₂⟩ h
    cases r₁ <;> cases r₂
    · rfl
    · simp only [toOpt, reduceCtorEq] at h
    · simp only [toOpt, reduceCtorEq] at h
    · simp only [toOpt, Option.some.injEq] at h
      subst h
      rfl
  exact Finite.of_injective toOpt hinj

/-! ### Substring and Subsequence List Helpers (Section 2.1, `main.tex:219-225`) -/

/-- Helper characterizing `List.Sublist x y` via a strictly increasing label-preserving
position map. -/
theorem sublist_iff_exists_strictMono_getElem {α : Type u} (x y : List α) :
    List.Sublist x y ↔ ∃ f : Fin x.length → Fin y.length, StrictMono f ∧
      ∀ i : Fin x.length, y[f i] = x[i] := by
  constructor
  · intro h
    induction h with
    | slnil =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | @cons l₁ l₂ a _ ih =>
      rcases ih with ⟨f, hmono, hget⟩
      refine ⟨fun i => (f i).succ, fun i j hij => Fin.succ_lt_succ_iff.2 (hmono hij), ?_⟩
      intro i
      simpa using hget i
    | @cons_cons l₁ l₂ a _ ih =>
      rcases ih with ⟨f, hmono, hget⟩
      refine ⟨Fin.cases ⟨0, Nat.succ_pos _⟩ (fun i => (f i).succ), ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' => exact Fin.succ_pos (f j')
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' => exact Fin.succ_lt_succ_iff.2 (hmono (Fin.succ_lt_succ_iff.1 hij))
      · intro i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro i'
          simpa using hget i'
  · intro h
    induction y generalizing x with
    | nil =>
      rcases h with ⟨f, _, _⟩
      cases x with
      | nil => exact List.Sublist.slnil
      | cons a xs => exact Fin.elim0 (f ⟨0, Nat.succ_pos _⟩)
    | cons b ys ih =>
      cases x with
      | nil => exact List.nil_sublist _
      | cons a xs =>
        rcases h with ⟨f, hmono, hget⟩
        by_cases h0 : (f 0).val = 0
        · have hab : b = a := by
            have hg := hget 0
            have hf0 : f 0 = 0 := Fin.ext h0
            simpa [hf0] using hg
          subst hab
          have hpos : ∀ i : Fin xs.length, 0 < (f i.succ).val := by
            intro i
            have hlt : (f 0).val < (f i.succ).val := Fin.lt_def.1 (hmono (Fin.succ_pos i))
            omega
          let g : Fin xs.length → Fin ys.length := fun i =>
            ⟨(f i.succ).val - 1, by
              have hlt := (f i.succ).isLt
              have hp := hpos i
              simp only [List.length_cons] at hlt
              omega⟩
          have hgmono : StrictMono g := by
            intro i j hij
            have hlt : f i.succ < f j.succ := hmono (Fin.succ_lt_succ_iff.2 hij)
            have hpi := hpos i
            have hpj := hpos j
            change (f i.succ).val - 1 < (f j.succ).val - 1
            have : (f i.succ).val < (f j.succ).val := hlt
            omega
          have hgget : ∀ i : Fin xs.length, ys[g i] = xs[i] := by
            intro i
            have hg := hget i.succ
            have hp := hpos i
            have hidx : (f i.succ).val = (g i).val + 1 := by
              change (f i.succ).val = (f i.succ).val - 1 + 1
              omega
            simpa [List.getElem_cons_succ, hidx] using hg
          exact List.Sublist.cons_cons b (ih xs ⟨g, hgmono, hgget⟩)
        · have hpos : ∀ i : Fin (a :: xs).length, 0 < (f i).val := by
            intro i
            have hle : (f 0).val ≤ (f i).val := hmono.monotone (Fin.zero_le i)
            omega
          let g : Fin (a :: xs).length → Fin ys.length := fun i =>
            ⟨(f i).val - 1, by
              have hlt := (f i).isLt
              have hp := hpos i
              simp only [List.length_cons] at hlt
              omega⟩
          have hgmono : StrictMono g := by
            intro i j hij
            have hlt : (f i).val < (f j).val := hmono hij
            have hpi := hpos i
            have hpj := hpos j
            change (f i).val - 1 < (f j).val - 1
            omega
          have hgget : ∀ i : Fin (a :: xs).length, ys[g i] = (a :: xs)[i] := by
            intro i
            have hg := hget i
            have hp := hpos i
            have hidx : (f i).val = (g i).val + 1 := by
              change (f i).val = (f i).val - 1 + 1
              omega
            simpa [List.getElem_cons_succ, hidx] using hg
          exact List.Sublist.cons b (ih (a :: xs) ⟨g, hgmono, hgget⟩)

/-- Paper characterization of subsequence (`main.tex:222-225, 595`): `List.Sublist u w` iff `w`
decomposes as `v_0 ++ [u_1] ++ v_1 ++ ... ++ [u_n] ++ v_n`. -/
theorem sublist_iff_exists_interleaving {α : Type u} (u w : List α) :
    List.Sublist u w ↔ ∃ (vs : Fin (u.length + 1) → List α),
      w = (List.ofFn (fun i : Fin u.length => vs i.castSucc ++ [ u[i] ])).flatten ++
        vs (Fin.last u.length) := by
  constructor
  · intro h
    induction h with
    | slnil =>
      refine ⟨fun _ => [], by simp⟩
    | @cons l₁ l₂ a _ ih =>
      rcases ih with ⟨vs, rfl⟩
      refine ⟨Fin.cases (a :: vs 0) (fun i => vs i.succ), ?_⟩
      cases l₁ with
      | nil => simp
      | cons b bs =>
        simp [List.ofFn_succ, List.flatten_cons, ← Fin.succ_last]
    | @cons_cons l₁ l₂ a _ ih =>
      rcases ih with ⟨vs, rfl⟩
      refine ⟨Fin.cases [] vs, ?_⟩
      simp [List.ofFn_succ, List.flatten_cons, ← Fin.succ_last]
  · rintro ⟨vs, rfl⟩
    induction u with
    | nil =>
      simp
    | cons a xs ih =>
      have hsub := ih (fun i => vs i.succ)
      simp only [List.length_cons, List.ofFn_succ, Fin.castSucc_zero,
        List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
      exact List.sublist_append_of_sublist_right (List.Sublist.cons_cons a hsub)

/-! ### Conventional Successor Word Model `M^⊳` (`main.tex:358-366`) -/

/-- The conventional successor structure `M^⊳(w)` of a string `w : List α` (`main.tex:358-360`). -/
def successorStruct {α : Type u} (w : List α) : FinRelStructure (wordOrderLang α) where
  size := w.length
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r t =>
        match n, r with
        | 2, WordOrderRel.order => (t 0).val + 1 = (t 1).val
        | 1, WordOrderRel.symbol a => w[t 0] = a }

/-- Domain size of `M^⊳(w)` is `w.length`. -/
@[simp]
theorem size_successorStruct {α : Type u} (w : List α) :
    (successorStruct w).size = w.length := by
  rfl

/-- Evaluation of the successor relation in `M^⊳(w)`. -/
theorem relMap_order_successorStruct_iff {α : Type u} (w : List α)
    (t : Fin 2 → (successorStruct w).Dom) :
    RelMap (L := wordOrderLang α) WordOrderRel.order t ↔ (t 0).val.val + 1 = (t 1).val.val := by
  rfl

/-- Evaluation of a unary symbol relation `R_a` in `M^⊳(w)`. -/
theorem relMap_symbol_successorStruct_iff {α : Type u} (w : List α) (a : α)
    (t : Fin 1 → (successorStruct w).Dom) :
    RelMap (L := wordOrderLang α) (WordOrderRel.symbol a) t ↔ w[(t 0).val] = a := by
  rfl

/-- Every successor structure `M^⊳(w)` is connected (`main.tex:506`). -/
theorem isConnected_successorStruct {α : Type u} (w : List α) :
    (successorStruct w).IsConnected := by
  rw [FinRelStructure.isConnected_iff_reflTransGen]
  have hle : ∀ (d : ℕ) (i j : (successorStruct w).Dom),
      j.val.val = i.val.val + d →
        Relation.ReflTransGen (successorStruct w).CoOccurs i j := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have hEq : i = j := by
        ext
        omega
      subst hEq
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro i j hij
      let m : (successorStruct w).Dom := ⟨⟨i.val.val + d, by
        have := j.val.isLt
        omega⟩⟩
      have hm : Relation.ReflTransGen (successorStruct w).CoOccurs i m := ih i m rfl
      have hstep : (successorStruct w).CoOccurs m j := by
        rw [FinRelStructure.coOccurs_iff]
        refine ⟨2, WordOrderRel.order, ![m, j], ?_, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
        rw [relMap_order_successorStruct_iff]
        change (i.val.val + d) + 1 = j.val.val
        omega
      exact Relation.ReflTransGen.tail hm hstep
  have hsymm : ∀ a b : (successorStruct w).Dom,
      Relation.ReflTransGen (successorStruct w).CoOccurs a b →
        Relation.ReflTransGen (successorStruct w).CoOccurs b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases (FinRelStructure.coOccurs_iff _ _ _).1 hbc with ⟨l, R, t, hR, hi, hj⟩
      exact Relation.ReflTransGen.head
        ((FinRelStructure.coOccurs_iff _ _ _).2 ⟨l, R, t, hR, hj, hi⟩) ih
  intro x y
  by_cases hxy : x.val.val ≤ y.val.val
  · exact hle (y.val.val - x.val.val) x y (by omega)
  · exact hsymm y x (hle (x.val.val - y.val.val) y x (by omega))

/-- Proposition 1 (`lemma:sub-fact`, `main.tex:596-612`): for all strings `x, y : List α`,
`x` is a substring of `y` iff `M^⊳(x) ⊑ M^⊳(y)`. -/
theorem isInfix_iff_isSubfactor_successorStruct {α : Type u} (x y : List α) :
    x <:+: y ↔ IsSubfactor (successorStruct x) (successorStruct y) := by
  rw [isSubfactor_iff_exists_injective_hom]
  constructor
  · rintro ⟨l, r, rfl⟩
    refine ⟨isConnected_successorStruct x, ?_, ?_⟩
    · exact
        { toFun := fun i => ⟨⟨l.length + i.val.val, by
            have hi := i.val.isLt
            simp only [size_successorStruct, List.length_append] at hi ⊢
            omega⟩⟩
          map_fun' := fun {_} f => isEmptyElim f
          map_rel' := fun {n} R t hR => by
            cases R with
            | order =>
              rw [relMap_order_successorStruct_iff] at hR ⊢
              simp only [Function.comp_apply]
              omega
            | symbol a =>
              rw [relMap_symbol_successorStruct_iff] at hR ⊢
              have hi := (t 0).val.isLt
              simp only [size_successorStruct] at hi
              change (l ++ x ++ r)[l.length + (t 0).val.val]'(by
                simp only [List.length_append]; omega) = a
              rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simpa [Nat.add_sub_cancel_left] using hR }
    · intro i j hij
      have hval : l.length + i.val.val = l.length + j.val.val :=
        congrArg (fun d => d.val.val) hij
      ext
      exact Nat.add_left_cancel hval
  · rintro ⟨_, h, _⟩
    cases hx : x.length with
    | zero =>
      have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx
      subst hxnil
      exact List.nil_infix
    | succ n =>
      have hxpos : 0 < x.length := by rw [hx]; exact Nat.succ_pos n
      let k : ℕ := (h ⟨⟨0, hxpos⟩⟩).val.val
      have hshift : ∀ (m : ℕ) (hm : m < x.length),
          (h ⟨⟨m, hm⟩⟩).val.val = k + m := by
        intro m
        induction m with
        | zero =>
          intro _
          simp [k]
        | succ m ih =>
          intro hm
          have hm0 : m < x.length := by omega
          let p0 : (successorStruct x).Dom := ⟨⟨m, hm0⟩⟩
          let p1 : (successorStruct x).Dom := ⟨⟨m + 1, hm⟩⟩
          have hord : RelMap (L := wordOrderLang α) WordOrderRel.order ![p0, p1] := by
            rw [relMap_order_successorStruct_iff]
            rfl
          have hord' := h.map_rel WordOrderRel.order ![p0, p1] hord
          rw [relMap_order_successorStruct_iff] at hord'
          have hprev := ih hm0
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, p0, p1] at hord'
          omega
      have hkbound : k + x.length ≤ y.length := by
        have hn : n < x.length := by rw [hx]; exact Nat.lt_succ_self n
        have hlast := hshift n hn
        have hlt := (h ⟨⟨n, hn⟩⟩).val.isLt
        simp only [size_successorStruct] at hlt
        omega
      have hget : ∀ (m : ℕ) (hm : m < x.length),
          y[k + m]'(by omega) = x[m]'hm := by
        intro m hm
        let pm : (successorStruct x).Dom := ⟨⟨m, hm⟩⟩
        have hsym : RelMap (L := wordOrderLang α) (WordOrderRel.symbol (x[m]'hm)) ![pm] := by
          rw [relMap_symbol_successorStruct_iff]
          rfl
        have hsym' := h.map_rel (WordOrderRel.symbol (x[m]'hm)) ![pm] hsym
        rw [relMap_symbol_successorStruct_iff] at hsym'
        have hmEq := hshift m hm
        simp only [Function.comp_apply, Matrix.cons_val_zero, pm] at hsym'
        have hfin : (h ⟨⟨m, hm⟩⟩).val = ⟨k + m, by omega⟩ := Fin.ext hmEq
        simpa [hfin] using hsym'
      refine ⟨y.take k, y.drop (k + x.length), ?_⟩
      refine List.ext_getElem ?_ ?_
      · simp only [List.length_append, List.length_take, List.length_drop]
        omega
      · intro i hi₁ hi₂
        have htk : (y.take k).length = k := List.length_take_of_le (by omega)
        by_cases h1 : i < k
        · rw [List.getElem_append_left (by simp only [List.length_append, htk]; omega)]
          rw [List.getElem_append_left (by omega)]
          simp [List.getElem_take]
        · by_cases h2 : i < k + x.length
          · rw [List.getElem_append_left (by simp only [List.length_append, htk]; omega)]
            rw [List.getElem_append_right (by omega)]
            have hmi : i - k < x.length := by omega
            have hEq := (hget (i - k) hmi).symm
            have hidx : k + (i - k) = i := by omega
            simp only [htk]
            simpa [hidx] using hEq
          · rw [List.getElem_append_right (by simp only [List.length_append, htk]; omega)]
            simp only [List.getElem_drop, List.length_append, htk]
            congr 1
            omega

/-- Distinct strings have non-isomorphic successor structures. -/
theorem eq_of_equiv_successorStruct {α : Type u} {x y : List α}
    (e : (successorStruct x).Dom ≃[wordOrderLang α] (successorStruct y).Dom) : x = y := by
  have hxy : x <:+: y := by
    rw [isInfix_iff_isSubfactor_successorStruct]
    exact (IsSubfactor.refl (isConnected_successorStruct x)).congr
      (FirstOrder.Language.Equiv.refl _ _) e
  have hyx : y <:+: x := by
    rw [isInfix_iff_isSubfactor_successorStruct]
    exact (IsSubfactor.refl (isConnected_successorStruct y)).congr
      (FirstOrder.Language.Equiv.refl _ _) e.symm
  rcases hxy with ⟨l, r, rfl⟩
  have hlen : (l ++ x ++ r).length ≤ x.length := hyx.length_le
  simp only [List.length_append] at hlen
  have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hl, hr]

/-- The conventional successor word model `M^⊳ : α* → Str(Γ^⊳)` (`main.tex:358-360`). -/
def successorModel (α : Type u) : WordModel (wordOrderLang α) α where
  toFun := successorStruct
  injective' _ _ h := eq_of_equiv_successorStruct (h ▸ FirstOrder.Language.Equiv.refl _ _)

/-- Evaluation of `successorModel α w`. -/
@[simp]
theorem successorModel_apply {α : Type u} (w : List α) :
    successorModel α w = successorStruct w := by
  rfl

/-- Connected isomorphism class of `M^⊳(w)`. -/
def successorClass {α : Type u} (w : List α) :
    ConnectedStructureClass (wordOrderLang α) :=
  ConnectedStructureClass.ofFinRel (successorStruct w) (isConnected_successorStruct w)

/-- Unfolding `successorClass w` to `ConnectedStructureClass.ofFinRel`. -/
theorem successorClass_eq_ofFinRel {α : Type u} (w : List α) :
    successorClass w =
      ConnectedStructureClass.ofFinRel (successorStruct w) (isConnected_successorStruct w) := by
  rfl

/-- Domain size of `successorClass w` is `w.length`. -/
@[simp]
theorem size_successorClass {α : Type u} (w : List α) :
    (successorClass w).size = w.length := by
  exact ConnectedStructureClass.size_ofFinRel (successorStruct w) (isConnected_successorStruct w)

/-- `successorClass x` is a subfactor of `successorModel α y` iff `x <:+: y`. -/
theorem successorClass_subfactorOf_iff {α : Type u} (x y : List α) :
    (successorClass x).SubfactorOf (successorModel α y) ↔ x <:+: y := by
  rw [successorClass, successorModel_apply, ConnectedStructureClass.subfactorOf_ofFinRel]
  exact (isInfix_iff_isSubfactor_successorStruct x y).symm

/-- `successorClass` is injective (words are uniquely determined up to isomorphism). -/
theorem successorClass_injective (α : Type u) :
    Function.Injective (successorClass (α := α)) := by
  intro x y h
  rcases (ConnectedStructureClass.ofFinRel_eq_iff _ _).1 h with ⟨e⟩
  exact eq_of_equiv_successorStruct e

/-- Proposition 1 on isomorphism classes (`lemma:sub-fact`, `main.tex:596-612`):
`x <:+: y ↔ successorClass x ≤ successorClass y`. -/
theorem isInfix_iff_successorClass_le {α : Type u} (x y : List α) :
    x <:+: y ↔ successorClass x ≤ successorClass y := by
  change x <:+: y ↔
    ConnectedStructureClass.ofFinRel (successorStruct x) (isConnected_successorStruct x) ≤
      ConnectedStructureClass.ofFinRel (successorStruct y) (isConnected_successorStruct y)
  rw [ConnectedStructureClass.ofFinRel_le_ofFinRel]
  exact isInfix_iff_isSubfactor_successorStruct x y

/-! ### Conventional Precedence Word Model `M^<` (`main.tex:380-386`) -/

/-- The conventional precedence structure `M^<(w)` of a string `w : List α` (`main.tex:380-381`). -/
def precedenceStruct {α : Type u} (w : List α) : FinRelStructure (wordOrderLang α) where
  size := w.length
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r t =>
        match n, r with
        | 2, WordOrderRel.order => (t 0).val < (t 1).val
        | 1, WordOrderRel.symbol a => w[t 0] = a }

/-- Domain size of `M^<(w)` is `w.length`. -/
@[simp]
theorem size_precedenceStruct {α : Type u} (w : List α) :
    (precedenceStruct w).size = w.length := by
  rfl

/-- Evaluation of the precedence relation in `M^<(w)`. -/
theorem relMap_order_precedenceStruct_iff {α : Type u} (w : List α)
    (t : Fin 2 → (precedenceStruct w).Dom) :
    RelMap (L := wordOrderLang α) WordOrderRel.order t ↔ (t 0).val.val < (t 1).val.val := by
  rfl

/-- Evaluation of a unary symbol relation `R_a` in `M^<(w)`. -/
theorem relMap_symbol_precedenceStruct_iff {α : Type u} (w : List α) (a : α)
    (t : Fin 1 → (precedenceStruct w).Dom) :
    RelMap (L := wordOrderLang α) (WordOrderRel.symbol a) t ↔ w[(t 0).val] = a := by
  rfl

/-- Every precedence structure `M^<(w)` is connected. -/
theorem isConnected_precedenceStruct {α : Type u} (w : List α) :
    (precedenceStruct w).IsConnected := by
  rw [FinRelStructure.isConnected_iff_preconnected]
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact SimpleGraph.Reachable.refl _
  · have hadj : (Cslib.Logic.FO.Locality.gaifmanGraph (wordOrderLang α)
        (precedenceStruct w).Dom).Adj x y := by
      rw [Cslib.Logic.FO.Locality.gaifmanGraph_adj]
      refine ⟨hxy, ?_⟩
      rcases lt_or_gt_of_ne (fun h => hxy (FinRelStructure.Dom.ext (Fin.ext h))) with hlt | hgt
      · refine ⟨2, WordOrderRel.order, ![x, y], ?_, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
        rw [relMap_order_precedenceStruct_iff]
        exact hlt
      · refine ⟨2, WordOrderRel.order, ![y, x], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
        rw [relMap_order_precedenceStruct_iff]
        exact hgt
    exact hadj.reachable

/-- Proposition 2 (`main.tex:614-619`): for all strings `x, y : List α`,
`x` is a subsequence of `y` iff `M^<(x) ⊑ M^<(y)`. -/
theorem sublist_iff_isSubfactor_precedenceStruct {α : Type u} (x y : List α) :
    List.Sublist x y ↔ IsSubfactor (precedenceStruct x) (precedenceStruct y) := by
  rw [sublist_iff_exists_strictMono_getElem, isSubfactor_iff_exists_injective_hom]
  constructor
  · rintro ⟨f, hmono, hget⟩
    refine ⟨isConnected_precedenceStruct x, ?_, ?_⟩
    · exact
        { toFun := fun i => ⟨f i.val⟩
          map_fun' := fun {_} fn => isEmptyElim fn
          map_rel' := fun {n} R t hR => by
            cases R with
            | order =>
              rw [relMap_order_precedenceStruct_iff] at hR ⊢
              exact hmono hR
            | symbol a =>
              rw [relMap_symbol_precedenceStruct_iff] at hR ⊢
              exact (hget (t 0).val).trans hR }
    · intro i j hij
      exact FinRelStructure.Dom.ext (hmono.injective (congrArg FinRelStructure.Dom.val hij))
  · rintro ⟨_, h, _⟩
    refine ⟨fun i => (h ⟨i⟩).val, ?_, ?_⟩
    · intro i j hij
      let pi : (precedenceStruct x).Dom := ⟨i⟩
      let pj : (precedenceStruct x).Dom := ⟨j⟩
      have hord : RelMap (L := wordOrderLang α) WordOrderRel.order ![pi, pj] := by
        rw [relMap_order_precedenceStruct_iff]
        exact hij
      have hord' := h.map_rel WordOrderRel.order ![pi, pj] hord
      rw [relMap_order_precedenceStruct_iff] at hord'
      exact hord'
    · intro i
      let pi : (precedenceStruct x).Dom := ⟨i⟩
      have hsym : RelMap (L := wordOrderLang α) (WordOrderRel.symbol x[i]) ![pi] := by
        rw [relMap_symbol_precedenceStruct_iff]
        rfl
      have hsym' := h.map_rel (WordOrderRel.symbol x[i]) ![pi] hsym
      rw [relMap_symbol_precedenceStruct_iff] at hsym'
      exact hsym'

/-- Distinct strings have non-isomorphic precedence structures. -/
theorem eq_of_equiv_precedenceStruct {α : Type u} {x y : List α}
    (e : (precedenceStruct x).Dom ≃[wordOrderLang α] (precedenceStruct y).Dom) : x = y := by
  have hxy : List.Sublist x y := by
    rw [sublist_iff_isSubfactor_precedenceStruct]
    exact (IsSubfactor.refl (isConnected_precedenceStruct x)).congr
      (FirstOrder.Language.Equiv.refl _ _) e
  have hyx : List.Sublist y x := by
    rw [sublist_iff_isSubfactor_precedenceStruct]
    exact (IsSubfactor.refl (isConnected_precedenceStruct y)).congr
      (FirstOrder.Language.Equiv.refl _ _) e.symm
  exact List.Sublist.antisymm hxy hyx

/-- The conventional precedence word model `M^< : α* → Str(Γ^<)` (`main.tex:380-381`). -/
def precedenceModel (α : Type u) : WordModel (wordOrderLang α) α where
  toFun := precedenceStruct
  injective' _ _ h := eq_of_equiv_precedenceStruct (h ▸ FirstOrder.Language.Equiv.refl _ _)

/-- Evaluation of `precedenceModel α w`. -/
@[simp]
theorem precedenceModel_apply {α : Type u} (w : List α) :
    precedenceModel α w = precedenceStruct w := by
  rfl

/-- Connected isomorphism class of `M^<(w)`. -/
def precedenceClass {α : Type u} (w : List α) :
    ConnectedStructureClass (wordOrderLang α) :=
  ConnectedStructureClass.ofFinRel (precedenceStruct w) (isConnected_precedenceStruct w)

/-- `precedenceClass` is injective (words are uniquely determined up to isomorphism). -/
theorem precedenceClass_injective (α : Type u) :
    Function.Injective (precedenceClass (α := α)) := by
  intro x y h
  rcases (ConnectedStructureClass.ofFinRel_eq_iff _ _).1 h with ⟨e⟩
  exact eq_of_equiv_precedenceStruct e

/-- Proposition 2 on isomorphism classes (`main.tex:614-619`):
`List.Sublist x y ↔ precedenceClass x ≤ precedenceClass y`. -/
theorem sublist_iff_precedenceClass_le {α : Type u} (x y : List α) :
    List.Sublist x y ↔ precedenceClass x ≤ precedenceClass y := by
  change List.Sublist x y ↔
    ConnectedStructureClass.ofFinRel (precedenceStruct x) (isConnected_precedenceStruct x) ≤
      ConnectedStructureClass.ofFinRel (precedenceStruct y) (isConnected_precedenceStruct y)
  rw [ConnectedStructureClass.ofFinRel_le_ofFinRel]
  exact sublist_iff_isSubfactor_precedenceStruct x y

/-! ### Paper Connectedness Example: `M^⊳(abba)` vs `S_{ab,ba}` (`main.tex:506-524`) -/

/-- The disconnected 4-element structure `S_{ab,ba}` over `Σ = {a, b, c}` (`Fin 3`: `0 = a`,
`1 = b`, `2 = c`), obtained from `M^⊳(abba)` by omitting the successor pair `(2, 3)`
(`main.tex:506-507`). -/
def disconnectedExampleABBA : FinRelStructure (wordOrderLang (Fin 3)) where
  size := 4
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r t =>
        match n, r with
        | 2, WordOrderRel.order =>
            ((t 0).val = 0 ∧ (t 1).val = 1) ∨ ((t 0).val = 2 ∧ (t 1).val = 3)
        | 1, WordOrderRel.symbol 0 => (t 0).val = 0 ∨ (t 0).val = 3
        | 1, WordOrderRel.symbol 1 => (t 0).val = 1 ∨ (t 0).val = 2
        | 1, WordOrderRel.symbol 2 => False }

/-- The paper's example `S_{ab,ba}` is not connected (`main.tex:506-507`). -/
theorem not_isConnected_disconnectedExampleABBA : ¬ disconnectedExampleABBA.IsConnected := by
  rw [FinRelStructure.isConnected_iff_reflTransGen]
  intro hconn
  have hcomp : ∀ x y : disconnectedExampleABBA.Dom,
      Relation.ReflTransGen disconnectedExampleABBA.CoOccurs x y →
        (x.val.val < 2 → y.val.val < 2) := by
    intro x y hpath
    induction hpath with
    | refl => intro hx; exact hx
    | @tail b c _ hbc ih =>
      intro hx
      have hb : b.val.val < 2 := ih hx
      rcases (FinRelStructure.coOccurs_iff _ _ _).1 hbc with ⟨l, R, t, hR, ⟨i, hi⟩, ⟨j, hj⟩⟩
      cases R with
      | order =>
        have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        have hj2 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        change ((t 0).val.val = 0 ∧ (t 1).val.val = 1) ∨
          ((t 0).val.val = 2 ∧ (t 1).val.val = 3) at hR
        rcases hR with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rcases hj2 with rfl | rfl
          · rw [← hj]; omega
          · rw [← hj]; omega
        · rcases hi2 with rfl | rfl
          · rw [← hi] at hb; omega
          · rw [← hi] at hb; omega
      | symbol s =>
        have hij : i = j := Subsingleton.elim i j
        have hEq : b = c := by rw [← hi, ← hj, hij]
        simpa [hEq] using hb
  have h02 := hcomp ⟨⟨0, by decide⟩⟩ ⟨⟨2, by decide⟩⟩
    (hconn ⟨⟨0, by decide⟩⟩ ⟨⟨2, by decide⟩⟩) (by decide)
  change (2 : ℕ) < 2 at h02
  omega

/-- No string in `Σ*` has `S_{ab,ba}` as its successor model (`main.tex:524`). -/
theorem not_exists_equiv_disconnectedExampleABBA :
    ¬ ∃ w : List (Fin 3),
      Nonempty ((successorModel (Fin 3) w).Dom ≃[wordOrderLang (Fin 3)]
        disconnectedExampleABBA.Dom) := by
  rintro ⟨w, ⟨e⟩⟩
  exact not_isConnected_disconnectedExampleABBA
    (FinRelStructure.isConnected_of_equiv e (isConnected_successorStruct w))

end Papers.arxiv_1906_07886
