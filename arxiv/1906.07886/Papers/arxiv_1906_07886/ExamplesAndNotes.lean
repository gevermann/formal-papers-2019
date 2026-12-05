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

public import Papers.arxiv_1906_07886.BottomUpLearner
public import Papers.arxiv_1906_07886.WordModels

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Paper Examples, Non-Vacuity Witnesses, and Formalization-Note Counterexamples

This module formalizes the unconventional word-model examples from Sections 2.3 and 5,
the `SL_2` generality example from Sections 4 and 6, joint non-vacuity witnesses on intended
domains, and compiling counterexample theorems documenting formalization notes for
Chandlee, Eyraud, Heinz, Jardine, and Rawski, *"Learning with Partially Ordered
Representations"* (`arXiv:1906.07886`).

## Main definitions

- `Papers.arxiv_1906_07886.CapRel`, `capLang`, `capModel`: the unconventional text
  capitalization word model (Sections 2.3 and 5.1, Figure 2, `main.tex:468-470, 712-730`).
- `Papers.arxiv_1906_07886.PhonoRel`, `phonoLang`, `phonoModel`, `samalaConstraint`: the
  unconventional phonological precedence model and Samala sibilant harmony constraint
  (Section 5.2, Figure 3, `main.tex:732-835`).
- `Papers.arxiv_1906_07886.NonInjSubfactor`, `vStructAA`: non-injective homomorphism
  variant of Definition 4 and its 3-element V-structure witness.

## Main results

- `Papers.arxiv_1906_07886.cap_figure2_chain_letter`, `cap_figure2_chain_capital`,
  `grammarLanguage_capOnly_iff_all_lowercase`: verification of Figure 2 and the single-constraint
  lowercase language (`main.tex:712-730`).
- `Papers.arxiv_1906_07886.samala_allows_ss`, `samala_forbids_disagreeing_sibilants`,
  `samala_forbids_four_sibilant_pairs`: verification of Samala sibilant harmony (`main.tex:816`).
- `Papers.arxiv_1906_07886.nonvacuity_successor_sl2`: joint non-vacuity witness for Theorem 1
  on a non-degenerate 3-symbol alphabet.
- `Papers.arxiv_1906_07886.not_antisymm_nonInjSubfactor`: counterexample showing Definition 4
  requires injectivity of `h` for `⊑` to be a partial order up to isomorphism (`main.tex:534-545`).
- `Papers.arxiv_1906_07886.not_isIdeal_subfactKInPoset_counterexample` and
  `Papers.arxiv_1906_07886.not_isPFilter_supfactK_counterexample`: counterexamples for the
  bounded subscript `k` in Remark 1 (`main.tex:578-580`).
- `Papers.arxiv_1906_07886.bottomUpLearnerWith_not_antichain_counterexample`: concrete 5-element
  trace on the capitalization model showing Algorithm 1 can output a non-antichain grammar
  (while still satisfying Theorem 1 / Definition `def:lp`).
-/

public section

namespace Papers.arxiv_1906_07886

open FirstOrder Language Structure

universe u

private theorem relMap_iff_of_finRelStructure_eq {L : FirstOrder.Language.{0, u}}
    {A B : FinRelStructure L} (h : A = B) {n : ℕ} (r : L.Relations n) (t : Fin n → Fin A.size) :
    A.str.RelMap r t ↔
      B.str.RelMap r (fun i => ⟨(t i).val, congrArg FinRelStructure.size h ▸ (t i).isLt⟩) := by
  subst h
  exact Iff.rfl

/-! ### Section 5.1: Unconventional Text Capitalization Model (`main.tex:468-470, 712-730`) -/

/-- Relation symbols for the unconventional capitalization model over base alphabet `α`:
binary successor `order`, unary `letter a` for each `a : α`, and unary `capital`
(`main.tex:469-470, 714-716`). -/
inductive CapRel (α : Type u) : ℕ → Type u
  /-- Binary successor relation `⊳`. -/
  | order : CapRel α 2
  /-- Unary base-letter relation `a(x)`. -/
  | letter : α → CapRel α 1
  /-- Unary capitalization relation `capital(x)`. -/
  | capital : CapRel α 1

/-- Relational signature of the unconventional capitalization word model (`main.tex:469`). -/
@[expose]
def capLang (α : Type u) : FirstOrder.Language.{0, u} where
  Functions _ := PEmpty
  Relations := CapRel α

instance instIsRelationalCapLang (α : Type u) : (capLang α).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

instance instFiniteRelationsCapLang (α : Type u) [Finite α] :
    Finite (Σ n, (capLang α).Relations n) := by
  let _ : Fintype α := Fintype.ofFinite α
  have _ : Finite (α ⊕ Bool) := Finite.of_fintype _
  let toSum : (Σ n, (capLang α).Relations n) → α ⊕ Bool := fun p =>
    match p with
    | ⟨2, CapRel.order⟩ => Sum.inr false
    | ⟨1, CapRel.capital⟩ => Sum.inr true
    | ⟨1, CapRel.letter a⟩ => Sum.inl a
  have hinj : Function.Injective toSum := by
    rintro ⟨_, r₁⟩ ⟨_, r₂⟩ h
    cases r₁ <;> cases r₂
    · rfl
    · simp only [toSum, reduceCtorEq] at h
    · simp only [toSum, Sum.inr.injEq, Bool.false_eq_true] at h
    · simp only [toSum, reduceCtorEq] at h
    · simp only [toSum, Sum.inl.injEq] at h; subst h; rfl
    · simp only [toSum, reduceCtorEq] at h
    · simp only [toSum, Sum.inr.injEq, Bool.true_eq_false] at h
    · simp only [toSum, reduceCtorEq] at h
    · rfl
  exact Finite.of_injective toSum hinj

/-- Structure assigned to a word over `α × Bool` (base letter, `isCapital`) in the
unconventional capitalization model (`main.tex:714-716`). -/
def capStruct {α : Type u} (w : List (α × Bool)) : FinRelStructure (capLang α) where
  size := w.length
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r t =>
        match n, r with
        | 2, CapRel.order => (t 0).val + 1 = (t 1).val
        | 1, CapRel.letter a => (w[t 0]).1 = a
        | 1, CapRel.capital => (w[t 0]).2 = true }

/-- Every capitalization structure `capStruct w` is connected. -/
theorem isConnected_capStruct {α : Type u} (w : List (α × Bool)) :
    (capStruct w).IsConnected := by
  rw [FinRelStructure.isConnected_iff_reflTransGen]
  have hle : ∀ (d : ℕ) (i j : (capStruct w).Dom),
      j.val.val = i.val.val + d →
        Relation.ReflTransGen (capStruct w).CoOccurs i j := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have hEq : i = j := by ext; omega
      subst hEq
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro i j hij
      let m : (capStruct w).Dom := ⟨⟨i.val.val + d, by
        have := j.val.isLt
        omega⟩⟩
      have hm : Relation.ReflTransGen (capStruct w).CoOccurs i m := ih i m rfl
      have hstep : (capStruct w).CoOccurs m j := by
        rw [FinRelStructure.coOccurs_iff]
        refine ⟨2, CapRel.order, ![m, j], ?_, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
        change (i.val.val + d) + 1 = j.val.val
        omega
      exact Relation.ReflTransGen.tail hm hstep
  have hsymm : ∀ a b : (capStruct w).Dom,
      Relation.ReflTransGen (capStruct w).CoOccurs a b →
        Relation.ReflTransGen (capStruct w).CoOccurs b a := by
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

/-- `capStruct` is injective on words over `α × Bool`. -/
theorem capStruct_injective {α : Type u} : Function.Injective (capStruct (α := α)) := by
  intro x y h
  have hlen : x.length = y.length := congrArg FinRelStructure.size h
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h1 : (x[i]'hi₁).1 = (y[i]'hi₂).1 := by
    have hL := relMap_iff_of_finRelStructure_eq h (CapRel.letter (x[i]'hi₁).1) ![⟨i, hi₁⟩]
    change (x[i]'hi₁).1 = (x[i]'hi₁).1 ↔ (y[i]'hi₂).1 = (x[i]'hi₁).1 at hL
    exact (hL.1 rfl).symm
  have h2 : (x[i]'hi₁).2 = (y[i]'hi₂).2 := by
    have hC := relMap_iff_of_finRelStructure_eq h CapRel.capital ![⟨i, hi₁⟩]
    change (x[i]'hi₁).2 = true ↔ (y[i]'hi₂).2 = true at hC
    cases hx : (x[i]'hi₁).2 <;> cases hy : (y[i]'hi₂).2 <;> simp_all
  exact Prod.ext h1 h2

/-- The unconventional text capitalization word model (`main.tex:468-470, 712-730`). -/
def capModel (α : Type u) : WordModel (capLang α) (α × Bool) where
  toFun := capStruct
  injective' := capStruct_injective

/-- A 1-element capitalization structure with optional letter predicate and capitalization flag,
representing `[]`, `[a]`, `[capital]`, and `[capital, a]` in Figure 2 (`main.tex:666-672`). -/
def capUnitStruct {α : Type u} (letOpt : Option α) (isCap : Bool) :
    FinRelStructure (capLang α) where
  size := 1
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r _ =>
        match n, r with
        | 2, CapRel.order => False
        | 1, CapRel.letter a => letOpt = some a
        | 1, CapRel.capital => isCap = true }

/-- Connected isomorphism class of a 1-element capitalization structure. -/
def capUnitClass {α : Type u} (letOpt : Option α) (isCap : Bool) :
    ConnectedStructureClass (capLang α) :=
  ConnectedStructureClass.ofFinRel (capUnitStruct letOpt isCap)
    (FinRelStructure.isConnected_of_size_le_one _ le_rfl)

/-- Domain size of `capUnitClass` is `1`. -/
@[simp]
theorem size_capUnitClass {α : Type u} (letOpt : Option α) (isCap : Bool) :
    (capUnitClass letOpt isCap).size = 1 :=
  ConnectedStructureClass.size_ofFinRel _ _

private theorem isSubfactor_capUnitStruct {α : Type u} {l : Option α} {c : Bool}
    {B : FinRelStructure (capLang α)} (p : B.Dom)
    (hlet : ∀ a, l = some a → RelMap (L := capLang α) (CapRel.letter a) ![p])
    (hcap : c = true → RelMap (L := capLang α) CapRel.capital ![p]) :
    IsSubfactor (capUnitStruct l c) B := by
  rw [isSubfactor_iff_exists_injective_hom]
  refine ⟨FinRelStructure.isConnected_of_size_le_one _ le_rfl, ?_, ?_⟩
  · exact
      { toFun := fun _ => p
        map_fun' := fun {_} f => isEmptyElim f
        map_rel' := fun {n} R t hR => by
          cases R with
          | order => exact False.elim hR
          | letter a =>
            have h1 : ((fun _ : (capUnitStruct l c).Dom => p) ∘ t) = ![p] := by
              funext i; fin_cases i; rfl
            rw [h1]
            exact hlet a hR
          | capital =>
            have h1 : ((fun _ : (capUnitStruct l c).Dom => p) ∘ t) = ![p] := by
              funext i; fin_cases i; rfl
            rw [h1]
            exact hcap hR }
  · intro x y _
    ext
    have hx : x.val.val < 1 := x.val.isLt
    have hy : y.val.val < 1 := y.val.isLt
    change x.val.val = y.val.val
    omega

/-- Subfactor ordering on 1-element capitalization structures. -/
theorem capUnitClass_le_iff {α : Type u} (l₁ l₂ : Option α) (c₁ c₂ : Bool) :
    capUnitClass l₁ c₁ ≤ capUnitClass l₂ c₂ ↔
      (∀ a, l₁ = some a → l₂ = some a) ∧ (c₁ = true → c₂ = true) := by
  rw [capUnitClass, capUnitClass, ConnectedStructureClass.ofFinRel_le_ofFinRel]
  constructor
  · intro hsub
    rcases (isSubfactor_iff_exists_injective_hom _ _).1 hsub with ⟨_, h, _⟩
    refine ⟨fun a ha => ?_, fun hc => ?_⟩
    · exact h.map_rel (CapRel.letter a) ![⟨⟨0, Nat.zero_lt_one⟩⟩] ha
    · exact h.map_rel CapRel.capital ![⟨⟨0, Nat.zero_lt_one⟩⟩] hc
  · rintro ⟨hl, hc⟩
    exact isSubfactor_capUnitStruct ⟨⟨0, Nat.zero_lt_one⟩⟩
      (fun a ha => (FinRelStructure.relMap_dom_iff _ _ _).2 (hl a ha))
      (fun h => (FinRelStructure.relMap_dom_iff _ _ _).2 (hc h))

/-- Figure 2 chain (`main.tex:666-681, 721-723`): `∅ < [] < [a] < [capital, a]`. -/
theorem cap_figure2_chain_letter {α : Type u} (a : α) :
    ConnectedStructureClass.empty (capLang α) < capUnitClass none false ∧
    capUnitClass none false < capUnitClass (some a) false ∧
    capUnitClass (some a) false < capUnitClass (some a) true := by
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le ?_
    intro hEq
    have hsz := congrArg ConnectedStructureClass.size hEq
    simp only [ConnectedStructureClass.size_empty, size_capUnitClass] at hsz
    exact Nat.zero_ne_one hsz
  · rw [lt_iff_le_not_ge, capUnitClass_le_iff, capUnitClass_le_iff]
    refine ⟨⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩, ?_⟩
    rintro ⟨hl, _⟩
    exact nomatch (hl a rfl)
  · rw [lt_iff_le_not_ge, capUnitClass_le_iff, capUnitClass_le_iff]
    refine ⟨⟨fun _ h => h, fun h => (nomatch h)⟩, ?_⟩
    rintro ⟨_, hc⟩
    exact nomatch (hc rfl)

/-- Figure 2 chain (`main.tex:666-681, 721-723`): `[] < [capital] < [capital, a]`. -/
theorem cap_figure2_chain_capital {α : Type u} (a : α) :
    capUnitClass (α := α) none false < capUnitClass (α := α) none true ∧
    capUnitClass (α := α) none true < capUnitClass (some a) true := by
  constructor
  · rw [lt_iff_le_not_ge, capUnitClass_le_iff, capUnitClass_le_iff]
    refine ⟨⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩, ?_⟩
    rintro ⟨_, hc⟩
    exact nomatch (hc rfl)
  · rw [lt_iff_le_not_ge, capUnitClass_le_iff, capUnitClass_le_iff]
    refine ⟨⟨fun _ h => (nomatch h), fun h => h⟩, ?_⟩
    rintro ⟨hl, _⟩
    exact nomatch (hl a rfl)

/-- Single-constraint lowercase language (`main.tex:729`): forbidding the single subfactor
`[capital]` yields exactly the strings containing only lowercase letters. -/
theorem grammarLanguage_capOnly_iff_all_lowercase {α : Type u} (w : List (α × Bool)) :
    w ∈ grammarLanguage (capModel α) 1 {capUnitClass none true} ↔
      ∀ c ∈ w, c.2 = false := by
  rw [mem_grammarLanguage_iff_forall]
  simp only [Set.mem_singleton_iff, forall_eq, mem_subfactK_iff]
  have hsub : (capUnitClass (α := α) none true).SubfactorOf (capModel α w) ↔
      ∃ c ∈ w, c.2 = true := by
    rw [capUnitClass, ConnectedStructureClass.subfactorOf_ofFinRel]
    constructor
    · intro hsub
      rcases (isSubfactor_iff_exists_injective_hom _ _).1 hsub with ⟨_, h, _⟩
      let idx := (h ⟨⟨0, Nat.zero_lt_one⟩⟩).val
      have hcap : (w[idx]).2 = true :=
        h.map_rel CapRel.capital ![⟨⟨0, Nat.zero_lt_one⟩⟩] rfl
      exact ⟨w[idx], List.getElem_mem idx.isLt, hcap⟩
    · rintro ⟨c, hcMem, hcCap⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcMem
      exact isSubfactor_capUnitStruct ⟨⟨i, hi⟩⟩ (fun _ h => nomatch h)
        (fun _ => (FinRelStructure.relMap_dom_iff _ _ _).2 hcCap)
  have hsz : (capUnitClass (α := α) none true).size ≤ 1 := by
    rw [size_capUnitClass]
  constructor
  · intro h c hcMem
    cases hc2 : c.2 with
    | false => rfl
    | true => exact False.elim (h ⟨hsub.2 ⟨c, hcMem, hc2⟩, hsz⟩)
  · intro h ⟨hsubW, _⟩
    rcases hsub.1 hsubW with ⟨c, hcMem, hcCap⟩
    have := h c hcMem
    rw [this] at hcCap
    exact Bool.noConfusion hcCap

/-! ### Section 5.2: Phonological Precedence Model & Samala Sibilant Harmony (`main.tex:732-835`) -/

/-- Binary phonological features from Section 5.2 (`main.tex:794`): anteriority, stridency,
voicing. -/
inductive PhonoFeature : Type
  /-- `±ant` (anteriority). -/
  | ant
  /-- `±str` (stridency). -/
  | str
  /-- `±voi` (voicing). -/
  | voi
deriving DecidableEq

/-- A phonological segment represented by its binary feature bundle (`±ant, ±str, ±voi`). -/
abbrev PhonoSeg := PhonoFeature → Bool

/-- Relation symbols for the unconventional phonological precedence model (`main.tex:794, 819`):
binary precedence `<` and signed unary feature relations `±f`. -/
inductive PhonoRel : ℕ → Type
  /-- Binary precedence relation `<`. -/
  | prec : PhonoRel 2
  /-- Signed unary feature relation `(f, true)` for `+f` and `(f, false)` for `-f`. -/
  | feat : PhonoFeature → Bool → PhonoRel 1

/-- Relational signature of the unconventional phonological precedence model. -/
@[expose]
def phonoLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations := PhonoRel

instance instIsRelationalPhonoLang : phonoLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- Precedence structure for a sequence of phonological segments (`main.tex:794-819`). -/
def phonoStruct (w : List PhonoSeg) : FinRelStructure phonoLang where
  size := w.length
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r t =>
        match n, r with
        | 2, PhonoRel.prec => (t 0).val < (t 1).val
        | 1, PhonoRel.feat f b => w[t 0] f = b }

/-- `phonoStruct` is injective on segment strings. -/
theorem phonoStruct_injective : Function.Injective phonoStruct := by
  intro x y h
  have hlen : x.length = y.length := congrArg FinRelStructure.size h
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  funext f
  have hrel := relMap_iff_of_finRelStructure_eq h (PhonoRel.feat f ((x[i]'hi₁) f)) ![⟨i, hi₁⟩]
  change (x[i]'hi₁) f = (x[i]'hi₁) f ↔ (y[i]'hi₂) f = (x[i]'hi₁) f at hrel
  exact (hrel.1 rfl).symm

/-- The unconventional phonological precedence word model (`main.tex:794-835`). -/
def phonoModel : WordModel phonoLang PhonoSeg where
  toFun := phonoStruct
  injective' := phonoStruct_injective

/-- The single Samala sibilant harmony constraint `[+str, +ant] < [+str, -ant]`
(`main.tex:798, 816`). -/
def samalaConstraintStruct : FinRelStructure phonoLang where
  size := 2
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r t =>
        match n, r with
        | 2, PhonoRel.prec => (t 0).val = 0 ∧ (t 1).val = 1
        | 1, PhonoRel.feat PhonoFeature.str true => True
        | 1, PhonoRel.feat PhonoFeature.ant true => (t 0).val = 0
        | 1, PhonoRel.feat PhonoFeature.ant false => (t 0).val = 1
        | 1, PhonoRel.feat _ _ => False }

/-- `samalaConstraintStruct` is connected. -/
theorem isConnected_samalaConstraintStruct : samalaConstraintStruct.IsConnected := by
  rw [FinRelStructure.isConnected_iff_reflTransGen]
  have h01 : samalaConstraintStruct.CoOccurs ⟨⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩⟩ := by
    rw [FinRelStructure.coOccurs_iff]
    exact ⟨2, PhonoRel.prec, ![⟨⟨0, by decide⟩⟩, ⟨⟨1, by decide⟩⟩],
      ⟨rfl, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have h10 : samalaConstraintStruct.CoOccurs ⟨⟨1, by decide⟩⟩ ⟨⟨0, by decide⟩⟩ := by
    rw [FinRelStructure.coOccurs_iff]
    exact ⟨2, PhonoRel.prec, ![⟨⟨0, by decide⟩⟩, ⟨⟨1, by decide⟩⟩],
      ⟨rfl, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  intro x y
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  fin_cases x <;> fin_cases y
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h10
  · exact Relation.ReflTransGen.refl

/-- Connected class of the Samala sibilant harmony constraint `[+str, +ant] < [+str, -ant]`. -/
def samalaConstraint : ConnectedStructureClass phonoLang :=
  ConnectedStructureClass.ofFinRel samalaConstraintStruct isConnected_samalaConstraintStruct

/-- Segment `s` (`+ant, +str, -voi`, `main.tex:795, 816`). -/
def segS : PhonoSeg
  | .ant => true
  | .str => true
  | .voi => false

/-- Segment `ʃ` (`-ant, +str, -voi`, `main.tex:795, 816`). -/
def segSh : PhonoSeg
  | .ant => false
  | .str => true
  | .voi => false

/-- Segment `z` (`+ant, +str, +voi`, `main.tex:816`). -/
def segZ : PhonoSeg
  | .ant => true
  | .str => true
  | .voi => true

/-- Segment `ʒ` (`-ant, +str, +voi`, `main.tex:816`). -/
def segZh : PhonoSeg
  | .ant => false
  | .str => true
  | .voi => true

/-- Samala sibilant harmony permits `s...s` (`main.tex:816`). -/
theorem samala_allows_ss :
    [segS, segS] ∈ grammarLanguage phonoModel 2 {samalaConstraint} := by
  rw [mem_grammarLanguage_iff_forall]
  rintro _ rfl hmem
  rcases (mem_subfactK_iff phonoModel 2 [segS, segS] samalaConstraint).1 hmem with ⟨hsub, _⟩
  rw [samalaConstraint, ConnectedStructureClass.subfactorOf_ofFinRel] at hsub
  rcases (isSubfactor_iff_exists_injective_hom _ _).1 hsub with ⟨_, h, _⟩
  have hant := h.map_rel (PhonoRel.feat .ant false) ![⟨⟨1, by decide⟩⟩] rfl
  change ([segS, segS][(h ⟨⟨1, by decide⟩⟩).val]) PhonoFeature.ant = false at hant
  have hi : (h ⟨⟨1, by decide⟩⟩).val.val < 2 := (h ⟨⟨1, by decide⟩⟩).val.isLt
  have hval : (h ⟨⟨1, by decide⟩⟩).val.val = 0 ∨ (h ⟨⟨1, by decide⟩⟩).val.val = 1 := by omega
  rcases hval with hv | hv
  · have hEq : (h ⟨⟨1, by decide⟩⟩).val = ⟨0, by decide⟩ := Fin.ext hv
    rw [hEq] at hant
    exact Bool.noConfusion hant
  · have hEq : (h ⟨⟨1, by decide⟩⟩).val = ⟨1, by decide⟩ := Fin.ext hv
    rw [hEq] at hant
    exact Bool.noConfusion hant

/-- The single Samala constraint forbids `s...ʃ` and `z...ʒ` (all disagreeing sibilant pairs,
`main.tex:816`). -/
theorem samala_forbids_disagreeing_sibilants (x y : PhonoSeg)
    (hxStr : x .str = true) (hxAnt : x .ant = true)
    (hyStr : y .str = true) (hyAnt : y .ant = false) :
    [x, y] ∉ grammarLanguage phonoModel 2 {samalaConstraint} := by
  rw [mem_grammarLanguage_iff_forall]
  intro hforb
  apply hforb samalaConstraint (Set.mem_singleton _)
  refine (mem_subfactK_iff phonoModel 2 [x, y] samalaConstraint).2 ⟨?_, ?_⟩
  · rw [samalaConstraint, ConnectedStructureClass.subfactorOf_ofFinRel,
      isSubfactor_iff_exists_injective_hom]
    refine ⟨isConnected_samalaConstraintStruct, ?_, ?_⟩
    · exact
        { toFun := fun i => ⟨⟨i.val.val, i.val.isLt⟩⟩
          map_fun' := fun {_} f => isEmptyElim f
          map_rel' := fun {n} R t hR => by
            cases R with
            | prec =>
              have h0 : (t 0).val.val = 0 := hR.1
              have h1 : (t 1).val.val = 1 := hR.2
              change (t 0).val.val < (t 1).val.val
              omega
            | feat f b =>
              cases f <;> cases b
              · have ht0 : (t 0).val = ⟨1, by decide⟩ := Fin.ext hR
                change ([x, y][(t 0).val]) PhonoFeature.ant = false
                rw [ht0]
                exact hyAnt
              · have ht0 : (t 0).val = ⟨0, by decide⟩ := Fin.ext hR
                change ([x, y][(t 0).val]) PhonoFeature.ant = true
                rw [ht0]
                exact hxAnt
              · exact False.elim hR
              · have hlt : (t 0).val.val < 2 := (t 0).val.isLt
                change ([x, y][(t 0).val.val]'hlt) PhonoFeature.str = true
                generalize (t 0).val.val = idx at hlt
                cases idx with
                | zero => exact hxStr
                | succ m =>
                  cases m with
                  | zero => exact hyStr
                  | succ _ => omega
              · exact False.elim hR
              · exact False.elim hR }
    · intro i j hij
      ext
      exact congrArg (fun d => d.val.val) hij
  · rw [samalaConstraint, ConnectedStructureClass.size_ofFinRel]
    exact le_rfl

/-- Samala forbids `[s, ʃ]`, `[z, ʃ]`, `[s, ʒ]`, and `[z, ʒ]` simultaneously (`main.tex:816`). -/
theorem samala_forbids_four_sibilant_pairs :
    [segS, segSh] ∉ grammarLanguage phonoModel 2 {samalaConstraint} ∧
    [segZ, segSh] ∉ grammarLanguage phonoModel 2 {samalaConstraint} ∧
    [segS, segZh] ∉ grammarLanguage phonoModel 2 {samalaConstraint} ∧
    [segZ, segZh] ∉ grammarLanguage phonoModel 2 {samalaConstraint} :=
  ⟨samala_forbids_disagreeing_sibilants segS segSh rfl rfl rfl rfl,
   samala_forbids_disagreeing_sibilants segZ segSh rfl rfl rfl rfl,
   samala_forbids_disagreeing_sibilants segS segZh rfl rfl rfl rfl,
   samala_forbids_disagreeing_sibilants segZ segZh rfl rfl rfl rfl⟩

/-! ### Joint Non-Vacuity Witness on Intended Domain (`SL_2` over `Σ = {a, b, c}`) -/

/-- Joint non-vacuity witness for Theorem 1 (`bottomUpLearner_solvesLearningProblem`) and
Proposition 3 on the 3-symbol alphabet `Fin 3` (`0 = a, 1 = b, 2 = c`, `main.tex:646-648, 872-876`):
given sample `D = {[0, 1], [1, 0]}` and `k = 2`, Algorithm 1 returns a grammar `G` solving
Definition `def:lp` whose language accepts `[0, 1]` and `[1, 0]` and rejects `[0, 0]` (`aa`),
`[1, 1]` (`bb`), and `[2]` (`c`). -/
theorem nonvacuity_successor_sl2 :
    let M := successorModel (Fin 3)
    let D : Finset (List (Fin 3)) := {[0, 1], [1, 0]}
    let G := bottomUpLearner M 2 D
    SolvesLearningProblem M 2 D G ∧
    [0, 1] ∈ grammarLanguage M 2 G ∧
    [1, 0] ∈ grammarLanguage M 2 G ∧
    [0, 0] ∉ grammarLanguage M 2 G ∧
    [1, 1] ∉ grammarLanguage M 2 G ∧
    [2] ∉ grammarLanguage M 2 G := by
  let M := successorModel (Fin 3)
  let D : Finset (List (Fin 3)) := {[0, 1], [1, 0]}
  let G := bottomUpLearner M 2 D
  have hsol : SolvesLearningProblem M 2 D G := bottomUpLearner_solvesLearningProblem M 2 D
  have hGforbid : ∀ u : List (Fin 3), u.length ≤ 2 →
      (¬ u <:+: [0, 1]) → (¬ u <:+: [1, 0]) → u ∉ grammarLanguage M 2 G := by
    intro u hlen hnot1 hnot2
    let G_u : Set (ConnectedStructureClass (wordOrderLang (Fin 3))) := {successorClass u}
    have hGuSub : G_u ⊆ subfactKUniv M 2 := by
      rintro _ rfl
      refine (mem_subfactKUniv_iff M 2 _).2
        ⟨(mem_subfactUniv_iff M _).2
          ⟨u, (successorClass_subfactorOf_iff u u).2 (List.infix_refl u)⟩,
          by simpa [size_successorClass] using hlen⟩
    have hDcov : ∀ w ∈ D, w ∈ grammarLanguage M 2 G_u := by
      intro w hw
      rw [mem_grammarLanguage_iff_forall]
      rintro _ rfl hmem
      rcases (mem_subfactK_iff M 2 w (successorClass u)).1 hmem with ⟨hsub, _⟩
      have hinf : u <:+: w := (successorClass_subfactorOf_iff u w).1 hsub
      rcases Finset.mem_insert.1 hw with rfl | hw2
      · exact hnot1 hinf
      · rcases Finset.mem_singleton.1 hw2 with rfl
        exact hnot2 hinf
    have hle : grammarLanguage M 2 G ≤ grammarLanguage M 2 G_u :=
      hsol.smallest (grammarLanguage M 2 G_u)
        ((mem_languageClass_iff M 2 _).2 ⟨G_u, hGuSub, rfl⟩) hDcov
    intro huG
    have huGu : u ∈ grammarLanguage M 2 G_u := hle huG
    exact (mem_grammarLanguage_iff_forall M 2 G_u u).1 huGu (successorClass u)
      (Set.mem_singleton _)
      ((mem_subfactK_iff M 2 u (successorClass u)).2
        ⟨(successorClass_subfactorOf_iff u u).2 (List.infix_refl u),
          by simpa [size_successorClass] using hlen⟩)
  refine ⟨hsol, hsol.consistent [0, 1] (by simp [D]), hsol.consistent [1, 0] (by simp [D]),
    hGforbid [0, 0] (by decide) (by decide) (by decide),
    hGforbid [1, 1] (by decide) (by decide) (by decide),
    hGforbid [2] (by decide) (by decide) (by decide)⟩

/-! ### Formalization Note Counterexample 1: Injectivity in Definition 4 (`main.tex:534-545`) -/

/-- Literal non-injective reading of Definition 4 (`main.tex:534-536`), omitting injectivity
of `h : A → B'`. -/
def NonInjSubfactor {L : FirstOrder.Language.{u, u}} (A B : FinRelStructure L) : Prop :=
  A.IsConnected ∧ Nonempty (A.Dom →[L] B.Dom)

/-- A connected 3-element V-structure (`0 ⊳ 1` and `2 ⊳ 1`, all labeled `0`) over
`wordOrderLang (Fin 2)`. -/
def vStructAA : FinRelStructure (wordOrderLang (Fin 2)) where
  size := 3
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {n} r t =>
        match n, r with
        | 2, WordOrderRel.order =>
            ((t 0).val = 0 ∧ (t 1).val = 1) ∨ ((t 0).val = 2 ∧ (t 1).val = 1)
        | 1, WordOrderRel.symbol 0 => True
        | 1, WordOrderRel.symbol 1 => False }

/-- `vStructAA` is connected (`0 ⊳ 1` and `2 ⊳ 1`). -/
theorem isConnected_vStructAA : vStructAA.IsConnected := by
  rw [FinRelStructure.isConnected_iff_reflTransGen]
  have h01 : vStructAA.CoOccurs ⟨⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩⟩ :=
    (FinRelStructure.coOccurs_iff _ _ _).2
      ⟨2, WordOrderRel.order, ![⟨⟨0, by decide⟩⟩, ⟨⟨1, by decide⟩⟩],
        Or.inl ⟨rfl, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have h10 : vStructAA.CoOccurs ⟨⟨1, by decide⟩⟩ ⟨⟨0, by decide⟩⟩ :=
    (FinRelStructure.coOccurs_iff _ _ _).2
      ⟨2, WordOrderRel.order, ![⟨⟨0, by decide⟩⟩, ⟨⟨1, by decide⟩⟩],
        Or.inl ⟨rfl, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  have h21 : vStructAA.CoOccurs ⟨⟨2, by decide⟩⟩ ⟨⟨1, by decide⟩⟩ :=
    (FinRelStructure.coOccurs_iff _ _ _).2
      ⟨2, WordOrderRel.order, ![⟨⟨2, by decide⟩⟩, ⟨⟨1, by decide⟩⟩],
        Or.inr ⟨rfl, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have h12 : vStructAA.CoOccurs ⟨⟨1, by decide⟩⟩ ⟨⟨2, by decide⟩⟩ :=
    (FinRelStructure.coOccurs_iff _ _ _).2
      ⟨2, WordOrderRel.order, ![⟨⟨2, by decide⟩⟩, ⟨⟨1, by decide⟩⟩],
        Or.inr ⟨rfl, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  intro x y
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  fin_cases x <;> fin_cases y
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact Relation.ReflTransGen.single h10
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact (Relation.ReflTransGen.single h21).tail h10
  · exact Relation.ReflTransGen.single h21
  · exact Relation.ReflTransGen.refl

/-- Counterexample for Definition 4 (`main.tex:534-545`): without requiring `h` to be injective
(bijective onto the restriction `B'`), `vStructAA` (size 3) and `M^⊳(aa)` (size 2) are mutual
non-injective subfactors despite being non-isomorphic, so the relation fails antisymmetry up to
isomorphism. -/
theorem not_antisymm_nonInjSubfactor :
    NonInjSubfactor vStructAA (successorStruct [(0 : Fin 2), 0]) ∧
    NonInjSubfactor (successorStruct [(0 : Fin 2), 0]) vStructAA ∧
    IsEmpty (vStructAA.Dom ≃[wordOrderLang (Fin 2)] (successorStruct [(0 : Fin 2), 0]).Dom) := by
  have hsz2 : (successorStruct [(0 : Fin 2), 0]).size = 2 := by
    rw [size_successorStruct]; rfl
  refine ⟨⟨isConnected_vStructAA, ⟨?_⟩⟩, ⟨isConnected_successorStruct _, ⟨?_⟩⟩, ⟨?_⟩⟩
  · exact
      { toFun := fun i =>
          if i.val.val = 1 then ⟨⟨1, by omega⟩⟩ else ⟨⟨0, by omega⟩⟩
        map_fun' := fun {_} f => isEmptyElim f
        map_rel' := fun {n} R t hR => by
          cases R with
          | order =>
            rw [relMap_order_successorStruct_iff]
            rcases hR with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
          | symbol s =>
            fin_cases s
            · rw [relMap_symbol_successorStruct_iff]
              by_cases h1 : (t 0).val.val = 1 <;> simp [h1]
            · exact False.elim hR }
  · exact
      { toFun := fun i => ⟨⟨i.val.val, by
          have := i.val.isLt
          change i.val.val < 3
          omega⟩⟩
        map_fun' := fun {_} f => isEmptyElim f
        map_rel' := fun {n} R t hR => by
          cases R with
          | order =>
            rw [relMap_order_successorStruct_iff] at hR
            have h0 := (t 0).val.isLt
            have h1 := (t 1).val.isLt
            left
            change (t 0).val.val = 0 ∧ (t 1).val.val = 1
            omega
          | symbol s =>
            rw [relMap_symbol_successorStruct_iff] at hR
            fin_cases s
            · trivial
            · have h0 := (t 0).val.isLt
              have hlen2 : [(0 : Fin 2), 0].length = 2 := rfl
              have hval : [(0 : Fin 2), 0][(t 0).val.val]'(by omega) = (1 : Fin 2) := hR
              have hv : (t 0).val.val = 0 ∨ (t 0).val.val = 1 := by omega
              rcases hv with hv | hv <;> simp [hv] at hval }
  · intro e
    have hcard := Fintype.card_congr e.toEquiv
    simp only [FinRelStructure.card_dom, hsz2] at hcard
    change (3 : ℕ) = 2 at hcard
    omega

/-! ### Formalization Note Counterexample 2: Subscript `k` in Remark 1 (`main.tex:578-580`) -/

/-- Counterexample for Remark 1 part 1 (`main.tex:579`): for `M = M^⊳` over `Fin 2`, `k = 1`,
and `w = [0, 1]`, the size-bounded set `Subfact_1(M^⊳, [0, 1])` is NOT an ideal in
`Subfact(M^⊳, Σ*)` because `[0]` and `[1]` have no common upper bound of size `≤ 1` inside
`Subfact(M^⊳, [0, 1])`. -/
theorem not_isIdeal_subfactKInPoset_counterexample :
    ¬ Order.IsIdeal (subfactKInPoset (successorModel (Fin 2)) 1 [0, 1]) := by
  intro hIdeal
  let M := successorModel (Fin 2)
  let c0 : SubfactPoset M :=
    ⟨successorClass [0],
      (mem_subfactUniv_iff M _).2
        ⟨[0], (successorClass_subfactorOf_iff [0] [0]).2 (List.infix_refl [0])⟩⟩
  let c1 : SubfactPoset M :=
    ⟨successorClass [1],
      (mem_subfactUniv_iff M _).2
        ⟨[1], (successorClass_subfactorOf_iff [1] [1]).2 (List.infix_refl [1])⟩⟩
  have hc0 : c0 ∈ subfactKInPoset M 1 [0, 1] := by
    rw [mem_subfactKInPoset_iff]
    refine ⟨(successorClass_subfactorOf_iff [0] [0, 1]).2 ⟨[], [1], rfl⟩, ?_⟩
    rw [size_successorClass]
    exact le_rfl
  have hc1 : c1 ∈ subfactKInPoset M 1 [0, 1] := by
    rw [mem_subfactKInPoset_iff]
    refine ⟨(successorClass_subfactorOf_iff [1] [0, 1]).2 ⟨[0], [], rfl⟩, ?_⟩
    rw [size_successorClass]
    exact le_rfl
  rcases hIdeal.Directed c0 hc0 c1 hc1 with ⟨z, hz, hc0z, hc1z⟩
  rcases z with ⟨zc, _⟩
  induction zc using ConnectedStructureClass.ind with
  | h Z hZ =>
    rcases (mem_subfactKInPoset_iff M 1 [0, 1] _).1 hz with ⟨hzSub, hzSize⟩
    rw [ConnectedStructureClass.subfactorOf_ofFinRel, successorModel_apply] at hzSub
    rw [ConnectedStructureClass.size_ofFinRel] at hzSize
    have hc0z' : IsSubfactor (successorStruct [(0 : Fin 2)]) Z := by
      have hle : successorClass [(0 : Fin 2)] ≤ ConnectedStructureClass.ofFinRel Z hZ := hc0z
      rw [successorClass_eq_ofFinRel, ConnectedStructureClass.ofFinRel_le_ofFinRel] at hle
      exact hle
    have hc1z' : IsSubfactor (successorStruct [(1 : Fin 2)]) Z := by
      have hle : successorClass [(1 : Fin 2)] ≤ ConnectedStructureClass.ofFinRel Z hZ := hc1z
      rw [successorClass_eq_ofFinRel, ConnectedStructureClass.ofFinRel_le_ofFinRel] at hle
      exact hle
    rcases (isSubfactor_iff_exists_injective_hom _ _).1 hzSub with ⟨_, hzHom, _⟩
    rcases (isSubfactor_iff_exists_injective_hom _ _).1 hc0z' with ⟨_, h0, _⟩
    rcases (isSubfactor_iff_exists_injective_hom _ _).1 hc1z' with ⟨_, h1, _⟩
    have h0sz : 0 < (successorStruct [(0 : Fin 2)]).size := by rw [size_successorStruct]; decide
    have h1sz : 0 < (successorStruct [(1 : Fin 2)]).size := by rw [size_successorStruct]; decide
    let p0 : Z.Dom := h0 ⟨⟨0, h0sz⟩⟩
    let p1 : Z.Dom := h1 ⟨⟨0, h1sz⟩⟩
    have hp01 : p0 = p1 := by
      ext
      have hlt0 := p0.val.isLt
      have hlt1 := p1.val.isLt
      change p0.val.val = p1.val.val
      omega
    have hR0 : RelMap (L := wordOrderLang (Fin 2)) (WordOrderRel.symbol 0) ![p0] := by
      have hm := h0.map_rel (WordOrderRel.symbol 0) ![⟨⟨0, h0sz⟩⟩]
        ((relMap_symbol_successorStruct_iff _ _ _).2 rfl)
      have hEq : (h0 ∘ ![⟨⟨0, h0sz⟩⟩]) = ![p0] := by
        funext i; fin_cases i; rfl
      simpa [hEq] using hm
    have hR1 : RelMap (L := wordOrderLang (Fin 2)) (WordOrderRel.symbol 1) ![p1] := by
      have hm := h1.map_rel (WordOrderRel.symbol 1) ![⟨⟨0, h1sz⟩⟩]
        ((relMap_symbol_successorStruct_iff _ _ _).2 rfl)
      have hEq : (h1 ∘ ![⟨⟨0, h1sz⟩⟩]) = ![p1] := by
        funext i; fin_cases i; rfl
      simpa [hEq] using hm
    have hW0 := hzHom.map_rel (WordOrderRel.symbol 0) ![p0] hR0
    have hW1 := hzHom.map_rel (WordOrderRel.symbol 1) ![p1] hR1
    rw [← hp01] at hW1
    rw [relMap_symbol_successorStruct_iff] at hW0 hW1
    have h01 : (0 : Fin 2) = 1 := hW0.symm.trans hW1
    exact absurd h01 (by decide)

/-- Counterexample for Remark 1 part 2 (`main.tex:580`): the size-bounded superfactor set
`{ c ∈ Subfact(M^⊳, Σ*) | M^⊳([0, 1]) ≤ c ∧ |c| ≤ 1 }` is empty and therefore not a filter. -/
theorem not_isPFilter_supfactK_counterexample :
    let M := successorModel (Fin 2)
    let w : List (Fin 2) := [0, 1]
    let hw : (M w).IsConnected := by
      rw [successorModel_apply]
      exact isConnected_successorStruct w
    let supK : Set (SubfactPoset M) :=
      { c | wordClassInPoset M w hw ≤ c ∧ c.1.size ≤ 1 }
    ¬ Order.IsPFilter supK := by
  intro M w hw supK hFilt
  rcases hFilt.Nonempty with ⟨c, hle, hsz⟩
  have hle' : (wordClassInPoset M w hw).1 ≤ (OrderDual.ofDual c).1 := hle
  have hszle := ConnectedStructureClass.size_le_size_of_le hle'
  rw [wordClassInPoset_val, ConnectedStructureClass.size_ofFinRel, successorModel_apply,
    size_successorStruct] at hszle
  have hsz' : (OrderDual.ofDual c).1.size ≤ 1 := hsz
  change (2 : ℕ) ≤ (OrderDual.ofDual c).1.size at hszle
  omega

/-! ### Formalization Note Counterexample 3: Algorithm 1 Proof Step (`main.tex:974-980`) -/

private theorem capFin1_subfactK_eq_five (x : SubfactK (capModel (Fin 1)) 1) :
    x.1 = ConnectedStructureClass.empty (capLang (Fin 1)) ∨
    x.1 = capUnitClass none false ∨
    x.1 = capUnitClass (some 0) false ∨
    x.1 = capUnitClass none true ∨
    x.1 = capUnitClass (some 0) true := by
  rcases x with ⟨c, hc⟩
  have hsz : c.size ≤ 1 := ((mem_subfactKUniv_iff _ 1 c).1 hc).2
  induction c using ConnectedStructureClass.ind with
  | h A hA =>
    rw [ConnectedStructureClass.size_ofFinRel] at hsz
    by_cases h0 : A.size = 0
    · left
      rw [ConnectedStructureClass.empty_eq_ofFinRel, ConnectedStructureClass.ofFinRel_eq_iff]
      let _ : IsEmpty A.Dom := ⟨fun p => by have := p.val.isLt; omega⟩
      refine ⟨{ toFun := fun p => isEmptyElim p
                invFun := fun p => isEmptyElim p
                left_inv := fun p => isEmptyElim p
                right_inv := fun p => isEmptyElim p
                map_fun' := fun {_} f => isEmptyElim f
                map_rel' := fun {n} R t => by
                  cases R with
                  | order => exact isEmptyElim (t 0)
                  | letter a => exact isEmptyElim (t 0)
                  | capital => exact isEmptyElim (t 0) }⟩
    · have h1 : A.size = 1 := by omega
      classical
      let p0 : A.Dom := ⟨⟨0, by omega⟩⟩
      have hnoOrd : ∀ t : Fin 2 → A.Dom,
          ¬ RelMap (L := capLang (Fin 1)) CapRel.order t := by
        intro t hord
        rcases ((mem_subfactUniv_iff _ _).1
          ((mem_subfactKUniv_iff _ 1 _).1 hc).1) with ⟨w, hw⟩
        rw [ConnectedStructureClass.subfactorOf_ofFinRel] at hw
        rcases (isSubfactor_iff_exists_injective_hom _ _).1 hw with ⟨_, f, _⟩
        have hord' := f.map_rel CapRel.order t hord
        have ht01 : t 0 = t 1 := by
          ext
          have := (t 0).val.isLt
          have := (t 1).val.isLt
          change (t 0).val.val = (t 1).val.val
          omega
        have hord'' : (f (t 0)).val.val + 1 = (f (t 1)).val.val := hord'
        rw [ht01] at hord''
        omega
      let hasLet : Bool := decide (RelMap (L := capLang (Fin 1)) (CapRel.letter 0) ![p0])
      let hasCap : Bool := decide (RelMap (L := capLang (Fin 1)) CapRel.capital ![p0])
      have hEqUnit : ConnectedStructureClass.ofFinRel A hA =
          capUnitClass (if hasLet then some 0 else none) hasCap := by
        rw [capUnitClass, ConnectedStructureClass.ofFinRel_eq_iff]
        refine ⟨{ toFun := fun _ => ⟨⟨0, Nat.zero_lt_one⟩⟩
                  invFun := fun _ => p0
                  left_inv := fun x => by
                    ext
                    have := x.val.isLt
                    change 0 = x.val.val
                    omega
                  right_inv := fun x => by
                    ext
                    have hlt : x.val.val < 1 := x.val.isLt
                    change 0 = x.val.val
                    omega
                  map_fun' := fun {_} f => isEmptyElim f
                  map_rel' := fun {n} R t => by
                    cases R with
                    | order =>
                      exact ⟨False.elim, fun h => False.elim (hnoOrd t h)⟩
                    | letter a =>
                      have ha : a = 0 := Subsingleton.elim a 0
                      subst ha
                      have htEq : t = ![p0] := by
                        funext i
                        have hi : i = 0 := Subsingleton.elim i 0
                        subst hi
                        ext
                        have := (t 0).val.isLt
                        change (t 0).val.val = 0
                        omega
                      rw [htEq]
                      cases hl : hasLet
                      · have hDom := FinRelStructure.relMap_dom_iff
                          (capUnitStruct (if false = true then some (0 : Fin 1) else none) hasCap)
                          (CapRel.letter 0) ((fun _ => ⟨⟨0, Nat.zero_lt_one⟩⟩) ∘ ![p0])
                        have hnot : ¬ RelMap (L := capLang (Fin 1)) (CapRel.letter 0) ![p0] :=
                          of_decide_eq_false hl
                        refine ⟨fun h => ?_, fun h => False.elim (hnot h)⟩
                        have hEq : (none : Option (Fin 1)) = some 0 := hDom.1 h
                        exact nomatch hEq
                      · have hDom := FinRelStructure.relMap_dom_iff
                          (capUnitStruct (if true = true then some (0 : Fin 1) else none) hasCap)
                          (CapRel.letter 0) ((fun _ => ⟨⟨0, Nat.zero_lt_one⟩⟩) ∘ ![p0])
                        have hyes : RelMap (L := capLang (Fin 1)) (CapRel.letter 0) ![p0] :=
                          of_decide_eq_true hl
                        exact ⟨fun _ => hyes, fun _ => hDom.2 rfl⟩
                    | capital =>
                      have htEq : t = ![p0] := by
                        funext i
                        have hi : i = 0 := Subsingleton.elim i 0
                        subst hi
                        ext
                        have := (t 0).val.isLt
                        change (t 0).val.val = 0
                        omega
                      rw [htEq]
                      cases hcp : hasCap
                      · have hDom := FinRelStructure.relMap_dom_iff
                          (capUnitStruct (if hasLet = true then some (0 : Fin 1) else none) false)
                          CapRel.capital ((fun _ => ⟨⟨0, Nat.zero_lt_one⟩⟩) ∘ ![p0])
                        have hnot : ¬ RelMap (L := capLang (Fin 1)) CapRel.capital ![p0] :=
                          of_decide_eq_false hcp
                        refine ⟨fun h => ?_, fun h => False.elim (hnot h)⟩
                        have hEq : false = true := hDom.1 h
                        exact nomatch hEq
                      · have hDom := FinRelStructure.relMap_dom_iff
                          (capUnitStruct (if hasLet = true then some (0 : Fin 1) else none) true)
                          CapRel.capital ((fun _ => ⟨⟨0, Nat.zero_lt_one⟩⟩) ∘ ![p0])
                        have hyes : RelMap (L := capLang (Fin 1)) CapRel.capital ![p0] :=
                          of_decide_eq_true hcp
                        exact ⟨fun _ => hyes, fun _ => hDom.2 rfl⟩ }⟩
      change ConnectedStructureClass.ofFinRel A hA = _ ∨ _
      cases hl : hasLet <;> cases hcp : hasCap <;> simp_all

/-- Counterexample for Algorithm 1's proof step (`main.tex:974-980`): on the paper's own
capitalization model (`capModel (Fin 1)`, `k = 1`, `D = {[(0, false)]}`), there exists a valid
FIFO queue ordering `ord` for which Algorithm 1 (`bottomUpLearnerWith`) outputs both `[capital]`
and `[capital, a]` (with `[capital] < [capital, a]`), so the output is NOT an antichain — even
though Theorem 1 (`SolvesLearningProblem`) still holds. -/
theorem bottomUpLearnerWith_not_antichain_counterexample :
    ∃ ord : QueueOrder (SubfactK (capModel (Fin 1)) 1),
      ¬ IsAntichain (· ≤ ·)
          (bottomUpLearnerWith (capModel (Fin 1)) 1 {[(0, false)]} ord) ∧
        SolvesLearningProblem (capModel (Fin 1)) 1 {[(0, false)]}
          (bottomUpLearnerWith (capModel (Fin 1)) 1 {[(0, false)]} ord) := by
  classical
  let M := capModel (Fin 1)
  let D : Finset (List (Fin 1 × Bool)) := {[(0, false)]}
  have hmemU : ∀ l c, capUnitClass (α := Fin 1) l c ∈ subfactKUniv M 1 := by
    intro l c
    refine (mem_subfactKUniv_iff M 1 _).2
      ⟨(mem_subfactUniv_iff M _).2 ⟨[(0, true)], ?_⟩, by rw [size_capUnitClass]⟩
    rw [capUnitClass, ConnectedStructureClass.subfactorOf_ofFinRel]
    exact isSubfactor_capUnitStruct ⟨⟨0, Nat.zero_lt_one⟩⟩
      (fun a _ => (FinRelStructure.relMap_dom_iff _ _ _).2 (Subsingleton.elim _ a))
      (fun _ => (FinRelStructure.relMap_dom_iff _ _ _).2 rfl)
  let s0 : SubfactK M 1 := ⊥
  let sBlank : SubfactK M 1 := ⟨capUnitClass none false, hmemU none false⟩
  let sA : SubfactK M 1 := ⟨capUnitClass (some 0) false, hmemU (some 0) false⟩
  let sCap : SubfactK M 1 := ⟨capUnitClass none true, hmemU none true⟩
  let sCapA : SubfactK M 1 := ⟨capUnitClass (some 0) true, hmemU (some 0) true⟩
  have hfive : ∀ x : SubfactK M 1,
      x = s0 ∨ x = sBlank ∨ x = sA ∨ x = sCap ∨ x = sCapA := by
    intro x
    rcases capFin1_subfactK_eq_five x with h | h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))
  have h0B : s0 < sBlank := (cap_figure2_chain_letter (0 : Fin 1)).1
  have hBA : sBlank < sA := (cap_figure2_chain_letter (0 : Fin 1)).2.1
  have hACA : sA < sCapA := (cap_figure2_chain_letter (0 : Fin 1)).2.2
  have hBCap : sBlank < sCap := (cap_figure2_chain_capital (0 : Fin 1)).1
  have hCapCA : sCap < sCapA := (cap_figure2_chain_capital (0 : Fin 1)).2
  have hACap_not_le : ¬ sA ≤ sCap := by
    change ¬ capUnitClass (some (0 : Fin 1)) false ≤ capUnitClass none true
    rw [capUnitClass_le_iff]
    rintro ⟨hl, _⟩
    exact nomatch (hl 0 rfl)
  have hCapA_not_le : ¬ sCap ≤ sA := by
    change ¬ capUnitClass none true ≤ capUnitClass (some (0 : Fin 1)) false
    rw [capUnitClass_le_iff]
    rintro ⟨_, hc⟩
    exact Bool.noConfusion (hc rfl)
  have hne_0_B : s0 ≠ sBlank := h0B.ne
  have hne_0_A : s0 ≠ sA := (h0B.trans hBA).ne
  have hne_0_Cap : s0 ≠ sCap := (h0B.trans hBCap).ne
  have hne_0_CapA : s0 ≠ sCapA := (h0B.trans (hBA.trans hACA)).ne
  have hne_B_A : sBlank ≠ sA := hBA.ne
  have hne_B_Cap : sBlank ≠ sCap := hBCap.ne
  have hne_B_CapA : sBlank ≠ sCapA := (hBA.trans hACA).ne
  have hne_A_Cap : sA ≠ sCap := fun h => hACap_not_le h.le
  have hne_A_CapA : sA ≠ sCapA := hACA.ne
  have hne_Cap_CapA : sCap ≠ sCapA := hCapCA.ne
  -- Explicit priority order placing `sA` before `sCap`: `[s0, sBlank, sA, sCap, sCapA]`.
  let fullList : List (SubfactK M 1) := [s0, sBlank, sA, sCap, sCapA]
  have hfullNodup : fullList.Nodup := by
    simp [fullList, hne_0_B, hne_0_A, hne_0_Cap, hne_0_CapA, hne_B_A, hne_B_Cap, hne_B_CapA,
      hne_A_Cap, hne_A_CapA, hne_Cap_CapA]
  have hfullMem : ∀ x : SubfactK M 1, x ∈ fullList := by
    intro x
    rcases hfive x with rfl | rfl | rfl | rfl | rfl <;> simp [fullList]
  let ord : QueueOrder (SubfactK M 1) :=
    { toList := fun S => fullList.filter (fun x => decide (x ∈ S))
      nodup := fun S => hfullNodup.filter _
      mem_iff := fun S x => by
        simp [List.mem_filter, hfullMem x] }
  -- Compute `nextSupFact` at `s0`, `sBlank`, and `sA`.
  have hnext0 : nextSupFact M 1 s0 = {sBlank} := by
    ext x
    rw [mem_nextSupFact_iff_strict, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hno⟩
      rcases hfive x with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hlt)
      · rfl
      · exact False.elim (hno sBlank h0B hBA)
      · exact False.elim (hno sBlank h0B hBCap)
      · exact False.elim (hno sBlank h0B (hBA.trans hACA))
    · rintro rfl
      refine ⟨h0B, fun u h0u huB => ?_⟩
      rcases hfive u with rfl | rfl | rfl | rfl | rfl
      · exact lt_irrefl _ h0u
      · exact lt_irrefl _ huB
      · exact (hBA.trans huB).false
      · exact (hBCap.trans huB).false
      · exact ((hBA.trans hACA).trans huB).false
  have hnextB : nextSupFact M 1 sBlank = {sA, sCap} := by
    ext x
    rw [mem_nextSupFact_iff_strict, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hno⟩
      rcases hfive x with rfl | rfl | rfl | rfl | rfl
      · exact False.elim ((h0B.trans hlt).false)
      · exact False.elim (lt_irrefl _ hlt)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hno sA hBA hACA)
    · rintro (rfl | rfl)
      · refine ⟨hBA, fun u hBu huA => ?_⟩
        rcases hfive u with rfl | rfl | rfl | rfl | rfl
        · exact (h0B.trans hBu).false
        · exact lt_irrefl _ hBu
        · exact lt_irrefl _ huA
        · exact hCapA_not_le huA.le
        · exact (hACA.trans huA).false
      · refine ⟨hBCap, fun u hBu huCap => ?_⟩
        rcases hfive u with rfl | rfl | rfl | rfl | rfl
        · exact (h0B.trans hBu).false
        · exact lt_irrefl _ hBu
        · exact hACap_not_le huCap.le
        · exact lt_irrefl _ huCap
        · exact (hCapCA.trans huCap).false
  have hnextA : nextSupFact M 1 sA = {sCapA} := by
    ext x
    rw [mem_nextSupFact_iff_strict, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, _⟩
      rcases hfive x with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (((h0B.trans hBA).trans hlt).false)
      · exact False.elim ((hBA.trans hlt).false)
      · exact False.elim (lt_irrefl _ hlt)
      · exact False.elim (hACap_not_le hlt.le)
      · rfl
    · rintro rfl
      refine ⟨hACA, fun u hAu huCA => ?_⟩
      rcases hfive u with rfl | rfl | rfl | rfl | rfl
      · exact ((h0B.trans hBA).trans hAu).false
      · exact (hBA.trans hAu).false
      · exact lt_irrefl _ hAu
      · exact hACap_not_le hAu.le
      · exact lt_irrefl _ huCA
  -- Observation status on `D = {[(0, false)]}`:
  have hobsA : ∃ x ∈ D, sA.1.SubfactorOf (M x) := by
    refine ⟨[(0, false)], Finset.mem_singleton_self _, ?_⟩
    rw [show sA.1 = capUnitClass (some 0) false from rfl,
      capUnitClass, ConnectedStructureClass.subfactorOf_ofFinRel]
    exact isSubfactor_capUnitStruct ⟨⟨0, Nat.zero_lt_one⟩⟩
      (fun a _ => (FinRelStructure.relMap_dom_iff _ _ _).2 (Subsingleton.elim _ a))
      (fun h => nomatch h)
  have hobsB : ∃ x ∈ D, sBlank.1.SubfactorOf (M x) := by
    rcases hobsA with ⟨x, hx, hsub⟩
    exact ⟨x, hx, ConnectedStructureClass.subfactorOf_of_le hBA.le hsub⟩
  have hobs0 : ∃ x ∈ D, s0.1.SubfactorOf (M x) := by
    rcases hobsB with ⟨x, hx, hsub⟩
    exact ⟨x, hx, ConnectedStructureClass.subfactorOf_of_le h0B.le hsub⟩
  have hunobsCap : ¬ ∃ x ∈ D, sCap.1.SubfactorOf (M x) := by
    rintro ⟨x, hx, hsub⟩
    rcases Finset.mem_singleton.1 hx with rfl
    have hlow : [(0, false)] ∈ grammarLanguage M 1 {capUnitClass none true} :=
      (grammarLanguage_capOnly_iff_all_lowercase [(0, false)]).2 (by simp)
    exact (mem_grammarLanguage_iff_forall M 1 _ _).1 hlow (capUnitClass none true)
      (Set.mem_singleton _)
      ((mem_subfactK_iff M 1 _ _).2 ⟨hsub, by rw [size_capUnitClass]⟩)
  have hunobsCapA : ¬ ∃ x ∈ D, sCapA.1.SubfactorOf (M x) := by
    rintro ⟨x, hx, hsub⟩
    exact hunobsCap ⟨x, hx, ConnectedStructureClass.subfactorOf_of_le hCapCA.le hsub⟩
  -- Execute the 5 steps of `bottomUpLearnerLoop M 1 D ord [s0] ∅ ∅`.
  let V1 := insertSubfact M 1 s0 ∅
  let V2 := insertSubfact M 1 sBlank V1
  let V3 := insertSubfact M 1 sA V2
  let V4 := insertSubfact M 1 sCap V3
  let V5 := insertSubfact M 1 sCapA V4
  let G4 := insertSubfact M 1 sCap ∅
  let G5 := insertSubfact M 1 sCapA G4
  have hF1 : filterCandidates M 1 ∅ V1 s0 = {sBlank} := by
    ext x
    rw [mem_filterCandidates_iff, hnext0, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, by rw [show sBlank.1 = capUnitClass none false from rfl, size_capUnitClass],
        fun ⟨_, hg, _⟩ => Finset.notMem_empty _ hg, ?_⟩
      rw [mem_insertSubfact_iff]
      rintro (hEq | hEmp)
      · exact hne_0_B hEq.symm
      · exact Finset.notMem_empty _ hEmp
  have hF2 : filterCandidates M 1 ∅ V2 sBlank = {sA, sCap} := by
    ext x
    rw [mem_filterCandidates_iff, hnextB, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl,
          by rw [show sA.1 = capUnitClass (some 0) false from rfl, size_capUnitClass],
          fun ⟨_, hg, _⟩ => Finset.notMem_empty _ hg, ?_⟩
        simp only [V2, V1, mem_insertSubfact_iff, Finset.notMem_empty, or_false]
        rintro (h | h)
        · exact hne_B_A h.symm
        · exact hne_0_A h.symm
      · refine ⟨Or.inr rfl,
          by rw [show sCap.1 = capUnitClass none true from rfl, size_capUnitClass],
          fun ⟨_, hg, _⟩ => Finset.notMem_empty _ hg, ?_⟩
        simp only [V2, V1, mem_insertSubfact_iff, Finset.notMem_empty, or_false]
        rintro (h | h)
        · exact hne_B_Cap h.symm
        · exact hne_0_Cap h.symm
  have hF3 : filterCandidates M 1 ∅ V3 sA = {sCapA} := by
    ext x
    rw [mem_filterCandidates_iff, hnextA, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl,
        by rw [show sCapA.1 = capUnitClass (some 0) true from rfl, size_capUnitClass],
        fun ⟨_, hg, _⟩ => Finset.notMem_empty _ hg, ?_⟩
      simp only [V3, V2, V1, mem_insertSubfact_iff, Finset.notMem_empty, or_false]
      rintro (h | h | h)
      · exact hne_A_CapA h.symm
      · exact hne_B_CapA h.symm
      · exact hne_0_CapA h.symm
  have hL1 : ord.toList {sBlank} = [sBlank] := by
    simp [ord, fullList, hne_0_B, hne_B_A.symm, hne_B_Cap.symm, hne_B_CapA.symm]
  have hL2 : ord.toList {sA, sCap} = [sA, sCap] := by
    simp [ord, fullList, hne_0_A, hne_0_Cap, hne_B_A, hne_B_Cap,
      hne_A_CapA.symm, hne_Cap_CapA.symm]
  have hL3 : ord.toList {sCapA} = [sCapA] := by
    simp [ord, fullList, hne_0_CapA, hne_B_CapA, hne_A_CapA, hne_Cap_CapA]
  have hrun : bottomUpLearnerLoop M 1 D ord [s0] ∅ ∅ = (G5, V5) := by
    rw [bottomUpLearnerLoop_cons_obs M 1 D ord s0 [] ∅ ∅ hobs0]
    change bottomUpLearnerLoop M 1 D ord ([] ++ ord.toList (filterCandidates M 1 ∅ V1 s0)) ∅ V1 = _
    rw [hF1, hL1, List.nil_append]
    rw [bottomUpLearnerLoop_cons_obs M 1 D ord sBlank [] ∅ V1 hobsB]
    change bottomUpLearnerLoop M 1 D ord
      ([] ++ ord.toList (filterCandidates M 1 ∅ V2 sBlank)) ∅ V2 = _
    rw [hF2, hL2, List.nil_append]
    rw [bottomUpLearnerLoop_cons_obs M 1 D ord sA [sCap] ∅ V2 hobsA]
    change bottomUpLearnerLoop M 1 D ord
      ([sCap] ++ ord.toList (filterCandidates M 1 ∅ V3 sA)) ∅ V3 = _
    rw [hF3, hL3]
    change bottomUpLearnerLoop M 1 D ord [sCap, sCapA] ∅ V3 = _
    rw [bottomUpLearnerLoop_cons_unobs M 1 D ord sCap [sCapA] ∅ V3 hunobsCap]
    change bottomUpLearnerLoop M 1 D ord [sCapA] G4 V4 = _
    rw [bottomUpLearnerLoop_cons_unobs M 1 D ord sCapA [] G4 V4 hunobsCapA]
    exact bottomUpLearnerLoop_nil M 1 D ord G5 V5
  refine ⟨ord, ?_, bottomUpLearnerWith_solvesLearningProblem M 1 D ord⟩
  intro hanti
  have hCapMem : sCap.1 ∈ bottomUpLearnerWith M 1 D ord := by
    rw [mem_bottomUpLearnerWith_iff]
    refine ⟨sCap, ?_, rfl⟩
    change sCap ∈ (bottomUpLearnerLoop M 1 D ord [s0] ∅ ∅).1
    rw [hrun]
    exact (mem_insertSubfact_iff M 1 sCapA sCap G4).2
      (Or.inr ((mem_insertSubfact_iff M 1 sCap sCap ∅).2 (Or.inl rfl)))
  have hCapAMem : sCapA.1 ∈ bottomUpLearnerWith M 1 D ord := by
    rw [mem_bottomUpLearnerWith_iff]
    refine ⟨sCapA, ?_, rfl⟩
    change sCapA ∈ (bottomUpLearnerLoop M 1 D ord [s0] ∅ ∅).1
    rw [hrun]
    exact (mem_insertSubfact_iff M 1 sCapA sCapA G4).2 (Or.inl rfl)
  exact hanti hCapMem hCapAMem (fun h => hCapCA.ne (Subtype.ext h)) hCapCA.le

end Papers.arxiv_1906_07886
