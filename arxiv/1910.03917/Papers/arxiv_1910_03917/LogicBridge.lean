module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling, "Clause Set
   Cycles and Induction", arXiv:1910.03917, https://arxiv.org/abs/1910.03917, DOI:
   https://doi.org/10.23638/LMCS-16(4:11)2020 (LMCS 16(4:11), 2020). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof
public import PaperLib.ModelTheory.MultiSorted.Basic
public import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability

/-!
# Proof-Theoretic Bridges: Universal Herbrand Theorem and Multi-Sorted Completeness

This module provides two reusable proof-theoretic bridges used throughout the formalization of
*Clause Set Cycles and Induction* (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`):

1. **Universal Herbrand Theorem** (`exists_fin_terms_of_universal_proves_all_ex`): for any
   single-sorted first-order language `L` possessing a constant symbol, any universal theory `T`,
   and any quantifier-free binary formula `φ`, if `T` proves `∀ x, ∃ y, φ x y`, then there exists
   a finite list of univariate `L`-terms `t₁(x), …, tₖ(x)` such that `T` proves
   `∀ x, ⋁ᵢ φ(x, tᵢ(x))`. The proof combines first-order compactness with the term-generated
   minimal substructure of an expanded model.
2. **Multi-Sorted Relativized Provability and Completeness** (`MSTheory.MSProves`,
   `MSTheory.ModelsNonempty`, `msProves_iff_modelsNonempty`): for any multi-sorted language `L`
   over a sort type `S`, relativization into a single-sorted language with sort predicates and sort
   witnesses reduces multi-sorted Hilbert provability to single-sorted Hilbert provability,
   yielding soundness and Gödel completeness with respect to multi-sorted structures with nonempty
   sort carriers.

## Main declarations

- `Papers.arxiv_1910_03917.exists_fin_terms_of_universal_proves_all_ex`: Herbrand instantiation
  for `∀∃` consequences of universal theories.
- `Papers.arxiv_1910_03917.relativizeLang`, `relativizeAxioms`, `relativizeBoundedFormula`,
  `relativizeSentence`, `relativizeTheory`: sort-relativized translation from `MSLanguage S` to
  `FirstOrder.Language`.
- `Papers.arxiv_1910_03917.MSTheory.ModelsNonempty`, `MSTheory.MSProves`,
  `msProves_iff_modelsNonempty`: multi-sorted semantic consequence and Hilbert provability with
  soundness and completeness.

## Source correspondence

- Paper: `paper.tex` (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`, updated `2020-11-27`)
- Section 2 (`paper.tex:109`), Section 3, Section 4, Section 5: completeness/soundness of
  first-order logic and Herbrand's
  theorem for universal theories.
-/

public section

open FirstOrder

namespace Papers.arxiv_1910_03917

/-! ### 1. Universal Herbrand Theorem via Compactness and Term Substructures -/

section UniversalHerbrand

open FirstOrder.Language

universe u v

variable {L : Language.{u, v}}

/-- Helper converting a closed `L[[Unit]]`-term into a univariate `L`-term in `Empty ⊕ Fin 1`. -/
private def closedWithUnitToUnivar (t : L[[Unit]].Term Empty) : L.Term (Empty ⊕ Fin 1) :=
  (Term.constantsVarsEquiv t).relabel (fun x ↦ match x with
    | Sum.inl () => Sum.inr 0
    | Sum.inr e => Sum.inl e)

private lemma realize_varsToConstants {M : Type*} [L.Structure M] (a : M)
    (u : L.Term (Empty ⊕ Fin 1)) :
    let _ : (constantsOn Unit).Structure M := constantsOn.structure (fun _ ↦ a)
    (Term.varsToConstants (α := Empty) (γ := Unit)
      (u.relabel (Sum.elim Sum.inr (fun _ : Fin 1 ↦ Sum.inl ())))).realize Empty.elim =
    u.realize (Sum.elim Empty.elim ![a]) := by
  let _ : (constantsOn Unit).Structure M := constantsOn.structure (fun _ ↦ a)
  induction u with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · fin_cases i; rfl
  | func f us ih =>
    change Structure.funMap f _ = Structure.funMap f _
    exact congrArg (Structure.funMap f) (funext fun i ↦ ih i)

private lemma realize_closedWithUnitToUnivar {M : Type*} [L.Structure M] (a : M)
    (t : L[[Unit]].Term Empty) :
    let _ : (constantsOn Unit).Structure M := constantsOn.structure (fun _ ↦ a)
    t.realize Empty.elim = (closedWithUnitToUnivar t).realize (Sum.elim Empty.elim ![a]) := by
  let _ : (constantsOn Unit).Structure M := constantsOn.structure (fun _ ↦ a)
  have hinv : Term.varsToConstants (α := Empty) (γ := Unit)
      ((closedWithUnitToUnivar t).relabel (Sum.elim Sum.inr (fun _ : Fin 1 ↦ Sum.inl ()))) = t := by
    dsimp only [closedWithUnitToUnivar]
    rw [Term.relabel_relabel]
    have hid : ((Sum.elim Sum.inr (fun _ : Fin 1 ↦ Sum.inl ()) : Empty ⊕ Fin 1 → Unit ⊕ Empty) ∘
        fun x : Unit ⊕ Empty ↦ match x with | Sum.inl () => Sum.inr 0 | Sum.inr e => Sum.inl e) =
        id := by ext (_ | _) <;> rfl
    rw [hid, Term.relabel_id]
    exact Term.constantsVarsEquiv.symm_apply_apply t
  have hreal : (Term.varsToConstants (α := Empty) (γ := Unit)
      ((closedWithUnitToUnivar t).relabel (Sum.elim Sum.inr (fun _ : Fin 1 ↦ Sum.inl ())))).realize
      (M := M) Empty.elim = t.realize Empty.elim := by rw [hinv]
  exact hreal.symm.trans (realize_varsToConstants a (closedWithUnitToUnivar t))

/-- Finite disjunction of `φ.substBound ![&0, t]` over a list of univariate terms `ts`. -/
def herbrandDisj (φ : L.BoundedFormula Empty 2) :
    List (L.Term (Empty ⊕ Fin 1)) → L.BoundedFormula Empty 1
  | [] => ⊥
  | t :: ts => φ.substBound ![&0, t] ⊔ herbrandDisj φ ts

/-- Semantics of `herbrandDisj` at a single element `a`. -/
lemma realize_herbrandDisj {M : Type*} [L.Structure M] (φ : L.BoundedFormula Empty 2)
    (ts : List (L.Term (Empty ⊕ Fin 1))) (a : M) :
    (herbrandDisj φ ts).Realize Empty.elim ![a] ↔
      ∃ t ∈ ts, φ.Realize Empty.elim ![a, t.realize (Sum.elim Empty.elim ![a])] := by
  induction ts with
  | nil => simp [herbrandDisj]
  | cons t ts ih =>
    simp only [herbrandDisj, BoundedFormula.realize_sup, BoundedFormula.realize_substBound,
      List.mem_cons, exists_eq_or_imp, ih]
    have hvec : (fun i : Fin 2 ↦ (![&0, t] i).realize (Sum.elim Empty.elim ![a])) =
        ![a, t.realize (Sum.elim Empty.elim ![a])] := by
      funext i; fin_cases i <;> simp
    rw [hvec]

/-- Ground instance `φ(c, t)` in `L[[Unit]]` for a closed `L[[Unit]]`-term `t`. -/
private def groundInstance (φ : L.BoundedFormula Empty 2) (t : L[[Unit]].Term Empty) :
    L[[Unit]].Sentence :=
  ((L.lhomWithConstants Unit).onBoundedFormula φ).substBound
    ![(L.con ()).term.relabel Sum.inl, t.relabel Sum.inl]

private lemma realize_groundInstance_expansion {M : Type*} [L.Structure M] (a : M)
    (φ : L.BoundedFormula Empty 2) (t : L[[Unit]].Term Empty) :
    let _ : (constantsOn Unit).Structure M := constantsOn.structure (fun _ ↦ a)
    (M ⊨ groundInstance φ t) ↔
      φ.Realize Empty.elim ![a, (closedWithUnitToUnivar t).realize (Sum.elim Empty.elim ![a])] := by
  let _ : (constantsOn Unit).Structure M := constantsOn.structure (fun _ ↦ a)
  simp only [Sentence.Realize, Formula.Realize, groundInstance, BoundedFormula.realize_substBound,
    LHom.realize_onBoundedFormula]
  have hvec : (fun i : Fin 2 ↦
      (![(L.con ()).term.relabel Sum.inl, t.relabel Sum.inl] i).realize
        (Sum.elim (default : Empty → M) (default : Fin 0 → M))) =
      ![a, (closedWithUnitToUnivar t).realize (Sum.elim Empty.elim ![a])] := by
    funext i; fin_cases i
    · rfl
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one, Term.realize_relabel]
      rw [Subsingleton.elim (Sum.elim (default : Empty → M) (default : Fin 0 → M) ∘ Sum.inl)
        Empty.elim]
      exact realize_closedWithUnitToUnivar a t
  rw [hvec, Subsingleton.elim (default : Empty → M) Empty.elim]

/-- **Universal Herbrand Theorem**: if a universal theory `T` in a language with a constant `c₀`
proves `∀ x, ∃ y, φ(x, y)` with `φ` quantifier-free, then there exists a finite list of
univariate terms `ts` such that `T` proves `∀ x, ⋁_{t ∈ ts} φ(x, t(x))`. -/
theorem exists_fin_terms_of_universal_proves_all_ex (c₀ : L.Constants) {T : L.Theory}
    [hUniv : T.IsUniversal] {φ : L.BoundedFormula Empty 2} (hQF : φ.IsQF)
    (hProves : T.HilbertProves (∀' (∃' φ))) :
    ∃ ts : List (L.Term (Empty ⊕ Fin 1)), T.HilbertProves (∀' herbrandDisj φ ts) := by
  classical
  by_contra hNo
  push Not at hNo
  let Lc := L[[Unit]]
  let Tbase : Lc.Theory := (L.lhomWithConstants Unit).onTheory T
  let Text : Lc.Theory := Tbase ∪ Set.range (fun t : Lc.Term Empty ↦ ∼(groundInstance φ t))
  have hFinSat : Text.IsFinitelySatisfiable := by
    intro Δ hΔ
    have hex : ∃ ts : List (Lc.Term Empty),
        ∀ σ ∈ Δ, σ ∈ Tbase ∨ ∃ t ∈ ts, σ = ∼(groundInstance φ t) := by
      induction Δ using Finset.induction_on with
      | empty => exact ⟨[], by simp⟩
      | @insert σ Δ' hNotMem ih =>
        obtain ⟨ts', hts'⟩ := ih (fun x hx ↦ hΔ (Finset.mem_insert_of_mem hx))
        rcases hΔ (Finset.mem_insert_self σ Δ') with hBase | ⟨t, rfl⟩
        · refine ⟨ts', fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl hBase
          · exact hts' x hx'
        · refine ⟨t :: ts', fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inr ⟨t, List.mem_cons_self, rfl⟩
          · rcases hts' x hx' with h1 | ⟨t', ht', rfl⟩
            · exact Or.inl h1
            · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', rfl⟩
    obtain ⟨ts, hts⟩ := hex
    let ts₁ : List (L.Term (Empty ⊕ Fin 1)) := ts.map closedWithUnitToUnivar
    have hNotMod : ¬ (T ⊨ᵇ (∀' herbrandDisj φ ts₁)) := fun hm ↦
      hNo ts₁ ((Theory.hilbertProves_iff_models).mpr hm)
    simp only [Theory.ModelsBoundedFormula, BoundedFormula.realize_all, not_forall] at hNotMod
    obtain ⟨M₀, v₀, xs₀, a, ha⟩ := hNotMod
    have hv₀ : v₀ = Empty.elim := funext (fun x ↦ x.elim)
    have hsnoc : Fin.snoc xs₀ a = ![a] := by funext i; fin_cases i; rfl
    rw [hv₀, hsnoc] at ha
    let _ : (constantsOn Unit).Structure M₀ := constantsOn.structure (fun _ ↦ a)
    have hM₀Lc : (M₀ : Type (max u v)) ⊨ (Δ : Lc.Theory) := by
      rw [Theory.model_iff]
      intro σ hσ
      rcases hts σ hσ with ⟨τ, hτ, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [LHom.realize_onSentence]
        exact Theory.realize_sentence_of_mem (M := (M₀ : Type (max u v))) T hτ
      · rw [Sentence.realize_not]
        rw [realize_herbrandDisj, not_exists] at ha
        exact fun hsat ↦ ha (closedWithUnitToUnivar t)
          ⟨List.mem_map_of_mem ht, (realize_groundInstance_expansion a φ t).mp hsat⟩
    exact Theory.Model.isSatisfiable (M := M₀)
  obtain ⟨N⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hFinSat
  have _ : (N : Type _) ⊨ Text := Theory.ModelType.is_model N
  have _ : (N : Type _) ⊨ Tbase :=
    Theory.Model.mono (inferInstance : (N : Type _) ⊨ Text) Set.subset_union_left
  have hQFOn : ∀ {n : ℕ} {ψ : L.BoundedFormula Empty n},
      ψ.IsQF → ((L.lhomWithConstants Unit).onBoundedFormula ψ).IsQF := by
    intro n ψ hψ
    induction hψ with
    | falsum => exact BoundedFormula.isQF_bot
    | of_isAtomic ha =>
      rcases ha with ⟨t₁, t₂⟩ | ⟨R, ts⟩
      · exact (BoundedFormula.IsAtomic.equal _ _).isQF
      · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  have hUnivOn : ∀ {n : ℕ} {ψ : L.BoundedFormula Empty n},
      ψ.IsUniversal → ((L.lhomWithConstants Unit).onBoundedFormula ψ).IsUniversal := by
    intro n ψ hψ
    induction hψ with
    | of_isQF hqf => exact (hQFOn hqf).isUniversal
    | all _ ih => exact ih.all
  have _ : Tbase.IsUniversal := ⟨by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hUnivOn (hUniv.isUniversal_of_mem hσ)⟩
  let H : Lc.Substructure N := ⊥
  have h0Mem : (Structure.funMap (L := Lc) (Sum.inl c₀) Fin.elim0 : N) ∈ H :=
    H.constants_mem (Sum.inl c₀)
  have _ : Nonempty H := ⟨⟨_, h0Mem⟩⟩
  have _ : H ⊨ Tbase := inferInstance
  let _ : L.Structure H := (L.lhomWithConstants Unit).reduct H
  have hHT : H ⊨ T := (LHom.onTheory_model (L.lhomWithConstants Unit) T).mp inferInstance
  have hHAllEx := Theory.HilbertProves.models hProves (Theory.ModelType.of T H) Empty.elim Fin.elim0
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex] at hHAllEx
  let xc : H := ⟨Structure.funMap (L := Lc) (L.con ()) Fin.elim0, H.constants_mem (L.con ())⟩
  obtain ⟨b, hb⟩ := hHAllEx xc
  let bH : H := b
  have hbClosure : (bH : N) ∈ Substructure.closure Lc (∅ : Set N) := by
    rw [Substructure.closure_empty]; exact bH.2
  obtain ⟨tEmpty, htEmpty⟩ := Substructure.mem_closure_iff_exists_term.mp hbClosure
  let t₀ : Lc.Term Empty := tEmpty.relabel (fun x ↦ x.2.elim)
  have ht₀ : t₀.realize Empty.elim = (bH : N) := by
    rw [← htEmpty]; simp only [t₀, Term.realize_relabel]
    congr 1; funext x; exact x.2.elim
  have hNsat : (N : Type _) ⊨ groundInstance φ t₀ := by
    have hQF' : ((L.lhomWithConstants Unit).onBoundedFormula φ).IsQF := hQFOn hQF
    have hemb := (hQF'.realize_embedding H.subtype (v := Empty.elim) (xs := ![xc, bH])).mpr
    have hb' : φ.Realize Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 xc) bH) := hb
    have hHφ : ((L.lhomWithConstants Unit).onBoundedFormula φ).Realize Empty.elim ![xc, bH] := by
      rw [LHom.realize_onBoundedFormula]
      convert hb' using 1; funext i; fin_cases i <;> rfl
    have hNφ := hemb hHφ
    simp only [Sentence.Realize, Formula.Realize, groundInstance,
      BoundedFormula.realize_substBound]
    have hvec : (fun i : Fin 2 ↦
        (![(L.con ()).term.relabel Sum.inl, t₀.relabel Sum.inl] i).realize
          (Sum.elim (default : Empty → N) (default : Fin 0 → N))) =
        (H.subtype ∘ ![xc, bH]) := by
      funext i; fin_cases i <;> dsimp only
      · change Term.realize (Sum.elim default default)
            (![Term.relabel Sum.inl (L.con ()).term, Term.relabel Sum.inl t₀] (0 : Fin 2)) =
          (H.subtype ∘ ![xc, bH]) (0 : Fin 2)
        simp only [Constants.term, Matrix.cons_val_zero, Term.realize_relabel, Term.realize]
        congr 1; funext i; exact Fin.elim0 i
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one, Term.realize_relabel]
        rw [Subsingleton.elim (Sum.elim (default : Empty → N) (default : Fin 0 → N) ∘ Sum.inl)
          Empty.elim, ht₀]
        rfl
    rw [hvec]
    convert hNφ using 1
  have hNegMem : ∼(groundInstance φ t₀) ∈ Text :=
    Set.mem_union_right _ ⟨t₀, rfl⟩
  have hNneg := Theory.realize_sentence_of_mem (M := (N : Type _)) Text hNegMem
  rw [Sentence.realize_not] at hNneg
  exact hNneg hNsat

end UniversalHerbrand

/-! ### 2. Multi-Sorted Relativized Provability and Completeness -/

section MultiSortedCompleteness

open FirstOrder.MSLanguage

universe u v w z₁

/-- Relativized single-sorted function symbols for a multi-sorted language `L` over `S`. -/
inductive RelativizeFunc {S : Type w} (L : MSLanguage.{u, v, w} S) : ℕ → Type (max u w)
  | sortWit (s : S) : RelativizeFunc L 0
  | funcSym {n : ℕ} (σ : Fin n → S) (s : S) (f : L.Functions n σ s) : RelativizeFunc L n

/-- Relativized single-sorted relation symbols for a multi-sorted language `L` over `S`. -/
inductive RelativizeRel {S : Type w} (L : MSLanguage.{u, v, w} S) : ℕ → Type (max v w)
  | sortPred (s : S) : RelativizeRel L 1
  | relSym {n : ℕ} (σ : Fin n → S) (R : L.Relations n σ) : RelativizeRel L n

/-- Single-sorted language encoding a multi-sorted language `L` via unary sort predicates. -/
abbrev relativizeLang (S : Type w) (L : MSLanguage.{u, v, w} S) :
    FirstOrder.Language.{max u w, max v w} where
  Functions := RelativizeFunc L
  Relations := RelativizeRel L

private def bvarToFin {S : Type w} : ∀ {Γ : List S} {s : S}, BVar Γ s → Fin Γ.length
  | _ :: Γ, _, .zero => Fin.last Γ.length
  | _ :: _, _, .succ v => (bvarToFin v).castSucc

/-- Translates a multi-sorted term into a single-sorted `relativizeLang S L`-term. -/
def relativizeTerm {S : Type w} {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} : ∀ {s : S}, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s →
      (relativizeLang S L).Term ((Σ t, α t) ⊕ Fin Γ.length)
  | s, .var (.inl a) => .var (.inl ⟨s, a⟩)
  | _, .var (.inr v) => .var (.inr (bvarToFin v))
  | s, .func (σ := σ) f ts =>
    .func (RelativizeFunc.funcSym σ s f) (fun i ↦ relativizeTerm (ts i))

/-- Relativizes a multi-sorted bounded formula into `relativizeLang S L`, guarding quantifiers by
the corresponding sort predicates. -/
def relativizeBoundedFormula {S : Type w} {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {Γ : List S}, L.MSBoundedFormula α Γ →
      (relativizeLang S L).BoundedFormula (Σ t, α t) Γ.length
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (relativizeTerm t₁).bdEqual (relativizeTerm t₂)
  | _, .rel (σ := σ) R ts =>
    FirstOrder.Language.BoundedFormula.rel
      (RelativizeRel.relSym σ R) (fun i ↦ relativizeTerm (ts i))
  | _, .imp φ₁ φ₂ => (relativizeBoundedFormula φ₁).imp (relativizeBoundedFormula φ₂)
  | Γ, .all s₀ θ =>
    .all ((FirstOrder.Language.BoundedFormula.rel
      (RelativizeRel.sortPred s₀) ![&(Fin.last Γ.length)]) ⟹ relativizeBoundedFormula θ)

/-- Translates a multi-sorted sentence into a single-sorted `relativizeLang S L`-sentence. -/
def relativizeSentence {S : Type w} {L : MSLanguage.{u, v, w} S} (σ : L.MSSentence) :
    (relativizeLang S L).Sentence :=
  (relativizeBoundedFormula σ).relabel (fun x ↦ Empty.elim x.2)

/-- Axioms characterizing `relativizeLang S L`: each sort predicate is inhabited by its witness
constant, and each function symbol maps sorted tuples into its output sort. -/
def relativizeAxioms (S : Type w) (L : MSLanguage.{u, v, w} S) :
    (relativizeLang S L).Theory :=
  Set.range (fun s : S ↦
    FirstOrder.Language.BoundedFormula.rel (RelativizeRel.sortPred s)
      ![FirstOrder.Language.Term.func (RelativizeFunc.sortWit s) Fin.elim0]) ∪
  Set.range (fun p : Σ (n : ℕ) (σ : Fin n → S) (s : S), L.Functions n σ s ↦
    let ⟨n, σ, s, f⟩ := p
    let guard : (relativizeLang S L).BoundedFormula Empty n :=
      (List.finRange n).foldr
        (fun i acc ↦ (FirstOrder.Language.BoundedFormula.rel
          (RelativizeRel.sortPred (σ i)) ![&i]) ⊓ acc) ⊤
    let concl : (relativizeLang S L).BoundedFormula Empty n :=
      FirstOrder.Language.BoundedFormula.rel (RelativizeRel.sortPred s)
        ![FirstOrder.Language.Term.func (RelativizeFunc.funcSym σ s f) (fun i ↦ &i)]
    FirstOrder.Language.BoundedFormula.alls (guard ⟹ concl))

/-- Translates a multi-sorted theory `T` into `relativizeLang S L`. -/
def relativizeTheory {S : Type w} {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    (relativizeLang S L).Theory :=
  relativizeSentence '' T

/-- Multi-sorted semantic consequence over structures with nonempty sort carriers. -/
def MSTheory.ModelsNonempty {S : Type w} {L : MSLanguage.{u, v, w} S} (T : L.MSTheory)
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop :=
  ∀ (M : S → Type (max u v w z₁)) [∀ s, Nonempty (M s)] [L.MSStructure M],
    M ⊨ T → ∀ (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s), φ.Realize v xs

theorem modelsNonempty_iff {S : Type w} {L : MSLanguage.{u, v, w} S} (T : L.MSTheory)
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    MSTheory.ModelsNonempty T φ ↔
      ∀ (M : S → Type (max u v w z₁)) [∀ s, Nonempty (M s)] [L.MSStructure M],
        M ⊨ T → ∀ (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s), φ.Realize v xs :=
  Iff.rfl

/-- Multi-sorted syntactic provability of a sentence `σ` from `T`, defined via Hilbert
provability in the sort-relativized single-sorted logic. -/
def MSTheory.MSProves {S : Type w} {L : MSLanguage.{u, v, w} S} (T : L.MSTheory)
    (σ : L.MSSentence) : Prop :=
  (relativizeAxioms S L ∪ relativizeTheory T).HilbertProves (relativizeSentence σ)

/-- Multi-sorted syntactic provability of an open formula `φ`, defined as provability of its
universally closed consequences over nonempty-sorted models. -/
def MSTheory.MSProvesFormula {S : Type w} {L : MSLanguage.{u, v, w} S} (T : L.MSTheory)
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop :=
  MSTheory.ModelsNonempty T φ

/-- Relativized single-sorted structure on `Σ s : S, M s` induced by `M`. -/
@[instance_reducible]
noncomputable def sigmaRelativizeStruct {S : Type w} {L : MSLanguage.{u, v, w} S}
    (M : S → Type*) [∀ s, Nonempty (M s)] [L.MSStructure M] :
    (relativizeLang S L).Structure (Σ s : S, M s) := by
  classical
  exact
    { funMap := fun {n} f args ↦ match f with
        | .sortWit s => ⟨s, Classical.arbitrary (M s)⟩
        | .funcSym σ s f =>
          ⟨s, MSStructure.funMap f (fun i ↦
            if h : (args i).1 = σ i then h ▸ (args i).2 else Classical.arbitrary (M (σ i)))⟩
      RelMap := fun {n} R args ↦ match R with
        | .sortPred s => (args 0).1 = s
        | .relSym σ R =>
          ∃ h : ∀ i, (args i).1 = σ i,
            (fun i ↦ h i ▸ (args i).2) ∈ MSStructure.relMap R }

/-- Local `Structure` instance on `Σ s : S, M s` for the relativized language. -/
noncomputable local instance instSigmaRelativizeStruct {S : Type w} {L : MSLanguage.{u, v, w} S}
    (M : S → Type*) [∀ s, Nonempty (M s)] [L.MSStructure M] :
    (relativizeLang S L).Structure (Σ s : S, M s) := sigmaRelativizeStruct M

private lemma realize_relativizeTerm_sigma {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type*} [∀ s, Nonempty (M s)] [L.MSStructure M]
    {α : S → Type z₁} {Γ : List S}
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (ys : Fin Γ.length → Σ s : S, M s)
    (hys : ∀ {s} (b : BVar Γ s), ys (bvarToFin b) = ⟨s, xs b⟩) :
    ∀ {s} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s),
      (relativizeTerm t).realize (Sum.elim (fun p ↦ ⟨p.1, v p.1 p.2⟩) ys) =
        ⟨s, t.realize (fun r ↦ Sum.elim (v r) (@xs r))⟩
  | _, .var (.inl a) => rfl
  | _, .var (.inr b) => hys b
  | s, .func (σ := σ) f ts => by
    have hih : ∀ i, (relativizeTerm (ts i)).realize
        (Sum.elim (fun p ↦ ⟨p.1, v p.1 p.2⟩) ys) =
        ⟨σ i, (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))⟩ :=
      fun i ↦ realize_relativizeTerm_sigma v xs ys hys (ts i)
    simp only [relativizeTerm, FirstOrder.Language.Term.realize, MSTerm.realize_func, hih]
    change (sigmaRelativizeStruct M).funMap _ _ = _
    rw [sigmaRelativizeStruct]
    simp only [↓reduceDIte]

private lemma realize_relativizeBoundedFormula_sigma {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type*} [∀ s, Nonempty (M s)] [L.MSStructure M]
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (ys : Fin Γ.length → Σ s : S, M s)
    (hys : ∀ {s} (b : BVar Γ s), ys (bvarToFin b) = ⟨s, xs b⟩) :
    (relativizeBoundedFormula φ).Realize (fun p ↦ ⟨p.1, v p.1 p.2⟩) ys ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.realize_bdEqual,
      realize_relativizeTerm_sigma v xs ys hys, MSBoundedFormula.realize_equal, Sigma.mk.injEq,
      heq_eq_eq, true_and]
  | rel R ts =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
      realize_relativizeTerm_sigma v xs ys hys, MSBoundedFormula.realize_rel]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun _ ↦ rfl, h⟩⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.realize_imp,
      ih₁ xs ys hys, ih₂ xs ys hys, MSBoundedFormula.realize_imp]
  | @all Γ' s₀ θ ih =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
      MSBoundedFormula.realize_all]
    have harg : ∀ p : Σ s : S, M s,
        (fun i : Fin 1 ↦ FirstOrder.Language.Term.realize (L := relativizeLang S L)
          (Sum.elim (fun q : Σ t, α t ↦ ⟨q.1, v q.1 q.2⟩)
            (Fin.snoc (α := fun _ ↦ Σ s : S, M s) ys p))
          (![(FirstOrder.Language.var ∘ Sum.inr) (Fin.last Γ'.length)] i)) = ![p] := by
      intro p; funext i; fin_cases i; simp
    simp only [harg]
    constructor
    · intro h a
      have hys' : ∀ {s} (b : BVar (s₀ :: Γ') s),
          (Fin.snoc (α := fun _ ↦ Σ s : S, M s) ys ⟨s₀, a⟩) (bvarToFin b) =
            ⟨s, BVar.cons a xs b⟩ := by
        intro s b; cases b with
        | zero => simp [bvarToFin]
        | succ b' => simp [bvarToFin, hys b']
      exact (ih (BVar.cons a xs)
        (Fin.snoc (α := fun _ ↦ Σ s : S, M s) ys ⟨s₀, a⟩) hys').mp (h ⟨s₀, a⟩ rfl)
    · intro h ⟨s', a⟩ hs'
      cases hs'
      have hys' : ∀ {s} (b : BVar (s' :: Γ') s),
          (Fin.snoc (α := fun _ ↦ Σ s : S, M s) ys ⟨s', a⟩) (bvarToFin b) =
            ⟨s, BVar.cons a xs b⟩ := by
        intro s b; cases b with
        | zero => simp [bvarToFin]
        | succ b' => simp [bvarToFin, hys b']
      exact (ih (BVar.cons a xs)
        (Fin.snoc (α := fun _ ↦ Σ s : S, M s) ys ⟨s', a⟩) hys').mpr (h a)

private lemma realize_alls_iff {L' : FirstOrder.Language.{u, v}} {N : Type*} [L'.Structure N] :
    ∀ {n : ℕ} (φ : L'.BoundedFormula Empty n),
      φ.alls.Realize (default : Empty → N) ↔
        ∀ ys : Fin n → N, φ.Realize (default : Empty → N) ys
  | 0, φ => by
    simp only [FirstOrder.Language.BoundedFormula.alls, FirstOrder.Language.Formula.Realize]
    exact ⟨fun h ys ↦ by convert h using 1, fun h ↦ by convert h Fin.elim0 using 1⟩
  | n + 1, φ => by
    simp only [FirstOrder.Language.BoundedFormula.alls, realize_alls_iff,
      FirstOrder.Language.BoundedFormula.realize_all]
    exact ⟨fun h ys ↦ by simpa only [Fin.snoc_init_self] using h (Fin.init ys) (ys (Fin.last n)),
      fun h ys a ↦ h (Fin.snoc ys a)⟩

private lemma sigma_models_relativizeAxioms {S : Type w} {L : MSLanguage.{u, v, w} S}
    (M : S → Type*) [∀ s, Nonempty (M s)] [L.MSStructure M] :
    (Σ s : S, M s) ⊨ relativizeAxioms S L := by
  rw [FirstOrder.Language.Theory.model_iff]
  rintro _ (⟨s, rfl⟩ | ⟨⟨n, σ, s, f⟩, rfl⟩)
  · rfl
  · dsimp only
    rw [FirstOrder.Language.Sentence.Realize, realize_alls_iff]
    intro _ _; rfl

/-- Sort-indexed carrier subtype extracted from a relativized single-sorted model `N`. -/
@[expose] def sortSubtypes {S : Type w} (L : MSLanguage.{u, v, w} S)
    (N : Type*) [(relativizeLang S L).Structure N] (s : S) : Type _ :=
  { x : N // FirstOrder.Language.Structure.RelMap (L := relativizeLang S L)
      (RelativizeRel.sortPred (L := L) s) ![x] }

/-- Multi-sorted `L`-structure induced on `sortSubtypes L N` by a model `N ⊨ relativizeAxioms S L`.
-/
@[instance_reducible]
noncomputable def sortSubtypesMSStructure {S : Type w} (L : MSLanguage.{u, v, w} S)
    (N : Type*) [(relativizeLang S L).Structure N] [hAx : N ⊨ relativizeAxioms S L] :
    L.MSStructure (sortSubtypes L N) where
  funMap {n} {σ} {s} f args :=
    ⟨FirstOrder.Language.Structure.funMap (L := relativizeLang S L)
        (RelativizeFunc.funcSym σ s f) (fun i ↦ (args i).1), by
      have hmem : _ ∈ relativizeAxioms S L :=
        Set.mem_union_right _ ⟨⟨n, σ, s, f⟩, rfl⟩
      have hsat := hAx.realize_of_mem _ hmem
      dsimp only at hsat
      rw [FirstOrder.Language.Sentence.Realize, realize_alls_iff] at hsat
      have hsat' := hsat (fun i ↦ (args i).1)
      simp only [FirstOrder.Language.BoundedFormula.Realize] at hsat'
      have hvec : (fun i : Fin 1 ↦ FirstOrder.Language.Term.realize (L := relativizeLang S L)
          (Sum.elim (default : Empty → N) (fun j ↦ (args j).1))
          (![FirstOrder.Language.Term.func (RelativizeFunc.funcSym σ s f)
            (fun j ↦ &j)] i)) =
          ![FirstOrder.Language.Structure.funMap (L := relativizeLang S L)
            (RelativizeFunc.funcSym σ s f) (fun j ↦ (args j).1)] := by
        funext i; fin_cases i; simp [FirstOrder.Language.Term.realize]
      rw [hvec] at hsat'
      have hguard : ∀ (l : List (Fin n)), (∀ i ∈ l,
          FirstOrder.Language.Structure.RelMap (L := relativizeLang S L)
            (RelativizeRel.sortPred (L := L) (σ i)) ![(args i).1]) →
          ((l.foldr (fun i acc ↦
            (FirstOrder.Language.BoundedFormula.rel (L := relativizeLang S L)
              (RelativizeRel.sortPred (L := L) (σ i))
              ![FirstOrder.Language.Term.var (α := Empty ⊕ Fin n) (Sum.inr i)]) ⊓ acc) ⊤).Realize
            default (fun i ↦ (args i).1)) := by
        intro l hl
        induction l with
        | nil => simp
        | cons i l ih =>
          simp only [List.foldr_cons, FirstOrder.Language.BoundedFormula.realize_inf,
            FirstOrder.Language.BoundedFormula.Realize]
          refine ⟨?_, ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))⟩
          have harg0 : (fun k : Fin 1 ↦ FirstOrder.Language.Term.realize (L := relativizeLang S L)
              (Sum.elim (default : Empty → N) (fun j ↦ (args j).1))
              (![FirstOrder.Language.Term.var (α := Empty ⊕ Fin n) (Sum.inr i)] k)) =
              ![(args i).1] := by
            funext k; fin_cases k; simp
          rw [harg0]
          exact hl i List.mem_cons_self
      exact hsat' (hguard (List.finRange n) (fun i _ ↦ (args i).2))⟩
  relMap {n} {σ} R :=
    { args | FirstOrder.Language.Structure.RelMap (L := relativizeLang S L)
        (RelativizeRel.relSym σ R) (fun i ↦ (args i).1) }

/-- Local `MSStructure` instance on `sortSubtypes L N`. -/
noncomputable local instance instSortSubtypesMSStructure {S : Type w} (L : MSLanguage.{u, v, w} S)
    (N : Type*) [(relativizeLang S L).Structure N] [N ⊨ relativizeAxioms S L] :
    L.MSStructure (sortSubtypes L N) := sortSubtypesMSStructure L N

private lemma sortSubtypes_nonempty {S : Type w} (L : MSLanguage.{u, v, w} S)
    (N : Type*) [(relativizeLang S L).Structure N] [hAx : N ⊨ relativizeAxioms S L] (s : S) :
    Nonempty (sortSubtypes L N s) := by
  have hmem : _ ∈ relativizeAxioms S L := Set.mem_union_left _ ⟨s, rfl⟩
  have hsat := hAx.realize_of_mem _ hmem
  change FirstOrder.Language.Sentence.Realize _ _ at hsat
  simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.Realize] at hsat
  suffices h : FirstOrder.Language.Structure.RelMap (L := relativizeLang S L)
      (RelativizeRel.sortPred (L := L) s)
      ![FirstOrder.Language.Structure.funMap (L := relativizeLang S L)
          (RelativizeFunc.sortWit (L := L) s) Fin.elim0] from ⟨⟨_, h⟩⟩
  convert hsat using 2 with i
  fin_cases i
  change FirstOrder.Language.Structure.funMap (L := relativizeLang S L)
      (RelativizeFunc.sortWit (L := L) s) Fin.elim0 =
    FirstOrder.Language.Structure.funMap (L := relativizeLang S L)
      (RelativizeFunc.sortWit (L := L) s) _
  congr 1; exact Subsingleton.elim _ _

private lemma realize_relativizeTerm_subtype {S : Type w} {L : MSLanguage.{u, v, w} S}
    (N : Type*) [(relativizeLang S L).Structure N] [N ⊨ relativizeAxioms S L]
    {α : S → Type z₁} {Γ : List S}
    (v : ∀ s, α s → sortSubtypes L N s) (xs : ∀ ⦃s⦄, BVar Γ s → sortSubtypes L N s)
    (ys : Fin Γ.length → N)
    (hys : ∀ {s} (b : BVar Γ s), ys (bvarToFin b) = (xs b).1) :
    ∀ {s} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s),
      (relativizeTerm t).realize (Sum.elim (fun p ↦ (v p.1 p.2).1) ys) =
        (t.realize (fun r ↦ Sum.elim (v r) (@xs r))).1
  | _, .var (.inl a) => rfl
  | _, .var (.inr b) => hys b
  | s, .func (σ := σ) f ts => by
    simp only [relativizeTerm, FirstOrder.Language.Term.realize, MSTerm.realize_func]
    congr 1; funext i; exact realize_relativizeTerm_subtype N v xs ys hys (ts i)

private lemma realize_relativizeBoundedFormula_subtype {S : Type w} {L : MSLanguage.{u, v, w} S}
    (N : Type*) [(relativizeLang S L).Structure N] [N ⊨ relativizeAxioms S L]
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ)
    (v : ∀ s, α s → sortSubtypes L N s) (xs : ∀ ⦃s⦄, BVar Γ s → sortSubtypes L N s)
    (ys : Fin Γ.length → N)
    (hys : ∀ {s} (b : BVar Γ s), ys (bvarToFin b) = (xs b).1) :
    (relativizeBoundedFormula φ).Realize (fun p ↦ (v p.1 p.2).1) ys ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.realize_bdEqual,
      realize_relativizeTerm_subtype N v xs ys hys, MSBoundedFormula.realize_equal]
    exact Subtype.ext_iff.symm
  | rel R ts =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
      realize_relativizeTerm_subtype N v xs ys hys, MSBoundedFormula.realize_rel]
    exact Iff.rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.realize_imp,
      ih₁ xs ys hys, ih₂ xs ys hys, MSBoundedFormula.realize_imp]
  | @all Γ' s₀ θ ih =>
    simp only [relativizeBoundedFormula, FirstOrder.Language.BoundedFormula.Realize,
      MSBoundedFormula.realize_all]
    have harg : ∀ a : N,
        (fun i : Fin 1 ↦ FirstOrder.Language.Term.realize (L := relativizeLang S L)
          (Sum.elim (fun p : Σ t, α t ↦ (v p.1 p.2).1) (Fin.snoc (α := fun _ ↦ N) ys a))
          (![(FirstOrder.Language.var ∘ Sum.inr) (Fin.last Γ'.length)] i)) = ![a] := by
      intro a; funext i; fin_cases i; simp
    simp only [harg]
    constructor
    · intro h a
      have hys' : ∀ {s} (b : BVar (s₀ :: Γ') s),
          (Fin.snoc (α := fun _ ↦ N) ys a.1) (bvarToFin b) = (BVar.cons a xs b).1 := by
        intro s b; cases b with
        | zero => simp [bvarToFin]
        | succ b' => simp [bvarToFin, hys b']
      exact (ih (BVar.cons a xs) (Fin.snoc (α := fun _ ↦ N) ys a.1) hys').mp (h a.1 a.2)
    · intro h a ha
      have hys' : ∀ {s} (b : BVar (s₀ :: Γ') s),
          (Fin.snoc (α := fun _ ↦ N) ys a) (bvarToFin b) = (BVar.cons ⟨a, ha⟩ xs b).1 := by
        intro s b; cases b with
        | zero => simp [bvarToFin]; rfl
        | succ b' => simp [bvarToFin, hys b']; rfl
      exact (ih (BVar.cons ⟨a, ha⟩ xs) (Fin.snoc (α := fun _ ↦ N) ys a) hys').mpr (h ⟨a, ha⟩)

/-- **Soundness and Gödel Completeness for Multi-Sorted First-Order Logic**:
a multi-sorted sentence `σ` is provable from `T` in the relativized Hilbert calculus if and
only if `σ` holds in every multi-sorted model of `T` with nonempty sort carriers. -/
theorem msProves_iff_modelsNonempty {S : Type w} [Nonempty S] {L : MSLanguage.{u, v, w} S}
    (T : L.MSTheory) (σ : L.MSSentence) :
    MSTheory.MSProves T σ ↔ MSTheory.ModelsNonempty T σ := by
  simp only [MSTheory.MSProves, FirstOrder.Language.Theory.hilbertProves_iff_models,
    FirstOrder.Language.Theory.ModelsBoundedFormula, MSTheory.ModelsNonempty]
  constructor
  · intro h M _ _ hMT v xs
    have hAx : (Σ s : S, M s) ⊨ relativizeAxioms S L := sigma_models_relativizeAxioms M
    have hTh : (Σ s : S, M s) ⊨ relativizeTheory T := by
      rw [FirstOrder.Language.Theory.model_iff]
      rintro _ ⟨τ, hτ, rfl⟩
      simp only [FirstOrder.Language.Sentence.Realize, relativizeSentence,
        FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_relabel]
      have hτM := MSSentence.realize_iff.mp (MSTheory.models_iff.mp hMT τ hτ)
      have hfn : (Sum.elim (default : Empty → Σ s : S, M s)
          ((default : Fin 0 → Σ s : S, M s) ∘ Fin.castAdd ([] : List S).length) ∘
          fun x : Σ _ : S, Empty ↦ Empty.elim x.2) =
          fun p : Σ _ : S, Empty ↦ (⟨p.1, Empty.elim p.2⟩ : Σ s : S, M s) := by
        funext x; exact Empty.elim x.2
      rw [hfn, Subsingleton.elim ((default : Fin 0 → Σ s : S, M s) ∘ Fin.natAdd 0) Fin.elim0]
      exact (realize_relativizeBoundedFormula_sigma τ (fun _ ↦ Empty.elim) BVar.elimNil
        Fin.elim0 (fun b ↦ nomatch b)).mpr hτM
    have hUnion : (Σ s : S, M s) ⊨ relativizeAxioms S L ∪ relativizeTheory T :=
      hAx.union hTh
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have _ : Nonempty (Σ s : S, M s) := ⟨⟨s₀, Classical.arbitrary (M s₀)⟩⟩
    let MMod := FirstOrder.Language.Theory.ModelType.of
      (relativizeAxioms S L ∪ relativizeTheory T) (Σ s : S, M s)
    have hRes := h MMod default Fin.elim0
    simp only [relativizeSentence, FirstOrder.Language.BoundedFormula.realize_relabel] at hRes
    have hfn' : (Sum.elim (default : Empty → Σ s : S, M s)
        ((Fin.elim0 : Fin 0 → Σ s : S, M s) ∘ Fin.castAdd ([] : List S).length) ∘
        fun x : Σ _ : S, Empty ↦ Empty.elim x.2) =
        fun p : Σ _ : S, Empty ↦ (⟨p.1, Empty.elim p.2⟩ : Σ s : S, M s) := by
      funext x; exact Empty.elim x.2
    have h2 : ((Fin.elim0 : Fin 0 → Σ s : S, M s) ∘ Fin.natAdd ([] : List S).length) =
        Fin.elim0 := Subsingleton.elim _ _
    change (relativizeBoundedFormula σ).Realize
      (Sum.elim (default : Empty → Σ s : S, M s)
        ((Fin.elim0 : Fin 0 → Σ s : S, M s) ∘ Fin.castAdd ([] : List S).length) ∘
        fun x : Σ _ : S, Empty ↦ Empty.elim x.2)
      ((Fin.elim0 : Fin 0 → Σ s : S, M s) ∘ Fin.natAdd ([] : List S).length) at hRes
    rw [hfn', h2] at hRes
    have hσ0 := (realize_relativizeBoundedFormula_sigma σ (fun _ ↦ Empty.elim) BVar.elimNil
      Fin.elim0 (fun b ↦ nomatch b)).mp hRes
    have hv : v = fun _ e ↦ Empty.elim e := funext fun _ ↦ funext fun e ↦ Empty.elim e
    rw [BVar.eq_elimNil xs, hv]
    exact hσ0
  · intro h N v₀ xs₀
    have hAx : (N : Type _) ⊨ relativizeAxioms S L :=
      (FirstOrder.Language.Theory.ModelType.is_model N).mono Set.subset_union_left
    have hTh : (N : Type _) ⊨ relativizeTheory T :=
      (FirstOrder.Language.Theory.ModelType.is_model N).mono Set.subset_union_right
    have _ : ∀ s, Nonempty (sortSubtypes L N s) := sortSubtypes_nonempty L N
    have hMT : sortSubtypes L N ⊨ T := by
      rw [MSTheory.models_iff]
      intro τ hτ
      rw [MSSentence.realize_iff]
      have hτN : (N : Type _) ⊨ relativizeSentence τ :=
        hTh.realize_of_mem _ ⟨τ, hτ, rfl⟩
      simp only [FirstOrder.Language.Sentence.Realize, relativizeSentence,
        FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.BoundedFormula.realize_relabel] at hτN
      have hfn : (Sum.elim (default : Empty → N)
          ((default : Fin 0 → N) ∘ Fin.castAdd ([] : List S).length) ∘
          fun x : Σ _ : S, Empty ↦ Empty.elim x.2) =
          fun p : Σ _ : S, Empty ↦ ((Empty.elim p.2 : sortSubtypes L N p.1)).1 := by
        funext x; exact Empty.elim x.2
      have h2 : ((default : Fin 0 → N) ∘ Fin.natAdd 0) = Fin.elim0 := Subsingleton.elim _ _
      simp only [hfn, h2] at hτN
      exact (realize_relativizeBoundedFormula_subtype N τ (fun _ ↦ Empty.elim) BVar.elimNil
        Fin.elim0 (fun b ↦ nomatch b)).mp hτN
    have hσSub := h (sortSubtypes L N) hMT (fun _ ↦ Empty.elim) BVar.elimNil
    simp only [relativizeSentence, FirstOrder.Language.BoundedFormula.realize_relabel]
    have hfn' : (Sum.elim v₀ (xs₀ ∘ Fin.castAdd ([] : List S).length) ∘
        fun x : Σ _ : S, Empty ↦ Empty.elim x.2) =
        fun p : Σ _ : S, Empty ↦ ((Empty.elim p.2 : sortSubtypes L N p.1)).1 := by
      funext x; exact Empty.elim x.2
    have h2' : (xs₀ ∘ Fin.natAdd 0) = Fin.elim0 := Subsingleton.elim _ _
    simp only [hfn', h2']
    exact (realize_relativizeBoundedFormula_subtype N σ (fun _ ↦ Empty.elim) BVar.elimNil
      Fin.elim0 (fun b ↦ nomatch b)).mpr hσSub

end MultiSortedCompleteness

end Papers.arxiv_1910_03917
