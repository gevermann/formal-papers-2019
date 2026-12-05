module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.Magmas

/-!
# Full and Generalized Cayley Graph Characterizations for Magmas

This module formalizes the full and generalized Cayley graph characterizations of magmas from
Section 4 (*Generalized Cayley graphs of magmas*) of Didier Caucal, *On Cayley graphs of basic
algebraic structures* (`arXiv:1903.06521v1`), under standard Lean axioms:

1. **Full Cayley graph characterizations (`CayleyMagma`)**: characterizations of full-label
   generalized Cayley graphs `\mathcal{C}\llbracket M \rrbracket` across magmas with a left
   identity, commutative magmas, unital magmas, left-cancellative, right-cancellative,
   cancellative, left-invertible, and right-invertible magmas.
2. **Generalized Cayley graph characterizations**: graph-theoretic characterizations of generalized
   Cayley graphs of magmas with a left identity (`magmaLeftIdentity_iff`), unital magmas
   (`unitalMagma_iff`), and commutative unital magmas (`commUnitalMagma_iff`) via the completion
   graphs `G₁`, `G₂`, and `G₃`.

## Main declarations

- `cayleyMagma_leftIdentity_iff`, `cayleyMagma_comm_iff`, `cayleyMagma_identity_iff`,
  `cayleyMagma_leftCancel_iff`, `cayleyMagma_rightCancel_iff`, `cayleyMagma_cancel_iff`,
  `cayleyMagma_leftInvertible_iff`, `cayleyMagma_rightInvertible_iff`,
  `cayleyMagma_characterization`
- `magmaLeftIdentity_iff`, `unitalMagma_iff`, `commUnitalMagma_iff`

## Source correspondence

- Section 4 (`cayleyter.tex`, lines 1047–1074): `cayleyMagma_characterization` and component
  equivalences (`Proposition \ref{CayleyMagma}`).
- Section 4 (`cayleyter.tex`, lines 1079–1172): `magmaLeftIdentity_iff`, `unitalMagma_iff`
  (`Theorem \ref{MagmaLeftIdentity}`).
- Section 4 (`cayleyter.tex`, lines 1198–1304): `commUnitalMagma_iff`
  (`Theorem \ref{MagmaCommutativity}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

universe u v

private theorem mem_labels_of_edge {V : Type u} {A : Type v} {G : LabeledGraph V A}
    {s t : V} {a : A} (h : G.Edge s a t) : a ∈ G.labels :=
  (G.mem_labels_iff a).mpr ⟨s, t, h⟩

private theorem mem_successors_iff_edge {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r q : V) : q ∈ G.successors r ↔ ∃ a : A, G.Edge r a q :=
  (G.mem_successors_iff r q).trans (G.unlabeledAdj_iff r q)

private theorem isOneRoot_iff_edge {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    G.IsOneRoot r ↔ ∀ s : V, ∃ a : A, G.Edge r a s := by
  simp only [isOneRoot_iff, unlabeledAdj_iff]

private theorem isLoopPropagating_of_locallyCommutative_oneRoot {V : Type u} {A : Type v}
    {G : LabeledGraph V A} {r : V} (hdet : G.IsDeterministic) (hroot : G.IsOneRoot r)
    (hcomm : G.IsLocallyCommutativeVertex r) : G.IsLoopPropagatingVertex r := by
  rw [isLoopPropagatingVertex_iff]
  intro a har s
  obtain ⟨b, hrs⟩ := (isOneRoot_iff_edge G r).mp hroot s
  have hab : G.StepWord r (FreeMonoid.of a * FreeMonoid.of b) s :=
    (G.stepWord_of_mul r s a _).mpr ⟨r, har, (G.stepWord_of r b s).mpr hrs⟩
  have hba := (G.isLocallyCommutativeVertex_iff r).mp hcomm
    (mem_labels_of_edge har) (mem_labels_of_edge hrs) hab
  obtain ⟨x, hrx, hxs⟩ := (G.stepWord_of_mul r s b _).mp hba
  have hxs' : G.Edge x a s := (G.stepWord_of x a s).mp hxs
  have hxs_eq : x = s := G.isDeterministic_iff.mp hdet hrx hrs
  subst hxs_eq
  exact hxs'

private theorem isOnePropagatingVertex_of_sourceComplete_outSimple {V : Type u} {A : Type v}
    {G : LabeledGraph V A} {r : V} (hsc : G.IsSourceComplete) (hos : G.IsOutSimpleVertex r) :
    G.IsOnePropagatingVertex r := by
  rw [isOnePropagatingVertex_iff]
  intro a b ha _ hconf s
  rw [hasConfluentWord_iff] at hconf ⊢
  obtain ⟨t, hconf⟩ := hconf
  rw [confluentWord_iff, stepWord_of, stepWord_of] at hconf
  have hab : a = b := (G.isOutSimpleVertex_iff r).mp hos hconf.1 hconf.2
  subst hab
  obtain ⟨x, hsx⟩ := (G.isSourceCompleteVertex_iff s).mp (G.isSourceComplete_iff.mp hsc s) a ha
  exact ⟨x, (G.confluentWord_iff s _ _ x).mpr ⟨by simpa using hsx, by simpa using hsx⟩⟩

private theorem isOnePropagating_of_sourceComplete_simple {V : Type u} {A : Type v}
    {G : LabeledGraph V A} (hsc : G.IsSourceComplete) (hsimp : G.IsSimple) :
    G.IsOnePropagating := by
  rw [isOnePropagating_iff]
  exact fun r ↦ isOnePropagatingVertex_of_sourceComplete_outSimple hsc (G.isSimple_iff.mp hsimp r)

/-! ### Full Cayley graphs of magmas with a left identity -/

section FullCayleyCharacterization

private noncomputable def fullRootEmb {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r) : (Set.univ : Set V) ↪ A where
  toFun q := Classical.choose ((isOneRoot_iff_edge G r).mp hr_root q.1)
  inj' := by
    intro q₁ q₂ (h : Classical.choose _ = Classical.choose _)
    apply Subtype.ext
    have h₁ : G.Edge r _ q₁.1 := Classical.choose_spec ((isOneRoot_iff_edge G r).mp hr_root q₁.1)
    have h₂ : G.Edge r _ q₂.1 := Classical.choose_spec ((isOneRoot_iff_edge G r).mp hr_root q₂.1)
    rw [← h] at h₂; exact G.isDeterministic_iff.mp hr_det h₁ h₂

private theorem fullRootEmb_edge {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r) (q : (Set.univ : Set V)) :
    G.Edge r (fullRootEmb G r hr_det hr_root q) q.1 :=
  Classical.choose_spec ((isOneRoot_iff_edge G r).mp hr_root q.1)

private theorem eq_generalizedCayleyGraph_univ_of_oneRoot {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (r : V) (hr_det : G.IsDeterministic) (hsc : G.IsSourceComplete)
    (hos : G.IsOutSimpleVertex r) (hr_root : G.IsOneRoot r) :
    G = @generalizedCayleyGraph V
      (edgeMul G r hr_det hr_root (isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos))
      Set.univ A (fullRootEmb G r hr_det hr_root) := by
  let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
  have hos' := (G.isOutSimpleVertex_iff r).mp hos
  have hsc_r := (G.isSourceCompleteVertex_iff r).mp (G.isSourceComplete_iff.mp hsc r)
  ext s a t; rw [@generalizedCayleyGraph_edge V (edgeMul G r hr_det hr_root hr_prop)]
  refine ⟨fun hsat ↦ ?_, ?_⟩
  · obtain ⟨q, hrq⟩ := hsc_r a (mem_labels_of_edge hsat)
    exact ⟨⟨q, trivial⟩, hos' (fullRootEmb_edge G r hr_det hr_root ⟨q, trivial⟩) hrq,
      edgeProduct_eq_of_edge G r hr_det hr_root hr_prop hrq hsat⟩
  · rintro ⟨q, rfl, rfl⟩
    exact edgeProduct_spec G r hr_det hr_root hr_prop (fullRootEmb_edge G r hr_det hr_root q)

/-- Full Cayley graph characterization for magmas with a left identity `r`. -/
theorem cayleyMagma_leftIdentity_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    (∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
      IsLeftIdentity r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot⟩ ↦ ?_⟩
  · rintro ⟨_, emb, hr, rfl⟩
    exact ⟨generalizedCayleyGraph_isDeterministic V Set.univ emb,
      generalizedCayleyGraph_isSourceComplete V Set.univ emb,
      generalizedCayleyGraph_leftIdentity_isOutSimple Set.univ emb hr,
      generalizedCayleyGraph_univ_leftIdentity_isOneRoot emb hr⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    exact ⟨edgeMul G r hdet hroot hr_prop, fullRootEmb G r hdet hroot,
      edgeProduct_isLeftIdentity G r hdet hroot hr_prop,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Full Cayley graph characterization for commutative magmas with a left identity `r`. -/
theorem cayleyMagma_comm_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    (∃ (_ : CommMagma V) (emb : (Set.univ : Set V) ↪ A),
      IsLeftIdentity r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsLocallyCommutativeVertex r := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot, hcomm⟩ ↦ ?_⟩
  · rintro ⟨inst, emb, hr, rfl⟩
    obtain ⟨hd, hsc, hos, hrt⟩ := (cayleyMagma_leftIdentity_iff _ r).mp ⟨inst.toMul, emb, hr, rfl⟩
    exact ⟨hd, hsc, hos, hrt, generalizedCayleyGraph_leftIdentity_isLocallyCommutative _ emb hr⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    let inst : CommMagma V :=
      { edgeMul G r hdet hroot hr_prop with
        mul_comm := edgeProduct_comm G r hdet hroot hr_prop hcomm }
    exact ⟨inst, fullRootEmb G r hdet hroot, edgeProduct_isLeftIdentity G r hdet hroot hr_prop,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Full Cayley graph characterization for unital magmas with two-sided identity `r`. -/
theorem cayleyMagma_identity_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    (∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
      IsIdentity r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsLoopPropagatingVertex r := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot, hloop⟩ ↦ ?_⟩
  · rintro ⟨inst, emb, hr, rfl⟩
    have hr_left : IsLeftIdentity r := (isLeftIdentity_iff r).mpr ((isIdentity_iff r).mp hr).1
    obtain ⟨hd, hsc, hos, hrt⟩ := (cayleyMagma_leftIdentity_iff _ r).mp ⟨inst, emb, hr_left, rfl⟩
    exact ⟨hd, hsc, hos, hrt, generalizedCayleyGraph_identity_isLoopPropagating _ emb hr⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    exact ⟨edgeMul G r hdet hroot hr_prop, fullRootEmb G r hdet hroot,
      edgeProduct_isIdentity G r hdet hroot hr_prop hloop,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Full Cayley graph characterization for left-cancellative magmas with a left identity `r`. -/
theorem cayleyMagma_leftCancel_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    (∃ (inst : Mul V) (_ : @IsLeftCancelMul V inst) (emb : (Set.univ : Set V) ↪ A),
      @IsLeftIdentity V inst r ∧ G = @generalizedCayleyGraph V inst Set.univ A emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsSimple := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot, hsimp⟩ ↦ ?_⟩
  · rintro ⟨inst, hcancel, emb, hr, rfl⟩; let _ := inst; let _ := hcancel
    obtain ⟨hd, hsc, hos, hrt⟩ := (cayleyMagma_leftIdentity_iff _ r).mp ⟨inst, emb, hr, rfl⟩
    exact ⟨hd, hsc, hos, hrt, generalizedCayleyGraph_isSimple V Set.univ emb⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    exact ⟨edgeMul G r hdet hroot hr_prop,
      edgeProduct_isLeftCancelMul G r hdet hroot hr_prop
        (isOnePropagating_of_sourceComplete_simple hsc hsimp),
      fullRootEmb G r hdet hroot, edgeProduct_isLeftIdentity G r hdet hroot hr_prop,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Full Cayley graph characterization for right-cancellative magmas with a left identity `r`. -/
theorem cayleyMagma_rightCancel_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    (∃ (inst : Mul V) (_ : @IsRightCancelMul V inst) (emb : (Set.univ : Set V) ↪ A),
      @IsLeftIdentity V inst r ∧ G = @generalizedCayleyGraph V inst Set.univ A emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsCoDeterministic := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot, hcodet⟩ ↦ ?_⟩
  · rintro ⟨inst, hcancel, emb, hr, rfl⟩; let _ := inst; let _ := hcancel
    obtain ⟨hd, hsc, hos, hrt⟩ := (cayleyMagma_leftIdentity_iff _ r).mp ⟨inst, emb, hr, rfl⟩
    exact ⟨hd, hsc, hos, hrt, generalizedCayleyGraph_isCoDeterministic V Set.univ emb⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    exact ⟨edgeMul G r hdet hroot hr_prop,
      edgeProduct_isRightCancelMul G r hdet hroot hr_prop hcodet,
      fullRootEmb G r hdet hroot, edgeProduct_isLeftIdentity G r hdet hroot hr_prop,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Full Cayley graph characterization for cancellative magmas with a left identity `r`. -/
theorem cayleyMagma_cancel_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    (∃ (inst : Mul V) (_ : @IsCancelMul V inst) (emb : (Set.univ : Set V) ↪ A),
      @IsLeftIdentity V inst r ∧ G = @generalizedCayleyGraph V inst Set.univ A emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsSimple ∧ G.IsCoDeterministic := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot, hsimp, hcodet⟩ ↦ ?_⟩
  · rintro ⟨inst, hcancel, emb, hr, rfl⟩; let _ := inst; let _ := hcancel
    obtain ⟨hd, hsc, hos, hrt⟩ := (cayleyMagma_leftIdentity_iff _ r).mp ⟨inst, emb, hr, rfl⟩
    exact ⟨hd, hsc, hos, hrt, generalizedCayleyGraph_isSimple V Set.univ emb,
      generalizedCayleyGraph_isCoDeterministic V Set.univ emb⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    let _ : Mul V := edgeMul G r hdet hroot hr_prop
    have _ : IsLeftCancelMul V := edgeProduct_isLeftCancelMul G r hdet hroot hr_prop
      (isOnePropagating_of_sourceComplete_simple hsc hsimp)
    have _ : IsRightCancelMul V := edgeProduct_isRightCancelMul G r hdet hroot hr_prop hcodet
    exact ⟨edgeMul G r hdet hroot hr_prop, {}, fullRootEmb G r hdet hroot,
      edgeProduct_isLeftIdentity G r hdet hroot hr_prop,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Full Cayley graph characterization for magmas with left identity `r` that are left-invertible
with respect to `r`. -/
theorem cayleyMagma_leftInvertible_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    (∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
      IsLeftIdentity r ∧ IsLeftInvertible r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsTargetCompleteVertex r := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot, htc⟩ ↦ ?_⟩
  · rintro ⟨inst, emb, hr, hinv, rfl⟩
    obtain ⟨hd, hsc, hos, hrt⟩ := (cayleyMagma_leftIdentity_iff _ r).mp ⟨inst, emb, hr, rfl⟩
    exact ⟨hd, hsc, hos, hrt, generalizedCayleyGraph_leftInvertible_isTargetComplete _ emb hinv⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    exact ⟨edgeMul G r hdet hroot hr_prop, fullRootEmb G r hdet hroot,
      edgeProduct_isLeftIdentity G r hdet hroot hr_prop,
      edgeProduct_isLeftInvertible G r hdet hroot hr_prop htc,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Full Cayley graph characterization for magmas with left identity `r` that are right-invertible
with respect to `r`. -/
theorem cayleyMagma_rightInvertible_iff {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) :
    (∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
      IsLeftIdentity r ∧ IsRightInvertible r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsOneCoroot r := by
  refine ⟨?_, fun ⟨hdet, hsc, hos, hroot, hcoroot⟩ ↦ ?_⟩
  · rintro ⟨inst, emb, hr, hinv, rfl⟩
    obtain ⟨hd, hsc, hos, hrt⟩ := (cayleyMagma_leftIdentity_iff _ r).mp ⟨inst, emb, hr, rfl⟩
    exact ⟨hd, hsc, hos, hrt, generalizedCayleyGraph_univ_rightInvertible_isOneCoroot emb hinv⟩
  · let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hsc hos
    exact ⟨edgeMul G r hdet hroot hr_prop, fullRootEmb G r hdet hroot,
      edgeProduct_isLeftIdentity G r hdet hroot hr_prop,
      edgeProduct_isRightInvertible G r hdet hroot hr_prop (G.isSourceComplete_iff.mp hsc r)
        hcoroot,
      eq_generalizedCayleyGraph_univ_of_oneRoot G r hdet hsc hos hroot⟩

/-- Combined graph-theoretic characterization of full-label generalized Cayley graphs
`\mathcal{C}\llbracket M \rrbracket` across magmas with left identity, commutative magmas, unital
magmas, left-cancellative, right-cancellative, cancellative, left-invertible, and right-invertible
magmas. -/
theorem cayleyMagma_characterization {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    ((∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
        IsLeftIdentity r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r) ∧
    ((∃ (_ : CommMagma V) (emb : (Set.univ : Set V) ↪ A),
        IsLeftIdentity r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsLocallyCommutativeVertex r) ∧
    ((∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
        IsIdentity r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsLoopPropagatingVertex r) ∧
    ((∃ (inst : Mul V) (_ : @IsLeftCancelMul V inst) (emb : (Set.univ : Set V) ↪ A),
        @IsLeftIdentity V inst r ∧ G = @generalizedCayleyGraph V inst Set.univ A emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsSimple) ∧
    ((∃ (inst : Mul V) (_ : @IsRightCancelMul V inst) (emb : (Set.univ : Set V) ↪ A),
        @IsLeftIdentity V inst r ∧ G = @generalizedCayleyGraph V inst Set.univ A emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsCoDeterministic) ∧
    ((∃ (inst : Mul V) (_ : @IsCancelMul V inst) (emb : (Set.univ : Set V) ↪ A),
        @IsLeftIdentity V inst r ∧ G = @generalizedCayleyGraph V inst Set.univ A emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsSimple ∧ G.IsCoDeterministic) ∧
    ((∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
        IsLeftIdentity r ∧ IsLeftInvertible r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsTargetCompleteVertex r) ∧
    ((∃ (_ : Mul V) (emb : (Set.univ : Set V) ↪ A),
        IsLeftIdentity r ∧ IsRightInvertible r ∧ G = generalizedCayleyGraph V Set.univ emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ G.IsOutSimpleVertex r ∧ G.IsOneRoot r ∧
        G.IsOneCoroot r) :=
  ⟨cayleyMagma_leftIdentity_iff G r, cayleyMagma_comm_iff G r, cayleyMagma_identity_iff G r,
    cayleyMagma_leftCancel_iff G r, cayleyMagma_rightCancel_iff G r, cayleyMagma_cancel_iff G r,
    cayleyMagma_leftInvertible_iff G r, cayleyMagma_rightInvertible_iff G r⟩

end FullCayleyCharacterization

/-! ### Characterizations of generalized Cayley graphs of magmas -/

section GeneralizedCayleyCharacterizations

private noncomputable def successorEmb {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) : G.successors r ↪ A where
  toFun q := Classical.choose ((mem_successors_iff_edge G r q.1).mp q.2)
  inj' := by
    intro q₁ q₂ (h : Classical.choose _ = Classical.choose _)
    apply Subtype.ext
    have h₁ : G.Edge r _ q₁.1 := Classical.choose_spec ((mem_successors_iff_edge G r q₁.1).mp q₁.2)
    have h₂ : G.Edge r _ q₂.1 := Classical.choose_spec ((mem_successors_iff_edge G r q₂.1).mp q₂.2)
    rw [← h] at h₂
    exact G.isDeterministic_iff.mp hdet h₁ h₂

private theorem successorEmb_edge {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (q : G.successors r) :
    G.Edge r (successorEmb G r hdet q) q.1 :=
  Classical.choose_spec ((mem_successors_iff_edge G r q.1).mp q.2)

private theorem completion_outSimple_oneRoot {V : Type u} {H : LabeledGraph V V} {r : V}
    (hroot_iff : ∀ q t : V, H.Edge r q t ↔ t = q) :
    H.IsOutSimpleVertex r ∧ H.IsOneRoot r := by
  refine ⟨?_, ?_⟩
  · rw [isOutSimpleVertex_iff]
    exact fun a b t ha hb ↦ ((hroot_iff a t).mp ha).symm.trans ((hroot_iff b t).mp hb)
  · rw [isOneRoot_iff_edge]
    exact fun s ↦ ⟨s, (hroot_iff s s).mpr rfl⟩

private theorem eq_generalizedCayleyGraph_of_completion {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (r : V) (hdet : G.IsDeterministic) (hsc : G.IsSourceComplete)
    (hos : G.IsOutSimpleVertex r) (H : LabeledGraph V V) (hH_det : H.IsDeterministic)
    (hH_root : H.IsOneRoot r) (hH_prop : H.IsOnePropagatingVertex r)
    (hroot_iff : ∀ q t : V, H.Edge r q t ↔ t = q)
    (hsucc_iff : ∀ s q t : V, q ∈ G.successors r →
      (H.Edge s q t ↔ ∃ a : A, G.Edge s a t ∧ G.Edge r a q)) :
    G = @generalizedCayleyGraph V (edgeMul H r hH_det hH_root hH_prop)
      (G.successors r) A (successorEmb G r hdet) := by
  have hos' := (G.isOutSimpleVertex_iff r).mp hos
  have hsc_r := (G.isSourceCompleteVertex_iff r).mp (G.isSourceComplete_iff.mp hsc r)
  ext s a t
  rw [@generalizedCayleyGraph_edge V (edgeMul H r hH_det hH_root hH_prop)]
  refine ⟨fun hsat ↦ ?_, ?_⟩
  · obtain ⟨q, hrq⟩ := hsc_r a (mem_labels_of_edge hsat)
    have hq : q ∈ G.successors r := (mem_successors_iff_edge G r q).mpr ⟨a, hrq⟩
    exact ⟨⟨q, hq⟩, hos' (successorEmb_edge G r hdet ⟨q, hq⟩) hrq,
      edgeProduct_eq_of_edge H r hH_det hH_root hH_prop ((hroot_iff q q).mpr rfl)
        ((hsucc_iff s q t hq).mpr ⟨a, hsat, hrq⟩)⟩
  · rintro ⟨q, rfl, rfl⟩
    have hrq := successorEmb_edge G r hdet q
    obtain ⟨a', hsa', hra'⟩ := (hsucc_iff s q.1 _ q.2).mp
      (edgeProduct_spec H r hH_det hH_root hH_prop (s := s) ((hroot_iff q.1 q.1).mpr rfl))
    have ha : a' = successorEmb G r hdet q := hos' hra' hrq
    rw [← ha]
    exact hsa'

/-- Caucal's completion graph `G₁` extending `G` outside `G.successors r` for a magma with left
identity `r`. -/
private def extGraphLeftId {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    LabeledGraph V V where
  layer q :=
    { Adj s t :=
        (∃ a : A, G.Edge s a t ∧ G.Edge r a q) ∨
          (s = r ∧ t = q ∧ q ∉ G.successors r) ∨
          (s ≠ r ∧ t = r ∧ q ∉ G.successors r) }

private theorem extGraphLeftId_succ_edge {V : Type u} {A : Type v} (G : LabeledGraph V A)
    {r s q t : V} (hq : q ∈ G.successors r) :
    (extGraphLeftId G r).Edge s q t ↔ ∃ a : A, G.Edge s a t ∧ G.Edge r a q :=
  ⟨fun h ↦ h.elim id (fun h' ↦ h'.elim (fun h₂ ↦ absurd hq h₂.2.2) (fun h₃ ↦ absurd hq h₃.2.2)),
    Or.inl⟩

private theorem extGraphLeftId_root_edge {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (q t : V) :
    (extGraphLeftId G r).Edge r q t ↔ t = q := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (⟨a, hrt, hrq⟩ | ⟨_, h, _⟩ | ⟨hne, _, _⟩)
    · exact G.isDeterministic_iff.mp hdet hrt hrq
    · exact h
    · exact absurd rfl hne
  · rw [h]
    by_cases hq : q ∈ G.successors r
    · obtain ⟨a, ha⟩ := (mem_successors_iff_edge G r q).mp hq
      exact Or.inl ⟨a, ha, ha⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hq⟩)

private theorem isDeterministic_of_completion {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (r : V) (G' : LabeledGraph V V)
    (hdet : G.IsDeterministic) (hos : G.IsOutSimpleVertex r)
    (hsucc : ∀ {s q t : V}, q ∈ G.successors r →
      (G'.Edge s q t ↔ ∃ a : A, G.Edge s a t ∧ G.Edge r a q))
    (hnon : ∀ {s t₁ t₂ q : V}, q ∉ G.successors r →
      G'.Edge s q t₁ → G'.Edge s q t₂ → t₁ = t₂) :
    G'.IsDeterministic := by
  rw [isDeterministic_iff]
  intro s t₁ t₂ q h₁ h₂
  by_cases hq : q ∈ G.successors r
  · obtain ⟨a₁, hs₁, hr₁⟩ := (hsucc hq).mp h₁
    obtain ⟨a₂, hs₂, hr₂⟩ := (hsucc hq).mp h₂
    have ha := (G.isOutSimpleVertex_iff r).mp hos hr₁ hr₂
    rw [ha] at hs₁
    exact G.isDeterministic_iff.mp hdet hs₁ hs₂
  · exact hnon hq h₁ h₂

private theorem isSourceComplete_of_completion {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (H : LabeledGraph V V) (hsc : G.IsSourceComplete)
    (hsucc : ∀ {s q t : V}, (∃ a : A, G.Edge s a t ∧ G.Edge r a q) → H.Edge s q t)
    (hnon : ∀ s q : V, q ∉ G.successors r → ∃ t : V, H.Edge s q t) :
    H.IsSourceComplete := by
  rw [isSourceComplete_iff]; intro s; rw [isSourceCompleteVertex_iff]; intro q _
  by_cases hq : q ∈ G.successors r
  · obtain ⟨a, hrq⟩ := (mem_successors_iff_edge G r q).mp hq
    obtain ⟨t, hst⟩ := (G.isSourceCompleteVertex_iff s).mp
      (G.isSourceComplete_iff.mp hsc s) a (mem_labels_of_edge hrq)
    exact ⟨t, hsucc ⟨a, hst, hrq⟩⟩
  · exact hnon s q hq

private theorem extGraphLeftId_isDeterministic {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hdet : G.IsDeterministic) (hos : G.IsOutSimpleVertex r) :
    (extGraphLeftId G r).IsDeterministic :=
  isDeterministic_of_completion G r (extGraphLeftId G r) hdet hos
    (fun hq ↦ extGraphLeftId_succ_edge G hq) fun {s t₁ t₂ q} hq h₁ h₂ ↦ by
    have not1 : ∀ t, ¬ ∃ a : A, G.Edge s a t ∧ G.Edge r a q :=
      fun _ ⟨a, _, hrq⟩ ↦ hq ((mem_successors_iff_edge G r q).mpr ⟨a, hrq⟩)
    rcases h₁.resolve_left (not1 t₁) with ⟨hs, ht₁, _⟩ | ⟨hsne, ht₁, _⟩ <;>
      rcases h₂.resolve_left (not1 t₂) with ⟨hs₂, ht₂, _⟩ | ⟨hsne₂, ht₂, _⟩
    · exact ht₁.trans ht₂.symm
    · exact absurd hs hsne₂
    · exact absurd hs₂ hsne
    · exact ht₁.trans ht₂.symm

private theorem extGraphLeftId_isSourceComplete {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hsc : G.IsSourceComplete) :
    (extGraphLeftId G r).IsSourceComplete :=
  isSourceComplete_of_completion G r (extGraphLeftId G r) hsc Or.inl fun s q hq ↦ by
    by_cases hs : s = r
    · exact ⟨q, Or.inr (Or.inl ⟨hs, rfl, hq⟩)⟩
    · exact ⟨r, Or.inr (Or.inr ⟨hs, rfl, hq⟩)⟩

/-- A graph is a generalized Cayley graph of a magma with a left identity if and only if it is
deterministic and source-complete with an out-simple vertex. -/
theorem magmaLeftIdentity_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (_ : Mul V) (Q : Set V) (emb : Q ↪ A) (r : V),
      IsLeftIdentity r ∧ G = generalizedCayleyGraph V Q emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧ ∃ r : V, G.IsOutSimpleVertex r := by
  refine ⟨?_, fun ⟨hdet, hsc, r, hos⟩ ↦ ?_⟩
  · rintro ⟨_, Q, emb, r, hr, rfl⟩
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isSourceComplete V Q emb,
      r, generalizedCayleyGraph_leftIdentity_isOutSimple Q emb hr⟩
  · let G₁ := extGraphLeftId G r
    have hG₁_det := extGraphLeftId_isDeterministic G r hdet hos
    have hG₁_sc := extGraphLeftId_isSourceComplete G r hsc
    obtain ⟨hG₁_os, hG₁_root⟩ := completion_outSimple_oneRoot (extGraphLeftId_root_edge G r hdet)
    let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hG₁_sc hG₁_os
    exact ⟨edgeMul G₁ r hG₁_det hG₁_root hr_prop, G.successors r, successorEmb G r hdet, r,
      edgeProduct_isLeftIdentity G₁ r hG₁_det hG₁_root hr_prop,
      eq_generalizedCayleyGraph_of_completion G r hdet hsc hos G₁ hG₁_det hG₁_root hr_prop
        (extGraphLeftId_root_edge G r hdet) (fun _ _ _ hq ↦ extGraphLeftId_succ_edge G hq)⟩

/-- Caucal's completion graph `G₂` preserving loop-propagation at `r` for a unital magma. -/
private def extGraphUnital {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    LabeledGraph V V where
  layer q :=
    { Adj s t :=
        (∃ a : A, G.Edge s a t ∧ G.Edge r a q) ∨
          (s = r ∧ t = q ∧ q ∉ G.successors r) ∨
          (s ≠ r ∧ q = r ∧ t = s ∧ r ∉ G.successors r) ∨
          (s ≠ r ∧ q ≠ r ∧ t = r ∧ q ∉ G.successors r) }

private theorem extGraphUnital_succ_edge {V : Type u} {A : Type v} (G : LabeledGraph V A)
    {r s q t : V} (hq : q ∈ G.successors r) :
    (extGraphUnital G r).Edge s q t ↔ ∃ a : A, G.Edge s a t ∧ G.Edge r a q := by
  refine ⟨?_, Or.inl⟩
  rintro (h₁ | ⟨_, _, hqnot⟩ | ⟨_, hqr, _, hrnot⟩ | ⟨_, _, _, hqnot⟩)
  · exact h₁
  · exact absurd hq hqnot
  · exact absurd (hqr ▸ hq) hrnot
  · exact absurd hq hqnot

private theorem extGraphUnital_root_edge {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (q t : V) :
    (extGraphUnital G r).Edge r q t ↔ t = q := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (⟨a, hrt, hrq⟩ | ⟨_, h, _⟩ | ⟨hne, _, _, _⟩ | ⟨hne, _, _, _⟩)
    · exact G.isDeterministic_iff.mp hdet hrt hrq
    · exact h
    · exact absurd rfl hne
    · exact absurd rfl hne
  · rw [h]
    by_cases hq : q ∈ G.successors r
    · obtain ⟨a, ha⟩ := (mem_successors_iff_edge G r q).mp hq
      exact Or.inl ⟨a, ha, ha⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hq⟩)

private theorem extGraphUnital_isDeterministic {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hdet : G.IsDeterministic) (hos : G.IsOutSimpleVertex r) :
    (extGraphUnital G r).IsDeterministic :=
  isDeterministic_of_completion G r (extGraphUnital G r) hdet hos
    (fun hq ↦ extGraphUnital_succ_edge G hq) fun {s t₁ t₂ q} hq h₁ h₂ ↦ by
    have not1 : ∀ t, ¬ ∃ a : A, G.Edge s a t ∧ G.Edge r a q :=
      fun _ ⟨a, _, hrq⟩ ↦ hq ((mem_successors_iff_edge G r q).mpr ⟨a, hrq⟩)
    rcases h₁.resolve_left (not1 t₁) with ⟨hs, ht₁, _⟩ | ⟨hsne, hqr, ht₁, _⟩ | ⟨hsne, hqne, ht₁, _⟩
    · rcases h₂.resolve_left (not1 t₂) with ⟨_, ht₂, _⟩ | ⟨hne, _, _, _⟩ | ⟨hne, _, _, _⟩
      · exact ht₁.trans ht₂.symm
      · exact absurd hs hne
      · exact absurd hs hne
    · rcases h₂.resolve_left (not1 t₂) with ⟨hs₂, _, _⟩ | ⟨_, _, ht₂, _⟩ | ⟨_, hqne, _, _⟩
      · exact absurd hs₂ hsne
      · exact ht₁.trans ht₂.symm
      · exact absurd hqr hqne
    · rcases h₂.resolve_left (not1 t₂) with ⟨hs₂, _, _⟩ | ⟨_, hqr₂, _, _⟩ | ⟨_, _, ht₂, _⟩
      · exact absurd hs₂ hsne
      · exact absurd hqr₂ hqne
      · exact ht₁.trans ht₂.symm

private theorem extGraphUnital_isSourceComplete {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hsc : G.IsSourceComplete) :
    (extGraphUnital G r).IsSourceComplete :=
  isSourceComplete_of_completion G r (extGraphUnital G r) hsc Or.inl fun s q hq ↦ by
    by_cases hs : s = r
    · exact ⟨q, Or.inr (Or.inl ⟨hs, rfl, hq⟩)⟩
    · by_cases hqr : q = r
      · exact ⟨s, Or.inr (Or.inr (Or.inl ⟨hs, hqr, rfl, hqr ▸ hq⟩))⟩
      · exact ⟨r, Or.inr (Or.inr (Or.inr ⟨hs, hqr, rfl, hq⟩))⟩

private theorem extGraphUnital_isLoopPropagating {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hdet : G.IsDeterministic) (hloop : G.IsLoopPropagatingVertex r) :
    (extGraphUnital G r).IsLoopPropagatingVertex r := by
  rw [isLoopPropagatingVertex_iff]
  have hloop' := (G.isLoopPropagatingVertex_iff r).mp hloop
  intro q hloop_r t
  have hqr : q = r := ((extGraphUnital_root_edge G r hdet q r).mp hloop_r).symm
  rw [hqr]
  by_cases htr : t = r
  · rw [htr]
    exact (extGraphUnital_root_edge G r hdet r r).mpr rfl
  · by_cases hrQ : r ∈ G.successors r
    · obtain ⟨a, har⟩ := (mem_successors_iff_edge G r r).mp hrQ
      exact Or.inl ⟨a, hloop' har t, har⟩
    · exact Or.inr (Or.inr (Or.inl ⟨htr, rfl, rfl, hrQ⟩))

/-- A graph is a generalized Cayley graph of a unital magma if and only if it is deterministic and
source-complete with an out-simple and loop-propagating vertex. -/
theorem unitalMagma_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (_ : MulOneClass V) (Q : Set V) (emb : Q ↪ A),
      G = generalizedCayleyGraph V Q emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧
        ∃ r : V, G.IsOutSimpleVertex r ∧ G.IsLoopPropagatingVertex r := by
  refine ⟨?_, fun ⟨hdet, hsc, r, hos, hloop⟩ ↦ ?_⟩
  · rintro ⟨_, Q, emb, rfl⟩
    have h1_left : IsLeftIdentity (1 : V) := (isLeftIdentity_iff (1 : V)).mpr one_mul
    have h1_id : IsIdentity (1 : V) := (isIdentity_iff (1 : V)).mpr ⟨one_mul, mul_one⟩
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isSourceComplete V Q emb,
      1, generalizedCayleyGraph_leftIdentity_isOutSimple Q emb h1_left,
      generalizedCayleyGraph_identity_isLoopPropagating Q emb h1_id⟩
  · let G₂ := extGraphUnital G r
    have hG₂_det := extGraphUnital_isDeterministic G r hdet hos
    have hG₂_sc := extGraphUnital_isSourceComplete G r hsc
    obtain ⟨hG₂_os, hG₂_root⟩ := completion_outSimple_oneRoot (extGraphUnital_root_edge G r hdet)
    have hG₂_loop := extGraphUnital_isLoopPropagating G r hdet hloop
    let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hG₂_sc hG₂_os
    let inst : MulOneClass V :=
      { edgeMul G₂ r hG₂_det hG₂_root hr_prop with
        one := r
        one_mul := edgeProduct_left_id G₂ r hG₂_det hG₂_root hr_prop
        mul_one := edgeProduct_right_id G₂ r hG₂_det hG₂_root hr_prop hG₂_loop }
    exact ⟨inst, G.successors r, successorEmb G r hdet,
      eq_generalizedCayleyGraph_of_completion G r hdet hsc hos G₂ hG₂_det hG₂_root hr_prop
        (extGraphUnital_root_edge G r hdet) (fun _ _ _ hq ↦ extGraphUnital_succ_edge G hq)⟩

/-- Caucal's completion graph `G₃` preserving local commutativity and loop-propagation at `r` for
a commutative unital magma. -/
private def extGraphCommUnital {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    LabeledGraph V V where
  layer q :=
    { Adj s t :=
        (∃ a : A, G.Edge s a t ∧ G.Edge r a q) ∨
          (s = r ∧ t = q ∧ q ∉ G.successors r) ∨
          (s ≠ r ∧ q = r ∧ t = s ∧ r ∉ G.successors r) ∨
          (s ∉ G.successors r ∧ s ≠ r ∧ q ∉ G.successors r ∧ q ≠ r ∧ t = r) ∨
          (∃ a : A, G.Edge q a t ∧ G.Edge r a s ∧ s ≠ r ∧ q ∉ G.successors r ∧ q ≠ r) }

private theorem extGraphCommUnital_succ_edge {V : Type u} {A : Type v} (G : LabeledGraph V A)
    {r s q t : V} (hq : q ∈ G.successors r) :
    (extGraphCommUnital G r).Edge s q t ↔ ∃ a : A, G.Edge s a t ∧ G.Edge r a q := by
  refine ⟨?_, Or.inl⟩
  rintro (h₁ | ⟨_, _, hqnot⟩ | ⟨_, hqr, _, hrnot⟩ | ⟨_, _, hqnot, _, _⟩ | ⟨_, _, _, _, hqnot, _⟩)
  · exact h₁
  · exact absurd hq hqnot
  · exact absurd (hqr ▸ hq) hrnot
  · exact absurd hq hqnot
  · exact absurd hq hqnot

private theorem extGraphCommUnital_root_edge {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hdet : G.IsDeterministic) (q t : V) :
    (extGraphCommUnital G r).Edge r q t ↔ t = q := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (⟨a, hrt, hrq⟩ | ⟨_, h, _⟩ | ⟨hne, _, _, _⟩ | ⟨_, hne, _, _, _⟩ |
        ⟨_, _, _, hne, _, _⟩)
    · exact G.isDeterministic_iff.mp hdet hrt hrq
    · exact h
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
  · rw [h]
    by_cases hq : q ∈ G.successors r
    · obtain ⟨a, ha⟩ := (mem_successors_iff_edge G r q).mp hq
      exact Or.inl ⟨a, ha, ha⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hq⟩)

private theorem extGraphCommUnital_isDeterministic {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (r : V) (hdet : G.IsDeterministic) (hos : G.IsOutSimpleVertex r) :
    (extGraphCommUnital G r).IsDeterministic :=
  isDeterministic_of_completion G r (extGraphCommUnital G r) hdet hos
    (fun hq ↦ extGraphCommUnital_succ_edge G hq) fun {s t₁ t₂ q} hq h₁ h₂ ↦ by
    have hdet' := G.isDeterministic_iff.mp hdet
    have hos' := (G.isOutSimpleVertex_iff r).mp hos
    have not1 : ∀ t, ¬ ∃ a : A, G.Edge s a t ∧ G.Edge r a q :=
      fun _ ⟨a, _, hrq⟩ ↦ hq ((mem_successors_iff_edge G r q).mpr ⟨a, hrq⟩)
    rcases h₁.resolve_left (not1 t₁) with ⟨hs, ht₁, _⟩ | ⟨hsne, hqr, ht₁, _⟩ |
        ⟨hsnot, hsne, _, hqne, ht₁⟩ | ⟨a₁, hq₁, hrs₁, hsne, _, hqne⟩
    · rcases h₂.resolve_left (not1 t₂) with ⟨_, ht₂, _⟩ | ⟨hne, _, _, _⟩ | ⟨_, hne, _, _, _⟩ |
          ⟨_, _, _, hne, _, _⟩
      · exact ht₁.trans ht₂.symm
      · exact absurd hs hne
      · exact absurd hs hne
      · exact absurd hs hne
    · rcases h₂.resolve_left (not1 t₂) with ⟨hs₂, _, _⟩ | ⟨_, _, ht₂, _⟩ | ⟨_, _, _, hqne, _⟩ |
          ⟨_, _, _, _, _, hqne⟩
      · exact absurd hs₂ hsne
      · exact ht₁.trans ht₂.symm
      · exact absurd hqr hqne
      · exact absurd hqr hqne
    · rcases h₂.resolve_left (not1 t₂) with ⟨hs₂, _, _⟩ | ⟨_, hqr₂, _, _⟩ | ⟨_, _, _, _, ht₂⟩ |
          ⟨a₂, _, hrs₂, _, _, _⟩
      · exact absurd hs₂ hsne
      · exact absurd hqr₂ hqne
      · exact ht₁.trans ht₂.symm
      · exact absurd ((mem_successors_iff_edge G r s).mpr ⟨a₂, hrs₂⟩) hsnot
    · have hs : s ∈ G.successors r := (mem_successors_iff_edge G r s).mpr ⟨a₁, hrs₁⟩
      rcases h₂.resolve_left (not1 t₂) with ⟨hs₂, _, _⟩ | ⟨_, hqr₂, _, _⟩ | ⟨hsnot, _, _, _, _⟩ |
          ⟨a₂, hq₂, hrs₂, _, _, _⟩
      · exact absurd hs₂ hsne
      · exact absurd hqr₂ hqne
      · exact absurd hs hsnot
      · have ha := hos' hrs₁ hrs₂; rw [ha] at hq₁; exact hdet' hq₁ hq₂

private theorem extGraphCommUnital_isSourceComplete {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (r : V) (hsc : G.IsSourceComplete) :
    (extGraphCommUnital G r).IsSourceComplete :=
  isSourceComplete_of_completion G r (extGraphCommUnital G r) hsc Or.inl fun s q hq ↦ by
    by_cases hsr : s = r
    · exact ⟨q, Or.inr (Or.inl ⟨hsr, rfl, hq⟩)⟩
    · by_cases hqr : q = r
      · exact ⟨s, Or.inr (Or.inr (Or.inl ⟨hsr, hqr, rfl, hqr ▸ hq⟩))⟩
      · by_cases hs : s ∈ G.successors r
        · obtain ⟨a, hrs⟩ := (mem_successors_iff_edge G r s).mp hs
          obtain ⟨t, hqt⟩ := (G.isSourceCompleteVertex_iff q).mp
            (G.isSourceComplete_iff.mp hsc q) a (mem_labels_of_edge hrs)
          exact ⟨t, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, hqt, hrs, hsr, hq, hqr⟩)))⟩
        · exact ⟨r, Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, hsr, hq, hqr, rfl⟩)))⟩

private theorem extGraphCommUnital_edge_right_root {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (r : V) (hdet : G.IsDeterministic) (hos : G.IsOutSimpleVertex r)
    (hloop : G.IsLoopPropagatingVertex r) (s t : V) :
    (extGraphCommUnital G r).Edge s r t ↔ t = s := by
  have hs_self : (extGraphCommUnital G r).Edge s r s := by
    by_cases hsr : s = r
    · rw [hsr]; exact (extGraphCommUnital_root_edge G r hdet r r).mpr rfl
    · by_cases hrQ : r ∈ G.successors r
      · obtain ⟨a, har⟩ := (mem_successors_iff_edge G r r).mp hrQ
        exact Or.inl ⟨a, (G.isLoopPropagatingVertex_iff r).mp hloop har s, har⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hsr, rfl, rfl, hrQ⟩))
  exact ⟨fun he ↦ (extGraphCommUnital G r).isDeterministic_iff.mp
      (extGraphCommUnital_isDeterministic G r hdet hos) he hs_self,
    fun h ↦ h.symm ▸ hs_self⟩

private theorem extGraphCommUnital_edge_symm {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hdet : G.IsDeterministic) (hos : G.IsOutSimpleVertex r)
    (hloop : G.IsLoopPropagatingVertex r) (hcomm : G.IsLocallyCommutativeVertex r)
    {x y t : V} (hxy : (extGraphCommUnital G r).Edge x y t) :
    (extGraphCommUnital G r).Edge y x t := by
  by_cases hxr : x = r
  · rw [hxr] at hxy ⊢
    rw [(extGraphCommUnital_root_edge G r hdet y t).mp hxy]
    exact (extGraphCommUnital_edge_right_root G r hdet hos hloop y y).mpr rfl
  · by_cases hyr : y = r
    · rw [hyr] at hxy ⊢
      rw [(extGraphCommUnital_edge_right_root G r hdet hos hloop x t).mp hxy]
      exact (extGraphCommUnital_root_edge G r hdet x x).mpr rfl
    · by_cases hyQ : y ∈ G.successors r
      · obtain ⟨b, hxb, hry⟩ := (extGraphCommUnital_succ_edge G hyQ).mp hxy
        by_cases hxQ : x ∈ G.successors r
        · obtain ⟨a, hrx⟩ := (mem_successors_iff_edge G r x).mp hxQ
          have hab : G.StepWord r (FreeMonoid.of a * FreeMonoid.of b) t :=
            (G.stepWord_of_mul r t a _).mpr ⟨x, hrx, (G.stepWord_of x b t).mpr hxb⟩
          have hba := (G.isLocallyCommutativeVertex_iff r).mp hcomm
            (mem_labels_of_edge hrx) (mem_labels_of_edge hry) hab
          obtain ⟨u, hru, hut⟩ := (G.stepWord_of_mul r t b _).mp hba
          have huy : u = y := G.isDeterministic_iff.mp hdet hru hry
          rw [huy] at hut
          exact Or.inl ⟨a, (G.stepWord_of y a t).mp hut, hrx⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hxb, hry, hyr, hxQ, hxr⟩)))
      · have not1 : ¬ ∃ b : A, G.Edge x b t ∧ G.Edge r b y :=
          fun ⟨b, _, hry⟩ ↦ hyQ ((mem_successors_iff_edge G r y).mpr ⟨b, hry⟩)
        rcases hxy.resolve_left not1 with ⟨h, _, _⟩ | ⟨_, h, _, _⟩ |
            ⟨hxnot, _, _, _, ht⟩ | ⟨a, hyat, hrx, _, _, _⟩
        · exact absurd h hxr
        · exact absurd h hyr
        · rw [ht]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyQ, hyr, hxnot, hxr, rfl⟩)))
        · exact Or.inl ⟨a, hyat, hrx⟩

/-- A graph is a generalized Cayley graph of a commutative unital magma if and only if it is
deterministic and source-complete with an out-simple, loop-propagating, and locally commutative
vertex. -/
theorem commUnitalMagma_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (_ : CommMagma V) (Q : Set V) (emb : Q ↪ A) (r : V),
      IsIdentity r ∧ G = generalizedCayleyGraph V Q emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧
        ∃ r : V, G.IsOutSimpleVertex r ∧ G.IsLoopPropagatingVertex r ∧
          G.IsLocallyCommutativeVertex r := by
  refine ⟨?_, fun ⟨hdet, hsc, r, hos, hloop, hcomm⟩ ↦ ?_⟩
  · rintro ⟨_, Q, emb, r, hr, rfl⟩
    have hr_left : IsLeftIdentity r := (isLeftIdentity_iff r).mpr ((isIdentity_iff r).mp hr).1
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isSourceComplete V Q emb,
      r, generalizedCayleyGraph_leftIdentity_isOutSimple Q emb hr_left,
      generalizedCayleyGraph_identity_isLoopPropagating Q emb hr,
      generalizedCayleyGraph_leftIdentity_isLocallyCommutative Q emb hr_left⟩
  · let G₃ := extGraphCommUnital G r
    have hG₃_det := extGraphCommUnital_isDeterministic G r hdet hos
    have hG₃_sc := extGraphCommUnital_isSourceComplete G r hsc
    obtain ⟨hG₃_os, hG₃_root⟩ :=
      completion_outSimple_oneRoot (extGraphCommUnital_root_edge G r hdet)
    have hG₃_comm : G₃.IsLocallyCommutativeVertex r := by
      rw [isLocallyCommutativeVertex_iff]
      intro t x y _ _ hxy
      rw [stepWord_of_mul] at hxy ⊢
      obtain ⟨u, hru, huy⟩ := hxy
      rw [stepWord_of] at huy
      have hux : u = x := (extGraphCommUnital_root_edge G r hdet x u).mp hru
      rw [hux] at huy
      exact ⟨y, (extGraphCommUnital_root_edge G r hdet y y).mpr rfl,
        (G₃.stepWord_of y x t).mpr (extGraphCommUnital_edge_symm G r hdet hos hloop hcomm huy)⟩
    have hG₃_loop := isLoopPropagating_of_locallyCommutative_oneRoot hG₃_det hG₃_root hG₃_comm
    let hr_prop := isOnePropagatingVertex_of_sourceComplete_outSimple hG₃_sc hG₃_os
    let inst : CommMagma V :=
      { edgeMul G₃ r hG₃_det hG₃_root hr_prop with
        mul_comm := edgeProduct_comm G₃ r hG₃_det hG₃_root hr_prop hG₃_comm }
    exact ⟨inst, G.successors r, successorEmb G r hdet, r,
      edgeProduct_isIdentity G₃ r hG₃_det hG₃_root hr_prop hG₃_loop,
      eq_generalizedCayleyGraph_of_completion G r hdet hsc hos G₃ hG₃_det hG₃_root hr_prop
        (extGraphCommUnital_root_edge G r hdet) (fun _ _ _ hq ↦ extGraphCommUnital_succ_edge G hq)⟩

end GeneralizedCayleyCharacterizations

end Papers.arxiv_1903_06521
