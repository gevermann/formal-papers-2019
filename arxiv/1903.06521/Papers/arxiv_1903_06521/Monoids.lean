module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_1903_06521.Defs
public import Papers.arxiv_1903_06521.ElementaryCycles
import Papers.arxiv_1903_06521.Magmas
import Papers.arxiv_1903_06521.MonoidProduct
import Papers.arxiv_1903_06521.SemigroupExamples

/-!
# Graph-Theoretic Characterizations of Cayley Graphs of Monoids

This module formalizes the commutativity and characterization theorems for Cayley graphs of
monoids from Section 5 (*Cayley graphs of monoids*) of Didier Caucal,
*On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`), under standard Lean
axioms:

1. **Commutativity characterizations (`Fact CommutativeSemigroup`, `Fact CayleyCommut`)**:
   - `generalizedCayleyGraph_commMonoid_isCommutative`,
     `cayleyGraph_commMonoid_isCommutative`,
   - `cayleyGraph_monoid_isCommutative_iff`, `cayleyGraph_monoid_isCommutative_iff'`.
2. **General and right-cancellative monoid characterizations (`Theorem Monoid`,
   `Theorem RightMonoid`)**:
   - `monoid_cayley_iff`, `commMonoid_cayley_iff`,
   - `rightCancelMonoid_cayley_iff`, `rightCancelCommMonoid_cayley_iff`.
3. **Left-cancellative and cancellative monoid characterizations (`Theorem MonoidBis`,
   `Theorem MonoidCommutative`)**:
   - `leftCancelMonoid_cayley_iff`,
     `leftCancelMonoid_cayley_iff_forwardVertexTransitive`,
   - `cancelMonoid_cayley_iff`, `cancelMonoid_cayley_iff_forwardVertexTransitive`,
   - `leftCancelCommMonoid_cayley_tfae`, `cancelCommMonoid_cayley_tfae`.

## Main declarations

- `generalizedCayleyGraph_commMonoid_isCommutative`, `cayleyGraph_commMonoid_isCommutative`
- `cayleyGraph_monoid_isCommutative_iff`, `cayleyGraph_monoid_isCommutative_iff'`
- `monoid_cayley_iff`, `commMonoid_cayley_iff`
- `rightCancelMonoid_cayley_iff`, `rightCancelCommMonoid_cayley_iff`
- `leftCancelMonoid_cayley_iff`, `leftCancelMonoid_cayley_iff_forwardVertexTransitive`
- `cancelMonoid_cayley_iff`, `cancelMonoid_cayley_iff_forwardVertexTransitive`
- `leftCancelCommMonoid_cayley_tfae`, `cancelCommMonoid_cayley_tfae`

## Source correspondence

- Section 5 (`cayleyter.tex`, lines 1373–1386):
  `generalizedCayleyGraph_commMonoid_isCommutative`, `cayleyGraph_commMonoid_isCommutative`
  (monoid specialization of `Fact \ref{CommutativeSemigroup}`).
- Section 5 (`cayleyter.tex`, lines 1422–1440):
  `cayleyGraph_monoid_isCommutative_iff`, `cayleyGraph_monoid_isCommutative_iff'`
  (`Fact \ref{CayleyCommut}`).
- Section 5 (`cayleyter.tex`, lines 1502–1512): `monoid_cayley_iff`, `commMonoid_cayley_iff`
  (`Theorem \ref{Monoid}`).
- Section 5 (`cayleyter.tex`, lines 1558–1570): `rightCancelMonoid_cayley_iff`,
  `rightCancelCommMonoid_cayley_iff` (`Theorem \ref{RightMonoid}`).
- Section 5 (`cayleyter.tex`, lines 1589–1603): `leftCancelMonoid_cayley_iff`,
  `leftCancelMonoid_cayley_iff_forwardVertexTransitive`, `cancelMonoid_cayley_iff`,
  `cancelMonoid_cayley_iff_forwardVertexTransitive` (`Theorem \ref{MonoidBis}`).
- Section 5 (`cayleyter.tex`, lines 1607–1620): `leftCancelCommMonoid_cayley_tfae`,
  `cancelCommMonoid_cayley_tfae` (`Theorem \ref{MonoidCommutative}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

universe u v

/-! ### Commutativity of Cayley graphs of monoids -/

section MonoidCommutativity

private theorem commCongr_mul_congr {A : Type v} (x y : FreeMonoid A) {w₁ w₂ : FreeMonoid A}
    (h : CommCongr w₁ w₂) : CommCongr (x * w₁ * y) (x * w₂ * y) := by
  rw [commCongr_iff] at h ⊢
  induction h with
  | rel _ _ hstep =>
    obtain ⟨p, q, a, b, rfl, rfl⟩ := (commStep_iff _ _).mp hstep
    exact Relation.EqvGen.rel _ _ ((commStep_iff _ _).mpr
      ⟨x * p, q * y, a, b, by simp [mul_assoc], by simp [mul_assoc]⟩)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem commCongr_of_mul_comm {A : Type v} (a : A) (v : FreeMonoid A) :
    CommCongr (FreeMonoid.of a * v) (v * FreeMonoid.of a) := by
  induction v using FreeMonoid.inductionOn' with
  | one => rw [mul_one, one_mul, commCongr_iff]; exact Relation.EqvGen.refl _
  | of_mul b v ih =>
    have h₁ : CommCongr (FreeMonoid.of a * (FreeMonoid.of b * v))
        (FreeMonoid.of b * (FreeMonoid.of a * v)) :=
      (commCongr_iff _ _).mpr <| Relation.EqvGen.rel _ _ <|
        (commStep_iff _ _).mpr ⟨1, v, a, b, by simp [mul_assoc], by simp [mul_assoc]⟩
    have h₂ : CommCongr (FreeMonoid.of b * (FreeMonoid.of a * v))
        (FreeMonoid.of b * (v * FreeMonoid.of a)) := by
      simpa [mul_assoc] using commCongr_mul_congr (FreeMonoid.of b) 1 ih
    rw [commCongr_iff] at h₁ h₂ ⊢
    exact Relation.EqvGen.trans _ _ _ h₁ (by simpa [mul_assoc] using h₂)

private theorem commCongr_mul_comm {A : Type v} (u v : FreeMonoid A) :
    CommCongr (u * v) (v * u) := by
  induction u using FreeMonoid.inductionOn' with
  | one => rw [one_mul, mul_one, commCongr_iff]; exact Relation.EqvGen.refl _
  | of_mul a u ih =>
    have h₁ : CommCongr (FreeMonoid.of a * (u * v)) (FreeMonoid.of a * (v * u)) := by
      simpa [mul_assoc] using commCongr_mul_congr (FreeMonoid.of a) 1 ih
    have h₂ : CommCongr ((FreeMonoid.of a * v) * u) ((v * FreeMonoid.of a) * u) := by
      simpa [mul_assoc] using commCongr_mul_congr 1 u (commCongr_of_mul_comm a v)
    rw [commCongr_iff] at h₁ h₂ ⊢
    simpa [mul_assoc] using Relation.EqvGen.trans _ _ _ h₁ h₂

private theorem cayleyGraph_eq (M : Type u) [Mul M] (Q : Set M) :
    cayleyGraph M Q = generalizedCayleyGraph M Q ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext p q t; simp

/-- Every generalized Cayley graph of a commutative monoid is commutative. -/
theorem generalizedCayleyGraph_commMonoid_isCommutative (M : Type u) [CommMonoid M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsCommutative :=
  generalizedCayleyGraph_commSemigroup_isCommutative M Q emb

/-- Every unencoded generalized Cayley graph of a commutative monoid is commutative. -/
theorem cayleyGraph_commMonoid_isCommutative (M : Type u) [CommMonoid M] (Q : Set M) :
    (cayleyGraph M Q).IsCommutative := by
  rw [cayleyGraph_eq]
  exact generalizedCayleyGraph_commMonoid_isCommutative M Q ⟨Subtype.val, Subtype.val_injective⟩

/-- A generalized Cayley graph of a monoid `M` (generated by `Q`) is commutative if and only if
`M` is commutative. -/
theorem cayleyGraph_monoid_isCommutative_iff {M : Type u} [Monoid M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) (hgen : Submonoid.closure Q = ⊤) :
    (generalizedCayleyGraph M Q emb).IsCommutative ↔ ∀ s t : M, s * t = t * s := by
  constructor
  · intro hcomm s t
    have hroot := (submonoid_closure_eq_top_iff_isRoot M Q emb).mp hgen
    obtain ⟨u, hu⟩ := (generalizedCayleyGraph M Q emb).exists_stepWord_of_reachable
      ((isRoot_iff _ _).mp hroot s)
    obtain ⟨v, hv⟩ := (generalizedCayleyGraph M Q emb).exists_stepWord_of_reachable
      ((isRoot_iff _ _).mp hroot t)
    obtain ⟨g₁, hg₁, hs⟩ := generalizedCayleyGraph_exists_mul_of_stepWord Q emb hu
    obtain ⟨g₂, hg₂, ht⟩ := generalizedCayleyGraph_exists_mul_of_stepWord Q emb hv
    rw [one_mul] at hs ht
    subst hs ht
    have huv : (generalizedCayleyGraph M Q emb).StepWord (1 : M) (u * v) (s * t) :=
      (stepWord_mul _ _ _ _ _).mpr ⟨s, hu, hg₂ s⟩
    have hvu : (generalizedCayleyGraph M Q emb).StepWord (1 : M) (v * u) (t * s) :=
      (stepWord_mul _ _ _ _ _).mpr ⟨t, hv, hg₁ t⟩
    have huv' := (isCommutativeVertex_iff _ _).mp ((isCommutative_iff _).mp hcomm 1)
      huv (commCongr_mul_comm u v)
    exact (generalizedCayleyGraph_isDeterministic M Q emb).stepWord_unique huv' hvu
  · intro hmul
    let inst : CommMonoid M := { ‹Monoid M› with mul_comm := hmul }
    exact @generalizedCayleyGraph_commMonoid_isCommutative M inst Q A emb

/-- A Cayley graph `cayleyGraph M Q` of a monoid `M` (generated by `Q`) is commutative if and
only if `M` is commutative. -/
theorem cayleyGraph_monoid_isCommutative_iff' {M : Type u} [Monoid M] (Q : Set M)
    (hgen : Submonoid.closure Q = ⊤) :
    (cayleyGraph M Q).IsCommutative ↔ ∀ s t : M, s * t = t * s := by
  rw [cayleyGraph_eq]
  exact cayleyGraph_monoid_isCommutative_iff Q ⟨Subtype.val, Subtype.val_injective⟩ hgen

end MonoidCommutativity

/-! ### Characterizations of Cayley graphs of monoids -/

section MonoidCharacterizations

private theorem isOnePropagating_of_isPropagating {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (h : G.IsPropagating) : G.IsOnePropagating :=
  (G.isOnePropagating_iff).mpr fun s ↦
    isOnePropagatingVertex_of_isPropagatingVertex ((G.isPropagating_iff.mp h) s)

/-- Graph-theoretic characterization of Cayley graphs of monoids: `G` is a Cayley graph of a
monoid if and only if `G` is deterministic and source-complete with a propagating, out-simple
root. -/
theorem monoid_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    G.IsCayleyGraphOfMonoid ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧
        ∃ r : V, G.IsPropagatingVertex r ∧ G.IsOutSimpleVertex r ∧ G.IsRoot r := by
  rw [isCayleyGraphOfMonoid_iff]
  constructor
  · rintro ⟨inst, Q, emb, hgen, rfl⟩
    let _ := inst
    have h1 := generalizedCayleyGraph_one_isPropagating_outSimple V Q emb
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isSourceComplete V Q emb,
      1, h1.1, h1.2, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen⟩
  · rintro ⟨hdet, hsc, r, hprop, hos, hroot⟩
    have hsc_r : G.IsSourceCompleteVertex r := (G.isSourceComplete_iff.mp hsc) r
    obtain ⟨emb, _, _, hG⟩ := eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop hsc_r hos
    exact ⟨pathMonoid G r hdet hroot hprop, G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop hsc_r, hG⟩

/-- Graph-theoretic characterization of Cayley graphs of commutative monoids: `G` is a Cayley
graph of a commutative monoid if and only if `G` is deterministic and source-complete with a
propagating, out-simple, locally commutative root. -/
theorem commMonoid_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (_ : CommMonoid V) (Q : Set V) (emb : Q ↪ A),
      Submonoid.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb) ↔
      G.IsDeterministic ∧ G.IsSourceComplete ∧
        ∃ r : V, G.IsPropagatingVertex r ∧ G.IsOutSimpleVertex r ∧ G.IsRoot r ∧
          G.IsLocallyCommutativeVertex r := by
  constructor
  · rintro ⟨inst, Q, emb, hgen, rfl⟩
    let _ := inst
    have h1 := generalizedCayleyGraph_one_isPropagating_outSimple V Q emb
    have hloc := (isCommutative_iff_locallyCommutative _).mp
      (generalizedCayleyGraph_commMonoid_isCommutative V Q emb) 1
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isSourceComplete V Q emb,
      1, h1.1, h1.2, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen, hloc⟩
  · rintro ⟨hdet, hsc, r, hprop, hos, hroot, hloc⟩
    have hsc_r : G.IsSourceCompleteVertex r := (G.isSourceComplete_iff.mp hsc) r
    have hcomm : G.IsCommutative :=
      isCommutative_of_propagating_locallyCommutative hdet hsc_r hprop hloc
    have hcomm_r : G.IsCommutativeVertex r := (G.isCommutative_iff.mp hcomm) r
    obtain ⟨emb, _, _, hG⟩ := eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop hsc_r hos
    exact ⟨pathCommMonoid G r hdet hroot hprop hcomm_r, G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop hsc_r, hG⟩

/-- Graph-theoretic characterization of Cayley graphs of right-cancellative monoids: `G` is a
Cayley graph of a right-cancellative monoid if and only if `G` is deterministic, co-deterministic,
and source-complete with a propagating, out-simple root. -/
theorem rightCancelMonoid_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (inst : Monoid V) (_ : @IsRightCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
      @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      G.IsDeterministic ∧ G.IsCoDeterministic ∧ G.IsSourceComplete ∧
        ∃ r : V, G.IsPropagatingVertex r ∧ G.IsOutSimpleVertex r ∧ G.IsRoot r := by
  constructor
  · rintro ⟨inst, hrc, Q, emb, hgen, rfl⟩
    let _ := inst
    let _ := hrc
    have h1 := generalizedCayleyGraph_one_isPropagating_outSimple V Q emb
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isCoDeterministic V Q emb,
      generalizedCayleyGraph_isSourceComplete V Q emb,
      1, h1.1, h1.2, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen⟩
  · rintro ⟨hdet, hcodet, hsc, r, hprop, hos, hroot⟩
    have hsc_r : G.IsSourceCompleteVertex r := (G.isSourceComplete_iff.mp hsc) r
    obtain ⟨emb, _, _, hG⟩ := eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop hsc_r hos
    exact ⟨pathMonoid G r hdet hroot hprop,
      pathProduct_isRightCancelMul G r hdet hroot hprop hcodet,
      G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop hsc_r, hG⟩

/-- Graph-theoretic characterization of Cayley graphs of right-cancellative commutative
monoids. -/
theorem rightCancelCommMonoid_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (inst : CommMonoid V) (_ : @IsRightCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
      @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      G.IsDeterministic ∧ G.IsCoDeterministic ∧ G.IsSourceComplete ∧
        ∃ r : V, G.IsPropagatingVertex r ∧ G.IsOutSimpleVertex r ∧ G.IsRoot r ∧
          G.IsLocallyCommutativeVertex r := by
  constructor
  · rintro ⟨inst, hrc, Q, emb, hgen, rfl⟩
    let _ := inst
    let _ := hrc
    have h1 := generalizedCayleyGraph_one_isPropagating_outSimple V Q emb
    have hloc := (isCommutative_iff_locallyCommutative _).mp
      (generalizedCayleyGraph_commMonoid_isCommutative V Q emb) 1
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isCoDeterministic V Q emb,
      generalizedCayleyGraph_isSourceComplete V Q emb,
      1, h1.1, h1.2, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen, hloc⟩
  · rintro ⟨hdet, hcodet, hsc, r, hprop, hos, hroot, hloc⟩
    have hsc_r : G.IsSourceCompleteVertex r := (G.isSourceComplete_iff.mp hsc) r
    have hcomm : G.IsCommutative :=
      isCommutative_of_propagating_locallyCommutative hdet hsc_r hprop hloc
    have hcomm_r : G.IsCommutativeVertex r := (G.isCommutative_iff.mp hcomm) r
    obtain ⟨emb, _, _, hG⟩ := eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop hsc_r hos
    exact ⟨pathCommMonoid G r hdet hroot hprop hcomm_r,
      pathProduct_isRightCancelMul G r hdet hroot hprop hcodet,
      G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop hsc_r, hG⟩

/-- Graph-theoretic characterization of Cayley graphs of left-cancellative monoids: `G` is a
Cayley graph of a left-cancellative monoid if and only if `G` is rooted, deterministic, simple,
and propagating. -/
theorem leftCancelMonoid_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (inst : Monoid V) (_ : @IsLeftCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
      @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      (∃ r : V, G.IsRoot r) ∧ G.IsDeterministic ∧ G.IsSimple ∧ G.IsPropagating := by
  constructor
  · rintro ⟨inst, hlc, Q, emb, hgen, rfl⟩
    let _ := inst
    let _ := hlc
    exact ⟨⟨1, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen⟩,
      generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isSimple V Q emb,
      generalizedCayleyGraph_isPropagating_of_isLeftCancelMul V Q emb⟩
  · rintro ⟨⟨r, hroot⟩, hdet, hsimp, hprop⟩
    have hsc : G.IsSourceComplete :=
      isSourceComplete_of_isOnePropagating (isOnePropagating_of_isPropagating hprop)
    have hsc_r : G.IsSourceCompleteVertex r := (G.isSourceComplete_iff.mp hsc) r
    have hprop_r : G.IsPropagatingVertex r := (G.isPropagating_iff.mp hprop) r
    have hos : G.IsOutSimpleVertex r := (G.isSimple_iff.mp hsimp) r
    obtain ⟨emb, _, _, hG⟩ :=
      eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop_r hsc_r hos
    exact ⟨pathMonoid G r hdet hroot hprop_r,
      pathProduct_isLeftCancelMul G r hdet hroot hprop_r hprop,
      G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop_r hsc_r, hG⟩

/-- Forward-vertex-transitive variant of the left-cancellative monoid Cayley graph
characterization. -/
theorem leftCancelMonoid_cayley_iff_forwardVertexTransitive {V : Type u} {A : Type v}
    (G : LabeledGraph V A) :
    (∃ (inst : Monoid V) (_ : @IsLeftCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
      @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      (∃ r : V, G.IsRoot r) ∧ G.IsDeterministic ∧ G.IsSimple ∧ G.IsForwardVertexTransitive :=
  (leftCancelMonoid_cayley_iff G).trans
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, (isPropagating_iff_isForwardVertexTransitive h2).mp h4⟩,
     fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, (isPropagating_iff_isForwardVertexTransitive h2).mpr h4⟩⟩

/-- Graph-theoretic characterization of Cayley graphs of cancellative monoids: `G` is a Cayley
graph of a cancellative monoid if and only if `G` is rooted, deterministic, co-deterministic,
simple, and propagating. -/
theorem cancelMonoid_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (inst : Monoid V) (_ : @IsCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
      @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      (∃ r : V, G.IsRoot r) ∧ G.IsDeterministic ∧ G.IsCoDeterministic ∧ G.IsSimple ∧
        G.IsPropagating := by
  constructor
  · rintro ⟨inst, hcancel, Q, emb, hgen, rfl⟩
    let _ := inst
    let _ := hcancel
    exact ⟨⟨1, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen⟩,
      generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isCoDeterministic V Q emb,
      generalizedCayleyGraph_isSimple V Q emb,
      generalizedCayleyGraph_isPropagating_of_isLeftCancelMul V Q emb⟩
  · rintro ⟨⟨r, hroot⟩, hdet, hcodet, hsimp, hprop⟩
    have hsc : G.IsSourceComplete :=
      isSourceComplete_of_isOnePropagating (isOnePropagating_of_isPropagating hprop)
    have hsc_r : G.IsSourceCompleteVertex r := (G.isSourceComplete_iff.mp hsc) r
    have hprop_r : G.IsPropagatingVertex r := (G.isPropagating_iff.mp hprop) r
    have hos : G.IsOutSimpleVertex r := (G.isSimple_iff.mp hsimp) r
    obtain ⟨emb, _, _, hG⟩ :=
      eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop_r hsc_r hos
    let _ : Mul V := (pathMonoid G r hdet hroot hprop_r).toMul
    have _ : IsLeftCancelMul V := pathProduct_isLeftCancelMul G r hdet hroot hprop_r hprop
    have _ : IsRightCancelMul V := pathProduct_isRightCancelMul G r hdet hroot hprop_r hcodet
    exact ⟨pathMonoid G r hdet hroot hprop_r, {},
      G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop_r hsc_r, hG⟩

/-- Forward-vertex-transitive variant of the cancellative monoid Cayley graph
characterization. -/
theorem cancelMonoid_cayley_iff_forwardVertexTransitive {V : Type u} {A : Type v}
    (G : LabeledGraph V A) :
    (∃ (inst : Monoid V) (_ : @IsCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
      @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      (∃ r : V, G.IsRoot r) ∧ G.IsDeterministic ∧ G.IsCoDeterministic ∧ G.IsSimple ∧
        G.IsForwardVertexTransitive :=
  (cancelMonoid_cayley_iff G).trans
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨h1, h2, h3, h4, (isPropagating_iff_isForwardVertexTransitive h2).mp h5⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨h1, h2, h3, h4, (isPropagating_iff_isForwardVertexTransitive h2).mpr h5⟩⟩

private theorem tfae_of_cycle {a b c : Prop} (hab : a → b) (hbc : b → c) (hca : c → a) :
    List.TFAE [a, b, c] := by
  refine List.tfae_of_forall (b := a) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ hca (hbc h), hab⟩
  · exact ⟨hca, fun h ↦ hbc (hab h)⟩

/-- Equivalent characterizations of Cayley graphs of left-cancellative commutative monoids. -/
theorem leftCancelCommMonoid_cayley_tfae {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    List.TFAE
      [ ∃ (inst : CommMonoid V) (_ : @IsLeftCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
          @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
            G = @generalizedCayleyGraph V inst.toMul Q A emb,
        G.IsDeterministic ∧ G.IsPropagating ∧
          ∃ r : V, G.IsLocallyCommutativeVertex r ∧ G.IsOutSimpleVertex r ∧ G.IsRoot r,
        (∃ r : V, G.IsRoot r) ∧ G.IsDeterministic ∧ G.IsSimple ∧ G.IsForwardVertexTransitive ∧
          G.IsCommutative ] := by
  refine tfae_of_cycle ?_ ?_ ?_
  · rintro ⟨inst, hlc, Q, emb, hgen, rfl⟩
    let _ := inst
    let _ := hlc
    have h1 := generalizedCayleyGraph_one_isPropagating_outSimple V Q emb
    have hloc := (isCommutative_iff_locallyCommutative _).mp
      (generalizedCayleyGraph_commMonoid_isCommutative V Q emb) 1
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isPropagating_of_isLeftCancelMul V Q emb,
      1, hloc, h1.2, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen⟩
  · rintro ⟨hdet, hprop, r, hloc, hos, hroot⟩
    have h1prop := isOnePropagating_of_isPropagating hprop
    have hsc := isSourceComplete_of_isOnePropagating h1prop
    have hsc_r := (G.isSourceComplete_iff.mp hsc) r
    have hprop_r := (G.isPropagating_iff.mp hprop) r
    exact ⟨⟨r, hroot⟩, hdet,
      isSimple_of_isOnePropagating_outSimple h1prop hos,
      (isPropagating_iff_isForwardVertexTransitive hdet).mp hprop,
      isCommutative_of_propagating_locallyCommutative hdet hsc_r hprop_r hloc⟩
  · rintro ⟨⟨r, hroot⟩, hdet, hsimp, hfvt, hcomm⟩
    have hprop := (isPropagating_iff_isForwardVertexTransitive hdet).mpr hfvt
    have hsc := isSourceComplete_of_isOnePropagating (isOnePropagating_of_isPropagating hprop)
    have hsc_r := (G.isSourceComplete_iff.mp hsc) r
    have hprop_r := (G.isPropagating_iff.mp hprop) r
    have hos := (G.isSimple_iff.mp hsimp) r
    have hcomm_r := (G.isCommutative_iff.mp hcomm) r
    obtain ⟨emb, _, _, hG⟩ :=
      eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop_r hsc_r hos
    exact ⟨pathCommMonoid G r hdet hroot hprop_r hcomm_r,
      pathProduct_isLeftCancelMul G r hdet hroot hprop_r hprop,
      G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop_r hsc_r, hG⟩

/-- Equivalent characterizations of Cayley graphs of cancellative commutative monoids. -/
theorem cancelCommMonoid_cayley_tfae {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    List.TFAE
      [ ∃ (inst : CommMonoid V) (_ : @IsCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
          @Submonoid.closure V inst.toMulOneClass Q = ⊤ ∧
            G = @generalizedCayleyGraph V inst.toMul Q A emb,
        G.IsDeterministic ∧ G.IsCoDeterministic ∧ G.IsPropagating ∧
          ∃ r : V, G.IsLocallyCommutativeVertex r ∧ G.IsOutSimpleVertex r ∧ G.IsRoot r,
        (∃ r : V, G.IsRoot r) ∧ G.IsDeterministic ∧ G.IsCoDeterministic ∧ G.IsSimple ∧
          G.IsForwardVertexTransitive ∧ G.IsCommutative ] := by
  refine tfae_of_cycle ?_ ?_ ?_
  · rintro ⟨inst, hcancel, Q, emb, hgen, rfl⟩
    let _ := inst
    let _ := hcancel
    have h1 := generalizedCayleyGraph_one_isPropagating_outSimple V Q emb
    have hloc := (isCommutative_iff_locallyCommutative _).mp
      (generalizedCayleyGraph_commMonoid_isCommutative V Q emb) 1
    exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
      generalizedCayleyGraph_isCoDeterministic V Q emb,
      generalizedCayleyGraph_isPropagating_of_isLeftCancelMul V Q emb,
      1, hloc, h1.2, (submonoid_closure_eq_top_iff_isRoot V Q emb).mp hgen⟩
  · rintro ⟨hdet, hcodet, hprop, r, hloc, hos, hroot⟩
    have h1prop := isOnePropagating_of_isPropagating hprop
    have hsc := isSourceComplete_of_isOnePropagating h1prop
    have hsc_r := (G.isSourceComplete_iff.mp hsc) r
    have hprop_r := (G.isPropagating_iff.mp hprop) r
    exact ⟨⟨r, hroot⟩, hdet, hcodet,
      isSimple_of_isOnePropagating_outSimple h1prop hos,
      (isPropagating_iff_isForwardVertexTransitive hdet).mp hprop,
      isCommutative_of_propagating_locallyCommutative hdet hsc_r hprop_r hloc⟩
  · rintro ⟨⟨r, hroot⟩, hdet, hcodet, hsimp, hfvt, hcomm⟩
    have hprop := (isPropagating_iff_isForwardVertexTransitive hdet).mpr hfvt
    have hsc := isSourceComplete_of_isOnePropagating (isOnePropagating_of_isPropagating hprop)
    have hsc_r := (G.isSourceComplete_iff.mp hsc) r
    have hprop_r := (G.isPropagating_iff.mp hprop) r
    have hos := (G.isSimple_iff.mp hsimp) r
    have hcomm_r := (G.isCommutative_iff.mp hcomm) r
    obtain ⟨emb, _, _, hG⟩ :=
      eq_generalizedCayleyGraph_pathMonoid G r hdet hroot hprop_r hsc_r hos
    let _ : Mul V := (pathMonoid G r hdet hroot hprop_r).toMul
    have _ : IsLeftCancelMul V := pathProduct_isLeftCancelMul G r hdet hroot hprop_r hprop
    have _ : IsRightCancelMul V := pathProduct_isRightCancelMul G r hdet hroot hprop_r hcodet
    exact ⟨pathCommMonoid G r hdet hroot hprop_r hcomm_r, {},
      G.successors r, emb,
      pathMonoid_closure_successors G r hdet hroot hprop_r hsc_r, hG⟩

end MonoidCharacterizations

end Papers.arxiv_1903_06521
