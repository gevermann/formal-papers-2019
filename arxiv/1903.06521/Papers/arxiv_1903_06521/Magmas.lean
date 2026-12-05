module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.Defs

/-!
# Generalized Cayley Graphs of Magmas and the Edge-Operation

This module formalizes the basic Cayley graph facts for magmas and the edge-product construction
`\times_r` from Section 4 (*Generalized Cayley graphs of magmas*) of Didier Caucal,
*On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`), under standard Lean
axioms:

1. **Structural facts for generalized and full Cayley graphs of magmas**: determinism,
   source-completeness, simplicity under left cancellation, co-determinism under right
   cancellation, out-simple `1`-roots from left identities, loop-propagation from two-sided
   identities, local commutativity from commutative magmas, target-completeness from left
   invertibility, and `1`-coroots from right invertibility.
2. **The edge-product magma `(V, ×_r)`**: well-definedness from an `1`-propagating `1`-root `r`
   of a deterministic graph `G`, left identity, two-sided identity under loop-propagation,
   commutativity under local commutativity, left/right cancellation, left/right invertibility,
   and representation of label restrictions `G^{|B}` as generalized Cayley graphs.

## Main declarations

- `generalizedCayleyGraph_isDeterministic_isSourceComplete`
- `generalizedCayleyGraph_isSimple`, `generalizedCayleyGraph_isCoDeterministic`
- `leftIdentity_isOutSimple_oneRoot`, `identity_isLoopPropagating`,
  `leftIdentity_isLocallyCommutative`
- `leftInvertible_isTargetComplete`, `rightInvertible_isOneCoroot`
- `edgeProduct`, `edgeProduct_spec`, `edgeMul`, `edgeProduct_isLeftIdentity`,
  `edgeProduct_isIdentity`, `edgeProduct_comm`, `edgeProduct_isLeftCancelMul`,
  `edgeProduct_isRightCancelMul`, `edgeProduct_isLeftInvertible`,
  `edgeProduct_isRightInvertible`, `restrictLabels_eq_generalizedCayleyGraph`

## Source correspondence

- Section 4 (`cayleyter.tex`, lines 859–861):
  `generalizedCayleyGraph_isDeterministic_isSourceComplete` (`Fact \ref{Magma}`).
- Section 4 (`cayleyter.tex`, lines 868–872): `generalizedCayleyGraph_isSimple`,
  `generalizedCayleyGraph_isCoDeterministic` (`Fact \ref{CancelMagma}`).
- Section 4 (`cayleyter.tex`, lines 876–878): `leftIdentity_isOutSimple_oneRoot`
  (`Fact \ref{1Root}`).
- Section 4 (`cayleyter.tex`, lines 882–893): `identity_isLoopPropagating`
  (`Fact \ref{LoopPropagating}`).
- Section 4 (`cayleyter.tex`, lines 898–901): `leftIdentity_isLocallyCommutative`
  (`Fact \ref{CommutativeMagma}`).
- Section 4 (`cayleyter.tex`, lines 909–918): `leftInvertible_isTargetComplete`,
  `rightInvertible_isOneCoroot` (`Fact \ref{InvertibleMagma}`).
- Section 4 (`cayleyter.tex`, lines 923–1044): `edgeProduct`, `edgeProduct_spec`,
  `edgeProduct_isLeftIdentity`, `edgeProduct_isIdentity`, `edgeProduct_comm`,
  `edgeProduct_isLeftCancelMul`, `edgeProduct_isRightCancelMul`,
  `edgeProduct_isLeftInvertible`, `edgeProduct_isRightInvertible`,
  `restrictLabels_eq_generalizedCayleyGraph` (`Lemma \ref{EdgeProduct}`).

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

private theorem isOneRoot_iff_edge {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V) :
    G.IsOneRoot r ↔ ∀ s : V, ∃ a : A, G.Edge r a s := by
  simp only [isOneRoot_iff, unlabeledAdj_iff]

private theorem fullCayleyGraph_eq_univ (M : Type u) [Mul M] :
    fullCayleyGraph M =
      generalizedCayleyGraph M Set.univ ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext p a t
  simp

/-! ### Basic properties of generalized Cayley graphs of magmas -/

section BasicFacts

/-- Every generalized Cayley graph of a magma is deterministic. -/
theorem generalizedCayleyGraph_isDeterministic (M : Type u) [Mul M] (Q : Set M) {A : Type v}
    (emb : Q ↪ A) : (generalizedCayleyGraph M Q emb).IsDeterministic := by
  rw [isDeterministic_iff]; intro r s t a h₁ h₂
  rw [generalizedCayleyGraph_edge] at h₁ h₂
  obtain ⟨q₁, hq₁, rfl⟩ := h₁; obtain ⟨q₂, hq₂, rfl⟩ := h₂
  rw [emb.injective (hq₁.trans hq₂.symm)]

/-- Every generalized Cayley graph of a magma is source-complete. -/
theorem generalizedCayleyGraph_isSourceComplete (M : Type u) [Mul M] (Q : Set M) {A : Type v}
    (emb : Q ↪ A) : (generalizedCayleyGraph M Q emb).IsSourceComplete := by
  rw [isSourceComplete_iff]; intro r; rw [isSourceCompleteVertex_iff]; intro a ha
  obtain ⟨p, t, hpt⟩ := ((generalizedCayleyGraph M Q emb).mem_labels_iff a).mp ha
  obtain ⟨q, rfl, _⟩ := (generalizedCayleyGraph_edge M Q emb p a t).mp hpt
  exact ⟨r * q.1, (generalizedCayleyGraph_edge M Q emb r (emb q) (r * q.1)).mpr ⟨q, rfl, rfl⟩⟩

/-- Any generalized Cayley graph of a magma is deterministic and source-complete. -/
theorem generalizedCayleyGraph_isDeterministic_isSourceComplete (M : Type u) [Mul M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsDeterministic ∧
      (generalizedCayleyGraph M Q emb).IsSourceComplete :=
  ⟨generalizedCayleyGraph_isDeterministic M Q emb,
    generalizedCayleyGraph_isSourceComplete M Q emb⟩

/-- Any generalized Cayley graph of a left-cancellative magma is simple. -/
theorem generalizedCayleyGraph_isSimple (M : Type u) [Mul M] [IsLeftCancelMul M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) : (generalizedCayleyGraph M Q emb).IsSimple := by
  rw [isSimple_iff]; intro s; rw [isOutSimpleVertex_iff]; intro a b t h₁ h₂
  rw [generalizedCayleyGraph_edge] at h₁ h₂
  obtain ⟨q₁, rfl, h₁⟩ := h₁; obtain ⟨q₂, rfl, h₂⟩ := h₂
  rw [Subtype.ext (mul_left_cancel (h₁.trans h₂.symm))]

/-- Any generalized Cayley graph of a right-cancellative magma is co-deterministic. -/
theorem generalizedCayleyGraph_isCoDeterministic (M : Type u) [Mul M] [IsRightCancelMul M]
    (Q : Set M) {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsCoDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff]; intro r s t a h₁ h₂
  rw [reverse_edge, generalizedCayleyGraph_edge] at h₁ h₂
  obtain ⟨q₁, hq₁, hs⟩ := h₁; obtain ⟨q₂, hq₂, ht⟩ := h₂
  cases emb.injective (hq₁.trans hq₂.symm)
  exact mul_right_cancel (hs.trans ht.symm)

/-- Any left identity of a magma is an out-simple vertex of every generalized Cayley graph of the
magma. -/
theorem generalizedCayleyGraph_leftIdentity_isOutSimple {M : Type u} [Mul M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) {e : M} (he : IsLeftIdentity e) :
    (generalizedCayleyGraph M Q emb).IsOutSimpleVertex e := by
  rw [isOutSimpleVertex_iff]; rw [isLeftIdentity_iff] at he; intro a b t h₁ h₂
  rw [generalizedCayleyGraph_edge] at h₁ h₂
  obtain ⟨q₁, rfl, h₁⟩ := h₁; obtain ⟨q₂, rfl, h₂⟩ := h₂
  rw [Subtype.ext ((he q₁.1).symm.trans (h₁.trans (h₂.symm.trans (he q₂.1))))]

/-- Any left identity of a magma is a `1`-root of `\mathcal{C}\llbracket M \rrbracket`. -/
theorem generalizedCayleyGraph_univ_leftIdentity_isOneRoot {M : Type u} [Mul M] {A : Type v}
    (emb : (Set.univ : Set M) ↪ A) {e : M} (he : IsLeftIdentity e) :
    (generalizedCayleyGraph M Set.univ emb).IsOneRoot e := by
  rw [isOneRoot_iff_edge]; rw [isLeftIdentity_iff] at he
  exact fun s ↦ ⟨emb ⟨s, trivial⟩,
    (generalizedCayleyGraph_edge M Set.univ emb e _ s).mpr ⟨⟨s, trivial⟩, rfl, he s⟩⟩

/-- Any left identity of a magma `M` is an out-simple `1`-root of `\mathcal{C}(M)`. -/
theorem leftIdentity_isOutSimple_oneRoot {M : Type u} [Mul M] {e : M} (he : IsLeftIdentity e) :
    (fullCayleyGraph M).IsOutSimpleVertex e ∧ (fullCayleyGraph M).IsOneRoot e := by
  rw [fullCayleyGraph_eq_univ]
  exact ⟨generalizedCayleyGraph_leftIdentity_isOutSimple Set.univ _ he,
    generalizedCayleyGraph_univ_leftIdentity_isOneRoot _ he⟩

/-- The two-sided identity of a unital magma is loop-propagating in every generalized Cayley graph
of the magma. -/
theorem generalizedCayleyGraph_identity_isLoopPropagating {M : Type u} [Mul M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) {e : M} (he : IsIdentity e) :
    (generalizedCayleyGraph M Q emb).IsLoopPropagatingVertex e := by
  rw [isLoopPropagatingVertex_iff]; rw [isIdentity_iff] at he; intro a ha s
  obtain ⟨q, rfl, hloop⟩ := (generalizedCayleyGraph_edge M Q emb e a e).mp ha
  have hqe : q.1 = e := (he.1 q.1).symm.trans hloop
  exact (generalizedCayleyGraph_edge M Q emb s (emb q) s).mpr ⟨q, rfl, by rw [hqe, he.2 s]⟩

/-- The identity of any unital magma `M` is loop-propagating for `\mathcal{C}(M)`. -/
theorem identity_isLoopPropagating {M : Type u} [Mul M] {e : M} (he : IsIdentity e) :
    (fullCayleyGraph M).IsLoopPropagatingVertex e := by
  rw [fullCayleyGraph_eq_univ]
  exact generalizedCayleyGraph_identity_isLoopPropagating Set.univ _ he

/-- Any left identity of a commutative magma is locally commutative in every generalized Cayley
graph of the magma. -/
theorem generalizedCayleyGraph_leftIdentity_isLocallyCommutative {M : Type u} [CommMagma M]
    (Q : Set M) {A : Type v} (emb : Q ↪ A) {e : M} (he : IsLeftIdentity e) :
    (generalizedCayleyGraph M Q emb).IsLocallyCommutativeVertex e := by
  rw [isLocallyCommutativeVertex_iff]; rw [isLeftIdentity_iff] at he
  intro s a b _ _ hab; rw [stepWord_of_mul] at hab ⊢
  obtain ⟨x, hex, hxs⟩ := hab
  obtain ⟨q₁, rfl, rfl⟩ := (generalizedCayleyGraph_edge M Q emb e a x).mp hex
  obtain ⟨q₂, rfl, rfl⟩ :=
    (generalizedCayleyGraph_edge M Q emb _ b s).mp ((stepWord_of _ _ _ _).mp hxs)
  refine ⟨e * q₂.1, (generalizedCayleyGraph_edge M Q emb _ _ _).mpr ⟨q₂, rfl, rfl⟩, ?_⟩
  rw [stepWord_of, generalizedCayleyGraph_edge]
  exact ⟨q₁, rfl, by rw [he q₁.1, he q₂.1, mul_comm]⟩

/-- Any left identity of a commutative magma `M` is locally commutative for `\mathcal{C}(M)`. -/
theorem leftIdentity_isLocallyCommutative {M : Type u} [CommMagma M] {e : M}
    (he : IsLeftIdentity e) : (fullCayleyGraph M).IsLocallyCommutativeVertex e := by
  rw [fullCayleyGraph_eq_univ]
  exact generalizedCayleyGraph_leftIdentity_isLocallyCommutative Set.univ _ he

/-- In any generalized Cayley graph of a magma left-invertible with respect to `e`, the vertex `e`
is target-complete. -/
theorem generalizedCayleyGraph_leftInvertible_isTargetComplete {M : Type u} [Mul M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) {e : M} (he : IsLeftInvertible e) :
    (generalizedCayleyGraph M Q emb).IsTargetCompleteVertex e := by
  rw [isTargetCompleteVertex_iff, isSourceCompleteVertex_iff]; rw [isLeftInvertible_iff] at he
  intro a ha; obtain ⟨s, t, hp⟩ := ((generalizedCayleyGraph M Q emb).reverse.mem_labels_iff a).mp ha
  rw [reverse_edge, generalizedCayleyGraph_edge] at hp
  obtain ⟨p, rfl, _⟩ := hp; obtain ⟨q, hq⟩ := he p.1
  exact ⟨q, (reverse_edge _ e _ q).mpr
    ((generalizedCayleyGraph_edge M Q emb q (emb p) e).mpr ⟨p, rfl, hq⟩)⟩

/-- For any magma `M` left-invertible with respect to `e`, the vertex `e` is target-complete for
`\mathcal{C}(M)`. -/
theorem leftInvertible_isTargetComplete {M : Type u} [Mul M] {e : M} (he : IsLeftInvertible e) :
    (fullCayleyGraph M).IsTargetCompleteVertex e := by
  rw [fullCayleyGraph_eq_univ]
  exact generalizedCayleyGraph_leftInvertible_isTargetComplete Set.univ _ he

/-- In `\mathcal{C}\llbracket M \rrbracket` for a magma right-invertible with respect to `e`, the
vertex `e` is a `1`-coroot. -/
theorem generalizedCayleyGraph_univ_rightInvertible_isOneCoroot {M : Type u} [Mul M] {A : Type v}
    (emb : (Set.univ : Set M) ↪ A) {e : M} (he : IsRightInvertible e) :
    (generalizedCayleyGraph M Set.univ emb).IsOneCoroot e := by
  rw [isOneCoroot_iff, isOneRoot_iff_edge]; rw [isRightInvertible_iff] at he
  intro p; obtain ⟨q, hq⟩ := he p
  exact ⟨emb ⟨q, trivial⟩, (reverse_edge _ e _ p).mpr
    ((generalizedCayleyGraph_edge M Set.univ emb p _ e).mpr ⟨⟨q, trivial⟩, rfl, hq⟩)⟩

/-- For any magma `M` right-invertible with respect to `e`, the vertex `e` is a `1`-coroot for
`\mathcal{C}(M)`. -/
theorem rightInvertible_isOneCoroot {M : Type u} [Mul M] {e : M} (he : IsRightInvertible e) :
    (fullCayleyGraph M).IsOneCoroot e := by
  rw [fullCayleyGraph_eq_univ]
  exact generalizedCayleyGraph_univ_rightInvertible_isOneCoroot _ he

end BasicFacts

/-! ### The edge-operation `×_r` and its algebraic properties -/

section EdgeProduct

private theorem exists_edgeProduct_target {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (s t : V) :
    ∃ x : V, ∀ b : A, G.Edge r b t → G.Edge s b x := by
  obtain ⟨a, ha⟩ := (isOneRoot_iff_edge G r).mp hr_root t
  have ha_lbl := mem_labels_of_edge ha
  have hr_prop' := (G.isOnePropagatingVertex_iff r).mp hr_prop
  have hconf_r : G.HasConfluentWord r (FreeMonoid.of a) (FreeMonoid.of a) :=
    (G.hasConfluentWord_iff r _ _).mpr
      ⟨t, (G.confluentWord_iff r _ _ t).mpr ⟨by simpa using ha, by simpa using ha⟩⟩
  obtain ⟨x, hx⟩ := (G.hasConfluentWord_iff s _ _).mp (hr_prop' ha_lbl ha_lbl hconf_r s)
  rw [confluentWord_iff, stepWord_of] at hx
  refine ⟨x, fun b hb ↦ ?_⟩
  have hconf_ab_r : G.HasConfluentWord r (FreeMonoid.of a) (FreeMonoid.of b) :=
    (G.hasConfluentWord_iff r _ _).mpr
      ⟨t, (G.confluentWord_iff r _ _ t).mpr ⟨by simpa using ha, by simpa using hb⟩⟩
  obtain ⟨y, hy⟩ := (G.hasConfluentWord_iff s _ _).mp
    (hr_prop' ha_lbl (mem_labels_of_edge hb) hconf_ab_r s)
  rw [confluentWord_iff, stepWord_of, stepWord_of] at hy
  have hxy : x = y := G.isDeterministic_iff.mp hr_det hx.1 hy.1
  subst hxy
  exact hy.2

/-- The edge-operation `s ×_r t` associated with an `1`-propagating `1`-root `r` of a
deterministic graph `G`, sending `(s, t)` to the unique target of `s` along any label `a` with
`r →^a_G t`. -/
noncomputable def edgeProduct {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (s t : V) : V :=
  Classical.choose (exists_edgeProduct_target G r hr_det hr_root hr_prop s t)

/-- Defining edge property of `edgeProduct`: whenever `r →^a_G t`, we have
`s →^a_G (s ×_r t)`. -/
theorem edgeProduct_spec {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) {s t : V} {a : A} (ha : G.Edge r a t) :
    G.Edge s a (edgeProduct G r hr_det hr_root hr_prop s t) :=
  Classical.choose_spec (exists_edgeProduct_target G r hr_det hr_root hr_prop s t) a ha

/-- Uniqueness of `edgeProduct`: if `r →^a_G t` and `s →^a_G x`, then `s ×_r t = x`. -/
theorem edgeProduct_eq_of_edge {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) {s t x : V} {a : A}
    (hrt : G.Edge r a t) (hsx : G.Edge s a x) :
    edgeProduct G r hr_det hr_root hr_prop s t = x :=
  G.isDeterministic_iff.mp hr_det (edgeProduct_spec G r hr_det hr_root hr_prop hrt) hsx

/-- Magma structure `(V, ×_r)` induced by `edgeProduct`. -/
@[expose, instance_reducible]
noncomputable def edgeMul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) : Mul V where
  mul := edgeProduct G r hr_det hr_root hr_prop

/-- Multiplication in `edgeMul` reduces to `edgeProduct`. -/
@[simp]
theorem edgeMul_mul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (s t : V) :
    @HMul.hMul V V V (@instHMul V (edgeMul G r hr_det hr_root hr_prop)) s t =
      edgeProduct G r hr_det hr_root hr_prop s t :=
  rfl

/-- Left multiplication by `r` in `edgeProduct` is the identity. -/
@[simp]
theorem edgeProduct_left_id {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (s : V) :
    edgeProduct G r hr_det hr_root hr_prop r s = s := by
  obtain ⟨a, ha⟩ := (isOneRoot_iff_edge G r).mp hr_root s
  exact edgeProduct_eq_of_edge G r hr_det hr_root hr_prop ha ha

/-- The root `r` is a left identity of `(V, ×_r)`. -/
theorem edgeProduct_isLeftIdentity {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) :
    @IsLeftIdentity V (edgeMul G r hr_det hr_root hr_prop) r := by
  rw [@isLeftIdentity_iff V (edgeMul G r hr_det hr_root hr_prop)]
  exact edgeProduct_left_id G r hr_det hr_root hr_prop

/-- If `r` is loop-propagating, right multiplication by `r` in `edgeProduct` is the identity. -/
theorem edgeProduct_right_id {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (hr_loop : G.IsLoopPropagatingVertex r) (s : V) :
    edgeProduct G r hr_det hr_root hr_prop s r = s := by
  obtain ⟨a, har⟩ := (isOneRoot_iff_edge G r).mp hr_root r
  exact edgeProduct_eq_of_edge G r hr_det hr_root hr_prop har
    ((G.isLoopPropagatingVertex_iff r).mp hr_loop har s)

/-- If `r` is loop-propagating, `r` is a two-sided identity of `(V, ×_r)`. -/
theorem edgeProduct_isIdentity {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (hr_loop : G.IsLoopPropagatingVertex r) :
    @IsIdentity V (edgeMul G r hr_det hr_root hr_prop) r := by
  rw [@isIdentity_iff V (edgeMul G r hr_det hr_root hr_prop)]
  exact ⟨edgeProduct_left_id G r hr_det hr_root hr_prop,
    edgeProduct_right_id G r hr_det hr_root hr_prop hr_loop⟩

/-- If `r` is locally commutative, `edgeProduct` is commutative. -/
theorem edgeProduct_comm {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (hr_comm : G.IsLocallyCommutativeVertex r)
    (s t : V) :
    edgeProduct G r hr_det hr_root hr_prop s t =
      edgeProduct G r hr_det hr_root hr_prop t s := by
  obtain ⟨a, has⟩ := (isOneRoot_iff_edge G r).mp hr_root s
  obtain ⟨b, hbt⟩ := (isOneRoot_iff_edge G r).mp hr_root t
  have hst := edgeProduct_spec G r hr_det hr_root hr_prop (s := s) hbt
  have hts := edgeProduct_spec G r hr_det hr_root hr_prop (s := t) has
  have hab : G.StepWord r (FreeMonoid.of a * FreeMonoid.of b)
      (edgeProduct G r hr_det hr_root hr_prop s t) :=
    (G.stepWord_of_mul r _ a _).mpr ⟨s, has, (G.stepWord_of s b _).mpr hst⟩
  have hba := (G.isLocallyCommutativeVertex_iff r).mp hr_comm
    (mem_labels_of_edge has) (mem_labels_of_edge hbt) hab
  obtain ⟨y, hry, hy⟩ := (G.stepWord_of_mul r _ b _).mp hba
  have hy' : G.Edge y a (edgeProduct G r hr_det hr_root hr_prop s t) :=
    (G.stepWord_of y a _).mp hy
  have hyt : y = t := G.isDeterministic_iff.mp hr_det hry hbt
  subst hyt
  exact G.isDeterministic_iff.mp hr_det hy' hts

/-- If `G` is `1`-propagating, `(V, ×_r)` is left-cancellative. -/
theorem edgeProduct_isLeftCancelMul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (hG_prop : G.IsOnePropagating) :
    @IsLeftCancelMul V (edgeMul G r hr_det hr_root hr_prop) := by
  let _ : Mul V := edgeMul G r hr_det hr_root hr_prop
  refine { mul_left_cancel := fun s t t' hst ↦ ?_ }
  change edgeProduct G r hr_det hr_root hr_prop s t =
    edgeProduct G r hr_det hr_root hr_prop s t' at hst
  obtain ⟨a, hat⟩ := (isOneRoot_iff_edge G r).mp hr_root t
  obtain ⟨a', ha't'⟩ := (isOneRoot_iff_edge G r).mp hr_root t'
  have hsa : G.Edge s a (edgeProduct G r hr_det hr_root hr_prop s t) :=
    edgeProduct_spec G r hr_det hr_root hr_prop hat
  have hsa' : G.Edge s a' (edgeProduct G r hr_det hr_root hr_prop s t) := by
    rw [hst]
    exact edgeProduct_spec G r hr_det hr_root hr_prop ha't'
  have hconf_s : G.HasConfluentWord s (FreeMonoid.of a) (FreeMonoid.of a') :=
    (G.hasConfluentWord_iff s _ _).mpr
      ⟨_, (G.confluentWord_iff s _ _ _).mpr ⟨by simpa using hsa, by simpa using hsa'⟩⟩
  have hs_prop := (G.isOnePropagatingVertex_iff s).mp (G.isOnePropagating_iff.mp hG_prop s)
  obtain ⟨z, hz⟩ := (G.hasConfluentWord_iff r _ _).mp
    (hs_prop (mem_labels_of_edge hat) (mem_labels_of_edge ha't') hconf_s r)
  rw [confluentWord_iff, stepWord_of, stepWord_of] at hz
  have hr_det' := G.isDeterministic_iff.mp hr_det
  exact (hr_det' hat hz.1).trans (hr_det' ha't' hz.2).symm

/-- If `G` is co-deterministic, `(V, ×_r)` is right-cancellative. -/
theorem edgeProduct_isRightCancelMul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (hG_codet : G.IsCoDeterministic) :
    @IsRightCancelMul V (edgeMul G r hr_det hr_root hr_prop) := by
  let _ : Mul V := edgeMul G r hr_det hr_root hr_prop
  refine { mul_right_cancel := fun t s s' hst ↦ ?_ }
  change edgeProduct G r hr_det hr_root hr_prop s t =
    edgeProduct G r hr_det hr_root hr_prop s' t at hst
  obtain ⟨a, hat⟩ := (isOneRoot_iff_edge G r).mp hr_root t
  have hs : G.Edge s a (edgeProduct G r hr_det hr_root hr_prop s t) :=
    edgeProduct_spec G r hr_det hr_root hr_prop hat
  have hs' : G.Edge s' a (edgeProduct G r hr_det hr_root hr_prop s t) := by
    rw [hst]
    exact edgeProduct_spec G r hr_det hr_root hr_prop hat
  exact G.reverse.isDeterministic_iff.mp (G.isCoDeterministic_iff.mp hG_codet)
    ((G.reverse_edge _ a s).mpr hs) ((G.reverse_edge _ a s').mpr hs')

/-- If `r` is target-complete, `(V, ×_r)` is left-invertible with respect to `r`. -/
theorem edgeProduct_isLeftInvertible {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (hr_tc : G.IsTargetCompleteVertex r) :
    @IsLeftInvertible V (edgeMul G r hr_det hr_root hr_prop) r := by
  rw [@isLeftInvertible_iff V (edgeMul G r hr_det hr_root hr_prop)]
  intro s
  obtain ⟨a, has⟩ := (isOneRoot_iff_edge G r).mp hr_root s
  have htc := (G.reverse.isSourceCompleteVertex_iff r).mp
    ((G.isTargetCompleteVertex_iff r).mp hr_tc)
  obtain ⟨q, hqr⟩ := htc a
    ((G.reverse.mem_labels_iff a).mpr ⟨s, r, (G.reverse_edge s a r).mpr has⟩)
  rw [reverse_edge] at hqr
  exact ⟨q, edgeProduct_eq_of_edge G r hr_det hr_root hr_prop has hqr⟩

/-- If `r` is a source-complete `1`-coroot, `(V, ×_r)` is right-invertible with respect to `r`. -/
theorem edgeProduct_isRightInvertible {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) (hr_sc : G.IsSourceCompleteVertex r)
    (hr_coroot : G.IsOneCoroot r) :
    @IsRightInvertible V (edgeMul G r hr_det hr_root hr_prop) r := by
  rw [@isRightInvertible_iff V (edgeMul G r hr_det hr_root hr_prop)]
  intro s
  obtain ⟨a, hsr⟩ := (isOneRoot_iff_edge G.reverse r).mp ((G.isOneCoroot_iff r).mp hr_coroot) s
  rw [reverse_edge] at hsr
  obtain ⟨q, hrq⟩ := (G.isSourceCompleteVertex_iff r).mp hr_sc a (mem_labels_of_edge hsr)
  exact ⟨q, edgeProduct_eq_of_edge G r hr_det hr_root hr_prop hrq hsr⟩

/-- For any label subset `B ⊆ G.labels` on which `r` is source-complete and out-simple, the
label-restricted graph `G.restrictLabels B` equals the generalized Cayley graph of `(V, ×_r)`
with generating subset `Q = { q | ∃ b ∈ B, G.Edge r b q }` and injective labeling sending `q` to
the unique `b ∈ B` with `r →^b_G q` (with image `B`). -/
theorem restrictLabels_eq_generalizedCayleyGraph {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hr_det : G.IsDeterministic) (hr_root : G.IsOneRoot r)
    (hr_prop : G.IsOnePropagatingVertex r) {B : Set A} (hB : B ⊆ G.labels)
    (hr_sc : (G.restrictLabels B).IsSourceCompleteVertex r)
    (hr_os : (G.restrictLabels B).IsOutSimpleVertex r) :
    ∃ emb : { q : V | ∃ b ∈ B, G.Edge r b q } ↪ A,
      Set.range emb = B ∧
      (∀ (q : { q : V | ∃ b ∈ B, G.Edge r b q }) (b : A),
        b ∈ B → G.Edge r b q.1 → emb q = b) ∧
      G.restrictLabels B =
        @generalizedCayleyGraph V (edgeMul G r hr_det hr_root hr_prop)
          { q : V | ∃ b ∈ B, G.Edge r b q } A emb := by
  have hr_det' := G.isDeterministic_iff.mp hr_det
  have hr_sc' := ((G.restrictLabels B).isSourceCompleteVertex_iff r).mp hr_sc
  have hr_os' := ((G.restrictLabels B).isOutSimpleVertex_iff r).mp hr_os
  let embFun : { q : V | ∃ b ∈ B, G.Edge r b q } → A := fun q ↦ Classical.choose q.2
  have hemb_spec : ∀ q : { q : V | ∃ b ∈ B, G.Edge r b q },
      embFun q ∈ B ∧ G.Edge r (embFun q) q.1 := fun q ↦ Classical.choose_spec q.2
  have hemb_eq : ∀ (q : { q : V | ∃ b ∈ B, G.Edge r b q }) (b : A),
      b ∈ B → G.Edge r b q.1 → embFun q = b := fun q b hb hrbq ↦
    hr_os' ((G.restrictLabels_edge B r _ q.1).mpr ⟨(hemb_spec q).2, (hemb_spec q).1⟩)
      ((G.restrictLabels_edge B r b q.1).mpr ⟨hrbq, hb⟩)
  have hemb_inj : Function.Injective embFun := fun q₁ q₂ h ↦ Subtype.ext <| by
    have h₁ := (hemb_spec q₁).2; have h₂ := (hemb_spec q₂).2; rw [← h] at h₂
    exact hr_det' h₁ h₂
  refine ⟨⟨embFun, hemb_inj⟩, ?_, hemb_eq, ?_⟩
  · ext b; refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ (hemb_spec q).1, fun hb ↦ ?_⟩
    obtain ⟨s, t, hsbt⟩ := (G.mem_labels_iff b).mp (hB hb)
    obtain ⟨q, hrbq_B⟩ := hr_sc' b (((G.restrictLabels B).mem_labels_iff b).mpr
      ⟨s, t, (G.restrictLabels_edge B s b t).mpr ⟨hsbt, hb⟩⟩)
    obtain ⟨hrbq, _⟩ := (G.restrictLabels_edge B r b q).mp hrbq_B
    exact ⟨⟨q, b, hb, hrbq⟩, hemb_eq ⟨q, b, hb, hrbq⟩ b hb hrbq⟩
  · ext s b t
    rw [restrictLabels_edge, @generalizedCayleyGraph_edge V (edgeMul G r hr_det hr_root hr_prop)]
    refine ⟨fun ⟨hsbt, hb⟩ ↦ ?_, ?_⟩
    · obtain ⟨q, hrbq_B⟩ := hr_sc' b (((G.restrictLabels B).mem_labels_iff b).mpr
        ⟨s, t, (G.restrictLabels_edge B s b t).mpr ⟨hsbt, hb⟩⟩)
      obtain ⟨hrbq, _⟩ := (G.restrictLabels_edge B r b q).mp hrbq_B
      exact ⟨⟨q, b, hb, hrbq⟩, hemb_eq ⟨q, b, hb, hrbq⟩ b hb hrbq,
        edgeProduct_eq_of_edge G r hr_det hr_root hr_prop hrbq hsbt⟩
    · rintro ⟨q, rfl, rfl⟩
      exact ⟨edgeProduct_spec G r hr_det hr_root hr_prop (hemb_spec q).2, (hemb_spec q).1⟩

end EdgeProduct

end Papers.arxiv_1903_06521
