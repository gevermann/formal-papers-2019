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
import Papers.arxiv_1903_06521.CommutationAndPropagation
import Papers.arxiv_1903_06521.ElementaryCycles
import Papers.arxiv_1903_06521.Magmas
import Papers.arxiv_1903_06521.MonoidProduct
import Papers.arxiv_1903_06521.SemigroupExamples

/-!
# Cayley Graphs of Semigroups, Cancellative Semigroups, and Semilattices

This module formalizes the three characterizations from Section 6 (*Cayley graphs of semigroups
and semilattices*) of Didier Caucal, *On Cayley graphs of basic algebraic structures*
(`arXiv:1903.06521v1`), under standard Lean axioms, in unconditional and Caucal-graph
(`G.IsCaucalGraph`, `i : G.labels ↪ G.vertices`) forms. In the backward direction of
`cancelSemigroup_cayley_iff`, left-cancellation is proved directly by induction on the generating
set from the bidirectional confluence hypothesis, avoiding the root-propagation assertion on the
extended graph (which fails for cyclic graphs such as finite groups).

## Main declarations

- `semigroup_cayley_iff`, `commSemigroup_cayley_iff`,
  `semigroup_cayley_caucal_iff`, `commSemigroup_cayley_caucal_iff`
- `cancelSemigroup_cayley_iff`, `cancelCommSemigroup_cayley_iff`,
  `cancelSemigroup_cayley_caucal_iff`, `cancelCommSemigroup_cayley_caucal_iff`
- `semilattice_cayley_iff`, `semilattice_cayley_caucal_iff`

## Source correspondence

- Section 6 (`cayleyter.tex`, lines 1652–1723): `semigroup_cayley_iff`,
  `commSemigroup_cayley_iff`, `semigroup_cayley_caucal_iff`, `commSemigroup_cayley_caucal_iff`
  (`Theorem \ref{Semigroup}`).
- Section 6 (`cayleyter.tex`, lines 1760–1811): `cancelSemigroup_cayley_iff`,
  `cancelCommSemigroup_cayley_iff`, `cancelSemigroup_cayley_caucal_iff`,
  `cancelCommSemigroup_cayley_caucal_iff` (`Theorem \ref{CancelSemigroup}`).
- Section 6 (`cayleyter.tex`, lines 1827–1857): `semilattice_cayley_iff`,
  `semilattice_cayley_caucal_iff` (`Theorem \ref{Semilattice}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

universe u v

section ForwardHelpers

private theorem isEmpty_semigroup_witness {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (hV : _root_.IsEmpty V) :
    ∃ (S : CommSemigroup V) (_ : @IsCancelMul V S.toMul) (Q : Set V) (emb : Q ↪ A),
      @IsSemilattice V S ∧ @Subsemigroup.closure V S.toMul Q = ⊤ ∧
      G = @generalizedCayleyGraph V S.toMul Q A emb :=
  let S : CommSemigroup V :=
    { mul := fun x _ ↦ hV.elim x, mul_assoc := fun x _ _ ↦ hV.elim x,
      mul_comm := fun x _ ↦ hV.elim x }
  ⟨S, { mul_left_cancel := fun a _ _ _ ↦ hV.elim a, mul_right_cancel := fun a _ _ _ ↦ hV.elim a },
    ∅, ⟨fun q ↦ hV.elim q.1, fun q _ ↦ hV.elim q.1⟩, (@isSemilattice_iff V S).mpr fun p ↦ hV.elim p,
    by ext x; exact hV.elim x, by ext s _ _; exact hV.elim s⟩

private theorem isEmpty_cayley_props {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (hV : _root_.IsEmpty V) :
    G.IsDeterministic ∧ G.IsCoDeterministic ∧ ∃ i : G.labels ↪ V,
      G.IsAccessibleFrom (Set.range i) ∧
      (∀ (s : V) (a b : G.labels) (u v : FreeMonoid A),
        (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) →
        G.HasConfluentWord s (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
      (∀ (a b c : G.labels) (u v : FreeMonoid A),
        (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) ↔
        G.HasConfluentWord (i c) (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
      (∀ a b : G.labels, ∃ m : V, G.Edge (i a) b.1 m ∧ G.Edge (i b) a.1 m) ∧
      (∀ (s : V) (a : G.labels) (u : FreeMonoid A),
        G.StepWord (i a) u s → G.StepWord s (FreeMonoid.of a.1 * u) s) :=
  have hL : _root_.IsEmpty G.labels :=
    ⟨fun a ↦ let ⟨s, _, _⟩ := (G.mem_labels_iff a.1).mp a.2; hV.elim s⟩
  ⟨G.isDeterministic_iff.mpr fun {r} ↦ hV.elim r,
    G.isCoDeterministic_iff.mpr (G.reverse.isDeterministic_iff.mpr fun {r} ↦ hV.elim r),
    ⟨fun a ↦ hL.elim a, fun a _ ↦ hL.elim a⟩, (G.isAccessibleFrom_iff _).mpr fun s ↦ hV.elim s,
    fun s ↦ hV.elim s, fun a ↦ hL.elim a, fun a ↦ hL.elim a, fun s ↦ hV.elim s⟩

private theorem nonempty_of_closure_eq_top {V : Type u} [Semigroup V] [Nonempty V] {Q : Set V}
    (hgen : Subsemigroup.closure Q = ⊤) : Q.Nonempty :=
  Subsemigroup.closure_induction (p := fun _ _ ↦ Q.Nonempty) (fun x hx ↦ ⟨x, hx⟩)
    (fun _ _ _ _ hx _ ↦ hx) (hgen ▸ Subsemigroup.mem_top (Classical.arbitrary V))

private theorem exists_gen_of_mem_labels {V : Type u} {A : Type v} [Mul V] (Q : Set V)
    (emb : Q ↪ A) (a : (generalizedCayleyGraph V Q emb).labels) : ∃ q : Q, emb q = a.1 :=
  let ⟨s, t, hst⟩ := ((generalizedCayleyGraph V Q emb).mem_labels_iff a.1).mp a.2
  let ⟨q, hq, _⟩ := (generalizedCayleyGraph_edge V Q emb s a.1 t).mp hst
  ⟨q, hq⟩

private noncomputable def cayleyLabelInj {V : Type u} {A : Type v} [Mul V]
    (Q : Set V) (emb : Q ↪ A) : (generalizedCayleyGraph V Q emb).labels ↪ V where
  toFun a := (Classical.choose (exists_gen_of_mem_labels Q emb a)).1
  inj' a b h := Subtype.ext <|
    (Classical.choose_spec (exists_gen_of_mem_labels Q emb a)).symm.trans <|
      (congrArg emb (Subtype.ext (α := V) (p := (· ∈ Q)) h)).trans
        (Classical.choose_spec (exists_gen_of_mem_labels Q emb b))

private theorem cayleyLabelInj_emb {V : Type u} {A : Type v} [Mul V] (Q : Set V) (emb : Q ↪ A)
    (a : (generalizedCayleyGraph V Q emb).labels) :
    emb ⟨cayleyLabelInj Q emb a, (Classical.choose (exists_gen_of_mem_labels Q emb a)).2⟩ = a.1 :=
  (congrArg emb (Subtype.eta _ _)).trans (Classical.choose_spec (exists_gen_of_mem_labels Q emb a))

private theorem cayleyLabelInj_isAccessibleFrom {V : Type u} {A : Type v} [Semigroup V]
    (Q : Set V) (emb : Q ↪ A) (hQ : Q.Nonempty) (hgen : Subsemigroup.closure Q = ⊤) :
    (generalizedCayleyGraph V Q emb).IsAccessibleFrom (Set.range (cayleyLabelInj Q emb)) := by
  let G := generalizedCayleyGraph V Q emb
  have hrange : Set.range (cayleyLabelInj Q emb) = Q := by
    ext x; refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ (Classical.choose (exists_gen_of_mem_labels Q emb a)).2,
      fun hx ↦ ?_⟩
    obtain ⟨q₀, _⟩ := hQ
    let a : G.labels := ⟨emb ⟨x, hx⟩, (G.mem_labels_iff _).mpr ⟨q₀, q₀ * x,
      (generalizedCayleyGraph_edge V Q emb _ _ _).mpr ⟨⟨x, hx⟩, rfl, rfl⟩⟩⟩
    exact ⟨a, congrArg Subtype.val (emb.injective (cayleyLabelInj_emb Q emb a))⟩
  have hmul_r : ∀ {y : V}, y ∈ Subsemigroup.closure Q → ∀ x : V, G.Reachable x (x * y) := by
    intro y hy; induction hy using Subsemigroup.closure_induction with
    | mem q hq => intro x; exact Reachable.single G ((G.unlabeledAdj_iff _ _).mpr
        ⟨emb ⟨q, hq⟩, (generalizedCayleyGraph_edge V Q emb _ _ _).mpr ⟨⟨q, hq⟩, rfl, rfl⟩⟩)
    | mul _ _ _ _ hy₁ hy₂ => intro x; rw [← mul_assoc]; exact Reachable.trans G (hy₁ x) (hy₂ _)
  rw [isAccessibleFrom_iff, hrange]; intro s
  have hs : s ∈ Subsemigroup.closure Q := hgen ▸ Subsemigroup.mem_top s
  induction hs using Subsemigroup.closure_induction with
  | mem q hq => exact ⟨q, hq, G.reachable_refl q⟩
  | mul x _ _ hy hx _ =>
    obtain ⟨r, hrQ, hrx⟩ := hx; exact ⟨r, hrQ, Reachable.trans G hrx (hmul_r hy x)⟩

private theorem stepWord_mul_left_compat {V : Type u} {A : Type v} [Semigroup V]
    (Q : Set V) (emb : Q ↪ A) {x m : V} {u : FreeMonoid A}
    (h : (generalizedCayleyGraph V Q emb).StepWord x u m) (s : V) :
    (generalizedCayleyGraph V Q emb).StepWord (s * x) u (s * m) := by
  induction u using FreeMonoid.inductionOn' generalizing x with
  | one => rw [stepWord_one] at h ⊢; rw [h]
  | of_mul a u ih =>
    rw [stepWord_of_mul] at h ⊢; obtain ⟨y, hxy, hym⟩ := h
    obtain ⟨p, rfl, rfl⟩ := (generalizedCayleyGraph_edge V Q emb x a y).mp hxy
    exact ⟨(s * x) * p.1, (generalizedCayleyGraph_edge V Q emb _ _ _).mpr ⟨p, rfl, rfl⟩,
      by rw [mul_assoc]; exact ih hym⟩

private theorem stepWord_of_cayleyLabelInj {V : Type u} {A : Type v} [Semigroup V]
    (Q : Set V) (emb : Q ↪ A) {a : (generalizedCayleyGraph V Q emb).labels}
    {u : FreeMonoid A} {m : V}
    (h : (generalizedCayleyGraph V Q emb).StepWord (cayleyLabelInj Q emb a) u m) (s : V) :
    (generalizedCayleyGraph V Q emb).StepWord s (FreeMonoid.of a.1 * u) (s * m) :=
  (stepWord_of_mul _ _ _ _ _).mpr ⟨s * cayleyLabelInj Q emb a,
    (generalizedCayleyGraph_edge V Q emb s a.1 _).mpr ⟨_, cayleyLabelInj_emb Q emb a, rfl⟩,
    stepWord_mul_left_compat Q emb h s⟩

private theorem cayleyLabelInj_confluent {V : Type u} {A : Type v} [Semigroup V]
    (Q : Set V) (emb : Q ↪ A) (s : V) (a b : (generalizedCayleyGraph V Q emb).labels)
    (u v : FreeMonoid A)
    (h : ∃ m : V, (generalizedCayleyGraph V Q emb).StepWord (cayleyLabelInj Q emb a) u m ∧
      (generalizedCayleyGraph V Q emb).StepWord (cayleyLabelInj Q emb b) v m) :
    (generalizedCayleyGraph V Q emb).HasConfluentWord s
      (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) := by
  obtain ⟨m, hm_u, hm_v⟩ := h
  exact ((generalizedCayleyGraph V Q emb).hasConfluentWord_iff s _ _).mpr ⟨s * m,
    ((generalizedCayleyGraph V Q emb).confluentWord_iff s _ _ _).mpr
      ⟨stepWord_of_cayleyLabelInj Q emb hm_u s, stepWord_of_cayleyLabelInj Q emb hm_v s⟩⟩

private theorem cayleyLabelInj_comm_edges {V : Type u} {A : Type v} [CommSemigroup V]
    (Q : Set V) (emb : Q ↪ A) (a b : (generalizedCayleyGraph V Q emb).labels) :
    ∃ m : V, (generalizedCayleyGraph V Q emb).Edge (cayleyLabelInj Q emb a) b.1 m ∧
      (generalizedCayleyGraph V Q emb).Edge (cayleyLabelInj Q emb b) a.1 m :=
  ⟨cayleyLabelInj Q emb a * cayleyLabelInj Q emb b,
    (generalizedCayleyGraph_edge V Q emb _ _ _).mpr ⟨_, cayleyLabelInj_emb Q emb b, rfl⟩,
    (generalizedCayleyGraph_edge V Q emb _ _ _).mpr ⟨_, cayleyLabelInj_emb Q emb a, mul_comm _ _⟩⟩

private theorem cayleyLabelInj_cancel_iff {V : Type u} {A : Type v} [Semigroup V] [IsCancelMul V]
    (Q : Set V) (emb : Q ↪ A) (a b c : (generalizedCayleyGraph V Q emb).labels)
    (u v : FreeMonoid A) :
    (∃ m : V, (generalizedCayleyGraph V Q emb).StepWord (cayleyLabelInj Q emb a) u m ∧
      (generalizedCayleyGraph V Q emb).StepWord (cayleyLabelInj Q emb b) v m) ↔
    (generalizedCayleyGraph V Q emb).HasConfluentWord (cayleyLabelInj Q emb c)
      (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) := by
  let G := generalizedCayleyGraph V Q emb
  have hshift : ∀ {z p t : V} {w : FreeMonoid A},
      G.StepWord (z * p) w t → ∃ m : V, G.StepWord p w m ∧ t = z * m := by
    intro z p t w hw; induction w using FreeMonoid.inductionOn' generalizing p with
    | one => rw [stepWord_one] at hw; exact ⟨p, (stepWord_one _ _ _).mpr rfl, hw.symm⟩
    | of_mul d w ih =>
      rw [stepWord_of_mul] at hw; obtain ⟨y, hzy, hyt⟩ := hw
      obtain ⟨q, rfl, rfl⟩ := (generalizedCayleyGraph_edge V Q emb _ d y).mp hzy
      rw [mul_assoc] at hyt; obtain ⟨m, hpm, htm⟩ := ih hyt
      exact ⟨m, (stepWord_of_mul _ _ _ _ _).mpr
        ⟨p * q.1, (generalizedCayleyGraph_edge V Q emb _ _ _).mpr ⟨q, rfl, rfl⟩, hpm⟩, htm⟩
  refine ⟨cayleyLabelInj_confluent Q emb (cayleyLabelInj Q emb c) a b u v, fun hconf ↦ ?_⟩
  have hsplit : ∀ (d : G.labels) (w : FreeMonoid A) {t : V},
      G.StepWord (cayleyLabelInj Q emb c) (FreeMonoid.of d.1 * w) t →
      ∃ m : V, G.StepWord (cayleyLabelInj Q emb d) w m ∧ t = cayleyLabelInj Q emb c * m := by
    intro d w t hdw; rw [G.stepWord_of_mul] at hdw; obtain ⟨x, hcx, hxt⟩ := hdw
    cases G.isDeterministic_iff.mp (generalizedCayleyGraph_isDeterministic V Q emb) hcx
      ((generalizedCayleyGraph_edge V Q emb _ d.1 _).mpr ⟨_, cayleyLabelInj_emb Q emb d, rfl⟩)
    exact hshift hxt
  obtain ⟨_, ht⟩ := (G.hasConfluentWord_iff _ _ _).mp hconf
  obtain ⟨ht_u, ht_v⟩ := (G.confluentWord_iff _ _ _ _).mp ht
  obtain ⟨m₁, hm₁, htm₁⟩ := hsplit a u ht_u; obtain ⟨m₂, hm₂, htm₂⟩ := hsplit b v ht_v
  exact ⟨m₁, hm₁, (mul_left_cancel (htm₁.symm.trans htm₂)) ▸ hm₂⟩

end ForwardHelpers

section BackwardHelpers

private def extRootGraph {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) : LabeledGraph (Option V) A where
  layer a :=
    { Adj s t := match s, t with
        | none, some v => ∃ ha : a ∈ G.labels, i ⟨a, ha⟩ = v
        | some u, some v => G.Edge u a v
        | _, none => False }

@[simp]
private theorem extRootGraph_edge {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) (s : Option V) (a : A) (t : Option V) :
    (extRootGraph G i).Edge s a t ↔ match s, t with
      | none, some v => ∃ ha : a ∈ G.labels, i ⟨a, ha⟩ = v
      | some u, some v => G.Edge u a v
      | _, none => False := Iff.rfl

private theorem extRootGraph_isDeterministic {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (i : G.labels ↪ V) (hdet : G.IsDeterministic) : (extRootGraph G i).IsDeterministic := by
  rw [isDeterministic_iff]
  rintro (_ | r₀) (_ | s₀) (_ | t₀) a hrs hrt <;> simp only [extRootGraph_edge] at hrs hrt
  · exact congrArg some (hrs.choose_spec.symm.trans hrt.choose_spec)
  · exact congrArg some (G.isDeterministic_iff.mp hdet hrs hrt)

private theorem extRootGraph_stepWord_some_none {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) (s : V) (u : FreeMonoid A) :
    ¬ (extRootGraph G i).StepWord (some s) u none := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one => simp [stepWord_one]
  | of_mul _ _ ih =>
    rw [stepWord_of_mul]; rintro ⟨_ | x₀, hx, hxu⟩; exacts [by simp at hx, ih x₀ hxu]

private theorem extRootGraph_stepWord_some_some {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) (s t : V) (u : FreeMonoid A) :
    (extRootGraph G i).StepWord (some s) u (some t) ↔ G.StepWord s u t := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one => simp [stepWord_one]
  | of_mul a _ ih =>
    rw [stepWord_of_mul, G.stepWord_of_mul]
    refine ⟨?_, fun ⟨x₀, hx, hxt⟩ ↦
      ⟨some x₀, (extRootGraph_edge G i (some s) a (some x₀)).mpr hx, (ih x₀).mpr hxt⟩⟩
    rintro ⟨_ | x₀, hx, hxt⟩
    · simp at hx
    · exact ⟨x₀, (extRootGraph_edge G i (some s) a (some x₀)).mp hx, (ih x₀).mp hxt⟩

private theorem extRootGraph_stepWord_none_of_mul {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (i : G.labels ↪ V) (a : A) (u : FreeMonoid A) (t : Option V) :
    (extRootGraph G i).StepWord none (FreeMonoid.of a * u) t ↔
      ∃ (ha : a ∈ G.labels) (v : V), t = some v ∧ G.StepWord (i ⟨a, ha⟩) u v := by
  rw [stepWord_of_mul]; constructor
  · rintro ⟨_ | x₀, hx, hxt⟩
    · simp at hx
    · obtain ⟨ha, rfl⟩ := (extRootGraph_edge G i none a (some x₀)).mp hx; cases t with
      | none => exact absurd hxt (extRootGraph_stepWord_some_none G i _ u)
      | some v => exact ⟨ha, v, rfl, (extRootGraph_stepWord_some_some G i _ v u).mp hxt⟩
  · rintro ⟨ha, v, rfl, huv⟩
    exact ⟨some (i ⟨a, ha⟩), (extRootGraph_edge G i none a (some (i ⟨a, ha⟩))).mpr ⟨ha, rfl⟩,
      (extRootGraph_stepWord_some_some G i _ v u).mpr huv⟩

private theorem extRootGraph_isRoot_none {V : Type u} {A : Type v} {G : LabeledGraph V A}
    {i : G.labels ↪ V} (hacc : G.IsAccessibleFrom (Set.range i)) :
    (extRootGraph G i).IsRoot none := by
  rw [isRoot_iff]; rintro (_ | v)
  · exact reachable_refl _ none
  · obtain ⟨r, ⟨a, rfl⟩, hrv⟩ := (G.isAccessibleFrom_iff (Set.range i)).mp hacc v
    obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable hrv
    exact reachable_of_stepWord _
      ((extRootGraph_stepWord_none_of_mul G i a.1 u (some v)).mpr ⟨a.2, v, rfl, hu⟩)

private theorem extRootGraph_isPropagatingVertex_none {V : Type u} {A : Type v}
    {G : LabeledGraph V A} {i : G.labels ↪ V}
    (hconf : ∀ (s : V) (a b : G.labels) (u v : FreeMonoid A),
      (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) →
      G.HasConfluentWord s (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) :
    (extRootGraph G i).IsPropagatingVertex none := by
  rw [isPropagatingVertex_iff]; intro u v huv s
  obtain ⟨m, hm⟩ := ((extRootGraph G i).hasConfluentWord_iff none u v).mp huv
  obtain ⟨hmu, hmv⟩ := ((extRootGraph G i).confluentWord_iff none u v m).mp hm
  cases u using FreeMonoid.inductionOn' with
  | one =>
    rw [stepWord_one] at hmu; subst hmu; cases v using FreeMonoid.inductionOn' with
    | one => exact ((extRootGraph G i).hasConfluentWord_iff s 1 1).mpr ⟨s,
        ((extRootGraph G i).confluentWord_iff s 1 1 s).mpr
          ⟨(stepWord_one _ s s).mpr rfl, (stepWord_one _ s s).mpr rfl⟩⟩
    | of_mul b v' =>
      obtain ⟨_, _, hne, _⟩ := (extRootGraph_stepWord_none_of_mul G i b v' none).mp hmv
      exact absurd hne (by simp)
  | of_mul a u' =>
    cases v using FreeMonoid.inductionOn' with
    | one =>
      rw [stepWord_one] at hmv; subst hmv
      obtain ⟨_, _, hne, _⟩ := (extRootGraph_stepWord_none_of_mul G i a u' none).mp hmu
      exact absurd hne (by simp)
    | of_mul b v' =>
      obtain ⟨ha, m₀, rfl, hm_u⟩ := (extRootGraph_stepWord_none_of_mul G i a u' m).mp hmu
      obtain ⟨hb, m₁, hm₁, hm_v⟩ := (extRootGraph_stepWord_none_of_mul G i b v' (some m₀)).mp hmv
      cases hm₁; cases s with
      | none => exact ((extRootGraph G i).hasConfluentWord_iff none _ _).mpr ⟨some m₀,
          ((extRootGraph G i).confluentWord_iff none _ _ _).mpr
            ⟨(extRootGraph_stepWord_none_of_mul G i a u' _).mpr ⟨ha, m₀, rfl, hm_u⟩,
             (extRootGraph_stepWord_none_of_mul G i b v' _).mpr ⟨hb, m₀, rfl, hm_v⟩⟩⟩
      | some s₀ =>
        obtain ⟨t, ht⟩ := (G.hasConfluentWord_iff s₀ _ _).mp
          (hconf s₀ ⟨a, ha⟩ ⟨b, hb⟩ u' v' ⟨m₀, hm_u, hm_v⟩)
        obtain ⟨ht_u, ht_v⟩ := (G.confluentWord_iff s₀ _ _ t).mp ht
        exact ((extRootGraph G i).hasConfluentWord_iff (some s₀) _ _).mpr ⟨some t,
          ((extRootGraph G i).confluentWord_iff (some s₀) _ _ _).mpr
            ⟨(extRootGraph_stepWord_some_some G i s₀ t _).mpr ht_u,
             (extRootGraph_stepWord_some_some G i s₀ t _).mpr ht_v⟩⟩

private noncomputable def pathSemigroupMul {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) (hdet : (extRootGraph G i).IsDeterministic)
    (hroot : (extRootGraph G i).IsRoot none)
    (hprop : (extRootGraph G i).IsPropagatingVertex none) (p q : V) : V :=
  (pathProduct (extRootGraph G i) none hdet hroot hprop (some p) (some q)).getD p

private theorem pathSemigroupMul_some {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) (hdet : (extRootGraph G i).IsDeterministic)
    (hroot : (extRootGraph G i).IsRoot none)
    (hprop : (extRootGraph G i).IsPropagatingVertex none) (p q : V) :
    some (pathSemigroupMul G i hdet hroot hprop p q) =
      pathProduct (extRootGraph G i) none hdet hroot hprop (some p) (some q) := by
  cases h : pathProduct (extRootGraph G i) none hdet hroot hprop (some p) (some q) with
  | some z => simp [pathSemigroupMul, h]
  | none =>
    obtain ⟨u, hu⟩ := (extRootGraph G i).exists_stepWord_of_reachable
      (((extRootGraph G i).isRoot_iff none).mp hroot (some q))
    have hspec := pathProduct_spec (extRootGraph G i) none hdet hroot hprop (s := some p) hu
    rw [h] at hspec; exact absurd hspec (extRootGraph_stepWord_some_none G i p u)

@[instance_reducible]
private noncomputable def pathSemigroup {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) (hdet : (extRootGraph G i).IsDeterministic)
    (hroot : (extRootGraph G i).IsRoot none)
    (hprop : (extRootGraph G i).IsPropagatingVertex none) : Semigroup V where
  mul := pathSemigroupMul G i hdet hroot hprop
  mul_assoc x y z := Option.some.inj <| by
    change some (pathSemigroupMul G i hdet hroot hprop
      (pathSemigroupMul G i hdet hroot hprop x y) z) =
      some (pathSemigroupMul G i hdet hroot hprop x (pathSemigroupMul G i hdet hroot hprop y z))
    rw [pathSemigroupMul_some, pathSemigroupMul_some, pathSemigroupMul_some, pathSemigroupMul_some]
    exact pathProduct_assoc (extRootGraph G i) none hdet hroot hprop (some x) (some y) (some z)

private noncomputable def pathSemigroupEmb {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (i : G.labels ↪ V) : Set.range i ↪ A where
  toFun q := (Classical.choose q.2).1
  inj' q₁ q₂ h := Subtype.ext <| (Classical.choose_spec q₁.2).symm.trans <|
    (congrArg i (Subtype.ext h)).trans (Classical.choose_spec q₂.2)

private theorem pathSemigroupEmb_apply {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (i : G.labels ↪ V) (a : G.labels) : pathSemigroupEmb i ⟨i a, a, rfl⟩ = a.1 :=
  congrArg Subtype.val (i.injective (Classical.choose_spec (⟨a, rfl⟩ : ∃ x, i x = i a)))

private theorem pathSemigroup_props {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (i : G.labels ↪ V) (hdet : (extRootGraph G i).IsDeterministic)
    (hroot : (extRootGraph G i).IsRoot none)
    (hprop : (extRootGraph G i).IsPropagatingVertex none)
    (hacc : G.IsAccessibleFrom (Set.range i)) :
    @Subsemigroup.closure V (pathSemigroup G i hdet hroot hprop).toMul (Set.range i) = ⊤ ∧
    G = @generalizedCayleyGraph V (pathSemigroup G i hdet hroot hprop).toMul
      (Set.range i) A (pathSemigroupEmb i) := by
  let _ : Semigroup V := pathSemigroup G i hdet hroot hprop
  have hmul_eq : ∀ {s t : V} {b : A} (hb : b ∈ G.labels), G.Edge s b t → s * i ⟨b, hb⟩ = t := by
    intro s t b hb hsbt; apply Option.some.inj
    change some (pathSemigroupMul G i hdet hroot hprop s (i ⟨b, hb⟩)) = some t
    rw [pathSemigroupMul_some]
    exact pathProduct_eq_of_stepWord (extRootGraph G i) none hdet hroot hprop
      (((extRootGraph G i).stepWord_of none b (some (i ⟨b, hb⟩))).mpr
        ((extRootGraph_edge G i none b (some (i ⟨b, hb⟩))).mpr ⟨hb, rfl⟩))
      (((extRootGraph G i).stepWord_of (some s) b (some t)).mpr
        ((extRootGraph_edge G i (some s) b (some t)).mpr hsbt))
  refine ⟨?_, ?_⟩
  · ext s; simp only [Subsemigroup.mem_top, iff_true]
    obtain ⟨_, ⟨a, rfl⟩, hrs⟩ := (G.isAccessibleFrom_iff (Set.range i)).mp hacc s
    obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable hrs
    have hstep : ∀ (w : FreeMonoid A) (x t : V), x ∈ Subsemigroup.closure (Set.range i) →
        G.StepWord x w t → t ∈ Subsemigroup.closure (Set.range i) := by
      intro w; induction w using FreeMonoid.inductionOn' with
      | one => intro x t hx hxt; rw [G.stepWord_one] at hxt; exact hxt ▸ hx
      | of_mul c w ih =>
        intro x t hx hxt; rw [G.stepWord_of_mul] at hxt; obtain ⟨z, hxz, hzt⟩ := hxt
        have hc : c ∈ G.labels := (G.mem_labels_iff c).mpr ⟨x, z, hxz⟩
        exact ih z t ((hmul_eq hc hxz) ▸ Subsemigroup.mul_mem _ hx
          (Subsemigroup.subset_closure ⟨⟨c, hc⟩, rfl⟩)) hzt
    exact hstep u (i a) s (Subsemigroup.subset_closure ⟨a, rfl⟩) hu
  · ext s b t; rw [@generalizedCayleyGraph_edge V (pathSemigroup G i hdet hroot hprop).toMul]
    refine ⟨fun hsbt ↦ let hb := (G.mem_labels_iff b).mpr ⟨s, t, hsbt⟩
        ⟨⟨i ⟨b, hb⟩, ⟨b, hb⟩, rfl⟩, pathSemigroupEmb_apply i ⟨b, hb⟩, hmul_eq hb hsbt⟩, ?_⟩
    rintro ⟨q, rfl, hmul⟩; let a : G.labels := Classical.choose q.2
    have hspec := pathProduct_spec (extRootGraph G i) none hdet hroot hprop (s := some s)
      (((extRootGraph G i).stepWord_of none _ (some q.1)).mpr
        ((extRootGraph_edge G i none _ (some q.1)).mpr ⟨a.2, Classical.choose_spec q.2⟩))
    rw [← pathSemigroupMul_some] at hspec
    change (extRootGraph G i).StepWord (some s) (FreeMonoid.of (pathSemigroupEmb i q))
      (some (s * q.1)) at hspec
    rw [hmul, stepWord_of] at hspec
    exact (extRootGraph_edge G i (some s) (pathSemigroupEmb i q) (some t)).mp hspec

@[instance_reducible]
private noncomputable def pathCommSemigroup {V : Type u} {A : Type v} {G : LabeledGraph V A}
    {i : G.labels ↪ V} (hdet : G.IsDeterministic)
    (hdet' : (extRootGraph G i).IsDeterministic) (hroot' : (extRootGraph G i).IsRoot none)
    (hprop' : (extRootGraph G i).IsPropagatingVertex none)
    (hcomm : ∀ a b : G.labels, ∃ m : V, G.Edge (i a) b.1 m ∧ G.Edge (i b) a.1 m) :
    CommSemigroup V where
  toSemigroup := pathSemigroup G i hdet' hroot' hprop'
  mul_comm p q := Option.some.inj <| by
    have hsrc : (extRootGraph G i).IsSourceCompleteVertex none := by
      rw [isSourceCompleteVertex_iff]; intro a ha
      obtain ⟨s, t, hst⟩ := ((extRootGraph G i).mem_labels_iff a).mp ha
      have haG : a ∈ G.labels := by
        rcases s, t with ⟨_ | s₀, _ | t₀⟩ <;> simp only [extRootGraph_edge] at hst
        exacts [hst.1, (G.mem_labels_iff a).mpr ⟨s₀, t₀, hst⟩]
      exact ⟨some (i ⟨a, haG⟩),
        (extRootGraph_edge G i none a (some (i ⟨a, haG⟩))).mpr ⟨haG, rfl⟩⟩
    have hloc : (extRootGraph G i).IsLocallyCommutativeVertex none := by
      rw [isLocallyCommutativeVertex_iff]; intro s a b _ _ hab; rw [stepWord_of_mul] at hab
      obtain ⟨_ | x₀, hnx, hxs⟩ := hab
      · simp at hnx
      · rw [stepWord_of] at hxs; cases s with
        | none => simp at hxs
        | some s₀ =>
          obtain ⟨ha, rfl⟩ := (extRootGraph_edge G i none a (some x₀)).mp hnx
          have hxs' := (extRootGraph_edge G i (some (i ⟨a, ha⟩)) b (some s₀)).mp hxs
          have hb : b ∈ G.labels := (G.mem_labels_iff b).mpr ⟨i ⟨a, ha⟩, s₀, hxs'⟩
          obtain ⟨m, ham, hbm⟩ := hcomm ⟨a, ha⟩ ⟨b, hb⟩
          cases G.isDeterministic_iff.mp hdet hxs' ham; rw [stepWord_of_mul]
          exact ⟨some (i ⟨b, hb⟩),
            (extRootGraph_edge G i none b (some (i ⟨b, hb⟩))).mpr ⟨hb, rfl⟩,
            ((extRootGraph G i).stepWord_of (some (i ⟨b, hb⟩)) a (some s₀)).mpr
              ((extRootGraph_edge G i (some (i ⟨b, hb⟩)) a (some s₀)).mpr hbm)⟩
    have hGcomm : (extRootGraph G i).IsCommutative :=
      isCommutative_of_propagating_locallyCommutative hdet' hsrc hprop' hloc
    change some (pathSemigroupMul G i hdet' hroot' hprop' p q) =
      some (pathSemigroupMul G i hdet' hroot' hprop' q p)
    rw [pathSemigroupMul_some, pathSemigroupMul_some]
    exact pathProduct_comm (extRootGraph G i) none hdet' hroot' hprop'
      ((extRootGraph G i).isCommutative_iff.mp hGcomm none) (some p) (some q)

private def toVerticesEmb {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hG : G.IsCaucalGraph) (i : G.labels ↪ V) : G.labels ↪ G.vertices where
  toFun a := ⟨i a, G.noIsolated_iff.mp (G.isCaucalGraph_iff.mp hG).1 (i a)⟩
  inj' _ _ h := i.injective (congrArg Subtype.val h)

private def ofVerticesEmb {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (i : G.labels ↪ G.vertices) : G.labels ↪ V where
  toFun a := (i a).1
  inj' _ _ h := i.injective (Subtype.ext h)

end BackwardHelpers

section TheoremSemigroup

/-- A graph `G` is a Cayley graph of a semigroup iff `G` is deterministic and admits an
injection `i : G.labels ↪ V` from which `G` is accessible such that `i a →^u m ←^v i b`
implies `s →^{au, bv}` for all `s : V`, `a, b : G.labels`, and `u, v : FreeMonoid A`. -/
theorem semigroup_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    G.IsCayleyGraphOfSemigroup ↔
      G.IsDeterministic ∧
      ∃ i : G.labels ↪ V,
        G.IsAccessibleFrom (Set.range i) ∧
        ∀ (s : V) (a b : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) →
          G.HasConfluentWord s (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) := by
  rw [isCayleyGraphOfSemigroup_iff]
  by_cases hV : _root_.IsEmpty V
  · obtain ⟨S, _, Q, emb, _, hgen, hG⟩ := isEmpty_semigroup_witness G hV
    obtain ⟨hdet, _, i, hacc, hconf, _, _, _⟩ := isEmpty_cayley_props G hV
    exact ⟨fun _ ↦ ⟨hdet, i, hacc, hconf⟩, fun _ ↦ ⟨S.toSemigroup, Q, emb, hgen, hG⟩⟩
  · rw [not_isEmpty_iff] at hV; constructor
    · rintro ⟨inst, Q, emb, hgen, rfl⟩
      exact ⟨generalizedCayleyGraph_isDeterministic V Q emb, cayleyLabelInj Q emb,
        cayleyLabelInj_isAccessibleFrom Q emb (nonempty_of_closure_eq_top hgen) hgen,
        fun s a b u v h ↦ cayleyLabelInj_confluent Q emb s a b u v h⟩
    · rintro ⟨hdet, i, hacc, hconf⟩
      exact ⟨pathSemigroup G i (extRootGraph_isDeterministic i hdet)
          (extRootGraph_isRoot_none hacc) (extRootGraph_isPropagatingVertex_none hconf),
        Set.range i, pathSemigroupEmb i, pathSemigroup_props G i _ _ _ hacc⟩

/-- A graph `G` is a Cayley graph of a commutative semigroup iff it satisfies
`semigroup_cayley_iff` together with `i a →^b ←^a i b` for all `a, b : G.labels`. -/
theorem commSemigroup_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (_ : CommSemigroup V) (Q : Set V) (emb : Q ↪ A),
        Subsemigroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb) ↔
      G.IsDeterministic ∧
      ∃ i : G.labels ↪ V,
        G.IsAccessibleFrom (Set.range i) ∧
        (∀ (s : V) (a b : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) →
          G.HasConfluentWord s (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
        (∀ a b : G.labels, ∃ m : V, G.Edge (i a) b.1 m ∧ G.Edge (i b) a.1 m) := by
  by_cases hV : _root_.IsEmpty V
  · obtain ⟨S, _, Q, emb, _, hgen, hG⟩ := isEmpty_semigroup_witness G hV
    obtain ⟨hdet, _, i, hacc, hconf, _, hcomm, _⟩ := isEmpty_cayley_props G hV
    exact ⟨fun _ ↦ ⟨hdet, i, hacc, hconf, hcomm⟩, fun _ ↦ ⟨S, Q, emb, hgen, hG⟩⟩
  · rw [not_isEmpty_iff] at hV; constructor
    · rintro ⟨inst, Q, emb, hgen, rfl⟩
      exact ⟨generalizedCayleyGraph_isDeterministic V Q emb, cayleyLabelInj Q emb,
        cayleyLabelInj_isAccessibleFrom Q emb (nonempty_of_closure_eq_top hgen) hgen,
        fun s a b u v h ↦ cayleyLabelInj_confluent Q emb s a b u v h,
        cayleyLabelInj_comm_edges Q emb⟩
    · rintro ⟨hdet, i, hacc, hconf, hcomm_edge⟩
      exact ⟨pathCommSemigroup hdet (extRootGraph_isDeterministic i hdet)
          (extRootGraph_isRoot_none hacc) (extRootGraph_isPropagatingVertex_none hconf) hcomm_edge,
        Set.range i, pathSemigroupEmb i, pathSemigroup_props G i _ _ _ hacc⟩

/-- Caucal-graph (`V = V_G`) version of `semigroup_cayley_iff`. -/
theorem semigroup_cayley_caucal_iff {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hG : G.IsCaucalGraph) :
    G.IsCayleyGraphOfSemigroup ↔
      G.IsDeterministic ∧
      ∃ i : G.labels ↪ G.vertices,
        G.IsAccessibleFrom (Set.range (fun a ↦ (i a).1)) ∧
        ∀ (s : G.vertices) (a b : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a).1 u m ∧ G.StepWord (i b).1 v m) →
          G.HasConfluentWord s.1 (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) := by
  have hno := G.noIsolated_iff.mp (G.isCaucalGraph_iff.mp hG).1; rw [semigroup_cayley_iff]
  exact ⟨fun ⟨hdet, i, hacc, hconf⟩ ↦ ⟨hdet, toVerticesEmb hG i, hacc, fun s ↦ hconf s.1⟩,
    fun ⟨hdet, i, hacc, hconf⟩ ↦ ⟨hdet, ofVerticesEmb i, hacc, fun s ↦ hconf ⟨s, hno s⟩⟩⟩

/-- Caucal-graph (`V = V_G`) version of `commSemigroup_cayley_iff`. -/
theorem commSemigroup_cayley_caucal_iff {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hG : G.IsCaucalGraph) :
    (∃ (_ : CommSemigroup V) (Q : Set V) (emb : Q ↪ A),
        Subsemigroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb) ↔
      G.IsDeterministic ∧
      ∃ i : G.labels ↪ G.vertices,
        G.IsAccessibleFrom (Set.range (fun a ↦ (i a).1)) ∧
        (∀ (s : G.vertices) (a b : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a).1 u m ∧ G.StepWord (i b).1 v m) →
          G.HasConfluentWord s.1 (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
        (∀ a b : G.labels, ∃ m : V, G.Edge (i a).1 b.1 m ∧ G.Edge (i b).1 a.1 m) := by
  have hno := G.noIsolated_iff.mp (G.isCaucalGraph_iff.mp hG).1; rw [commSemigroup_cayley_iff]
  exact ⟨fun ⟨hdet, i, hacc, hconf, hcomm⟩ ↦
      ⟨hdet, toVerticesEmb hG i, hacc, fun s ↦ hconf s.1, hcomm⟩,
    fun ⟨hdet, i, hacc, hconf, hcomm⟩ ↦
      ⟨hdet, ofVerticesEmb i, hacc, fun s ↦ hconf ⟨s, hno s⟩, hcomm⟩⟩

end TheoremSemigroup

section TheoremCancelSemigroup

private theorem cancel_confluent_of_bidirectional {V : Type u} {A : Type v}
    {G : LabeledGraph V A} {i : G.labels ↪ V} (hdet : G.IsDeterministic)
    (hacc : G.IsAccessibleFrom (Set.range i))
    (hiff : ∀ (a b c : G.labels) (u v : FreeMonoid A),
      (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) ↔
      G.HasConfluentWord (i c) (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) :
    ∀ (s : V) (a b : G.labels) (u v : FreeMonoid A),
      (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) →
      G.HasConfluentWord s (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) := by
  intro s a b u v hab
  obtain ⟨_, ⟨c, rfl⟩, hrc⟩ := (G.isAccessibleFrom_iff (Set.range i)).mp hacc s
  obtain ⟨w, hw⟩ := G.exists_stepWord_of_reachable hrc
  suffices hmain : ∀ (n : ℕ) (c : G.labels) (w : FreeMonoid A) (s : V),
      (FreeMonoid.toList w).length = n → G.StepWord (i c) w s →
      G.HasConfluentWord s (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) from hmain _ c w s rfl hw
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c w s hlen hcw; cases w using FreeMonoid.inductionOn' with
    | one => rw [G.stepWord_one] at hcw; rw [← hcw]; exact (hiff a b c u v).mp hab
    | of_mul d w' =>
      rw [G.stepWord_of_mul] at hcw; obtain ⟨x, hcx, hxs⟩ := hcw
      let d' : G.labels := ⟨d, (G.mem_labels_iff d).mpr ⟨i c, x, hcx⟩⟩
      have hcw' : G.StepWord (i c) (FreeMonoid.of d'.1 * w') s :=
        (G.stepWord_of_mul (i c) s d w').mpr ⟨x, hcx, hxs⟩
      obtain ⟨s', hs', _⟩ := (hiff d' d' c w' w').mpr
        ((G.hasConfluentWord_iff _ _ _).mpr ⟨s, (G.confluentWord_iff _ _ _ _).mpr ⟨hcw', hcw'⟩⟩)
      obtain ⟨m', hm'⟩ := (G.hasConfluentWord_iff s' _ _).mp
        (ih _ (by rw [← hlen]; simp [FreeMonoid.toList_mul]) d' w' s' rfl hs')
      obtain ⟨hm'_u, hm'_v⟩ := (G.confluentWord_iff s' _ _ m').mp hm'
      obtain ⟨m'', hm''⟩ := (G.hasConfluentWord_iff (i c) _ _).mp <|
        (hiff d' d' c (w' * (FreeMonoid.of a.1 * u)) (w' * (FreeMonoid.of b.1 * v))).mp
          ⟨m', (G.stepWord_mul (i d') m' _ _).mpr ⟨s', hs', hm'_u⟩,
           (G.stepWord_mul (i d') m' _ _).mpr ⟨s', hs', hm'_v⟩⟩
      obtain ⟨hm''_u, hm''_v⟩ := (G.confluentWord_iff (i c) _ _ m'').mp hm''
      rw [← mul_assoc] at hm''_u hm''_v
      obtain ⟨s₁, hcs₁, hs₁m⟩ := (G.stepWord_mul (i c) m'' _ _).mp hm''_u
      obtain ⟨s₂, hcs₂, hs₂m⟩ := (G.stepWord_mul (i c) m'' _ _).mp hm''_v
      cases hdet.stepWord_unique hcs₁ hcw'; cases hdet.stepWord_unique hcs₂ hcw'
      exact (G.hasConfluentWord_iff s _ _).mpr ⟨m'', (G.confluentWord_iff s _ _ _).mpr ⟨hs₁m, hs₂m⟩⟩

private theorem pathSemigroup_isCancelMul {V : Type u} {A : Type v} {G : LabeledGraph V A}
    {i : G.labels ↪ V} (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic)
    (hacc : G.IsAccessibleFrom (Set.range i))
    (hiff : ∀ (a b c : G.labels) (u v : FreeMonoid A),
      (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) ↔
      G.HasConfluentWord (i c) (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v))
    (hdet' : (extRootGraph G i).IsDeterministic) (hroot' : (extRootGraph G i).IsRoot none)
    (hprop' : (extRootGraph G i).IsPropagatingVertex none) :
    @IsCancelMul V (pathSemigroup G i hdet' hroot' hprop').toMul := by
  let _ : Semigroup V := pathSemigroup G i hdet' hroot' hprop'
  let emb := pathSemigroupEmb i
  obtain ⟨hgen, hG⟩ := pathSemigroup_props G i hdet' hroot' hprop' hacc
  have hcongr : ∀ {x y : V} {w : FreeMonoid A},
      G.StepWord x w y ↔ (generalizedCayleyGraph V (Set.range i) emb).StepWord x w y :=
    fun {_ _ _} ↦ hG ▸ Iff.rfl
  have hstep_lift : ∀ {c a : G.labels} {x : V} {u : FreeMonoid A},
      G.StepWord (i a) u x → G.StepWord (i c) (FreeMonoid.of a.1 * u) (i c * x) := fun hu ↦
    hcongr.mpr <| (stepWord_of_mul _ _ _ _ _).mpr ⟨i _ * i _,
      (generalizedCayleyGraph_edge V (Set.range i) emb _ _ _).mpr
        ⟨⟨_, _, rfl⟩, pathSemigroupEmb_apply i _, rfl⟩,
      stepWord_mul_left_compat (Set.range i) emb (hcongr.mp hu) _⟩
  refine { mul_left_cancel := fun p x y hxy ↦ ?_, mul_right_cancel := fun t s₁ s₂ hst ↦ ?_ }
  · refine Subsemigroup.closure_induction (p := fun p _ ↦ ∀ x y : V, p * x = p * y → x = y)
      (fun q hq x y hqxy ↦ ?_) (fun _ _ _ _ ih₁ ih₂ x y hpxy ↦ ih₂ _ _
        (ih₁ _ _ (by simpa [mul_assoc] using hpxy))) (hgen ▸ Subsemigroup.mem_top p) x y hxy
    obtain ⟨c, rfl⟩ := hq
    obtain ⟨_, ⟨a, rfl⟩, hrx⟩ := (G.isAccessibleFrom_iff (Set.range i)).mp hacc x
    obtain ⟨_, ⟨b, rfl⟩, hry⟩ := (G.isAccessibleFrom_iff (Set.range i)).mp hacc y
    obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable hrx
    obtain ⟨v, hv⟩ := G.exists_stepWord_of_reachable hry
    obtain ⟨m, hm_u, hm_v⟩ := (hiff a b c u v).mpr <| (G.hasConfluentWord_iff _ _ _).mpr
      ⟨i c * x, (G.confluentWord_iff _ _ _ _).mpr ⟨hstep_lift hu, hqxy ▸ hstep_lift hv⟩⟩
    exact (hdet.stepWord_unique hu hm_u).trans (hdet.stepWord_unique hv hm_v).symm
  · dsimp only at hst
    have hex : ∀ y ∈ Subsemigroup.closure (Set.range i),
        ∃ u : FreeMonoid A, ∀ x : V, G.StepWord x u (x * y) := fun y hy ↦ by
      induction hy using Subsemigroup.closure_induction with
      | mem q hq => exact ⟨FreeMonoid.of (emb ⟨q, hq⟩), fun x ↦ hcongr.mpr <| by
          rw [stepWord_of, generalizedCayleyGraph_edge]; exact ⟨⟨q, hq⟩, rfl, rfl⟩⟩
      | mul y₁ _ _ _ hy₁ hy₂ =>
        obtain ⟨u₁, hstep₁⟩ := hy₁; obtain ⟨u₂, hstep₂⟩ := hy₂
        exact ⟨u₁ * u₂, fun x ↦ by rw [← mul_assoc]; exact
          (G.stepWord_mul _ _ _ _).mpr ⟨x * y₁, hstep₁ x, hstep₂ (x * y₁)⟩⟩
    obtain ⟨u, hstep⟩ := hex t (hgen ▸ Subsemigroup.mem_top t)
    exact (G.isCoDeterministic_iff.mp hcodet).stepWord_unique
      ((G.reverse_stepWord s₁ (s₁ * t) u).mpr (hstep s₁))
      ((G.reverse_stepWord s₂ (s₁ * t) u).mpr (hst ▸ hstep s₂))

/-- A graph `G` is a Cayley graph of a cancellative semigroup iff `G` is deterministic and
co-deterministic, and admits `i : G.labels ↪ V` from which `G` is accessible such that
`i a →^u m ←^v i b` iff `i c →^{au, bv}` for all `a, b, c : G.labels` and `u, v : FreeMonoid A`. -/
theorem cancelSemigroup_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (inst : Semigroup V) (_ : @IsCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
        @Subsemigroup.closure V inst.toMul Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      G.IsDeterministic ∧
      G.IsCoDeterministic ∧
      ∃ i : G.labels ↪ V,
        G.IsAccessibleFrom (Set.range i) ∧
        ∀ (a b c : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) ↔
          G.HasConfluentWord (i c) (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) := by
  by_cases hV : _root_.IsEmpty V
  · obtain ⟨S, hcancel, Q, emb, _, hgen, hG⟩ := isEmpty_semigroup_witness G hV
    obtain ⟨hdet, hcodet, i, hacc, _, hiff, _, _⟩ := isEmpty_cayley_props G hV
    exact ⟨fun _ ↦ ⟨hdet, hcodet, i, hacc, hiff⟩,
      fun _ ↦ ⟨S.toSemigroup, hcancel, Q, emb, hgen, hG⟩⟩
  · rw [not_isEmpty_iff] at hV; constructor
    · rintro ⟨inst, hcancel, Q, emb, hgen, rfl⟩
      exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
        @generalizedCayleyGraph_isCoDeterministic V inst.toMul
          (@IsCancelMul.toIsRightCancelMul V inst.toMul hcancel) Q A emb,
        cayleyLabelInj Q emb,
        cayleyLabelInj_isAccessibleFrom Q emb (nonempty_of_closure_eq_top hgen) hgen,
        cayleyLabelInj_cancel_iff Q emb⟩
    · rintro ⟨hdet, hcodet, i, hacc, hiff⟩
      have hprop' := extRootGraph_isPropagatingVertex_none
        (cancel_confluent_of_bidirectional hdet hacc hiff)
      exact ⟨pathSemigroup G i (extRootGraph_isDeterministic i hdet)
          (extRootGraph_isRoot_none hacc) hprop',
        pathSemigroup_isCancelMul hdet hcodet hacc hiff _ _ hprop',
        Set.range i, pathSemigroupEmb i, pathSemigroup_props G i _ _ hprop' hacc⟩

/-- Commutative counterpart of `cancelSemigroup_cayley_iff`. -/
theorem cancelCommSemigroup_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    (∃ (inst : CommSemigroup V) (_ : @IsCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
        @Subsemigroup.closure V inst.toMul Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      G.IsDeterministic ∧
      G.IsCoDeterministic ∧
      ∃ i : G.labels ↪ V,
        G.IsAccessibleFrom (Set.range i) ∧
        (∀ (a b c : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) ↔
          G.HasConfluentWord (i c) (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
        (∀ a b : G.labels, ∃ m : V, G.Edge (i a) b.1 m ∧ G.Edge (i b) a.1 m) := by
  by_cases hV : _root_.IsEmpty V
  · obtain ⟨S, hcancel, Q, emb, _, hgen, hG⟩ := isEmpty_semigroup_witness G hV
    obtain ⟨hdet, hcodet, i, hacc, _, hiff, hcomm, _⟩ := isEmpty_cayley_props G hV
    exact ⟨fun _ ↦ ⟨hdet, hcodet, i, hacc, hiff, hcomm⟩, fun _ ↦ ⟨S, hcancel, Q, emb, hgen, hG⟩⟩
  · rw [not_isEmpty_iff] at hV; constructor
    · rintro ⟨inst, hcancel, Q, emb, hgen, rfl⟩
      exact ⟨generalizedCayleyGraph_isDeterministic V Q emb,
        @generalizedCayleyGraph_isCoDeterministic V inst.toMul
          (@IsCancelMul.toIsRightCancelMul V inst.toMul hcancel) Q A emb,
        cayleyLabelInj Q emb,
        cayleyLabelInj_isAccessibleFrom Q emb (nonempty_of_closure_eq_top hgen) hgen,
        cayleyLabelInj_cancel_iff Q emb, cayleyLabelInj_comm_edges Q emb⟩
    · rintro ⟨hdet, hcodet, i, hacc, hiff, hcomm_edge⟩
      have hprop' := extRootGraph_isPropagatingVertex_none
        (cancel_confluent_of_bidirectional hdet hacc hiff)
      exact ⟨pathCommSemigroup hdet (extRootGraph_isDeterministic i hdet)
          (extRootGraph_isRoot_none hacc) hprop' hcomm_edge,
        pathSemigroup_isCancelMul hdet hcodet hacc hiff _ _ hprop',
        Set.range i, pathSemigroupEmb i, pathSemigroup_props G i _ _ hprop' hacc⟩

/-- Caucal-graph (`V = V_G`) version of `cancelSemigroup_cayley_iff`. -/
theorem cancelSemigroup_cayley_caucal_iff {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hG : G.IsCaucalGraph) :
    (∃ (inst : Semigroup V) (_ : @IsCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
        @Subsemigroup.closure V inst.toMul Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      G.IsDeterministic ∧
      G.IsCoDeterministic ∧
      ∃ i : G.labels ↪ G.vertices,
        G.IsAccessibleFrom (Set.range (fun a ↦ (i a).1)) ∧
        ∀ (a b c : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a).1 u m ∧ G.StepWord (i b).1 v m) ↔
          G.HasConfluentWord (i c).1 (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v) := by
  rw [cancelSemigroup_cayley_iff]
  exact ⟨fun ⟨hdet, hcodet, i, hacc, hiff⟩ ↦ ⟨hdet, hcodet, toVerticesEmb hG i, hacc, hiff⟩,
    fun ⟨hdet, hcodet, i, hacc, hiff⟩ ↦ ⟨hdet, hcodet, ofVerticesEmb i, hacc, hiff⟩⟩

/-- Caucal-graph (`V = V_G`) version of `cancelCommSemigroup_cayley_iff`. -/
theorem cancelCommSemigroup_cayley_caucal_iff {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hG : G.IsCaucalGraph) :
    (∃ (inst : CommSemigroup V) (_ : @IsCancelMul V inst.toMul) (Q : Set V) (emb : Q ↪ A),
        @Subsemigroup.closure V inst.toMul Q = ⊤ ∧
        G = @generalizedCayleyGraph V inst.toMul Q A emb) ↔
      G.IsDeterministic ∧
      G.IsCoDeterministic ∧
      ∃ i : G.labels ↪ G.vertices,
        G.IsAccessibleFrom (Set.range (fun a ↦ (i a).1)) ∧
        (∀ (a b c : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a).1 u m ∧ G.StepWord (i b).1 v m) ↔
          G.HasConfluentWord (i c).1 (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
        (∀ a b : G.labels, ∃ m : V, G.Edge (i a).1 b.1 m ∧ G.Edge (i b).1 a.1 m) := by
  rw [cancelCommSemigroup_cayley_iff]
  exact ⟨fun ⟨hdet, hcodet, i, hacc, hiff, hcomm⟩ ↦
      ⟨hdet, hcodet, toVerticesEmb hG i, hacc, hiff, hcomm⟩,
    fun ⟨hdet, hcodet, i, hacc, hiff, hcomm⟩ ↦
      ⟨hdet, hcodet, ofVerticesEmb i, hacc, hiff, hcomm⟩⟩

end TheoremCancelSemigroup

section TheoremSemilattice

/-- A graph `G` is a Cayley graph of a semilattice iff it satisfies `commSemigroup_cayley_iff`
together with `i a →^u s ⇒ s →^{au} s` for all `s : V`, `a : G.labels`, and `u : FreeMonoid A`. -/
theorem semilattice_cayley_iff {V : Type u} {A : Type v} (G : LabeledGraph V A) :
    G.IsCayleyGraphOfSemilattice ↔
      G.IsDeterministic ∧
      ∃ i : G.labels ↪ V,
        G.IsAccessibleFrom (Set.range i) ∧
        (∀ (s : V) (a b : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a) u m ∧ G.StepWord (i b) v m) →
          G.HasConfluentWord s (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
        (∀ a b : G.labels, ∃ m : V, G.Edge (i a) b.1 m ∧ G.Edge (i b) a.1 m) ∧
        (∀ (s : V) (a : G.labels) (u : FreeMonoid A),
          G.StepWord (i a) u s → G.StepWord s (FreeMonoid.of a.1 * u) s) := by
  rw [isCayleyGraphOfSemilattice_iff]
  by_cases hV : _root_.IsEmpty V
  · obtain ⟨S, _, Q, emb, hsem, hgen, hG⟩ := isEmpty_semigroup_witness G hV
    obtain ⟨hdet, _, i, hacc, hconf, _, hcomm, hidem⟩ := isEmpty_cayley_props G hV
    exact ⟨fun _ ↦ ⟨hdet, i, hacc, hconf, hcomm, hidem⟩, fun _ ↦ ⟨S, Q, emb, hsem, hgen, hG⟩⟩
  · rw [not_isEmpty_iff] at hV; constructor
    · rintro ⟨inst, Q, emb, hsem, hgen, rfl⟩
      refine ⟨generalizedCayleyGraph_isDeterministic V Q emb, cayleyLabelInj Q emb,
        cayleyLabelInj_isAccessibleFrom Q emb (nonempty_of_closure_eq_top hgen) hgen,
        fun s a b u v h ↦ cayleyLabelInj_confluent Q emb s a b u v h,
        cayleyLabelInj_comm_edges Q emb, fun s a u hstep ↦ ?_⟩
      have hss := stepWord_of_cayleyLabelInj Q emb hstep s
      rwa [(@isSemilattice_iff V inst).mp hsem s] at hss
    · rintro ⟨hdet, i, hacc, hconf, hcomm_edge, hidem⟩
      let S := pathCommSemigroup hdet (extRootGraph_isDeterministic i hdet)
        (extRootGraph_isRoot_none hacc) (extRootGraph_isPropagatingVertex_none hconf) hcomm_edge
      refine ⟨S, Set.range i, pathSemigroupEmb i, (@isSemilattice_iff V S).mpr fun s ↦ ?_,
        pathSemigroup_props G i _ _ _ hacc⟩
      obtain ⟨_, ⟨a, rfl⟩, hrs⟩ := (G.isAccessibleFrom_iff (Set.range i)).mp hacc s
      obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable hrs
      refine Option.some.inj <| ?_
      change some (pathSemigroupMul G i _ _ _ s s) = some s
      rw [pathSemigroupMul_some]
      exact pathProduct_eq_of_stepWord (extRootGraph G i) none _ _ _
        ((extRootGraph_stepWord_none_of_mul G i a.1 u (some s)).mpr ⟨a.2, s, rfl, hu⟩)
        ((extRootGraph_stepWord_some_some G i s s _).mpr (hidem s a u hu))

/-- Caucal-graph (`V = V_G`) version of `semilattice_cayley_iff`. -/
theorem semilattice_cayley_caucal_iff {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hG : G.IsCaucalGraph) :
    G.IsCayleyGraphOfSemilattice ↔
      G.IsDeterministic ∧
      ∃ i : G.labels ↪ G.vertices,
        G.IsAccessibleFrom (Set.range (fun a ↦ (i a).1)) ∧
        (∀ (s : G.vertices) (a b : G.labels) (u v : FreeMonoid A),
          (∃ m : V, G.StepWord (i a).1 u m ∧ G.StepWord (i b).1 v m) →
          G.HasConfluentWord s.1 (FreeMonoid.of a.1 * u) (FreeMonoid.of b.1 * v)) ∧
        (∀ a b : G.labels, ∃ m : V, G.Edge (i a).1 b.1 m ∧ G.Edge (i b).1 a.1 m) ∧
        (∀ (s : G.vertices) (a : G.labels) (u : FreeMonoid A),
          G.StepWord (i a).1 u s.1 → G.StepWord s.1 (FreeMonoid.of a.1 * u) s.1) := by
  have hno := G.noIsolated_iff.mp (G.isCaucalGraph_iff.mp hG).1; rw [semilattice_cayley_iff]
  exact ⟨fun ⟨hdet, i, hacc, hconf, hcomm, hidem⟩ ↦
      ⟨hdet, toVerticesEmb hG i, hacc, fun s ↦ hconf s.1, hcomm, fun s ↦ hidem s.1⟩,
    fun ⟨hdet, i, hacc, hconf, hcomm, hidem⟩ ↦
      ⟨hdet, ofVerticesEmb i, hacc, fun s ↦ hconf ⟨s, hno s⟩, hcomm, fun s ↦ hidem ⟨s, hno s⟩⟩⟩

end TheoremSemilattice

end Papers.arxiv_1903_06521
