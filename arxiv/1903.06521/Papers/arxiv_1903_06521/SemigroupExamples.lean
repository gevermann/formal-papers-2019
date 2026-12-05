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
public import Papers.arxiv_1903_06521.Magmas

/-!
# Cayley Graphs of Semigroups: Propagation and Worked Examples

This module formalizes `Fact Cancel` and the worked semigroup and semilattice examples from
Section 6 (*Cayley graphs of semigroups and semilattices*) of Didier Caucal,
*On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`), under standard Lean
axioms: `Fact Cancel` (`generalizedCayleyGraph_semigroup_isPropagating`),
`Fact CommutativeSemigroup`, the two-semiline graphs `G_a` and `G_a ∪ G_b` on `ℤ \ {0}`, the
cancellative commutative semigroup `(ℕ × ℕ, *)`, and the 3-element semilattice `example14`.

## Main declarations

- `generalizedCayleyGraph_semigroup_isPropagating`, `cayleyGraph_semigroup_isPropagating`,
  `generalizedCayleyGraph_commSemigroup_isCommutative`
- `gaGraph`, `gaGraph_isCaucalGraph`, `gaGraph_not_isCayleyGraphOfSemigroup`,
  `gaGraph_isGeneralizedCayleyGraph_of_monoid`, `gaUbGraph`, `gaUbMulVal`, `gaUbSemigroup`,
  `gaUbSemigroup_not_comm`, `gaUbSemigroup_closure_eq_top`,
  `gaUbGraph_eq_generalizedCayleyGraph`, `gaUbGraph_isCayleyGraphOfSemigroup`
- `natProdGraph`, `natProdCommSemigroup`, `natProdCommSemigroup_isCancelMul`,
  `natProdCommSemigroup_closure_eq_top`, `natProdGraph_eq_generalizedCayleyGraph`,
  `natProdGraph_isCayleyGraphOfSemigroup`, `natProdGraph_properties`
- `Example14Vertex`, `Example14Label`, `example14Target`, `example14Graph`, `example14Mul`,
  `example14CommSemigroup`, `example14CommSemigroup_isSemilattice`,
  `example14CommSemigroup_closure_eq_top`, `example14Graph_eq_generalizedCayleyGraph`,
  `example14Graph_isCayleyGraphOfSemilattice`, `example14Graph_isDeterministic_isCommutative`

## Source correspondence

- Section 5 (`cayleyter.tex`, lines 1373–1386):
  `generalizedCayleyGraph_commSemigroup_isCommutative` (`Fact \ref{CommutativeSemigroup}`).
- Section 6 (`cayleyter.tex`, lines 1726–1755): `gaGraph`, `gaGraph_not_isCayleyGraphOfSemigroup`,
  `gaGraph_isGeneralizedCayleyGraph_of_monoid`, `gaUbGraph`, `gaUbSemigroup`,
  `gaUbGraph_isCayleyGraphOfSemigroup`,
  `generalizedCayleyGraph_semigroup_isPropagating` (`Fact \ref{Cancel}`).
- Section 6 (`cayleyter.tex`, lines 1814–1823): `natProdGraph`, `natProdCommSemigroup`,
  `natProdCommSemigroup_isCancelMul`, `natProdGraph_isCayleyGraphOfSemigroup`.
- Section 6 (`cayleyter.tex`, lines 1860–1880, Figure `example14.eps`):
  `Example14Vertex`, `Example14Label`, `example14Graph`, `example14CommSemigroup`,
  `example14CommSemigroup_isSemilattice`, `example14Graph_isCayleyGraphOfSemilattice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

universe u v

private theorem cayleyGraph_eq (M : Type u) [Mul M] (Q : Set M) :
    cayleyGraph M Q = generalizedCayleyGraph M Q ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext p q t; simp

/-! ### Propagation and commutativity for generalized Cayley graphs of semigroups -/

section SemigroupFacts

private theorem stepWord_generalizedCayleyGraph_of_ne_one {M : Type u} [Semigroup M]
    (Q : Set M) {A : Type v} (emb : Q ↪ A) {s t : M} {u : FreeMonoid A} (hu : u ≠ 1)
    (h : (generalizedCayleyGraph M Q emb).StepWord s u t) :
    ∃ g : M, (∀ s' : M, (generalizedCayleyGraph M Q emb).StepWord s' u (s' * g)) ∧ t = s * g := by
  induction u using FreeMonoid.inductionOn' generalizing s t with
  | one => exact absurd rfl hu
  | of_mul a u ih =>
    rw [stepWord_of_mul] at h; obtain ⟨x, hx, hxt⟩ := h
    rw [generalizedCayleyGraph_edge] at hx; obtain ⟨q, rfl, rfl⟩ := hx
    by_cases hu' : u = 1
    · subst hu'; rw [stepWord_one] at hxt; subst hxt
      refine ⟨q.1, fun s' ↦ ?_, rfl⟩
      rw [mul_one, stepWord_of, generalizedCayleyGraph_edge]; exact ⟨q, rfl, rfl⟩
    · obtain ⟨g', hg', htg⟩ := ih hu' hxt
      refine ⟨q.1 * g', fun s' ↦ ?_, htg.trans (mul_assoc s q.1 g')⟩
      rw [stepWord_of_mul]
      refine ⟨s' * q.1, (generalizedCayleyGraph_edge M Q emb s' (emb q) (s' * q.1)).mpr
        ⟨q, rfl, rfl⟩, ?_⟩
      simpa [mul_assoc] using hg' (s' * q.1)

private theorem hasConfluentWord_symm {V : Type u} {A : Type v} {G : LabeledGraph V A}
    {s : V} {u v : FreeMonoid A} (h : G.HasConfluentWord s u v) : G.HasConfluentWord s v u := by
  rw [hasConfluentWord_iff] at h ⊢; obtain ⟨m, hm⟩ := h; rw [confluentWord_iff] at hm
  exact ⟨m, (confluentWord_iff _ _ _ _ _).mpr ⟨hm.2, hm.1⟩⟩

private theorem generalizedCayleyGraph_cancel_confluent_one {M : Type u} [Semigroup M]
    [IsCancelMul M] (Q : Set M) {A : Type v} (emb : Q ↪ A) {s t : M} {v : FreeMonoid A}
    (hv : v ≠ 1) (h : (generalizedCayleyGraph M Q emb).HasConfluentWord s 1 v) :
    (generalizedCayleyGraph M Q emb).HasConfluentWord t 1 v := by
  rw [hasConfluentWord_iff] at h ⊢; obtain ⟨m, hm⟩ := h
  obtain ⟨hm1, hmv⟩ := (confluentWord_iff _ _ _ _ _).mp hm
  rw [stepWord_one] at hm1; subst hm1
  obtain ⟨g, hg, hsg⟩ := stepWord_generalizedCayleyGraph_of_ne_one Q emb hv hmv
  have hss : s * s = s * (g * s) := by calc
    s * s = (s * g) * s := by nth_rw 1 [hsg]
    _ = s * (g * s) := mul_assoc s g s
  have htg : t = t * g := mul_right_cancel (by rw [mul_assoc, ← mul_left_cancel hss])
  refine ⟨t, (confluentWord_iff _ _ _ _ _).mpr ⟨(stepWord_one _ _ _).mpr rfl, ?_⟩⟩
  conv_rhs => rw [htg]
  exact hg t

/-- Every generalized Cayley graph of a cancellative semigroup is propagating. -/
theorem generalizedCayleyGraph_semigroup_isPropagating (M : Type u) [Semigroup M] [IsCancelMul M]
    (Q : Set M) {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsPropagating := by
  rw [isPropagating_iff]; intro s; rw [isPropagatingVertex_iff]; intro u v huv t
  by_cases hu : u = 1 <;> by_cases hv : v = 1
  · subst hu; subst hv
    exact (hasConfluentWord_iff _ _ _ _).mpr ⟨t, (confluentWord_iff _ _ _ _ _).mpr
      ⟨(stepWord_one _ _ _).mpr rfl, (stepWord_one _ _ _).mpr rfl⟩⟩
  · subst hu; exact generalizedCayleyGraph_cancel_confluent_one Q emb hv huv
  · subst hv
    exact hasConfluentWord_symm
      (generalizedCayleyGraph_cancel_confluent_one Q emb hu (hasConfluentWord_symm huv))
  · rw [hasConfluentWord_iff] at huv ⊢; obtain ⟨m, hm⟩ := huv
    obtain ⟨hmu, hmv⟩ := (confluentWord_iff _ _ _ _ _).mp hm
    obtain ⟨g₁, hg₁, hmg₁⟩ := stepWord_generalizedCayleyGraph_of_ne_one Q emb hu hmu
    obtain ⟨g₂, hg₂, hmg₂⟩ := stepWord_generalizedCayleyGraph_of_ne_one Q emb hv hmv
    have hg : g₁ = g₂ := mul_left_cancel (hmg₁.symm.trans hmg₂)
    exact ⟨t * g₁, (confluentWord_iff _ _ _ _ _).mpr ⟨hg₁ t, by rw [hg]; exact hg₂ t⟩⟩

/-- Every unencoded generalized Cayley graph of a cancellative semigroup is propagating. -/
theorem cayleyGraph_semigroup_isPropagating (M : Type u) [Semigroup M] [IsCancelMul M]
    (Q : Set M) : (cayleyGraph M Q).IsPropagating := by
  rw [cayleyGraph_eq]; exact generalizedCayleyGraph_semigroup_isPropagating M Q _

/-- Every generalized Cayley graph of a commutative semigroup is commutative. -/
theorem generalizedCayleyGraph_commSemigroup_isCommutative (M : Type u) [CommSemigroup M]
    (Q : Set M) {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsCommutative := by
  have hcongr : ∀ {u v : FreeMonoid A}, CommCongr u v →
      ∀ s t : M, (generalizedCayleyGraph M Q emb).StepWord s u t ↔
        (generalizedCayleyGraph M Q emb).StepWord s v t := by
    intro u v huv; rw [commCongr_iff] at huv
    induction huv with
    | rel x y hxy =>
      obtain ⟨w₁, w₂, a, b, rfl, rfl⟩ := (commStep_iff x y).mp hxy
      intro s t; simp only [stepWord_mul, stepWord_of, generalizedCayleyGraph_edge]
      constructor
      · rintro ⟨z, ⟨_, ⟨x₁, hsx₁, q₁, rfl, rfl⟩, q₂, rfl, hq₂⟩, hzt⟩
        exact ⟨z, ⟨x₁ * q₂.1, ⟨x₁, hsx₁, q₂, rfl, rfl⟩, q₁, rfl,
          by rw [← hq₂, mul_assoc, mul_comm q₂.1 q₁.1, ← mul_assoc]⟩, hzt⟩
      · rintro ⟨z, ⟨_, ⟨x₁, hsx₁, q₂, rfl, rfl⟩, q₁, rfl, hq₁⟩, hzt⟩
        exact ⟨z, ⟨x₁ * q₁.1, ⟨x₁, hsx₁, q₁, rfl, rfl⟩, q₂, rfl,
          by rw [← hq₁, mul_assoc, mul_comm q₁.1 q₂.1, ← mul_assoc]⟩, hzt⟩
    | refl _ => intro _ _; exact Iff.rfl
    | symm _ _ _ ih => intro s t; exact (ih s t).symm
    | trans _ _ _ _ _ ih₁ ih₂ => intro s t; exact (ih₁ s t).trans (ih₂ s t)
  rw [isCommutative_iff]; intro r; rw [isCommutativeVertex_iff]; intro s u v hru huv
  exact (hcongr huv r s).mp hru

end SemigroupFacts

/-! ### Two semilines `G_a` and `G_a ∪ G_b` on `ℤ \ {0}` -/

section TwoSemilines

/-- The two-semiline labeled graph `G_a` on `ℤ \ {0}`, mapping `n` to `n + 1` for `n > 0` and
`n` to `n - 1` for `n < 0` along the unique label `()`. -/
def gaGraph : LabeledGraph { n : ℤ // n ≠ 0 } Unit where
  layer _ := { Adj m n := (0 < m.1 ∧ n.1 = m.1 + 1) ∨ (m.1 < 0 ∧ n.1 = m.1 - 1) }

/-- Edge characterization for `gaGraph`. -/
@[simp]
theorem gaGraph_edge (m n : { n : ℤ // n ≠ 0 }) (a : Unit) :
    gaGraph.Edge m a n ↔ (0 < m.1 ∧ n.1 = m.1 + 1) ∨ (m.1 < 0 ∧ n.1 = m.1 - 1) := Iff.rfl

/-- `gaGraph` is a non-empty graph with no isolated vertices. -/
theorem gaGraph_isCaucalGraph : gaGraph.IsCaucalGraph := by
  rw [isCaucalGraph_iff, noIsolated_iff, nonempty_iff]
  refine ⟨fun m ↦ (gaGraph.mem_vertices_iff m).mpr ?_,
    ⟨1, one_ne_zero⟩, (), ⟨2, by decide⟩, Or.inl ⟨by decide, rfl⟩⟩
  by_cases hm : 0 < m.1
  · exact ⟨(), ⟨m.1 + 1, by omega⟩, Or.inl (Or.inl ⟨hm, rfl⟩)⟩
  · exact ⟨(), ⟨m.1 - 1, by omega⟩, Or.inl (Or.inr ⟨lt_of_le_of_ne (not_lt.mp hm) m.2, rfl⟩)⟩

private theorem gaGraph_reachable_sign {m n : { n : ℤ // n ≠ 0 }} (h : gaGraph.Reachable m n) :
    (0 < m.1 ∧ 0 < n.1) ∨ (m.1 < 0 ∧ n.1 < 0) := by
  rw [reachable_iff] at h
  induction h with
  | refl =>
    rcases lt_trichotomy m.1 0 with hm | hm | hm
    · exact Or.inr ⟨hm, hm⟩
    · exact absurd hm m.2
    · exact Or.inl ⟨hm, hm⟩
  | @tail b c _ hbc ih =>
    obtain ⟨_, hbc'⟩ := (gaGraph.unlabeledAdj_iff b c).mp hbc
    rcases ih with ⟨hm, hb⟩ | ⟨hm, hb⟩
    · rcases hbc' with ⟨_, hcb⟩ | ⟨hb', _⟩ <;> [exact Or.inl ⟨hm, by omega⟩; omega]
    · rcases hbc' with ⟨hb', _⟩ | ⟨_, hcb⟩ <;> [omega; exact Or.inr ⟨hm, by omega⟩]

/-- `gaGraph` is not a Cayley graph of any semigroup. -/
theorem gaGraph_not_isCayleyGraphOfSemigroup : ¬ gaGraph.IsCayleyGraphOfSemigroup := by
  rw [isCayleyGraphOfSemigroup_iff]; rintro ⟨inst, Q, emb, hQ, hG⟩
  have hmem : ∀ z : { n : ℤ // n ≠ 0 }, z ∈ @Subsemigroup.closure _ inst.toMul Q := fun z ↦ by
    rw [hQ]; trivial
  obtain ⟨q₀, hq₀⟩ : Q.Nonempty := @Subsemigroup.closure_induction _ inst.toMul Q
    (fun _ _ ↦ Q.Nonempty) (fun x hx ↦ ⟨x, hx⟩) (fun _ _ _ _ h _ ↦ h) _ (hmem ⟨1, one_ne_zero⟩)
  have huniq : ∀ q ∈ Q, q = q₀ := fun q hq ↦
    congrArg Subtype.val (emb.injective (Subsingleton.elim (emb ⟨q, hq⟩) (emb ⟨q₀, hq₀⟩)))
  have hstep : ∀ y ∈ @Subsemigroup.closure _ inst.toMul Q, ∀ x : { n : ℤ // n ≠ 0 },
      gaGraph.Reachable x (@HMul.hMul _ _ _ (@instHMul _ inst.toMul) x y) := fun y hy ↦
    @Subsemigroup.closure_induction _ inst.toMul Q (fun y _ ↦ ∀ x : { n : ℤ // n ≠ 0 },
        gaGraph.Reachable x (@HMul.hMul _ _ _ (@instHMul _ inst.toMul) x y))
      (fun q hq x ↦ (gaGraph.reachable_iff _ _).mpr (Relation.ReflTransGen.single (by
        rw [hG, unlabeledAdj_iff]
        exact ⟨emb ⟨q, hq⟩, (generalizedCayleyGraph_edge _ _ _ _ _ _).mpr ⟨⟨q, hq⟩, rfl, rfl⟩⟩)))
      (fun a b _ _ iha ihb x ↦ by
        have ha := (gaGraph.reachable_iff _ _).mp (iha x)
        have hb := (gaGraph.reachable_iff _ _).mp
          (ihb (@HMul.hMul _ _ _ (@instHMul _ inst.toMul) x a))
        rw [gaGraph.reachable_iff, (@mul_assoc _ inst x a b).symm]; exact ha.trans hb) y hy
  have hreach : ∀ z ∈ @Subsemigroup.closure _ inst.toMul Q, gaGraph.Reachable q₀ z := fun z hz ↦
    @Subsemigroup.closure_induction _ inst.toMul Q (fun z _ ↦ gaGraph.Reachable q₀ z)
      (fun q hq ↦ by rw [huniq q hq]; exact gaGraph.reachable_refl q₀)
      (fun a b _ hb iha _ ↦ (gaGraph.reachable_iff _ _).mpr
        (((gaGraph.reachable_iff _ _).mp iha).trans ((gaGraph.reachable_iff _ _).mp
          (hstep b hb a)))) z hz
  have h1 := gaGraph_reachable_sign (hreach ⟨1, one_ne_zero⟩ (hmem _))
  have hm1 := gaGraph_reachable_sign (hreach ⟨-1, by decide⟩ (hmem _))
  dsimp only at h1 hm1; omega

private def gaMonoidVal (m n : { n : ℤ // n ≠ 0 }) : ℤ :=
  if 0 < m.1 then (if 0 < n.1 then m.1 + n.1 - 1 else n.1 - m.1 + 1)
  else (if 0 < n.1 then m.1 - n.1 + 1 else m.1 + n.1 + 1)

private theorem gaMonoidVal_ne_zero (m n : { n : ℤ // n ≠ 0 }) : gaMonoidVal m n ≠ 0 := by
  have hm := m.2; have hn := n.2; dsimp only [gaMonoidVal]; split_ifs <;> omega

@[instance_reducible]
private def gaMonoid : Monoid { n : ℤ // n ≠ 0 } where
  mul m n := ⟨gaMonoidVal m n, gaMonoidVal_ne_zero m n⟩
  one := ⟨1, one_ne_zero⟩
  mul_assoc a b c := Subtype.ext <| by
    have ha := a.2; have hb := b.2; have hc := c.2
    change gaMonoidVal ⟨gaMonoidVal a b, _⟩ c = gaMonoidVal a ⟨gaMonoidVal b c, _⟩
    dsimp only [gaMonoidVal]; split_ifs <;> omega
  one_mul a := Subtype.ext <| by
    have ha := a.2; change gaMonoidVal ⟨1, _⟩ a = a.1; dsimp only [gaMonoidVal]; split_ifs <;> omega
  mul_one a := Subtype.ext <| by
    have ha := a.2; change gaMonoidVal a ⟨1, _⟩ = a.1; dsimp only [gaMonoidVal]; split_ifs <;> omega

/-- `gaGraph` is a generalized Cayley graph of a monoid on `ℤ \ {0}`. -/
theorem gaGraph_isGeneralizedCayleyGraph_of_monoid :
    ∃ (inst : Monoid { n : ℤ // n ≠ 0 }) (Q : Set { n : ℤ // n ≠ 0 }) (emb : Q ↪ Unit),
      gaGraph = @generalizedCayleyGraph { n : ℤ // n ≠ 0 } inst.toMul Q Unit emb := by
  let q₂ : { n : ℤ // n ≠ 0 } := ⟨2, by decide⟩
  let emb : ({q₂} : Set { n : ℤ // n ≠ 0 }) ↪ Unit := ⟨fun _ ↦ (), fun x y _ ↦
    Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm)⟩
  refine ⟨gaMonoid, {q₂}, emb, ?_⟩
  ext m a n; rw [gaGraph_edge, @generalizedCayleyGraph_edge _ gaMonoid.toMul]
  constructor
  · rintro (⟨hm, hn⟩ | ⟨hm, hn⟩) <;>
      refine ⟨⟨q₂, Set.mem_singleton q₂⟩, Subsingleton.elim _ _, Subtype.ext ?_⟩ <;>
      · change gaMonoidVal m q₂ = n.1; dsimp only [gaMonoidVal, q₂]; split_ifs <;> omega
  · rintro ⟨q, _, hmul⟩
    have hval := congrArg Subtype.val hmul; change gaMonoidVal m q.1 = n.1 at hval
    rw [Set.mem_singleton_iff.mp q.2] at hval; dsimp only [gaMonoidVal, q₂] at hval
    simp only [show (0 : ℤ) < 2 by decide, ↓reduceIte] at hval
    by_cases hm : 0 < m.1
    · exact Or.inl ⟨hm, by simp only [hm, ↓reduceIte] at hval; omega⟩
    · exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp hm) m.2, by simp only [hm, ↓reduceIte] at hval; omega⟩

/-- The two-semiline two-label graph `G_a ∪ G_b` on `ℤ \ {0}`, with `false` encoding `a` and
`true` encoding `b`. -/
def gaUbGraph : LabeledGraph { n : ℤ // n ≠ 0 } Bool where
  layer _ := { Adj m n := (0 < m.1 ∧ n.1 = m.1 + 1) ∨ (m.1 < 0 ∧ n.1 = m.1 - 1) }

/-- Edge characterization for `gaUbGraph`. -/
@[simp]
theorem gaUbGraph_edge (m n : { n : ℤ // n ≠ 0 }) (b : Bool) :
    gaUbGraph.Edge m b n ↔ (0 < m.1 ∧ n.1 = m.1 + 1) ∨ (m.1 < 0 ∧ n.1 = m.1 - 1) := Iff.rfl

/-- `gaUbGraph` is a non-empty graph with no isolated vertices. -/
theorem gaUbGraph_isCaucalGraph : gaUbGraph.IsCaucalGraph := by
  rw [isCaucalGraph_iff, noIsolated_iff, nonempty_iff]
  refine ⟨fun m ↦ (gaUbGraph.mem_vertices_iff m).mpr ?_,
    ⟨1, one_ne_zero⟩, false, ⟨2, by decide⟩, Or.inl ⟨by decide, rfl⟩⟩
  by_cases hm : 0 < m.1
  · exact ⟨false, ⟨m.1 + 1, by omega⟩, Or.inl (Or.inl ⟨hm, rfl⟩)⟩
  · exact ⟨false, ⟨m.1 - 1, by omega⟩, Or.inl (Or.inr ⟨lt_of_le_of_ne (not_lt.mp hm) m.2, rfl⟩)⟩

/-- Coordinate formula for multiplication `m + sgn(m) * |n|` on `ℤ \ {0}`. -/
def gaUbMulVal (m n : { n : ℤ // n ≠ 0 }) : ℤ :=
  if 0 < m.1 then m.1 + (if 0 < n.1 then n.1 else -n.1)
  else m.1 - (if 0 < n.1 then n.1 else -n.1)

/-- `gaUbMulVal m n` is nonzero whenever `m` and `n` are nonzero. -/
theorem gaUbMulVal_ne_zero (m n : { n : ℤ // n ≠ 0 }) : gaUbMulVal m n ≠ 0 := by
  have hm := m.2; have hn := n.2; dsimp only [gaUbMulVal]; split_ifs <;> omega

/-- Non-commutative semigroup structure on `ℤ \ {0}` with `m * n = m + sgn(m) * |n|`. -/
@[expose, instance_reducible]
def gaUbSemigroup : Semigroup { n : ℤ // n ≠ 0 } where
  mul m n := ⟨gaUbMulVal m n, gaUbMulVal_ne_zero m n⟩
  mul_assoc a b c := Subtype.ext <| by
    have ha := a.2; have hb := b.2; have hc := c.2
    change gaUbMulVal ⟨gaUbMulVal a b, _⟩ c = gaUbMulVal a ⟨gaUbMulVal b c, _⟩
    dsimp only [gaUbMulVal]; split_ifs <;> omega

/-- Explicit coordinate formula for multiplication in `gaUbSemigroup`. -/
@[simp]
theorem gaUbSemigroup_mul_val (m n : { n : ℤ // n ≠ 0 }) :
    (@HMul.hMul _ _ _ (@instHMul _ gaUbSemigroup.toMul) m n).1 = gaUbMulVal m n := rfl

/-- `gaUbSemigroup` is non-commutative: `1 * (-1) ≠ (-1) * 1`. -/
theorem gaUbSemigroup_not_comm :
    @HMul.hMul _ _ _ (@instHMul _ gaUbSemigroup.toMul) ⟨1, one_ne_zero⟩ ⟨-1, by decide⟩ ≠
      @HMul.hMul _ _ _ (@instHMul _ gaUbSemigroup.toMul) ⟨-1, by decide⟩ ⟨1, one_ne_zero⟩ := by
  intro h; have hv := congrArg Subtype.val h; simp only [gaUbSemigroup_mul_val, gaUbMulVal] at hv
  omega

/-- `{1, -1}` generates `ℤ \ {0}` under `gaUbSemigroup`. -/
theorem gaUbSemigroup_closure_eq_top :
    @Subsemigroup.closure _ gaUbSemigroup.toMul
      ({⟨1, one_ne_zero⟩, ⟨-1, by decide⟩} : Set { n : ℤ // n ≠ 0 }) = ⊤ := by
  rw [eq_top_iff]; intro m _
  let S : Set { n : ℤ // n ≠ 0 } := {⟨1, one_ne_zero⟩, ⟨-1, by decide⟩}
  have h1 : (⟨1, one_ne_zero⟩ : { n : ℤ // n ≠ 0 }) ∈
      @Subsemigroup.closure _ gaUbSemigroup.toMul S :=
    @Subsemigroup.subset_closure _ gaUbSemigroup.toMul _ _ (Or.inl rfl)
  have hm1 : (⟨-1, by decide⟩ : { n : ℤ // n ≠ 0 }) ∈
      @Subsemigroup.closure _ gaUbSemigroup.toMul S :=
    @Subsemigroup.subset_closure _ gaUbSemigroup.toMul _ _ (Or.inr rfl)
  have hpow : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ),
      (⟨s * ((k : ℤ) + 1), by rcases hs with rfl | rfl <;> omega⟩ : { n : ℤ // n ≠ 0 }) ∈
        @Subsemigroup.closure _ gaUbSemigroup.toMul S := by
    intro s hs k; induction k with
    | zero => rcases hs with rfl | rfl <;> [simpa using h1; simpa using hm1]
    | succ k ih =>
      have hmul : (@HMul.hMul _ _ _ (@instHMul _ gaUbSemigroup.toMul)
          ⟨s * ((k : ℤ) + 1), by rcases hs with rfl | rfl <;> omega⟩ ⟨1, one_ne_zero⟩) =
          ⟨s * (((k + 1 : ℕ) : ℤ) + 1), by rcases hs with rfl | rfl <;> omega⟩ := by
        apply Subtype.ext; simp only [gaUbSemigroup_mul_val, gaUbMulVal]
        rcases hs with rfl | rfl <;> split_ifs <;> omega
      rw [← hmul]; exact @Subsemigroup.mul_mem _ gaUbSemigroup.toMul _ _ _ ih h1
  rcases lt_trichotomy m.1 0 with hm | hm | hm
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m.1 - 1 by omega)
    rw [show m = ⟨(-1) * ((k : ℤ) + 1), by omega⟩ from Subtype.ext (by dsimp only; omega)]
    exact hpow (-1) (Or.inr rfl) k
  · exact absurd hm m.2
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m.1 - 1 by omega)
    rw [show m = ⟨1 * ((k : ℤ) + 1), by omega⟩ from Subtype.ext (by dsimp only; omega)]
    exact hpow 1 (Or.inl rfl) k

/-- `gaUbGraph` equals the generalized Cayley graph of `gaUbSemigroup` with generators `{1, -1}`
labeled by `1 ↦ false` (`a`) and `-1 ↦ true` (`b`). -/
theorem gaUbGraph_eq_generalizedCayleyGraph :
    ∃ emb : ({⟨1, one_ne_zero⟩, ⟨-1, by decide⟩} : Set { n : ℤ // n ≠ 0 }) ↪ Bool,
      gaUbGraph = @generalizedCayleyGraph { n : ℤ // n ≠ 0 } gaUbSemigroup.toMul
        {⟨1, one_ne_zero⟩, ⟨-1, by decide⟩} Bool emb := by
  let Q : Set { n : ℤ // n ≠ 0 } := {⟨1, one_ne_zero⟩, ⟨-1, by decide⟩}
  let emb : Q ↪ Bool := ⟨fun q ↦ if q.1.1 = 1 then false else true, fun x y hxy ↦ by
    apply Subtype.ext; apply Subtype.ext
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · rw [hx, hy]
    · simp [congrArg Subtype.val hx, congrArg Subtype.val (Set.mem_singleton_iff.mp hy)] at hxy
    · simp [congrArg Subtype.val (Set.mem_singleton_iff.mp hx), congrArg Subtype.val hy] at hxy
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]⟩
  refine ⟨emb, ?_⟩
  ext m b n; rw [gaUbGraph_edge, @generalizedCayleyGraph_edge _ gaUbSemigroup.toMul]
  constructor
  · rintro (⟨hm, hn⟩ | ⟨hm, hn⟩) <;> cases b <;>
      [refine ⟨⟨⟨1, one_ne_zero⟩, Or.inl rfl⟩, rfl, Subtype.ext ?_⟩;
       refine ⟨⟨⟨-1, by decide⟩, Or.inr rfl⟩, rfl, Subtype.ext ?_⟩;
       refine ⟨⟨⟨1, one_ne_zero⟩, Or.inl rfl⟩, rfl, Subtype.ext ?_⟩;
       refine ⟨⟨⟨-1, by decide⟩, Or.inr rfl⟩, rfl, Subtype.ext ?_⟩] <;>
      · simp only [gaUbSemigroup_mul_val, gaUbMulVal]; split_ifs <;> omega
  · rintro ⟨q, _, hmul⟩
    have hval := congrArg Subtype.val hmul; simp only [gaUbSemigroup_mul_val, gaUbMulVal] at hval
    have hqval : q.1.1 = 1 ∨ q.1.1 = -1 := by
      rcases q.2 with hq | hq <;> [exact Or.inl (congrArg Subtype.val hq);
        exact Or.inr (congrArg Subtype.val (Set.mem_singleton_iff.mp hq))]
    by_cases hm : 0 < m.1
    · rcases hqval with hq | hq <;> rw [hq] at hval <;>
        exact Or.inl ⟨hm, by simp only [hm, ↓reduceIte] at hval; split_ifs at hval <;> omega⟩
    · rcases hqval with hq | hq <;> rw [hq] at hval <;>
        exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp hm) m.2,
          by simp only [hm, ↓reduceIte] at hval; split_ifs at hval <;> omega⟩

/-- `gaUbGraph` is a Cayley graph of a semigroup. -/
theorem gaUbGraph_isCayleyGraphOfSemigroup : gaUbGraph.IsCayleyGraphOfSemigroup := by
  rw [isCayleyGraphOfSemigroup_iff]
  obtain ⟨emb, hG⟩ := gaUbGraph_eq_generalizedCayleyGraph
  exact ⟨gaUbSemigroup, _, emb, gaUbSemigroup_closure_eq_top, hG⟩

end TwoSemilines

/-! ### Worked example: the cancellative commutative semigroup `ℕ × ℕ` -/

section NatProdExample

/-- The labeled graph on `ℕ × ℕ` with edges `(m, n) →^p (m + p, n + 1)`. -/
def natProdGraph : LabeledGraph (ℕ × ℕ) ℕ where
  layer p := { Adj u v := v = (u.1 + p, u.2 + 1) }

/-- Edge characterization for `natProdGraph`. -/
@[simp]
theorem natProdGraph_edge (u v : ℕ × ℕ) (p : ℕ) :
    natProdGraph.Edge u p v ↔ v = (u.1 + p, u.2 + 1) := Iff.rfl

/-- `natProdGraph` is a non-empty graph with no isolated vertices. -/
theorem natProdGraph_isCaucalGraph : natProdGraph.IsCaucalGraph := by
  rw [isCaucalGraph_iff, noIsolated_iff, nonempty_iff]
  exact ⟨fun u ↦ (natProdGraph.mem_vertices_iff u).mpr ⟨0, (u.1, u.2 + 1), Or.inl rfl⟩,
    ⟨(0, 0), 0, (0, 1), rfl⟩⟩

/-- Commutative semigroup structure on `ℕ × ℕ` with `(m, n) * (p, q) = (m + p, n + q + 1)`. -/
@[expose, instance_reducible]
def natProdCommSemigroup : CommSemigroup (ℕ × ℕ) :=
  let instMul : Mul (ℕ × ℕ) := ⟨fun u v ↦ (u.1 + v.1, u.2 + v.2 + 1)⟩
  let S : Semigroup (ℕ × ℕ) := @Semigroup.mk (ℕ × ℕ) instMul fun a b c ↦
    Prod.ext (Nat.add_assoc _ _ _)
      (by change (a.2 + b.2 + 1) + c.2 + 1 = a.2 + (b.2 + c.2 + 1) + 1; omega)
  @CommSemigroup.mk (ℕ × ℕ) S fun a b ↦
    Prod.ext (Nat.add_comm _ _) (by change a.2 + b.2 + 1 = b.2 + a.2 + 1; omega)

/-- Explicit coordinate formula for multiplication in `natProdCommSemigroup`. -/
@[simp]
theorem natProdCommSemigroup_mul (u v : ℕ × ℕ) :
    @HMul.hMul _ _ _ (@instHMul _ natProdCommSemigroup.toMul) u v =
      (u.1 + v.1, u.2 + v.2 + 1) := rfl

/-- `natProdCommSemigroup` is cancellative. -/
theorem natProdCommSemigroup_isCancelMul : @IsCancelMul (ℕ × ℕ) natProdCommSemigroup.toMul := by
  let _ : Mul (ℕ × ℕ) := natProdCommSemigroup.toMul
  refine { mul_left_cancel := fun a b c h ↦ ?_, mul_right_cancel := fun a b c h ↦ ?_ } <;>
  · have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
    simp only [natProdCommSemigroup_mul] at h₁ h₂; ext <;> omega

/-- `ℕ × {0}` generates `ℕ × ℕ` under `natProdCommSemigroup`. -/
theorem natProdCommSemigroup_closure_eq_top :
    @Subsemigroup.closure (ℕ × ℕ) natProdCommSemigroup.toMul { u : ℕ × ℕ | u.2 = 0 } = ⊤ := by
  rw [eq_top_iff]; rintro ⟨m, n⟩ -
  induction n with
  | zero => exact @Subsemigroup.subset_closure _ natProdCommSemigroup.toMul _ _ rfl
  | succ k ih =>
    have hmem : (m, k + 1) = @HMul.hMul _ _ _ (@instHMul _ natProdCommSemigroup.toMul)
        (m, k) (0, 0) := by simp [natProdCommSemigroup_mul]
    rw [hmem]; exact @Subsemigroup.mul_mem _ natProdCommSemigroup.toMul _ _ _ ih
      (@Subsemigroup.subset_closure _ natProdCommSemigroup.toMul _ _ rfl)

/-- `natProdGraph` equals the generalized Cayley graph of `natProdCommSemigroup` with generators
`ℕ × {0}` embedded via `(p, 0) ↦ p`. -/
theorem natProdGraph_eq_generalizedCayleyGraph :
    ∃ emb : ({ u : ℕ × ℕ | u.2 = 0 } : Set (ℕ × ℕ)) ↪ ℕ,
      natProdGraph = @generalizedCayleyGraph (ℕ × ℕ) natProdCommSemigroup.toMul
        { u : ℕ × ℕ | u.2 = 0 } ℕ emb := by
  let emb : ({ u : ℕ × ℕ | u.2 = 0 } : Set (ℕ × ℕ)) ↪ ℕ :=
    ⟨fun q ↦ q.1.1, fun x y hxy ↦ Subtype.ext (Prod.ext hxy (x.2.trans y.2.symm))⟩
  refine ⟨emb, ?_⟩; ext u p v
  rw [natProdGraph_edge, @generalizedCayleyGraph_edge _ natProdCommSemigroup.toMul]
  constructor
  · intro hv; refine ⟨⟨(p, 0), rfl⟩, rfl, ?_⟩; simp [natProdCommSemigroup_mul, hv]
  · rintro ⟨q, hqp, hv⟩; have hq2 : q.1.2 = 0 := q.2; have hq1 : q.1.1 = p := hqp
    rw [← hv]; ext <;> simp [natProdCommSemigroup_mul, hq1, hq2]

/-- `natProdGraph` is a Cayley graph of a semigroup. -/
theorem natProdGraph_isCayleyGraphOfSemigroup : natProdGraph.IsCayleyGraphOfSemigroup := by
  rw [isCayleyGraphOfSemigroup_iff]; obtain ⟨emb, hG⟩ := natProdGraph_eq_generalizedCayleyGraph
  exact ⟨natProdCommSemigroup.toSemigroup, _, emb, natProdCommSemigroup_closure_eq_top, hG⟩

/-- `natProdGraph` is propagating, commutative, deterministic, and co-deterministic. -/
theorem natProdGraph_properties :
    natProdGraph.IsPropagating ∧ natProdGraph.IsCommutative ∧
      natProdGraph.IsDeterministic ∧ natProdGraph.IsCoDeterministic := by
  obtain ⟨emb, hG⟩ := natProdGraph_eq_generalizedCayleyGraph
  rw [hG]; have hcancel := natProdCommSemigroup_isCancelMul
  exact ⟨@generalizedCayleyGraph_semigroup_isPropagating (ℕ × ℕ) natProdCommSemigroup.toSemigroup
      hcancel _ _ emb,
    @generalizedCayleyGraph_commSemigroup_isCommutative (ℕ × ℕ) natProdCommSemigroup _ _ emb,
    @generalizedCayleyGraph_isDeterministic (ℕ × ℕ) natProdCommSemigroup.toMul _ _ emb,
    @generalizedCayleyGraph_isCoDeterministic (ℕ × ℕ) natProdCommSemigroup.toMul
      hcancel.toIsRightCancelMul _ _ emb⟩

end NatProdExample

/-! ### Worked example: 3-element semilattice (`example14`) -/

section Example14

/-- Vertices of the 3-element semilattice graph (`example14`). -/
inductive Example14Vertex | p | q | r deriving DecidableEq

/-- Edge labels of the 3-element semilattice graph (`example14`). -/
inductive Example14Label | a | b deriving DecidableEq

/-- Transition target function for `example14Graph`. -/
def example14Target : Example14Vertex → Example14Label → Example14Vertex
  | .p, .a => .p | .p, .b => .r | .q, .a => .r
  | .q, .b => .q | .r, .a => .r | .r, .b => .r

/-- The 3-vertex labeled graph `example14`: `p →^a p`, `p →^b r`, `q →^a r`, `q →^b q`,
`r →^a r`, `r →^b r`. -/
def example14Graph : LabeledGraph Example14Vertex Example14Label where
  layer l := { Adj s t := example14Target s l = t }

/-- Edge characterization for `example14Graph`. -/
@[simp]
theorem example14Graph_edge (s t : Example14Vertex) (l : Example14Label) :
    example14Graph.Edge s l t ↔ example14Target s l = t := Iff.rfl

/-- `example14Graph` is a non-empty graph with no isolated vertices. -/
theorem example14Graph_isCaucalGraph : example14Graph.IsCaucalGraph := by
  rw [isCaucalGraph_iff, noIsolated_iff, nonempty_iff]
  exact ⟨fun s ↦ (example14Graph.mem_vertices_iff s).mpr ⟨.a, example14Target s .a, Or.inl rfl⟩,
    ⟨.p, .a, .p, rfl⟩⟩

/-- Multiplication table on `Example14Vertex` for the 3-element semilattice (`example14`). -/
def example14Mul : Example14Vertex → Example14Vertex → Example14Vertex
  | .p, .p => .p | .q, .q => .q | _, _ => .r

/-- Commutative semigroup structure on `{p, q, r}` with `p * p = p`, `q * q = q`, and all other
products equal to `r`. -/
@[expose, instance_reducible]
def example14CommSemigroup : CommSemigroup Example14Vertex where
  mul := example14Mul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

/-- Explicit multiplication characterization for `example14CommSemigroup`. -/
@[simp]
theorem example14CommSemigroup_mul (x y : Example14Vertex) :
    @HMul.hMul _ _ _ (@instHMul _ example14CommSemigroup.toMul) x y = example14Mul x y := rfl

/-- `example14CommSemigroup` is idempotent, hence a semilattice. -/
theorem example14CommSemigroup_isSemilattice :
    @IsSemilattice Example14Vertex example14CommSemigroup := by
  rw [@isSemilattice_iff Example14Vertex example14CommSemigroup]; intro x; cases x <;> rfl

/-- `{p, q}` generates `{p, q, r}` under `example14CommSemigroup`. -/
theorem example14CommSemigroup_closure_eq_top :
    @Subsemigroup.closure Example14Vertex example14CommSemigroup.toMul
      ({Example14Vertex.p, Example14Vertex.q} : Set Example14Vertex) = ⊤ := by
  rw [eq_top_iff]; intro x _; let M := example14CommSemigroup.toMul
  let S : Set Example14Vertex := {.p, .q}
  have hp := @Subsemigroup.subset_closure _ M S _ (Or.inl rfl)
  have hq := @Subsemigroup.subset_closure _ M S _ (Or.inr rfl)
  cases x <;> [exact hp; exact hq; exact @Subsemigroup.mul_mem _ M _ _ _ hp hq]

/-- `example14Graph` equals the generalized Cayley graph of `example14CommSemigroup` with
generators `{p, q}` labeled by `p ↦ a` and `q ↦ b`. -/
theorem example14Graph_eq_generalizedCayleyGraph :
    ∃ emb : ({Example14Vertex.p, Example14Vertex.q} : Set Example14Vertex) ↪ Example14Label,
      example14Graph = @generalizedCayleyGraph Example14Vertex example14CommSemigroup.toMul
        {Example14Vertex.p, Example14Vertex.q} Example14Label emb := by
  let embFun : Example14Vertex → Example14Label | .p => .a | .q => .b | .r => .a
  let emb : ({Example14Vertex.p, Example14Vertex.q} : Set Example14Vertex) ↪ Example14Label :=
    ⟨fun x ↦ embFun x.1, fun x y hxy ↦ by
      apply Subtype.ext; have hx := x.2; have hy := y.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        [exact hx.trans hy.symm; simp [embFun, hx, hy] at hxy;
         simp [embFun, hx, hy] at hxy; exact hx.trans hy.symm]⟩
  refine ⟨emb, ?_⟩
  ext s l t; rw [example14Graph_edge, @generalizedCayleyGraph_edge _ example14CommSemigroup.toMul]
  constructor
  · intro hst; cases l <;>
      [refine ⟨⟨.p, Or.inl rfl⟩, rfl, ?_⟩; refine ⟨⟨.q, Or.inr rfl⟩, rfl, ?_⟩] <;>
      · cases s <;> simpa [example14Target, example14Mul] using hst
  · rintro ⟨⟨x, hx⟩, hxl, hmul⟩; have hmul' : example14Mul s x = t := hmul
    rcases hx with rfl | rfl <;> [have hl : l = .a := hxl.symm; have hl : l = .b := hxl.symm] <;>
      · rw [hl]; cases s <;> simpa [example14Target, example14Mul] using hmul'

/-- `example14Graph` is a Cayley graph of a semilattice (and hence of a semigroup). -/
theorem example14Graph_isCayleyGraphOfSemilattice : example14Graph.IsCayleyGraphOfSemilattice := by
  rw [isCayleyGraphOfSemilattice_iff]
  obtain ⟨emb, hG⟩ := example14Graph_eq_generalizedCayleyGraph
  exact ⟨example14CommSemigroup, _, emb, example14CommSemigroup_isSemilattice,
    example14CommSemigroup_closure_eq_top, hG⟩

/-- `example14Graph` is deterministic and commutative. -/
theorem example14Graph_isDeterministic_isCommutative :
    example14Graph.IsDeterministic ∧ example14Graph.IsCommutative := by
  obtain ⟨emb, hG⟩ := example14Graph_eq_generalizedCayleyGraph; rw [hG]
  exact ⟨@generalizedCayleyGraph_isDeterministic _ example14CommSemigroup.toMul _ _ emb,
    @generalizedCayleyGraph_commSemigroup_isCommutative _ example14CommSemigroup _ _ emb⟩

end Example14

end Papers.arxiv_1903_06521
