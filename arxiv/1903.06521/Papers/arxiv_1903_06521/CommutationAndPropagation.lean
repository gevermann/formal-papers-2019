module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.GraphMorphisms

/-!
# Commutativity, Loop Propagation, and 1-Propagation

This module formalizes the first part of Section 3 of Didier Caucal, *On Cayley graphs of basic
algebraic structures* (`arXiv:1903.06521v1`), under standard Lean axioms:

1. **Path determinism, completeness, and commutativity**:
   - `LabeledGraph.isDeterministic_iff_stepWord`, `LabeledGraph.IsDeterministic.stepWord_unique`,
     `LabeledGraph.isSourceComplete_iff_stepWord`, `LabeledGraph.isTargetComplete_iff_reverse`.
   - `LabeledGraph.isCommutative_iff_locallyCommutative` and
     `LabeledGraph.isLoopPropagating_of_locallyCommutative_oneRoot`.
2. **Path propagation and `1`-propagation**:
   - `LabeledGraph.Hom.map_stepWord`, `LabeledGraph.reachableSubgraph_stepWord_iff`,
     `LabeledGraph.propagating_iff_exists_hom_reachableSubgraph`.
   - `LabeledGraph.isOnePropagatingVertex_of_isPropagatingVertex`,
     `LabeledGraph.isLoopPropagatingVertex_of_isPropagatingVertex`,
     `LabeledGraph.isSourceComplete_of_onePropagating`,
     `LabeledGraph.isOnePropagatingVertex_of_outSimple`,
     `LabeledGraph.isCommutative_of_propagating_locallyCommutative`,
     `LabeledGraph.accessibleIso_iff_confluent`,
     `LabeledGraph.isSourceComplete_of_isOnePropagating`,
     `LabeledGraph.isSimple_of_isOnePropagating_outSimple`, and
     `LabeledGraph.isOnePropagating_of_isSourceComplete_isSimple`.

## Source correspondence

- Section 3 (`cayleyter.tex`, lines 372–601):
  - Global vs. local determinism and completeness (lines 372–398):
    `isDeterministic_iff_stepWord`, `isSourceComplete_iff_stepWord`,
    `isTargetComplete_iff_reverse`.
  - Lemma `\ref{Commutative}` (lines 425–428): `isCommutative_iff_locallyCommutative`.
  - Lemma `\ref{LoopProp}` (lines 453–455): `isLoopPropagating_of_locallyCommutative_oneRoot`.
  - Lemma `\ref{PropagatingReducible}` (lines 496–502):
    `propagating_iff_exists_hom_reachableSubgraph`.
  - Fact `\ref{SourcePropagating}` (lines 529–533):
    `isSourceComplete_of_onePropagating`, `isOnePropagatingVertex_of_outSimple`.
  - Lemma `\ref{CommutativeForward}` (lines 542–546):
    `isCommutative_of_propagating_locallyCommutative`.
  - Lemma `\ref{ForwardTransitive}` (lines 562–567): `accessibleIso_iff_confluent`.
  - Fact `\ref{SourceCompletePropagating}` (lines 596–601):
    `isSourceComplete_of_isOnePropagating`, `isSimple_of_isOnePropagating_outSimple`,
    `isOnePropagating_of_isSourceComplete_isSimple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

namespace LabeledGraph

universe u v u'

section CommutativityAndPropagation

variable {V : Type u} {W : Type u'} {A : Type v} (G : LabeledGraph V A)

private theorem rsingle {G : LabeledGraph V A} {s t : V} (h : G.UnlabeledAdj s t) :
    G.Reachable s t :=
  Reachable.single G h

private theorem rtrans {G : LabeledGraph V A} {r s t : V}
    (h₁ : G.Reachable r s) (h₂ : G.Reachable s t) : G.Reachable r t :=
  Reachable.trans G h₁ h₂

private theorem mkConf {G : LabeledGraph V A} {s t : V} {u v : FreeMonoid A}
    (hu : G.StepWord s u t) (hv : G.StepWord s v t) : G.HasConfluentWord s u v :=
  (G.hasConfluentWord_iff s u v).mpr ⟨t, (G.confluentWord_iff s u v t).mpr ⟨hu, hv⟩⟩

private theorem elimConf {G : LabeledGraph V A} {s : V} {u v : FreeMonoid A}
    (h : G.HasConfluentWord s u v) : ∃ t : V, G.StepWord s u t ∧ G.StepWord s v t := by
  obtain ⟨t, ht⟩ := (G.hasConfluentWord_iff s u v).mp h
  exact ⟨t, (G.confluentWord_iff s u v t).mp ht⟩

/-- Global path determinism is equivalent to local edge determinism. -/
theorem isDeterministic_iff_stepWord :
    G.IsDeterministic ↔
      ∀ ⦃r s t : V⦄ ⦃u : FreeMonoid A⦄, G.StepWord r u s → G.StepWord r u t → s = t := by
  refine ⟨fun hdet r s t u hs ht ↦ ?_, fun h ↦ (G.isDeterministic_iff).mpr fun {r s t a} hs ht ↦
    h ((G.stepWord_of r a s).mpr hs) ((G.stepWord_of r a t).mpr ht)⟩
  rw [isDeterministic_iff] at hdet
  induction u using FreeMonoid.inductionOn' generalizing r with
  | one =>
    rw [stepWord_one] at hs ht
    exact hs.symm.trans ht
  | of_mul a u ih =>
    obtain ⟨x₁, he₁, hs₁⟩ := (G.stepWord_of_mul _ _ a u).mp hs
    obtain ⟨x₂, he₂, hs₂⟩ := (G.stepWord_of_mul _ _ a u).mp ht
    cases hdet he₁ he₂
    exact ih x₁ hs₁ hs₂

/-- In a deterministic graph `G`, paths from the same source with the same word share the same
target. -/
theorem IsDeterministic.stepWord_unique {G : LabeledGraph V A} (hdet : G.IsDeterministic)
    {r s t : V} {u : FreeMonoid A} (hs : G.StepWord r u s) (ht : G.StepWord r u t) : s = t :=
  (G.isDeterministic_iff_stepWord.mp hdet) hs ht

/-- `G` is source-complete iff every word over `G.labels` labels an outgoing path from every
vertex. -/
theorem isSourceComplete_iff_stepWord :
    G.IsSourceComplete ↔
      ∀ (s : V) (u : FreeMonoid A),
        (∀ a ∈ FreeMonoid.toList u, a ∈ G.labels) → ∃ t : V, G.StepWord s u t := by
  refine ⟨fun hsc s u hu ↦ ?_, fun h ↦ ?_⟩
  · rw [isSourceComplete_iff] at hsc
    induction u using FreeMonoid.inductionOn' generalizing s with
    | one => exact ⟨s, (G.stepWord_one s s).mpr rfl⟩
    | of_mul a u ih =>
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons, forall_eq_or_imp] at hu
      obtain ⟨x, hx⟩ := (G.isSourceCompleteVertex_iff s).mp (hsc s) a hu.1
      obtain ⟨t, ht⟩ := ih x hu.2
      exact ⟨t, (G.stepWord_of_mul s t a u).mpr ⟨x, hx, ht⟩⟩
  · rw [isSourceComplete_iff]
    intro r
    rw [isSourceCompleteVertex_iff]
    intro a ha
    obtain ⟨t, ht⟩ := h r (FreeMonoid.of a) (by simpa using ha)
    exact ⟨t, (G.stepWord_of r a t).mp ht⟩

/-- `G` is target-complete iff `G.reverse` is source-complete. -/
theorem isTargetComplete_iff_reverse : G.IsTargetComplete ↔ G.reverse.IsSourceComplete := by
  simp only [isTargetComplete_iff, isSourceComplete_iff, isTargetCompleteVertex_iff]

private theorem commStep_symm {u v : FreeMonoid A} (h : CommStep u v) : CommStep v u := by
  obtain ⟨x, y, a, b, hu, hv⟩ := (commStep_iff u v).mp h
  exact (commStep_iff v u).mpr ⟨x, y, b, a, hv, hu⟩

private theorem stepWord_of_commStep_of_locallyCommutative {G : LabeledGraph V A}
    (hloc : ∀ r : V, G.IsLocallyCommutativeVertex r) {r s : V} {u v : FreeMonoid A}
    (hstep : G.StepWord r u s) (hc : CommStep u v) : G.StepWord r v s := by
  obtain ⟨x, y, a, b, rfl, rfl⟩ := (commStep_iff u v).mp hc
  rw [mul_assoc x (FreeMonoid.of a) (FreeMonoid.of b), G.stepWord_mul] at hstep
  obtain ⟨t', hrt', ht'y⟩ := hstep
  rw [G.stepWord_mul] at hrt'
  obtain ⟨s', hrx, hs'ab⟩ := hrt'
  obtain ⟨m, he_a, hm_b⟩ := (G.stepWord_of_mul s' t' a (FreeMonoid.of b)).mp hs'ab
  rw [G.stepWord_of] at hm_b
  have hs'ba := ((G.isLocallyCommutativeVertex_iff s').mp (hloc s'))
    ((G.mem_labels_iff a).mpr ⟨s', m, he_a⟩) ((G.mem_labels_iff b).mpr ⟨m, t', hm_b⟩) hs'ab
  rw [mul_assoc x (FreeMonoid.of b) (FreeMonoid.of a), G.stepWord_mul]
  exact ⟨t', (G.stepWord_mul r t' x _).mpr ⟨s', hrx, hs'ba⟩, ht'y⟩

/-- A graph is commutative if and only if all its vertices are locally commutative. -/
theorem isCommutative_iff_locallyCommutative :
    G.IsCommutative ↔ ∀ r : V, G.IsLocallyCommutativeVertex r := by
  refine ⟨fun hcomm r ↦ ?_, fun hloc ↦ ?_⟩
  · rw [isCommutative_iff] at hcomm
    rw [isLocallyCommutativeVertex_iff]
    intro s a b _ _ hab
    exact ((G.isCommutativeVertex_iff r).mp (hcomm r)) hab
      ((commCongr_iff _ _).mpr
        (Relation.EqvGen.rel _ _ ((commStep_iff _ _).mpr ⟨1, 1, a, b, by simp, by simp⟩)))
  · rw [isCommutative_iff]
    intro r
    rw [isCommutativeVertex_iff]
    intro s u v hstep hcongr
    rw [commCongr_iff] at hcongr
    have hiff : ∀ {u' v' : FreeMonoid A}, Relation.EqvGen CommStep u' v' →
        ∀ r' s' : V, G.StepWord r' u' s' ↔ G.StepWord r' v' s' := by
      intro u' v' hc'
      induction hc' with
      | rel _ _ hc => exact fun r' s' ↦
        ⟨fun h ↦ stepWord_of_commStep_of_locallyCommutative hloc h hc,
         fun h ↦ stepWord_of_commStep_of_locallyCommutative hloc h (commStep_symm hc)⟩
      | refl _ => exact fun _ _ ↦ Iff.rfl
      | symm _ _ _ ih => exact fun r' s' ↦ (ih r' s').symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact fun r' s' ↦ (ih₁ r' s').trans (ih₂ r' s')
    exact (hiff hcongr r s).mp hstep

/-- Any locally commutative `1`-root of a deterministic graph is loop-propagating. -/
theorem isLoopPropagating_of_locallyCommutative_oneRoot {G : LabeledGraph V A} {r : V}
    (hdet : G.IsDeterministic) (hloc : G.IsLocallyCommutativeVertex r) (hroot : G.IsOneRoot r) :
    G.IsLoopPropagatingVertex r := by
  rw [isDeterministic_iff] at hdet
  rw [isLocallyCommutativeVertex_iff] at hloc
  rw [isOneRoot_iff] at hroot
  rw [isLoopPropagatingVertex_iff]
  intro a hra s
  obtain ⟨b, hrb⟩ := (G.unlabeledAdj_iff r s).mp (hroot s)
  have hrab : G.StepWord r (FreeMonoid.of a * FreeMonoid.of b) s :=
    (G.stepWord_of_mul r s a (FreeMonoid.of b)).mpr ⟨r, hra, (G.stepWord_of r b s).mpr hrb⟩
  have hrba := hloc ((G.mem_labels_iff a).mpr ⟨r, r, hra⟩)
    ((G.mem_labels_iff b).mpr ⟨r, s, hrb⟩) hrab
  obtain ⟨x, hrb', hxa⟩ := (G.stepWord_of_mul r s b (FreeMonoid.of a)).mp hrba
  rw [G.stepWord_of] at hxa
  cases hdet hrb hrb'
  exact hxa

/-- Graph morphisms preserve labeled paths `StepWord`. -/
theorem Hom.map_stepWord {G : LabeledGraph V A} {H : LabeledGraph W A}
    (f : G.Hom H) {s t : V} {u : FreeMonoid A} (h : G.StepWord s u t) :
    H.StepWord (f s) u (f t) := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one =>
    rw [stepWord_one] at h ⊢
    rw [h]
  | of_mul a u ih =>
    obtain ⟨x, hsx, hxt⟩ := (G.stepWord_of_mul _ _ a u).mp h
    exact (H.stepWord_of_mul _ _ a u).mpr ⟨f x, f.map_edge hsx, ih hxt⟩

/-- Labeled paths in `G.reachableSubgraph r` coincide with labeled paths in `G`. -/
theorem reachableSubgraph_stepWord_iff (G : LabeledGraph V A) (r : V)
    (x y : { z : V // G.Reachable r z }) (u : FreeMonoid A) :
    (G.reachableSubgraph r).StepWord x u y ↔ G.StepWord x.1 u y.1 := by
  refine ⟨fun h ↦ Hom.map_stepWord
    ⟨Subtype.val, fun {_ _ _} he ↦ (G.reachableSubgraph_edge r _ _ _).mp he⟩ h, fun h ↦ ?_⟩
  have hgen : ∀ (u' : FreeMonoid A) (z₁ z₂ : V) (hz₁ : G.Reachable r z₁)
      (hz₂ : G.Reachable r z₂), G.StepWord z₁ u' z₂ →
        (G.reachableSubgraph r).StepWord ⟨z₁, hz₁⟩ u' ⟨z₂, hz₂⟩ := by
    intro u'
    induction u' using FreeMonoid.inductionOn' with
    | one =>
      intro z₁ z₂ hz₁ hz₂ hstep
      rw [G.stepWord_one] at hstep
      subst hstep
      exact ((G.reachableSubgraph r).stepWord_one _ _).mpr rfl
    | of_mul a u' ih =>
      intro z₁ z₂ hz₁ hz₂ hstep
      obtain ⟨m, hm_edge, hm_step⟩ := (G.stepWord_of_mul z₁ z₂ a u').mp hstep
      have hzm : G.Reachable r m :=
        rtrans hz₁ (rsingle ((G.unlabeledAdj_iff z₁ m).mpr ⟨a, hm_edge⟩))
      exact ((G.reachableSubgraph r).stepWord_of_mul _ _ a u').mpr
        ⟨⟨m, hzm⟩, (G.reachableSubgraph_edge r _ _ a).mpr hm_edge, ih m z₂ hzm hz₂ hm_step⟩
  exact hgen u x.1 y.1 x.2 y.2 h

/-- For a deterministic graph `G` and vertices `r, s`, confluent paths propagate from `r` to `s`
if and only if there is a morphism `G_{↓r} → G_{↓s}` mapping `r` to `s`. -/
theorem propagating_iff_exists_hom_reachableSubgraph {G : LabeledGraph V A} {r s : V}
    (hdet : G.IsDeterministic) :
    (∀ u v : FreeMonoid A, G.HasConfluentWord r u v → G.HasConfluentWord s u v) ↔
      ∃ h : (G.reachableSubgraph r).Hom (G.reachableSubgraph s),
        h (G.reachableRoot r) = G.reachableRoot s := by
  constructor
  · intro hprop
    have hexists : ∀ p : { x : V // G.Reachable r x }, ∃ u, G.StepWord r u p.1 :=
      fun p ↦ G.exists_stepWord_of_reachable p.2
    let uOf := fun p ↦ (hexists p).choose
    have huOf : ∀ p, G.StepWord r (uOf p) p.1 := fun p ↦ (hexists p).choose_spec
    have hq_exists : ∀ p, ∃ q : V, G.StepWord s (uOf p) q := fun p ↦ by
      obtain ⟨q, hq, _⟩ := elimConf (hprop (uOf p) (uOf p) (mkConf (huOf p) (huOf p)))
      exact ⟨q, hq⟩
    let qOf : { x : V // G.Reachable r x } → { y : V // G.Reachable s y } :=
      fun p ↦ ⟨(hq_exists p).choose, G.reachable_of_stepWord (hq_exists p).choose_spec⟩
    have hq_spec : ∀ p u q, G.StepWord r u p.1 → G.StepWord s u q → (qOf p).1 = q := by
      intro p u q hru hsu
      obtain ⟨m, hmu, hmuOf⟩ := elimConf (hprop u (uOf p) (mkConf hru (huOf p)))
      exact (hdet.stepWord_unique (hq_exists p).choose_spec hmuOf).trans
        (hdet.stepWord_unique hsu hmu).symm
    refine ⟨{ toFun := qOf, map_edge' := fun {p₁ p₂} {a} he ↦ ?_ }, ?_⟩
    · have hru₁ := huOf p₁
      have hru₂ := (G.stepWord_mul_of r p₂.1 (uOf p₁) a).mpr
        ⟨p₁.1, hru₁, (G.reachableSubgraph_edge r p₁ p₂ a).mp he⟩
      obtain ⟨q₂, hsu₂, _⟩ := elimConf (hprop _ _ (mkConf hru₂ hru₂))
      obtain ⟨q₁, hsu₁, hq₁₂⟩ := (G.stepWord_mul_of s q₂ (uOf p₁) a).mp hsu₂
      rw [reachableSubgraph_edge, hq_spec p₁ _ q₁ hru₁ hsu₁, hq_spec p₂ _ q₂ hru₂ hsu₂]
      exact hq₁₂
    · apply Subtype.ext
      rw [G.reachableRoot_coe]
      exact hq_spec (G.reachableRoot r) 1 s
        ((G.stepWord_one r _).mpr (G.reachableRoot_coe r).symm) ((G.stepWord_one s s).mpr rfl)
  · rintro ⟨h, hroot⟩ u v hconf
    obtain ⟨t, htu, htv⟩ := elimConf hconf
    have htr : G.Reachable r t := G.reachable_of_stepWord htu
    have htu' := Hom.map_stepWord h
      ((reachableSubgraph_stepWord_iff G r (G.reachableRoot r) ⟨t, htr⟩ u).mpr
        (by simpa using htu))
    have htv' := Hom.map_stepWord h
      ((reachableSubgraph_stepWord_iff G r (G.reachableRoot r) ⟨t, htr⟩ v).mpr
        (by simpa using htv))
    rw [hroot, reachableSubgraph_stepWord_iff, G.reachableRoot_coe] at htu' htv'
    exact mkConf htu' htv'

/-- Every propagating vertex is `1`-propagating. -/
theorem isOnePropagatingVertex_of_isPropagatingVertex {G : LabeledGraph V A} {r : V}
    (h : G.IsPropagatingVertex r) : G.IsOnePropagatingVertex r := by
  rw [isPropagatingVertex_iff] at h
  rw [isOnePropagatingVertex_iff]
  exact fun _ _ _ _ hconf s ↦ h hconf s

/-- Every propagating vertex is loop-propagating. -/
theorem isLoopPropagatingVertex_of_isPropagatingVertex {G : LabeledGraph V A} {r : V}
    (h : G.IsPropagatingVertex r) : G.IsLoopPropagatingVertex r := by
  rw [isPropagatingVertex_iff] at h
  rw [isLoopPropagatingVertex_iff]
  intro a hra s
  obtain ⟨t, hta, ht1⟩ :=
    elimConf (h (mkConf ((G.stepWord_of r a r).mpr hra) ((G.stepWord_one r r).mpr rfl)) s)
  rw [G.stepWord_one] at ht1
  subst ht1
  exact (G.stepWord_of s a s).mp hta

/-- Any graph with a source-complete `1`-propagating vertex is source-complete. -/
theorem isSourceComplete_of_onePropagating {G : LabeledGraph V A} {r : V}
    (hsc : G.IsSourceCompleteVertex r) (hprop : G.IsOnePropagatingVertex r) :
    G.IsSourceComplete := by
  rw [isSourceCompleteVertex_iff] at hsc
  rw [isOnePropagatingVertex_iff] at hprop
  rw [isSourceComplete_iff]
  intro s
  rw [isSourceCompleteVertex_iff]
  intro a ha
  obtain ⟨t₀, ht₀⟩ := hsc a ha
  obtain ⟨t, ht, _⟩ := elimConf
    (hprop ha ha (mkConf ((G.stepWord_of r a t₀).mpr ht₀) ((G.stepWord_of r a t₀).mpr ht₀)) s)
  exact ⟨t, (G.stepWord_of s a t).mp ht⟩

/-- In a source-complete graph, every out-simple vertex is `1`-propagating. -/
theorem isOnePropagatingVertex_of_outSimple {G : LabeledGraph V A} {r : V}
    (hsc : G.IsSourceComplete) (hout : G.IsOutSimpleVertex r) :
    G.IsOnePropagatingVertex r := by
  rw [isSourceComplete_iff] at hsc
  rw [isOutSimpleVertex_iff] at hout
  rw [isOnePropagatingVertex_iff]
  intro a b ha _ hconf s
  obtain ⟨t₀, hra, hrb⟩ := elimConf hconf
  cases hout ((G.stepWord_of r a t₀).mp hra) ((G.stepWord_of r b t₀).mp hrb)
  obtain ⟨t, ht⟩ := (G.isSourceCompleteVertex_iff s).mp (hsc s) a ha
  exact mkConf ((G.stepWord_of s a t).mpr ht) ((G.stepWord_of s a t).mpr ht)

/-- If a deterministic graph `G` has a source-complete, propagating, and locally commutative
vertex `r`, then `G` is commutative. -/
theorem isCommutative_of_propagating_locallyCommutative {G : LabeledGraph V A} {r : V}
    (hdet : G.IsDeterministic) (hsc : G.IsSourceCompleteVertex r)
    (hprop : G.IsPropagatingVertex r) (hloc : G.IsLocallyCommutativeVertex r) :
    G.IsCommutative := by
  have hscG := isSourceComplete_of_onePropagating hsc
    (isOnePropagatingVertex_of_isPropagatingVertex hprop)
  rw [isCommutative_iff_locallyCommutative]
  intro s
  rw [isLocallyCommutativeVertex_iff]
  intro t a b ha hb hsab
  obtain ⟨r₁, hr₁⟩ := (G.isSourceCompleteVertex_iff r).mp ((G.isSourceComplete_iff).mp hscG r) a ha
  obtain ⟨r', hr'⟩ := (G.isSourceCompleteVertex_iff r₁).mp
    ((G.isSourceComplete_iff).mp hscG r₁) b hb
  have hrab := (G.stepWord_of_mul r r' a (FreeMonoid.of b)).mpr
    ⟨r₁, hr₁, (G.stepWord_of r₁ b r').mpr hr'⟩
  have hrba := ((G.isLocallyCommutativeVertex_iff r).mp hloc) ha hb hrab
  obtain ⟨t', hsab', hsba'⟩ := elimConf
    (((G.isPropagatingVertex_iff r).mp hprop) (mkConf hrab hrba) s)
  rwa [hdet.stepWord_unique hsab hsab']

/-- In a deterministic graph `G`, two vertices `s` and `t` are accessible-isomorphic iff they
admit the exact same confluent word pairs. -/
theorem accessibleIso_iff_confluent {G : LabeledGraph V A} {s t : V}
    (hdet : G.IsDeterministic) :
    G.AccessibleIso s t ↔
      ∀ u v : FreeMonoid A, G.HasConfluentWord s u v ↔ G.HasConfluentWord t u v := by
  constructor
  · intro hiso u v
    obtain ⟨iso, hroot⟩ := (G.accessibleIso_iff s t).mp hiso
    have hg : ∃ g : (G.reachableSubgraph s).Hom (G.reachableSubgraph t),
        g (G.reachableRoot s) = G.reachableRoot t :=
      ⟨iso.toHom, by rw [Iso.toHom_apply, hroot]⟩
    have hh : ∃ h : (G.reachableSubgraph t).Hom (G.reachableSubgraph s),
        h (G.reachableRoot t) = G.reachableRoot s :=
      ⟨iso.symm.toHom, by rw [Iso.toHom_apply, Iso.symm_apply, ← hroot, Equiv.symm_apply_apply]⟩
    exact ⟨(propagating_iff_exists_hom_reachableSubgraph hdet).mpr hg u v,
      (propagating_iff_exists_hom_reachableSubgraph hdet).mpr hh u v⟩
  · intro hiff
    obtain ⟨g, hgs⟩ := (propagating_iff_exists_hom_reachableSubgraph hdet).mp
      fun u v h ↦ (hiff u v).mp h
    obtain ⟨h, hht⟩ := (propagating_iff_exists_hom_reachableSubgraph hdet).mp
      fun u v h ↦ (hiff u v).mpr h
    obtain ⟨iso, hiso⟩ := isomorphism_of_rooted_hom
      (reachableSubgraph_isDeterministic hdet s) (reachableSubgraph_isDeterministic hdet t)
      (reachableSubgraph_isRoot G s) (reachableSubgraph_isRoot G t) g h hgs hht
    exact (G.accessibleIso_iff s t).mpr ⟨iso, by rw [hiso, hgs]⟩

/-- Every `1`-propagating graph is source-complete. -/
theorem isSourceComplete_of_isOnePropagating {G : LabeledGraph V A} (h : G.IsOnePropagating) :
    G.IsSourceComplete := by
  rw [isOnePropagating_iff] at h
  rw [isSourceComplete_iff]
  intro s
  rw [isSourceCompleteVertex_iff]
  intro a ha
  obtain ⟨p, q, hpq⟩ := (G.mem_labels_iff a).mp ha
  obtain ⟨t, ht, _⟩ := elimConf (((G.isOnePropagatingVertex_iff p).mp (h p)) ha ha
    (mkConf ((G.stepWord_of p a q).mpr hpq) ((G.stepWord_of p a q).mpr hpq)) s)
  exact ⟨t, (G.stepWord_of s a t).mp ht⟩

/-- Every `1`-propagating graph with an out-simple vertex is simple. -/
theorem isSimple_of_isOnePropagating_outSimple {G : LabeledGraph V A} {r : V}
    (hprop : G.IsOnePropagating) (hout : G.IsOutSimpleVertex r) : G.IsSimple := by
  rw [isOnePropagating_iff] at hprop
  rw [isOutSimpleVertex_iff] at hout
  rw [isSimple_iff]
  intro s
  rw [isOutSimpleVertex_iff]
  intro a b t hsa hsb
  obtain ⟨t', hra, hrb⟩ := elimConf (((G.isOnePropagatingVertex_iff s).mp (hprop s))
    ((G.mem_labels_iff a).mpr ⟨s, t, hsa⟩) ((G.mem_labels_iff b).mpr ⟨s, t, hsb⟩)
    (mkConf ((G.stepWord_of s a t).mpr hsa) ((G.stepWord_of s b t).mpr hsb)) r)
  exact hout ((G.stepWord_of r a t').mp hra) ((G.stepWord_of r b t').mp hrb)

/-- Every source-complete and simple graph is `1`-propagating. -/
theorem isOnePropagating_of_isSourceComplete_isSimple {G : LabeledGraph V A}
    (hsc : G.IsSourceComplete) (hsimple : G.IsSimple) : G.IsOnePropagating := by
  rw [isSimple_iff] at hsimple
  rw [isOnePropagating_iff]
  exact fun r ↦ isOnePropagatingVertex_of_outSimple hsc (hsimple r)

end CommutativityAndPropagation

end LabeledGraph

end Papers.arxiv_1903_06521
