module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.ElementaryCycles

/-!
# Chain Commutativity, Chain Propagation, and Vertex-Transitivity

This module formalizes the second half of Section 3 of Didier Caucal, *On Cayley graphs of basic
algebraic structures* (`arXiv:1903.06521v1`), under standard Lean axioms:

1. **Chain commutativity**:
   - `LabeledGraph.isChainCommutative_iff_locallyChainCommutative`,
     `LabeledGraph.isCommutative_of_isChainCommutative`,
     `LabeledGraph.isChainCommutative_of_isCommutative`, and
     `LabeledGraph.isChainCommutative_of_propagating_locallyCommutative`.
2. **Chain propagation and vertex-transitivity**:
   - `LabeledGraph.isPropagatingVertex_of_isChainPropagatingVertex`,
     `LabeledGraph.isPropagating_of_isChainPropagating`,
     `LabeledGraph.isSourceAndTargetComplete_of_chainPropagating`,
     `LabeledGraph.hasChainConfluent_iff_chainWord_loop`,
     `LabeledGraph.vertexIso_iff_chain_confluent`.
   - `LabeledGraph.isChainPropagating_iff_elementaryCycle_imp`,
     `LabeledGraph.isChainPropagating_iff_elemCycleLang_eq`,
     `LabeledGraph.isChainPropagating_iff_isVertexTransitive`,
     `LabeledGraph.isChainPropagating_iff_symmAdj_confluent`,
     `LabeledGraph.isVertexTransitive_iff_sourceTargetComplete_chainPropagating_nonempty`, and
     `LabeledGraph.isVertexTransitive_iff_sourceTargetComplete_chainPropagating`.

## Source correspondence

- Section 3 (`cayleyter.tex`, lines 726–826):
  - Corollary `\ref{ChainCommutative}` (lines 726–729):
    `isChainCommutative_iff_locallyChainCommutative`.
  - Unnumbered implications (lines 730–731, 781–795):
    `isCommutative_of_isChainCommutative`, `isPropagatingVertex_of_isChainPropagatingVertex`,
    `isPropagating_of_isChainPropagating`, `isSourceAndTargetComplete_of_chainPropagating`,
    `hasChainConfluent_iff_chainWord_loop`.
  - Lemma `\ref{Chain-Commutative}` (lines 732–736): `isChainCommutative_of_isCommutative`.
  - Lemma `\ref{PropagatingChainCommutative}` (lines 771–776):
    `isChainCommutative_of_propagating_locallyCommutative`.
  - Corollary `\ref{Transitive}` (lines 787–793): `vertexIso_iff_chain_confluent`.
  - Corollary `\ref{VertexTransitive}` (lines 804–826):
    `isChainPropagating_iff_elementaryCycle_imp`, `isChainPropagating_iff_elemCycleLang_eq`,
    `isChainPropagating_iff_isVertexTransitive`, `isChainPropagating_iff_symmAdj_confluent`,
    `isVertexTransitive_iff_sourceTargetComplete_chainPropagating_nonempty`,
    `isVertexTransitive_iff_sourceTargetComplete_chainPropagating`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

namespace LabeledGraph

universe u v

section ChainCommutativityAndPropagation

variable {V : Type u} {A : Type v}

private theorem mkConf {G : LabeledGraph V A} {s t : V} {u v : FreeMonoid A}
    (hu : G.StepWord s u t) (hv : G.StepWord s v t) : G.HasConfluentWord s u v :=
  (G.hasConfluentWord_iff s u v).mpr ⟨t, (G.confluentWord_iff s u v t).mpr ⟨hu, hv⟩⟩

private theorem elimConf {G : LabeledGraph V A} {s : V} {u v : FreeMonoid A}
    (h : G.HasConfluentWord s u v) : ∃ t : V, G.StepWord s u t ∧ G.StepWord s v t := by
  obtain ⟨t, ht⟩ := (G.hasConfluentWord_iff s u v).mp h
  exact ⟨t, (G.confluentWord_iff s u v t).mp ht⟩

/-- A graph is chain-commutative iff all its vertices are locally chain-commutative. -/
theorem isChainCommutative_iff_locallyChainCommutative (G : LabeledGraph V A) :
    G.IsChainCommutative ↔ ∀ r : V, G.IsLocallyChainCommutativeVertex r := by
  simp only [isChainCommutative_iff, isLocallyChainCommutativeVertex_iff,
    isCommutative_iff_locallyCommutative]

private theorem double_stepWord_map_inl (G : LabeledGraph V A) (s t : V) (u : FreeMonoid A) :
    G.double.StepWord s (FreeMonoid.map Sum.inl u) t ↔ G.StepWord s u t := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one => simp
  | of_mul a u ih =>
    simp only [map_mul, FreeMonoid.map_of, stepWord_of_mul, double_edge_inl]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ ih x

private theorem commCongr_map {B : Type*} (f : A → B) {u v : FreeMonoid A}
    (h : CommCongr u v) : CommCongr (FreeMonoid.map f u) (FreeMonoid.map f v) := by
  rw [commCongr_iff] at h ⊢
  induction h with
  | rel u' v' hc =>
    obtain ⟨x, y, a, b, rfl, rfl⟩ := (commStep_iff u' v').mp hc
    refine Relation.EqvGen.rel _ _ ((commStep_iff _ _).mpr
      ⟨FreeMonoid.map f x, FreeMonoid.map f y, f a, f b, ?_, ?_⟩) <;> simp [mul_assoc]
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Every chain-commutative graph is commutative. -/
theorem isCommutative_of_isChainCommutative {G : LabeledGraph V A} (h : G.IsChainCommutative) :
    G.IsCommutative := by
  rw [isChainCommutative_iff, isCommutative_iff] at h
  rw [isCommutative_iff]
  intro r
  rw [isCommutativeVertex_iff]
  intro s u v hstep hc
  rw [← G.double_stepWord_map_inl] at hstep ⊢
  exact ((G.double.isCommutativeVertex_iff r).mp (h r)) hstep (commCongr_map Sum.inl hc)

/-- Every chain-propagating vertex is a propagating vertex. -/
theorem isPropagatingVertex_of_isChainPropagatingVertex {G : LabeledGraph V A} {r : V}
    (h : G.IsChainPropagatingVertex r) : G.IsPropagatingVertex r := by
  rw [isChainPropagatingVertex_iff, isPropagatingVertex_iff] at h
  rw [isPropagatingVertex_iff]
  intro u v hconf s
  obtain ⟨t, hru, hrv⟩ := elimConf hconf
  obtain ⟨t', hsu, hsv⟩ := elimConf <| h (mkConf
    ((G.double_stepWord_map_inl r t u).mpr hru) ((G.double_stepWord_map_inl r t v).mpr hrv)) s
  exact mkConf ((G.double_stepWord_map_inl s t' u).mp hsu)
    ((G.double_stepWord_map_inl s t' v).mp hsv)

/-- Every chain-propagating graph is propagating. -/
theorem isPropagating_of_isChainPropagating {G : LabeledGraph V A} (h : G.IsChainPropagating) :
    G.IsPropagating := by
  rw [isChainPropagating_iff, isPropagating_iff] at h
  exact (G.isPropagating_iff).mpr fun r ↦
    isPropagatingVertex_of_isChainPropagatingVertex ((G.isChainPropagatingVertex_iff r).mpr (h r))

/-- Any graph with a source- and target-complete chain-propagating vertex is source- and
target-complete. -/
theorem isSourceAndTargetComplete_of_chainPropagating {G : LabeledGraph V A} {r : V}
    (hsc : G.IsSourceCompleteVertex r) (htc : G.IsTargetCompleteVertex r)
    (hcp : G.IsChainPropagatingVertex r) :
    G.IsSourceComplete ∧ G.IsTargetComplete := by
  rw [← G.double_isSourceComplete_iff]
  exact isSourceComplete_of_onePropagating
    ((G.double_isSourceCompleteVertex_iff r).mpr ⟨hsc, htc⟩)
    (isOnePropagatingVertex_of_isPropagatingVertex ((G.isChainPropagatingVertex_iff r).mp hcp))

/-- If a deterministic, co-deterministic, source-complete, and target-complete graph `G` is
commutative, then `G` is chain-commutative. -/
theorem isChainCommutative_of_isCommutative {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic)
    (hsc : G.IsSourceComplete) (htc : G.IsTargetComplete) (hcomm : G.IsCommutative) :
    G.IsChainCommutative := by
  have hloc := (G.isCommutative_iff_locallyCommutative).mp hcomm
  rw [isChainCommutative_iff_locallyChainCommutative]
  intro s
  rw [isLocallyChainCommutativeVertex_iff, isLocallyCommutativeVertex_iff]
  intro t la lb hla hlb hab
  obtain ⟨r, hs_la, hr_lb⟩ := (G.double.stepWord_of_mul s t la (FreeMonoid.of lb)).mp hab
  rw [G.double.stepWord_of] at hr_lb
  rw [G.double.stepWord_of_mul]
  cases la with
  | inl a =>
    have ha : a ∈ G.labels := (G.mem_double_labels_inl a).mp hla
    rw [double_edge_inl] at hs_la
    cases lb with
    | inl b =>
      have hb : b ∈ G.labels := (G.mem_double_labels_inl b).mp hlb
      rw [double_edge_inl] at hr_lb
      have hsab := (G.stepWord_of_mul s t a (FreeMonoid.of b)).mpr
        ⟨r, hs_la, (G.stepWord_of r b t).mpr hr_lb⟩
      obtain ⟨r', hsb, hr'a⟩ := (G.stepWord_of_mul s t b (FreeMonoid.of a)).mp
        (((G.isLocallyCommutativeVertex_iff s).mp (hloc s)) ha hb hsab)
      rw [G.stepWord_of] at hr'a
      exact ⟨r', (G.double_edge_inl s r' b).mpr hsb,
        (G.double.stepWord_of r' (Sum.inl a) t).mpr ((G.double_edge_inl r' t a).mpr hr'a)⟩
    | inr b =>
      have hb : b ∈ G.labels := (G.mem_double_labels_inr b).mp hlb
      rw [double_edge_inr] at hr_lb
      have htc_t := (G.isTargetCompleteVertex_iff t).mp ((G.isTargetComplete_iff.mp htc) t)
      obtain ⟨r', hr'a⟩ := (G.reverse.isSourceCompleteVertex_iff t).mp htc_t a
        ((G.mem_reverse_labels a).mpr ha)
      rw [reverse_edge] at hr'a
      have hr'ab := (G.stepWord_of_mul r' r a (FreeMonoid.of b)).mpr
        ⟨t, hr'a, (G.stepWord_of t b r).mpr hr_lb⟩
      obtain ⟨s', hr'b, hs'a⟩ := (G.stepWord_of_mul r' r b (FreeMonoid.of a)).mp
        (((G.isLocallyCommutativeVertex_iff r').mp (hloc r')) ha hb hr'ab)
      rw [G.stepWord_of] at hs'a
      have hss' : s = s' := ((G.reverse.isDeterministic_iff).mp
        ((G.isCoDeterministic_iff).mp hcodet))
        ((G.reverse_edge r a s).mpr hs_la) ((G.reverse_edge r a s').mpr hs'a)
      subst hss'
      exact ⟨r', (G.double_edge_inr s r' b).mpr hr'b,
        (G.double.stepWord_of r' (Sum.inl a) t).mpr ((G.double_edge_inl r' t a).mpr hr'a)⟩
  | inr a =>
    have ha : a ∈ G.labels := (G.mem_double_labels_inr a).mp hla
    rw [double_edge_inr] at hs_la
    cases lb with
    | inl b =>
      have hb : b ∈ G.labels := (G.mem_double_labels_inl b).mp hlb
      rw [double_edge_inl] at hr_lb
      obtain ⟨r', hsb⟩ :=
        (G.isSourceCompleteVertex_iff s).mp ((G.isSourceComplete_iff.mp hsc) s) b hb
      have hrab := (G.stepWord_of_mul r r' a (FreeMonoid.of b)).mpr
        ⟨s, hs_la, (G.stepWord_of s b r').mpr hsb⟩
      obtain ⟨t', hrb, ht'a⟩ := (G.stepWord_of_mul r r' b (FreeMonoid.of a)).mp
        (((G.isLocallyCommutativeVertex_iff r).mp (hloc r)) ha hb hrab)
      rw [G.stepWord_of] at ht'a
      have htt' : t = t' := ((G.isDeterministic_iff).mp hdet) hr_lb hrb
      subst htt'
      exact ⟨r', (G.double_edge_inl s r' b).mpr hsb,
        (G.double.stepWord_of r' (Sum.inr a) t).mpr ((G.double_edge_inr r' t a).mpr ht'a)⟩
    | inr b =>
      have hb : b ∈ G.labels := (G.mem_double_labels_inr b).mp hlb
      rw [double_edge_inr] at hr_lb
      have htba := (G.stepWord_of_mul t s b (FreeMonoid.of a)).mpr
        ⟨r, hr_lb, (G.stepWord_of r a s).mpr hs_la⟩
      obtain ⟨r', hta, hr'b⟩ := (G.stepWord_of_mul t s a (FreeMonoid.of b)).mp
        (((G.isLocallyCommutativeVertex_iff t).mp (hloc t)) hb ha htba)
      rw [G.stepWord_of] at hr'b
      exact ⟨r', (G.double_edge_inr s r' b).mpr hr'b,
        (G.double.stepWord_of r' (Sum.inr a) t).mpr ((G.double_edge_inr r' t a).mpr hta)⟩

/-- If a deterministic, co-deterministic, source-complete, and target-complete graph `G` has a
propagating locally commutative vertex, then `G` is chain-commutative. -/
theorem isChainCommutative_of_propagating_locallyCommutative {G : LabeledGraph V A} {r : V}
    (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic)
    (hsc : G.IsSourceComplete) (htc : G.IsTargetComplete)
    (hprop : G.IsPropagatingVertex r) (hloc : G.IsLocallyCommutativeVertex r) :
    G.IsChainCommutative :=
  isChainCommutative_of_isCommutative hdet hcodet hsc htc
    (isCommutative_of_propagating_locallyCommutative hdet ((G.isSourceComplete_iff.mp hsc) r)
      hprop hloc)

/-- Chain confluence `s →^{u,v}_G` is equivalent to a closed chain
`s →^{u \widetilde{\overline{v}}}_G s`. -/
theorem hasChainConfluent_iff_chainWord_loop (G : LabeledGraph V A) (s : V)
    (u v : FreeMonoid (A ⊕ A)) :
    G.HasChainConfluent s u v ↔ G.ChainWord s (u * chainWordMirrorInv v) s := by
  rw [hasChainConfluent_iff, hasConfluentWord_iff, chainWord_iff, stepWord_mul]
  refine exists_congr fun m ↦ ?_
  rw [confluentWord_iff]
  exact and_congr_right fun _ ↦
    (G.chainWord_iff s v m).symm.trans
      ((G.chainWord_iff_mirrorInv s m v).trans (G.chainWord_iff m (chainWordMirrorInv v) s))

private theorem double_hasConfluentWord_iff_one (G : LabeledGraph V A) (s : V)
    (u v : FreeMonoid (A ⊕ A)) :
    G.double.HasConfluentWord s u v ↔
      G.HasChainConfluent s 1 (u * chainWordMirrorInv v) := by
  rw [← G.hasChainConfluent_iff s u v, hasChainConfluent_iff_chainWord_loop,
    hasChainConfluent_iff_chainWord_loop, one_mul, chainWordMirrorInv_mul,
    chainWordMirrorInv_involutive]
  simpa using G.chainWord_iff_mirrorInv s s (u * chainWordMirrorInv v)

/-- For a deterministic and co-deterministic graph `G`, two vertices `s, t` are isomorphic iff
they admit the same closed chains `s →^{ε,u}_G`. -/
theorem vertexIso_iff_chain_confluent {G : LabeledGraph V A} {s t : V}
    (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic) :
    G.VertexIso s t ↔
      ∀ u : FreeMonoid (A ⊕ A), G.HasChainConfluent s 1 u ↔ G.HasChainConfluent t 1 u := by
  have hddet := (G.double_isDeterministic_iff).mpr ⟨hdet, hcodet⟩
  rw [vertexIso_iff_double_accessibleIso, accessibleIso_iff_confluent hddet]
  refine ⟨fun h u ↦ ?_, fun h u v ↦ ?_⟩
  · simpa [hasChainConfluent_iff] using h 1 u
  · rw [double_hasConfluentWord_iff_one, double_hasConfluentWord_iff_one]
    exact h (u * chainWordMirrorInv v)

/-- A source- and target-complete graph `G` is chain-propagating iff every elementary cycle
`s ≠→^{ε,u}_G` gives a closed chain `t →^{ε,u}_G` at every vertex `t`. -/
theorem isChainPropagating_iff_elementaryCycle_imp {G : LabeledGraph V A}
    (hsc : G.IsSourceComplete) (htc : G.IsTargetComplete) :
    G.IsChainPropagating ↔
      ∀ (s t : V) (u : FreeMonoid (A ⊕ A)),
        G.double.ElementaryCycle s 1 u → G.HasChainConfluent t 1 u := by
  have hdsc := (G.double_isSourceComplete_iff).mpr ⟨hsc, htc⟩
  rw [isChainPropagating_iff, isPropagating_iff_elementaryCycle_imp hdsc]
  refine ⟨fun h s t u hc ↦ (G.hasChainConfluent_iff t 1 u).mpr (h s t 1 u hc),
    fun h s t u v hc ↦ ?_⟩
  have hs_one := (G.hasChainConfluent_iff _ _ _).mp
    ((G.double_hasConfluentWord_iff_one s u v).mp (hasConfluentWord_of_elementaryCycle hc))
  have ht_one : G.double.HasConfluentWord t 1 (u * chainWordMirrorInv v) :=
    hasConfluentWord_one_of_elementaryCycle_one
      (fun x y w hcw ↦ (G.hasChainConfluent_iff y 1 w).mp (h x y w hcw)) hs_one
  exact (G.double_hasConfluentWord_iff_one t u v).mpr ((G.hasChainConfluent_iff _ _ _).mpr ht_one)

/-- A deterministic, co-deterministic, source- and target-complete graph `G` is chain-propagating
iff `G.elemCycleLang s = G.elemCycleLang t` for all vertices `s, t`. -/
theorem isChainPropagating_iff_elemCycleLang_eq {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic)
    (hsc : G.IsSourceComplete) (htc : G.IsTargetComplete) :
    G.IsChainPropagating ↔ ∀ s t : V, G.elemCycleLang s = G.elemCycleLang t := by
  have hddet := (G.double_isDeterministic_iff).mpr ⟨hdet, hcodet⟩
  have hdsc := (G.double_isSourceComplete_iff).mpr ⟨hsc, htc⟩
  constructor
  · intro hcp s t
    have helem := (isPropagating_iff_isElementaryPropagating hddet hdsc).mp
      ((G.isChainPropagating_iff).mp hcp)
    ext u
    simp only [mem_elemCycleLang_iff]
    exact ⟨fun hs ↦ ((G.double.isElementaryPropagatingVertex_iff s).mp
        ((G.double.isElementaryPropagating_iff.mp helem) s)) hs t,
      fun ht ↦ ((G.double.isElementaryPropagatingVertex_iff t).mp
        ((G.double.isElementaryPropagating_iff.mp helem) t)) ht s⟩
  · intro heq
    rw [isChainPropagating_iff_elementaryCycle_imp hsc htc]
    intro s t u hc
    have hu : u ∈ G.elemCycleLang t := heq s t ▸ (G.mem_elemCycleLang_iff s u).mpr hc
    exact (G.hasChainConfluent_iff t 1 u).mpr
      (hasConfluentWord_of_elementaryCycle ((G.mem_elemCycleLang_iff t u).mp hu))

/-- A deterministic and co-deterministic graph is chain-propagating iff it is vertex-transitive. -/
theorem isChainPropagating_iff_isVertexTransitive {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic) :
    G.IsChainPropagating ↔ G.IsVertexTransitive := by
  have hddet := (G.double_isDeterministic_iff).mpr ⟨hdet, hcodet⟩
  rw [isChainPropagating_iff, isPropagating_iff_isForwardVertexTransitive hddet,
    isVertexTransitive_iff_double_isForwardVertexTransitive]

/-- A connected, deterministic, and co-deterministic graph `G` with vertex `r` is
chain-propagating iff `r` and every adjacent vertex `s` admit the same closed chains
`→^{ε,u}_G`. -/
theorem isChainPropagating_iff_symmAdj_confluent {G : LabeledGraph V A}
    (hconn : G.IsConnected) (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic) (r : V) :
    G.IsChainPropagating ↔
      ∀ s : V, G.SymmAdj r s →
        ∀ u : FreeMonoid (A ⊕ A), G.HasChainConfluent r 1 u ↔ G.HasChainConfluent s 1 u := by
  rw [isChainPropagating_iff_isVertexTransitive hdet hcodet,
    isVertexTransitive_iff_symmAdj hconn r]
  simp only [vertexIso_iff_chain_confluent hdet hcodet]

/-- A connected, deterministic, and co-deterministic graph `G` on a nonempty vertex type `V` is
vertex-transitive iff `G` is source- and target-complete and has a chain-propagating vertex. -/
theorem isVertexTransitive_iff_sourceTargetComplete_chainPropagating_nonempty
    {G : LabeledGraph V A} (hV : _root_.Nonempty V) (hconn : G.IsConnected)
    (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic) :
    G.IsVertexTransitive ↔
      G.IsSourceComplete ∧ G.IsTargetComplete ∧ ∃ r : V, G.IsChainPropagatingVertex r := by
  constructor
  · intro hvt
    obtain ⟨hsc, htc⟩ := isSourceAndTargetComplete_of_isVertexTransitive hvt
    have hcp := (isChainPropagating_iff_isVertexTransitive hdet hcodet).mpr hvt
    obtain ⟨r⟩ := hV
    exact ⟨hsc, htc, r, (G.isChainPropagatingVertex_iff r).mpr
      ((G.double.isPropagating_iff.mp ((G.isChainPropagating_iff).mp hcp)) r)⟩
  · rintro ⟨hsc, htc, r, hrprop⟩
    have hddet := (G.double_isDeterministic_iff).mpr ⟨hdet, hcodet⟩
    have hdtc := (G.double_isTargetComplete_iff).mpr ⟨htc, hsc⟩
    have hdroot : G.double.IsRoot r := (G.double.isRoot_iff r).mpr fun s ↦
      ((G.double.isStronglyConnected_iff).mp ((G.double_isStronglyConnected_iff).mpr hconn)) r s
    exact (isChainPropagating_iff_isVertexTransitive hdet hcodet).mp <|
      (G.isChainPropagating_iff).mpr <|
        (isPropagating_iff_root_propagating hddet hdtc hdroot).mpr
          ((G.isChainPropagatingVertex_iff r).mp hrprop)

/-- A non-empty connected, deterministic, and co-deterministic graph `G` is vertex-transitive iff
`G` is source- and target-complete and has a chain-propagating vertex. -/
theorem isVertexTransitive_iff_sourceTargetComplete_chainPropagating {G : LabeledGraph V A}
    (hG : G.Nonempty) (hconn : G.IsConnected)
    (hdet : G.IsDeterministic) (hcodet : G.IsCoDeterministic) :
    G.IsVertexTransitive ↔
      G.IsSourceComplete ∧ G.IsTargetComplete ∧ ∃ r : V, G.IsChainPropagatingVertex r := by
  obtain ⟨r, _, _, _⟩ := (G.nonempty_iff).mp hG
  exact isVertexTransitive_iff_sourceTargetComplete_chainPropagating_nonempty
    ⟨r⟩ hconn hdet hcodet

end ChainCommutativityAndPropagation

end LabeledGraph

end Papers.arxiv_1903_06521
