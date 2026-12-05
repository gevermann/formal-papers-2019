module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Christophe Picouleau, "On
   graceful difference labelings of disjoint unions of circuits", arXiv:1908.11300,
   https://arxiv.org/abs/1908.11300v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity

/-!
# Graceful Difference Labelings and Disjoint Unions of Circuits

This module defines graceful difference labelings (`gdl`) of finite directed graphs (`Digraph V`)
together with bounded-magnitude and unique-unit-magnitude variants, disjoint unions of directed
circuits (`circuitUnion` and `circuitListUnion`), isomorphism transport, the necessary arc-count
bound `|A| ≤ 2(|V| - 1)` for loopless digraphs, and the impossibility proofs for
`\overrightarrow{C_3}` and `\overrightarrow{C_2} + \overrightarrow{C_3}`.

## Main declarations

- `Papers.arxiv_1908_11300.diffLabel`, `Papers.arxiv_1908_11300.arcMagnitude`
- `Papers.arxiv_1908_11300.IsGracefulDifferenceLabeling`,
  `Papers.arxiv_1908_11300.HasGracefulDifferenceLabeling`
- `Papers.arxiv_1908_11300.HasBoundedGracefulDifferenceLabeling`,
  `Papers.arxiv_1908_11300.HasUniqueUnitArcGracefulDifferenceLabeling`
- `Papers.arxiv_1908_11300.circuitUnion`, `Papers.arxiv_1908_11300.circuitListUnion`
- `Papers.arxiv_1908_11300.arcCount_le_two_mul_pred_card_of_hasGracefulDifferenceLabeling`
- `Papers.arxiv_1908_11300.not_hasGracefulDifferenceLabeling_directedCycle_three`
- `Papers.arxiv_1908_11300.not_hasGracefulDifferenceLabeling_directedCycle_two_sum_three`

## Source correspondence

- `Gracefull2019.tex`:
  - Definition of difference label `f(v) - f(u)`, magnitude `|f(v) - f(u)|`, and graceful
    difference labeling `f : V → {1, ..., |V|}`: `diffLabel`, `arcMagnitude`,
    `IsGracefulDifferenceLabeling`, `HasGracefulDifferenceLabeling`.
  - Disjoint union `G_i + G_j`, `p G`, and circuit `\overrightarrow{C_k}`: `Digraph.sum`,
    `Digraph.disjointCopies`, `Digraph.directedCycle`, `circuitUnion`, `circuitListUnion`.
  - Necessary condition `|A| ≤ 2(|V| - 1)`:
    `arcCount_le_two_mul_pred_card_of_hasGracefulDifferenceLabeling`.
  - Non-existence of gdl for `\overrightarrow{C_3}` and
    `\overrightarrow{C_2} + \overrightarrow{C_3}`:
    `not_hasGracefulDifferenceLabeling_directedCycle_three`,
    `not_hasGracefulDifferenceLabeling_directedCycle_two_sum_three`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

open Finset Function

section GracefulDifferenceLabeling

variable {U V : Type*}

/-- The difference label `f(v) - f(u)` induced on a directed arc `u → v` by a vertex
labeling `f : V → ℤ`. -/
def diffLabel (f : V → ℤ) (u v : V) : ℤ := f v - f u

/-- Definitional unfolding of `diffLabel`. -/
lemma diffLabel_def (f : V → ℤ) (u v : V) : diffLabel f u v = f v - f u := rfl

/-- Evaluation of `diffLabel` on a pair of vertices. -/
@[simp, grind =] theorem diffLabel_apply (f : V → ℤ) (u v : V) : diffLabel f u v = f v - f u := rfl

/-- The magnitude `|f(v) - f(u)|` of a directed arc `u → v` under a vertex labeling `f : V → ℤ`. -/
def arcMagnitude (f : V → ℤ) (u v : V) : ℤ := |f v - f u|

/-- Definitional unfolding of `arcMagnitude`. -/
lemma arcMagnitude_def (f : V → ℤ) (u v : V) : arcMagnitude f u v = |f v - f u| := rfl

/-- Evaluation of `arcMagnitude` on a pair of vertices. -/
@[simp, grind =] theorem arcMagnitude_apply (f : V → ℤ) (u v : V) :
    arcMagnitude f u v = |f v - f u| := rfl

/-- A vertex labeling `f : V → ℤ` of a finite digraph `G` is a *graceful difference labeling*
(gdl) if `f` maps `V` bijectively onto `{1, ..., |V|}` and assigns pairwise distinct difference
labels `f(v) - f(u)` to all directed arcs `(u, v)` of `G`. -/
def IsGracefulDifferenceLabeling [Fintype V] (G : Digraph V) (f : V → ℤ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V : ℤ)) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      diffLabel f u₁ v₁ = diffLabel f u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂

/-- Definitional unfolding of `IsGracefulDifferenceLabeling`. -/
lemma isGracefulDifferenceLabeling_def [Fintype V] (G : Digraph V) (f : V → ℤ) :
    IsGracefulDifferenceLabeling G f =
      (Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V : ℤ)) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
          diffLabel f u₁ v₁ = diffLabel f u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) := rfl

/-- Characterization of `IsGracefulDifferenceLabeling`. -/
@[simp, grind =] theorem isGracefulDifferenceLabeling_iff [Fintype V] (G : Digraph V) (f : V → ℤ) :
    IsGracefulDifferenceLabeling G f ↔
      Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V : ℤ)) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
          diffLabel f u₁ v₁ = diffLabel f u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := .rfl

/-- A finite digraph `G` admits a graceful difference labeling (`gdl`). -/
def HasGracefulDifferenceLabeling [Fintype V] (G : Digraph V) : Prop :=
  ∃ f : V → ℤ, IsGracefulDifferenceLabeling G f

/-- Definitional unfolding of `HasGracefulDifferenceLabeling`. -/
lemma hasGracefulDifferenceLabeling_def [Fintype V] (G : Digraph V) :
    HasGracefulDifferenceLabeling G = ∃ f : V → ℤ, IsGracefulDifferenceLabeling G f := rfl

/-- Characterization of `HasGracefulDifferenceLabeling`. -/
@[simp, grind =] theorem hasGracefulDifferenceLabeling_iff [Fintype V] (G : Digraph V) :
    HasGracefulDifferenceLabeling G ↔ ∃ f : V → ℤ, IsGracefulDifferenceLabeling G f := .rfl

/-- A finite digraph `G` admits a graceful difference labeling in which every arc has magnitude at
most `M` and at most one arc achieves magnitude `M`. -/
def HasBoundedGracefulDifferenceLabeling [Fintype V] (G : Digraph V) (M : ℤ) : Prop :=
  ∃ f : V → ℤ, IsGracefulDifferenceLabeling G f ∧
    (∀ ⦃u v : V⦄, G.Adj u v → arcMagnitude f u v ≤ M) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      arcMagnitude f u₁ v₁ = M → arcMagnitude f u₂ v₂ = M → u₁ = u₂ ∧ v₁ = v₂

/-- Definitional unfolding of `HasBoundedGracefulDifferenceLabeling`. -/
lemma hasBoundedGracefulDifferenceLabeling_def [Fintype V] (G : Digraph V) (M : ℤ) :
    HasBoundedGracefulDifferenceLabeling G M =
      (∃ f : V → ℤ, IsGracefulDifferenceLabeling G f ∧
        (∀ ⦃u v : V⦄, G.Adj u v → arcMagnitude f u v ≤ M) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
          arcMagnitude f u₁ v₁ = M → arcMagnitude f u₂ v₂ = M → u₁ = u₂ ∧ v₁ = v₂) := rfl

/-- Every bounded graceful difference labeling yields a graceful difference labeling. -/
theorem HasBoundedGracefulDifferenceLabeling.hasGracefulDifferenceLabeling [Fintype V]
    {G : Digraph V} {M : ℤ} (h : HasBoundedGracefulDifferenceLabeling G M) :
    HasGracefulDifferenceLabeling G := by
  rcases h with ⟨f, hf, _⟩
  exact ⟨f, hf⟩

/-- A finite digraph `G` admits a graceful difference labeling with a unique arc of magnitude
`1`. -/
def HasUniqueUnitArcGracefulDifferenceLabeling [Fintype V] (G : Digraph V) : Prop :=
  ∃ f : V → ℤ, IsGracefulDifferenceLabeling G f ∧
    ∃! a : {p : V × V // G.Adj p.1 p.2}, arcMagnitude f a.1.1 a.1.2 = 1

/-- Definitional unfolding of `HasUniqueUnitArcGracefulDifferenceLabeling`. -/
lemma hasUniqueUnitArcGracefulDifferenceLabeling_def [Fintype V] (G : Digraph V) :
    HasUniqueUnitArcGracefulDifferenceLabeling G =
      (∃ f : V → ℤ, IsGracefulDifferenceLabeling G f ∧
        ∃! a : {p : V × V // G.Adj p.1 p.2}, arcMagnitude f a.1.1 a.1.2 = 1) := rfl

/-- A graceful difference labeling with a unique unit-magnitude arc yields a gdl. -/
theorem HasUniqueUnitArcGracefulDifferenceLabeling.hasGracefulDifferenceLabeling [Fintype V]
    {G : Digraph V} (h : HasUniqueUnitArcGracefulDifferenceLabeling G) :
    HasGracefulDifferenceLabeling G := by
  rcases h with ⟨f, hf, _⟩
  exact ⟨f, hf⟩

/-- Equivalence criterion for `Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V : ℤ))` on a finite
vertex set `V`: it suffices that `f` maps every vertex into `[1, |V|]` and is injective. -/
theorem bijOn_Icc_one_card_of_injOn [Fintype V] {f : V → ℤ}
    (hrange : ∀ v : V, 1 ≤ f v ∧ f v ≤ Fintype.card V) (hinj : Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V : ℤ)) := by
  refine ⟨fun v _ ↦ hrange v, hinj.injOn, ?_⟩
  have hmaps : Set.MapsTo f (Finset.univ : Finset V) (Finset.Icc (1 : ℤ) (Fintype.card V)) := by
    intro v _; exact Finset.mem_Icc.mpr (hrange v)
  have hcard : (Finset.Icc (1 : ℤ) (Fintype.card V)).card ≤ (Finset.univ : Finset V).card := by
    rw [Int.card_Icc, Finset.card_univ]; omega
  have hsurj := Finset.surjOn_of_injOn_of_card_le f hmaps hinj.injOn hcard
  intro y hy
  obtain ⟨v, _, hv⟩ := hsurj (Finset.mem_Icc.mpr hy)
  exact ⟨v, trivial, hv⟩

/-- Bounds `1 ≤ f v ≤ Fintype.card V` from `IsGracefulDifferenceLabeling G f`. -/
theorem IsGracefulDifferenceLabeling.mem_Icc [Fintype V] {G : Digraph V} {f : V → ℤ}
    (hf : IsGracefulDifferenceLabeling G f) (v : V) :
    1 ≤ f v ∧ f v ≤ Fintype.card V :=
  hf.1.mapsTo (Set.mem_univ v)

/-- Injectivity of a graceful difference labeling `f`. -/
theorem IsGracefulDifferenceLabeling.injective [Fintype V] {G : Digraph V} {f : V → ℤ}
    (hf : IsGracefulDifferenceLabeling G f) : Injective f :=
  fun _ _ h ↦ hf.1.injOn trivial trivial h

/-- Every pair of vertices (and in particular every arc) under a graceful difference labeling
has magnitude at most `Fintype.card V - 1`. -/
theorem IsGracefulDifferenceLabeling.arcMagnitude_le_pred_card [Fintype V] {G : Digraph V}
    {f : V → ℤ} (hf : IsGracefulDifferenceLabeling G f) (u v : V) :
    arcMagnitude f u v ≤ (Fintype.card V : ℤ) - 1 := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hu := hf.mem_Icc u
  have hv := hf.mem_Icc v
  rw [arcMagnitude_apply, abs_le]
  omega

/-- Transport of `IsGracefulDifferenceLabeling` along a digraph isomorphism `e : G₁.Iso G₂`. -/
theorem IsGracefulDifferenceLabeling.of_iso [Fintype U] [Fintype V] {G₁ : Digraph U}
    {G₂ : Digraph V} (e : G₁.Iso G₂) {f : V → ℤ} (hf : IsGracefulDifferenceLabeling G₂ f) :
    IsGracefulDifferenceLabeling G₁ (f ∘ e) := by
  refine ⟨?_, ?_⟩
  · have hbij : Set.BijOn e Set.univ Set.univ := e.toEquiv.bijective.bijOn_univ
    have hcard : Fintype.card U = Fintype.card V := Fintype.card_congr e.toEquiv
    rw [hcard]
    exact hf.1.comp hbij
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hdiff
    have h₁' : G₂.Adj (e u₁) (e v₁) := e.map_rel_iff.mpr h₁
    have h₂' : G₂.Adj (e u₂) (e v₂) := e.map_rel_iff.mpr h₂
    obtain ⟨hu, hv⟩ := hf.2 h₁' h₂' hdiff
    exact ⟨e.injective hu, e.injective hv⟩

/-- Isomorphism invariance of `HasGracefulDifferenceLabeling`. -/
theorem hasGracefulDifferenceLabeling_iff_of_iso [Fintype U] [Fintype V]
    {G₁ : Digraph U} {G₂ : Digraph V} (e : G₁.Iso G₂) :
    HasGracefulDifferenceLabeling G₁ ↔ HasGracefulDifferenceLabeling G₂ :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, hf.of_iso e.symm⟩, fun ⟨f, hf⟩ ↦ ⟨f ∘ e, hf.of_iso e⟩⟩

/-- Isomorphism invariance of `HasBoundedGracefulDifferenceLabeling`. -/
theorem hasBoundedGracefulDifferenceLabeling_iff_of_iso [Fintype U] [Fintype V]
    {G₁ : Digraph U} {G₂ : Digraph V} (e : G₁.Iso G₂) (M : ℤ) :
    HasBoundedGracefulDifferenceLabeling G₁ M ↔ HasBoundedGracefulDifferenceLabeling G₂ M := by
  refine ⟨fun ⟨f, hf, hle, huniq⟩ ↦ ?_, fun ⟨f, hf, hle, huniq⟩ ↦ ?_⟩
  · refine ⟨f ∘ e.symm, hf.of_iso e.symm,
      fun u v huv ↦ hle (e.symm.map_rel_iff.mpr huv), ?_⟩
    intro u₁ v₁ u₂ v₂ h₁ h₂ hm₁ hm₂
    obtain ⟨hu, hv⟩ :=
      huniq (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂) hm₁ hm₂
    exact ⟨e.symm.injective hu, e.symm.injective hv⟩
  · refine ⟨f ∘ e, hf.of_iso e, fun u v huv ↦ hle (e.map_rel_iff.mpr huv), ?_⟩
    intro u₁ v₁ u₂ v₂ h₁ h₂ hm₁ hm₂
    obtain ⟨hu, hv⟩ := huniq (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂) hm₁ hm₂
    exact ⟨e.injective hu, e.injective hv⟩

/-- Necessary arc-count condition: if a finite loopless digraph `G = (V, A)` admits a graceful
difference labeling, then `|A| ≤ 2(|V| - 1)`. -/
theorem arcCount_le_two_mul_pred_card_of_hasGracefulDifferenceLabeling [Fintype V]
    {G : Digraph V} (hloop : G.IsLoopless) (hgdl : HasGracefulDifferenceLabeling G) :
    G.arcCount ≤ 2 * (Fintype.card V - 1) := by
  classical
  obtain ⟨f, hf⟩ := hgdl
  let arcs : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2
  have harc_card : arcs.card = G.arcCount := by
    rw [Digraph.arcCount_eq_ncard, Digraph.arcSet_def, ← Set.ncard_coe_finset]
    congr 1; ext p; simp [arcs]
  let vals : Finset ℤ := Finset.Icc (-(Fintype.card V - 1 : ℤ)) (Fintype.card V - 1)
  have hmaps : Set.MapsTo (fun p : V × V ↦ diffLabel f p.1 p.2) arcs vals := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, arcs] at hp
    have hmag := hf.arcMagnitude_le_pred_card p.1 p.2
    rw [arcMagnitude_apply, abs_le] at hmag
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr hmag)
  have hinj : Set.InjOn (fun p : V × V ↦ diffLabel f p.1 p.2) arcs := by
    intro p₁ hp₁ p₂ hp₂ hdiff
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, arcs] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := hf.2 hp₁ hp₂ hdiff
    exact Prod.ext h1 h2
  have hle : arcs.card ≤ vals.card := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [harc_card] at hle
  by_cases hV : Fintype.card V = 0
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have hzero : G.arcCount = 0 := by
      rw [Digraph.arcCount_eq_ncard, Digraph.arcSet_def]
      have : {p : V × V | G.Adj p.1 p.2} = ∅ := Set.eq_empty_of_isEmpty _
      rw [this, Set.ncard_empty]
    omega
  · have hval_card : vals.card ≤ 2 * (Fintype.card V - 1) + 1 := by
      simp only [vals, Int.card_Icc]; omega
    let valsNZ : Finset ℤ := vals.erase 0
    have hmapsNZ : Set.MapsTo (fun p : V × V ↦ diffLabel f p.1 p.2) arcs valsNZ := by
      intro p hp
      have hm := hmaps hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, arcs] at hp
      have hne0 : diffLabel f p.1 p.2 ≠ 0 := by
        intro h0
        have heq : f p.2 = f p.1 := sub_eq_zero.mp h0
        exact hloop.ne_of_adj hp (hf.injective heq).symm
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne0, Finset.mem_coe.mp hm⟩)
    have hleNZ : arcs.card ≤ valsNZ.card := Finset.card_le_card_of_injOn _ hmapsNZ hinj
    rw [harc_card] at hleNZ
    have h0mem : (0 : ℤ) ∈ vals := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hNZcard : valsNZ.card = vals.card - 1 := Finset.card_erase_of_mem h0mem
    omega

/-- The directed 3-cycle `\overrightarrow{C_3}` does not admit a graceful difference labeling. -/
theorem not_hasGracefulDifferenceLabeling_directedCycle_three :
    ¬ HasGracefulDifferenceLabeling (Digraph.directedCycle 3) := by
  rintro ⟨f, hf⟩
  have h0 := hf.mem_Icc 0
  have h1 := hf.mem_Icc 1
  have h2 := hf.mem_Icc 2
  have hinj := hf.injective
  have h01 : f 0 ≠ f 1 := hinj.ne (by decide)
  have h12 : f 1 ≠ f 2 := hinj.ne (by decide)
  have h20 : f 2 ≠ f 0 := hinj.ne (by decide)
  have hadj01 : (Digraph.directedCycle 3).Adj 0 1 := by rw [Digraph.directedCycle_adj]; decide
  have hadj12 : (Digraph.directedCycle 3).Adj 1 2 := by rw [Digraph.directedCycle_adj]; decide
  have hadj20 : (Digraph.directedCycle 3).Adj 2 0 := by rw [Digraph.directedCycle_adj]; decide
  have hd0112 : diffLabel f 0 1 ≠ diffLabel f 1 2 := fun h ↦ by
    have := hf.2 hadj01 hadj12 h; exact absurd this.1 (by decide)
  have hd1220 : diffLabel f 1 2 ≠ diffLabel f 2 0 := fun h ↦ by
    have := hf.2 hadj12 hadj20 h; exact absurd this.1 (by decide)
  have hd0120 : diffLabel f 0 1 ≠ diffLabel f 2 0 := fun h ↦ by
    have := hf.2 hadj01 hadj20 h; exact absurd this.1 (by decide)
  simp only [diffLabel_apply, Fintype.card_fin, Nat.cast_ofNat] at *
  omega

/-- The disjoint union `\overrightarrow{C_2} + \overrightarrow{C_3}` does not admit a graceful
difference labeling. -/
theorem not_hasGracefulDifferenceLabeling_directedCycle_two_sum_three :
    ¬ HasGracefulDifferenceLabeling ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3)) := by
  rintro ⟨f, hf⟩
  let a0 : Fin 2 ⊕ Fin 3 := .inl 0
  let a1 : Fin 2 ⊕ Fin 3 := .inl 1
  let b0 : Fin 2 ⊕ Fin 3 := .inr 0
  let b1 : Fin 2 ⊕ Fin 3 := .inr 1
  let b2 : Fin 2 ⊕ Fin 3 := .inr 2
  have ha0 := hf.mem_Icc a0
  have ha1 := hf.mem_Icc a1
  have hb0 := hf.mem_Icc b0
  have hb1 := hf.mem_Icc b1
  have hb2 := hf.mem_Icc b2
  have hinj := hf.injective
  have hne_a0_a1 : f a0 ≠ f a1 := hinj.ne (by decide)
  have hne_a0_b0 : f a0 ≠ f b0 := hinj.ne (by decide)
  have hne_a0_b1 : f a0 ≠ f b1 := hinj.ne (by decide)
  have hne_a0_b2 : f a0 ≠ f b2 := hinj.ne (by decide)
  have hne_a1_b0 : f a1 ≠ f b0 := hinj.ne (by decide)
  have hne_a1_b1 : f a1 ≠ f b1 := hinj.ne (by decide)
  have hne_a1_b2 : f a1 ≠ f b2 := hinj.ne (by decide)
  have hne_b0_b1 : f b0 ≠ f b1 := hinj.ne (by decide)
  have hne_b1_b2 : f b1 ≠ f b2 := hinj.ne (by decide)
  have hne_b2_b0 : f b2 ≠ f b0 := hinj.ne (by decide)
  let G := (Digraph.directedCycle 2).sum (Digraph.directedCycle 3)
  have hadj_a01 : G.Adj a0 a1 := by
    change (Digraph.directedCycle 2).Adj 0 1; rw [Digraph.directedCycle_adj]; decide
  have hadj_a10 : G.Adj a1 a0 := by
    change (Digraph.directedCycle 2).Adj 1 0; rw [Digraph.directedCycle_adj]; decide
  have hadj_b01 : G.Adj b0 b1 := by
    change (Digraph.directedCycle 3).Adj 0 1; rw [Digraph.directedCycle_adj]; decide
  have hadj_b12 : G.Adj b1 b2 := by
    change (Digraph.directedCycle 3).Adj 1 2; rw [Digraph.directedCycle_adj]; decide
  have hadj_b20 : G.Adj b2 b0 := by
    change (Digraph.directedCycle 3).Adj 2 0; rw [Digraph.directedCycle_adj]; decide
  have hd1 : diffLabel f a0 a1 ≠ diffLabel f b0 b1 := fun h ↦ by
    have := hf.2 hadj_a01 hadj_b01 h; exact absurd this.1 (by decide)
  have hd2 : diffLabel f a0 a1 ≠ diffLabel f b1 b2 := fun h ↦ by
    have := hf.2 hadj_a01 hadj_b12 h; exact absurd this.1 (by decide)
  have hd3 : diffLabel f a0 a1 ≠ diffLabel f b2 b0 := fun h ↦ by
    have := hf.2 hadj_a01 hadj_b20 h; exact absurd this.1 (by decide)
  have hd4 : diffLabel f a1 a0 ≠ diffLabel f b0 b1 := fun h ↦ by
    have := hf.2 hadj_a10 hadj_b01 h; exact absurd this.1 (by decide)
  have hd5 : diffLabel f a1 a0 ≠ diffLabel f b1 b2 := fun h ↦ by
    have := hf.2 hadj_a10 hadj_b12 h; exact absurd this.1 (by decide)
  have hd6 : diffLabel f a1 a0 ≠ diffLabel f b2 b0 := fun h ↦ by
    have := hf.2 hadj_a10 hadj_b20 h; exact absurd this.1 (by decide)
  have hd7 : diffLabel f b0 b1 ≠ diffLabel f b1 b2 := fun h ↦ by
    have := hf.2 hadj_b01 hadj_b12 h; exact absurd this.1 (by decide)
  have hd8 : diffLabel f b1 b2 ≠ diffLabel f b2 b0 := fun h ↦ by
    have := hf.2 hadj_b12 hadj_b20 h; exact absurd this.1 (by decide)
  have hd9 : diffLabel f b0 b1 ≠ diffLabel f b2 b0 := fun h ↦ by
    have := hf.2 hadj_b01 hadj_b20 h; exact absurd this.1 (by decide)
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 3) : ℤ) = 5 := by decide
  simp only [diffLabel_apply, hcard] at *
  omega

/-- The empty digraph `⊥` on an empty vertex type admits a graceful difference labeling. -/
theorem hasGracefulDifferenceLabeling_bot_of_isEmpty [Fintype V] [IsEmpty V] :
    HasGracefulDifferenceLabeling (⊥ : Digraph V) := by
  refine ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v, ?_, fun u _ _ _ huv ↦ huv.elim⟩
  refine ⟨fun v _ ↦ IsEmpty.elim ‹IsEmpty V› v, fun v _ ↦ IsEmpty.elim ‹IsEmpty V› v, ?_⟩
  intro y hy
  have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
  rw [hcard] at hy
  simp only [Set.mem_Icc, Nat.cast_zero] at hy
  omega

end GracefulDifferenceLabeling

section CircuitUnions

/-- Disjoint union of directed circuits indexed by a type `ι` with circuit lengths `k : ι → ℕ`. -/
def circuitUnion {ι : Type*} (k : ι → ℕ) : Digraph ((i : ι) × Fin (k i)) where
  Adj p q := ∃ h : p.1 = q.1, (Digraph.directedCycle (k p.1)).Adj p.2 (h ▸ q.2)

/-- Definitional unfolding of `circuitUnion`. -/
lemma circuitUnion_def {ι : Type*} (k : ι → ℕ) :
    circuitUnion k =
      ⟨fun p q ↦ ∃ h : p.1 = q.1, (Digraph.directedCycle (k p.1)).Adj p.2 (h ▸ q.2)⟩ := rfl

/-- Adjacency characterization in `circuitUnion k`. -/
@[simp, grind =] theorem circuitUnion_adj {ι : Type*} (k : ι → ℕ)
    (p q : (i : ι) × Fin (k i)) :
    (circuitUnion k).Adj p q ↔
      ∃ h : p.1 = q.1, (Digraph.directedCycle (k p.1)).Adj p.2 (h ▸ q.2) := .rfl

/-- Vertex type for a list-indexed union of directed circuits, representing vertex `v` in the
`i`-th circuit of `L` (`i : Fin L.length`, `v : Fin L[i]`). -/
@[ext] structure CircuitListVertex (L : List ℕ) where
  /-- Index of the circuit component in `L`. -/
  idx : Fin L.length
  /-- Vertex index inside the `idx`-th circuit (`Fin L[idx]`). -/
  vertex : Fin L[idx]
  deriving DecidableEq

/-- Finiteness of `CircuitListVertex L` via equivalence with `(i : Fin L.length) × Fin L[i]`. -/
instance instFintypeCircuitListVertex (L : List ℕ) : Fintype (CircuitListVertex L) :=
  Fintype.ofEquiv ((i : Fin L.length) × Fin L[i])
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun q ↦ ⟨q.idx, q.vertex⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Disjoint union of directed circuits specified by a list `L : List ℕ` of circuit lengths. -/
def circuitListUnion (L : List ℕ) : Digraph (CircuitListVertex L) where
  Adj p q := p.idx = q.idx ∧ (p.vertex.1 + 1) % L[p.idx] = q.vertex.1

/-- Definitional unfolding of `circuitListUnion`. -/
lemma circuitListUnion_def (L : List ℕ) :
    circuitListUnion L =
      ⟨fun p q ↦ p.idx = q.idx ∧ (p.vertex.1 + 1) % L[p.idx] = q.vertex.1⟩ := rfl

/-- Adjacency characterization in `circuitListUnion L`. -/
@[simp, grind =] theorem circuitListUnion_adj (L : List ℕ)
    (p q : CircuitListVertex L) :
    (circuitListUnion L).Adj p q ↔ p.idx = q.idx ∧ (p.vertex.1 + 1) % L[p.idx] = q.vertex.1 := .rfl

/-- Congruence of digraph isomorphism under `Digraph.sum`. -/
def sumDigraphIso {A B C D : Type*} {G₁ : Digraph A} {G₂ : Digraph B}
    {H₁ : Digraph C} {H₂ : Digraph D} (e₁ : G₁.Iso H₁) (e₂ : G₂.Iso H₂) :
    (G₁.sum G₂).Iso (H₁.sum H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [e₁.map_rel_iff, e₂.map_rel_iff]

/-- Equivalence between `circuitUnion k` and `circuitListUnion (List.ofFn k)` for any
`n : ℕ` and `k : Fin n → ℕ`. -/
def circuitUnionFinIsoCircuitListUnion {n : ℕ} (k : Fin n → ℕ) :
    (circuitUnion k).Iso (circuitListUnion (List.ofFn k)) := by
  let e : ((i : Fin n) × Fin (k i)) ≃ CircuitListVertex (List.ofFn k) :=
    { toFun := fun x ↦
        ⟨Fin.cast List.length_ofFn.symm x.1,
          Fin.cast (by simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn]) x.2⟩
      invFun := fun q ↦ ⟨Fin.cast List.length_ofFn q.idx,
        Fin.cast (by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl) q.vertex⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        refine Sigma.ext (by simp) ?_
        exact (Fin.heq_ext_iff (by simp)).mpr rfl
      right_inv := fun q ↦ by
        rcases q with ⟨i, v⟩
        refine CircuitListVertex.ext (by simp) ?_
        exact (Fin.heq_ext_iff (by simp only [Fin.getElem_fin, List.getElem_ofFn]; simp)).mpr rfl }
  refine { toEquiv := e, map_rel_iff' := fun {p q} ↦ ?_ }
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, v⟩
  dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk, circuitUnion_adj, circuitListUnion_adj,
    Digraph.directedCycle_adj]
  constructor
  · rintro ⟨hij, hadj⟩
    have hij' : i = j := Fin.ext (by simpa using congrArg Fin.val hij)
    subst hij'
    refine ⟨rfl, ?_⟩
    simpa [List.getElem_ofFn] using hadj
  · rintro ⟨hij, hadj⟩
    have hij' : i = j := Fin.ext (by simpa using congrArg Fin.val hij)
    subst hij'
    refine ⟨rfl, ?_⟩
    simpa [List.getElem_ofFn] using hadj

/-- A single-element circuit list `[m]` is isomorphic to `Digraph.directedCycle m`. -/
def circuitListUnionSingletonIso (m : ℕ) :
    (circuitListUnion [m]).Iso (Digraph.directedCycle m) := by
  let e : CircuitListVertex [m] ≃ Fin m :=
    { toFun := fun p ↦ Fin.cast (by simp) p.vertex
      invFun := fun u ↦ ⟨0, Fin.cast (by simp) u⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        fin_cases i
        exact CircuitListVertex.ext rfl (by simp)
      right_inv := fun ⟨u, hu⟩ ↦ rfl }
  refine { toEquiv := e, map_rel_iff' := fun {p q} ↦ ?_ }
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, v⟩
  fin_cases i; fin_cases j
  dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk, circuitListUnion_adj, Digraph.directedCycle_adj]
  simp

/-- Consing `m` onto `L` decomposes `circuitListUnion (m :: L)` as
`(Digraph.directedCycle m).sum (circuitListUnion L)`. -/
def circuitListUnionConsIso (m : ℕ) (L : List ℕ) :
    (circuitListUnion (m :: L)).Iso ((Digraph.directedCycle m).sum (circuitListUnion L)) := by
  let e : CircuitListVertex (m :: L) ≃ (Fin m ⊕ CircuitListVertex L) :=
    { toFun := fun ⟨⟨val, isLt⟩, u⟩ ↦
        match val, isLt, u with
        | 0, _, u => .inl u
        | k + 1, isLt, u => .inr ⟨⟨k, Nat.lt_of_succ_lt_succ isLt⟩, u⟩
      invFun := fun x ↦ match x with
        | .inl u => ⟨0, u⟩
        | .inr q => ⟨q.idx.succ, q.vertex⟩
      left_inv := fun ⟨⟨val, isLt⟩, u⟩ ↦ by cases val <;> rfl
      right_inv := fun x ↦ by
        cases x with
        | inl u => rfl
        | inr q => rfl }
  refine { toEquiv := e, map_rel_iff' := fun {p q} ↦ ?_ }
  rcases p with ⟨⟨_ | k, isLt_i⟩, u⟩ <;> rcases q with ⟨⟨_ | l, isLt_j⟩, v⟩
  · dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp [Digraph.directedCycle_adj]
  · dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp
  · dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp
  · dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp only [Digraph.sum_adj_inr_inr, circuitListUnion_adj, Fin.ext_iff, Fin.getElem_fin,
      List.getElem_cons_succ]
    constructor
    · rintro ⟨hkl, hadj⟩
      exact ⟨by omega, hadj⟩
    · rintro ⟨hkl, hadj⟩
      exact ⟨by omega, hadj⟩

/-- Swapping the first two elements `x :: y :: L` and `y :: x :: L` yields a digraph isomorphism
between `circuitListUnion (x :: y :: L)` and `circuitListUnion (y :: x :: L)`. -/
def circuitListUnionSwapIso (x y : ℕ) (L : List ℕ) :
    (circuitListUnion (x :: y :: L)).Iso (circuitListUnion (y :: x :: L)) := by
  let swapIdx : Fin (x :: y :: L).length ≃ Fin (y :: x :: L).length :=
    { toFun := fun i ↦ Fin.cases ⟨1, by simp⟩
        (fun j ↦ Fin.cases ⟨0, by simp⟩ (fun k ↦ k.succ.succ) j) i
      invFun := fun i ↦ Fin.cases ⟨1, by simp⟩
        (fun j ↦ Fin.cases ⟨0, by simp⟩ (fun k ↦ k.succ.succ) j) i
      left_inv := fun i ↦ by
        refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
      right_inv := fun i ↦ by
        refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i }
  have hlen : ∀ i : Fin (x :: y :: L).length, (x :: y :: L)[i] = (y :: x :: L)[swapIdx i] := by
    intro i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  let e : CircuitListVertex (x :: y :: L) ≃ CircuitListVertex (y :: x :: L) :=
    { toFun := fun p ↦ ⟨swapIdx p.idx, Fin.cast (hlen p.idx) p.vertex⟩
      invFun := fun q ↦ ⟨swapIdx.symm q.idx, Fin.cast (by
        simpa using (hlen (swapIdx.symm q.idx)).symm) q.vertex⟩
      left_inv := fun p ↦ by
        rcases p with ⟨i, u⟩
        refine CircuitListVertex.ext (by simp) ?_
        exact (Fin.heq_ext_iff (by simp)).mpr rfl
      right_inv := fun q ↦ by
        rcases q with ⟨j, v⟩
        refine CircuitListVertex.ext (by simp) ?_
        exact (Fin.heq_ext_iff (by simp)).mpr rfl }
  refine { toEquiv := e, map_rel_iff' := fun {p q} ↦ ?_ }
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, v⟩
  dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk, circuitListUnion_adj]
  suffices hmod :
      (u.1 + 1) % (y :: x :: L)[swapIdx i] = v.1 ↔ (u.1 + 1) % (x :: y :: L)[i] = v.1 from
    and_congr swapIdx.injective.eq_iff hmod
  rw [← hlen i]

/-- Existence of a digraph isomorphism between `circuitListUnion L₁` and `circuitListUnion L₂`
for any list permutation `L₁.Perm L₂`. -/
theorem nonempty_circuitListUnionIso_of_perm {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂) :
    Nonempty ((circuitListUnion L₁).Iso (circuitListUnion L₂)) := by
  induction hp with
  | nil => exact ⟨RelIso.refl _⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(circuitListUnionConsIso x l₁).trans
      ((sumDigraphIso (RelIso.refl _) e).trans (circuitListUnionConsIso x l₂).symm)⟩
  | swap x y l => exact ⟨circuitListUnionSwapIso y x l⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

/-- Permutation invariance of `HasGracefulDifferenceLabeling` on `circuitListUnion`. -/
theorem hasGracefulDifferenceLabeling_circuitListUnion_of_perm {L₁ L₂ : List ℕ}
    (hp : L₁.Perm L₂) :
    HasGracefulDifferenceLabeling (circuitListUnion L₁) ↔
      HasGracefulDifferenceLabeling (circuitListUnion L₂) := by
  obtain ⟨e⟩ := nonempty_circuitListUnionIso_of_perm hp
  exact hasGracefulDifferenceLabeling_iff_of_iso e

/-- Disjoint union of `n` copies of `Digraph.directedCycle k` is isomorphic to
`circuitListUnion (List.replicate n k)`. -/
def disjointCopiesDirectedCycleIsoCircuitListUnion (n k : ℕ) :
    (Digraph.disjointCopies (Fin n) (Digraph.directedCycle k)).Iso
      (circuitListUnion (List.replicate n k)) := by
  let e : (Fin n × Fin k) ≃ CircuitListVertex (List.replicate n k) :=
    { toFun := fun p ↦ ⟨Fin.cast List.length_replicate.symm p.1, Fin.cast (by simp) p.2⟩
      invFun := fun q ↦ (Fin.cast List.length_replicate q.idx, Fin.cast (by simp) q.vertex)
      left_inv := fun ⟨i, u⟩ ↦ by ext <;> simp
      right_inv := fun q ↦ by
        rcases q with ⟨j, v⟩
        refine CircuitListVertex.ext (by simp) ?_
        exact (Fin.heq_ext_iff (by simp)).mpr rfl }
  refine { toEquiv := e, map_rel_iff' := fun {p q} ↦ ?_ }
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, v⟩
  dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Digraph.disjointCopies_adj,
    circuitListUnion_adj, Digraph.directedCycle_adj]
  simp [Fin.ext_iff]

end CircuitUnions

end Papers.arxiv_1908_11300
