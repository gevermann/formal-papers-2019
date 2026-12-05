module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Average-Case Subgraph Isomorphism

This module defines the fundamental graph-theoretic objects of Rosenthal (IPEC 2019):

* Colored subgraph isomorphism `GSub` and `SubSet` (Definition 2.1).
* Threshold weightings `ThresholdWeighting` ($\theta(G)$), modularity (Lemma 6.4),
  the Markov chain construction (Example 3.2, Equation (1)), and the canonical uniform-walk
  threshold weighting $\Delta_\circ$ (Definition 3.3).
* Union sequences `IsUnionSeq` ($\mathrm{Seq}(G)$), $\kappa_\Delta(G)$, and $\kappa(G)$
  (Definition 3.6).
* Clique blow-ups `blowup` ($G^{(q)}$) and the embedding parameter `emb` ($\mathrm{emb}(G)$,
  Definition 4.1).
-/

public section

namespace Papers.lipics_ipec_2019_24

open Finset SimpleGraph
open scoped BigOperators

section ColoredSubgraphIso

variable {V W : Type*}

/-- A map `f : V → W` witnesses a colored subgraph isomorphism from `G` into `(X, χ)` if `f`
respects the coloring (`χ (f v) = v`) and maps edges of `G` to edges of `X`. -/
def IsColoredSubgraphIso (G : SimpleGraph V) (X : SimpleGraph W) (χ : W → V) (f : V → W) : Prop :=
  (∀ v, χ (f v) = v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → X.Adj (f u) (f v)

/-- Any colored subgraph isomorphism map is injective. -/
theorem IsColoredSubgraphIso.injective {G : SimpleGraph V} {X : SimpleGraph W} {χ : W → V}
    {f : V → W} (hf : IsColoredSubgraphIso G X χ f) : Function.Injective f :=
  Function.LeftInverse.injective hf.1

/-- **Definition 2.1 (Colored subgraph isomorphism problem `G-SUB(X)`)**: `X` (with coloring
`χ : W → V`) contains a subgraph `G'` such that `χ` restricted to `V(G')` is an isomorphism
from `G'` to `G`. -/
def GSub (G : SimpleGraph V) (X : SimpleGraph W) (χ : W → V) : Prop :=
  ∃ f : V → W, IsColoredSubgraphIso G X χ f

/-- Equivalence between `GSub G X χ` and the literal subgraph-isomorphism formulation of
Definition 2.1: there exists `G' : X.Subgraph` such that `χ ∘ Subtype.val : G'.verts → V`
induces a graph isomorphism `G'.coe ≃g G`. -/
theorem gSub_iff_exists_subgraph_iso (G : SimpleGraph V) (X : SimpleGraph W) (χ : W → V) :
    GSub G X χ ↔
      ∃ G' : X.Subgraph, ∃ e : G'.coe ≃g G, ∀ x : G'.verts, e x = χ x.1 := by
  constructor
  · rintro ⟨f, hχ, hadj⟩
    let G' : X.Subgraph :=
      { verts := Set.range f
        Adj := fun x y => ∃ u v, f u = x ∧ f v = y ∧ G.Adj u v
        adj_sub := by rintro x y ⟨u, v, rfl, rfl, h⟩; exact hadj h
        edge_vert := by rintro x y ⟨u, v, rfl, rfl, _⟩; exact ⟨u, rfl⟩
        symm := ⟨fun _ _ ⟨u, v, hu, hv, h⟩ => ⟨v, u, hv, hu, h.symm⟩⟩ }
    have hfinj : Function.Injective f := Function.LeftInverse.injective hχ
    let e : G'.coe ≃g G :=
      { toFun := fun x => χ x.1
        invFun := fun v => ⟨f v, v, rfl⟩
        left_inv := by
          rintro ⟨x, v, rfl⟩
          exact Subtype.ext (by simp [hχ])
        right_inv := fun v => hχ v
        map_rel_iff' := by
          rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
          simp only [Equiv.coe_fn_mk, hχ, Subgraph.coe_adj]
          constructor
          · intro h; exact ⟨u, v, rfl, rfl, h⟩
          · rintro ⟨u', v', hu', hv', h⟩
            rw [← hfinj hu', ← hfinj hv']
            exact h }
    exact ⟨G', e, fun _ => rfl⟩
  · rintro ⟨G', e, he⟩
    refine ⟨fun v => (e.symm v).1, fun v => ?_, fun u v huv => ?_⟩
    · rw [← he (e.symm v), e.apply_symm_apply]
    · have hadj' : G'.coe.Adj (e.symm u) (e.symm v) := (e.symm.map_adj_iff).mpr huv
      exact G'.adj_sub hadj'

/-- The set `Sub_X(H)` of `H`-colored subgraphs of `X`, identified with maps `H.verts → W`
respecting the coloring `χ` and preserving adjacency of `H`. -/
def SubSet {G : SimpleGraph V} (H : G.Subgraph) (X : SimpleGraph W) (χ : W → V) :
    Set (H.verts → W) :=
  {f | (∀ u : H.verts, χ (f u) = u.1) ∧ ∀ ⦃u v : H.verts⦄, H.Adj u.1 v.1 → X.Adj (f u) (f v)}

/-- `GSub G X χ` holds iff `Sub_X(⊤)` is nonempty. -/
theorem gSub_iff_subSet_top_nonempty (G : SimpleGraph V) (X : SimpleGraph W) (χ : W → V) :
    GSub G X χ ↔ (SubSet (⊤ : G.Subgraph) X χ).Nonempty := by
  constructor
  · rintro ⟨f, hχ, hadj⟩
    exact ⟨fun u => f u.1, fun u => hχ u.1, fun _ _ h => hadj h⟩
  · rintro ⟨f, hχ, hadj⟩
    refine ⟨fun v => f ⟨v, trivial⟩, fun v => hχ ⟨v, trivial⟩, fun u v huv => ?_⟩
    exact hadj (show (⊤ : G.Subgraph).Adj u v from huv)

end ColoredSubgraphIso

section SubgraphHelpers

variable {V : Type*}

/-- The single-edge subgraph of `G` consisting of `{u, v}` and the edge `s(u, v)`. -/
def singleEdgeSubgraph (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : G.Subgraph where
  verts := {u, v}
  Adj x y := (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  adj_sub := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h
    · exact h.symm
  edge_vert := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp
  symm := ⟨fun _ _ h => h.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)⟩

@[simp]
theorem singleEdgeSubgraph_verts (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (singleEdgeSubgraph G h).verts = {u, v} := by
  unfold singleEdgeSubgraph; rfl

@[simp]
theorem singleEdgeSubgraph_adj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) (a b : V) :
    (singleEdgeSubgraph G h).Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  unfold singleEdgeSubgraph; rfl

theorem singleEdgeSubgraph_edgeSet (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (singleEdgeSubgraph G h).edgeSet = {s(u, v)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Subgraph.mem_edgeSet, singleEdgeSubgraph, Set.mem_singleton_iff, Sym2.eq_iff]

/-- The single-vertex edgeless subgraph of `G` on `{u}`. -/
def singleVertSubgraph (G : SimpleGraph V) (u : V) : G.Subgraph where
  verts := {u}
  Adj _ _ := False
  adj_sub h := h.elim
  edge_vert h := h.elim
  symm := ⟨fun _ _ h => h.elim⟩

@[simp]
theorem singleVertSubgraph_verts (G : SimpleGraph V) (u : V) :
    (singleVertSubgraph G u).verts = {u} := by
  unfold singleVertSubgraph; rfl

@[simp]
theorem singleVertSubgraph_adj (G : SimpleGraph V) (u a b : V) :
    (singleVertSubgraph G u).Adj a b ↔ False := by
  unfold singleVertSubgraph; rfl

end SubgraphHelpers

section ThresholdWeightings

variable {V : Type*} [Fintype V]

/-- A finite set of vertices of a subgraph `H` of `G`. -/
noncomputable def subgraphVertsFinset {G : SimpleGraph V} (H : G.Subgraph) : Finset V :=
  by classical exact H.verts.toFinset

/-- A finite set of edges of a subgraph `H` of `G`. -/
noncomputable def subgraphEdgesFinset {G : SimpleGraph V} (H : G.Subgraph) : Finset (Sym2 V) :=
  by classical exact H.edgeSet.toFinset

@[simp]
theorem mem_subgraphVertsFinset {G : SimpleGraph V} {H : G.Subgraph} {v : V} :
    v ∈ subgraphVertsFinset H ↔ v ∈ H.verts := by
  classical simp [subgraphVertsFinset]

@[simp]
theorem mem_subgraphEdgesFinset {G : SimpleGraph V} {H : G.Subgraph} {e : Sym2 V} :
    e ∈ subgraphEdgesFinset H ↔ e ∈ H.edgeSet := by
  classical simp [subgraphEdgesFinset]

theorem subgraphVertsFinset_sup [DecidableEq V] {G : SimpleGraph V} (A B : G.Subgraph) :
    subgraphVertsFinset (A ⊔ B) = subgraphVertsFinset A ∪ subgraphVertsFinset B := by
  ext v; simp

theorem subgraphVertsFinset_inf [DecidableEq V] {G : SimpleGraph V} (A B : G.Subgraph) :
    subgraphVertsFinset (A ⊓ B) = subgraphVertsFinset A ∩ subgraphVertsFinset B := by
  ext v; simp

theorem subgraphEdgesFinset_sup [DecidableEq V] {G : SimpleGraph V} (A B : G.Subgraph) :
    subgraphEdgesFinset (A ⊔ B) = subgraphEdgesFinset A ∪ subgraphEdgesFinset B := by
  ext e
  simp only [mem_subgraphEdgesFinset, Finset.mem_union]
  induction e using Sym2.ind with
  | _ u v => simp [Subgraph.mem_edgeSet]

theorem subgraphEdgesFinset_inf [DecidableEq V] {G : SimpleGraph V} (A B : G.Subgraph) :
    subgraphEdgesFinset (A ⊓ B) = subgraphEdgesFinset A ∩ subgraphEdgesFinset B := by
  ext e
  simp only [mem_subgraphEdgesFinset, Finset.mem_inter]
  induction e using Sym2.ind with
  | _ u v => simp [Subgraph.mem_edgeSet]

/-- Vertex weight sum `α(H)` for a subgraph `H ⊆ G`. -/
noncomputable def alphaSum {G : SimpleGraph V} (α : V → ℝ) (H : G.Subgraph) : ℝ :=
  ∑ v ∈ subgraphVertsFinset H, α v

theorem alphaSum_def {G : SimpleGraph V} (α : V → ℝ) (H : G.Subgraph) :
    alphaSum α H = ∑ v ∈ subgraphVertsFinset H, α v := by
  unfold alphaSum; rfl

/-- Edge weight sum `β(H)` for a subgraph `H ⊆ G`. -/
noncomputable def betaSum {G : SimpleGraph V} (β : Sym2 V → ℝ) (H : G.Subgraph) : ℝ :=
  ∑ e ∈ subgraphEdgesFinset H, β e

theorem betaSum_def {G : SimpleGraph V} (β : Sym2 V → ℝ) (H : G.Subgraph) :
    betaSum β H = ∑ e ∈ subgraphEdgesFinset H, β e := by
  unfold betaSum; rfl

/-- **Definition 3.1 (Threshold weighting $\theta(G)$)**: a pair `(α, β)` with `α : V → [0, 1]`
and `β : E(G) → [0, 2]` (extended by `0` outside `E(G)`) such that `Δ(H) = α(H) - β(H) ≥ 0` for
every subgraph `H ⊆ G` and `Δ(G) = 0`. -/
structure ThresholdWeighting (G : SimpleGraph V) where
  /-- Vertex weights `α : V → ℝ`. -/
  α : V → ℝ
  /-- Edge weights `β : Sym2 V → ℝ`, zero outside `G.edgeSet`. -/
  β : Sym2 V → ℝ
  /-- Edge weights vanish on non-edges. -/
  β_support : ∀ e, e ∉ G.edgeSet → β e = 0
  /-- Vertex weights are nonnegative. -/
  α_nonneg : ∀ v, 0 ≤ α v
  /-- Vertex weights are at most `1`. -/
  α_le_one : ∀ v, α v ≤ 1
  /-- Edge weights are nonnegative. -/
  β_nonneg : ∀ e, 0 ≤ β e
  /-- Edge weights are at most `2`. -/
  β_le_two : ∀ e, β e ≤ 2
  /-- `Δ(H) ≥ 0` for every subgraph `H ⊆ G`. -/
  delta_nonneg : ∀ H : G.Subgraph, 0 ≤ alphaSum α H - betaSum β H
  /-- `Δ(G) = 0`. -/
  delta_top : alphaSum α (⊤ : G.Subgraph) - betaSum β (⊤ : G.Subgraph) = 0

namespace ThresholdWeighting

variable {G : SimpleGraph V}

@[ext]
theorem ext {Δ₁ Δ₂ : ThresholdWeighting G} (hα : Δ₁.α = Δ₂.α) (hβ : Δ₁.β = Δ₂.β) : Δ₁ = Δ₂ := by
  cases Δ₁; cases Δ₂; congr

/-- The functional `Δ(H) = α(H) - β(H)` for a threshold weighting `Δ` and subgraph `H ⊆ G`. -/
noncomputable def delta (Δ : ThresholdWeighting G) (H : G.Subgraph) : ℝ :=
  alphaSum Δ.α H - betaSum Δ.β H

theorem delta_def (Δ : ThresholdWeighting G) (H : G.Subgraph) :
    Δ.delta H = alphaSum Δ.α H - betaSum Δ.β H := by
  unfold delta; rfl

@[simp]
theorem delta_bot (Δ : ThresholdWeighting G) : Δ.delta ⊥ = 0 := by
  simp [delta, alphaSum, betaSum, subgraphVertsFinset, subgraphEdgesFinset]

@[simp]
theorem delta_top_eq (Δ : ThresholdWeighting G) : Δ.delta ⊤ = 0 :=
  Δ.delta_top

theorem delta_nonneg' (Δ : ThresholdWeighting G) (H : G.Subgraph) : 0 ≤ Δ.delta H :=
  Δ.delta_nonneg H

theorem delta_le_card_verts (Δ : ThresholdWeighting G) (H : G.Subgraph) :
    Δ.delta H ≤ (subgraphVertsFinset H).card := by
  unfold delta alphaSum betaSum
  have hβ : 0 ≤ ∑ e ∈ subgraphEdgesFinset H, Δ.β e :=
    Finset.sum_nonneg fun e _ => Δ.β_nonneg e
  have hα : ∑ v ∈ subgraphVertsFinset H, Δ.α v ≤ (subgraphVertsFinset H).card := by
    calc ∑ v ∈ subgraphVertsFinset H, Δ.α v
        ≤ ∑ _v ∈ subgraphVertsFinset H, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ => Δ.α_le_one v
      _ = (subgraphVertsFinset H).card := by simp
  linarith

theorem delta_le_card (Δ : ThresholdWeighting G) (H : G.Subgraph) :
    Δ.delta H ≤ Fintype.card V :=
  (Δ.delta_le_card_verts H).trans (by exact_mod_cast Finset.card_le_univ _)

/-- The trivial all-zero threshold weighting `(0, 0) ∈ θ(G)`. -/
noncomputable def zero (G : SimpleGraph V) : ThresholdWeighting G where
  α := fun _ => 0
  β := fun _ => 0
  β_support _ _ := rfl
  α_nonneg _ := le_rfl
  α_le_one _ := zero_le_one
  β_nonneg _ := le_rfl
  β_le_two _ := by norm_num
  delta_nonneg H := by simp [alphaSum, betaSum]
  delta_top := by simp [alphaSum, betaSum]

/-- Remark in Section 3.1: `α ≥ 0` and `β ≤ 2` follow automatically from `α ≤ 1`, `β ≥ 0`,
and `Δ(H) ≥ 0` for all `H ⊆ G`. -/
noncomputable def mkOfDeltaNonneg (α : V → ℝ) (β : Sym2 V → ℝ)
    (hsupp : ∀ e, e ∉ G.edgeSet → β e = 0)
    (hα1 : ∀ v, α v ≤ 1)
    (hβ0 : ∀ e, 0 ≤ β e)
    (hnonneg : ∀ H : G.Subgraph, 0 ≤ alphaSum α H - betaSum β H)
    (htop : alphaSum α (⊤ : G.Subgraph) - betaSum β (⊤ : G.Subgraph) = 0) :
    ThresholdWeighting G where
  α := α
  β := β
  β_support := hsupp
  α_nonneg v := by
    classical
    have h := hnonneg (singleVertSubgraph G v)
    have hv : subgraphVertsFinset (singleVertSubgraph G v) = {v} := by
      ext x; simp [singleVertSubgraph]
    have he : subgraphEdgesFinset (singleVertSubgraph G v) = ∅ := by
      ext e; induction e using Sym2.ind with
      | _ x y => simp [Subgraph.mem_edgeSet, singleVertSubgraph]
    simp only [alphaSum, betaSum, hv, he, Finset.sum_singleton, Finset.sum_empty, sub_zero] at h
    exact h
  α_le_one := hα1
  β_nonneg := hβ0
  β_le_two e := by
    classical
    by_cases he : e ∈ G.edgeSet
    · induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := he
        have hne : u ≠ v := hadj.ne
        have h := hnonneg (singleEdgeSubgraph G hadj)
        have hv : subgraphVertsFinset (singleEdgeSubgraph G hadj) = {u, v} := by
          ext x; simp
        have hed : subgraphEdgesFinset (singleEdgeSubgraph G hadj) = {s(u, v)} := by
          ext x; simp [singleEdgeSubgraph_edgeSet]
        simp only [alphaSum, betaSum, hv, hed, Finset.sum_pair hne, Finset.sum_singleton] at h
        linarith [hα1 u, hα1 v]
    · rw [hsupp e he]; norm_num
  delta_nonneg := hnonneg
  delta_top := htop

@[simp]
theorem mkOfDeltaNonneg_α (α : V → ℝ) (β : Sym2 V → ℝ)
    (hsupp : ∀ e, e ∉ G.edgeSet → β e = 0)
    (hα1 : ∀ v, α v ≤ 1) (hβ0 : ∀ e, 0 ≤ β e)
    (hnonneg : ∀ H : G.Subgraph, 0 ≤ alphaSum α H - betaSum β H)
    (htop : alphaSum α (⊤ : G.Subgraph) - betaSum β (⊤ : G.Subgraph) = 0) :
    (mkOfDeltaNonneg α β hsupp hα1 hβ0 hnonneg htop).α = α := by
  unfold mkOfDeltaNonneg; rfl

@[simp]
theorem mkOfDeltaNonneg_β (α : V → ℝ) (β : Sym2 V → ℝ)
    (hsupp : ∀ e, e ∉ G.edgeSet → β e = 0)
    (hα1 : ∀ v, α v ≤ 1) (hβ0 : ∀ e, 0 ≤ β e)
    (hnonneg : ∀ H : G.Subgraph, 0 ≤ alphaSum α H - betaSum β H)
    (htop : alphaSum α (⊤ : G.Subgraph) - betaSum β (⊤ : G.Subgraph) = 0) :
    (mkOfDeltaNonneg α β hsupp hα1 hβ0 hnonneg htop).β = β := by
  unfold mkOfDeltaNonneg; rfl

@[simp]
theorem mkOfDeltaNonneg_delta (α : V → ℝ) (β : Sym2 V → ℝ)
    (hsupp : ∀ e, e ∉ G.edgeSet → β e = 0)
    (hα1 : ∀ v, α v ≤ 1) (hβ0 : ∀ e, 0 ≤ β e)
    (hnonneg : ∀ H : G.Subgraph, 0 ≤ alphaSum α H - betaSum β H)
    (htop : alphaSum α (⊤ : G.Subgraph) - betaSum β (⊤ : G.Subgraph) = 0) (H : G.Subgraph) :
    (mkOfDeltaNonneg α β hsupp hα1 hβ0 hnonneg htop).delta H =
      alphaSum α H - betaSum β H := by
  rw [delta_def, mkOfDeltaNonneg_α, mkOfDeltaNonneg_β]

/-- **Lemma 6.4 (Modularity of $\Delta$)**: for all subgraphs `A, B ⊆ G`,
`Δ(A) + Δ(B) = Δ(A ∩ B) + Δ(A ∪ B)`. -/
theorem delta_add_delta (Δ : ThresholdWeighting G) (A B : G.Subgraph) :
    Δ.delta A + Δ.delta B = Δ.delta (A ⊓ B) + Δ.delta (A ⊔ B) := by
  classical
  unfold delta alphaSum betaSum
  rw [subgraphVertsFinset_inf, subgraphVertsFinset_sup,
    subgraphEdgesFinset_inf, subgraphEdgesFinset_sup]
  have hv := Finset.sum_union_inter (s₁ := subgraphVertsFinset A)
    (s₂ := subgraphVertsFinset B) (f := Δ.α)
  have he := Finset.sum_union_inter (s₁ := subgraphEdgesFinset A)
    (s₂ := subgraphEdgesFinset B) (f := Δ.β)
  linarith

/-- Adding edges without changing the vertex set cannot increase `Δ`. -/
theorem delta_le_of_verts_eq_of_le (Δ : ThresholdWeighting G) {A B : G.Subgraph}
    (hv : A.verts = B.verts) (hle : A ≤ B) : Δ.delta B ≤ Δ.delta A := by
  unfold delta alphaSum betaSum
  have hvf : subgraphVertsFinset A = subgraphVertsFinset B := by
    ext v; simp [hv]
  have hef : subgraphEdgesFinset A ⊆ subgraphEdgesFinset B := by
    intro e he
    rw [mem_subgraphEdgesFinset] at he ⊢
    exact Subgraph.edgeSet_mono hle he
  rw [hvf]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hef (fun e _ _ => Δ.β_nonneg e)
  linarith

/-- Adding a subgraph increases `Δ` by at most the `Δ`-value of the added part. -/
theorem delta_sup_le_add (Δ : ThresholdWeighting G) (A B : G.Subgraph) :
    Δ.delta (A ⊔ B) ≤ Δ.delta A + Δ.delta B := by
  linarith [Δ.delta_add_delta A B, Δ.delta_nonneg' (A ⊓ B)]

/-- For vertex-disjoint subgraphs `A` and `B`, `Δ(A ⊔ B) = Δ(A) + Δ(B)`. -/
theorem delta_sup_of_disjoint (Δ : ThresholdWeighting G) {A B : G.Subgraph}
    (hdisj : Disjoint A.verts B.verts) :
    Δ.delta (A ⊔ B) = Δ.delta A + Δ.delta B := by
  have hinf : A ⊓ B = ⊥ := by
    ext v
    · simp only [Subgraph.verts_inf, Set.mem_inter_iff, Subgraph.verts_bot,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hA, hB⟩
      exact Set.disjoint_left.mp hdisj hA hB
    · simp only [Subgraph.inf_adj, Subgraph.not_bot_adj, iff_false]
      exact fun ⟨hA, hB⟩ => Set.disjoint_left.mp hdisj (A.edge_vert hA) (B.edge_vert hB)
  have h := Δ.delta_add_delta A B
  rw [hinf, Δ.delta_bot, zero_add] at h
  exact h.symm

end ThresholdWeighting

/-! ### Example 3.2 (Markov Chains) and Definition 3.3 ($\Delta_\circ$) -/

/-- Auxiliary symmetric edge weight `M u v + M v u` for an undirected edge `e : Sym2 V`. -/
noncomputable def markovBeta (G : SimpleGraph V) (M : V → V → ℝ) : Sym2 V → ℝ := by
  classical
  exact Sym2.lift ⟨fun u v => if G.Adj u v then M u v + M v u else 0,
    fun u v => by
      by_cases h : G.Adj u v
      · simp [h, h.symm, add_comm]
      · have h' : ¬ G.Adj v u := fun hv => h hv.symm
        simp [h, h']⟩

omit [Fintype V] in
theorem markovBeta_mk (G : SimpleGraph V) (M : V → V → ℝ) (u v : V) :
    markovBeta G M s(u, v) = @ite ℝ (G.Adj u v) (Classical.propDecidable _) (M u v + M v u) 0 := by
  unfold markovBeta; rfl

/-- Double-counting identity for `betaSum (markovBeta G M) H`: summing `M u v + M v u` over
undirected edges of `H` equals summing `M u v` over ordered adjacent pairs `(u, v)` in `H`. -/
private theorem betaSum_markovBeta (G : SimpleGraph V) (M : V → V → ℝ) (H : G.Subgraph) :
    betaSum (markovBeta G M) H =
      ∑ v ∈ subgraphVertsFinset H,
        ∑ u ∈ @Finset.filter V (fun u => H.Adj u v) (Classical.decPred _) Finset.univ,
          M u v := by
  classical
  have h1 : 2 * betaSum (markovBeta G M) H =
      ∑ v ∈ subgraphVertsFinset H,
        ∑ u ∈ (Finset.univ.filter fun u => H.Adj u v), (M u v + M v u) := by
    unfold betaSum
    have hdart :
        ∑ v ∈ subgraphVertsFinset H,
          ∑ u ∈ (Finset.univ.filter fun u => H.Adj u v), (M u v + M v u) =
        ∑ p ∈ (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2),
          (M p.1 p.2 + M p.2 p.1) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨v, u⟩ hp
        simp only [Finset.mem_sigma, mem_subgraphVertsFinset, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp ⊢
        exact hp.2
      · rintro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
          mem_subgraphVertsFinset] at hp ⊢
        exact ⟨H.edge_vert hp.symm, hp⟩
      · rintro ⟨v, u⟩ _; rfl
      · rintro ⟨u, v⟩ _; rfl
      · rintro ⟨v, u⟩ _; simp [add_comm]
    rw [hdart]
    have hfiber :
        ∑ p ∈ (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2), (M p.1 p.2 + M p.2 p.1) =
        ∑ e ∈ subgraphEdgesFinset H,
          ∑ p ∈ (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ s(p.1, p.2) = e),
            (M p.1 p.2 + M p.2 p.1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
        (t := subgraphEdgesFinset H)]
      · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp [Finset.mem_filter]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [mem_subgraphEdgesFinset, Subgraph.mem_edgeSet]
        exact hp
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [mem_subgraphEdgesFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he
      have hne : a ≠ b := (H.adj_sub hab).ne
      have hset : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · exact fun h => h.2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1), markovBeta_mk]
      simp only [H.adj_sub hab, ↓reduceIte]
      ring
  have h2 :
      ∑ v ∈ subgraphVertsFinset H,
        ∑ u ∈ (Finset.univ.filter fun u => H.Adj u v), M v u =
      ∑ v ∈ subgraphVertsFinset H,
        ∑ u ∈ (Finset.univ.filter fun u => H.Adj u v), M u v := by
    simp_rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨v, u⟩ hp
      simp only [Finset.mem_sigma, mem_subgraphVertsFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      exact ⟨H.edge_vert hp.2, hp.2.symm⟩
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_sigma, mem_subgraphVertsFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      exact ⟨H.edge_vert hp.2, hp.2.symm⟩
    · rintro ⟨v, u⟩ _; rfl
    · rintro ⟨u, v⟩ _; rfl
    · rintro ⟨v, u⟩ _; rfl
  have h3 :
      ∑ v ∈ subgraphVertsFinset H,
        ∑ u ∈ (Finset.univ.filter fun u => H.Adj u v), (M u v + M v u) =
      2 * ∑ v ∈ subgraphVertsFinset H,
        ∑ u ∈ (Finset.univ.filter fun u => H.Adj u v), M u v := by
    simp_rw [Finset.sum_add_distrib]
    rw [h2]; ring
  linarith

/-- **Example 3.2 (Markov Chains, Equation (1))**: for a column-stochastic matrix `M` supported
on the diagonal and edges of `G`, `α(u) = 1 - M u u` and `β(uv) = M u v + M v u` satisfy
`Δ(H) = ∑_{v ∈ V(H)} ∑_{u : uv ∈ E(G) \ E(H)} M u v`. -/
theorem markov_delta_eq (G : SimpleGraph V) (M : V → V → ℝ)
    (hcol : ∀ v, ∑ u : V, M u v = 1)
    (hsupp : ∀ u v, M u v ≠ 0 → u = v ∨ G.Adj u v)
    (H : G.Subgraph) :
    alphaSum (fun u => 1 - M u u) H - betaSum (markovBeta G M) H =
      ∑ v ∈ subgraphVertsFinset H,
        ∑ u ∈ @Finset.filter V (fun u => G.Adj u v ∧ ¬ H.Adj u v)
            (Classical.decPred _) Finset.univ,
          M u v := by
  classical
  rw [betaSum_markovBeta]
  unfold alphaSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have htot : 1 - M v v = ∑ u ∈ (Finset.univ.filter fun u => G.Adj u v), M u v := by
    have h1 := hcol v
    have hsplit : ∑ u : V, M u v =
        M v v + ∑ u ∈ (Finset.univ.filter fun u => G.Adj u v), M u v := by
      have hsub : (Finset.univ.filter fun u => G.Adj u v) ⊆ Finset.univ.erase v := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hu ⊢
        exact ⟨hu.ne, trivial⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      congr 1
      symm
      refine Finset.sum_subset hsub fun u hu hnot => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      by_contra hne
      rcases hsupp u v hne with rfl | hadj
      · exact hu rfl
      · exact hnot hadj
    linarith
  rw [htot]
  have hpart : (Finset.univ.filter fun u => G.Adj u v) =
      (Finset.univ.filter fun u => H.Adj u v) ∪
        (Finset.univ.filter fun u => G.Adj u v ∧ ¬ H.Adj u v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h; by_cases hh : H.Adj u v <;> simp [h, hh]
    · rintro (hh | ⟨h, _⟩)
      · exact H.adj_sub hh
      · exact h
  have hdisj : Disjoint (Finset.univ.filter fun u => H.Adj u v)
      (Finset.univ.filter fun u => G.Adj u v ∧ ¬ H.Adj u v) := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2; exact h2.2 h1
  rw [hpart, Finset.sum_union hdisj]
  simp only [add_sub_cancel_left]
  convert rfl

/-- **Example 3.2 (Markov Chains)**: every column-stochastic matrix `M` supported on the diagonal
and edges of `G` induces a threshold weighting in `θ(G)`. -/
noncomputable def markovWeighting (G : SimpleGraph V) (M : V → V → ℝ)
    (hM0 : ∀ u v, 0 ≤ M u v)
    (hcol : ∀ v, ∑ u : V, M u v = 1)
    (hsupp : ∀ u v, M u v ≠ 0 → u = v ∨ G.Adj u v) : ThresholdWeighting G :=
  ThresholdWeighting.mkOfDeltaNonneg
    (fun u => 1 - M u u)
    (markovBeta G M)
    (fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        rw [markovBeta_mk]
        have hnot : ¬ G.Adj u v := he
        simp [hnot])
    (fun v => by linarith [hM0 v v])
    (fun e => by
      induction e using Sym2.ind with
      | _ u v =>
        rw [markovBeta_mk]
        split_ifs
        · linarith [hM0 u v, hM0 v u]
        · exact le_rfl)
    (fun H => by
      rw [markov_delta_eq G M hcol hsupp H]
      exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => hM0 u v)
    (by
      classical
      rw [markov_delta_eq G M hcol hsupp ⊤]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.top_adj] at hu
      exact (hu.2 hu.1).elim)

/-- **Definition 3.3 ($\Delta_\circ = (1, \beta_\circ)$)**: for a graph `G` with no isolated
vertices, the threshold weighting induced by the uniform random walk `M u v = 𝟙{uv ∈ E} / deg(v)`.
-/
noncomputable def uniformWalkWeighting (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) : ThresholdWeighting G :=
  markovWeighting G
    (fun u v => if G.Adj u v then (1 : ℝ) / (G.degree v : ℝ) else 0)
    (fun u v => by split_ifs <;> positivity)
    (fun v => by
      have hdeg : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnoiso v).ne'
      have hsum : ∑ u : V, (if G.Adj u v then (1 : ℝ) / (G.degree v : ℝ) else 0) =
          ∑ _u ∈ G.neighborFinset v, (1 : ℝ) / (G.degree v : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [SimpleGraph.mem_neighborFinset, adj_comm]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      field_simp [hdeg])
    (fun u v h => by
      right
      by_contra hn
      exact h (by simp [hn]))

@[simp]
theorem uniformWalkWeighting_α (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) (v : V) :
    (uniformWalkWeighting G hnoiso).α v = 1 := by
  simp [uniformWalkWeighting, markovWeighting, ThresholdWeighting.mkOfDeltaNonneg]

theorem uniformWalkWeighting_β_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) {u v : V} (h : G.Adj u v) :
    (uniformWalkWeighting G hnoiso).β s(u, v) =
      1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ) := by
  simp [uniformWalkWeighting, markovWeighting, ThresholdWeighting.mkOfDeltaNonneg,
    markovBeta_mk, h, h.symm, add_comm]

theorem uniformWalkWeighting_β_of_regular (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) {u v : V} (h : G.Adj u v) :
    (uniformWalkWeighting G (fun w => by rw [hreg w]; exact hd)).β s(u, v) = 2 / (d : ℝ) := by
  rw [uniformWalkWeighting_β_of_adj G (fun w => by rw [hreg w]; exact hd) h, hreg u, hreg v]
  ring

theorem uniformWalkWeighting_delta_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) (H : G.Subgraph) :
    (uniformWalkWeighting G hnoiso).delta H =
      ∑ v ∈ subgraphVertsFinset H,
        ∑ _u ∈ @Finset.filter V (fun u => G.Adj u v ∧ ¬ H.Adj u v)
            (Classical.decPred _) Finset.univ,
          (1 : ℝ) / (G.degree v : ℝ) := by
  classical
  unfold ThresholdWeighting.delta uniformWalkWeighting markovWeighting
    ThresholdWeighting.mkOfDeltaNonneg
  dsimp only
  let M : V → V → ℝ := fun u v => if G.Adj u v then (1 : ℝ) / (G.degree v : ℝ) else 0
  have hcol : ∀ v, ∑ u : V, M u v = 1 := by
    intro v
    have hdeg : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnoiso v).ne'
    have hsum : ∑ u : V, M u v =
        ∑ _u ∈ G.neighborFinset v, (1 : ℝ) / (G.degree v : ℝ) := by
      dsimp only [M]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp [SimpleGraph.mem_neighborFinset, adj_comm]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    field_simp [hdeg]
  have hsupp : ∀ u v, M u v ≠ 0 → u = v ∨ G.Adj u v := by
    intro u v h
    right; by_contra hn; exact h (by simp [M, hn])
  have hEq := markov_delta_eq G M hcol hsupp H
  change alphaSum (fun u => 1 - M u u) H - betaSum (markovBeta G M) H = _
  rw [hEq]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr (by ext u; simp) fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  simp [M, hu.1]

end ThresholdWeightings

/-! ### Definition 3.6: Union Sequences, $\kappa_\Delta(G)$, and $\kappa(G)$ -/

section UnionSeqDefs

variable {V : Type*}

/-- A *weak union sequence* for `G` is a nonempty list of subgraphs ending at `⊤ = G` where each
entry is either a single edge of `G` or the union of two earlier entries. -/
def IsWeakUnionSeq (G : SimpleGraph V) (S : List G.Subgraph) : Prop :=
  S.getLast? = some ⊤ ∧
  ∀ i : Fin S.length,
    (∃ (u v : V) (h : G.Adj u v), S[i] = singleEdgeSubgraph G h) ∨
    (∃ j₁ j₂ : Fin S.length, j₁ < i ∧ j₂ < i ∧ S[i] = S[j₁] ⊔ S[j₂])

/-- **Definition 3.6 ($\mathrm{Seq}(G)$)**: a union sequence of `G` is a list of distinct
subgraphs of `G` ending at `G` such that each subgraph is either a single edge or the union of
two earlier subgraphs in the sequence. -/
def IsUnionSeq (G : SimpleGraph V) (S : List G.Subgraph) : Prop :=
  S.Nodup ∧ IsWeakUnionSeq G S

theorem isWeakUnionSeq_iff {G : SimpleGraph V} {S : List G.Subgraph} :
    IsWeakUnionSeq G S ↔
      S.getLast? = some ⊤ ∧
      ∀ i : Fin S.length,
        (∃ (u v : V) (h : G.Adj u v), S[i] = singleEdgeSubgraph G h) ∨
        (∃ j₁ j₂ : Fin S.length, j₁ < i ∧ j₂ < i ∧ S[i] = S[j₁] ⊔ S[j₂]) := by
  unfold IsWeakUnionSeq; rfl

theorem isUnionSeq_iff {G : SimpleGraph V} {S : List G.Subgraph} :
    IsUnionSeq G S ↔ S.Nodup ∧ IsWeakUnionSeq G S := by
  unfold IsUnionSeq; rfl

/-- Deduplicate a list of subgraphs keeping first occurrences and stopping at the first `⊤`. -/
private noncomputable def dedupUntilTop {G : SimpleGraph V} :
    List G.Subgraph → List G.Subgraph → List G.Subgraph
  | _, [] => []
  | seen, H :: tl =>
    @dite _ (H ∈ seen) (Classical.propDecidable _)
      (fun _ => dedupUntilTop seen tl)
      (fun _ => @ite _ (H = ⊤) (Classical.propDecidable _) [⊤]
        (H :: dedupUntilTop (H :: seen) tl))

private theorem dedupUntilTop_nodup_mem {G : SimpleGraph V} :
    ∀ (seen l : List G.Subgraph),
      (dedupUntilTop seen l).Nodup ∧ (∀ x ∈ dedupUntilTop seen l, x ∉ seen ∧ x ∈ l) := by
  classical
  intro seen l
  induction l generalizing seen with
  | nil => simp [dedupUntilTop]
  | cons H tl ih =>
    simp only [dedupUntilTop]
    split_ifs with h1 h2
    · obtain ⟨hn, hmem⟩ := ih seen
      exact ⟨hn, fun x hx => ⟨(hmem x hx).1, List.mem_cons_of_mem _ (hmem x hx).2⟩⟩
    · subst h2
      refine ⟨List.nodup_singleton _, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨h1, List.mem_cons_self⟩
    · obtain ⟨hn, hmem⟩ := ih (H :: seen)
      refine ⟨List.nodup_cons.mpr ⟨fun hH => (hmem H hH).1 List.mem_cons_self, hn⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨h1, List.mem_cons_self⟩
      · have hx'' := hmem x hx'
        exact ⟨fun hs => hx''.1 (List.mem_cons_of_mem _ hs), List.mem_cons_of_mem _ hx''.2⟩

private theorem dedupUntilTop_getLast? {G : SimpleGraph V} :
    ∀ (seen l : List G.Subgraph), (⊤ : G.Subgraph) ∉ seen → (⊤ : G.Subgraph) ∈ l →
      (dedupUntilTop seen l).getLast? = some ⊤ := by
  classical
  intro seen l hns hl
  induction l generalizing seen with
  | nil => simp at hl
  | cons H tl ih =>
    simp only [dedupUntilTop]
    split_ifs with h1 h2
    · rcases List.mem_cons.mp hl with rfl | htl
      · exact (hns h1).elim
      · exact ih seen hns htl
    · rfl
    · rcases List.mem_cons.mp hl with rfl | htl
      · exact (h2 rfl).elim
      · have hns' : (⊤ : G.Subgraph) ∉ H :: seen := by simp [Ne.symm h2, hns]
        have hlast := ih (H :: seen) hns' htl
        have hne : dedupUntilTop (H :: seen) tl ≠ [] := by
          intro he; rw [he] at hlast; simp at hlast
        rw [List.getLast?_cons_of_ne_nil hne]
        exact hlast

private theorem dedupUntilTop_order {G : SimpleGraph V} :
    ∀ (seen l : List G.Subgraph) (x y : G.Subgraph),
      x ∉ seen → y ∉ seen → y ∈ dedupUntilTop seen l →
      (∀ (i : Fin l.length), l[i] = y → ∃ j : Fin l.length, j < i ∧ l[j] = x) →
      ∃ (a b : Fin (dedupUntilTop seen l).length),
        a < b ∧ (dedupUntilTop seen l)[a] = x ∧ (dedupUntilTop seen l)[b] = y := by
  classical
  have hgoal : ∀ {L1 L2 : List G.Subgraph} {x y : G.Subgraph}, L1 = L2 →
      (∃ (a b : Fin L2.length), a < b ∧ L2[a] = x ∧ L2[b] = y) →
      ∃ (a b : Fin L1.length), a < b ∧ L1[a] = x ∧ L1[b] = y := by
    rintro _ _ _ _ rfl h; exact h
  intro seen l
  induction l generalizing seen with
  | nil => intro _ _ _ _ hy _; simp [dedupUntilTop] at hy
  | cons H tl ih =>
    intro x y hx hy hygo hbef
    by_cases h1 : H ∈ seen
    · have hdef : dedupUntilTop seen (H :: tl) = dedupUntilTop seen tl := by
        rw [dedupUntilTop]; split_ifs; rfl
      rw [hdef] at hygo
      refine hgoal hdef (ih seen x y hx hy hygo fun i hi => ?_)
      obtain ⟨j, hj, hjx⟩ := hbef i.succ hi
      rcases j with ⟨_ | k, hk⟩
      · exact (hx (hjx ▸ h1)).elim
      · exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, Nat.lt_of_succ_lt_succ hj, hjx⟩
    · by_cases h2 : H = ⊤
      · have hdef : dedupUntilTop seen (H :: tl) = [⊤] := by
          rw [dedupUntilTop]; split_ifs; rfl
        rw [hdef] at hygo
        simp only [List.mem_singleton] at hygo
        subst hygo
        obtain ⟨j, hj, _⟩ := hbef ⟨0, Nat.succ_pos _⟩ h2
        exact (Nat.not_lt_zero _ hj).elim
      · have hdef : dedupUntilTop seen (H :: tl) = H :: dedupUntilTop (H :: seen) tl := by
          rw [dedupUntilTop]; split_ifs; rfl
        rw [hdef] at hygo
        refine hgoal hdef ?_
        rcases List.mem_cons.mp hygo with rfl | hy'
        · obtain ⟨j, hj, _⟩ := hbef ⟨0, Nat.succ_pos _⟩ rfl
          exact (Nat.not_lt_zero _ hj).elim
        · by_cases hHx : H = x
          · subst hHx
            obtain ⟨b, hb⟩ := List.mem_iff_getElem.mp hy'
            refine ⟨⟨0, Nat.succ_pos _⟩, ⟨b + 1, Nat.succ_lt_succ hb.1⟩, Nat.succ_pos _, rfl, ?_⟩
            simpa using hb.2
          · have hx' : x ∉ H :: seen := by simp [Ne.symm hHx, hx]
            have hy'' : y ∉ H :: seen := by
              intro hm
              rcases List.mem_cons.mp hm with hEq | hs
              · rw [hEq] at hy'
                exact ((dedupUntilTop_nodup_mem (H :: seen) tl).2 H hy').1 List.mem_cons_self
              · exact hy hs
            have hbef' : ∀ (i : Fin tl.length), tl[i] = y →
                ∃ j : Fin tl.length, j < i ∧ tl[j] = x := by
              intro i hi
              obtain ⟨j, hj, hjx⟩ := hbef i.succ hi
              rcases j with ⟨_ | k, hk⟩
              · exact (hHx hjx).elim
              · exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, Nat.lt_of_succ_lt_succ hj, hjx⟩
            obtain ⟨a, b, hab, hax, hby⟩ := ih (H :: seen) x y hx' hy'' hy' hbef'
            exact ⟨a.succ, b.succ, Fin.succ_lt_succ_iff.mpr hab, hax, hby⟩

/-- Deduplicating a weak union sequence yields a `Nodup` union sequence whose entries are a subset
of the original. -/
theorem exists_isUnionSeq_of_weak {G : SimpleGraph V} {S : List G.Subgraph}
    (hS : IsWeakUnionSeq G S) :
    ∃ S' : List G.Subgraph, IsUnionSeq G S' ∧ ∀ H ∈ S', H ∈ S := by
  classical
  have htop_mem : (⊤ : G.Subgraph) ∈ S := List.mem_of_getLast? hS.1
  refine ⟨dedupUntilTop [] S,
    ⟨(dedupUntilTop_nodup_mem [] S).1,
      dedupUntilTop_getLast? [] S (by simp) htop_mem, fun b => ?_⟩,
    fun H hH => ((dedupUntilTop_nodup_mem [] S).2 H hH).2⟩
  set y := (dedupUntilTop [] S)[b]
  have hy_go : y ∈ dedupUntilTop [] S := List.getElem_mem b.isLt
  have hy_S : y ∈ S := ((dedupUntilTop_nodup_mem [] S).2 y hy_go).2
  have hex : ∃ n : ℕ, ∃ h : n < S.length, S[n] = y := by
    obtain ⟨n, hn, hny⟩ := List.mem_iff_getElem.mp hy_S
    exact ⟨n, hn, hny⟩
  let i0 := Nat.find hex
  have hi0_spec := Nat.find_spec hex
  let i : Fin S.length := ⟨i0, hi0_spec.1⟩
  have hi_eq : S[i] = y := hi0_spec.2
  have hi_min : ∀ k : Fin S.length, S[k] = y → i ≤ k := fun k hk =>
    Nat.find_min' hex ⟨k.isLt, hk⟩
  rcases hS.2 i with ⟨u, v, huv, hedge⟩ | ⟨j₁, j₂, hj₁, hj₂, hunion⟩
  · exact Or.inl ⟨u, v, huv, hi_eq.symm.trans hedge⟩
  · have hstep : ∀ x : G.Subgraph, (∃ j : Fin S.length, j < i ∧ S[j] = x) →
        ∃ a : Fin (dedupUntilTop [] S).length, a < b ∧ (dedupUntilTop [] S)[a] = x := by
      intro x ⟨j, hji, hjx⟩
      obtain ⟨a, b', hab', hax, hb'y⟩ := dedupUntilTop_order [] S x y (by simp) (by simp) hy_go
        (fun k hk => ⟨j, lt_of_lt_of_le hji (hi_min k hk), hjx⟩)
      have hbb' : b' = b := by
        have hnd := (dedupUntilTop_nodup_mem [] S).1
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hb'y)
      exact ⟨a, hbb' ▸ hab', hax⟩
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := hstep S[j₁] ⟨j₁, hj₁, rfl⟩
    obtain ⟨a₂, ha₂, ha₂_eq⟩ := hstep S[j₂] ⟨j₂, hj₂, rfl⟩
    exact Or.inr ⟨a₁, a₂, ha₁, ha₂, by rw [← hi_eq, hunion, ha₁_eq, ha₂_eq]⟩

end UnionSeqDefs

section KappaDefs

variable {V : Type*} [Fintype V]

/-- The maximum value of `Δ` over a sequence `S` of subgraphs. -/
noncomputable def seqCost {G : SimpleGraph V} (Δ : ThresholdWeighting G)
    (S : List G.Subgraph) : ℝ :=
  S.foldl (fun acc H => max acc (Δ.delta H)) 0

theorem seqCost_def {G : SimpleGraph V} (Δ : ThresholdWeighting G) (S : List G.Subgraph) :
    seqCost Δ S = S.foldl (fun acc H => max acc (Δ.delta H)) 0 := by
  unfold seqCost; rfl

theorem seqCost_nonneg {G : SimpleGraph V} (Δ : ThresholdWeighting G)
    (S : List G.Subgraph) : 0 ≤ seqCost Δ S := by
  unfold seqCost
  have h : ∀ (init : ℝ), 0 ≤ init → 0 ≤ S.foldl (fun acc H => max acc (Δ.delta H)) init := by
    induction S with
    | nil => intro init hi; exact hi
    | cons H tl ih =>
      intro init hi
      exact ih (max init (Δ.delta H)) (le_trans hi (le_max_left _ _))
  exact h 0 le_rfl

theorem seqCost_le_iff {G : SimpleGraph V} (Δ : ThresholdWeighting G)
    (S : List G.Subgraph) {M : ℝ} (hM : 0 ≤ M) :
    seqCost Δ S ≤ M ↔ ∀ H ∈ S, Δ.delta H ≤ M := by
  unfold seqCost
  have aux : ∀ (l : List G.Subgraph) (init : ℝ),
      l.foldl (fun acc H => max acc (Δ.delta H)) init ≤ M ↔
        init ≤ M ∧ ∀ H ∈ l, Δ.delta H ≤ M := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons H tl ih =>
      intro init
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]
  simpa [hM] using aux S 0

theorem delta_le_seqCost {G : SimpleGraph V} (Δ : ThresholdWeighting G)
    {S : List G.Subgraph} {H : G.Subgraph} (hH : H ∈ S) :
    Δ.delta H ≤ seqCost Δ S :=
  (seqCost_le_iff Δ S (seqCost_nonneg Δ S)).mp le_rfl H hH

theorem seqCost_le_of_subset {G : SimpleGraph V} (Δ : ThresholdWeighting G)
    {S₁ S₂ : List G.Subgraph} (hsub : ∀ H ∈ S₁, H ∈ S₂) :
    seqCost Δ S₁ ≤ seqCost Δ S₂ :=
  (seqCost_le_iff Δ S₁ (seqCost_nonneg Δ S₂)).mpr fun H hH =>
    delta_le_seqCost Δ (hsub H hH)

/-- Any graph `G` with no isolated vertices and at least one vertex admits a union sequence. -/
theorem exists_isUnionSeq (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hnoiso : ∀ v : V, 0 < G.degree v) :
    ∃ S : List G.Subgraph, IsUnionSeq G S := by
  classical
  have build : ∀ (E : Finset (Sym2 V)), E.Nonempty → (∀ e ∈ E, e ∈ G.edgeSet) →
      ∃ S : List G.Subgraph,
        (∃ Hlast, S.getLast? = some Hlast ∧
          Hlast.edgeSet = (E : Set (Sym2 V)) ∧
          Hlast.verts = {v | ∃ e ∈ E, v ∈ e}) ∧
        ∀ i : Fin S.length,
          (∃ (u v : V) (h : G.Adj u v), S[i] = singleEdgeSubgraph G h) ∨
          (∃ j₁ j₂ : Fin S.length, j₁ < i ∧ j₂ < i ∧ S[i] = S[j₁] ⊔ S[j₂]) := by
    intro E
    induction E using Finset.induction with
    | empty => intro hne; simp at hne
    | @insert e E' _ ih =>
      intro _ hsub
      have heG : e ∈ G.edgeSet := hsub e (Finset.mem_insert_self e E')
      obtain ⟨u, v, heuv⟩ : ∃ u v, e = s(u, v) :=
        ⟨(Quot.out e).1, (Quot.out e).2, (Quot.out_eq e).symm⟩
      have hadj : G.Adj u v := by rwa [heuv, SimpleGraph.mem_edgeSet] at heG
      let He := singleEdgeSubgraph G hadj
      have hHe_edges : He.edgeSet = {e} := by
        rw [heuv]; exact singleEdgeSubgraph_edgeSet G hadj
      have hHe_verts : He.verts = {w | w ∈ e} := by
        ext w; rw [heuv]; simp [He, Sym2.mem_iff]
      rcases E'.eq_empty_or_nonempty with rfl | hE'ne
      · refine ⟨[He], ⟨He, rfl, ?_, ?_⟩, fun i => ?_⟩
        · simpa using hHe_edges
        · ext w; simp [hHe_verts]
        · left; refine ⟨u, v, hadj, ?_⟩
          simp [He]
      · obtain ⟨S', ⟨H', hlast', hE'e, hE'v⟩, hS'⟩ :=
          ih hE'ne (fun x hx => hsub x (Finset.mem_insert_of_mem hx))
        have hS'ne : S' ≠ [] := by intro h; rw [h] at hlast'; simp at hlast'
        let S := S' ++ [He, H' ⊔ He]
        have hpos : 0 < S'.length := List.length_pos_of_ne_nil hS'ne
        have hlen1 : S'.length - 1 < S'.length := Nat.sub_lt hpos Nat.one_pos
        have hH'_idx : S'[S'.length - 1]'hlen1 = H' := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlen1] at hlast'
          exact Option.some.inj hlast'
        refine ⟨S, ⟨H' ⊔ He, ?_, ?_, ?_⟩, fun i => ?_⟩
        · simp [S]
        · ext x
          simp only [Subgraph.edgeSet_sup, Set.mem_union, hE'e, hHe_edges, Finset.coe_insert,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
          tauto
        · ext w
          simp only [Subgraph.verts_sup, Set.mem_union, hE'v, hHe_verts, Set.mem_ofPred_eq,
            Finset.mem_insert]
          constructor
          · rintro (⟨e', he', hw⟩ | hw)
            · exact ⟨e', Or.inr he', hw⟩
            · exact ⟨e, Or.inl rfl, hw⟩
          · rintro ⟨e', rfl | he', hw⟩
            · exact Or.inr hw
            · exact Or.inl ⟨e', he', hw⟩
        · by_cases hi : i.val < S'.length
          · rcases hS' ⟨i.val, hi⟩ with ⟨a, b, hab, h⟩ | ⟨j₁, j₂, hj₁, hj₂, h⟩
            · left; refine ⟨a, b, hab, ?_⟩
              simpa [S, List.getElem_append_left hi] using h
            · right
              refine ⟨⟨j₁.val, by simp [S]; omega⟩, ⟨j₂.val, by simp [S]; omega⟩, hj₁, hj₂, ?_⟩
              simpa [S, List.getElem_append_left hi, List.getElem_append_left j₁.isLt,
                List.getElem_append_left j₂.isLt] using h
          · by_cases hi2 : i.val = S'.length
            · left; refine ⟨u, v, hadj, ?_⟩
              simp [S, hi2, He]
            · have hi3 : i.val = S'.length + 1 := by
                have := i.isLt; simp [S] at this; omega
              right
              refine ⟨⟨S'.length - 1, by simp [S]; omega⟩, ⟨S'.length, by simp [S]⟩,
                by change S'.length - 1 < i.val; omega, by change S'.length < i.val; omega, ?_⟩
              simp [S, hi3, List.getElem_append_left hlen1, hH'_idx]
  have hEne : G.edgeFinset.Nonempty := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hdeg := hnoiso v0
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
    obtain ⟨w, hw⟩ := hdeg
    exact ⟨s(v0, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩
  obtain ⟨S, ⟨Hlast, hlast, hedges_eq, hverts_eq⟩, hstep⟩ :=
    build G.edgeFinset hEne (fun e he => SimpleGraph.mem_edgeFinset.mp he)
  have htop : Hlast = ⊤ := by
    refine Subgraph.ext (Set.ext fun v => ?_) (funext fun u => funext fun v => propext ?_)
    · simp only [Subgraph.verts_top, Set.mem_univ, iff_true, hverts_eq, Set.mem_ofPred_eq]
      have hdeg := hnoiso v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
      obtain ⟨w, hw⟩ := hdeg
      exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw),
        Sym2.mem_mk_left v w⟩
    · have := Set.ext_iff.mp hedges_eq s(u, v)
      simpa [Subgraph.mem_edgeSet, SimpleGraph.mem_edgeFinset] using this
  rw [htop] at hlast
  obtain ⟨S', hS', _⟩ := exists_isUnionSeq_of_weak ⟨hlast, hstep⟩
  exact ⟨S', hS'⟩

/-- **Definition 3.6 ($\kappa_\Delta(G)$)**: minimum over all union sequences `S ∈ Seq(G)` of
`max_{H ∈ S} Δ(H)`. -/
noncomputable def kappaDelta (G : SimpleGraph V) (Δ : ThresholdWeighting G) : ℝ :=
  sInf (seqCost Δ '' {S : List G.Subgraph | IsUnionSeq G S})

/-- **Definition 3.6 ($\kappa(G)$)**: supremum (in fact maximum) of `κ_Δ(G)` over all threshold
weightings `Δ ∈ θ(G)`. -/
noncomputable def kappa (G : SimpleGraph V) : ℝ :=
  sSup (Set.range (kappaDelta G))

omit [Fintype V] in
/-- The set of `Nodup` union sequences of a finite graph `G` is finite. -/
theorem finite_isUnionSeq [Finite V] (G : SimpleGraph V) :
    ({S : List G.Subgraph | IsUnionSeq G S}).Finite := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.Subgraph := inferInstance
  refine Set.Finite.subset (s := {S : List G.Subgraph | S.Nodup}) ?_ (fun S hS => hS.1)
  have hsub : {S : List G.Subgraph | S.Nodup} ⊆
      ⋃ k ≤ Fintype.card G.Subgraph, {S : List G.Subgraph | S.length = k} := by
    intro S hS
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨S.length, hS.length_le_card, rfl⟩
  refine ((Set.finite_Iic (Fintype.card G.Subgraph)).biUnion fun k _ => ?_).subset hsub
  refine (Set.finite_univ.image (fun f : Fin k → G.Subgraph => List.ofFn f)).subset ?_
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS
  refine ⟨fun i => S[i.val]'(hS.symm ▸ i.isLt), Set.mem_univ _, ?_⟩
  subst hS
  exact List.ofFn_getElem

theorem kappaDelta_le_seqCost {G : SimpleGraph V} (Δ : ThresholdWeighting G)
    {S : List G.Subgraph} (hS : IsUnionSeq G S) :
    kappaDelta G Δ ≤ seqCost Δ S := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨S', _, rfl⟩; exact seqCost_nonneg Δ S'⟩
  · exact ⟨S, hS, rfl⟩

theorem kappaDelta_le_of_weak {G : SimpleGraph V} (Δ : ThresholdWeighting G)
    {S : List G.Subgraph} (hS : IsWeakUnionSeq G S) :
    kappaDelta G Δ ≤ seqCost Δ S := by
  obtain ⟨S', hS', hsub⟩ := exists_isUnionSeq_of_weak hS
  exact (kappaDelta_le_seqCost Δ hS').trans (seqCost_le_of_subset Δ hsub)

theorem kappaDelta_nonneg (G : SimpleGraph V) (Δ : ThresholdWeighting G) :
    0 ≤ kappaDelta G Δ := by
  by_cases hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty
  · exact le_csInf (hne.image _) (by rintro _ ⟨S, _, rfl⟩; exact seqCost_nonneg Δ S)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [kappaDelta, hne]

theorem kappaDelta_le_card (G : SimpleGraph V) (Δ : ThresholdWeighting G)
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty) :
    kappaDelta G Δ ≤ Fintype.card V := by
  obtain ⟨S, hS⟩ := hne
  exact (kappaDelta_le_seqCost Δ hS).trans
    ((seqCost_le_iff Δ S (Nat.cast_nonneg _)).mpr fun H _ => Δ.delta_le_card H)

theorem exists_optimal_unionSeq (G : SimpleGraph V) (Δ : ThresholdWeighting G)
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty) :
    ∃ S : List G.Subgraph, IsUnionSeq G S ∧ seqCost Δ S = kappaDelta G Δ := by
  have hfin : (seqCost Δ '' {S : List G.Subgraph | IsUnionSeq G S}).Finite :=
    (finite_isUnionSeq G).image _
  have hmem := hfin.isCompact.sInf_mem (hne.image _)
  rcases hmem with ⟨S, hS, hEq⟩
  exact ⟨S, hS, hEq⟩

theorem le_kappaDelta_of_forall {G : SimpleGraph V} {Δ : ThresholdWeighting G} {c : ℝ}
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty)
    (h : ∀ S, IsUnionSeq G S → c ≤ seqCost Δ S) :
    c ≤ kappaDelta G Δ := by
  obtain ⟨S, hS, hEq⟩ := exists_optimal_unionSeq G Δ hne
  rw [← hEq]
  exact h S hS

theorem kappaDelta_le_kappa (G : SimpleGraph V) (Δ : ThresholdWeighting G)
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty) :
    kappaDelta G Δ ≤ kappa G := by
  apply le_csSup
  · exact ⟨Fintype.card V, by rintro _ ⟨Δ', rfl⟩; exact kappaDelta_le_card G Δ' hne⟩
  · exact ⟨Δ, rfl⟩

theorem kappa_nonneg (G : SimpleGraph V)
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty) :
    0 ≤ kappa G :=
  (kappaDelta_nonneg G (ThresholdWeighting.zero G)).trans (kappaDelta_le_kappa G _ hne)

theorem kappa_le_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ Δ : ThresholdWeighting G, kappaDelta G Δ ≤ c) :
    kappa G ≤ c := by
  apply csSup_le
  · exact ⟨_, ⟨ThresholdWeighting.zero G, rfl⟩⟩
  · rintro _ ⟨Δ, rfl⟩; exact h Δ

/-- `κ(G) ≤ |V(G)|` for every finite graph `G`. -/
theorem kappa_le_card (G : SimpleGraph V)
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty) :
    kappa G ≤ Fintype.card V :=
  kappa_le_of_forall fun Δ => kappaDelta_le_card G Δ hne

/-- Monotonicity of `κ_Δ(G)` when one threshold weighting dominates another on all subgraphs. -/
theorem kappaDelta_le_kappaDelta_of_le {G : SimpleGraph V}
    {Δ₁ Δ₂ : ThresholdWeighting G} (hle : ∀ H : G.Subgraph, Δ₁.delta H ≤ Δ₂.delta H)
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty) :
    kappaDelta G Δ₁ ≤ kappaDelta G Δ₂ := by
  obtain ⟨S, hS, hEq⟩ := exists_optimal_unionSeq G Δ₂ hne
  rw [← hEq]
  refine (kappaDelta_le_seqCost Δ₁ hS).trans ?_
  rw [seqCost_le_iff Δ₁ S (seqCost_nonneg Δ₂ S)]
  intro H hH
  exact (hle H).trans (delta_le_seqCost Δ₂ hH)

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun p => ∑ i ∈ s, f i p) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hEq : (fun p => ∑ i ∈ s.cons a ha, f i p) = fun p => f a p + ∑ i ∈ s, f i p := by
      funext p; exact Finset.sum_cons ha
    rw [hEq]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- Compactness: the supremum defining `κ(G)` is attained by some threshold weighting `Δ ∈ θ(G)`.
-/
theorem exists_optimal_thresholdWeighting (G : SimpleGraph V)
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty) :
    ∃ Δ : ThresholdWeighting G, kappaDelta G Δ = kappa G := by
  classical
  let toPair : ThresholdWeighting G → (V → ℝ) × (Sym2 V → ℝ) := fun Δ => (Δ.α, Δ.β)
  let K : Set ((V → ℝ) × (Sym2 V → ℝ)) := Set.range toPair
  have hK_ne : K.Nonempty := ⟨toPair (ThresholdWeighting.zero G), ThresholdWeighting.zero G, rfl⟩
  have hK_box : K ⊆ Set.pi Set.univ (fun _ : V => Set.Icc (0 : ℝ) 1) ×ˢ
      Set.pi Set.univ (fun _ : Sym2 V => Set.Icc (0 : ℝ) 2) := by
    rintro _ ⟨Δ, rfl⟩
    exact ⟨fun v _ => ⟨Δ.α_nonneg v, Δ.α_le_one v⟩, fun e _ => ⟨Δ.β_nonneg e, Δ.β_le_two e⟩⟩
  have hcont_fst_v : ∀ v : V, Continuous (fun p : (V → ℝ) × (Sym2 V → ℝ) => p.1 v) :=
    fun v => (continuous_apply v).comp continuous_fst
  have hcont_snd_e : ∀ e : Sym2 V, Continuous (fun p : (V → ℝ) × (Sym2 V → ℝ) => p.2 e) :=
    fun e => (continuous_apply e).comp continuous_snd
  have hcont_delta : ∀ H : G.Subgraph,
      Continuous (fun p : (V → ℝ) × (Sym2 V → ℝ) => alphaSum p.1 H - betaSum p.2 H) := by
    intro H
    exact (continuous_finset_sum_real (subgraphVertsFinset H)
        (fun v (p : (V → ℝ) × (Sym2 V → ℝ)) => p.1 v)
        (fun v _ => hcont_fst_v v)).sub
      (continuous_finset_sum_real (subgraphEdgesFinset H)
        (fun e (p : (V → ℝ) × (Sym2 V → ℝ)) => p.2 e)
        (fun e _ => hcont_snd_e e))
  have hK_closed : IsClosed K := by
    have hK_eq : K =
        {p : (V → ℝ) × (Sym2 V → ℝ) |
          (∀ e, e ∉ G.edgeSet → p.2 e = 0) ∧
          (∀ v, 0 ≤ p.1 v) ∧ (∀ v, p.1 v ≤ 1) ∧
          (∀ e, 0 ≤ p.2 e) ∧ (∀ e, p.2 e ≤ 2) ∧
          (∀ H : G.Subgraph, 0 ≤ alphaSum p.1 H - betaSum p.2 H) ∧
          alphaSum p.1 (⊤ : G.Subgraph) - betaSum p.2 (⊤ : G.Subgraph) = 0} := by
      ext ⟨α, β⟩
      constructor
      · rintro ⟨Δ, hEq⟩
        cases hEq
        exact ⟨Δ.β_support, Δ.α_nonneg, Δ.α_le_one, Δ.β_nonneg, Δ.β_le_two,
          Δ.delta_nonneg, Δ.delta_top⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨⟨α, β, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    rw [hK_eq]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_eq (hcont_snd_e e) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun v =>
      isClosed_le continuous_const (hcont_fst_v v)) ?_
    refine IsClosed.inter (isClosed_iInter fun v =>
      isClosed_le (hcont_fst_v v) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun e =>
      isClosed_le continuous_const (hcont_snd_e e)) ?_
    refine IsClosed.inter (isClosed_iInter fun e =>
      isClosed_le (hcont_snd_e e) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun H =>
      isClosed_le continuous_const (hcont_delta H)) ?_
    exact isClosed_eq (hcont_delta ⊤) continuous_const
  have hK_compact : IsCompact K :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset hK_closed hK_box
  let seqFinset : Finset (List G.Subgraph) := (finite_isUnionSeq G).toFinset
  have hseq_ne : seqFinset.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, (Set.Finite.mem_toFinset _).mpr hS⟩
  let seqCostRaw (p : (V → ℝ) × (Sym2 V → ℝ)) (S : List G.Subgraph) : ℝ :=
    S.foldl (fun acc H => max acc (alphaSum p.1 H - betaSum p.2 H)) 0
  let F (p : (V → ℝ) × (Sym2 V → ℝ)) : ℝ :=
    seqFinset.inf' hseq_ne (seqCostRaw p)
  have hcont_raw : ∀ S : List G.Subgraph, Continuous (fun p => seqCostRaw p S) := by
    intro S
    unfold seqCostRaw
    have aux : ∀ (l : List G.Subgraph) (g : ((V → ℝ) × (Sym2 V → ℝ)) → ℝ), Continuous g →
        Continuous (fun p => l.foldl (fun acc H => max acc (alphaSum p.1 H - betaSum p.2 H))
          (g p)) := by
      intro l
      induction l with
      | nil => intro g hg; exact hg
      | cons H tl ih =>
        intro g hg
        simp only [List.foldl_cons]
        exact ih _ (hg.max (hcont_delta H))
    exact aux S (fun _ => 0) continuous_const
  have hcont_inf : ∀ (s : Finset (List G.Subgraph)) (hs : s.Nonempty),
      Continuous (fun p => s.inf' hs (seqCostRaw p)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton S => simpa using hcont_raw S
    | cons S s hns hsn ih =>
      have hEq : (fun p => (s.cons S hns).inf' (Finset.cons_nonempty hns) (seqCostRaw p)) =
          fun p => min (seqCostRaw p S) (s.inf' hsn (seqCostRaw p)) := by
        funext p; exact Finset.inf'_cons hsn (seqCostRaw p)
      rw [hEq]
      exact (hcont_raw S).min ih
  have hcont_F : Continuous F := hcont_inf seqFinset hseq_ne
  have hF_eq : ∀ Δ : ThresholdWeighting G, F (toPair Δ) = kappaDelta G Δ := by
    intro Δ
    apply le_antisymm
    · obtain ⟨S, hS, hEq⟩ := exists_optimal_unionSeq G Δ hne
      rw [← hEq]
      exact Finset.inf'_le (seqCostRaw (toPair Δ)) ((Set.Finite.mem_toFinset _).mpr hS)
    · refine Finset.le_inf' hseq_ne _ fun S hS => ?_
      exact kappaDelta_le_seqCost Δ ((Set.Finite.mem_toFinset _).mp hS)
  obtain ⟨p, hpK, hpmax⟩ := hK_compact.exists_isMaxOn hK_ne hcont_F.continuousOn
  rcases hpK with ⟨Δ, rfl⟩
  refine ⟨Δ, le_antisymm (kappaDelta_le_kappa G Δ hne) ?_⟩
  apply kappa_le_of_forall
  intro Δ'
  rw [← hF_eq Δ', ← hF_eq Δ]
  exact hpmax ⟨Δ', rfl⟩

end KappaDefs

/-! ### Definition 4.1: Clique Blow-Up $G^{(q)}$ and $\mathrm{emb}(G)$ -/

section BlowupAndEmb

variable {V : Type*}

/-- **Definition 4.1 ($G^{(q)}$)**: the graph obtained from `G` by replacing each vertex with a
`q`-clique and each edge with a complete bipartite graph `K_{q,q}`. -/
def blowup (G : SimpleGraph V) (q : ℕ) : SimpleGraph (V × Fin q) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem blowup_adj {G : SimpleGraph V} {q : ℕ} {x y : V × Fin q} :
    (blowup G q).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) := Iff.rfl

instance blowup_decidableRel [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    DecidableRel (blowup G q).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1)))

/-- Admissibility condition for `r > 0` in Definition 4.1 of `emb(G)`: there exists `m₀` such that
every finite graph `H` with `m ≥ m₀` edges and no isolated vertices is a minor of
`G^{(⌈m / r⌉)}`. (As noted in Section 4, the polynomial-time computability condition on the minor
mapping is omitted for all graph-theoretic bounds on `emb(G)`.) -/
def IsAdmissibleEmb (G : SimpleGraph V) (r : ℝ) : Prop :=
  0 < r ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    [DecidableRel H.Adj] →
    m₀ ≤ H.edgeFinset.card →
    (∀ v : Fin n, 0 < H.degree v) →
    SimpleGraph.IsMinor H (blowup G ⌈(H.edgeFinset.card : ℝ) / r⌉₊)

/-- **Definition 4.1 ($\mathrm{emb}(G)$)**: supremum of all admissible `r > 0`. -/
noncomputable def emb (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | IsAdmissibleEmb G r}

theorem isAdmissibleEmb_iff {G : SimpleGraph V} {r : ℝ} :
    IsAdmissibleEmb G r ↔
      0 < r ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
        [DecidableRel H.Adj] →
        m₀ ≤ H.edgeFinset.card →
        (∀ v : Fin n, 0 < H.degree v) →
        SimpleGraph.IsMinor H (blowup G ⌈(H.edgeFinset.card : ℝ) / r⌉₊) := by
  unfold IsAdmissibleEmb; rfl

theorem emb_def (G : SimpleGraph V) : emb G = sSup {r : ℝ | IsAdmissibleEmb G r} := by
  unfold emb; rfl

theorem isAdmissibleEmb_mono {G : SimpleGraph V} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (h₂ : IsAdmissibleEmb G r₂) : IsAdmissibleEmb G r₁ := by
  refine ⟨hr₁, h₂.2.imp fun m₀ hm₀ n H _ hm hdeg => ?_⟩
  have hminor := hm₀ n H hm hdeg
  have hq : ⌈(H.edgeFinset.card : ℝ) / r₂⌉₊ ≤ ⌈(H.edgeFinset.card : ℝ) / r₁⌉₊ := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr₁ hle
  have hblow : SimpleGraph.IsMinor (blowup G ⌈(H.edgeFinset.card : ℝ) / r₂⌉₊)
      (blowup G ⌈(H.edgeFinset.card : ℝ) / r₁⌉₊) := by
    refine SimpleGraph.IsMinor.of_injective_of_adj
      (f := fun p => (p.1, Fin.castLE hq p.2)) ?_ ?_
    · rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.castLE_injective hq h.2)
    · rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ ⟨hne, hrel⟩
      refine ⟨fun h => hne (Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective hq (Prod.mk.inj h).2)),
        hrel⟩
  exact hminor.trans hblow

end BlowupAndEmb

end Papers.lipics_ipec_2019_24
