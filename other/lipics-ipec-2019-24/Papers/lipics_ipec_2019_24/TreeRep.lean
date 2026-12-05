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

public import Papers.lipics_ipec_2019_24.Concentration
public import Papers.lipics_ipec_2019_24.HashCircuit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 2): Tree Representations and Branching Exponents (Lemmas 6.12–6.13)

This module formalizes the tree representation $T(H, \pi)$ of $\mathrm{Sub}_X(H)$ used in
Section 6.2 of Rosenthal (IPEC 2019), completely unconditionally under standard Lean axioms:

1. **Vertex orderings and prefix branching exponents**:
   - `IsVertOrdering H π`: `π` is a duplicate-free list enumerating `V(H)`.
   - `prefixSubgraph G π d`: the edgeless subgraph of `G` on the first `d` vertices of `π`.
   - `phiExp Δ H π i := Δ_H^*(H_{i+1}) - Δ_H^*(H_i)`.
2. **Lemma 6.12 (`lemma_6_12`)**: `0 ≤ phiExp Δ H π i ≤ 1` for every `i`.
3. **Submodularity and union identities for `phiExp`**:
   - `deltaStar_sub_le_of_le`: along a shared prefix `A = V(H) ∩ V(H')`,
     `phiExp Δ (H ⊔ H') ≤ min (phiExp Δ H) (phiExp Δ H')` (via modularity Lemma 6.4).
   - `deltaStar_sup_eq_add_sub`: after the shared prefix `A`, the branching exponents of `H ⊔ H'`
     along `V(H) \ V(H')` and `V(H') \ V(H)` coincide identically with those of `H` and `H'`.
   - `phiExp_swapAdj_eq`: swapping adjacent positions `d, d + 1` leaves `phiExp` unchanged outside
     `{d, d + 1}`.
4. **Recursive tree bit-encoding (`treeBits`) and Lemma 6.13 (`lemma_6_13`)**:
   - `treeBits w bs` encodes a tree with branching list `bs` as a contiguous flat bitvector whose
     bit `0` is its non-null flag, enabling `hashCircuit` to hash entire subtrees as single words.
   - **Lemma 6.13**: `treeBits w (treeShape Δ n H π) = Õ(n^{Δ(H)})`.
5. **Depth-indexed parallel combinator (`mapAtDepth`)**:
   - `mapAtDepth w d bs bsOut C` applies `C` in parallel to every depth-`d` subtree with
     `depth ≤ C.depth` and exact wire count `(bs.take d).prod * wireCount C`.
6. **Compiling boundary witness (`lemma_6_15_union_delta_needed`)**: two disjoint 4-vertex
   edgeless subgraphs of `K_8` with `Δ(H) = Δ(H') = 4` and `Δ(H ⊔ H') = 8 > max(Δ(H), Δ(H')) + 2`,
   documenting that Lemma 6.15's wire exponent must include `Δ(H ⊔ H')`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 1: Vertex Orderings, `phiExp`, Lemma 6.12, and Union Identities -/

section PhiExponents

variable {V : Type*}

/-- A list `π : List V` is a vertex ordering of `H : G.Subgraph` if it is duplicate-free and
contains exactly the vertices of `H`. -/
@[expose] def IsVertOrdering {G : SimpleGraph V} (H : G.Subgraph) (π : List V) : Prop :=
  π.Nodup ∧ ∀ v : V, v ∈ π ↔ v ∈ H.verts

/-- The edgeless subgraph of `G` whose vertices are the first `d` entries of `π`. -/
@[expose] def prefixSubgraph (G : SimpleGraph V) (π : List V) (d : ℕ) : G.Subgraph where
  verts := {v : V | v ∈ π.take d}
  Adj := fun _ _ => False
  adj_sub h := h.elim
  edge_vert h := h.elim
  symm := ⟨fun _ _ h => h.elim⟩

@[simp] lemma prefixSubgraph_verts (G : SimpleGraph V) (π : List V) (d : ℕ) :
    (prefixSubgraph G π d).verts = {v : V | v ∈ π.take d} := rfl

@[simp] lemma prefixSubgraph_adj (G : SimpleGraph V) (π : List V) (d : ℕ) (u v : V) :
    (prefixSubgraph G π d).Adj u v ↔ False := Iff.rfl

lemma prefixSubgraph_zero (G : SimpleGraph V) (π : List V) :
    prefixSubgraph G π 0 = ⊥ := by
  refine Subgraph.ext ?_ ?_
  · ext v; simp [prefixSubgraph]
  · funext u v; exact propext (by simp [prefixSubgraph])

lemma prefixSubgraph_le_of_le (G : SimpleGraph V) (π : List V) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    prefixSubgraph G π d₁ ≤ prefixSubgraph G π d₂ := by
  refine ⟨fun v hv => ?_, fun _ _ h' => h'.elim⟩
  have hpref : π.take d₁ <+: π.take d₂ := List.take_prefix_take_left h
  exact hpref.subset hv

lemma prefixSubgraph_le_subgraph {G : SimpleGraph V} {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) (d : ℕ) :
    prefixSubgraph G π d ≤ H := by
  refine ⟨fun v hv => ?_, fun _ _ h => h.elim⟩
  exact (hπ.2 v).mp (List.mem_of_mem_take hv)

lemma prefixSubgraph_succ (G : SimpleGraph V) (π : List V) (i : Fin π.length) :
    prefixSubgraph G π (i.val + 1) = addVertexSubgraph (prefixSubgraph G π i.val) π[i] := by
  refine Subgraph.ext ?_ ?_
  · ext v
    simp only [prefixSubgraph_verts, addVertexSubgraph_eq, Subgraph.verts_sup,
      singleVertSubgraph_verts, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, List.mem_append,
      List.mem_singleton]
    rfl
  · funext u v
    exact propext (by simp [prefixSubgraph, addVertexSubgraph_eq, singleVertSubgraph_adj])

/-- **Branching exponent `φ_i := Δ_H^*(H_{i+1}) - Δ_H^*(H_i)`** for `i : Fin π.length`. -/
@[expose] noncomputable def phiExp [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (H : G.Subgraph) (π : List V) (i : Fin π.length) : ℝ :=
  deltaStar Δ H (prefixSubgraph G π (i.val + 1)) - deltaStar Δ H (prefixSubgraph G π i.val)

lemma phiExp_eq [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (H : G.Subgraph) (π : List V) (i : Fin π.length) :
    phiExp Δ H π i =
      deltaStar Δ H (prefixSubgraph G π (i.val + 1)) - deltaStar Δ H (prefixSubgraph G π i.val) :=
  rfl

/-- **Lemma 6.12 (Rosenthal IPEC 2019)**: for every subgraph `H`, vertex ordering `π`, and
index `i : Fin π.length`, `0 ≤ φ_i ≤ 1`. -/
theorem lemma_6_12 [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {H : G.Subgraph} {π : List V} (hπ : IsVertOrdering H π)
    (i : Fin π.length) :
    0 ≤ phiExp Δ H π i ∧ phiExp Δ H π i ≤ 1 := by
  classical
  unfold phiExp
  constructor
  · have hmono := deltaStar_mono Δ (prefixSubgraph_le_of_le G π (Nat.le_succ i.val))
      (prefixSubgraph_le_subgraph hπ (i.val + 1))
    linarith
  · obtain ⟨B, hHiB, hBH, hΔB⟩ :=
      exists_mem_delta_eq_deltaStar Δ (prefixSubgraph_le_subgraph hπ i.val)
    let B' := addVertexSubgraph B π[i]
    have hvH : π[i] ∈ H.verts := (hπ.2 π[i]).mp (List.getElem_mem i.isLt)
    have hB'H : B' ≤ H := addVertexSubgraph_le hBH hvH
    have hHi1B' : prefixSubgraph G π (i.val + 1) ≤ B' := by
      rw [prefixSubgraph_succ]
      exact sup_le (hHiB.trans le_sup_left) le_sup_right
    have hle1 : deltaStar Δ H (prefixSubgraph G π (i.val + 1)) ≤ Δ.delta B' :=
      deltaStar_le Δ hHi1B' hB'H
    have hle2 : Δ.delta B' ≤ Δ.delta B + 1 := by
      rw [ThresholdWeighting.delta_def, ThresholdWeighting.delta_def]
      have hα : alphaSum Δ.α B' ≤ alphaSum Δ.α B + 1 := by
        rw [alphaSum_def, alphaSum_def]
        have hsub : subgraphVertsFinset B' ⊆ insert π[i] (subgraphVertsFinset B) := by
          intro x hx
          rw [mem_subgraphVertsFinset] at hx
          rcases hx with hxB | hxv
          · exact Finset.mem_insert_of_mem (mem_subgraphVertsFinset.mpr hxB)
          · rw [singleVertSubgraph_verts, Set.mem_singleton_iff] at hxv
            subst hxv; exact Finset.mem_insert_self _ _
        calc ∑ x ∈ subgraphVertsFinset B', Δ.α x
            ≤ ∑ x ∈ insert π[i] (subgraphVertsFinset B), Δ.α x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => Δ.α_nonneg x
          _ ≤ Δ.α π[i] + ∑ x ∈ subgraphVertsFinset B, Δ.α x := by
              by_cases hm : π[i] ∈ subgraphVertsFinset B
              · rw [Finset.insert_eq_of_mem hm]; linarith [Δ.α_nonneg π[i]]
              · rw [Finset.sum_insert hm]
          _ ≤ (∑ x ∈ subgraphVertsFinset B, Δ.α x) + 1 := by linarith [Δ.α_le_one π[i]]
      have hβ : betaSum Δ.β B ≤ betaSum Δ.β B' := by
        rw [betaSum_def, betaSum_def]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => Δ.β_nonneg e
        rw [mem_subgraphEdgesFinset] at he ⊢
        exact Subgraph.edgeSet_mono le_sup_left he
      linarith
    linarith

/-- Telescoping identity for prefix sums of `phiExp`:
`∑_{i < d} φ_i = Δ_H^*(H_d) - Δ_H^*(⊥) ≤ Δ_H^*(H_d) ≤ Δ(H)`. -/
lemma sum_phiExp_take_eq [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {H : G.Subgraph} {π : List V}
    (d : ℕ) (hd : d ≤ π.length) :
    ∑ i : Fin d, phiExp Δ H π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ =
      deltaStar Δ H (prefixSubgraph G π d) - deltaStar Δ H ⊥ := by
  induction d with
  | zero => simp [prefixSubgraph_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hd)]
    unfold phiExp
    ring

lemma sum_phiExp_take_le [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {H : G.Subgraph} {π : List V} (hπ : IsVertOrdering H π)
    (d : ℕ) (hd : d ≤ π.length) :
    ∑ i : Fin d, phiExp Δ H π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ ≤ Δ.delta H := by
  rw [sum_phiExp_take_eq Δ d hd]
  have h1 : deltaStar Δ H (prefixSubgraph G π d) ≤ Δ.delta H :=
    deltaStar_le Δ (prefixSubgraph_le_subgraph hπ d) le_rfl
  have h2 : 0 ≤ deltaStar Δ H ⊥ :=
    le_deltaStar Δ bot_le fun J _ _ => Δ.delta_nonneg' J
  linarith

/-- **Submodularity of `Δ^*` in the ambient subgraph (`U₁ ≤ U₂`)**:
for `A₁ ≤ A₂ ≤ U₁ ≤ U₂`, `Δ_{U₂}^*(A₂) - Δ_{U₂}^*(A₁) ≤ Δ_{U₁}^*(A₂) - Δ_{U₁}^*(A₁)`.
This implies `φ^{H ⊔ H'}_i ≤ min(φ^H_i, φ^{H'}_i)` on any shared prefix! -/
theorem deltaStar_sub_le_of_le [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {A₁ A₂ U₁ U₂ : G.Subgraph}
    (hA : A₁ ≤ A₂) (hAU : A₂ ≤ U₁) (hU : U₁ ≤ U₂) :
    deltaStar Δ U₂ A₂ - deltaStar Δ U₂ A₁ ≤ deltaStar Δ U₁ A₂ - deltaStar Δ U₁ A₁ := by
  obtain ⟨J₁, hA₂J₁, hJ₁U₁, hΔJ₁⟩ := exists_mem_delta_eq_deltaStar Δ hAU
  obtain ⟨J₂, hA₁J₂, hJ₂U₂, hΔJ₂⟩ := exists_mem_delta_eq_deltaStar Δ ((hA.trans hAU).trans hU)
  have hsup : deltaStar Δ U₂ A₂ ≤ Δ.delta (J₁ ⊔ J₂) :=
    deltaStar_le Δ (hA₂J₁.trans le_sup_left) (sup_le (hJ₁U₁.trans hU) hJ₂U₂)
  have hinf : deltaStar Δ U₁ A₁ ≤ Δ.delta (J₁ ⊓ J₂) :=
    deltaStar_le Δ (le_inf (hA.trans hA₂J₁) hA₁J₂) (inf_le_left.trans hJ₁U₁)
  have hmod := Δ.delta_add_delta J₁ J₂
  linarith

/-- Adding all edges of `U` whose endpoints are in `H` does not change `Δ_U^*(H)`. -/
private lemma deltaStar_sup_edges_inside [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {A B U : G.Subgraph}
    (hAU : A ≤ U) (hBU : B ≤ U) (hV : B.verts ⊆ A.verts) :
    deltaStar Δ U (A ⊔ B) = deltaStar Δ U A := by
  refine le_antisymm ?_ (deltaStar_mono Δ le_sup_left (sup_le hAU hBU))
  obtain ⟨J, hAJ, hJU, hΔJ⟩ := exists_mem_delta_eq_deltaStar Δ hAU
  have hV_eq : (J ⊔ B).verts = J.verts := by
    rw [Subgraph.verts_sup]
    exact Set.union_eq_left.mpr (hV.trans hAJ.1)
  have hle1 : deltaStar Δ U (A ⊔ B) ≤ Δ.delta (J ⊔ B) :=
    deltaStar_le Δ (sup_le (hAJ.trans le_sup_left) le_sup_right) (sup_le hJU hBU)
  have hle2 : Δ.delta (J ⊔ B) ≤ Δ.delta J :=
    Δ.delta_le_of_verts_eq_of_le hV_eq.symm le_sup_left
  linarith

/-- **Union decomposition of `Δ_{H ⊔ H'}^*(A)` when `V(H ⊓ H') ⊆ V(A)` and `A ≤ H ⊔ H'`**:
if `A` is an edgeless subgraph with `V(H) ∩ V(H') ⊆ V(A) ⊆ V(H ⊔ H')`, then
`Δ_{H ⊔ H'}^*(A) = Δ_H^*(A ⊓ H) + Δ_{H'}^*(A ⊓ H') - Δ(H ⊓ H')`.
Consequently, after all vertices of `V(H) ∩ V(H')` have been placed in the ordering, the
branching exponents of `H ⊔ H'` along `V(H) \ V(H')` coincide identically with those of `H`,
and along `V(H') \ V(H)` coincide identically with those of `H'`. -/
theorem deltaStar_sup_eq_add_sub [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {H H' A : G.Subgraph}
    (hAU : A ≤ H ⊔ H') (hA_edgeless : ∀ u v, ¬ A.Adj u v)
    (hinter : H.verts ∩ H'.verts ⊆ A.verts) :
    deltaStar Δ (H ⊔ H') A =
      deltaStar Δ H (A ⊓ H) + deltaStar Δ H' (A ⊓ H') - Δ.delta (H ⊓ H') := by
  have hHH'_sub_V : (H ⊓ H').verts ⊆ A.verts := hinter
  have hHH'_sub_AH : (H ⊓ H').verts ⊆ (A ⊓ H).verts := fun v hv => ⟨hinter hv, hv.1⟩
  have hHH'_sub_AH' : (H ⊓ H').verts ⊆ (A ⊓ H').verts := fun v hv => ⟨hinter hv, hv.2⟩
  rw [← deltaStar_sup_edges_inside Δ hAU (inf_le_left.trans le_sup_left) hHH'_sub_V,
    ← deltaStar_sup_edges_inside Δ inf_le_right inf_le_left hHH'_sub_AH,
    ← deltaStar_sup_edges_inside Δ inf_le_right inf_le_right hHH'_sub_AH']
  refine le_antisymm ?_ ?_
  · obtain ⟨J₁, h1A, h1H, hΔ1⟩ :=
      exists_mem_delta_eq_deltaStar Δ (sup_le inf_le_right (inf_le_left : H ⊓ H' ≤ H))
    obtain ⟨J₂, h2A, h2H', hΔ2⟩ :=
      exists_mem_delta_eq_deltaStar Δ (sup_le inf_le_right (inf_le_right : H ⊓ H' ≤ H'))
    have hinf_eq : J₁ ⊓ J₂ = H ⊓ H' := by
      refine le_antisymm (le_inf (inf_le_left.trans h1H) (inf_le_right.trans h2H')) ?_
      exact le_inf (le_sup_right.trans h1A) (le_sup_right.trans h2A)
    have hA_le_sup : A ⊔ (H ⊓ H') ≤ J₁ ⊔ J₂ := by
      refine sup_le ?_ (le_sup_right.trans (h1A.trans le_sup_left))
      refine ⟨fun v hv => ?_, fun u v h => (hA_edgeless u v h).elim⟩
      rcases hAU.1 hv with hvH | hvH'
      · exact Or.inl (h1A.1 (Or.inl ⟨hv, hvH⟩))
      · exact Or.inr (h2A.1 (Or.inl ⟨hv, hvH'⟩))
    have hle := deltaStar_le Δ hA_le_sup (sup_le (h1H.trans le_sup_left) (h2H'.trans le_sup_right))
    have hmod := Δ.delta_add_delta J₁ J₂
    rw [hinf_eq] at hmod
    linarith
  · obtain ⟨J, hAJ, hJU, hΔJ⟩ :=
      exists_mem_delta_eq_deltaStar Δ (sup_le hAU (inf_le_left.trans le_sup_left))
    let J₁ := J ⊓ H
    let J₂ := J ⊓ H'
    have hJ1_ge : (A ⊓ H) ⊔ (H ⊓ H') ≤ J₁ :=
      sup_le (le_inf (inf_le_left.trans (le_sup_left.trans hAJ)) inf_le_right)
        (le_inf (le_sup_right.trans hAJ) inf_le_left)
    have hJ2_ge : (A ⊓ H') ⊔ (H ⊓ H') ≤ J₂ :=
      sup_le (le_inf (inf_le_left.trans (le_sup_left.trans hAJ)) inf_le_right)
        (le_inf (le_sup_right.trans hAJ) inf_le_right)
    have hinf_eq : J₁ ⊓ J₂ = H ⊓ H' := by
      refine le_antisymm (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
        (le_inf (le_sup_right.trans hJ1_ge) (le_sup_right.trans hJ2_ge))
    have hsup_eq : J₁ ⊔ J₂ = J := by
      refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
      refine ⟨fun v hv => ?_, fun u v huv => ?_⟩
      · rcases hJU.1 hv with hvH | hvH'
        · exact Or.inl ⟨hv, hvH⟩
        · exact Or.inr ⟨hv, hvH'⟩
      · rcases hJU.2 huv with hH | hH'
        · exact Or.inl ⟨huv, hH⟩
        · exact Or.inr ⟨huv, hH'⟩
    have h1 := deltaStar_le Δ hJ1_ge inf_le_right
    have h2 := deltaStar_le Δ hJ2_ge inf_le_right
    have hmod := Δ.delta_add_delta J₁ J₂
    rw [hinf_eq, hsup_eq] at hmod
    linarith

/-- Adjacent transposition of a list `π` at index `d` (`d + 1 < π.length`). -/
@[expose] def swapAdj (π : List V) (d : ℕ) : List V :=
  π.take d ++ (π.drop (d + 1)).take 1 ++ (π.drop d).take 1 ++ π.drop (d + 2)

lemma swapAdj_eq (π : List V) (d : ℕ) :
    swapAdj π d =
      π.take d ++ (π.drop (d + 1)).take 1 ++ (π.drop d).take 1 ++ π.drop (d + 2) := rfl

lemma swapAdj_length (π : List V) {d : ℕ} (hd : d + 1 < π.length) :
    (swapAdj π d).length = π.length := by
  unfold swapAdj
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

lemma swapAdj_take_eq (π : List V) {d t : ℕ} (hd : d + 1 < π.length) (ht : t ≠ d + 1) :
    ∀ v : V, v ∈ (swapAdj π d).take t ↔ v ∈ π.take t := by
  intro v
  have hd_le : d ≤ π.length := by omega
  have hsplit : π = (π.take d ++ [π[d], π[d + 1]]) ++ π.drop (d + 2) := by
    have h1 : π.drop d = π[d] :: π.drop (d + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by omega)]
    have h2 : π.drop (d + 1) = π[d + 1] :: π.drop (d + 2) := by
      rw [← List.cons_getElem_drop_succ (h := hd)]
    calc π = π.take d ++ π.drop d := (List.take_append_drop d π).symm
      _ = π.take d ++ (π[d] :: π[d + 1] :: π.drop (d + 2)) := by rw [h1, h2]
      _ = (π.take d ++ [π[d], π[d + 1]]) ++ π.drop (d + 2) := by simp
  have hswap : swapAdj π d = (π.take d ++ [π[d + 1], π[d]]) ++ π.drop (d + 2) := by
    unfold swapAdj
    have h1 : (π.drop d).take 1 = [π[d]] := by
      rw [← List.cons_getElem_drop_succ (h := by omega)]; rfl
    have h2 : (π.drop (d + 1)).take 1 = [π[d + 1]] := by
      rw [← List.cons_getElem_drop_succ (h := hd)]; rfl
    rw [h1, h2]; simp [List.append_assoc]
  by_cases hle : t ≤ d
  · have hlen : (π.take d).length = d := List.length_take_of_le hd_le
    rw [hswap, List.append_assoc, List.take_append_of_le_length (by omega), List.take_take,
      Nat.min_eq_left hle]
  · have hge : d + 2 ≤ t := by omega
    have hlen1 : (π.take d ++ [π[d + 1], π[d]]).length = d + 2 := by
      simp [List.length_take_of_le hd_le]
    have hlen2 : (π.take d ++ [π[d], π[d + 1]]).length = d + 2 := by
      simp [List.length_take_of_le hd_le]
    have hL : (swapAdj π d).take t =
        (π.take d ++ [π[d + 1], π[d]]) ++ (π.drop (d + 2)).take (t - (d + 2)) := by
      rw [hswap, List.take_append, List.take_of_length_le (by omega), hlen1]
    have hR : π.take t =
        (π.take d ++ [π[d], π[d + 1]]) ++ (π.drop (d + 2)).take (t - (d + 2)) := by
      conv_lhs => rw [hsplit]
      rw [List.take_append, List.take_of_length_le (by omega), hlen2]
    rw [hL, hR]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto

lemma isVertOrdering_swapAdj {G : SimpleGraph V} {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) {d : ℕ} (hd : d + 1 < π.length) :
    IsVertOrdering H (swapAdj π d) := by
  have hperm : List.Perm (swapAdj π d) π := by
    have hsplit : π = π.take d ++ [π[d], π[d + 1]] ++ π.drop (d + 2) := by
      have h1 : π.drop d = π[d] :: π.drop (d + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by omega)]
      have h2 : π.drop (d + 1) = π[d + 1] :: π.drop (d + 2) := by
        rw [← List.cons_getElem_drop_succ (h := hd)]
      calc π = π.take d ++ π.drop d := (List.take_append_drop d π).symm
        _ = π.take d ++ (π[d] :: π[d + 1] :: π.drop (d + 2)) := by rw [h1, h2]
        _ = π.take d ++ [π[d], π[d + 1]] ++ π.drop (d + 2) := by simp
    have hswap : swapAdj π d = π.take d ++ [π[d + 1], π[d]] ++ π.drop (d + 2) := by
      unfold swapAdj
      have h1 : (π.drop d).take 1 = [π[d]] := by
        rw [← List.cons_getElem_drop_succ (h := by omega)]; rfl
      have h2 : (π.drop (d + 1)).take 1 = [π[d + 1]] := by
        rw [← List.cons_getElem_drop_succ (h := hd)]; rfl
      rw [h1, h2]; simp [List.append_assoc]
    rw [hswap]
    conv_rhs => rw [hsplit]
    exact ((List.Perm.swap π[d] π[d + 1] []).append_left _).append_right _
  exact ⟨hperm.nodup_iff.mpr hπ.1, fun v => hperm.mem_iff.trans (hπ.2 v)⟩

lemma phiExp_swapAdj_eq [Fintype V] {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (H : G.Subgraph) (π : List V)
    {d : ℕ} (hd : d + 1 < π.length) (i : Fin π.length)
    (hi1 : i.val ≠ d) (hi2 : i.val ≠ d + 1) :
    phiExp Δ H (swapAdj π d) ⟨i.val, (swapAdj_length π hd).symm ▸ i.isLt⟩ =
      phiExp Δ H π i := by
  unfold phiExp
  have h1 : prefixSubgraph G (swapAdj π d) (i.val + 1) = prefixSubgraph G π (i.val + 1) :=
    Subgraph.ext (Set.ext fun v => swapAdj_take_eq π hd (by omega) v)
      (funext fun _ => funext fun _ => rfl)
  have h2 : prefixSubgraph G (swapAdj π d) i.val = prefixSubgraph G π i.val :=
    Subgraph.ext (Set.ext fun v => swapAdj_take_eq π hd hi2 v)
      (funext fun _ => funext fun _ => rfl)
  rw [h1, h2]

end PhiExponents

/-! ### Part 2: Recursive Tree Bit-Encoding, Lemma 6.13, and `mapAtDepth` -/

section TreeEncoding

/-- Recursive bit-width of a tree with root word (`w + 1` bits) and branching list `bs`:
- `[]` (leaf): `w + 1` bits (its own word).
- `b :: bs` (internal node): `(w + 1) + b * treeBits w bs` bits (its word plus `b` child subtrees).
In particular, bit `0` of any subtree is ALWAYS the non-null flag of its root word! -/
@[expose] def treeBits (w : ℕ) : List ℕ → ℕ
  | [] => w + 1
  | b :: bs => (w + 1) + b * treeBits w bs

@[simp] lemma treeBits_nil (w : ℕ) : treeBits w [] = w + 1 := rfl

@[simp] lemma treeBits_cons (w b : ℕ) (bs : List ℕ) :
    treeBits w (b :: bs) = (w + 1) + b * treeBits w bs := rfl

lemma treeBits_pos (w : ℕ) (bs : List ℕ) : 0 < treeBits w bs := by
  cases bs <;> simp

/-- General upper bound on `treeBits w bs`: if every branching factor is `≥ 1`, then
`treeBits w bs ≤ (w + 1) * (bs.length + 1) * bs.prod`. -/
lemma treeBits_le (w : ℕ) (bs : List ℕ) (hpos : ∀ b ∈ bs, 1 ≤ b) :
    treeBits w bs ≤ (w + 1) * (bs.length + 1) * bs.prod := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb : 1 ≤ b := hpos b List.mem_cons_self
    have ih' := ih fun x hx => hpos x (List.mem_cons_of_mem b hx)
    simp only [treeBits_cons, List.length_cons, List.prod_cons]
    have h1 : b * treeBits w bs ≤ b * ((w + 1) * (bs.length + 1) * bs.prod) :=
      Nat.mul_le_mul_left b ih'
    have h2 : 1 ≤ b * bs.prod :=
      Nat.mul_pos (by omega)
        (List.prod_pos fun x hx => by have := hpos x (List.mem_cons_of_mem b hx); omega)
    have h3 : (w + 1) ≤ (w + 1) * (b * bs.prod) := Nat.le_mul_of_pos_right _ h2
    have hring : (w + 1) * (b * bs.prod) + b * ((w + 1) * (bs.length + 1) * bs.prod) =
        (w + 1) * (bs.length + 1 + 1) * (b * bs.prod) := by ring
    omega

/-- Extract the root `Word w` from a `treeBits w bs` bitvector. -/
@[expose] def treeRootWord {w : ℕ} {bs : List ℕ} (t : Fin (treeBits w bs) → Bool) : Word w :=
  match bs with
  | [] => t
  | _ :: _ => fun c => t (Fin.castAdd _ c)

lemma treeRootWord_nil {w : ℕ} (t : Fin (treeBits w []) → Bool) :
    treeRootWord t = t := rfl

lemma treeRootWord_cons {w b : ℕ} {bs : List ℕ}
    (t : Fin (treeBits w (b :: bs)) → Bool) (c : Fin (w + 1)) :
    treeRootWord t c = t (Fin.castAdd (b * treeBits w bs) c) := rfl

/-- Extract child `i : Fin b` from a `treeBits w (b :: bs)` bitvector. -/
@[expose] def treeChild {w b : ℕ} {bs : List ℕ}
    (t : Fin (treeBits w (b :: bs)) → Bool) (i : Fin b) : Fin (treeBits w bs) → Bool :=
  fun k => t (Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))

lemma treeChild_apply {w b : ℕ} {bs : List ℕ}
    (t : Fin (treeBits w (b :: bs)) → Bool) (i : Fin b) (k : Fin (treeBits w bs)) :
    treeChild t i k = t (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) := rfl

/-- A `treeBits w bs` bitvector is `TreeOK` if its root word is `WordOK`, all child subtrees are
`TreeOK`, and whenever the root word is `NULL` (`t 0 = false`), EVERY bit in `t` is `false`. -/
@[expose] def TreeOK (w : ℕ) : (bs : List ℕ) → (Fin (treeBits w bs) → Bool) → Prop
  | [], t => WordOK t
  | _ :: _, t =>
      WordOK (treeRootWord t) ∧
      (∀ i, TreeOK w _ (treeChild t i)) ∧
      (treeRootWord t 0 = false → ∀ idx, t idx = false)

lemma treeOK_bit0_false_implies_all_false {w : ℕ} {bs : List ℕ}
    {t : Fin (treeBits w bs) → Bool} (hok : TreeOK w bs t)
    (h0 : t ⟨0, treeBits_pos w bs⟩ = false) : ∀ idx, t idx = false := by
  cases bs with
  | nil => exact hok h0
  | cons b bs => exact hok.2.2 h0

/-- A `TreeOK` bitvector of shape `bs`, regarded as a single wide `Word (treeBits w bs - 1)`,
is ALWAYS `WordOK` — so `hashCircuit` can hash entire subtrees as atomic words! -/
lemma treeOK_as_wordOK {w : ℕ} {bs : List ℕ} {t : Fin (treeBits w bs) → Bool}
    (hok : TreeOK w bs t) :
    WordOK (w := treeBits w bs - 1)
      (fun idx => t (Fin.cast (Nat.sub_add_cancel (treeBits_pos w bs)) idx)) := by
  intro h0 c
  exact treeOK_bit0_false_implies_all_false hok h0 _

/-- Apply an `AC0Circuit` `C` in parallel to every subtree at depth `d` inside a tree of shape
`bs` (keeping all ancestor node words unchanged by pure wiring). -/
@[expose] def mapAtDepth (w : ℕ) : (d : ℕ) → (bs bsOut : List ℕ) →
    AC0Circuit (treeBits w (bs.drop d)) (treeBits w bsOut) →
    AC0Circuit (treeBits w bs) (treeBits w (bs.take d ++ bsOut))
  | 0, _, _, C => C
  | _ + 1, [], _, C => C
  | d + 1, b :: bs, bsOut, C =>
      let rootWire : AC0Circuit (treeBits w (b :: bs)) (w + 1) :=
        Circuit.wiring Unbounded.signature fun c => Fin.castAdd (b * treeBits w bs) c
      let childCirc (i : Fin b) :
          AC0Circuit (treeBits w (b :: bs)) (treeBits w (bs.take d ++ bsOut)) :=
        (mapAtDepth w d bs bsOut C).comp
          (Circuit.wiring Unbounded.signature fun k =>
            Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))
      rootWire.append (stackCircuits childCirc)

lemma depth_mapAtDepth_le (w : ℕ) (d : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (treeBits w (bs.drop d)) (treeBits w bsOut)) :
    (mapAtDepth w d bs bsOut C).depth ≤ C.depth := by
  induction d generalizing bs with
  | zero => exact le_rfl
  | succ d ih =>
    cases bs with
    | nil => exact le_rfl
    | cons b bs =>
      let C' : AC0Circuit (treeBits w (bs.drop d)) (treeBits w bsOut) := C
      let rootW : AC0Circuit (w + 1 + b * treeBits w bs) (w + 1) :=
        Circuit.wiring Unbounded.signature fun c => Fin.castAdd (b * treeBits w bs) c
      let childC (i : Fin b) :
          AC0Circuit (w + 1 + b * treeBits w bs) (treeBits w (bs.take d ++ bsOut)) :=
        (mapAtDepth w d bs bsOut C').comp
          (Circuit.wiring Unbounded.signature fun k =>
            Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))
      change (rootW.append (stackCircuits childC)).depth ≤ C'.depth
      refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · rw [depth_wiring_eq_zero]; exact Nat.zero_le _
      · refine depth_stackCircuits_le _ fun i => ?_
        dsimp only [childC]
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [depth_wiring_eq_zero, Nat.add_zero]
        exact ih bs C'

lemma wireCount_mapAtDepth (w : ℕ) (d : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (treeBits w (bs.drop d)) (treeBits w bsOut)) :
    wireCount (mapAtDepth w d bs bsOut C) = (bs.take d).prod * wireCount C := by
  induction d generalizing bs with
  | zero => simp [mapAtDepth]; rfl
  | succ d ih =>
    cases bs with
    | nil => simp [mapAtDepth]; rfl
    | cons b bs =>
      let C' : AC0Circuit (treeBits w (bs.drop d)) (treeBits w bsOut) := C
      let rootW : AC0Circuit (w + 1 + b * treeBits w bs) (w + 1) :=
        Circuit.wiring Unbounded.signature fun c => Fin.castAdd (b * treeBits w bs) c
      let childC (i : Fin b) :
          AC0Circuit (w + 1 + b * treeBits w bs) (treeBits w (bs.take d ++ bsOut)) :=
        (mapAtDepth w d bs bsOut C').comp
          (Circuit.wiring Unbounded.signature fun k =>
            Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))
      change wireCount (rootW.append (stackCircuits childC)) =
        (b * (bs.take d).prod) * wireCount C'
      rw [wireCount_append, wireCount_wiring, Nat.zero_add, wireCount_stackCircuits]
      have hterm : ∀ i : Fin b, wireCount (childC i) = (bs.take d).prod * wireCount C' :=
        fun i => by
          dsimp only [childC]
          rw [wireCount_comp, wireCount_wiring, Nat.zero_add, ih]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_assoc]

/-! ### Part 3: Branching Capacities, `treeShape`, and Lemma 6.13 -/

section Lemma613

variable {V : Type*} [Fintype V]

/-- Vertex payload bit-width `vertWordBits n := Nat.clog 2 (n + 1)` so every `x < n` fits in
`vertWordBits n` bits (`n < 2 ^ vertWordBits n`). -/
@[expose] def vertWordBits (n : ℕ) : ℕ := Nat.clog 2 (n + 1)

lemma lt_two_pow_vertWordBits (n : ℕ) : n < 2 ^ vertWordBits n := by
  unfold vertWordBits
  have h := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
  omega

/-- Target non-null child bound `branchCap Δ n H π i := max 1 ⌈goodBound G n · n^{φ_i}⌉₊`. -/
@[expose] noncomputable def branchCap {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (i : Fin π.length) : ℕ :=
  max 1 (Nat.ceil (goodBound G n * (n : ℝ) ^ (phiExp Δ H π i)))

lemma branchCap_eq {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (i : Fin π.length) :
    branchCap Δ n H π i =
      max 1 (Nat.ceil (goodBound G n * (n : ℝ) ^ (phiExp Δ H π i))) := rfl

lemma one_le_branchCap {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (i : Fin π.length) :
    1 ≤ branchCap Δ n H π i := le_max_left _ _

/-- Hash-table branching width at level `i`: `branchCap * hashBuckets (rLog n)`. -/
@[expose] noncomputable def branchWidth {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (i : Fin π.length) : ℕ :=
  branchCap Δ n H π i * hashBuckets (rLog n)

lemma branchWidth_eq {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (i : Fin π.length) :
    branchWidth Δ n H π i = branchCap Δ n H π i * hashBuckets (rLog n) := rfl

lemma one_le_branchWidth {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (i : Fin π.length) :
    1 ≤ branchWidth Δ n H π i := by
  rw [branchWidth_eq, hashBuckets_eq]
  have h1 := one_le_branchCap Δ n H π i
  have h2 := one_le_rLog n
  have h3 : 1 ≤ 8 * (rLog n) ^ 2 := by nlinarith
  exact Nat.mul_pos h1 h3

/-- Full list of branching widths `[branchWidth 0, ..., branchWidth (k - 1)]` for `T(H, π)`. -/
@[expose] noncomputable def treeShape {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) : List ℕ :=
  List.ofFn (branchWidth Δ n H π)

lemma treeShape_eq {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) :
    treeShape Δ n H π = List.ofFn (branchWidth Δ n H π) := rfl

@[simp] lemma treeShape_length {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) :
    (treeShape Δ n H π).length = π.length := List.length_ofFn

@[simp] lemma treeShape_getElem {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (i : ℕ)
    (hi : i < (treeShape Δ n H π).length) :
    (treeShape Δ n H π)[i] =
      branchWidth Δ n H π ⟨i, (treeShape_length Δ n H π) ▸ hi⟩ := List.getElem_ofFn _

lemma goodBound_ge_one (G : SimpleGraph V) (n : ℕ) : (1 : ℝ) ≤ goodBound G n := by
  rw [goodBound_eq]
  have h1 : (1 : ℝ) ≤ ((allSubgraphs G).card : ℝ) := by
    have hne : (allSubgraphs G).Nonempty := ⟨⊥, mem_allSubgraphs ⊥⟩
    exact_mod_cast Finset.Nonempty.card_pos hne
  have h2 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  have h1sq : (1 : ℝ) ≤ ((allSubgraphs G).card : ℝ) ^ 2 := by nlinarith
  have h2p : (1 : ℝ) ≤ (rLog n : ℝ) ^ (2 * Fintype.card V) := one_le_pow₀ h2
  nlinarith

lemma branchCap_le_real {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) (i : Fin π.length) :
    (branchCap Δ n H π i : ℝ) ≤ 2 * goodBound G n * (n : ℝ) ^ (phiExp Δ H π i) := by
  unfold branchCap
  have hgb : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hφ : 0 ≤ phiExp Δ H π i := (lemma_6_12 Δ hπ i).1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrp : (1 : ℝ) ≤ (n : ℝ) ^ (phiExp Δ H π i) := Real.one_le_rpow hn1 hφ
  have hprod : (1 : ℝ) ≤ goodBound G n * (n : ℝ) ^ (phiExp Δ H π i) := by nlinarith
  have hceil : (Nat.ceil (goodBound G n * (n : ℝ) ^ (phiExp Δ H π i)) : ℝ) ≤
      goodBound G n * (n : ℝ) ^ (phiExp Δ H π i) + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- **Lemma 6.13 (Rosenthal IPEC 2019)**: for every subgraph `H`, vertex ordering `π`, and
`n ≥ 1`, the total bit size of the tree representation `T(H, π)` is `Õ(n^{Δ(H)})`, explicitly
bounded by `(vertWordBits n + 1) * (π.length + 1) * (16 * goodBound G n * (rLog n)^2)^π.length`
times `n^{Δ(H)}`. -/
theorem lemma_6_13 {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) :
    (treeBits (vertWordBits n) (treeShape Δ n H π) : ℝ) ≤
      ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
        (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : ∀ b ∈ treeShape Δ n H π, 1 ≤ b := by
    intro b hb
    rw [treeShape, List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    exact one_le_branchWidth Δ n H π i
  have htb := treeBits_le (vertWordBits n) (treeShape Δ n H π) hpos
  have hlen : (treeShape Δ n H π).length = π.length := List.length_ofFn
  have hgb0 : (0 : ℝ) ≤ goodBound G n := by linarith [goodBound_ge_one G n]
  have hprod : ((treeShape Δ n H π).prod : ℝ) ≤
      (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
    rw [treeShape, List.prod_ofFn, Nat.cast_prod]
    calc ∏ i : Fin π.length, (branchWidth Δ n H π i : ℝ)
        ≤ ∏ i : Fin π.length,
            ((16 * goodBound G n * ((rLog n : ℝ) ^ 2)) * (n : ℝ) ^ (phiExp Δ H π i)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
          rw [branchWidth_eq, hashBuckets_eq]
          push_cast
          have hbc := branchCap_le_real Δ n hn hπ i
          have hr2 : (0 : ℝ) ≤ 8 * (rLog n : ℝ) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hbc hr2
          linarith
      _ = (∏ _i : Fin π.length, (16 * goodBound G n * ((rLog n : ℝ) ^ 2))) *
            (∏ i : Fin π.length, (n : ℝ) ^ (phiExp Δ H π i)) := Finset.prod_mul_distrib
      _ = (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length *
            (n : ℝ) ^ (∑ i : Fin π.length, phiExp Δ H π i) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_sum_of_pos hn_pos]
      _ ≤ (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (sum_phiExp_take_le Δ hπ π.length le_rfl))
            (by positivity)
  have htbR : (treeBits (vertWordBits n) (treeShape Δ n H π) : ℝ) ≤
      ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
        ((treeShape Δ n H π).prod : ℝ) := by
    rw [hlen] at htb
    exact_mod_cast htb
  calc (treeBits (vertWordBits n) (treeShape Δ n H π) : ℝ)
      ≤ ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
          ((treeShape Δ n H π).prod : ℝ) := htbR
    _ ≤ ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
          ((16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length * (n : ℝ) ^ (Δ.delta H)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

end Lemma613

end TreeEncoding

/-! ### Part 4: Compiling Boundary Witness for Lemma 6.15 (`Δ(H ⊔ H')` Needed) -/

section Lemma615Witness

/-- **Compiling boundary witness for Lemma 6.15**: on `K_8` (`⊤ : SimpleGraph (Fin 8)`) with
uniform threshold weighting `α ≡ 1` and `β ≡ 2 / 7` on all 28 edges (`Δ(K_8) = 8 - 28 · (2/7) = 0`),
two disjoint 4-vertex edgeless subgraphs `H, H'` satisfy `Δ(H) = 4`, `Δ(H') = 4`, and
`Δ(H ⊔ H') = 8 > max(Δ(H), Δ(H')) + 2 = 6`. Thus Lemma 6.15's wire exponent cannot be bounded by
`max(Δ(H), Δ(H')) + 2` in general without also including `Δ(H ⊔ H')` (which still lies at most
`κ_Δ(G)` along every union sequence, leaving Theorem 6.1 unaffected). -/
theorem lemma_6_15_union_delta_needed :
    ∃ (Δ : ThresholdWeighting (⊤ : SimpleGraph (Fin 8)))
      (H H' : (⊤ : SimpleGraph (Fin 8)).Subgraph),
      Δ.delta H = 4 ∧ Δ.delta H' = 4 ∧
      Δ.delta (H ⊔ H') = 8 ∧
      max (Δ.delta H) (Δ.delta H') + 2 < Δ.delta (H ⊔ H') := by
  let G : SimpleGraph (Fin 8) := ⊤
  let α : Fin 8 → ℝ := fun _ => 1
  let β : Sym2 (Fin 8) → ℝ := fun e => if e ∈ G.edgeSet then 2 / 7 else 0
  have hβ_on : ∀ e ∈ G.edgeSet, β e = 2 / 7 := fun e he => by simp [β, he]
  have hβ_le : ∀ J : G.Subgraph, betaSum β J ≤ alphaSum α J := by
    intro J
    classical
    rw [alphaSum_def, betaSum_def]
    have hsumβ : ∑ e ∈ subgraphEdgesFinset J, β e =
        ((subgraphEdgesFinset J).card : ℝ) * (2 / 7) := by
      calc ∑ e ∈ subgraphEdgesFinset J, β e
          = ∑ _e ∈ subgraphEdgesFinset J, (2 / 7 : ℝ) :=
            Finset.sum_congr rfl fun e he =>
              hβ_on e (J.edgeSet_subset (mem_subgraphEdgesFinset.mp he))
        _ = ((subgraphEdgesFinset J).card : ℝ) * (2 / 7) := by simp
    rw [hsumβ]
    simp only [α, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hE_le : 2 * (subgraphEdgesFinset J).card ≤
        (subgraphVertsFinset J).card * ((subgraphVertsFinset J).card - 1) := by
      let S := subgraphVertsFinset J
      let E := subgraphEdgesFinset J
      let f₁ : Sym2 (Fin 8) → Fin 8 × Fin 8 := fun e => (edgeFst e, edgeSnd e)
      let f₂ : Sym2 (Fin 8) → Fin 8 × Fin 8 := fun e => (edgeSnd e, edgeFst e)
      have hf1_inj : Function.Injective f₁ := fun e₁ e₂ h => by
        have hp := Prod.mk.inj h
        rw [← mk_edgeFst_edgeSnd e₁, ← mk_edgeFst_edgeSnd e₂, hp.1, hp.2]
      have hf2_inj : Function.Injective f₂ := fun e₁ e₂ h => by
        have hp := Prod.mk.inj h
        rw [← mk_edgeFst_edgeSnd e₁, ← mk_edgeFst_edgeSnd e₂, hp.1, hp.2]
      have hadj : ∀ e ∈ E, J.Adj (edgeFst e) (edgeSnd e) := fun e he => by
        have hm := mem_subgraphEdgesFinset.mp he
        rwa [← mk_edgeFst_edgeSnd e] at hm
      have hsub1 : E.image f₁ ⊆ S.offDiag := by
        intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
        have h := hadj e he
        exact Finset.mem_offDiag.mpr ⟨mem_subgraphVertsFinset.mpr (J.edge_vert h),
          mem_subgraphVertsFinset.mpr (J.edge_vert h.symm), h.ne⟩
      have hsub2 : E.image f₂ ⊆ S.offDiag := by
        intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
        have h := hadj e he
        exact Finset.mem_offDiag.mpr ⟨mem_subgraphVertsFinset.mpr (J.edge_vert h.symm),
          mem_subgraphVertsFinset.mpr (J.edge_vert h), h.ne.symm⟩
      have hdisj : Disjoint (E.image f₁) (E.image f₂) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨e₂, _, h2⟩ := Finset.mem_image.mp hp2
        have hp := Prod.mk.inj h2
        have heq : e₁ = e₂ := by
          rw [← mk_edgeFst_edgeSnd e₁, ← mk_edgeFst_edgeSnd e₂, ← hp.1, ← hp.2, Sym2.eq_swap]
        subst heq
        exact (hadj e₁ he₁).ne hp.1.symm
      have hcard_u : (E.image f₁ ∪ E.image f₂).card = 2 * E.card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1_inj,
          Finset.card_image_of_injective _ hf2_inj]
        omega
      have hoff : S.offDiag.card = S.card * (S.card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle_u : (E.image f₁ ∪ E.image f₂).card ≤ S.offDiag.card :=
        Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      change 2 * E.card ≤ S.card * (S.card - 1)
      omega
    have hV_le8 : (subgraphVertsFinset J).card ≤ 8 := by
      have := Finset.card_le_univ (subgraphVertsFinset J)
      simpa using this
    have hE7 : 2 * (subgraphEdgesFinset J).card ≤ 7 * (subgraphVertsFinset J).card := by
      have h1 : (subgraphVertsFinset J).card - 1 ≤ 7 := by omega
      calc 2 * (subgraphEdgesFinset J).card
          ≤ (subgraphVertsFinset J).card * ((subgraphVertsFinset J).card - 1) := hE_le
        _ ≤ (subgraphVertsFinset J).card * 7 := Nat.mul_le_mul_left _ h1
        _ = 7 * (subgraphVertsFinset J).card := Nat.mul_comm _ _
    have hE7R : 2 * ((subgraphEdgesFinset J).card : ℝ) ≤
        7 * ((subgraphVertsFinset J).card : ℝ) := by exact_mod_cast hE7
    linarith
  have htop_eq : alphaSum α (⊤ : G.Subgraph) = betaSum β (⊤ : G.Subgraph) := by
    rw [alphaSum_def, betaSum_def]
    have hsumβ : ∑ e ∈ subgraphEdgesFinset (⊤ : G.Subgraph), β e =
        ((subgraphEdgesFinset (⊤ : G.Subgraph)).card : ℝ) * (2 / 7) := by
      calc ∑ e ∈ subgraphEdgesFinset (⊤ : G.Subgraph), β e
          = ∑ _e ∈ subgraphEdgesFinset (⊤ : G.Subgraph), (2 / 7 : ℝ) :=
            Finset.sum_congr rfl fun e he => hβ_on e ((⊤ : G.Subgraph).edgeSet_subset
              (mem_subgraphEdgesFinset.mp he))
        _ = ((subgraphEdgesFinset (⊤ : G.Subgraph)).card : ℝ) * (2 / 7) := by simp
    rw [hsumβ]
    simp only [α, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hV : (subgraphVertsFinset (⊤ : G.Subgraph)).card = 8 := by
      have : subgraphVertsFinset (⊤ : G.Subgraph) = Finset.univ := by ext x; simp
      rw [this]; simp
    have hE : (subgraphEdgesFinset (⊤ : G.Subgraph)).card = 28 := by
      have hEq : subgraphEdgesFinset (⊤ : G.Subgraph) = G.edgeFinset := by
        ext e; simp [mem_subgraphEdgesFinset, SimpleGraph.mem_edgeFinset]
      rw [hEq]
      have hdeg := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : Fin 8, G.degree v = 56 := by
        have hd : ∀ v : Fin 8, G.degree v = 7 := fun v => by
          have : G.neighborFinset v = Finset.univ.erase v := by ext u; simp [G, ne_comm]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, this]; simp
        simp [hd]
      omega
    rw [hV, hE]; norm_num
  let Δ : ThresholdWeighting G :=
    { α := α
      β := β
      α_nonneg := fun _ => by norm_num [α]
      α_le_one := fun _ => by norm_num [α]
      β_nonneg := fun e => by dsimp only [β]; split_ifs <;> norm_num
      β_le_two := fun e => by dsimp only [β]; split_ifs <;> norm_num
      β_support := fun e he => by simp [β, he]
      delta_nonneg := fun J => sub_nonneg.mpr (hβ_le J)
      delta_top := sub_eq_zero.mpr htop_eq }
  let H : G.Subgraph :=
    { verts := {v : Fin 8 | v.val < 4}
      Adj := fun _ _ => False
      adj_sub h := h.elim
      edge_vert h := h.elim
      symm := ⟨fun _ _ h => h.elim⟩ }
  let H' : G.Subgraph :=
    { verts := {v : Fin 8 | 4 ≤ v.val}
      Adj := fun _ _ => False
      adj_sub h := h.elim
      edge_vert h := h.elim
      symm := ⟨fun _ _ h => h.elim⟩ }
  have hΔH : Δ.delta H = 4 := by
    rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def]
    have hE : subgraphEdgesFinset H = ∅ := by
      ext e; simp only [mem_subgraphEdgesFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ a b => simp [H]
    have hV : (subgraphVertsFinset H).card = 4 := by
      have : subgraphVertsFinset H = Finset.univ.filter fun v : Fin 8 => v.val < 4 := by
        ext x; simp [H, mem_subgraphVertsFinset]
      rw [this]; decide
    rw [hE, Finset.sum_empty, sub_zero]
    simp [Δ, α, hV]
  have hΔH' : Δ.delta H' = 4 := by
    rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def]
    have hE : subgraphEdgesFinset H' = ∅ := by
      ext e; simp only [mem_subgraphEdgesFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ a b => simp [H']
    have hV : (subgraphVertsFinset H').card = 4 := by
      have : subgraphVertsFinset H' = Finset.univ.filter fun v : Fin 8 => 4 ≤ v.val := by
        ext x; simp [H', mem_subgraphVertsFinset]
      rw [this]; decide
    rw [hE, Finset.sum_empty, sub_zero]
    simp [Δ, α, hV]
  have hΔU : Δ.delta (H ⊔ H') = 8 := by
    rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def]
    have hE : subgraphEdgesFinset (H ⊔ H') = ∅ := by
      ext e
      simp only [mem_subgraphEdgesFinset, Subgraph.edgeSet_sup, Set.mem_union,
        Finset.notMem_empty, iff_false, not_or]
      induction e using Sym2.ind with
      | _ a b => simp [H, H']
    have hV : (subgraphVertsFinset (H ⊔ H')).card = 8 := by
      have : subgraphVertsFinset (H ⊔ H') = Finset.univ := by
        ext x; simp only [mem_subgraphVertsFinset, Subgraph.verts_sup, Set.mem_union,
          Finset.mem_univ, iff_true, H, H', Set.mem_ofPred_eq]; omega
      rw [this]; simp
    rw [hE, Finset.sum_empty, sub_zero]
    simp [Δ, α, hV]
  refine ⟨Δ, H, H', hΔH, hΔH', hΔU, ?_⟩
  rw [hΔH, hΔH', hΔU]; norm_num

end Lemma615Witness

end

end Papers.lipics_ipec_2019_24
