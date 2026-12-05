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

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.lipics_ipec_2019_24.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph-Theoretic Properties of $\kappa(G)$ (Theorem 3.8 and Corollary 3.9)

This module proves all three parts of Theorem 3.8 (Li–Razborov–Rossman [10], cited in Section 3.2)
and Corollary 3.9 unconditionally under standard Lean axioms:

* **Theorem 3.8(i)** (`exists_unit_alpha_kappaDelta_eq_kappa`): there exists a threshold weighting
  `Δ = (1, β) ∈ θ(G)` with `κ_Δ(G) = κ(G)`.
* **Theorem 3.8(ii)** (`kappa_ge_edgeExpansion_div`): for every graph `G` with `|V(G)| ≥ 3` and
  no isolated vertices, `κ(G) ≥ |V(G)| · h(G) / (3 · maxDeg(G))`. We also record the sharp
  boundary witness `kappa_top_fin_two_eq_zero` showing that `κ(K_2) = 0 < 2 / 3`.
* **Theorem 3.8(iii)** (`kappa_le_of_isMinor`): if `G` is a minor of `H` (both without isolated
  vertices), then `κ(G) ≤ κ(H)`.
* **Corollary 3.9** (`kappa_theta_card_of_expander`): bounded-degree expanders satisfy
  `κ(G) = Θ(|V(G)|)`.
-/

public section

namespace Papers.lipics_ipec_2019_24

open Finset SimpleGraph
open scoped BigOperators

/-! ### Theorem 3.8(i): Maximizing Threshold Weighting with $\alpha \equiv 1$ -/

section UnitAlpha

variable {V : Type*} [Fintype V]

/-- **Theorem 3.8(i)**: for any nonempty finite graph `G` without isolated vertices, there exists
a threshold weighting `Δ = (1, β) ∈ θ(G)` attaining `κ_Δ(G) = κ(G)`. -/
theorem exists_unit_alpha_kappaDelta_eq_kappa (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hnoiso : ∀ v : V, 0 < G.degree v) :
    ∃ Δ : ThresholdWeighting G, (∀ v : V, Δ.α v = 1) ∧ kappaDelta G Δ = kappa G := by
  classical
  have hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  obtain ⟨Δ, hΔ⟩ := exists_optimal_thresholdWeighting G hne
  -- For each vertex `v`, pick an incident edge `inc v ∈ G.edgeSet`.
  have hnbr : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
    have hdeg := hnoiso v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
    obtain ⟨w, hw⟩ := hdeg
    exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩
  let mate : V → V := fun v => (hnbr v).choose
  have hmate : ∀ v : V, G.Adj v (mate v) := fun v => (hnbr v).choose_spec
  let incEdge : V → Sym2 V := fun v => s(v, mate v)
  have hinc_mem : ∀ v : V, incEdge v ∈ G.edgeSet := fun v => hmate v
  let β' : Sym2 V → ℝ := fun e =>
    Δ.β e + ∑ v ∈ Finset.univ.filter (fun v => incEdge v = e), (1 - Δ.α v)
  have hdiff : ∀ H : G.Subgraph,
      alphaSum (fun _ : V => (1 : ℝ)) H - betaSum β' H =
        Δ.delta H +
          ∑ v ∈ (subgraphVertsFinset H).filter (fun v => incEdge v ∉ H.edgeSet), (1 - Δ.α v) := by
    intro H
    rw [ThresholdWeighting.delta_def, alphaSum_def, alphaSum_def, betaSum_def, betaSum_def]
    have hβsum : ∑ e ∈ subgraphEdgesFinset H, β' e =
        ∑ e ∈ subgraphEdgesFinset H, Δ.β e +
          ∑ v ∈ Finset.univ.filter (fun v => incEdge v ∈ H.edgeSet), (1 - Δ.α v) := by
      simp only [β', Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := incEdge) (t := subgraphEdgesFinset H)]
      · refine Finset.sum_congr rfl fun e he => Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mem_subgraphEdgesFinset] at he
        exact ⟨fun h => ⟨h ▸ he, h⟩, fun h => h.2⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact mem_subgraphEdgesFinset.mpr hv
    have hsub : (Finset.univ.filter fun v => incEdge v ∈ H.edgeSet) ⊆ subgraphVertsFinset H := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [mem_subgraphVertsFinset]
      exact H.edge_vert (Subgraph.mem_edgeSet.mp hv)
    have hαsplit :
        ∑ v ∈ subgraphVertsFinset H, (1 - Δ.α v) =
          (∑ v ∈ Finset.univ.filter (fun v => incEdge v ∈ H.edgeSet), (1 - Δ.α v)) +
            (∑ v ∈ (subgraphVertsFinset H).filter (fun v => incEdge v ∉ H.edgeSet),
              (1 - Δ.α v)) := by
      have hpart : subgraphVertsFinset H =
          (Finset.univ.filter fun v => incEdge v ∈ H.edgeSet) ∪
            (subgraphVertsFinset H).filter (fun v => incEdge v ∉ H.edgeSet) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv; by_cases he : incEdge v ∈ H.edgeSet <;> simp [hv, he]
        · rintro (he | ⟨hv, _⟩)
          · exact hsub (by simp [he])
          · exact hv
      have hdisj : Disjoint (Finset.univ.filter fun v => incEdge v ∈ H.edgeSet)
          ((subgraphVertsFinset H).filter fun v => incEdge v ∉ H.edgeSet) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        exact hv2.2 hv1
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj]
    have hαsub : ∑ v ∈ subgraphVertsFinset H, (1 : ℝ) - ∑ v ∈ subgraphVertsFinset H, Δ.α v =
        ∑ v ∈ subgraphVertsFinset H, (1 - Δ.α v) := by
      rw [Finset.sum_sub_distrib]
    rw [hβsum]
    linarith
  let Δ' : ThresholdWeighting G :=
    ThresholdWeighting.mkOfDeltaNonneg (fun _ => 1) β'
      (fun e he => by
        simp only [β', Δ.β_support e he, zero_add]
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact (he (hv ▸ hinc_mem v)).elim)
      (fun _ => le_rfl)
      (fun e => add_nonneg (Δ.β_nonneg e)
        (Finset.sum_nonneg fun v _ => sub_nonneg.mpr (Δ.α_le_one v)))
      (fun H => by
        rw [hdiff H]
        exact add_nonneg (Δ.delta_nonneg' H)
          (Finset.sum_nonneg fun v _ => sub_nonneg.mpr (Δ.α_le_one v)))
      (by
        rw [hdiff ⊤, Δ.delta_top_eq, zero_add]
        refine Finset.sum_eq_zero fun v hv => ?_
        have hnot : incEdge v ∉ (⊤ : G.Subgraph).edgeSet := (Finset.mem_filter.mp hv).2
        rw [Subgraph.edgeSet_top] at hnot
        exact (hnot (hinc_mem v)).elim)
  refine ⟨Δ', fun _ => by simp [Δ'], le_antisymm (kappaDelta_le_kappa G Δ' hne) ?_⟩
  rw [← hΔ]
  refine kappaDelta_le_kappaDelta_of_le (fun H => ?_) hne
  rw [ThresholdWeighting.mkOfDeltaNonneg_delta, hdiff H]
  linarith [Finset.sum_nonneg (s := (subgraphVertsFinset H).filter (fun v => incEdge v ∉ H.edgeSet))
    (f := fun v => 1 - Δ.α v) (fun v _ => sub_nonneg.mpr (Δ.α_le_one v))]

end UnitAlpha

/-! ### Theorem 3.8(ii): Edge Expansion Lower Bound and $K_2$ Boundary Witness -/

section EdgeExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge expansion (Cheeger constant) `h(G)` of a finite simple graph `G`:
`h(G) = min_{1 ≤ |S| ≤ |V|/2} e(S, V \ S) / |S|`. -/
noncomputable def edgeExpansion (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ 2 * S.card ≤ Fintype.card V ∧
    r = ((G.interedges S Sᶜ).card : ℝ) / (S.card : ℝ)}

theorem edgeExpansion_le_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) :
    edgeExpansion G ≤ ((G.interedges S Sᶜ).card : ℝ) / (S.card : ℝ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨T, _, _, rfl⟩
    positivity
  · exact ⟨S, hS1, hS2, rfl⟩

theorem le_edgeExpansion_of_forall (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) {c : ℝ}
    (h : ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V →
      c ≤ ((G.interedges S Sᶜ).card : ℝ) / (S.card : ℝ)) :
    c ≤ edgeExpansion G := by
  apply le_csInf
  · have hne : (Finset.univ : Finset V).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ]
      omega
    obtain ⟨v0, _⟩ := hne
    exact ⟨_, {v0}, by simp, by simp; omega, rfl⟩
  · rintro _ ⟨S, hS1, hS2, rfl⟩
    exact h S hS1 hS2

omit [DecidableEq V] in
/-- For any union sequence `S` of a graph `G` with `|V(G)| ≥ 3`, some subgraph `H ∈ S` has
`|V(G)| / 3 ≤ |V(H)| ≤ 2 |V(G)| / 3`. -/
theorem exists_balanced_mem_unionSeq {G : SimpleGraph V} {S : List G.Subgraph}
    (hS : IsUnionSeq G S) (hcard : 3 ≤ Fintype.card V) :
    ∃ H ∈ S, Fintype.card V ≤ 3 * (subgraphVertsFinset H).card ∧
      3 * (subgraphVertsFinset H).card ≤ 2 * Fintype.card V := by
  classical
  have hweak := isWeakUnionSeq_iff.mp (isUnionSeq_iff.mp hS).2
  have htop_mem : (⊤ : G.Subgraph) ∈ S := List.mem_of_getLast? hweak.1
  have hex : ∃ n : ℕ, ∃ h : n < S.length,
      Fintype.card V ≤ 3 * (subgraphVertsFinset S[n]).card := by
    obtain ⟨n, hn, hntop⟩ := List.mem_iff_getElem.mp htop_mem
    refine ⟨n, hn, ?_⟩
    rw [hntop]
    have htv : (subgraphVertsFinset (⊤ : G.Subgraph)).card = Fintype.card V := by
      have : subgraphVertsFinset (⊤ : G.Subgraph) = Finset.univ := by ext v; simp
      rw [this, Finset.card_univ]
    rw [htv]; omega
  let i0 := Nat.find hex
  have hi0 := Nat.find_spec hex
  let i : Fin S.length := ⟨i0, hi0.1⟩
  have hge : Fintype.card V ≤ 3 * (subgraphVertsFinset S[i]).card := hi0.2
  have hmin : ∀ j : Fin S.length, j < i → 3 * (subgraphVertsFinset S[j]).card < Fintype.card V := by
    intro j hj
    by_contra hnot
    push Not at hnot
    exact Nat.lt_irrefl i0 (lt_of_le_of_lt (Nat.find_min' hex ⟨j.isLt, hnot⟩) hj)
  refine ⟨S[i], List.getElem_mem i.isLt, hge, ?_⟩
  rcases hweak.2 i with ⟨u, v, huv, hedge⟩ | ⟨j₁, j₂, hj₁, hj₂, hunion⟩
  · rw [hedge]
    have hverts : subgraphVertsFinset (singleEdgeSubgraph G huv) = {u, v} := by
      ext x; simp
    rw [hverts, Finset.card_pair huv.ne]
    omega
  · rw [hunion, subgraphVertsFinset_sup]
    have h1 := hmin j₁ hj₁
    have h2 := hmin j₂ hj₂
    have hcu := Finset.card_union_le (subgraphVertsFinset S[j₁]) (subgraphVertsFinset S[j₂])
    omega

/-- **Theorem 3.8(ii)**: for every graph `G` with `|V(G)| ≥ 3` and no isolated vertices,
`κ(G) ≥ |V(G)| · h(G) / (3 · maxDeg(G))`. -/
theorem kappa_ge_edgeExpansion_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hnoiso : ∀ v : V, 0 < G.degree v) :
    (Fintype.card V : ℝ) * edgeExpansion G / (3 * (G.maxDegree : ℝ)) ≤ kappa G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  let Δ₀ := uniformWalkWeighting G hnoiso
  refine le_trans ?_ (kappaDelta_le_kappa G Δ₀ hne)
  apply le_kappaDelta_of_forall hne
  intro S hS
  obtain ⟨H, hHS, hlo, hhi⟩ := exists_balanced_mem_unionSeq hS hcard
  refine le_trans ?_ (delta_le_seqCost Δ₀ hHS)
  -- Lower-bound `Δ₀(H)` by `e(V(H), V(H)ᶜ) / maxDeg(G)`.
  have hmaxpos : 0 < G.maxDegree := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (hnoiso v0) (G.degree_le_maxDegree v0)
  have hmaxposR : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hmaxpos
  set U := subgraphVertsFinset H
  have hΔ_ge : ((G.interedges U Uᶜ).card : ℝ) / (G.maxDegree : ℝ) ≤ Δ₀.delta H := by
    rw [uniformWalkWeighting_delta_eq G hnoiso H]
    have hterm :
        ∑ v ∈ U,
          ∑ _u ∈ (Finset.univ.filter fun u => G.Adj u v ∧ u ∉ U),
            (1 : ℝ) / (G.maxDegree : ℝ) ≤
        ∑ v ∈ U,
          ∑ _u ∈ @Finset.filter V (fun u => G.Adj u v ∧ ¬ H.Adj u v)
            (Classical.decPred _) Finset.univ,
            (1 : ℝ) / (G.degree v : ℝ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hsub : (Finset.univ.filter fun u => G.Adj u v ∧ u ∉ U) ⊆
          @Finset.filter V (fun u => G.Adj u v ∧ ¬ H.Adj u v)
            (Classical.decPred _) Finset.univ := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨hu.1, fun hadj => hu.2 ?_⟩
        exact mem_subgraphVertsFinset.mpr (H.edge_vert hadj)
      refine le_trans (Finset.sum_le_sum fun u _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hnoiso v))
        (Nat.cast_le.mpr (G.degree_le_maxDegree v))
    refine le_trans ?_ hterm
    have hcount :
        ∑ v ∈ U, ∑ _u ∈ (Finset.univ.filter fun u => G.Adj u v ∧ u ∉ U),
          (1 : ℝ) / (G.maxDegree : ℝ) =
        ((G.interedges U Uᶜ).card : ℝ) / (G.maxDegree : ℝ) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum]
      rw [mul_one_div]
      congr 1
      norm_cast
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨v, u⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact G.mk_mem_interedges_iff.mpr ⟨hp.1, Finset.mem_compl.mpr hp.2.2, hp.2.1.symm⟩
      · rintro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (by cases h.1; exact heq_of_eq h.2)
      · rintro ⟨v, u⟩ he
        obtain ⟨hv, hu, hadj⟩ := G.mem_interedges_iff.mp he
        exact ⟨⟨v, u⟩, by simp [hv, Finset.mem_compl.mp hu, hadj.symm], rfl⟩
    rw [hcount]
  -- Choose the smaller side `A ∈ {U, Uᶜ}` so `1 ≤ |A|`, `2|A| ≤ |V|`, and `|V| ≤ 3|A|`.
  let A : Finset V := if 2 * U.card ≤ Fintype.card V then U else Uᶜ
  have hA1 : 1 ≤ A.card := by
    dsimp only [A]; split_ifs with h
    · omega
    · rw [Finset.card_compl]; omega
  have hA2 : 2 * A.card ≤ Fintype.card V := by
    dsimp only [A]; split_ifs with h
    · exact h
    · rw [Finset.card_compl]; omega
  have hA3 : Fintype.card V ≤ 3 * A.card := by
    dsimp only [A]; split_ifs with h
    · exact hlo
    · rw [Finset.card_compl]; omega
  have hinter_eq : (G.interedges A Aᶜ).card = (G.interedges U Uᶜ).card := by
    dsimp only [A]; split_ifs
    · rfl
    · rw [compl_compl]
      refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [SimpleGraph.mem_interedges_iff] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simpa [Prod.swap, and_comm] using h
      · rintro ⟨a, b⟩ hp
        refine ⟨⟨b, a⟩, ?_, rfl⟩
        simp only [SimpleGraph.mem_interedges_iff] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  have hhexp := edgeExpansion_le_div G hA1 hA2
  rw [hinter_eq] at hhexp
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcut : edgeExpansion G * (A.card : ℝ) ≤ ((G.interedges U Uᶜ).card : ℝ) :=
    (le_div_iff₀ hApos).mp hhexp
  have hA3R : (Fintype.card V : ℝ) / 3 ≤ (A.card : ℝ) := by
    have : (Fintype.card V : ℝ) ≤ 3 * (A.card : ℝ) := by exact_mod_cast hA3
    linarith
  have hhexp_nonneg : 0 ≤ edgeExpansion G := by
    apply le_edgeExpansion_of_forall G (by omega)
    intro T _ _; positivity
  have hcut2 : (Fintype.card V : ℝ) * edgeExpansion G / 3 ≤ ((G.interedges U Uᶜ).card : ℝ) := by
    calc (Fintype.card V : ℝ) * edgeExpansion G / 3
        = edgeExpansion G * ((Fintype.card V : ℝ) / 3) := by ring
      _ ≤ edgeExpansion G * (A.card : ℝ) := mul_le_mul_of_nonneg_left hA3R hhexp_nonneg
      _ ≤ ((G.interedges U Uᶜ).card : ℝ) := hcut
  calc (Fintype.card V : ℝ) * edgeExpansion G / (3 * (G.maxDegree : ℝ))
      = ((Fintype.card V : ℝ) * edgeExpansion G / 3) / (G.maxDegree : ℝ) := by ring
    _ ≤ ((G.interedges U Uᶜ).card : ℝ) / (G.maxDegree : ℝ) :=
        div_le_div_of_nonneg_right hcut2 hmaxposR.le
    _ ≤ Δ₀.delta H := hΔ_ge

/-- Boundary witness for Theorem 3.8(ii): for `K_2` (a single edge on 2 vertices), `κ(K_2) = 0`
while `|V(K_2)| · h(K_2) / (3 · maxDeg(K_2)) = 2 / 3 > 0`, showing that `|V(G)| ≥ 3` is necessary.
-/
theorem kappa_top_fin_two_eq_zero :
    kappa (⊤ : SimpleGraph (Fin 2)) = 0 ∧ edgeExpansion (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hseq : IsUnionSeq (⊤ : SimpleGraph (Fin 2)) [⊤] := by
    rw [isUnionSeq_iff, isWeakUnionSeq_iff]
    refine ⟨List.nodup_singleton _, rfl, fun i => ?_⟩
    left
    refine ⟨(0 : Fin 2), (1 : Fin 2), by decide, ?_⟩
    have htop_eq : (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph) =
        singleEdgeSubgraph (⊤ : SimpleGraph (Fin 2))
          (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) := by
      refine Subgraph.ext (Set.ext fun v => ?_) (funext fun u => funext fun v => propext ?_)
      · simp only [Subgraph.verts_top, Set.mem_univ, singleEdgeSubgraph_verts,
          Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
        fin_cases v <;> simp
      · simp only [Subgraph.top_adj, top_adj, singleEdgeSubgraph_adj]
        fin_cases u <;> fin_cases v <;> decide
    simp [htop_eq]
  have hne : ({S : List (⊤ : SimpleGraph (Fin 2)).Subgraph | IsUnionSeq ⊤ S}).Nonempty :=
    ⟨[⊤], hseq⟩
  constructor
  · apply le_antisymm
    · apply kappa_le_of_forall
      intro Δ
      refine (kappaDelta_le_seqCost Δ hseq).trans ?_
      rw [seqCost_def]
      simp
    · exact kappa_nonneg _ hne
  · apply le_antisymm
    · have h := edgeExpansion_le_div (⊤ : SimpleGraph (Fin 2)) (S := {(0 : Fin 2)})
        (by decide) (by decide)
      have hcard :
          ((⊤ : SimpleGraph (Fin 2)).interedges {(0 : Fin 2)} {(0 : Fin 2)}ᶜ).card = 1 := by
        decide
      simpa [hcard] using h
    · apply le_edgeExpansion_of_forall _ (by decide)
      intro S hS1 hS2
      have hS1' : S.card = 1 := by
        have : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
        omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS1'
      fin_cases a
      · have : ((⊤ : SimpleGraph (Fin 2)).interedges {(0 : Fin 2)} {(0 : Fin 2)}ᶜ).card = 1 := by
          decide
        simp [this]
      · have : ((⊤ : SimpleGraph (Fin 2)).interedges {(1 : Fin 2)} {(1 : Fin 2)}ᶜ).card = 1 := by
          decide
        simp [this]

/-- **Corollary 3.9**: for any bounded-degree expander `G` (`|V| ≥ 3`, max degree `≤ d`, edge
expansion `≥ c > 0`), `κ(G) = Θ(|V(G)|)`, explicitly
`(c / (3 d)) · |V(G)| ≤ κ(G) ≤ |V(G)|`. -/
theorem kappa_theta_card_of_expander (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hnoiso : ∀ v : V, 0 < G.degree v)
    {d : ℕ} (hd : G.maxDegree ≤ d) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ edgeExpansion G) :
    (c / (3 * (d : ℝ))) * (Fintype.card V : ℝ) ≤ kappa G ∧
      kappa G ≤ (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  have hmaxpos : 0 < G.maxDegree := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (hnoiso v0) (G.degree_le_maxDegree v0)
  refine ⟨?_, kappa_le_card G hne⟩
  refine le_trans ?_ (kappa_ge_edgeExpansion_div G hcard hnoiso)
  have h1 : (Fintype.card V : ℝ) * c ≤ (Fintype.card V : ℝ) * edgeExpansion G :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have h2 : 3 * (G.maxDegree : ℝ) ≤ 3 * (d : ℝ) := by
    have : (G.maxDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  calc (c / (3 * (d : ℝ))) * (Fintype.card V : ℝ)
      = ((Fintype.card V : ℝ) * c) / (3 * (d : ℝ)) := by ring
    _ ≤ ((Fintype.card V : ℝ) * edgeExpansion G) / (3 * (d : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ ((Fintype.card V : ℝ) * edgeExpansion G) / (3 * (G.maxDegree : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (le_trans hc0 hc))
          (by positivity) h2

end EdgeExpansion

/-! ### Theorem 3.8(iii): Minor Monotonicity $\kappa(G) \le \kappa(H)$ -/

section MinorMonotonicity

/-- In any finite acyclic graph (forest) on a nonempty type `α`, the number of edges is at most
`|α| - 1`. -/
private theorem card_edgeFinset_le_of_isAcyclic {α : Type*} [Fintype α]
    {F : SimpleGraph α} [DecidableRel F.Adj] (hF : F.IsAcyclic) [Nonempty α] :
    F.edgeFinset.card + 1 ≤ Fintype.card α := by
  classical
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk (fun C => Quot.exists_rep C)
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have hcomp : ∀ C : F.ConnectedComponent,
      (F.induce C.supp).IsTree := fun C => by
    refine ⟨?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
      have : Nonempty C.supp := ⟨⟨x₀, hx₀⟩⟩
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
      have hreach : F.Reachable x y :=
        ConnectedComponent.exact (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
      obtain ⟨p⟩ := hreach
      refine ⟨p.induce C.supp fun z hz => ?_⟩
      rw [C.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.eq.mpr ⟨p.takeUntil z hz⟩).symm.trans hx
    · intro ⟨v, hv⟩ p hp
      let ι : F.induce C.supp →g F := { toFun := Subtype.val, map_rel' := fun h => h }
      exact hF (p.map ι) (hp.map Subtype.coe_injective)
  have hcomp_edges : ∀ C : F.ConnectedComponent,
      (F.induce C.supp).edgeFinset.card + 1 = Fintype.card C.supp := fun C => by
    have ht := (hcomp C).card_edgeFinset
    omega
  have hsum_v : ∑ C : F.ConnectedComponent, Fintype.card C.supp = Fintype.card α := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun x => ⟨F.connectedComponentMk x, ⟨x, rfl⟩⟩
        left_inv := by rintro ⟨C, ⟨x, hx⟩⟩; subst hx; rfl
        right_inv := fun _ => rfl }
  have hsum_e : ∑ C : F.ConnectedComponent, (F.induce C.supp).edgeFinset.card =
      F.edgeFinset.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => Sym2.map Subtype.val p.2) ?_ ?_ ?_
    · rintro ⟨C, e⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset] at hp
      rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ x y => exact hp
    · rintro ⟨C₁, e₁⟩ _ ⟨C₂, e₂⟩ _ heq
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at heq
          rw [Sym2.eq_iff] at heq
          have hC : C₁ = C₂ := by
            rcases heq with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact ((C₁.mem_supp_iff x₁.1).mp x₁.2).symm.trans
                (hx ▸ (C₂.mem_supp_iff x₂.1).mp x₂.2)
            · exact ((C₁.mem_supp_iff x₁.1).mp x₁.2).symm.trans
                (hx ▸ (C₂.mem_supp_iff y₂.1).mp y₂.2)
          subst hC
          refine Sigma.ext rfl (heq_of_eq ?_)
          rw [Sym2.eq_iff]
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
          · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : F.Adj x y := he
        let C := F.connectedComponentMk x
        have hx : x ∈ C.supp := rfl
        have hy : y ∈ C.supp := (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm
        refine ⟨⟨C, s(⟨x, hx⟩, ⟨y, hy⟩)⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
        exact hadj
  have hcc_pos : 1 ≤ Fintype.card F.ConnectedComponent := by
    obtain ⟨x₀⟩ := ‹Nonempty α›
    exact Fintype.card_pos_iff.mpr ⟨F.connectedComponentMk x₀⟩
  have hsum : ∑ C : F.ConnectedComponent, ((F.induce C.supp).edgeFinset.card + 1) =
      ∑ C : F.ConnectedComponent, Fintype.card C.supp :=
    Finset.sum_congr rfl fun C _ => hcomp_edges C
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hsum_e, hsum_v] at hsum
  omega

/-- Filtering out `⊥` from a list of subgraphs whose non-`⊥` entries are single edges, unions of
earlier non-`⊥` entries, or copies of earlier entries produces valid union-sequence steps. -/
private theorem filter_ne_bot_step {V : Type*} (G : SimpleGraph V) (l : List G.Subgraph)
    [DecidablePred fun J : G.Subgraph => J ≠ ⊥]
    (hl : ∀ k : Fin l.length, l[k] ≠ ⊥ →
      (∃ (u v : V) (h : G.Adj u v), l[k] = singleEdgeSubgraph G h) ∨
      (∃ j₁ j₂ : Fin l.length, j₁ < k ∧ j₂ < k ∧
        l[j₁] ≠ ⊥ ∧ l[j₂] ≠ ⊥ ∧ l[k] = l[j₁] ⊔ l[j₂]) ∨
      (∃ j : Fin l.length, j < k ∧ l[k] = l[j]))
    (a : Fin (l.filter (fun J => decide (J ≠ ⊥))).length) :
    (∃ (u v : V) (h : G.Adj u v), (l.filter (fun J => decide (J ≠ ⊥)))[a] =
      singleEdgeSubgraph G h) ∨
    (∃ b₁ b₂ : Fin (l.filter (fun J => decide (J ≠ ⊥))).length,
      b₁ < a ∧ b₂ < a ∧
      (l.filter (fun J => decide (J ≠ ⊥)))[a] =
        (l.filter (fun J => decide (J ≠ ⊥)))[b₁] ⊔
          (l.filter (fun J => decide (J ≠ ⊥)))[b₂]) := by
  have hl' : ∀ (m : ℕ) (k : Fin l.length), k.val = m → l[k] ≠ ⊥ →
      (∃ (u v : V) (h : G.Adj u v), l[k] = singleEdgeSubgraph G h) ∨
      (∃ j₁ j₂ : Fin l.length, j₁ < k ∧ j₂ < k ∧
        l[j₁] ≠ ⊥ ∧ l[j₂] ≠ ⊥ ∧ l[k] = l[j₁] ⊔ l[j₂]) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hkv hk
      rcases hl k hk with h1 | h2 | ⟨j, hjk, heq⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · have hjl : l[j] ≠ ⊥ := heq ▸ hk
        rcases ih j.val (hkv ▸ hjk) j rfl hjl with
            ⟨u, v, huv, h1'⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsup⟩
        · exact Or.inl ⟨u, v, huv, heq.trans h1'⟩
        · exact Or.inr ⟨j₁, j₂, hj₁.trans hjk, hj₂.trans hjk, h1, h2, heq.trans hsup⟩
  have hidx : ∀ (p : G.Subgraph → Bool) (xs : List G.Subgraph),
      ∃ f : Fin (xs.filter p).length → Fin xs.length,
        StrictMono f ∧ (∀ a, xs[f a] = (xs.filter p)[a]) ∧
        (∀ k : Fin xs.length, p xs[k] = true → ∃ a, f a = k) := by
    intro p xs
    have htr : ∀ {ys L1 L2 : List G.Subgraph}, L1 = L2 →
        (∃ f : Fin L2.length → Fin ys.length,
          StrictMono f ∧ (∀ a, ys[f a] = L2[a]) ∧
          (∀ k : Fin ys.length, p ys[k] = true → ∃ a, f a = k)) →
        ∃ f : Fin L1.length → Fin ys.length,
          StrictMono f ∧ (∀ a, ys[f a] = L1[a]) ∧
          (∀ k : Fin ys.length, p ys[k] = true → ∃ a, f a = k) := by
      rintro _ _ _ rfl h; exact h
    induction xs with
    | nil =>
      refine ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun k => k.elim0⟩
    | cons x tl ih =>
      obtain ⟨f, hmono, hget, hsurj⟩ := ih
      by_cases hp : p x = true
      · refine htr (List.filter_cons_of_pos hp) ?_
        let f' : Fin (x :: tl.filter p).length → Fin (x :: tl).length :=
          Fin.cases 0 (fun a => (f a).succ)
        refine ⟨f', ?_, ?_, ?_⟩
        · intro a b hab
          rcases a with ⟨_ | a', ha'⟩ <;> rcases b with ⟨_ | b', hb'⟩
          · exact (lt_irrefl _ hab).elim
          · exact Fin.succ_pos _
          · exact (Nat.not_lt_zero _ hab).elim
          · exact Fin.succ_lt_succ_iff.mpr (hmono (Nat.lt_of_succ_lt_succ hab))
        · intro a
          rcases a with ⟨_ | a', ha'⟩
          · rfl
          · exact hget ⟨a', Nat.lt_of_succ_lt_succ ha'⟩
        · intro k hk
          rcases k with ⟨_ | k', hk'⟩
          · exact ⟨0, rfl⟩
          · obtain ⟨a, ha⟩ := hsurj ⟨k', Nat.lt_of_succ_lt_succ hk'⟩ hk
            exact ⟨a.succ, congrArg Fin.succ ha⟩
      · have hp' : p x = false := Bool.eq_false_iff.mpr hp
        refine htr (List.filter_cons_of_neg (by simp [hp'])) ?_
        refine ⟨fun a => (f a).succ, fun a b hab => Fin.succ_lt_succ_iff.mpr (hmono hab),
          fun a => hget a, fun k hk => ?_⟩
        rcases k with ⟨_ | k', hk'⟩
        · exact (hp hk).elim
        · obtain ⟨a, ha⟩ := hsurj ⟨k', Nat.lt_of_succ_lt_succ hk'⟩ hk
          exact ⟨a, congrArg Fin.succ ha⟩
  obtain ⟨f, hmono, hget, hsurj⟩ := hidx (fun J => decide (J ≠ ⊥)) l
  have ha_ne : l[f a] ≠ ⊥ := by
    rw [hget a]
    have hmem := List.getElem_mem a.isLt
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  rcases hl' (f a).val (f a) rfl ha_ne with ⟨u, v, huv, hedge⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsup⟩
  · exact Or.inl ⟨u, v, huv, (hget a).symm.trans hedge⟩
  · obtain ⟨b₁, hb₁⟩ := hsurj j₁ (decide_eq_true h1)
    obtain ⟨b₂, hb₂⟩ := hsurj j₂ (decide_eq_true h2)
    have hb₁lt : b₁ < a := hmono.lt_iff_lt.mp (hb₁.symm ▸ hj₁)
    have hb₂lt : b₂ < a := hmono.lt_iff_lt.mp (hb₂.symm ▸ hj₂)
    have h1eq : l[f b₁] = l[j₁] := by cases hb₁; rfl
    have h2eq : l[f b₂] = l[j₂] := by cases hb₂; rfl
    exact Or.inr ⟨b₁, b₂, hb₁lt, hb₂lt, by rw [← hget a, ← hget b₁, ← hget b₂, h1eq, h2eq, hsup]⟩

/-- **Theorem 3.8(iii) (Minor monotonicity of $\kappa$)**: if `G` is a minor of `H` (both finite
graphs without isolated vertices), then `κ(G) ≤ κ(H)`. -/
theorem kappa_le_of_isMinor {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ v : V, 0 < G.degree v) (hH : ∀ w : W, 0 < H.degree w)
    (hminor : SimpleGraph.IsMinor G H) :
    kappa G ≤ kappa H := by
  classical
  have hneG : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hG; ⟨S, hS⟩
  have hneH : ({S : List H.Subgraph | IsUnionSeq H S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq H hH; ⟨S, hS⟩
  obtain ⟨B, hB⟩ := hminor
  -- Pick a spanning tree `T u` on each branch set `B u`.
  have htree_ex : ∀ u : V, ∃ T : SimpleGraph (B u), T ≤ H.induce (B u) ∧ T.IsTree :=
    fun u => (hB.connected u).exists_isTree_le
  let T : (u : V) → SimpleGraph (B u) := fun u => (htree_ex u).choose
  have hT_le : ∀ u : V, T u ≤ H.induce (B u) := fun u => (htree_ex u).choose_spec.1
  have hT_tree : ∀ u : V, (T u).IsTree := fun u => (htree_ex u).choose_spec.2
  -- For each edge `e ∈ G.edgeSet`, pick a witness edge `wit e ∈ H.edgeSet` between the
  -- corresponding branch sets.
  have hwit_ex : ∀ e : Sym2 V, e ∈ G.edgeSet →
      ∃ x y : W, ∃ u v : V, s(u, v) = e ∧ x ∈ B u ∧ y ∈ B v ∧ H.Adj x y := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj he
      exact ⟨x, y, u, v, rfl, hx, hy, hxy⟩
  let witEdge : (e : Sym2 V) → e ∈ G.edgeSet → Sym2 W := fun e he =>
    s((hwit_ex e he).choose, (hwit_ex e he).choose_spec.choose)
  have hwit_spec : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      ∃ u v : V, s(u, v) = e ∧
        (hwit_ex e he).choose ∈ B u ∧ (hwit_ex e he).choose_spec.choose ∈ B v ∧
        H.Adj (hwit_ex e he).choose (hwit_ex e he).choose_spec.choose :=
    fun e he => (hwit_ex e he).choose_spec.choose_spec
  -- Since branch sets are pairwise disjoint, every `w ∈ ⋃ u, B u` belongs to a unique `u`.
  have huniq : ∀ {u₁ u₂ : V} {w : W}, w ∈ B u₁ → w ∈ B u₂ → u₁ = u₂ := by
    intro u₁ u₂ w h1 h2
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) h1 h2
  -- Distinct edges of `G` get distinct witness edges in `H`, and witness edges never lie inside
  -- a single branch set `B u`.
  have hwit_inj : ∀ {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      witEdge e₁ he₁ = witEdge e₂ he₂ → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ hEq
    obtain ⟨u₁, v₁, hu₁v₁, hx₁, hy₁, _⟩ := hwit_spec e₁ he₁
    obtain ⟨u₂, v₂, hu₂v₂, hx₂, hy₂, _⟩ := hwit_spec e₂ he₂
    simp only [witEdge, Sym2.eq_iff] at hEq
    rw [← hu₁v₁, ← hu₂v₂]
    rcases hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [huniq hx₁ (hx ▸ hx₂), huniq hy₁ (hy ▸ hy₂)]
    · rw [huniq hx₁ (hx ▸ hy₂), huniq hy₁ (hy ▸ hx₂), Sym2.eq_swap]
  have hwit_ne_tree : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet) (u : V) (f : Sym2 (B u)),
      witEdge e he ≠ Sym2.map Subtype.val f := by
    intro e he u f hEq
    obtain ⟨u₁, v₁, hu₁v₁, hx₁, hy₁, _⟩ := hwit_spec e he
    induction f using Sym2.ind with
    | _ a b =>
      change s((hwit_ex e he).choose, (hwit_ex e he).choose_spec.choose) = s(a.1, b.1) at hEq
      rw [Sym2.eq_iff] at hEq
      have huv_ne : u₁ ≠ v₁ := by
        have : G.Adj u₁ v₁ := by rw [← SimpleGraph.mem_edgeSet, hu₁v₁]; exact he
        exact this.ne
      rcases hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact huv_ne ((huniq hx₁ (hx ▸ a.2)).trans (huniq hy₁ (hy ▸ b.2)).symm)
      · exact huv_ne ((huniq hx₁ (hx ▸ b.2)).trans (huniq hy₁ (hy ▸ a.2)).symm)
  -- For any threshold weighting `Δ` on `G`, construct `Δ'` on `H`.
  apply kappa_le_of_forall
  intro Δ
  let α' : W → ℝ := fun w =>
    if h : ∃ u : V, w ∈ B u then Δ.α h.choose else 0
  have hα'_mem : ∀ {u : V} {w : W}, w ∈ B u → α' w = Δ.α u := by
    intro u w hw
    have hex : ∃ u' : V, w ∈ B u' := ⟨u, hw⟩
    simp only [α', hex, ↓reduceDIte]
    congr 1
    exact huniq hex.choose_spec hw
  have hα'_not : ∀ {w : W}, (∀ u : V, w ∉ B u) → α' w = 0 := by
    intro w hw
    have hnex : ¬ ∃ u : V, w ∈ B u := fun ⟨u, hu⟩ => hw u hu
    simp [α', hnex]
  -- Tree edge set of `T u` mapped into `Sym2 W`
  let treeEdges (u : V) : Finset (Sym2 W) :=
    (T u).edgeFinset.image (Sym2.map Subtype.val)
  have htreeEdges_sub : ∀ u : V, ∀ f ∈ treeEdges u, f ∈ H.edgeSet := by
    intro u f hf
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hf
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ a b => exact hT_le u he'
  have htreeEdges_disj : Pairwise fun u₁ u₂ => Disjoint (treeEdges u₁) (treeEdges u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hf₁
    obtain ⟨e₂, _, hEq⟩ := Finset.mem_image.mp hf₂
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s(a₂.1, b₂.1) = s(a₁.1, b₁.1) at hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact hne (huniq a₁.2 (ha ▸ a₂.2))
        · exact hne (huniq a₁.2 (hb ▸ b₂.2))
  have htreeEdges_card : ∀ u : V, (treeEdges u).card = (T u).edgeFinset.card := fun u => by
    apply Finset.card_image_of_injective
    exact Sym2.map.injective Subtype.coe_injective
  let β' : Sym2 W → ℝ := fun f =>
    if h1 : ∃ u : V, f ∈ treeEdges u then Δ.α h1.choose
    else if h2 : ∃ (e : Sym2 V) (he : e ∈ G.edgeSet), witEdge e he = f then Δ.β h2.choose
    else 0
  have hβ'_tree : ∀ {u : V} {f : Sym2 W}, f ∈ treeEdges u → β' f = Δ.α u := by
    intro u f hf
    have h1 : ∃ u' : V, f ∈ treeEdges u' := ⟨u, hf⟩
    simp only [β', h1, ↓reduceDIte]
    congr 1
    by_contra hne
    exact Finset.disjoint_left.mp (htreeEdges_disj hne) h1.choose_spec hf
  have hβ'_wit : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet), β' (witEdge e he) = Δ.β e := by
    intro e he
    have hnot1 : ¬ ∃ u : V, witEdge e he ∈ treeEdges u := by
      rintro ⟨u, hu⟩
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hu
      exact hwit_ne_tree e he u f hf.symm
    have h2 : ∃ (e' : Sym2 V) (he' : e' ∈ G.edgeSet), witEdge e' he' = witEdge e he :=
      ⟨e, he, rfl⟩
    simp only [β', hnot1, h2, ↓reduceDIte]
    congr 1
    obtain ⟨he', hEq⟩ := h2.choose_spec
    exact hwit_inj he' he hEq
  have hwit_congr : ∀ {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ G.edgeSet) (h₂ : e₂ ∈ G.edgeSet),
      e₁ = e₂ → witEdge e₁ h₁ = witEdge e₂ h₂ := by
    rintro _ _ _ _ rfl; rfl
  -- Define projection `proj K : G.Subgraph` for any `K : H.Subgraph`:
  -- vertices = `{u | (K.verts ∩ B u).Nonempty}`, edges = `{e ∈ G.edgeSet | witEdge e _ ∈
  -- K.edgeSet}`.
  let proj (K : H.Subgraph) : G.Subgraph :=
    { verts := {u : V | (K.verts ∩ B u).Nonempty}
      Adj := fun u v => ∃ h : G.Adj u v, witEdge s(u, v) h ∈ K.edgeSet
      adj_sub := fun h => h.1
      edge_vert := by
        rintro u v ⟨huv, hmem⟩
        obtain ⟨u', v', huv', hx, hy, _⟩ := hwit_spec s(u, v) huv
        have hkx : (hwit_ex s(u, v) huv).choose ∈ K.verts :=
          K.edge_vert (Subgraph.mem_edgeSet.mp hmem)
        have hky : (hwit_ex s(u, v) huv).choose_spec.choose ∈ K.verts :=
          K.edge_vert (Subgraph.mem_edgeSet.mp hmem).symm
        rw [Sym2.eq_iff] at huv'
        rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, hkx, hx⟩
        · exact ⟨_, hky, hy⟩
      symm := ⟨fun u v ⟨huv, hmem⟩ => by
        refine ⟨huv.symm, ?_⟩
        rwa [hwit_congr huv.symm huv Sym2.eq_swap]⟩ }
  -- Key inequality: `Δ'(K) ≥ Δ(proj K)` for every `K : H.Subgraph`, with equality for `K = ⊤`!
  have hproj_delta : ∀ K : H.Subgraph,
      Δ.delta (proj K) ≤ alphaSum α' K - betaSum β' K := by
    intro K
    -- Partition `subgraphVertsFinset K` into `B u` pieces and outside.
    have hα_ge : ∑ u ∈ subgraphVertsFinset (proj K),
        ((subgraphVertsFinset K ∩ (B u).toFinset).card : ℝ) * Δ.α u ≤ alphaSum α' K := by
      rw [alphaSum_def]
      have hbi : (subgraphVertsFinset (proj K)).biUnion
          (fun u => subgraphVertsFinset K ∩ (B u).toFinset) ⊆ subgraphVertsFinset K := by
        intro w hw
        obtain ⟨u, _, hw'⟩ := Finset.mem_biUnion.mp hw
        exact (Finset.mem_inter.mp hw').1
      have hpw : ((subgraphVertsFinset (proj K)) : Set V).PairwiseDisjoint
          (fun u => subgraphVertsFinset K ∩ (B u).toFinset) := by
        intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hne (huniq (Set.mem_toFinset.mp (Finset.mem_inter.mp hw₁).2)
          (Set.mem_toFinset.mp (Finset.mem_inter.mp hw₂).2))
      calc ∑ u ∈ subgraphVertsFinset (proj K),
              ((subgraphVertsFinset K ∩ (B u).toFinset).card : ℝ) * Δ.α u
          = ∑ u ∈ subgraphVertsFinset (proj K),
              ∑ w ∈ subgraphVertsFinset K ∩ (B u).toFinset, α' w := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun w hw => ?_
            exact (hα'_mem (Set.mem_toFinset.mp (Finset.mem_inter.mp hw).2)).symm
        _ = ∑ w ∈ (subgraphVertsFinset (proj K)).biUnion
              (fun u => subgraphVertsFinset K ∩ (B u).toFinset), α' w :=
            (Finset.sum_biUnion hpw).symm
        _ ≤ ∑ w ∈ subgraphVertsFinset K, α' w := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hbi fun w _ _ => ?_
            dsimp only [α']; split_ifs with h
            · exact Δ.α_nonneg _
            · exact le_rfl
    -- Split `betaSum β' K` into tree edges inside `B u` and witness edges of `proj K`.
    have hβ_eq : betaSum β' K =
        (∑ u ∈ subgraphVertsFinset (proj K),
          ((subgraphEdgesFinset K ∩ treeEdges u).card : ℝ) * Δ.α u) +
        betaSum Δ.β (proj K) := by
      rw [betaSum_def, betaSum_def]
      let treePart := (subgraphVertsFinset (proj K)).biUnion
        (fun u => subgraphEdgesFinset K ∩ treeEdges u)
      let witPart := (subgraphEdgesFinset (proj K)).attach.image
        (fun e => witEdge e.1 (Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp e.2)))
      have hdisj_tw : Disjoint treePart witPart := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        obtain ⟨u, _, hfu⟩ := Finset.mem_biUnion.mp hf1
        obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hf2
        obtain ⟨f', _, hf'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hfu).2
        exact hwit_ne_tree e (Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp he)) u f'
          hf'.symm
      have hsub_tw : treePart ∪ witPart ⊆ subgraphEdgesFinset K := by
        refine Finset.union_subset ?_ ?_
        · intro f hf
          obtain ⟨u, _, hfu⟩ := Finset.mem_biUnion.mp hf
          exact (Finset.mem_inter.mp hfu).1
        · intro f hf
          obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hf
          rw [mem_subgraphEdgesFinset] at he ⊢
          induction e using Sym2.ind with
          | _ u v => exact he.2
      have hzero_out : ∀ f ∈ subgraphEdgesFinset K, f ∉ treePart ∪ witPart → β' f = 0 := by
        intro f hf hnot
        rw [Finset.mem_union] at hnot
        push Not at hnot
        have hnot1 : ¬ ∃ u : V, f ∈ treeEdges u := by
          rintro ⟨u, hfu⟩
          apply hnot.1
          refine Finset.mem_biUnion.mpr ⟨u, ?_, Finset.mem_inter.mpr ⟨hf, hfu⟩⟩
          rw [mem_subgraphVertsFinset]
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hfu
          induction e' using Sym2.ind with
          | _ a b =>
            have hka : a.1 ∈ K.verts :=
              K.edge_vert (Subgraph.mem_edgeSet.mp (mem_subgraphEdgesFinset.mp hf))
            exact ⟨a.1, hka, a.2⟩
        have hnot2 : ¬ ∃ (e : Sym2 V) (he : e ∈ G.edgeSet), witEdge e he = f := by
          rintro ⟨e, he, rfl⟩
          apply hnot.2
          have heK : e ∈ (proj K).edgeSet := by
            induction e using Sym2.ind with
            | _ u v => exact ⟨he, mem_subgraphEdgesFinset.mp hf⟩
          exact Finset.mem_image.mpr ⟨⟨e, mem_subgraphEdgesFinset.mpr heK⟩, Finset.mem_attach _ _,
            rfl⟩
        simp [β', hnot1, hnot2]
      rw [← Finset.sum_subset hsub_tw hzero_out, Finset.sum_union hdisj_tw]
      congr 1
      · have hpw : ((subgraphVertsFinset (proj K)) : Set V).PairwiseDisjoint
            (fun u => subgraphEdgesFinset K ∩ treeEdges u) := fun u₁ _ u₂ _ hne =>
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (htreeEdges_disj hne)
        rw [Finset.sum_biUnion hpw]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun f hf => ?_
        exact hβ'_tree (Finset.mem_inter.mp hf).2
      · rw [Finset.sum_image]
        · rw [← Finset.sum_attach (subgraphEdgesFinset (proj K)) Δ.β]
          refine Finset.sum_congr rfl fun ⟨e, he⟩ _ =>
            hβ'_wit e (Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp he))
        · rintro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ hEq
          exact Subtype.ext (hwit_inj
            (Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp he₁))
            (Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp he₂)) hEq)
    -- Forest bound for each `u ∈ V(proj K)`: `|E(K) ∩ E(T u)| + 1 ≤ |V(K) ∩ B u|`!
    have hforest : ∀ u ∈ subgraphVertsFinset (proj K),
        (subgraphEdgesFinset K ∩ treeEdges u).card + 1 ≤
          (subgraphVertsFinset K ∩ (B u).toFinset).card := by
      intro u hu
      rw [mem_subgraphVertsFinset] at hu
      let S_u := subgraphVertsFinset K ∩ (B u).toFinset
      have hSu_ne : Nonempty S_u := by
        obtain ⟨w, hwk, hwb⟩ := hu
        exact ⟨⟨w, Finset.mem_inter.mpr ⟨mem_subgraphVertsFinset.mpr hwk,
          Set.mem_toFinset.mpr hwb⟩⟩⟩
      let F : SimpleGraph S_u :=
        { Adj := fun a b =>
            K.Adj a.1 b.1 ∧
            (T u).Adj ⟨a.1, Set.mem_toFinset.mp (Finset.mem_inter.mp a.2).2⟩
              ⟨b.1, Set.mem_toFinset.mp (Finset.mem_inter.mp b.2).2⟩
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun _ ⟨h1, _⟩ => K.loopless.irrefl _ h1⟩ }
      have hF_acyc : F.IsAcyclic := by
        intro v p hp
        let ι : F →g T u :=
          { toFun := fun a => ⟨a.1, Set.mem_toFinset.mp (Finset.mem_inter.mp a.2).2⟩
            map_rel' := fun h => h.2 }
        have hinj : Function.Injective ι := fun a b h =>
          Subtype.ext (congrArg (fun z : B u => z.1) h)
        exact (hT_tree u).isAcyclic (p.map ι) (hp.map hinj)
      have hbound := card_edgeFinset_le_of_isAcyclic hF_acyc
      rw [Fintype.card_coe] at hbound
      change F.edgeFinset.card + 1 ≤ (subgraphVertsFinset K ∩ (B u).toFinset).card at hbound
      have hcard_le : (subgraphEdgesFinset K ∩ treeEdges u).card ≤ F.edgeFinset.card := by
        let φ : Sym2 W → Sym2 S_u := fun f =>
          if h : f ∈ subgraphEdgesFinset K ∩ treeEdges u then
            have hK : K.Adj (Quot.out f).1 (Quot.out f).2 := by
              have hmem := (Finset.mem_inter.mp h).1
              rw [mem_subgraphEdgesFinset, ← Quot.out_eq f] at hmem
              exact hmem
            have hT : f ∈ treeEdges u := (Finset.mem_inter.mp h).2
            have haB : (Quot.out f).1 ∈ B u := by
              obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hT
              induction e' using Sym2.ind with
              | _ x y =>
                rw [← Quot.out_eq f] at he'
                change s(x.1, y.1) = s((Quot.out f).1, (Quot.out f).2) at he'
                rw [Sym2.eq_iff] at he'
                rcases he' with ⟨hx, _⟩ | ⟨_, hy⟩
                · exact hx ▸ x.2
                · exact hy ▸ y.2
            have hbB : (Quot.out f).2 ∈ B u := by
              obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hT
              induction e' using Sym2.ind with
              | _ x y =>
                rw [← Quot.out_eq f] at he'
                change s(x.1, y.1) = s((Quot.out f).1, (Quot.out f).2) at he'
                rw [Sym2.eq_iff] at he'
                rcases he' with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy ▸ y.2
                · exact hx ▸ x.2
            s(⟨(Quot.out f).1, Finset.mem_inter.mpr ⟨mem_subgraphVertsFinset.mpr (K.edge_vert hK),
                Set.mem_toFinset.mpr haB⟩⟩,
              ⟨(Quot.out f).2,
                Finset.mem_inter.mpr ⟨mem_subgraphVertsFinset.mpr (K.edge_vert hK.symm),
                Set.mem_toFinset.mpr hbB⟩⟩)
          else s(Classical.arbitrary S_u, Classical.arbitrary S_u)
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro f hf
          rw [Finset.mem_coe] at hf ⊢
          rw [SimpleGraph.mem_edgeFinset]
          simp only [φ, hf, ↓reduceDIte]
          have hK : K.Adj (Quot.out f).1 (Quot.out f).2 := by
            have hmem := (Finset.mem_inter.mp hf).1
            rw [mem_subgraphEdgesFinset, ← Quot.out_eq f] at hmem
            exact hmem
          have hT : f ∈ treeEdges u := (Finset.mem_inter.mp hf).2
          obtain ⟨e', he', he'eq⟩ := Finset.mem_image.mp hT
          rw [SimpleGraph.mem_edgeFinset] at he'
          refine ⟨hK, ?_⟩
          induction e' using Sym2.ind with
          | _ x y =>
            rw [← Quot.out_eq f] at he'eq
            change s(x.1, y.1) = s((Quot.out f).1, (Quot.out f).2) at he'eq
            rw [Sym2.eq_iff] at he'eq
            rcases he'eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have htr : ∀ a b : B u, a.1 = x.1 → b.1 = y.1 → (T u).Adj a b := fun a b ha hb => by
                rw [Subtype.ext ha, Subtype.ext hb]; exact he'
              exact htr _ _ hx.symm hy.symm
            · have htr : ∀ a b : B u, a.1 = y.1 → b.1 = x.1 → (T u).Adj a b := fun a b ha hb => by
                rw [Subtype.ext ha, Subtype.ext hb]; exact he'.symm
              exact htr _ _ hy.symm hx.symm
        · intro f₁ hf₁ f₂ hf₂ hEq
          rw [Finset.mem_coe] at hf₁ hf₂
          simp only [φ, hf₁, hf₂, ↓reduceDIte, Sym2.eq_iff, Subtype.mk.injEq] at hEq
          rw [← Quot.out_eq f₁, ← Quot.out_eq f₂]
          change s((Quot.out f₁).1, (Quot.out f₁).2) = s((Quot.out f₂).1, (Quot.out f₂).2)
          rw [Sym2.eq_iff]
          exact hEq
      omega
    -- Combine vertex and edge bounds!
    rw [ThresholdWeighting.delta_def, hβ_eq]
    have hdiff : alphaSum Δ.α (proj K) ≤
        ∑ u ∈ subgraphVertsFinset (proj K),
          (((subgraphVertsFinset K ∩ (B u).toFinset).card : ℝ) -
            ((subgraphEdgesFinset K ∩ treeEdges u).card : ℝ)) * Δ.α u := by
      rw [alphaSum_def]
      refine Finset.sum_le_sum fun u hu => ?_
      have hf : (1 : ℝ) ≤ ((subgraphVertsFinset K ∩ (B u).toFinset).card : ℝ) -
          ((subgraphEdgesFinset K ∩ treeEdges u).card : ℝ) := by
        have := hforest u hu
        have hR : ((subgraphEdgesFinset K ∩ treeEdges u).card : ℝ) + 1 ≤
            ((subgraphVertsFinset K ∩ (B u).toFinset).card : ℝ) := by exact_mod_cast this
        linarith
      nlinarith [Δ.α_nonneg u]
    have hsum_sub :
        ∑ u ∈ subgraphVertsFinset (proj K),
          (((subgraphVertsFinset K ∩ (B u).toFinset).card : ℝ) -
            ((subgraphEdgesFinset K ∩ treeEdges u).card : ℝ)) * Δ.α u =
        (∑ u ∈ subgraphVertsFinset (proj K),
          ((subgraphVertsFinset K ∩ (B u).toFinset).card : ℝ) * Δ.α u) -
        (∑ u ∈ subgraphVertsFinset (proj K),
          ((subgraphEdgesFinset K ∩ treeEdges u).card : ℝ) * Δ.α u) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  -- For `K = ⊤`, `alphaSum α' ⊤ - betaSum β' ⊤ = Δ.delta ⊤ = 0`!
  have htop_eq : alphaSum α' (⊤ : H.Subgraph) - betaSum β' (⊤ : H.Subgraph) = 0 := by
    have hproj_top : proj (⊤ : H.Subgraph) = ⊤ := by
      refine Subgraph.ext (Set.ext fun u => ?_) (funext fun u => funext fun v => propext ?_)
      · simp only [proj, Subgraph.verts_top, Set.univ_inter, Set.mem_ofPred_eq, Set.mem_univ,
          iff_true]
        exact hB.nonempty u
      · simp only [proj, Subgraph.edgeSet_top, Subgraph.top_adj]
        constructor
        · exact fun h => h.1
        · intro huv
          refine ⟨huv, ?_⟩
          obtain ⟨_, _, _, _, _, hxy⟩ := hwit_spec s(u, v) huv
          exact hxy
    have hα_top : alphaSum α' (⊤ : H.Subgraph) =
        ∑ u : V, (Fintype.card (B u) : ℝ) * Δ.α u := by
      rw [alphaSum_def]
      have htv : subgraphVertsFinset (⊤ : H.Subgraph) = Finset.univ := by ext w; simp
      rw [htv]
      let U := Finset.univ.biUnion fun u : V => (B u).toFinset
      have hpw : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint fun u => (B u).toFinset := by
        intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hne (huniq (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h2))
      rw [← Finset.sum_subset (Finset.subset_univ U) fun w _ hw => ?_, Finset.sum_biUnion hpw]
      · refine Finset.sum_congr rfl fun u _ => ?_
        have hcard : ((B u).toFinset.card : ℝ) = (Fintype.card (B u) : ℝ) := by
          norm_cast; exact Set.toFinset_card (B u)
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun w hw => hα'_mem (Set.mem_toFinset.mp hw)
      · apply hα'_not
        intro u hu
        exact hw (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Set.mem_toFinset.mpr hu⟩)
    have hβ_top : betaSum β' (⊤ : H.Subgraph) =
        (∑ u : V, ((Fintype.card (B u) : ℝ) - 1) * Δ.α u) + betaSum Δ.β (⊤ : G.Subgraph) := by
      rw [betaSum_def, betaSum_def]
      let treePart := Finset.univ.biUnion treeEdges
      let witPart := (subgraphEdgesFinset (⊤ : G.Subgraph)).attach.image
        (fun e => witEdge e.1 (by simpa using mem_subgraphEdgesFinset.mp e.2))
      have hdisj : Disjoint treePart witPart := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        obtain ⟨u, _, hfu⟩ := Finset.mem_biUnion.mp hf1
        obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hf2
        obtain ⟨f', _, hf'⟩ := Finset.mem_image.mp hfu
        exact hwit_ne_tree e (by simpa using mem_subgraphEdgesFinset.mp he) u f' hf'.symm
      have hsub : treePart ∪ witPart ⊆ subgraphEdgesFinset (⊤ : H.Subgraph) := by
        refine Finset.union_subset ?_ ?_
        · intro f hf
          obtain ⟨u, _, hfu⟩ := Finset.mem_biUnion.mp hf
          rw [mem_subgraphEdgesFinset, Subgraph.edgeSet_top]
          exact htreeEdges_sub u f hfu
        · intro f hf
          obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hf
          rw [mem_subgraphEdgesFinset, Subgraph.edgeSet_top]
          obtain ⟨_, _, _, _, _, hxy⟩ := hwit_spec e (by simpa using mem_subgraphEdgesFinset.mp he)
          exact hxy
      have hzero : ∀ f ∈ subgraphEdgesFinset (⊤ : H.Subgraph), f ∉ treePart ∪ witPart →
        β' f = 0 := by
        intro f _ hnot
        rw [Finset.mem_union] at hnot; push Not at hnot
        have h1 : ¬ ∃ u : V, f ∈ treeEdges u := fun ⟨u, hu⟩ =>
          hnot.1 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩)
        have h2 : ¬ ∃ (e : Sym2 V) (he : e ∈ G.edgeSet), witEdge e he = f := by
          rintro ⟨e, he, rfl⟩
          apply hnot.2
          refine Finset.mem_image.mpr ⟨⟨e, ?_⟩, Finset.mem_attach _ _, rfl⟩
          rw [mem_subgraphEdgesFinset, Subgraph.edgeSet_top]; exact he
        simp [β', h1, h2]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.sum_biUnion (fun u₁ _ u₂ _ hne => htreeEdges_disj hne)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have htc : ((treeEdges u).card : ℝ) = (Fintype.card (B u) : ℝ) - 1 := by
          rw [htreeEdges_card u]
          have ht := (hT_tree u).card_edgeFinset
          have hpos : 1 ≤ Fintype.card (B u) :=
            Fintype.card_pos_iff.mpr (Set.nonempty_coe_sort.mpr (hB.nonempty u))
          have htR : ((T u).edgeFinset.card : ℝ) + 1 = (Fintype.card (B u) : ℝ) := by
            exact_mod_cast ht
          linarith
        rw [← htc, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun f hf => hβ'_tree hf
      · rw [Finset.sum_image]
        · rw [← Finset.sum_attach (subgraphEdgesFinset (⊤ : G.Subgraph)) Δ.β]
          refine Finset.sum_congr rfl fun ⟨e, he⟩ _ =>
            hβ'_wit e (by simpa using mem_subgraphEdgesFinset.mp he)
        · rintro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ hEq
          exact Subtype.ext (hwit_inj (by simpa using mem_subgraphEdgesFinset.mp he₁)
            (by simpa using mem_subgraphEdgesFinset.mp he₂) hEq)
    rw [hα_top, hβ_top]
    have hsum : ∑ u : V, (Fintype.card (B u) : ℝ) * Δ.α u -
        ∑ u : V, ((Fintype.card (B u) : ℝ) - 1) * Δ.α u = alphaSum Δ.α (⊤ : G.Subgraph) := by
      rw [← Finset.sum_sub_distrib, alphaSum_def]
      have htv : subgraphVertsFinset (⊤ : G.Subgraph) = Finset.univ := by ext u; simp
      rw [htv]
      refine Finset.sum_congr rfl fun u _ => by ring
    have hdt := Δ.delta_top
    linarith
  -- Construct `Δ' : ThresholdWeighting H`.
  let Δ' : ThresholdWeighting H :=
    ThresholdWeighting.mkOfDeltaNonneg α' β'
      (fun f hf => by
        have h1 : ¬ ∃ u : V, f ∈ treeEdges u := fun ⟨u, hu⟩ => hf (htreeEdges_sub u f hu)
        have h2 : ¬ ∃ (e : Sym2 V) (he : e ∈ G.edgeSet), witEdge e he = f := by
          rintro ⟨e, he, rfl⟩
          obtain ⟨_, _, _, _, _, hxy⟩ := hwit_spec e he
          exact hf hxy
        simp [β', h1, h2])
      (fun w => by
        dsimp only [α']; split_ifs
        · exact Δ.α_le_one _
        · exact zero_le_one)
      (fun f => by
        dsimp only [β']; split_ifs
        · exact Δ.α_nonneg _
        · exact Δ.β_nonneg _
        · exact le_rfl)
      (fun K => le_trans (Δ.delta_nonneg' (proj K)) (hproj_delta K))
      htop_eq
  -- Now prove `kappaDelta G Δ ≤ kappaDelta H Δ' ≤ kappa H` by projecting an optimal union
  -- sequence `S'` of `H` to `G` via `edgeProj K` (the edge-induced subgraph of `proj K`).
  refine le_trans ?_ (kappaDelta_le_kappa H Δ' hneH)
  obtain ⟨S', hS', hS'eq⟩ := exists_optimal_unionSeq H Δ' hneH
  have hS'weak := isWeakUnionSeq_iff.mp (isUnionSeq_iff.mp hS').2
  rw [← hS'eq]
  -- Define `edgeProj K`: drop isolated vertices from `proj K`.
  let edgeProj (K : H.Subgraph) : G.Subgraph :=
    { verts := {u : V | ∃ v : V, (proj K).Adj u v}
      Adj := (proj K).Adj
      adj_sub := (proj K).adj_sub
      edge_vert := fun h => ⟨_, h⟩
      symm := (proj K).symm }
  have hedgeProj_le_proj : ∀ K : H.Subgraph, Δ.delta (edgeProj K) ≤ Δ.delta (proj K) := by
    intro K
    rw [ThresholdWeighting.delta_def, ThresholdWeighting.delta_def, alphaSum_def, alphaSum_def,
      betaSum_def, betaSum_def]
    have hv : subgraphVertsFinset (edgeProj K) ⊆ subgraphVertsFinset (proj K) := by
      intro u hu
      rw [mem_subgraphVertsFinset] at hu ⊢
      obtain ⟨v, huv⟩ := hu
      exact (proj K).edge_vert huv
    have he : subgraphEdgesFinset (edgeProj K) = subgraphEdgesFinset (proj K) := by
      ext e
      simp only [mem_subgraphEdgesFinset]
      induction e using Sym2.ind with | _ u v => rfl
    rw [he]
    have hαle := Finset.sum_le_sum_of_subset_of_nonneg hv (fun u _ _ => Δ.α_nonneg u)
    linarith
  have hedgeProj_sup : ∀ K₁ K₂ : H.Subgraph, edgeProj (K₁ ⊔ K₂) = edgeProj K₁ ⊔ edgeProj K₂ := by
    intro K₁ K₂
    refine Subgraph.ext (Set.ext fun u => ?_) (funext fun u => funext fun v => propext ?_)
    · simp only [edgeProj, proj, Subgraph.verts_sup, Set.mem_ofPred_eq, Set.mem_union,
        Subgraph.edgeSet_sup]
      constructor
      · rintro ⟨v, huv, h1 | h2⟩
        · exact Or.inl ⟨v, huv, h1⟩
        · exact Or.inr ⟨v, huv, h2⟩
      · rintro (⟨v, huv, h1⟩ | ⟨v, huv, h2⟩)
        · exact ⟨v, huv, Or.inl h1⟩
        · exact ⟨v, huv, Or.inr h2⟩
    · simp only [edgeProj, proj, Subgraph.sup_adj, Subgraph.edgeSet_sup, Set.mem_union]
      constructor
      · rintro ⟨huv, h1 | h2⟩
        · exact Or.inl ⟨huv, h1⟩
        · exact Or.inr ⟨huv, h2⟩
      · rintro (⟨huv, h1⟩ | ⟨huv, h2⟩)
        · exact ⟨huv, Or.inl h1⟩
        · exact ⟨huv, Or.inr h2⟩
  have hedgeProj_top : edgeProj (⊤ : H.Subgraph) = ⊤ := by
    refine Subgraph.ext (Set.ext fun u => ?_) (funext fun u => funext fun v => propext ?_)
    · simp only [edgeProj, proj, Subgraph.verts_top, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        Subgraph.edgeSet_top]
      have hdeg := hG u
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
      obtain ⟨v, hv⟩ := hdeg
      have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      obtain ⟨_, _, _, _, _, hxy⟩ := hwit_spec s(u, v) huv
      exact ⟨v, huv, hxy⟩
    · simp only [edgeProj, proj, Subgraph.top_adj, Subgraph.edgeSet_top]
      constructor
      · exact fun h => h.1
      · intro huv
        obtain ⟨_, _, _, _, _, hxy⟩ := hwit_spec s(u, v) huv
        exact ⟨huv, hxy⟩
  -- Filter out `⊥` from `S'.map edgeProj` to get a weak union sequence of `G`!
  let S_raw : List G.Subgraph := (S'.map edgeProj).filter (fun J => decide (J ≠ ⊥))
  have hS_raw_weak : IsWeakUnionSeq G S_raw := by
    rw [isWeakUnionSeq_iff]
    have htop_ne_bot : (⊤ : G.Subgraph) ≠ ⊥ := by
      intro hEq
      obtain ⟨v0⟩ := ‹Nonempty V›
      have hv : v0 ∈ (⊤ : G.Subgraph).verts := trivial
      rw [hEq] at hv
      exact hv
    have hlast : S_raw.getLast? = some ⊤ := by
      have hS'last := hS'weak.1
      obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hS'last
      dsimp only [S_raw]
      rw [hinit]
      simp [List.map_append, List.filter_append, hedgeProj_top, htop_ne_bot]
    refine ⟨hlast, fun i => ?_⟩
    have hstep_S' : ∀ k : Fin S'.length, edgeProj S'[k] ≠ ⊥ →
        (∃ (u v : V) (h : G.Adj u v), edgeProj S'[k] = singleEdgeSubgraph G h) ∨
        (∃ j₁ j₂ : Fin S'.length, j₁ < k ∧ j₂ < k ∧
          edgeProj S'[j₁] ≠ ⊥ ∧ edgeProj S'[j₂] ≠ ⊥ ∧
          edgeProj S'[k] = edgeProj S'[j₁] ⊔ edgeProj S'[j₂]) ∨
        (∃ j : Fin S'.length, j < k ∧ edgeProj S'[k] = edgeProj S'[j]) := by
      intro k hk
      rcases hS'weak.2 k with ⟨x, y, hxy, hedge⟩ | ⟨j₁, j₂, hj₁, hj₂, hunion⟩
      · by_cases hw : ∃ (e : Sym2 V) (he : e ∈ G.edgeSet), witEdge e he = s(x, y)
        · obtain ⟨e, he, hwe⟩ := hw
          induction e using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := he
            left
            refine ⟨u, v, huv, ?_⟩
            have hadj_iff : ∀ a b : V, (edgeProj S'[k]).Adj a b ↔
                (singleEdgeSubgraph G huv).Adj a b := by
              intro a b
              simp only [edgeProj, proj, hedge, singleEdgeSubgraph_edgeSet, Set.mem_singleton_iff,
                singleEdgeSubgraph_adj]
              constructor
              · rintro ⟨hab, hwa⟩
                have heq : s(a, b) = s(u, v) := hwit_inj hab he (hwa.trans hwe.symm)
                exact Sym2.eq_iff.mp heq
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨huv, hwe⟩
                · refine ⟨huv.symm, (hwit_congr huv.symm huv Sym2.eq_swap).trans hwe⟩
            refine Subgraph.ext (Set.ext fun a => ?_) (funext fun a => funext fun b => propext ?_)
            · simp only [edgeProj, singleEdgeSubgraph_verts, Set.mem_ofPred_eq,
                Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨b, hab⟩
                have h := (hadj_iff a b).mp hab
                rw [singleEdgeSubgraph_adj] at h
                rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
              · rintro (hEq | hEq)
                · rw [hEq]
                  exact ⟨v, (hadj_iff u v).mpr
                    ((singleEdgeSubgraph_adj G huv u v).mpr (Or.inl ⟨rfl, rfl⟩))⟩
                · rw [hEq]
                  exact ⟨u, (hadj_iff v u).mpr
                    ((singleEdgeSubgraph_adj G huv v u).mpr (Or.inr ⟨rfl, rfl⟩))⟩
            · exact hadj_iff a b
        · exfalso; apply hk
          refine Subgraph.ext (Set.ext fun a => ?_) (funext fun a => funext fun b => propext ?_)
          · simp only [edgeProj, proj, hedge, singleEdgeSubgraph_edgeSet, Set.mem_singleton_iff,
              Subgraph.verts_bot, Set.mem_empty_iff_false, Set.mem_ofPred_eq, iff_false, not_exists]
            intro b hab hwa
            exact hw ⟨s(a, b), hab, hwa⟩
          · simp only [edgeProj, proj, hedge, singleEdgeSubgraph_edgeSet, Set.mem_singleton_iff,
              Subgraph.not_bot_adj, iff_false]
            rintro ⟨hab, hwa⟩
            exact hw ⟨s(a, b), hab, hwa⟩
      · have hsup : edgeProj S'[k] = edgeProj S'[j₁] ⊔ edgeProj S'[j₂] := by
          rw [hunion, hedgeProj_sup]
        by_cases h1 : edgeProj S'[j₁] = ⊥
        · right; right
          exact ⟨j₂, hj₂, by rw [hsup, h1, bot_sup_eq]⟩
        · by_cases h2 : edgeProj S'[j₂] = ⊥
          · right; right
            exact ⟨j₁, hj₁, by rw [hsup, h2, sup_bot_eq]⟩
          · right; left
            exact ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsup⟩
    exact filter_ne_bot_step G (S'.map edgeProj) (fun k hk => by
      have hk' : k.val < S'.length := by simpa using k.isLt
      simp only [Fin.getElem_fin, List.getElem_map] at hk ⊢
      rcases hstep_S' ⟨k.val, hk'⟩ hk with h1 | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsup⟩ | ⟨j, hj, heq⟩
      · exact Or.inl h1
      · refine Or.inr (Or.inl ⟨⟨j₁.val, by simp⟩, ⟨j₂.val, by simp⟩,
          hj₁, hj₂, ?_, ?_, ?_⟩)
        · simpa using h1
        · simpa using h2
        · simpa using hsup
      · exact Or.inr (Or.inr ⟨⟨j.val, by simp⟩, hj, by simpa using heq⟩)) i
  refine (kappaDelta_le_of_weak Δ hS_raw_weak).trans ?_
  rw [seqCost_le_iff Δ S_raw (seqCost_nonneg Δ' S')]
  intro J hJ
  have hmem_map := (List.mem_filter.mp hJ).1
  obtain ⟨K, hKS', rfl⟩ := List.mem_map.mp hmem_map
  calc Δ.delta (edgeProj K)
      ≤ Δ.delta (proj K) := hedgeProj_le_proj K
    _ ≤ Δ'.delta K := by
        rw [ThresholdWeighting.mkOfDeltaNonneg_delta]
        exact hproj_delta K
    _ ≤ seqCost Δ' S' := delta_le_seqCost Δ' hKS'

end MinorMonotonicity

end Papers.lipics_ipec_2019_24
