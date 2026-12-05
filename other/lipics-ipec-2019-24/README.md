# Beating Treewidth for Average-Case Subgraph Isomorphism (`lipics-ipec-2019-24`)

This directory contains a complete Lean 4 formalization of Gregory Rosenthal's IPEC 2019 paper *"Beating Treewidth for Average-Case Subgraph Isomorphism"* (`doi:10.4230/LIPIcs.IPEC.2019.24`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Beating Treewidth for Average-Case Subgraph Isomorphism*
- **Author(s)**: Gregory Rosenthal
- **Copyright**: Copyright © Gregory Rosenthal (retained under CC BY 3.0).
- **Source**: `lipics-ipec-2019-24`; DOI: https://doi.org/10.4230/LIPIcs.IPEC.2019.24; LIPIcs IPEC 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All declarations live in `namespace Papers.lipics_ipec_2019_24` and are re-exported by `Papers/lipics-ipec-2019-24.lean`.

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 2.1 ($G$-SUB) | `IsColoredSubgraphIso`, `gSub`, `gSub_iff_exists_subgraph_iso` | `Defs.lean` |
| Definitions 3.1–3.3 ($\theta(G)$, Markov chains, $\Delta_\circ$) | `ThresholdWeighting`, `markovThresholdWeighting`, `uniformWalkWeighting`, `markov_delta_eq` | `Defs.lean` |
| Definition 3.4 & Lemma 3.5 ($\mathbf{X}_{\Delta, n}$, expectation) | `thresholdRandomGraph`, `subCopies`, `expected_subCopies_eq`, `expected_subCopies_asymptotic` | `RandomGraph.lean` |
| Definition 3.6 ($\operatorname{Seq}(G)$, $\kappa_\Delta$, $\kappa$) | `IsUnionSeq`, `seqCost`, `kappaDelta`, `kappa`, `exists_optimal_unionSeq` | `Defs.lean` |
| Theorem 3.7 (average-case sort-merge join algorithm) | `joinSubCopies_subCopies`, `unionSeqRuntime_le_of_table_bound`, `theorem_3_7` | `RandomGraph.lean` |
| Theorem 3.8(i)–(iii) & Corollary 3.9 | `exists_unit_alpha_kappaDelta_eq_kappa`, `kappa_ge_edgeExpansion_div`, `kappa_le_of_isMinor`, `kappa_theta_card_of_expander` | `KappaProperties.lean` |
| Definition 4.1, Example 4.2, Lemma 4.3 | `blowup`, `emb`, `emb_completeGraph`, `kappa_blowup_le` | `Defs.lean`, `Embedding.lean` |
| Theorem 1.5 ($\operatorname{emb}(G) = O(\kappa(G))$) | `emb_le_const_mul_max_kappa`, `emb_le_const_mul_kappa` | `Embedding.lean` |
| Section 5.1 ($\kappa(K_k) = k/4 + O(1)$) | `kappa_completeGraph_ge`, `kappa_completeGraph_le` | `HammingKappa.lean` |
| Theorem 1.4 ($\kappa(K_q^d) = \Theta(q^d / d)$) | `kappa_uniformHammingGraph_le`, `kappa_uniformHammingGraph_ge`, `kappa_uniformHammingGraph_theta`, `kappa_hypercubeGraph_theta` | `HammingKappa.lean`, `HammingLower.lean` |
| Section 5.3 ($\operatorname{emb}(K_q^d) = \Theta(q^d / d)$) | `emb_uniformHammingGraph_ge`, `emb_uniformHammingGraph_theta` | `HammingEmb.lean` |
| Harper's vertex isoperimetric inequality on $Q_d$ | `harper_closedNeighborhood_card_le`, `closedNeighborhood_simplicialInit_downward` | `HarperIsoperimetry.lean` |
| Section 5.4 ($\operatorname{tw}(Q_d) = \Theta(2^d / \sqrt{d})$ & separation) | `treewidth_hypercubeGraph_le`, `treewidth_hypercubeGraph_ge`, `treewidth_hypercubeGraph_theta`, `kappa_vs_treewidth_hypercubeGraph` | `HypercubeTreewidth.lean` |
| Definition 6.2 & Lemmas 6.4–6.10 | `delta_add_delta`, `gamma`, `delta_gamma`, `isBase_gamma_of_le`, `gamma_mono`, `lemma_6_9`, `lemma_6_10`, `IsGoodGraph` | `Defs.lean`, `Concentration.lean` |
| Theorem 6.3 ($\mathbf{X}_{\Delta, n}$ is good w.h.p.) | `prob_not_isGoodGraph_le`, `theorem_6_3` | `Concentration.lean` |
| Lemma 6.11 (randomized AC⁰ hashing) | `RandAC0`, `lemma_6_11` | `HashCircuit.lean` |
| Lemmas 6.12–6.13 (tree shape & size) | `phiExp`, `lemma_6_12`, `treeShape`, `lemma_6_13` | `TreeRep.lean` |
| Base single-edge tree circuit $T(e, [u, v])$ | `edgeTreeRand`, `edgeTreeRand_depth_le`, `edgeTreeRand_wireCount_le`, `edgeTreeRand_failProb_le` | `EdgeTree.lean` |
| Lemma 6.14 (tree reordering) | `swapAdjRand_failProb_le`, `lemma_6_14` | `SwapGadget.lean`, `ReorderCircuit.lean` |
| Lemma 6.15 (tree union) | `lemma_6_15` | `UnionCircuit.lean`, `PairedTree.lean`, `UnionPrune.lean`, `UnionLoops.lean`, `Lemma615.lean` |
| Theorem 6.1 (AC⁰ upper bound in $\kappa_\Delta$) | `yao_principle`, `exists_unionSeq_treeRand`, `theorem_6_1` | `AC0Circuit.lean` |
| Theorem 1.3 (AC⁰ upper bound in $\kappa$ with absolute constant $c = 3$) | `theorem_1_3`, `theorem_1_3_of_no_isolated` | `AC0Circuit.lean` |

## Upstream Carriers Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Subgraph`, `PMF`, `Real.rpow`, `Real.log`, `Nat.choose`, `Finset`, `Fintype`.
- **Cslib & CslibFrontier**: `Cslib.Circuits.Circuit`, `Cslib.Computability.Circuit.Composition`, `Cslib.Computability.Circuit.Simulation`, `CslibFrontier.Computability.Circuit.Boolean.Unbounded`, `CslibFrontier.Computability.Circuit.CompositionDepth`, `CslibFrontier.Computability.Circuit.Pi`, `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.PMF.ToReal`, and `CslibFrontier.Foundations.Combinatorics.Expander.{Cheeger,Existence,SimpleGraph}`.
- **PaperLib**: `SimpleGraph.uniformHammingGraph`, `SimpleGraph.hypercubeGraph` (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`), `SimpleGraph.IsMinor` (`PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor`), and `SimpleGraph.TreeDecomposition`, `SimpleGraph.treewidth` (`PaperLib.Combinatorics.GraphMinor.Treewidth`).

## Formalization Notes

1. **Exponent in Lemma 6.15 (`Papers.lipics_ipec_2019_24.lemma_6_15_union_delta_needed`)**:
   In the statement of Lemma 6.15 (`paper.md:355`), the wire-count exponent is written as $\tilde{O}(n^{\max(\Delta(H), \Delta(H')) + 2})$. Because the circuit outputs the tree representation $T(H \cup H', \hat{\pi})$ whose bit-length is $\Theta(n^{\Delta(H \cup H')})$, the wire count must also accommodate $n^{\Delta(H \cup H')}$ when $\Delta(H \cup H') > \max(\Delta(H), \Delta(H')) + 2$. A concrete compiling witness on $K_8$ with the uniform-walk threshold weighting $\Delta_\circ$ and two disjoint 4-vertex edgeless subgraphs $H, H'$ satisfying $\Delta(H) = \Delta(H') = 4$ and $\Delta(H \cup H') = 8 > \max(\Delta(H), \Delta(H')) + 2 = 6$ is verified in `Papers.lipics_ipec_2019_24.lemma_6_15_union_delta_needed` (`TreeRep.lean`). Our formalized `lemma_6_15` (`Lemma615.lean`) states the sharp exponent $\max(\Delta(H), \Delta(H'), \Delta(H \cup H')) + 2$. This refinement has no impact on Theorems 6.1 or 1.3: whenever Lemma 6.15 is invoked along a union sequence $S \in \operatorname{Seq}(G)$, all three subgraphs $H, H', H \cup H'$ belong to $S$, so $\max(\Delta(H), \Delta(H'), \Delta(H \cup H')) \le \max_{U \in S} \Delta(U) = \kappa_\Delta(G)$.

2. **Two-vertex edge case ($G = K_2$) in Theorem 3.8(ii) and Theorem 1.5**:
   For $G = K_2$ (a single edge on two vertices), the singleton sequence $[K_2]$ is a valid union sequence, so $\kappa(K_2) = \Delta(K_2) = 0$, while its edge expansion is $h(K_2) = 1$ and $\operatorname{emb}(K_2) = 1$. Both boundary cases are recorded as compiling theorems: `Papers.lipics_ipec_2019_24.kappa_top_fin_two_eq_zero` (`KappaProperties.lean`) and `Papers.lipics_ipec_2019_24.emb_top_fin_two_and_kappa_zero` (`Embedding.lean`). Accordingly, `kappa_ge_edgeExpansion_div` carries the minimal hypothesis `3 ≤ Fintype.card V`, while Theorem 1.5 is formalized both unconditionally as `emb_le_const_mul_max_kappa` ($\operatorname{emb}(G) \le C \cdot \max(\kappa(G), 2)$) and in purely multiplicative form as `emb_le_const_mul_kappa` whenever $G$ has a vertex of degree at least $2$.

3. **Concrete depth and wire-count constants in Theorems 6.1 and 1.3**:
   The circuits in `AC0Circuit.lean` are built over `Cslib.Circuits.Circuit Unbounded.signature` with unbounded-fanin AND/OR gates, NOT gates, and constants. Theorem 6.1 (`theorem_6_1`) proves wire count $\le n^{\kappa_\Delta(G) + 2 + \varepsilon}$ for every $\varepsilon > 0$ and error probability $\le n^{-s}$ for every $s \in \mathbb{N}$ for all sufficiently large $n \ge N_0(G, \Delta, \varepsilon, s)$, at depth depending only on $G$. Setting $\varepsilon = 1$ yields Theorem 1.3 (`theorem_1_3`, `theorem_1_3_of_no_isolated`) with the explicit absolute constant $c = 3$ independent of $G$ and $\Delta$.
