# Sparse Hopsets in Congested Clique (`arXiv:1911.07154v1`)

Lean 4 (`v4.36.0`) formalization of Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154v1`, OPODIS 2019).

All results in Sections 2–6 — including scale-by-scale hopbound recursion, Klein–Subramanian weight
rounding, Miller–Peng–Xu (MPX) low-diameter decompositions in PRAM and `CONGEST`, Lenzen's
deterministic Congested Clique routing, Censor-Hillel et al.'s source detection and `(1 + ε)`-MSSP,
centralized Huang–Pettie sparse hopsets, the main Congested Clique sparse hopset construction
(Algorithm 1 / Theorem 1) and MSSP query data structure (Corollary 1), and the
sublinear-memory MPC limited neighborhood cover, hopset construction, and `(1 + ε)`-MSSP theorems —
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero custom axioms, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Sparse Hopsets in Congested Clique*
- **Author(s)**: Yasamin Nazari
- **Copyright**: Copyright (c) 2019 Yasamin Nazari
- **Source**: https://arxiv.org/abs/1911.07154v1 (`arXiv:1911.07154v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers:

- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic` (`SimpleGraph.walkLength`, `SimpleGraph.vertexDist`, `SimpleGraph.vertexDist_triangle`, `SimpleGraph.vertexDist_comm`)
- `CslibFrontier.Computability.Distributed.LocalGraph.Basic` (`Cslib.Distributed.LocalAlgorithm`, `Cslib.Distributed.LocalAlgorithm.run`, connecting `CONGEST` protocols to local synchronous distributed execution)
- `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.Chernoff`, and `CslibFrontier.Probability.PMF.{Event,ToReal,Union}` (`Cslib.Probability.PMF.pi`, `Cslib.Probability.Chernoff.chernoff_lower_tail_of_le`, `Cslib.Probability.PMF.toOuterMeasure_toReal_*`)
- `TauCeti.Probability.Distributions.Exponential.Basic` (`ProbabilityTheory.expMeasure`, `TauCeti.Probability.measure_Ioi_expMeasure`, `TauCeti.Probability.ae_pos_expMeasure`)

## Module Overview

All declarations live in `namespace Papers.arxiv_1911_07154` and are re-exported by
`Papers/arxiv_1911_07154.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Weighted distances (`graphDist`, `hopDist`), balls (`ball`, `hopBall`), `IsHopset`, `edgeCount`, strong/weak diameter, pairwise & neighborhood covers, and distributed/parallel models (`CongestProtocol`, `CongestedCliqueProtocol`, `PRAMAlgorithm`, `MPCProtocol`, `ValidMPC`) |
| `Rounding.lean` | Lemma 1 (`rec_hopbound_exists_walk`), Lemma 5 (`klein_subramanian_rounding`), and the `K₃` counterexample `rounding_literal_ceil_false_on_K3` |
| `MPX.lean` | Continuous MPX low-diameter decomposition (`mpxScore`, `mpxCenter`, `mpxCluster`), Lemma 4 (`mpx_padding_property`), and Theorem 4 (`mpxPRAM`, `pram_mpx_ldd`) |
| `CongestCovers.lean` | Truncated discrete geometric MPX distribution (`truncGeomPMF`, `discreteMPXPMF`, `multiRunMPXPMF`), `CONGEST` LDD (`singleRunLDD`, `multiRunLDD`), and Theorem 2 / Theorem 5 (`congest_limited_neighborhood_cover`, `congest_limited_pairwise_cover`) |
| `CliqueCombinators.lean` | Synchronous Congested Clique protocol combinators (`localClique`, `oneRoundClique`, `wrapIterClique`, `iterClique`, `seqClique`, `conjClique`, `carryClique`, `embedClique`), Kőnig bipartite edge coloring, and `routedMultiset` |
| `RowRouting.lean` | Within-row routing subroutine (`routeWithinRows`, `routeWithinRows_correct`) for Lenzen's routing |
| `LenzenRouting.lean` | Deterministic Congested Clique routing (`lenzenRoute`, `lenzen_routing`, `lenzenRouteMsg_card`) |
| `SourceDetection.lean` | Min-plus matrix-vector batch multiplication (`MinPlusAlg`, `multiBatchMinPlus`) and source detection (`source_detection`, `source_detection_bounded_int`) |
| `NearestSquaringMath.lean` | Combinatorial analysis of nearest-`⌊√n⌋` iterated distance squaring (`topM`, `sqStep`, `sqAugGraph`, `sqAug_two_hop_eq_of_mem_topM`) |
| `NearestSquaring.lean` | Congested Clique protocol for nearest-`⌊√n⌋` squaring (`nearestSquaringSymmProto`, `nearest_squaring_two_hop_hit`) |
| `MSSPSkeleton.lean` | Hitting-set sampling (`msspHittingPMF`), skeleton graph (`skelGraph`, `skelDist`), and `(1 + ε)`-stretch skeleton analysis (`skeleton_apsp_stretch`, `mssp_estimate_stretch`) |
| `CongestedCliqueMSSP.lean` | Full Congested Clique MSSP protocol (`msspCliqueProto`) and Lemma 2 (`congested_clique_mssp`) |
| `HuangPettie.lean` | Centralized sparse hopsets (`hpLevels`, `hpHopBound`, `hpGraph`, `hpGraph_isHopset`, `huang_pettie_hopset_exists`) |
| `HopsetAlgebra.lean` | Algorithm 1 parameters (`alg1ScaleCount`, `alg1EpsPrime`, `alg1SegCount`, `alg1HopBound`, `alg1CoverRadius`), canonical local Huang–Pettie (`canonicalHP`), `bigCentersOf`, `scaleHopsetAdj`, and single-scale edge count (`edgeCount_scaleHopsetAdj_le`) |
| `HopsetMath.lean` | Unified 3-case path decomposition (`alg1_three_case_walk`), scale invariant (`Alg1ScaleInv`, `scale_step_invariant`), and overlap counterexample (`small_cluster_overlap_counterexample`) |
| `HopsetProtocols.lean` | Sequential product PMFs (`prodPMF`, `seqPMF`, `seqPMF_adaptive_union_bound`) and Congested Clique sub-protocols for Algorithm 1 (`cliqueMultiRunLDD`, `broadcastOutProto`, `smallClusterAllRunsProto`, `scaleStarProto`, `scaleBigCliqueProto`) |
| `HopsetConstruction.lean` | End-to-end Algorithm 1 protocol (`sparseHopsetCliqueProto`, `sparseHopsetPMF`), Theorem 1 (`congested_clique_sparse_hopset`), and Corollary 1 (`mssp_query_from_hopset`, `congested_clique_mssp_data_structure`) |
| `MPCTree.lean` | Sublinear-memory `B`-ary segmented aggregation tree (`MPCRelaxSpec`, `mpcParallelCopy`, `mpcTreeHeight`, `mpcTreeMachines`, `mpcSortedItems`) |
| `MPCEngineDefs.lean` | Concrete `ValidMPC` state/message encoding and phase equations (`MPCTreeWord`, `MPCTreeState`, `mpcTreeRelaxProto`) |
| `MPCEngine.lean` | Memory-validity and exact convergence proofs (`mpcTreeRelaxProto_valid`, `mpcTreeRelaxProto_correct`) |
| `MPCSpecs.lean` | Bellman–Ford and LDD `MPCRelaxSpec`s, Lemma 6 (`mpc_limited_neighborhood_cover`, `mpc_multi_scale_neighborhood_cover`), sparse-graph memory counterexample (`mpc_augmented_bellman_ford_memory_exceeds_sparse`), and query theorems (`mpc_mssp`, `mpc_sssp_sparse_memory`) |
| `MPCHopsetMath.lean` | Section 6 Cohen-style hopset matrices (`mpcHopBound`, `mpcScaleHopsetAdj`), edge-count bound (`edgeCount_mpcScaleHopsetAdj_le`), and inductive stretch step (`mpcScaleStep_invariant`) |
| `MPC.lean` | Phase-2 intra-small-cluster parallel Bellman–Ford (`mpcSmallSubgraph`, `mpcSmallRankSet`, `mpcSmallClique_exact`), 3-phase `ValidMPC` realization (`mpcScale_protocol_exact`), Section 6 MPC hopset construction (Theorem 6: `mpc_hopset_construction`), and end-to-end MPC MSSP (Theorem 3 / Theorem 7: `mpc_mssp_end_to_end`) |
| `Witnesses.lean` | Concrete positive/negative witnesses on `pathGraph4` (`Fin 4`) and unconditional joint-hypothesis non-vacuity instantiations of all headline theorems |

## Source-to-Lean Declaration Map

Every compiled definition, lemma, theorem, and corollary in `main.tex` (`arXiv:1911.07154v1`)
is formalized in `namespace Papers.arxiv_1911_07154`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Distances & hop-limited balls (§2, `main.tex:154`) | `graphDist`, `hopDist`, `ball`, `hopBall` | `Defs.lean` |
| `(β, ε)`-hopset (§2, `main.tex:156`) | `IsHopset`, `unionWeight`, `edgeCount` | `Defs.lean` |
| `CONGEST`, Congested Clique, MPC, PRAM (§2, `main.tex:159-163`) | `CongestProtocol`, `CongestedCliqueProtocol`, `MPCProtocol`, `MPCProtocol.ValidMPC`, `PRAMAlgorithm` | `Defs.lean` |
| `ℓ`-limited pairwise & neighborhood covers (§1.1/§4, `main.tex:103-108, 202`) | `strongDiamLe`, `weakDiamLe`, `clusterOverlap`, `IsLimitedPairwiseCover`, `IsScalePairwiseCover`, `IsLimitedNeighborhoodCover` | `Defs.lean` |
| Lemma 1 (§3, `main.tex:169-171`) | `rec_hopbound_exists_walk` | `Rounding.lean` |
| Lenzen's routing (§3, `main.tex:175-176`) | `lenzenRoute`, `lenzen_routing`, `lenzenRouteMsg_card` | `LenzenRouting.lean` |
| Lemma 2 (§3, `main.tex:179-181`) | `msspCliqueProto`, `congested_clique_mssp` | `CongestedCliqueMSSP.lean` |
| Lemma 3: Source detection (§3, `main.tex:183-185`) | `multiBatchMinPlus`, `source_detection`, `source_detection_bounded_int` | `SourceDetection.lean` |
| Theorem 4 (§4, `main.tex:189-191`) | `mpxPRAM`, `pram_mpx_ldd` | `MPX.lean` |
| Lemma 4 (§4, `main.tex:195-199`) | `mpx_padding_property` | `MPX.lean` |
| Lemma 5 (§4, `main.tex:208-210`) | `roundedIntWeight`, `klein_subramanian_rounding` (sharp repair; see Notes) | `Rounding.lean` |
| Theorem 2 / Theorem 5 (§1.1/§4, `main.tex:114-116, 216-234`) | `multiRunLDD`, `congest_limited_neighborhood_cover`, `congest_limited_pairwise_cover` | `CongestCovers.lean` |
| Centralized Huang–Pettie hopsets (§5, `main.tex:258, 268, 279`) | `hpGraph`, `hpGraph_isHopset`, `huang_pettie_hopset_exists` | `HuangPettie.lean` |
| Algorithm 1 (§5, `main.tex:249-266`) | `alg1ScaleStepProto`, `sparseHopsetCliqueProto`, `scale_step_invariant` | `HopsetMath.lean`, `HopsetConstruction.lean` |
| Theorem 1 (§1.1/§5, `main.tex:86-88, 249-296`) | `congested_clique_sparse_hopset` | `HopsetConstruction.lean` |
| Corollary 1 (§1.1/§5, `main.tex:92-94, 297`) | `mssp_query_from_hopset`, `congested_clique_mssp_data_structure` | `HopsetConstruction.lean` |
| Lemma 6 (§6, `main.tex:305-307`) | `mpcTreeRelaxProto`, `mpc_limited_neighborhood_cover`, `mpc_multi_scale_neighborhood_cover` | `MPCSpecs.lean` |
| Theorem 6: MPC Hopset Theorem (§6, `main.tex:311-313`) | `mpcScale_protocol_exact`, `mpc_hopset_construction` | `MPC.lean` |
| Theorem 3 / Theorem 7: MPC `(1 + ε)`-MSSP Theorem (§1.1/§6, `main.tex:122-124, 315-317`) | `mpc_mssp`, `mpc_sssp_sparse_memory`, `mpc_mssp_end_to_end` | `MPCSpecs.lean`, `MPC.lean` |

## Formalization Notes

During formalization of `arXiv:1911.07154v1`, four subtle quantitative gaps in the compiled preprint
were identified and resolved with sharp repaired bounds (three accompanied by compiling
counterexample theorems under standard Lean axioms):

1. **Klein–Subramanian rounding upper bound (Lemma 5, `main.tex:208-210`)**:
   - *Observation*: `main.tex:209` states that every `≤ ℓ`-hop path `π` with `R ≤ w(π) ≤ 2 R`
     satisfies `ŵ(π) ≤ ⌈2ℓ / ε₀⌉` alongside `w(π) ≤ η · ŵ(π) ≤ (1 + ε) · w(π)` (with `η = ε₀ R / ℓ`
     and a typographical `ε` for `ε₀`). Rounding each of `ℓ` edges up by up to `1` adds up to `ℓ`
     to `w(π) / η ≤ 2ℓ / ε₀`, yielding the sharp upper bound `⌊2ℓ / ε₀⌋ + ℓ` rather than
     `⌈2ℓ / ε₀⌉`.
   - *Counterexample*: `Papers.arxiv_1911_07154.rounding_literal_ceil_false_on_K3` (`Rounding.lean`)
     proves that on `K₃` with uniform edge weights `R > 0`, `ℓ = 2`, and `ε₀ = 4/5`
     (`η = 2R/5`, `⌈2ℓ/ε₀⌉ = 5`), **no** integer weighting `ŵ : Sym2 (Fin 3) → ℕ` can satisfy both
     `w(π) ≤ η · ŵ(π)` and `ŵ(π) ≤ 5` on all `≤ 2`-hop paths with `R ≤ w(π) ≤ 2R`.
   - *Sharp repair*: `klein_subramanian_rounding` proves `ŵ(π) ≤ ⌊2ℓ / ε₀⌋ + ℓ` and
     `w(π) ≤ η · ŵ(π) ≤ (1 + ε₀) · w(π)`. Since `⌊2ℓ / ε₀⌋ + ℓ = O(ℓ / ε₀)`, all downstream cover
     and hopset asymptotics are preserved unchanged.

2. **Cover-overlap factor in small-cluster hopset size (Theorem 1 & Theorem 6, `main.tex:87, 279-283, 312`)**:
   - *Observation*: In `main.tex:279-281`, the single-scale edge count sums over small clusters of
     size `s ∈ [2^r, 2^{r+1})` assuming at most `O(n / s)` clusters of size `Θ(s)` per scale. In
     fact, the `ℓ`-limited neighborhood cover consists of `T = Θ(log n)` independent LDD partitions,
     so up to `T · ⌊n / s⌋ = Θ((n / s) log n)` small clusters of size `s` can appear at a single
     scale (and likewise up to `O(T √n) = O(√n log n)` big cluster centers, contributing
     `O(T² n) = O(n log² n)` clique edges per scale).
   - *Counterexample*: `Papers.arxiv_1911_07154.small_cluster_overlap_counterexample`
     (`HopsetMath.lean`) constructs an explicit `T`-run clustering on `n` vertices where every
     cluster has size `s` and the total number of clusters in `clustersOfMultiCenters out` is
     `T * (n / s) > n / s` for all `T ≥ 2`.
   - *Sharp repair*: `edgeCount_scaleHopsetAdj_le` and `congested_clique_sparse_hopset` prove the
     exact single-scale bound `7 · T · n^{1 + 1/(2k)} + T · n + 9 · T² · n` and cumulative bound
     `(Rmax + 1) · (7 · T · n^{1 + 1/(2k)} + T · n + 9 · T² · n) = O(n^{1 + 1/(2k)} log² n + n log³ n)`
     (still `Õ(n^{1 + 1/(2k)})`); similarly in Section 6, `edgeCount_mpcScaleHopsetAdj_le` and
     `mpc_hopset_construction` prove `(Rmax + 1) · (T · n^{3/2} + T · n + 9 · T² · n) = Õ(n^{3/2})`.

3. **Sparse-graph total memory of `Θ(√n)`-source MPC Bellman–Ford on `G ⊔ H` (Theorem 3, Theorem 6 & Theorem 7, `main.tex:312, 318`)**:
   - *Observation*: `main.tex:312` and `main.tex:318` state `O(m √n)` (resp. `Õ(m √n)`) total MPC
     memory while running `Θ(√n)` parallel Bellman–Ford instances on the augmented graph `G ⊔ H`,
     where `|E(H)| = Θ(n^{3/2})` (or `Õ(n^{3/2})`). When `G` is sparse (e.g., a path or tree with
     `m = n - 1`), storing `⌊√n⌋` copies of the `|E(H)|` hopset edges already requires
     `Ω(n²)` words, strictly exceeding `C · m · √n = O(n^{3/2})` for every constant `C > 0`.
   - *Counterexample*: `Papers.arxiv_1911_07154.mpc_augmented_bellman_ford_memory_exceeds_sparse`
     (`MPCSpecs.lean`) proves that for every `c_H, C > 0`, there is a path graph `P_n` with
     `edgeCount P_n = n - 1` such that for any hopset `H` with `edgeCount H ≥ c_H · n^{3/2}`,
     `2 · (edgeCount P_n + edgeCount H) · ⌊√n⌋ > C · edgeCount P_n · √n`.
   - *Sharp repair*: `mpc_mssp` and `mpc_hopset_construction` prove the exact total memory bounds
     `O(k_src · (m + |E(H)| + n + n^γ))` and `O(T · √n · (m + |E(H_κ)| + n + n^γ))` (i.e.
     `Õ(m √n + n²)`, which simplifies to `Õ(m √n)` whenever `m = Ω(n^{3/2})`), while
     `mpc_sssp_sparse_memory` proves genuine `O((1 + C_H) · m · √n)` total memory for SSSP
     (`k_src = 1`) on every connected graph (`m ≥ n - 1`).

4. **Sequential-scale round complexity factor (Theorem 1, Corollary 1, Theorem 6 & Theorem 7, `main.tex:87, 295, 312`)**:
   - *Observation*: In Algorithm 1 (`main.tex:253, 295`), the `Rmax + 1 = O(log n)` distance scales
     are processed sequentially because scale `κ` runs on `G ∪ ⋃_{i < κ} H_i`, and each scale
     invokes Theorem 5 (`O(β log² n)` rounds in `CONGEST`/Congested Clique) and Lemma 2,
     yielding total Congested Clique round count `sparseHopsetRounds = O((Rmax + 1) · β log² n)`
     (`= O(β log³ n)` for polynomial weights, one `log n` factor above the summary line in
     `main.tex:87, 295`). Likewise, in Section 6 (`main.tex:312`), each of `Rmax + 1` sequential
     scales invokes Lemma 6 (`O((β / γ) log n)` rounds, `β = O(log² n / ε)`), giving
     `O((Rmax + 1) · (β / γ) log n) = O(log⁴ n / (γ ε))` total preprocessing rounds (while
     post-preprocessing MSSP queries in `mpc_mssp` and `mpc_mssp_end_to_end` take the exact
     `O(β / γ) = O(log² n / (γ ε))` rounds stated in `main.tex:123, 316`). The formalization states
     and proves the exact explicit round counts (`sparseHopsetRounds`, `mpcScale_protocol_exact`,
     `mpc_mssp_end_to_end`) without suppressing any logarithmic factor.

## Verification

Build and audit the full package via:

```bash
lake build
lake exe module-system Papers.arxiv_1911_07154
lake exe axioms --module Papers.arxiv_1911_07154
lake exe runLinter --no-build
```
