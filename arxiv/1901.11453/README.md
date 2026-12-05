# The SuperM-Tree: Indexing Metric Spaces with Sized Objects

Lean 4 (`v4.36.0`) formalization of Jörg P. Bachmann, *"The SuperM-Tree: Indexing metric spaces with sized objects"* (`arXiv:1901.11453v1`).

## Source & Attribution

- **Title**: *The SuperM-Tree: Indexing metric spaces with sized objects*
- **Author(s)**: Jörg P. Bachmann
- **Copyright**: Copyright © 2019 Jörg P. Bachmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.11453 (`arXiv:1901.11453v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, propositions, corollary, pruning lemmas, and core SuperM-Tree algorithms from Sections 2 and 3 of `main.tex` (`arXiv:1901.11453v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems. Section 4 presents empirical C++ runtime experiments and plots rather than mathematical claims and is outside the scope of formal proof.

As documented in [Formalization Notes](#formalization-notes), literal axiom `S₂` (`d(x, y) = 0 ↔ x = y`) in Definition 2 fails for all three subsequence/subset distance examples (`d₂`, `SDK`, `SHD`); we commit public counterexample theorems under standard Lean axioms together with the sharp `PseudoMetricSubsetSpace` repair under which Propositions 4, 5, and 6, Corollary 3, Lemmas 7 and 8, and Algorithms 1–5 all hold in full generality (and retain literal `MetricSubsetSpace` for Definition 2, Corollary 3, Lemmas 7 and 8, and non-vacuity witnesses). We also document and formally witness a parent-distance argument transposition in Algorithm 1 (`main.tex:489`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1901_11453/MetricSubsetSpace.lean` | Definitions 1–2 (`TotalPreorder`, `PseudoMetricSubsetSpace`, `MetricSubsetSpace`), induced equivalence relation, metric-space embedding, Corollary 3, and asymmetric non-vacuity witness. |
| `Papers/arxiv_1901_11453/SubsequenceL2.lean` | Section 2.1: length preorder, contiguous subsequences `T_j^ℓ`, windowed L2 distance `d₂` over arbitrary metric spaces, intermediate inequalities in Proposition 4's proof, repaired Proposition 4, zero-set characterization, and `S₂` counterexample. |
| `Papers/arxiv_1901_11453/DogKeeper.lean` | Section 2.2: recursive Dog-Keeper (discrete Fréchet) distance `DK`, self-contained pseudometric proof, contiguous subsequence restriction, subsequence distance `SDK`, repaired Proposition 5, and different-length & equal-length `S₂` counterexamples. |
| `Papers/arxiv_1901_11453/SubsetHausdorff.lean` | Section 2.3: cardinality preorder, directed Hausdorff distance `SHD` over arbitrary metric spaces, bridges to Mathlib's `Metric.infDist` and `Metric.hausdorffDist`, repaired Proposition 6, zero-set characterization, and `S₂` counterexample. |
| `Papers/arxiv_1901_11453/SuperMTree.lean` | Sections 3.1–3.2: `LeafEntry`, `RoutingEntry`, `SuperMTree`, `IsValid`, `IsBalanced`, Lemmas 7–8, Algorithm 1 exactness (`mem_rangeQuery_iff`), and reversed-argument counterexample. |
| `Papers/arxiv_1901_11453/SuperMTreeBuild.lean` | Section 3.3: Definition 9 (`virtualDist`, `realVirtualDist`, `virtualOverlap`, joint-pruning theorem), Algorithm 4 (`partition`), Algorithm 5 (`promotionCandidates`, `promote`, `promote_spec`), Algorithm 3 (`splitLeafEntries`, `splitInternalEntries`), Algorithm 2 (`recomputeRadius`, `insert`, invariant & query-after-insert preservation), and multi-level non-vacuity witnesses. |
| `Papers/arxiv_1901_11453.lean` | Umbrella module re-exporting all six submodules. |

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1901_11453` |
| :--- | :--- |
| Definition 1: Total Preorder (`main.tex:226-238`) | `TotalPreorder`, `TotalPreorder.equiv`, `TotalPreorder.equiv_equivalence` |
| Definition 2: Metric Subset Space (`main.tex:242-251`) | `MetricSubsetSpace`, `PseudoMetricSubsetSpace`, `metricSubsetSpaceOfMetricSpace`, `exists_asymmetric_metricSubsetSpace` |
| Corollary 3 (`main.tex:255-259`) | `MetricSubsetSpace.reverse`, `PseudoMetricSubsetSpace.reverse` |
| Proposition 4 (`main.tex:274-322`) | `l2PseudoMetricSubsetSpace`, `l2SubseqDist_triangle`, `l2SubseqDist_eq_zero_iff`, `l2SubseqDist_counterexample`, `not_metricSubsetSpace_l2SubseqDist` |
| Proposition 5 (`main.tex:349-385`) | `edk_triangle`, `exists_subseq_edk_le`, `esdk_triangle`, `sdkPseudoMetricSubsetSpace`, `sdk_counterexample_diff_len`, `sdk_counterexample_same_len`, `not_metricSubsetSpace_sdk` |
| Proposition 6 (`main.tex:406-435`) | `shd_eq_sup'_infDist`, `hausdorffDist_eq_max_shd`, `shd_triangle`, `shdPseudoMetricSubsetSpace`, `shd_eq_zero_iff_subset`, `shd_counterexample`, `not_metricSubsetSpace_shd` |
| Algorithm 1 (`main.tex:475-497`) | `SuperMTree.rangeQuery`, `SuperMTree.mem_rangeQuery_iff`, `alg_ennquery_reversed_parentDist_unsound` |
| Lemma 7 (`main.tex:500-512`) | `prune_triangle`, `prune_triangle_metricSubsetSpace`, `SuperMTree.prune_of_routing_dist_gt` |
| Lemma 8 (`main.tex:514-524`) | `prune_triangle_parent`, `prune_triangle_parent_metricSubsetSpace`, `SuperMTree.prune_of_parent_dist_gt` |
| Algorithm 2 (`main.tex:546-567`) | `SuperMTree.recomputeRadius`, `SuperMTree.recomputeRadius_covers`, `SuperMTree.insert`, `SuperMTree.insert_isValid`, `SuperMTree.insert_isBalanced`, `SuperMTree.mem_insert_objects`, `SuperMTree.mem_rangeQuery_insert_iff` |
| Algorithm 3 (`main.tex:578-591`) | `SuperMTree.splitLeafEntries`, `SuperMTree.splitLeafEntries_valid`, `SuperMTree.splitInternalEntries`, `SuperMTree.splitInternalEntries_valid` |
| Algorithm 4 (`main.tex:602-611`) | `partition`, `partition_union`, `partition_disjoint`, `partition_snd_eq_sdiff` |
| Definition 9: Virtual Distance (`main.tex:651-661`) | `virtualDist`, `realVirtualDist`, `virtualOverlap`, `virtualDist_comm`, `virtualDist_anti`, `virtualOverlap_prune_disjoint` |
| Algorithm 5 (`main.tex:663-682`) | `minElements`, `promotionCandidates`, `two_le_card_promotionCandidates`, `partition_preserves_order_of_candidates`, `promote`, `promote_spec` |

## Formalization Notes

1. **Axiom `S₂` in Definition 2 (`main.tex:247`) vs. Propositions 4, 5, and 6 (`main.tex:274-277`, `349-352`, `406-409`, `arXiv:1901.11453v1`).**
   Definition 2 includes the standard metric separation axiom `S₂`: `d(x, y) = 0 ↔ x = y` for all `x, y ∈ ℳ`. However, the proofs of Propositions 4, 5, and 6 establish only the transitive-chain triangle inequality `S₁`, and none of the three concrete subsequence/subset distances satisfies `S₂`, since an exact proper subobject has distance `0` to any containing superobject (and for discrete Fréchet / Dog-Keeper distance, stuttering produces distinct equal-length sequences at distance `0`):
   - **Windowed L2 (`d₂`, Proposition 4):** `S = [0]` and `T = [0, 1]` satisfy `|S| ≤ |T|`, `d₂(S, T) = 0`, and `S ≠ T` (`Papers.arxiv_1901_11453.l2SubseqDist_counterexample`). Moreover, `Papers.arxiv_1901_11453.not_metricSubsetSpace_l2SubseqDist` proves that no literal `MetricSubsetSpace` on nonempty real sequences with the length preorder can agree with `d₂` on `|S| ≤ |T|`, regardless of how `d₂` is extended to `|S| > |T|`.
   - **Subsequence Dog-Keeper (`SDK`, Proposition 5):** `S = [0]`, `T = [0, 1]` give `SDK(S, T) = 0` with `S ≠ T` (`Papers.arxiv_1901_11453.sdk_counterexample_diff_len`), and the equal-length sequences `S = [0, 0, 1]`, `T = [0, 1, 1]` satisfy `DK(S, T) = SDK(S, T) = 0` with `S ≠ T` (`Papers.arxiv_1901_11453.sdk_counterexample_same_len`), refuting literal `S₂` (`Papers.arxiv_1901_11453.not_metricSubsetSpace_sdk`).
   - **Directed Hausdorff (`SHD`, Proposition 6):** `A = {0}` and `B = {0, 1}` satisfy `|A| ≤ |B|`, `SHD(A, B) = 0`, and `A ≠ B` (`Papers.arxiv_1901_11453.shd_counterexample`), refuting literal `S₂` (`Papers.arxiv_1901_11453.not_metricSubsetSpace_shd`).
   - **Sharp repair:** Relaxing `S₂` to reflexivity `d(x, x) = 0` yields `PseudoMetricSubsetSpace`, which is satisfied by all three examples over arbitrary metric spaces (`l2PseudoMetricSubsetSpace`, `sdkPseudoMetricSubsetSpace`, `shdPseudoMetricSubsetSpace`), preserves exact zero-set characterizations (`l2SubseqDist_eq_zero_iff`, `shd_eq_zero_iff_subset`) and same-size separation for `d₂` and `SHD` (`l2SubseqDist_eq_zero_iff_eq_of_length_eq`, `shd_eq_zero_iff_eq_of_card_eq`), and suffices without modification for Corollary 3, Lemmas 7 and 8, Algorithm 1 range-query exactness, and Algorithms 2–3. In Algorithms 4–5 (`partition_preserves_order_of_candidates`), preserving the preorder under `PseudoMetricSubsetSpace` when `|C₀| = 1` requires `0 < M.dist O_2 O_1` (or placing the unique minimum in `O_2`), whereas `S₂` supplies `0 < M.dist O_2 O_1` automatically (`partition_preserves_order_of_metricSubsetSpace`). Literal `MetricSubsetSpace` is also retained, witnessed as non-vacuous (`metricSubsetSpaceOfMetricSpace`, `exists_asymmetric_metricSubsetSpace`, `superMTree_literal_witness`), and directly supports Corollary 3 and Lemmas 7–8.

2. **Parent-distance argument order in Algorithm 1 (`main.tex:489`, `arXiv:1901.11453v1`).**
   Line 489 of Algorithm 1 prints the pruning guard as `r(Q) < d(O_p, Q) - d(O_r, O_p) - r(O_r)` while citing Lemma 8. Both Lemma 8 (`main.tex:516`) and the node structure specification (`main.tex:459, 463, 559`) use the forward parent distance `d(O_p, O_r)`. Because `d` is asymmetric, `Papers.arxiv_1901_11453.alg_ennquery_reversed_parentDist_unsound` constructs a literal `MetricSubsetSpace ℝ` in which `d(O_r, O_p) < d(O_p, O_r)` causes the printed line-489 test to prune an exact match `O_j = Q` with `r(Q) = 0`. In `SuperMTree.rangeQuery`, using the stored `e.parentDist = d(O_p, O_r)` yields full soundness and completeness (`SuperMTree.mem_rangeQuery_iff`).

3. **Promoted-pair ordering constraint when `|C₀| = 1` in Algorithm 5 (`main.tex:667-671`, `arXiv:1901.11453v1`).**
   When the minimal-element set `C₀ = { O ∈ N | ∀ O_i ∈ N, O ⊑ O_i }` has cardinality `1` (`C₀ = {m}`) and `minElements (N \ C₀)` has cardinality `≥ 2`, iterating over all unordered pairs in `C = C₀ ∪ minElements (N \ C₀)` permits choosing two candidates from `C \ C₀`, leaving `m` strictly smaller than both promoted routing objects. Restricting `admissiblePromoPairs` to pairs with `O_a ∈ C₀ ∨ O_b ∈ C₀` guarantees preorder preservation (`partition_preserves_order_of_candidates`, `partition_preserves_order_of_metricSubsetSpace`).

4. **Minor typographical clarifications in compiled TeX proofs (`arXiv:1901.11453v1`).**
   - In the proof of Proposition 4 (`main.tex:304-306`), the intermediate display omits the square root and writes `(T_i, U_{t+i})^2` for `(T_i - U_{t+i})^2`; the inequality itself holds and is proved in `l2SubseqDist_subseq_mono`.
   - In the proof of Proposition 5 (`main.tex:383`), the final line writes `DK(T, U)` where `SDK(T, U)` is intended; the full proof is formalized in `esdk_triangle` and `sdk_triangle`.
   - In the proof of Proposition 6 (`main.tex:415-416`), the definitions of `f` and `g` write the minimum values instead of nearest-neighbor elements attaining those minima; this is formalized in `exists_nearest_neighbor_map` and `shd_triangle_of_nonempty`.
   - In Algorithm 5 (`main.tex:669`), the inner quantifier prints `I ⊑ O_j` where `O ⊑ O_j` is intended (`promotionCandidates`).
