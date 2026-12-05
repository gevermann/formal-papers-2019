# Efficient Algorithms for Geometric Partial Matching (`arXiv:1903.09358`)

Lean 4 (`v4.36.0`) formalization of **Efficient Algorithms for Geometric Partial Matching** by Pankaj K. Agarwal, Hsien-Chih Chang, and Allen Xiao (`arXiv:1903.09358`). Every compiled definition, lemma, corollary, and theorem in `main.tex` (Sections 1–4) is formalized and proved without `sorry` strictly under standard Lean axioms, together with unconditional non-degenerate planar witnesses (`Witnesses.lean`) and a sharp Case-1 repair for Lemma 3.4(ii) documented in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Efficient Algorithms for Geometric Partial Matching*
- **Author(s)**: Pankaj K. Agarwal, Hsien-Chih Chang, Allen Xiao
- **Copyright**: Copyright © 2019 Pankaj K. Agarwal, Hsien-Chih Chang, Allen Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.09358 (`arXiv:1903.09358`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_1903_09358` and are exported through `Papers/arxiv_1903_09358.lean`.

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1903_09358.*`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Theorem 1.1 (`theorem:hung`, L348–L353) | `theorem_hung` | `Hungarian.lean` | Exact min-cost size-$k$ planar partial matching in $O((n + k^2)(\log n)^d)$ via dynamic BCP with rewinding |
| Theorem 1.2 (`theorem:gmcm`, L371–L377) | `theorem_gmcm` | `CostScalingAlg.lean` | $(1 + \varepsilon)$-approximate min-cost size-$k$ planar partial matching in $O((n + k\sqrt{k})(\log n)^{d+2}\log(1/\varepsilon))$ |
| Theorem 1.3 (`theorem:orlin`, L391–L397) | `theorem_orlin` | `Transportation.lean` | Optimal planar transportation map in $O(\min(n^2, r n^{3/2})(\log n)^{d+1})$ for $\lvert A \rvert = r \le n = \lvert B \rvert$ |
| Lemma 3.1 (`lemma:supp_size`, L658–L665) | `lemma_supp_size_circulation`, `lemma_supp_size_pseudoflow` | `CostScalingBasic.lean` | Support cardinality $\lvert \mathrm{supp}(g) \rvert = 3k$ for circulations and $\le 3k + 3\,\mathrm{excess}(f)$ for pseudoflows |
| Lemma 3.2 (`lemma:eps_opt_preserve`, L743–L748) | `lemma_eps_opt_preserve` | `CostScalingBasic.lean` | Augmenting a $\theta$-optimal pseudoflow by an admissible residual pseudoflow preserves $\theta$-optimality |
| Lemma 3.3 (`lemma:goldberg_cost_add`, L753–L758) | `lemma_goldberg_cost_add` | `CostScalingBasic.lean` | Any $\theta$-optimal integer circulation satisfies $\mathrm{cost}(f) \le \mathrm{cost}(f^*) + 6k\theta$ |
| Lemma 3.4(i) (`lemma:starting_scale`, L798–L807) | `lemma_starting_scale_findIdx` | `ScaleScan.lean` | Exact computation of the threshold MST index $i^*$ in $O(n \log n)$ Union-Find operations |
| Lemma 3.4(ii) (`lemma:starting_scale`, L798–L809) | `lemma_starting_scale_bounds`, `lemma_starting_scale_literal_upper_false` | `ScaleEstimate.lean` | Lower bound $c(e_{i^*}) \le \mathrm{cost}(f^*)$ and repaired upper bound $\mathrm{cost}(f^*) \le k \cdot k^q c(e_{i^*})$ (see Formalization Notes) |
| Lemma 3.4(iii) (`lemma:starting_scale`, L798–L814) | `lemma_starting_scale_theta_optimal` | `ScaleEstimate.lean` | Existence of a $\overline{\theta}$-optimal size-$k$ circulation with respect to the zero potential |
| Corollary 3.5 (`corollary:goldberg_approx`, L820–L825) | `corollary_goldberg_approx` | `ScaleEstimate.lean` | Any $\underline{\theta}$-optimal circulation ($\underline{\theta} = \frac{\varepsilon}{6k} c(e_{i^*})$) is $(1 + \varepsilon)$-approximate |
| Lemma 3.6 (`lemma:refine_iters`, L913–L920) | `lemma_refine_iters` | `CostScalingRefine.lean` | `Refine` terminates in at most $46\lfloor\sqrt{k}\rfloor + 51 = O(\sqrt{k})$ iterations per scale |
| Lemma 3.7 (`lemma:cost_scale_count`, L1108–L1112) | `lemma_cost_scale_count` | `CostScalingRefine.lean` | Alive vertex count $\le 30k + 2$, residual support $\le 24k$, and incident/status-changed vertices $\le 48k$ |
| Lemma 3.8 (`lemma:refine_iter_time`, L1118–L1122) | `lemma_refine_iter_time` | `CostScalingBlock.lean` | $O((r+n)B)$ preprocessing and $O(k(B + \log(r+n+2)))$ per `Refine` iteration via 4 dynamic BCP structures |
| Lemma 4.1 (`lemma:supp_acyclic`, L1199–L1202) | `lemma_supp_acyclic`, `lemma_supp_acyclic_subset` | `OrlinCore.lean` | Prioritizing support-edge relaxations during Hungarian search keeps the flow support acyclic |
| Lemma 4.2 (Section 4, L1285–L1288) | `lemma_orlin_search_time` | `OrlinStar.lean` | For $r \le \sqrt{n}$, star-decomposed Hungarian search takes $\le r+1$ steps and $O(r\sqrt{n}\,B)$ time |
| Lemma 4.3 (Section 4, L1300–L1302) | `lemma_orlin_search_amortized` | `OrlinStarUpdate.lean` | For $r \le \sqrt{n}$, search, augmentation, lazy star reclassification, and rewinding take $O(r\sqrt{n}\,B)$ amortized time |

## Formalization Notes

- **Lemma 3.4(ii) (`lemma:starting_scale`, `main.tex:798-815`, `arXiv:1903.09358`)**: The source states $\mathrm{cost}(f^*) \le \overline{\theta} \coloneqq n^q c(e_{i^*})$ alongside $c(e_{i^*}) \le \mathrm{cost}(f^*)$ and Lemma 3.4(iii) ($\overline{\theta}$-optimality with respect to $\pi = 0$). While each individual edge of an intra-cluster matching in $T_{i^*}$ has cost at most $k^q c(e_{i^*}) \le n^q c(e_{i^*})$ (which is all that is required for Lemma 3.4(iii), Corollary 3.5, and Theorem 1.2), summing over $k$ matched edges incurs an additional factor of $k$.
  - **Compiling counterexample**: `Papers.arxiv_1903_09358.lemma_starting_scale_literal_upper_false` (`ScaleEstimate.lean`, proved strictly under standard Lean axioms) exhibits, for every $p \in \mathbb{N}_+$, $q = 1$, $k = 3$, and planar collinear sets $A = \{(0,0),(1,0),(2,0)\}$, $B = \{(3,0),(4,0),(5,0)\}$, an MST $T$ whose $5$ edges all have weight $1$, giving $i^* = 5$ and $c(e_{i^*}) = 1$, while every size-$3$ partial matching has cost $9 > 3^1 \cdot 1$ (for $n = \max(\lvert A \rvert, \lvert B \rvert) = 3$) and $9 > 6^1 \cdot 1$ (for $n = \lvert A \cup B \rvert = 6$).
  - **Sharp repair and downstream preservation**: `Papers.arxiv_1903_09358.lemma_starting_scale_bounds` proves the sharp bound $c(e_{i^*}) \le \mathrm{cost}(f^*) \le k \cdot k^q c(e_{i^*})$ (attained with equality on the counterexample) together with the per-edge bound $c(e) \le k^q c(e_{i^*})$. Both Lemma 3.4(iii) (`lemma_starting_scale_theta_optimal`), Corollary 3.5 (`corollary_goldberg_approx`), and Theorem 1.2 (`theorem_gmcm`) hold verbatim and are proved in full.

## Architecture & Upstream Reuse

The formalization builds directly on canonical Mathlib and Cslib / CslibFrontier abstractions rather than reimplementing foundational definitions:

- **Planar geometry & asymptotics (`Mathlib`)**: `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), $L_p$-norms `WithLp.toLp` (`Mathlib.Analysis.Normed.Lp.PiLp`), `SimpleGraph.IsMST` and `SimpleGraph.IsAcyclic` (`Mathlib.Combinatorics.SimpleGraph.*`), and `Asymptotics.IsBigO`.
- **Matchings & cost-certified data-structure clients (`Cslib`, `CslibFrontier`)**: `Cslib.Algorithms.Lean.MaxFlow.IsMatching` and `matchingCost` (`CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching`), `Cslib.DataStructure.StateTransitionSpec` and `CostHoare` (`CslibFrontier.DataStructure.StateTransition.*`), and path-compressed `UnionFind` (`CslibFrontier.DataStructure.UnionFind`).

### Module Layout

- `Papers/arxiv_1903_09358.lean`: Top-level umbrella re-exporting all 26 submodules.
- `Defs.lean`: Planar $L_p^q$ costs, partial matchings, transportation problem (`SupplyDemand`, `TransportMap`, `IsOptimalTransportMap`), and `multiBcpSpec` / `multiBcpCharge`.
- `Hungarian.lean`: Section 2 dynamic-BCP Hungarian algorithm with rewinding and Theorem 1.1 (`theorem_hung`).
- `CostScalingBasic.lean`: Unit-capacity flow network $N$, residual network $N_f$, $\theta$-optimality, and Lemmas 3.1–3.3.
- `ScaleScan.lean`, `ScaleEstimate.lean`: MST scan via Union-Find (Lemma 3.4(i)), sharp cost estimation & counterexample (Lemma 3.4(ii)), initial $\overline{\theta}$-optimal circulation (Lemma 3.4(iii)), and Corollary 3.5.
- `CostScalingRefine.lean`: Abstract `RefineStepSpec`, $O(\sqrt{k})$ iteration bound (Lemma 3.6), alive/support counts (Lemma 3.7), and dead-node potential recovery.
- `CostScalingBcp.lean`, `CostScalingQuery.lean`, `CostScalingSearch.lean`: Four-BCP alignment, crossing queries, rewinding, and Hungarian search for `Refine`.
- `CostScalingBlockCore.lean`, `CostScalingBlockOps.lean`, `CostScalingBlockSync.lean`, `CostScalingBlockOne.lean`, `CostScalingBlock.lean`: Blocking-flow DFS over 4 BCP structures and Lemma 3.8 (`lemma_refine_iter_time`).
- `CostScalingAlg.lean`: Complete cost-scaling algorithm and Theorem 1.2 (`theorem_gmcm`).
- `OrlinCore.lean`, `OrlinScale.lean`, `OrlinTrace.lean`, `OrlinAugBound.lean`: Acyclic support lemma (Lemma 4.1), edge contraction, exact transport recovery, and strongly polynomial $O(n \log n)$ scale/augmentation bounds.
- `OrlinSearchCore.lean`, `OrlinStarBcp.lean`, `OrlinStar.lean`, `OrlinStarUpdate.lean`: Alive/star decomposition, heavy/light lazy reclassification, and Lemmas 4.2–4.3.
- `OrlinDriver.lean`, `Transportation.lean`: Generic Orlin scaling engine, star-BCP and single-BCP instantiations, unified `orlinTransport`, and Theorem 1.3 (`theorem_orlin`).
- `Witnesses.lean`: Unconditional non-degenerate planar witnesses exercising Theorems 1.1–1.3 and key lemmas on concrete planar point sets and supply-demand instances.
