# Polyiamonds Attaining Extremal Topological Properties, Part I

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Polyiamonds Attaining Extremal Topological Properties, Part I* (compiled source `main.tex`; arXiv metadata in `SOURCE_LICENSE.txt` records the updated title *Polyiamonds Attaining Extremal Topological Properties, Part II*)
- **Author(s)**: Greg Malen, Érika Roldán
- **Copyright**: Copyright © 2019 Greg Malen, Érika Roldán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1906.08447 (`arXiv:1906.08447`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers all definitions, lemmas, corollaries, constructions, and main theorems of the compiled source paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

Foundational polyiamond combinatorics—the equilateral triangular lattice dual graph isomorphic to `SimpleGraph.hexagonalGrid`, polyiamond perimeter and internal edge counting, finite bounded complement components (holes) and hole-filling, and the Harary–Harborth (1976) minimum-perimeter theorem $p_{\min}(n) = 2\lceil (n + \sqrt{6n})/2 \rceil - n$—are developed in reusable modules under `PaperLib/Combinatorics/Grid/`:

- `PaperLib.Combinatorics.Grid.Polyiamond`: triangular lattice tiles `TriTile`, adjacency graph `triTileGraph` (with isomorphism `triTileGraphIsoHexagonalGrid`), `IsPolyiamond`, `IsNiamond`, perimeter and internal edge identities ($2b(A) + p(A) = 3|A|$, $b_{\min}(n) = n - 1$), regular hexagons $\mathrm{Hex}_k$, and hexagonal layers $L_k$.
- `PaperLib.Combinatorics.Grid.PolyiamondHoles`: complement graph `polyiamondComplGraph`, unbounded outer region, bounded hole components `polyiamondHoles`, hole count `polyiamondNumHoles`, hole-filling `filledPolyiamond`, outer/hole perimeter decomposition $p(A) = p_{\mathrm{out}}(A) + p_h(A)$, and isolated unit-hole characterization.
- `PaperLib.Combinatorics.Grid.PolyiamondHararyHarborth`: full proof of the Harary–Harborth minimum-perimeter theorem (`isLeast_polyiamondPerimeter_isNiamond`, `sInf_polyiamondPerimeter_isNiamond`) via 3-direction projection counting and the hexagonal spiral polyiamonds `hexSpiralPolyiamond`.

## Paper-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_1906_08447` and are re-exported by `Papers/arxiv_1906_08447.lean`:

| Paper Item | Module | Main Lean Declarations |
|---|---|---|
| Definition 1.1 ($f_\triangle(n)$) | `Papers/arxiv_1906_08447/Defs.lean` | `maxHoles`, `isGreatest_maxHoles` |
| Definition 1.2 ($g_\triangle(h)$) | `Papers/arxiv_1906_08447/Defs.lean` | `minTiles`, `exists_polyiamond_numHoles`, `isLeast_minTiles` |
| Eq. (3), §2.2 ($n_k + h_k = 6k^2 - 2$), Eqs. (13)–(14) | `Papers/arxiv_1906_08447/Defs.lean` | `holeSeq`, `tileSeq`, `tileSeq_add_holeSeq`, `holeSeq_succ_sub`, `tileSeq_succ_sub`, `holeSeq_add_two` |
| Eq. (10) ($b_{\min}(n), M(n, h)$) | `Papers/arxiv_1906_08447/Defs.lean` | `minInternalEdges`, `minInternalEdges_eq`, `upperBoundM`, `upperBoundM_eq` |
| Lemma 2.1 (`jumpspmin`) | `Papers/arxiv_1906_08447/Isoperimetric.lean` | `polyiamondMinPerimeter_succ_eq_add_or_sub`, `polyiamondMinPerimeter_add_le`, `polyiamondMinPerimeter_sub_one_le_add`, `polyiamondMinPerimeter_le_add_of_succ_eq_add_one`, `lemma_jumpspmin` |
| Lemma 2.2 (`LTupperbound`) | `Papers/arxiv_1906_08447/Isoperimetric.lean` | `numHoles_le_upperBoundM`, `lemma_LTupperbound` |
| Corollary 2.2.1 (`C:Mmin`) | `Papers/arxiv_1906_08447/Isoperimetric.lean` | `not_exists_isNiamond_of_upperBoundM_lt`, `minTiles_eq_of_isLeast_upperBoundM`, `minTiles_eq_of_upperBoundM_eq_and_pred_lt` |
| Lemma 2.3 (`monot`) | `Papers/arxiv_1906_08447/Isoperimetric.lean` | `upperBoundM_mono_left` |
| Section 3 evaluation of $M(n_k, h_k)$ | `Papers/arxiv_1906_08447/Isoperimetric.lean` | `polyiamondMinPerimeter_six_mul_sq_sub_two`, `polyiamondMinPerimeter_six_mul_sq_sub_three`, `upperBoundM_tileSeq_holeSeq`, `upperBoundM_tileSeq_sub_one_lt`, `isLeast_upperBoundM_tileSeq` |
| Section 3 spiral family $Spir_k$ & Lemma 3.1 (`L:howmany`) | `Papers/arxiv_1906_08447/SpiralConstruction.lean` | `spirShell`, `spirHoles`, `spirStep`, `spirPolyiamond`, `card_spirPolyiamond`, `polyiamondNumHoles_spirPolyiamond`, `lemma_howmany`, `filledPolyiamond_spirPolyiamond`, `polyiamondOuterPerimeter_spirPolyiamond`, `card_eq_one_of_mem_polyiamondHoles_spirPolyiamond`, `polyiamondInternalEdges_spirPolyiamond` |
| Section 3 connectivity & tree structure | `Papers/arxiv_1906_08447/SpiralConnectivity.lean` | `isPolyiamond_spirPolyiamond`, `isNiamond_spirPolyiamond`, `isTree_polyiamondGraph_spirPolyiamond` |
| Theorem 1.1 (`Ttremebundoexactly`) | `Papers/arxiv_1906_08447/MainTheorems.lean` | `theorem_minTiles_holeSeq`, `minTiles_numHoles_spirPolyiamond` |
| Theorem 1.2 (`T:structure`) | `Papers/arxiv_1906_08447/MainTheorems.lean` | `theorem_structure`, `filledPolyiamond_spirPolyiamond_isMinPerimeter`, `nonvacuity_k2`, `nonvacuity_k3` |
