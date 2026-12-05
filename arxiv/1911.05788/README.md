# Computing Equilibria in Binary Networked Public Goods Games (`arXiv:1911.05788`)

Lean 4 (`v4.36.0`) formalization of all compiled mathematical definitions, counterexamples, algorithms, and complexity theorems in *Computing Equilibria in Binary Networked Public Goods Games* (`arXiv:1911.05788`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computing Equilibria in Binary Networked Public Goods Games*
- **Author(s)**: Sixie Yu, Kai Zhou, P. Jeffrey Brantingham, Yevgeniy Vorobeychik
- **Copyright**: Copyright © 2019 Sixie Yu, Kai Zhou, P. Jeffrey Brantingham, Yevgeniy Vorobeychik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.05788 (`arXiv:1911.05788`, v3); arXiv:1911.05788
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_1911_05788` and are re-exported by [Papers/arxiv_1911_05788.lean](Papers/arxiv_1911_05788/):

- [Defs.lean](Papers/arxiv_1911_05788/Defs.lean): BNPG model (`BNPG`), utility (Eq. (1)), finite-difference best-response condition (Eq. (2)), homogeneous and fully homogeneous games, pure-strategy Nash equilibria (Definition 2.1), trivial/non-trivial PSNE (Definition 3.1), approximate `ε`-PSNE (Definition 3.2), `maxEpsilon` (Appendix A.1), and bridges to `Cslib.GameTheory.GraphicalGame` and `Cslib.GameTheory.CostGame`.
- [Examples.lean](Papers/arxiv_1911_05788/Examples.lean): explicit non-existence counterexamples from Section 3 (2-player heterogeneous BNPG on `K₂`) and Section 4.1 (3-player homogeneous BNPG on `P₃`).
- [CompleteGraph.lean](Papers/arxiv_1911_05788/CompleteGraph.lean): Section 3.1 complete-graph PSNE characterization (Proposition 3.2), exact `O(n²)` solver (`completeGraphSolve`), and Section 4 homogeneous complete-graph social-welfare optimality.
- [TreePSNE.lean](Papers/arxiv_1911_05788/TreePSNE.lean): Section 3.2 two-pass dynamic-programming algorithm `treePSNE` on trees (Theorem 3.3), soundness, completeness, linear work bound `≤ 18|E| + 5|V|` (implying `O(d_max |V| + |E|)`), and a 4-vertex tree non-vacuity witness.
- [ComplexityCommon.lean](Papers/arxiv_1911_05788/ComplexityCommon.lean): finite integer externality tables (`isNonDecreasing`, `evalTable`), symmetric loop-free adjacency predicates (`edgeAdjBool`), independent-set utilities, and polynomial-time computability certificates.
- [HeteroComplexity.lean](Papers/arxiv_1911_05788/HeteroComplexity.lean): Section 3 NP-completeness of PSNE existence in heterogeneous BNPGs (Theorem 3.1) via polynomial-time Karp reduction from `Cslib.Complexity.IndependentSet`.
- [HomoComplexity.lean](Papers/arxiv_1911_05788/HomoComplexity.lean): Section 4.1 NP-completeness of non-trivial PSNE existence in homogeneous BNPGs (Theorem 4.1) via polynomial-time Karp reduction from `Cslib.Complexity.IndependentSet`.

## Correspondence with `main.tex`

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1911_05788.*`) | Notes |
| :--- | :--- | :--- |
| Section 2 model, Eq. (1) (`main.tex:191-206`) | `BNPG`, `BNPG.investingNeighbors`, `BNPG.localUtility`, `BNPG.utility` | Bridged to `Cslib.GameTheory.GraphicalGame` (`toGraphicalGame`) and `Cslib.GameTheory.CostGame` (`toCostGame`). |
| Eq. (2) (`main.tex:211-215`) | `BNPG.deltaExternality`, `BNPG.invest_ge_notInvest_iff`, `BNPG.isPSNE_iff_delta` | Exact finite-difference best-response characterization. |
| Homogeneous & fully homogeneous (`main.tex:221-222`) | `BNPG.IsHomogeneous`, `BNPG.IsFullyHomogeneous` | Uniform externality `g_i = g` (and uniform cost `c_i = c`). |
| Definition 2.1: PSNE (`main.tex:229-232`) | `BNPG.IsPSNE`, `BNPG.isPSNE_iff_toCostGame_isPureNash` | Equivalent to `Cslib.GameTheory.CostGame.IsPureNash`. |
| Section 3 2-player no-PSNE example (`main.tex:246-250`) | `twoPlayerNoPSNE`, `twoPlayerNoPSNE_not_exists_psne`, `exists_heterogeneous_no_psne` | Parameterized over `0 < ε ≤ min c_A c_B`. |
| Theorem 3.1 (`main.tex:254-302`) | `HeteroBNPGPSNE`, `heteroBNPGPSNE_npComplete`, `heteroBNPGPSNE_nonvacuity` | `Cslib.Complexity.NPComplete encHeteroBNPG HeteroBNPGPSNE` via reduction from `IndependentSet`. |
| Section 3.1 sets `I₊(k)`, `I₋(k)` & Def. 3.1 (`main.tex:314-324`) | `BNPG.alwaysInvestSet`, `BNPG.neverInvestSet`, `BNPG.indifferentSet`, `IsTrivialProfile`, `BNPG.IsTrivialPSNE`, `BNPG.IsNonTrivialPSNE` | Cardinality equivalence `isNonTrivialPSNE_iff_card`. |
| Proposition 3.2 (`main.tex:331-353`) | `BNPG.completeGraph_exists_nonTrivialPSNE_card_iff`, `BNPG.completeGraph_not_exists_psne_of_gap`, `proposition_completeGraph_nonvacuity` | Exact characterization of `k`-investor non-trivial PSNE on `K_n`. |
| Section 3.1 `O(n²)` complete-graph algorithm (`main.tex:355-358`) | `completeGraphSolve`, `completeGraphSolve_spec` | Decides PSNE existence, returns a witness PSNE when one exists, in `≤ 2n² + 2n` steps. |
| Theorem 3.3 (`main.tex:372-499`) | `treePSNE`, `treePSNE_spec`, `treePSNE_nonvacuity` | Two-pass DP on finite trees: soundness, completeness, work `≤ 18|E| + 5|V|` (`≤ 18(d_max |V| + |E|)` for `|V| ≥ 2`). |
| Definition 3.2 & Appendix A.1 (`main.tex:509-515, 833-868`) | `BNPG.IsApproxPSNE`, `BNPG.maxEpsilon`, `BNPG.isApproxPSNE_iff_maxEpsilon_le` | Exact `ε`-PSNE definition and unilateral deviation bound. |
| Section 4 complete-graph welfare (`main.tex:635`) | `BNPG.completeGraph_homogeneous_socialWelfare_eq`, `BNPG.completeGraph_homogeneous_optimal_k_psne` | Social welfare identity and optimal `k`-investor PSNE on `K_n` for homogeneous BNPGs. |
| Section 4.1 3-player homogeneous no-PSNE example (`main.tex:640-645`) | `threePlayerHomogeneousNoPSNE`, `threePlayerHomogeneousNoPSNE_isHomogeneous`, `threePlayerHomogeneousNoPSNE_not_exists_psne` | Homogeneous path `P₃` with costs `(1, 2, 3)` and no PSNE. |
| Theorem 4.1 (`main.tex:653-656`) | `HomogeneousBNPGNonTrivialPSNE`, `homogeneousBNPGNonTrivialPSNE_npComplete`, `homogeneousBNPGNonTrivialPSNE_nonvacuity` | `Cslib.Complexity.NPComplete encHomogeneousBNPG HomogeneousBNPGNonTrivialPSNE` via reduction from `IndependentSet`. |

## Scope Notes

- Every compiled mathematical definition, counterexample, proposition, and theorem in `main.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In the source preprint (`main.tex`), Subsections 4.2 (*Games on Complete Graphs*) and 4.3 (*Fully Homogeneous BNPG*) contain only empty section headers without compiled statements or proofs (line 651 references an omitted theorem label `th:fully-homo-hard`), and Section 3.3 / Section 5 describe empirical heuristics (`Algorithm 1` / `Asynchronous-BR` / `Evolve`) and experimental evaluations without theoretical theorem statements.
- Upstream libraries reused directly include `Mathlib.Combinatorics.SimpleGraph.*`, `CslibFrontier.GameTheory.Graphical.Basic`, `CslibFrontier.GameTheory.Strategic.Basic`, `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide`, `CslibFrontier.Computability.Complexity.Problems.IndependentSet`, `CslibFrontier.Computability.Complexity.Reduction`, and `CslibFrontier.Computability.Machines.Turing.MultiTape.*`.

## Formalization Notes

- In `main.tex`, Theorem 4.1 is stated by reference to the omitted fully-homogeneous hardness theorem; `HomoComplexity.lean` supplies a complete self-contained proof of NP-completeness for non-trivial PSNE existence in homogeneous BNPGs via a polynomial-time Karp reduction from `Cslib.Complexity.IndependentSet`.
