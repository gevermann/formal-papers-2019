# Tractable QBF by Knowledge Compilation (`lipics-stacs-2019-18`)

Complete, unconditional Lean 4 formalization of Florent Capelli and Stefan Mengel, *"Tractable QBF by Knowledge Compilation"* (LIPIcs STACS 2019), covering all 14 numbered results (Lemma 1 through Lemma 14) across 15 modular Lean files in namespace `Papers.lipics_stacs_2019_18`.

## Source & Attribution

- **Title**: *Tractable QBF by Knowledge Compilation*
- **Author(s)**: Florent Capelli, Stefan Mengel
- **Copyright**: Copyright © Florent Capelli and Stefan Mengel (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2019-18`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2019.18; LIPIcs STACS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All 14 numbered theorems, lemmas, propositions, observations, and corollaries are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

## Theorem Mapping

Every numbered result in the paper maps to verified public declarations in `Papers.lipics_stacs_2019_18`:

| Paper Item | Description | Lean Module | Key Declarations (`Papers.lipics_stacs_2019_18.*`) |
| --- | --- | --- | --- |
| **Lemma 1** | Existential/universal projection on complete OBDDs of width `w` yields width `≤ 2^w` | `OBDD.lean` | `CompleteOBDD.forget`, `CompleteOBDD.eval_forget`, `CompleteOBDD.width_forget_le`, `CompleteOBDD.varSet_forget`, `CompleteOBDD.eval_forgetAll`, `CompleteOBDD.width_forgetAll_le` |
| **Corollary 2** | Compilation of bounded primal pathwidth CNFs and QBFs into complete OBDDs of width `≤ iterExp ℓ (2^(k+1))` | `PathwidthOBDD.lean` | `compilePathwidthOBDD`, `eval_compilePathwidthOBDD`, `width_compilePathwidthOBDD_le`, `compileQBF_of_pathwidth`, `eval_compileQBF_of_pathwidth`, `width_compileQBF_of_pathwidth_le` |
| **Observation 3** | Size bound `size ≤ maxBagSize * numNodes` and deduplication `size ≤ w^3 * |T|` for complete structured DNNFs | `StructuredDNNF.lean` | `StructuredLayers.size_le_maxBagSize_mul_numNodes`, `CompleteStructuredDNNF.dedup`, `CompleteStructuredDNNF.eval_dedup`, `CompleteStructuredDNNF.width_dedup`, `CompleteStructuredDNNF.isDeterministic_dedup`, `CompleteStructuredDNNF.size_dedup_le` |
| **Lemma 4** | Elimination of constant leaves in a complete structured DNNF preserving semantics, determinism, and width | `ConstantElimination.lean` | `CompleteStructuredDNNF.elimConstants`, `CompleteStructuredDNNF.eval_elimConstants`, `CompleteStructuredDNNF.isDeterministic_elimConstants`, `CompleteStructuredDNNF.width_elimConstants_le`, `CompleteStructuredDNNF.vars_elimConstants`, `CompleteStructuredDNNF.isNonExtended_elimConstants` |
| **Theorem 5** | Existential projection and negated existential projection on complete structured DNNFs of width `w` give deterministic circuits of width `≤ 2^w` (and deduplicated size `≤ 2^(3w) * |T|`), plus iterative block elimination | `QuantifierElimination.lean` | `CompleteStructuredDNNF.projectExists`, `CompleteStructuredDNNF.eval_projectExists`, `CompleteStructuredDNNF.width_projectExists_le`, `CompleteStructuredDNNF.isDeterministic_projectExists`, `CompleteStructuredDNNF.eval_projectNotExists`, `CompleteStructuredDNNF.width_projectNotExists_le`, `CompleteStructuredDNNF.isDeterministic_projectNotExists`, `exists_projected_dnnf_pair`, `CompleteStructuredDNNF.size_dedup_projectExists_le`, `elimBlocks`, `eval_elimBlocks`, `width_elimBlocks_le`, `isDeterministic_elimBlocks` |
| **Lemma 6** | Compositionality of shapes across internal vtree nodes (`shape(u) = shape(u_l) ⋈ shape(u_r)`) | `QuantifierElimination.lean` | `shapeOf`, `joinShapes`, `joinShapes_eq`, `joinShapes_piecewise` |
| **Theorem 7** | Compilation of a CNF of primal treewidth `≤ k` into a deterministic complete structured DNNF of width `≤ 2^(k+1)` | `TreewidthQBF.lean` | `compileTreewidthDNNF`, `eval_compileTreewidthDNNF`, `isDeterministic_compileTreewidthDNNF`, `width_compileTreewidthDNNF_le`, `vars_compileTreewidthDNNF_subset`, `isNonExtended_compileTreewidthDNNF` |
| **Proposition 8** | Incidence treewidth `≤ k` CNF transformation to an existentially equivalent 3-CNF of primal treewidth `≤ 4k + 3` | `TseitinTreewidth.lean` | `tseitinIncidenceToPrimal` (supported by `binarizeTD` in `BinarizeTreeDecomp.lean`) |
| **Corollary 9** | Existential compilation of a CNF of incidence treewidth `≤ k` into a deterministic complete structured DNNF of width `≤ 2^(4k+4)` | `IncidenceTreewidthQBF.lean` | `compileIncidenceTreewidthDNNF` |
| **Theorem 10** | Compilation of a well-formed QBF with `ℓ ≥ 1` quantifier blocks and incidence treewidth `≤ k` into a deterministic complete structured DNNF of width `≤ iterExp (ℓ + 1) (4k + 4)` | `IncidenceTreewidthQBF.lean` | `compileQBF_of_incidenceTreewidth`, `eval_compileQBF_of_incidenceTreewidth`, `isDeterministic_compileQBF_of_incidenceTreewidth`, `width_compileQBF_of_incidenceTreewidth_le`, `vars_compileQBF_of_incidenceTreewidth_subset`, `isNonExtended_compileQBF_of_incidenceTreewidth` |
| **Corollary 11** | Exact model counting for bounded incidence treewidth QBFs via bottom-up deterministic counting | `IncidenceTreewidthQBF.lean` | `modelCount_compileQBF_of_incidenceTreewidth` (building on `CompleteStructuredDNNF.modelCountOn_eq_card` in `QuantifierElimination.lean`) |
| **Theorem 12** | Compilation and model counting for QBFs of bounded signed incidence cliquewidth `k` into deterministic complete structured DNNFs of width `≤ iterExp (F.alternation + 1) (3 * k)` | `CliqueWidthQBF.lean` | `HasSignedIncidenceCliqueWidthLe`, `compileQBF_of_signedCliqueWidth`, `eval_compileQBF_of_signedCliqueWidth`, `isDeterministic_compileQBF_of_signedCliqueWidth`, `width_compileQBF_of_signedCliqueWidth_le`, `modelCount_compileQBF_of_signedCliqueWidth` |
| **Lemma 13** | Necessity of completeness for OBDDs: a family of width-`≤ 3` non-complete OBDDs (`WeakOBDD`) on `O(n)` variables whose universal/existential projection requires DNNFs of size `≥ 2^(n/51)` | `LowerBoundDNNF.lean` | `cnfToWeakOBDD`, `weakWidth_cnfToWeakOBDD_le`, `forall_eval_cnfToWeakOBDD_iff`, `lemma13_weakWidth_obdd_dnnf_lowerBound` (supported by `ExpanderCycleSpace.lean`) |
| **Lemma 14** | Necessity of structuredness: a family of constant-width (`≤ 12`), `O(n^2)`-size read-once layered FBDDs (`LayeredFBDD`) on `n^2 + 1` variables whose single-variable existential projection requires deterministic DNNFs (`d-DNNF`) of size `2^Ω(n)` | `LowerBoundDetDNNF.lean` | `detDNNF_size_ge_sauerhoffS`, `lemma14_layeredFBDD_detDNNF_lowerBound` (supported by `nnf_exists_disjoint_balanced_partition` and `sauerhoffFBDD` in `SauerhoffFBDD.lean`) |

## Module Architecture & Upstream Reuse

The formalization builds directly on Mathlib, Cslib, and CslibFrontier carriers rather than re-defining standard structures:

- `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.QBF` — CNF formulas, clauses, literals, and QBF evaluation (`Preliminaries.lean`).
- `Cslib.Combinatorics.Graph.Treewidth` (`SimpleGraph.TreeDecomposition`, `HasTreewidthLe`, `HasPathwidthLe`) — treewidth and pathwidth decompositions (`Preliminaries.lean`, `PathwidthOBDD.lean`, `TreewidthQBF.lean`, `BinarizeTreeDecomp.lean`, `TseitinTreewidth.lean`, `IncidenceTreewidthQBF.lean`).
- `Cslib.BranchingPrograms.BranchingProgram`, `ReadOnceProgram` — branching programs and read-once FBDDs (`OBDD.lean`, `SauerhoffFBDD.lean`, `LowerBoundDetDNNF.lean`).
- `Cslib.Circuits.NNF`, `Cslib.Circuits.NNF.IsDecomposable`, `IsDeterministic`, `exists_balanced_rectangle_cover` (`CslibFrontier.Computability.Circuit.NNF.*`) — general DNNFs, d-DNNFs, and balanced rectangle covers (`StructuredDNNF.lean`, `LowerBoundDNNF.lean`, `SauerhoffFBDD.lean`, `LowerBoundDetDNNF.lean`).
- `Cslib.RotationMap`, `exists_expander_family` (`CslibFrontier.Combinatorics.Graph.Expander.*`) — explicit spectral expander multigraphs for the Tseitin lower bound (`ExpanderCycleSpace.lean`, `LowerBoundDNNF.lean`).

## Formalization Notes

1. **Constant-leaf elimination edge case (Lemma 4):** An extended vtree `ExtVtree ι` whose variable set has cardinality `≤ 1` cannot in general be rewritten into a non-extended vtree without `.constLeaf` nodes: when `vars = ∅`, a constant leaf is needed to represent a constant Boolean function, and when `vars = {x}`, constant functions (such as `x ∨ ¬x` or `0`) also cannot be represented on a single `.leaf x` without `.constLeaf`. Accordingly, `CompleteStructuredDNNF.isNonExtended_elimConstants` establishes that eliminating constant leaves removes all `.constLeaf` nodes whenever `2 ≤ D.vtree.vars.card` (and preserves semantics, determinism, variable set, and width for all `D`, including the `|vars| ≤ 1` cases).
2. **Selector-spine terminal branch in Lemma 13:** In the construction converting a CNF `φ` into a constant-weak-width non-complete OBDD `D(z, x)` (Section 6.1, Figure 5), setting all selector variables `z_1 = … = z_m = 1` exits the selector spine directly to the `1`-sink rather than evaluating a clause. Thus `∀ z, D(z, x) = 1 ↔ φ(x) = 1` holds unconditionally (matching Figure 5), whereas the literal formula `(⋀ z_j → 0)` would instead make `∀ z, D(z, x)` identically false; negating `D` yields `¬ ∃ z, (¬ D)(z, x) ↔ φ(x)`, giving the exact `WeakOBDD` witness in `lemma13_weakWidth_obdd_dnnf_lowerBound` with `weakWidth ≤ 3` and explicit exponential DNNF size bound `≥ 2^(n / 51)`.
3. **Unconditional explicit constants in Lemmas 13 & 14:** Rather than invoking external asymptotic citations for Bova–Capelli–Mengel–Slivovsky (2016) or Sauerhoff (2003), both exponential lower bounds are proved unconditionally from first principles in Lean 4:
   - Lemma 13 constructs an explicit bounded-degree spectral expander from `Cslib.exists_expander_family` (via rotation-map squaring to achieve spectral expansion `≤ 1/200`), formalizes the binary cycle-space rank bounds (`ExpanderCycleSpace.lean`) and variable-splitting Tseitin CNF encoding (`LowerBoundDNNF.lean`), and proves the balanced-rectangle density bound `2^(-n/51)`.
   - Lemma 14 proves the exact pairwise-disjoint balanced-rectangle partition theorem for `d-DNNF`s (`nnf_exists_disjoint_balanced_partition` in `SauerhoffFBDD.lean`), constructs Sauerhoff's width-`12` read-once `LayeredFBDD` for `S'(x, X)`, and proves the discrepancy/character-sum lower bound for `S(X) = R_3(X) ∨ C_3(X)` directly using a 3-valued real test function (`LowerBoundDetDNNF.lean`), yielding an explicit exponential lower bound `(1 / 12) * (10 / 9) ^ (n / 24)` for all `600 ≤ n` (`detDNNF_size_ge_sauerhoffS`).
