# A Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips

Lean 4 (`v4.36.0`) formalization of Miguel Coviello Gonzalez and Marek Chrobak, *"A Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips"* (`arXiv:1908.09618`, 2019). Every mathematical definition, algorithm construction, and theoretical claim in Sections 1–5 (including the `MinMix` baseline referenced in Sections 1 and 6) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, and zero custom axioms.

## Source & Attribution

- **Title**: *A Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips*
- **Author(s)**: Miguel Coviello Gonzalez, Marek Chrobak
- **Copyright**: Copyright (c) 2019 Miguel Coviello Gonzalez, Marek Chrobak (The copyright is retained by the authors)
- **Source**: https://arxiv.org/abs/1908.09618 (`arXiv:1908.09618`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_1908_09618` and are re-exported by [`Papers/arxiv_1908_09618.lean`](Papers/arxiv_1908_09618/).

| Module | Contents |
| :--- | :--- |
| [`Dyadic.lean`](Papers/arxiv_1908_09618/Dyadic.lean) | Dyadic concentrations (`IsDyadic`, bridged to `Dyadic.toRat`), binary precision (`precision`), equal-leading-bit count (`leadingBits`, $\gamma(t)$), symmetry and bracket lemmas, and paper examples $11/256$ and $15/16$. |
| [`MixingGraph.lean`](Papers/arxiv_1908_09618/MixingGraph.lean) | 1-1 micro-mixer DAGs (`MixingGraph`), Mathlib `Digraph` view and acyclicity (`toDigraph_acyclic`), multiset configurations (`Configuration`), cut induction, affine relabeling (`relabel`), complement symmetry (`complement`), converter specifications (`IsConverter`, `converterWaste`), and the $\gamma(t) + 1$ optimal waste lower bound (`optimal_waste_lower_bound`). |
| [`Coupling.lean`](Papers/arxiv_1908_09618/Coupling.lean) | Maximal port-matching coupling `G₂ • G₁` (`couple`) with exact source/sink/mixer counts, input/output multisets, and production preservation. |
| [`StepBuilder.lean`](Papers/arxiv_1908_09618/StepBuilder.lean) | Sequential mixing-step graph builders (`identityGraph`, `addMixer`, `ofSteps`) and the `MinMix` baseline (`minMixGraph`, `minMixGraph_spec`). |
| [`Converters.lean`](Papers/arxiv_1908_09618/Converters.lean) | Pure-`ℕ` certified graph verification (`ofNatSteps`), interior-output preservation (`HasInteriorOutputs`), extender coupling (`couple_extender_spec`), and converter families $C^2_{i,j}$, $C^4_{i,j}$, and $C^3_{i,j}$ (Sections 4.1–4.2). |
| [`ConvertersOne.lean`](Papers/arxiv_1908_09618/ConvertersOne.lean) | Initial index set $\mathcal{J}^1$ (`initJ1`), **Observation 1** (`observation_one`), and converter families $C^1_{i,j}$ and $C^5_{i,j}$ (Section 4.3). |
| [`Algorithm.lean`](Papers/arxiv_1908_09618/Algorithm.lean) | Base targets $\mathcal{B}$ and base graphs $B_1$–$B_4$ (`baseGraph`), Recursive Precision Reduction (`rprGraph`, `rprTrace`), **Claim 1** (`claim_unused_converters`), **Lemma 1** (`lemma_rpr_numSinks_le`), Initial Shift converter $C_0$ (`initialShiftConverter`), full Algorithm `RPR-IS` (`rprisGraph`), and **Theorem 1** (`theorem_waste_bound`). |
| [`Complexity.lean`](Papers/arxiv_1908_09618/Complexity.lean) | Quadratic graph-size bound $O(d^2)$ (`rprGraph_numVertices_le`, `rprisGraph_numVertices_le`), linear output-sensitive running time $O(\lvert G \rvert)$ in `Cslib.Algorithms.Lean.TimeM` (`rprM_spec`, `rprisM_spec`), and concrete non-degenerate witnesses. |

## Upstream Library Reuse

- `Mathlib.Data.Dyadic.Basic` (`Dyadic.toRat`): characterizes `IsDyadic` as the exact image of Mathlib's `Dyadic` type in `ℚ` (`isDyadic_iff_exists_dyadic`).
- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`): gives the canonical directed-graph view `MixingGraph.toDigraph` and its acyclicity theorem `MixingGraph.toDigraph_acyclic`.
- `Cslib.Algorithms.Lean.TimeM` (`TimeM`): models the time-instrumented algorithms `rprM` and `rprisM` to prove the $O(\lvert G \rvert)$ running-time bound (`rprM_spec`, `rprisM_spec`).

## Formalized Results (1:1 Source Mapping)

All line references below refer to `main.tex` (`arXiv:1908.09618`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1908_09618` | Summary |
| :--- | :--- | :--- |
| §1 (L472–478): precision $d$, leading bits $\gamma$, examples $11/256$ & $15/16$ | `precision`, `leadingBits`, `leadingBits_example_eleven_over_256`, `leadingBits_example_fifteen_over_16` | Exact precision and equal-leading-bit count with symmetry under $t \mapsto 1 - t$. |
| §1 (L484–485): `MinMix` produces exact waste $d$ | `minMixGraph`, `minMixGraph_spec` | Binary-input mixing graph producing $t$ with `numMixers = precision t` and `waste = precision t`. |
| §1 (L504–508): optimal waste $\ge \gamma(t) + 1$ | `MixingGraph.optimal_waste_lower_bound` | Every binary-input mixing graph producing dyadic $t \in (0, 1)$ has $\ge \gamma(t) + 2$ sources and $\ge \gamma(t) + 1$ waste droplets. |
| §2 (L536–595): mixing graphs, coupling $G_2 \bullet G_1$, converters | `MixingGraph`, `MixingGraph.toDigraph_acyclic`, `couple`, `IsConverter`, `converterWaste` | Complete structural and algebraic theory of DAG mixing graphs, maximal matching coupling, and $(i:\alpha, j:\beta)$-converters. |
| §3 (L629–806): base graphs $\mathcal{B}$, RPR, Initial Shift $C_0$, `RPR-IS` | `IsBaseTarget`, `baseGraph_spec`, `rprGraph_correct`, `initialShiftConverter_spec`, `rprisGraph` | Base graphs for all 7 targets in $\mathcal{B}$ ($\le 3$ sinks), recursive precision reduction, Initial Shift halving network, and full `RPR-IS`. |
| §4.1 (L835–897): $(i:1/4, j:1/2)$-converters $C^2_{i,j}$ & symmetric $C^4_{i,j}$ | `converter2_spec`, `converter4_spec` | Waste $\le 1$, interior outputs, $\#0 \ge \#1$ on $C^2_{i,j}$, and linear mixer count $O(i + j)$. |
| §4.2 (L900–975): $(i:3/8, j:5/8)$-converters $C^3_{i,j}$ | `converter3_spec` | Waste $\le 1$ for $i + j \ge 3$ (waste $\le 2$ for $(1, 1)$), unique `{3:0, 2:1} → (3, 1)` & `{2:0, 3:1} → (1, 3)` property, and $O(i + j)$ mixers. |
| §4.3 **Observation 1** (L1030–1034) | `observation_one` | Lattice decomposition $(i, j) = (i', j') + \phi(-1, 3) + \psi(3, -1)$ for $(i, j) \notin \mathcal{J}^1 \cup \{(6, 1)\}$ with $(i', j') \in \mathcal{J}^1 \setminus \{(1, 1), (1, 3), (3, 2)\}$. |
| §4.3 (L978–1099): $(i:1/8, j:3/8)$-converters $C^1_{i,j}$ & symmetric $C^5_{i,j}$ | `converter1_spec`, `converter5_spec`, `converter1_1_3_numSources`, `converter5_3_1_numSources` | Waste $\le 1$ except on $\{(1,1), (1,3), (3,2), (6,1)\}$ (and symmetric pairs for $C^5$), where waste $\le 2$; $C^1_{1,3}$ and $C^5_{3,1}$ have 6 sources. |
| §5 **Claim 1** (L1217–1220) | `claim_unused_converters` | $C^1_{6,1}$, $C^1_{3,2}$, symmetric $C^5_{1,6}$, $C^5_{2,3}$, and all $C^k_{1,1}$ never appear in `rprTrace t₀`. |
| §5 **Lemma 1** (L1151–1153) & step (iii) | `rprTrace_at_most_one_waste_two`, `lemma_rpr_two_mul_numSinks_le`, `lemma_rpr_numSinks_le` | At most one waste-2 converter occurs in `rprTrace t₀`, and `rprGraph t₀` has at most $\frac{1}{2} d_0 + 3$ sinks. |
| §5 **Theorem 1** (L1129–1131) | `theorem_waste_bound_nat`, `theorem_waste_bound` | For every dyadic $t \in (0, 1)$, `rprisGraph t` has binary inputs, produces $t$, and has waste $\le \frac{1}{2}(d + \gamma) + 2$. |
| §5 (L1304–1347): $O(d^2)$ graph size & $O(\lvert G \rvert)$ running time | `rprGraph_numVertices_le`, `rprisGraph_numVertices_le`, `rprM_spec`, `rprisM_spec` | Explicit bounds $\lvert G_0 \rvert \le 18 d_0^2$, $\lvert G \rvert \le 23 d^2$, and `(rprisM t).time ≤ 8 * (rprisGraph t).numVertices`. |
| Joint-hypothesis witnesses | `witness_eleven_over_256`, `witness_rpr_seventeen_over_64`, `witness_fifteen_over_16`, `witness_observation_one` | Concrete non-degenerate instantiations verifying simultaneous satisfiability across `11/256`, `17/64`, `15/16`, and `(7, 5)`. |

## Implementation Notes

- **Explicitly verified converter and base-graph topologies**: The arXiv source tarball contains `main.tex` without the external `.pdf` figure files illustrating individual gadgets (`base_cases.pdf`, `one-fourth_one-half.pdf`, `three-eighths_five-eighths.pdf`, `one-eighth_three-eighths.pdf`, and extender diagrams). Every base graph (`B₁–B₄`), initial converter (`C²`, `C³`, `C¹`), and extender (`X₁^k`, `X₂^k`) is constructed explicitly as a concrete finite sequence of micro-mixer steps via `ofNatSteps` and kernel-verified to satisfy all input, output, waste, source-count, and interior-output specifications used in Sections 3–5.
- **Minor source conventions**: In `main.tex` Section 4.3 (L1096), the text prints `$C^1_{1,6}$` in the summary list where the surrounding construction and Section 5 (L1031, L1087, L1203, L1218) refer to `$C^1_{6,1}$`; the formalization follows the mathematically consistent `$C^1_{6,1}$` (and its symmetric counterpart `$C^5_{1,6}$`). Likewise, in the Initial Shift recurrence (Section 3, L798), the formalization implements the exact ceiling recurrence $j_z = \lceil j / 2^{\gamma - \sigma - z} \rceil$ with $j_0 = \lceil j / 2^{\gamma - \sigma} \rceil \ge 1$.
- **Experimental study (Section 6)**: Section 6 evaluates heuristic algorithms (`MinMix`, `DMRW`, `REMIA`, `GORMA`, `ILP`) empirically on simulated instances and contains no formal theorems; the deterministic `MinMix` algorithm referenced in Sections 1 and 6 is formalized in `StepBuilder.lean`.
