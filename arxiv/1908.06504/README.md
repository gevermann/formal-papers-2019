# Graphs with Large Total Angular Resolution (`arXiv:1908.06504`)

Lean 4 formalization of every compiled definition, observation, lemma, corollary, tightness construction, and theorem in *Graphs with large total angular resolution* (`arXiv:1908.06504`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Graphs with large total angular resolution*
- **Author(s)**: Oswin Aichholzer, Matias Korman, Yoshio Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber
- **Copyright**: Copyright © 2019 Oswin Aichholzer, Matias Korman, Yoshio Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.06504 (`arXiv:1908.06504`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The formalization exports all declarations inside `namespace Papers.arxiv_1908_06504` via `Papers/arxiv_1908_06504.lean`.

- **Straight-line & plane graph drawings**: built directly on Mathlib's `SimpleGraph`, `InnerProductGeometry.angle`, `openSegment`, and `PaperLib.Topology.JordanCurve.PlanarGraph.Basic` (`SimpleGraph.IsPlanarDrawing` with `Path.segment`).
- **Combinatorial plane topology & Euler's formula**: built directly on `CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem` (`RotationSystem`, `PlanarEmbedding`, `euler_formula`) and `CslibFrontier.Foundations.Geometry.Polygonal` (`PolygonalDrawing`, `Realizes`, `AngleOrder`).
- **NP-hardness complexity framework**: built directly on `CslibFrontier.Computability.Complexity.Problems.EUThreeSAT` (`EUThreeSAT`, `EUThreeSAT_npHard`), `CslibFrontier.Computability.Complexity.Problems.Graph` (`Cslib.Complexity.Graph`, `encGraph`), and multi-tape polynomial-time computability (`ComputableInPolyTime`, `PolyTimeReducible`, `NPHard`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Straight-line/plane drawings, `AR`/`CR`/`TAR`, `graphTAR`, invariance, `K_3` & degree-6 bounds |
| `Planarization.lean` | Crossing planarization `P(D)`, degree-4 crossing vertices, vertex/edge counts, `TAR(P(D)) ≥ TAR(D)` |
| `RotationBridge.lean` | Clockwise rotation system realization, Euler's formula, unbounded cell size `k`, face excess identity |
| `EulerBound.lean` | Lemma 1 (`m ≤ 2n - 2 - ⌈k/2⌉`), `m ≤ 2n - 4` corollary, Appendix D disconnected lemma |
| `SimplePolygon.lean` | Simple CCW polygons, `ccwAngle`, ray-casting `polyParity`, interior sector germs |
| `PolygonBarycentric.lean` | Segment parity and open-segment interior characterization |
| `PolygonAngles.lean` | Simple polygon interior angle sum `(p - 2)π` |
| `InnerDegree.lean` | Observation 1 (`∑ d'_i ≤ 2p - 7`), `k = 4` classification, Lemma 2 (`m ≤ 2n - 5`) |
| `Exceptions.lean` | Concrete graphs `E0–E9`, exception predicates, degree bounds, 6-gon parity XOR identities |
| `OuterFive.lean` | Complete `k = 5` plane classification (`E4`, `E5`, `E6`, or `m ≤ 2n - 6`) |
| `OuterSixHelpers.lean` | Shared `k = 6` cycle rotation, ear/split subcycles, star-killer lemmas, `IsE9CrossingSixGon` |
| `OuterSixP3.lean` | Chordless `6`-gon inner `P_3` classification (`E9a` / `E9b`) |
| `OuterSixChords.lean` | Chorded `6`-gon classification (`E1`, `E3`, `E7`, or `m ≤ 2n - 6`) |
| `OuterSix.lean` | Complete `k = 6` plane classification (`E1`, `E3`, `E7`, `E8`, `E9`, or `m ≤ 2n - 6`) |
| `MainTheorem.lean` | Lemma 3, Appendix C crossing lemma on `E9`, and Theorem 1 (`m ≤ 2n - 6` outside `E0–E9`) |
| `Witnesses.lean` | Tightness family (`n = 8k`, `m = 2n - 6`, `TAR > 60°`) and `E9a`/`E9b` non-vacuity drawings |
| `HardnessConstruction.lean` | `HasTARGeSixty`, computable reduction `euThreeSATToTARGraph`, polynomial-time proof |
| `HardnessRigidity.lean` | Equilateral-triangle rigidity of the 3-sided frame and clause stack under `TAR ≥ 60°` |
| `HardnessReverse.lean` | Variable gadget rigidity and soundness (`tarGraphCore φ ∈ HasTARGeSixty → φ.Satisfiable`) |
| `HardnessGrid.lean` | 3-direction `{0°, +60°, -60°}` triangular-grid criterion `tar_ge_pi_div_three_of_grid3` |
| `HardnessForwardDefs.lean` | Decoded `FwdVert` tags, scales, routing, explicit `(L₁, L₂)` coordinates, `YBucket` & `fvVarAB` APIs |
| `HardnessForwardCoords.lean` | Horizontal `YBucket` separation, local variable-gadget coordinates, and injectivity of `fwdCoord` |
| `HardnessForwardBuckets.lean` | `L₁` (`+60°`) and `L₂` (`-60°`) bucket separation and per-bucket vertex characterizations |
| `HardnessForwardEdges.lean` | Symmetric `{0°, +60°, -60°}` edge specifications and classification of all `tarGraphCore` edges |
| `HardnessForward.lean` | Disjointness verification `(P2)–(P4)` and completeness (`φ.Satisfiable → tarGraphCore φ ∈ HasTARGeSixty`) |
| `HardnessProof.lean` | Reduction equivalence `euThreeSATToTARGraph_mem_iff` and Theorem 2 (`theorem_tar_ge_sixty_npHard`) |

## Statement Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definitions (`main.tex:60-67`, `main.tex:87-91`) | `IsStraightLineDrawing`, `IsPlaneStraightLineDrawing`, `incidentAngle`, `crossingAngle`, `angularResolution`, `crossingResolution`, `totalAngularResolution`, `graphTAR`, `HasTARGt`, `HasTARGe`, `planarizedGraph`, `unboundedCellSize` | Straight-line drawing `ν : V → ℂ` of a simple graph `G` with injective vertex map and no vertex on any open edge segment; plane drawings reuse `SimpleGraph.IsPlanarDrawing` via `Path.segment`. | Defines `AR(D)`, `CR(D)`, `TAR(D) = min(AR(D), CR(D))`, `TAR(G) = sSup {TAR(D)}`, planarization `P(D)` replacing each crossing by a vertex, and unbounded cell size `k`. | Mathlib `SimpleGraph`, `InnerProductGeometry.angle`, `openSegment`, `PaperLib.Topology.JordanCurve.PlanarGraph.Basic`, `CslibFrontier` `RotationSystem`. | `lt_graphTAR_iff` connects `α < graphTAR G` to `HasTARGt G α`; similarity/reflection invariance and finite-graph characterizations proved; totalized defaults guarded. | `FAITHFUL` |
| Lemma 1 (`lemma:main`, `main.tex:95-98`) | `lemma_main`, `lemma_main_ceil`, `lemma_main_plane` (`EulerBound.lean`) | `[Finite V]`, `IsStraightLineDrawing G ν`, `G.Connected` (hence `n ≥ 1`), `Real.pi / 3 < totalAngularResolution G ν`. Exact match to source. | `2 * G.edgeSet.ncard + unboundedCellSize G ν + 4 ≤ 4 * Nat.card V` and ceiling form `m + ⌈k/2⌉ + 2 ≤ 2n`. Exact match to `m ≤ 2n - 2 - ⌈k/2⌉`. | `IsStraightLineDrawing`, `totalAngularResolution`, `unboundedCellSize`, `planarizedGraph`, `plane_euler_formula`. | Exact binder parity; `Nat` subtraction avoided via addition form; inhabited by `exists_tight_two_n_sub_six` and `witness_e9b_tar_gt_sixty`. | `FAITHFUL` |
| Section 2 Corollary (`main.tex:119`) | `cor_two_n_sub_four` (`EulerBound.lean`) | `[Finite V]`, `IsStraightLineDrawing G ν`, `G.Connected`, `3 ≤ Nat.card V`, `Real.pi / 3 < totalAngularResolution G ν`. Exact match to source. | `G.edgeSet.ncard + 4 ≤ 2 * Nat.card V` (`m ≤ 2n - 4`). Exact match to source. | `lemma_main`, `four_le_unboundedCellSize`. | Exact binder parity; non-vacuously inhabited on `n ≥ 3` connected `TAR > 60°` drawings. | `FAITHFUL` |
| Observation 1 (`obs:inner_degree`, `main.tex:124-129`) | `obs_inner_degree_cycle`, `obs_inner_degree` (`InnerDegree.lean`) | `obs_inner_degree`: `[Finite V]`, `IsPlaneStraightLineDrawing G ν`, `G.Connected`, `G.edgeSet.Nonempty`, `Real.pi / 3 < totalAngularResolution G ν`, `3 < p`, outer boundary vertices injective (simple polygon). `obs_inner_degree_cycle` generalizes to any CCW simple `p`-cycle. | `∑ i, innerDegree G ν c i ≤ 2 * p - 7` (and `∑ i, (G.degree (c i) - 2) ≤ 2 * p - 7` on the outer face). Exact match to `∑ d'_i ≤ 2p - 7`. | `IsCCWSimplePolygon`, `simplePolygon_interiorAngle_sum`, `innerDegree`, `outerFaceVert`. | Exact binder parity; derived from genuine simple-polygon interior angle sum `(p - 2)π`; inhabited on `witness_e9b_tar_gt_sixty`. | `FAITHFUL` |
| Lemma 2 (`lemma:2n-5`, `main.tex:131-134`) | `lemma_two_n_sub_five` (`InnerDegree.lean`) | `[Finite V]`, `IsPlaneStraightLineDrawing G ν`, `G.Connected`, `3 ≤ Nat.card V`, `Real.pi / 3 < totalAngularResolution G ν`, not a 3-vertex path (`¬ (n = 3 ∧ m = 2)`), not a 4-gon (`¬ (n = 4 ∧ m = 4)`). | `G.edgeSet.ncard + 5 ≤ 2 * Nat.card V` (`m ≤ 2n - 5`). Exact match to source. | `lemma_main_plane`, `obs_inner_degree`, `lemma_outer_four_cases`. | Exact binder parity; excludes precisely `P_3` and `C_4`; inhabited on `witness_e9b_tar_gt_sixty`. | `FAITHFUL` |
| Lemma 3 (`lemma:2n-6`, `main.tex:149-176`, App. A `main.tex:341-368`, App. B `main.tex:432-441`) | `lemma_two_n_sub_six`, `lemma_two_n_sub_six_detailed` (`MainTheorem.lean`), `IsConnectedExceptionGraph` (`Exceptions.lean`) | `[Finite V]`, `IsPlaneStraightLineDrawing G ν`, `G.Connected`, `3 ≤ Nat.card V`, `Real.pi / 3 < totalAngularResolution G ν`. | `G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨ IsConnectedExceptionGraph G` (where `IsConnectedExceptionGraph` enumerates exact graph isomorphism classes `E1–E9`, and `_detailed` additionally supplies `IsE9CrossingSixGon` on `E9`). | `IsConnectedExceptionGraph`, `lemma_outer_four_cases`, `lemma_outer_five_cases`, `lemma_outer_six_cases`. | Every exception `E1–E9` explicitly constructed as a concrete finite `SimpleGraph`; `E9a`/`E9b` plane `TAR > 60°` witnesses verified in `Witnesses.lean`. | `FAITHFUL` |
| Appendix C Lemma (`ap:lemma_no_cross`, `main.tex:445-448`) | `lemma_e9_crossing_tar_le` (`MainTheorem.lean`) | `IsStraightLineDrawing G ν`, `IsE9CrossingSixGon G ν`, degree-4 vertex `v₀` realized as a crossing of two straight segments (`ν v₀ ∈ openSegment ℝ (ν a₁) (ν b₁)` and `openSegment ℝ (ν a₂) (ν b₂)`). | `totalAngularResolution G ν ≤ Real.pi / 3` (`TAR(D) ≤ 60°`). Exact match to source. | `IsE9CrossingSixGon`, `simplePolygon_interiorAngle_sum`, `totalAngularResolution`. | Directly wired into `theorem_two_n_sub_six_drawing` to rule out crossings in `E9`; non-vacuously covers both `E9a` and `E9b` planarizations. | `FAITHFUL` |
| Appendix D Lemma (`ap:unconnected`, `main.tex:475-478`) | `lemma_disconnected` (`EulerBound.lean`) | `[Finite V]`, `IsStraightLineDrawing G ν`, `¬ G.Connected`, `3 ≤ Nat.card V`, `Real.pi / 3 < totalAngularResolution G ν`. Exact match to source. | `G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨ (Nat.card V = 3 ∧ G.edgeSet.ncard = 1)` (Exception `E0`). Exact match to source. | `cor_two_n_sub_four`, `SimpleGraph.ConnectedComponent`. | Exact binder parity; handles `n = 3, m = 0` in the `m ≤ 2n - 6` branch and `n = 3, m = 1` as `E0`. | `FAITHFUL` |
| Theorem 1 (`theorem:2n-6`, `main.tex:202-208`) | `theorem_two_n_sub_six`, `theorem_two_n_sub_six_drawing` (`MainTheorem.lean`) | `[Finite V]`, `3 ≤ Nat.card V`, `HasTARGt G (Real.pi / 3)` (equivalently `Real.pi / 3 < graphTAR G` by `lt_graphTAR_iff`, or explicit drawing `hD` + `Real.pi / 3 < totalAngularResolution G ν`). | `G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨ IsExceptionGraph G` (where `IsExceptionGraph G` is `IsExceptionE0 G ∨ IsConnectedExceptionGraph G`). Exact match to source. | `HasTARGt`, `IsExceptionGraph`, `lemma_disconnected`, `lemma_two_n_sub_six_detailed`, `lemma_e9_crossing_tar_le`, `planarized_tar_ge`. | Exact binder parity; non-vacuously inhabited on `exists_tight_two_n_sub_six`, `witness_e9a_tar_gt_sixty`, and `witness_e9b_tar_gt_sixty`. | `FAITHFUL` |
| Tightness of Theorem 1 (`main.tex:226-228`, Fig. 1b) | `exists_tight_two_n_sub_six` (`Witnesses.lean`) | `k : ℕ`, `1 ≤ k`. Exact match to `n = 8k` for `k ∈ ℕ⁺`. | Layered `8`-gon graph `tightOctagonGraph k` on `8k` vertices has `m = 2n - 6` edges and straight-line drawing `tightOctagonPos k` with `TAR > 60°`. | `tightOctagonGraph`, `tightOctagonPos`, `IsStraightLineDrawing`, `totalAngularResolution`. | Proves strict `TAR > 60°` for all incident and crossing angles at every `k ≥ 1`. | `FAITHFUL` |
| Theorem 2 (`thm:hard`, `main.tex:238-240`, App. E `main.tex:504-506`) | `theorem_tar_ge_sixty_npHard`, `polyTimeReducible_euThreeSAT_hasTARGeSixty`, `euThreeSATToTARGraph_mem_iff` (`HardnessProof.lean`) | Unconditional complexity statement on the decision language `HasTARGeSixty = { G : Cslib.Complexity.Graph \mid HasTARGe G.induced (Real.pi / 3) }` under `encGraph`. | `Cslib.Complexity.NPHard Cslib.Complexity.encGraph HasTARGeSixty`, proved via a verified polynomial-time many-one reduction `euThreeSATToTARGraph` from `EUThreeSAT`. | `HasTARGeSixty`, `euThreeSATToTARGraph`, `Cslib.Complexity.EUThreeSAT_npHard`, `Cslib.Complexity.NPHard.trans`. | Genuine multi-tape Turing-machine `ComputableInPolyTime` proof; both soundness (`tarGraphCore_sound`) and completeness (`tarGraphCore_complete`) proved unconditionally under standard Lean axioms. | `FAITHFUL` |
