# Average-Case Completeness in Tag Systems (`lipics-stacs-2019-20`)

Complete, unconditional Lean 4 formalization of *Average-Case Completeness in Tag Systems*
(LIPIcs STACS 2019), proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorem dependencies.

## Source & Attribution

- **Title**: *Average-Case Completeness in Tag Systems*
- **Author(s)**: Matthew Cook and Turlough Neary
- **Copyright**: Copyright © Matthew Cook and Turlough Neary (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2019-20`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2019.20; LIPIcs STACS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Structure & Theorem Mapping

| Source Item | Lean Declaration (`Papers.lipics_stacs_2019_20.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (2-tag systems) | `TagSystem2`, `TagSystem2.IsDeterministic`, `TagSystem2.Step`, `TagSystem2.ReachesIn`, `TagSystem2.HaltsWithin` | `TagSystem.lean` |
| Paired-token framework (§4) | `PairedToken`, `PairedSym`, `encodeTokens`, `pairedRound`, `pairedRound_reachesIn` | `TagSystem.lean` |
| Equation (3) (concise encoding) | `ceilLog2`, `extraC`, `padK`, `totalL`, `encodeBitsU`, `conciseEncodeBits`, `encodeConciseInput` | `ConciseEncoding.lean` |
| Equation (4) (parity bits & repair) | `paperParityBit`, `paperParityBit_counterexample_n7`, `parityBit` | `ConciseEncoding.lean` |
| Lemma 11 (concise-input decoder) | `decoderTagSystem`, `lemma11_decoder_correct` | `ConciseEncoding.lean` |
| Theorem 2 (deterministic TM simulation) | `BinaryDTM`, `tmTagSystem`, `tmSimBound`, `theorem2_deterministic_simulation` | `TuringSimulationProof.lean` |
| Corollary 12 (NTM with longevity guard) | `BinaryNTM`, `BinaryNTM.HasLongevityGuard`, `combinedTagSystem`, `combBound`, `corollary12_nondeterministic_longevity_guard` | `TuringSimulationProof.lean` |
| Gurevich longevity-guard reduction | `multiSimH`, `halfToBinaryNTM`, `gurevich_longevity_guard_reduction` | `DistNPToBinaryNTM.lean` |
| Prefix-free tuples & NP verifier | `pfWord`, `pf2`, `pf3`, `FinTagSystem2`, `decodeFinTagSystem2`, `tag2BoundedHaltingLang_mem_NP`, `exists_finTagEncoding_combined` | `TagSystemNP.lean` |
| Definitions 3–4 (average polynomial) | `CNDistProblem`, `ofDistProblem`, `IsAvgPolyFunc`, `IsAvgPolyTime` | `AverageCase.lean` |
| Definitions 5–8 (reductions & dilations) | `PtimeDistReduction`, `Dilation`, `Dilation.rarity`, `Dilation.IsPtimeDilation`, `Dilation.IsNonrare`, `PtimeRandReduction` | `AverageCase.lean` |
| Definitions 9–10 (bounded halting) | `ntmBoundedHalting`, `tag2BoundedHalting`, `tag2BoundedHalting_mem_NP` | `AverageCase.lean` |
| Theorem 13 (average-case NP-completeness) | `theorem13_tag2_average_case_complete` | `AverageCase.lean` |
| Joint non-vacuity witnesses | `nonvacuity_theorem2`, `nonvacuity_corollary12`, `nonvacuity_theorem13` | `AverageCase.lean` |

## Formalization Notes

### Parity-Bit Formula in Equation (4)

In Section 3 (Equation (4) of the STACS 2019 paper), the parity bits `u_{2^k}` (`0 ≤ k < K`,
where `K = padK n`) are written so that the special-case branch sets `h(w, k) = 1` whenever the
marked data block `w_{2^k + 1}` is empty (`|w_{2^k + 1}| = 0`), and otherwise depends only on the
parity of the number of marked `1`-bits in round `k`. In the exact paired-token reading frame of
the decoder (Table 2), two adjustments are needed:

1. **Premature empty-block trigger**: Using `|w_{2^k + 1}| = 0` to detect the final round
   `k = K - 1` triggers prematurely when all data bits have already been consumed before the last
   round. For `n = 7` (`K = 4`, `L = 11`), there are already no marked data bits at round
   `k = 2 < K - 1 = 3`, so the literal formula (`Papers.lipics_stacs_2019_20.paperParityBit`)
   outputs `true` at both `k = 2` and `k = 3`.
2. **Unmarked-cell parity contribution**: Each unmarked cell in round `k` also contributes a
   reading-frame parity flip, so maintaining even total flip counts on rounds `k < K - 1` and an
   odd flip count on the final round `k = K - 1` requires including `unmarkedCount (totalL n) k`
   modulo `2`.

- **Compiling counterexample witness**:
  `Papers.lipics_stacs_2019_20.paperParityBit_counterexample_n7` (in `ConciseEncoding.lean`)
  proves on Figure 1's 7-bit word `w = [true, false, true, true, false, true, false]` (`1011010`),
  where `n = 7`, `K = 4`, and `L = 11`, that `paperParityBit w 2 = true`,
  `markedDataOnes w 2 = 0`, and `paperParityBit w 3 = true`.
- **Repaired formula and downstream proofs**:
  `Papers.lipics_stacs_2019_20.parityBit` tests the final round explicitly via
  `k = padK w.length - 1` and includes `unmarkedCount (totalL w.length) k` modulo `2` alongside
  `markedDataOnes w k`. This repair preserves the encoding length `2 * totalL n` and
  polynomial-time computability while ensuring exact reading-frame alignment across all `K` rounds
  for every `n ≥ 1`, so `lemma11_decoder_correct`, `corollary12_nondeterministic_longevity_guard`,
  and `theorem13_tag2_average_case_complete` hold unconditionally.

### Boundary Case `n = 1` (`padK 1 = 1`)

For a 1-bit input (`n = 1`), `⌈log_2 1⌉ = 0`, which would yield zero doubling rounds under a
literal reading of Equation (3). Both `ConciseEncoding.lean` and `TuringSimulationProof.lean`
include an explicit `n = 1` boundary guard setting `padK 1 = 1`, ensuring `K ≥ 1` so that the
final-round index `K - 1` is well-defined and the concise-encoding decoder cleanly transitions into
the simulated Turing machine's initial tape configuration for every `n ≥ 1`. This guard does not
affect the `2 * totalL n = O(n)` encoding length or the `O(n log n)` decoding time bound.

### Unconditional Gurevich Longevity-Guard Reduction

Rather than axiomatizing Gurevich's reduction from arbitrary `DistNP` problems to bounded halting
of single-tape binary nondeterministic Turing machines with longevity guards, this formalization
proves `Papers.lipics_stacs_2019_20.gurevich_longevity_guard_reduction` unconditionally from
`Cslib.Complexity.DistNP`:

1. Starting from the polynomial-time verifier and polynomial-time computable CDF of any
   `P ∈ Cslib.Complexity.DistNP`, we build a multi-tape Turing machine verifier for Gurevich's
   length-and-CDF encoding (`BoundedHalting.code`).
2. `HalfTapeMultiSim.lean` and `HalfTapeMultiSimProof.lean` simulate any `k`-tape deterministic
   Turing machine verifier with nondeterministic witness guessing on a single right-half-tape NTM
   (`HalfTapeNTM`) with an explicit quadratic step bound.
3. `BlockTapeSim.lean` and `BlockTapeSimProof.lean` compile any finite-alphabet `HalfTapeNTM` to
   a single-tape binary NTM (`BinaryNTM`) via fixed-width binary cell blocks, preserving halting
   equivalence and longevity guards.
4. `DistNPToBinaryNTM.lean` combines these simulations with the distributional weight bound from
   `CslibFrontier.Computability.Complexity.Classes.AverageCase.Completeness`, supplying the exact
   input to Corollary 12 and Theorem 13.
