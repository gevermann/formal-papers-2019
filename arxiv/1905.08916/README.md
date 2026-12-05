# Flexible Layout of Surface Code Computations Using AutoCCZ States (`arXiv:1905.08916`)

Lean 4 (`v4.36.0`) formalization of Craig Gidney and Austin G. Fowler, *"Flexible layout of
surface code computations using AutoCCZ states"* (`arXiv:1905.08916`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and
`CslibFrontier` (`Cslib.Quantum`).

## Source & Attribution

- **Title**: *Flexible layout of surface code computations using AutoCCZ states*
- **Author(s)**: Craig Gidney, Austin G. Fowler
- **Copyright**: Copyright © 2019 Craig Gidney, Austin G. Fowler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.08916 (`arXiv:1905.08916`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All quantum-circuit and state-space constructions live inside `namespace Papers.arxiv_1905_08916`
and build directly on canonical `CslibFrontier` quantum carriers (`Cslib.Quantum.Qubits`,
`Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.ket`,
`Cslib.Quantum.measure`, `Cslib.Quantum.prodState`, `Cslib.Quantum.condState`,
`Cslib.Quantum.postMeasure`, `Cslib.Quantum.pureState`, `Cslib.Quantum.onSecond`,
`Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.toffoli`,
`Cslib.Quantum.Gate.pauliZ`, `Cslib.Quantum.Gate.controlled`) and `Cslib.Probability.PMF.uniformOfFintype`.

| Module | Source section | Key formalized content |
| :--- | :--- | :--- |
| `Papers/arxiv_1905_08916/Defs.lean` | §§2–4 | `czGate`, `cczGate`, `pauliZFrame`, `plusState`, `czState`, `cczState`, wire placement, and `eval_toffoliFromCCZCircuit` (`H₂ · CCZ · H₂ = Toffoli`) |
| `Papers/arxiv_1905_08916/DelayedChoiceCZ.lean` | §2 (`sec:delayed-cz`, `fig:delayed-choice-cz`) | 4-qubit delayed-choice `CZ` circuit (Quirk circuit 1), uniform measurement (`1/4`), pure-state & entangled-register correctness (`delayedChoiceCZ_postMeasure`, `delayedChoiceCZ_pureState`, `delayedChoiceCZ_entangled`), and 4× routing-qubit reduction vs. Fowler 2012 (`fowler_vs_delayedChoiceCZ_factor_four`) |
| `Papers/arxiv_1905_08916/AutoCCZ.lean` | §3 (`sec:auto-ccz`, `fig:auto-ccz-circuit`, `fig:toffoli-from-ccz`) | Standard `|CCZ⟩` teleportation with 3 conditional `CZ` fixups (`standardCCZTeleport_correct`), 9-qubit AutoCCZ state (`autoCCZPrepCircuit`, 9-cycle of `CZ` gates), 12-qubit AutoCCZ teleportation with purely classical Pauli-`Z` frame updates (`autoCCZ_measure_uniform`, `autoCCZ_postMeasure`, `autoCCZ_pureState`, `autoCCZ_entangled`), and Toffoli from one AutoCCZ state (`toffoli_from_autoCCZ`) |
| `Papers/arxiv_1905_08916/CCZFactory.lean` | §4 (`sec:ccz-factory`), Table 1 (`tbl:assumptions`) | Depth reductions (`5 d₂`, `5.75 d₁`), exact bottleneck criterion (`level2Rate_le_level1Rate_iff`: `23 d₁ ≤ 15 d₂`), baseline rates (`7.4 kHz` vs `7.7 kHz`), `14` factories for `100 kHz`, all Table 1 scaling counts (`2`, `7`, `135`), and `15 × 8` patch footprint (`2,634,240` physical qubits for 14 factories, `> 5,000,000` for two parallel threads) |
| `Papers/arxiv_1905_08916/CuccaroAdder.lean` | §5 (`sec:adder`, `fig:add`, `fig:maj`) | `MAJ` and `UMA` circuits (`eval_majCircuit_ket`, `eval_umaCircuit_ket`), general `2m`-qubit Cuccaro ripple-carry adder for all `m ≥ 2` (`cuccaroAdder_eval_ket`), exact `2m - 3` Toffoli count (`cuccaroAdder_toffoliCount`), serial carry-dependency chain (`cuccaroAdder_serial_carry_chain`), and `19.97 ms ≈ 20 ms` 1000-qubit execution time (`cuccaroAdder_1000_time`) |
| `Papers/arxiv_1905_08916/TableLookup.lean` | §6 (`sec:lookup`, `fig:lookup-layout`) | Multi-CNOT fusion into a Pauli-`Z`-product controlled NOT (`eval_multiControlCNOT_ket`, `multiControlCNOT_eq_hadamard_pauliZProduct_hadamard`), multi-target CNOT fan-out, QROM lookup unitary (`qromLookupGate_eval_ket`) & non-uniform control obstruction, single- vs. double-sided CNOT access rates (`37 kHz` vs `74 kHz < 100 kHz`), and two-sided disjoint accessibility of the `R _ L _ L _ R` tiling (`tiledLookup_every_L_has_two_disjoint_access_sides`) |

## Main Theorems

- **Compact delayed-choice CZ (§2, `main.tex:68, 183-215`)**:
  - `Papers.arxiv_1905_08916.delayedChoiceCZ_measure_uniform`, `delayedChoiceCZ_postMeasure`, `delayedChoiceCZ_pureState`, and `delayedChoiceCZ_entangled`: for any unit 2-qubit state (or any state entangled with an arbitrary finite reference register `ι`), measuring the two routing qubits in the `Z` basis (`applyCZ = true`) or `X` basis (`applyCZ = false`) yields each of the 4 outcomes uniformly with probability `1/4`, and applying only the classical Pauli-`Z` frame update `delayedChoiceCZFixup` produces `|CZ ψ⟩⟨CZ ψ|` or `|ψ⟩⟨ψ|` respectively.
  - `Papers.arxiv_1905_08916.fowler_vs_delayedChoiceCZ_factor_four`: exact 4× routing-qubit reduction (`8 = 4 * 2`) compared to Fowler's (2012) multiplexer/demultiplexer routing.
- **AutoCCZ state & self-correcting CCZ/Toffoli gate teleportation (§3, `main.tex:218-293`)**:
  - `Papers.arxiv_1905_08916.standardCCZTeleport_correct`: verifies standard 6-qubit `|CCZ⟩` gate teleportation and its three conditional `CZ` fixups.
  - `Papers.arxiv_1905_08916.autoCCZ_measure_uniform`, `autoCCZ_postMeasure`, `autoCCZ_pureState`, and `autoCCZ_entangled`: preparing the 9-qubit AutoCCZ state (`CCZ(0,3,6)` plus the 9-cycle of `CZ` gates from the Quirk circuit in `fig:auto-ccz-circuit`) and performing parity `CNOT`s followed by adaptive `X`/`Z` routing-qubit measurements yields all 512 measurement outcomes uniformly (`1/512` each) and recovers `|CCZ ψ⟩⟨CCZ ψ|` (and `(I_ι ⊗ CCZ) Ψ` with an entangled reference) using **only** classical Pauli-`Z` frame updates (`autoCCZPauliFrame`), eliminating all quantum `CZ` fixups at the consumption site.
  - `Papers.arxiv_1905_08916.toffoli_from_autoCCZ`: conjugating wire `2` by Hadamard before and after consuming one AutoCCZ state realizes `Cslib.Quantum.Gate.toffoli`.
- **CCZ magic state factory rates & Table 1 scaling (§4 & Table 1, `main.tex:124-167, 288-394`)**:
  - `Papers.arxiv_1905_08916.level2Rate_le_level1Rate_iff`: exact bottleneck threshold `level2Rate d₂ tCycle ≤ level1Rate d₁ tCycle ↔ 23 * d₁ ≤ 15 * d₂`.
  - `Papers.arxiv_1905_08916.paper_level2_limiting`, `paper_requiredFactories`: at `d₁ = 17`, `d₂ = 27`, `tCycle = 1 μs`, `tReact = 10 μs`, level 2 (`200/27 ≈ 7.407 kHz`) limits level 1 (`3000/391 ≈ 7.673 kHz`), requiring `⌈27 / 2⌉ = 14` parallel factories for `100 kHz` reaction-limited consumption.
  - `Papers.arxiv_1905_08916.table1_cycleTime_decrease10x`, `table1_cycleTime_increase10x`, `table1_reactionTime_decrease10x`, `table1_reactionTime_increase10x`, `table1_errorRate_decrease10x`, and `paper_footprint_and_five_million_threshold`: verifies every factory count in Table 1 (`2`, `7`, `14`, `135`) and the `2,634,240`-qubit footprint of 14 factories (`> 5,000,000` for two parallel threads).
- **Cuccaro ripple-carry adder (§5, `main.tex:396-518`)**:
  - `Papers.arxiv_1905_08916.eval_majCircuit_ket`, `eval_umaCircuit_ket`, and `cuccaroAdder_eval_ket`: for all `m ≥ 2`, `cuccaroAdderCircuit m hm` maps `|c_in, t, i⟩` to `|c_in, (t + i + c_in) mod 2^m, i⟩`.
  - `Papers.arxiv_1905_08916.cuccaroAdder_toffoliCount`, `cuccaroAdder_serial_carry_chain`, and `cuccaroAdder_1000_time`: exact Toffoli count `2m - 3`, serial carry-wire dependency chain of length `2m - 3`, and `19.97 ms ≈ 20 ms` execution time for `m = 1000` at `10 μs` reaction time.
- **Clifford-limited QROM table lookup (§6, `main.tex:520-582`)**:
  - `Papers.arxiv_1905_08916.eval_multiControlCNOT_ket` and `multiControlCNOT_eq_hadamard_pauliZProduct_hadamard`: fuses arbitrary sequences of single-control CNOTs targeting the same qubit into a single Pauli-`Z`-product controlled NOT.
  - `Papers.arxiv_1905_08916.qromLookupGate_eval_ket`, `qrom_nonuniform_control_obstruction`, `paper_singleSidedCNOTRate`, `paper_doubleSidedCNOTRate`, `paper_lookup_still_clifford_limited`, and `tiledLookup_every_L_has_two_disjoint_access_sides`: verifies the QROM unitary, the `37 kHz → 74 kHz < 100 kHz` CNOT access-rate doubling, and disjoint two-sided simultaneous accessibility of every `L` row in the `R _ L _ L _ R` tiling.

## Formalization Notes

- **Scope of source material**: The paper contains 18 figures whose external PNG/Sketchup `.skp` assets are not bundled with the TeX source (`main.tex`). All quantum-circuit constructions encoded directly in `main.tex` — namely the full Quirk circuits embedded in `fig:delayed-choice-cz` (`main.tex:213`) and `fig:auto-ccz-circuit` (`main.tex:248`) and the complete Qcircuit diagram of Cuccaro's adder in `fig:add` (`main.tex:414-425`) — together with every mathematical rate, bottleneck, scaling, footprint, multi-CNOT fusion, and `R _ L _ L _ R` row-interleaving claim in `main.tex` are formalized without omission. Purely visual 3D topological geometry from external `.skp` models is outside the algebraic circuit model.
- **Measurement-basis convention in `fig:delayed-choice-cz`**: In the Quirk circuit embedded at `main.tex:213`, the classical choice wire controls Hadamard gates on the two routing qubits via an open circle (`◦`, value `0`), yielding the identity when `H ⊗ H` is applied (`X`-basis measurement, `applyCZ = false`) and `CZ` when no Hadamards are applied (`Z`-basis measurement, `applyCZ = true`), with the two classical fixup bits swapped (`<<2`) in the `applyCZ = true` branch. Our formalization matches the Quirk circuit verbatim.
- **Surface-code tile physical qubit count (`main.tex:329, 392`)**: Counting `2 (d + 1)²` physical qubits per logical tile (data, syndrome, and boundary qubits) at `d = 27` gives `14 × (15 × 8) × 2 × 28² = 2,634,240`, matching the paper's stated figure of approximately 2.6 million physical qubits for 14 factories.
