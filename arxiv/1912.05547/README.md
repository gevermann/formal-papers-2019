# Formalization of *Forging quantum data: classically defeating an IQP-based quantum test* (`arXiv:1912.05547`)

## Source & Attribution

- **Title**: *Forging quantum data: classically defeating an IQP-based quantum test*
- **Author(s)**: Gregory D. Kahanamoku-Meyer
- **Copyright**: Copyright © 2019 Gregory D. Kahanamoku-Meyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.05547v1 (`arXiv:1912.05547v1`, 2019 preprint; later published in *Quantum* 7, 1107 (2023), DOI: https://doi.org/10.22331/q-2023-09-11-1107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, coding-theoretic foundations, quantum and
classical strategies, and key-extraction algorithm of Gregory D. Kahanamoku-Meyer
(`arXiv:1912.05547v1`), completely proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

All proved mathematical results in `main.tex` — including the
quantum strategy (Fact 2.1, cited from Shepherd–Bremner 2009 and proved here from first
principles), the Shepherd–Bremner classical strategy (Fact 2.2), Algorithm 1 (`ExtractKey(P)`),
Theorem 3.1 (with its exact single-iteration probability `1/2 + 1/2^(L+1)` and repetition
amplification), and the supporting linear-algebraic identities of Sections 3–4 — are formalized.
Claim 3.1 (`claim:runtime`) is explicitly presented in the paper as an unproved empirical runtime
observation supported by numerical experiments (Figures 1–2), and the `$25 challenge` base-64 key
string refers to an external challenge file not included in the TeX source; these empirical
artifacts are outside formal proof scope, while the linear-algebraic facts invoked in Claim 3.1's
discussion are proved.

## Modules

- `Papers/arxiv_1912_05547/QuadraticResidueCode.lean`: constructs `binaryQRCode q` for every prime
  `q ≡ 7 (mod 8)` over `TauCeti.LinearCode (ZMod 2) (ZMod q)`, proves that its parity extension
  (`TauCeti.parityExtension`) is Type II (doubly even and Euclidean self-dual), proves
  `dim = (q + 1) / 2`, `1 ∈ binaryQRCode q`, `wt(c) ∈ {0, 3} (mod 4)`, orthogonality iff even
  parity, and half-even-weight distribution, and defines `IsQRCodeMatrix` up to row permutation.
- `Papers/arxiv_1912_05547/XProgram.lean`: defines `X`-program submatrices `P_x` and `P_{d, e}`,
  the commuting Pauli-`X` Hamiltonian `H_P` via `Cslib.Quantum.pauliXPow`, Walsh–Hadamard
  diagonalization, unitary evolution `exp (i θ H_P) |0^{⊗ n}⟩` via `NormedSpace.exp`, the
  computational-basis measurement distribution `iqpMeasurementPMF`, the general Shepherd–Bremner
  bias formula, and Fact 2.1 (`quantum_strategy_prob`, `quantum_strategy_pmf_prob`).
- `Papers/arxiv_1912_05547/ClassicalAttack.lean`: formalizes Fact 2.2 (`classical_strategy_prob`),
  Algorithm 1 (`extractKeyRun`, `extractKeyRunWithOrder`, `extractKeyPMF`, `extractKeyFixedEsPMF`),
  Theorem 3.1 (`extractKey_prob_exact`, `extractKey_prob_ge_half`, `extractKey_prob_gt_half`,
  `extractKey_fixed_es_prob_eq_half`, `extractKey_repeated_success_prob_ge`), exact affine solution
  count `|{x | M x = 1}| = 2^(n - rank M)`, rank monotonicity `rank P_s ≤ rank P`, and classical
  forging with probability `1` once `s` is recovered.
- `Papers/arxiv_1912_05547/Witness.lean`: constructs a concrete `9 × 4` `X`-program
  `witnessXProgram` embedding the `[7, 4, 3]` binary quadratic residue code together with two
  nonzero noise rows, proving joint non-vacuity (`witness_hasUniqueEmbeddedQRCode`,
  `witness_activeRows_card`, `witness_full_rank`) and an explicit concrete witness
  (`witness_extractKey_counterexample_ne_half`) for the exact-probability note on Theorem 3.1.
- `Papers/arxiv_1912_05547.lean`: root module re-exporting the four submodules.

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1912_05547`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Eq. (2.1) (`eq:hamiltonian`, L170–172) | `xProgramHamiltonian`, `xProgramHamiltonian_isHermitian`, `iqpUnitary`, `iqpState`, `iqpMeasurementPMF` |
| Embedded submatrices `P_x`, `P_{d,e}` (L189–191, L231–233) | `submatrixByVec`, `submatrixByTwoVecs`, `HasEmbeddedQRCode`, `HasUniqueEmbeddedQRCode` |
| Binary QR code & extended self-duality (L271–277, L341–342) | `binaryQRCode`, `isTypeII_parityExtension_binaryQRCode`, `finrank_binaryQRCode`, `hammingNorm_mod_four_of_mem_binaryQRCode`, `dotProduct_eq_zero_iff_of_mem_binaryQRCode`, `IsQRCodeMatrix` |
| Fact 2.1 — Quantum strategy (L210–226) | `quantum_strategy_prob`, `quantum_strategy_pmf_prob`, `cos_pi_div_eight_sq_bounds` |
| Fact 2.2 — Classical strategy (`fact:classical-strategy`, L227–282) | `classicalSample`, `classicalSample_dotProduct_eq_mulVec_dotProduct`, `classicalSample_dotProduct_eq_zero_iff`, `classicalStrategyPMF`, `classical_strategy_card`, `classical_strategy_prob` |
| Algorithm 1 — `ExtractKey(P)` (`alg:extract`, L320–352) | `rowSum`, `attackMatrix`, `candidateSolutions`, `extractKeyRun`, `extractKeyRunWithOrder`, `extractKeyRunWithOrder_eq_extractKeyRun`, `extractKeyPMF` |
| Theorem 3.1 (`thm:correctprob`, L356–434) | `rowSum_dotProduct_eq_one`, `attackMatrix_mulVec_eq_one_iff`, `extractKeyRun_eq_some_iff`, `extractKey_prob_exact`, `extractKey_prob_ge_half`, `extractKey_prob_gt_half`, `extractKey_fixed_es_prob_eq_half`, `witness_extractKey_counterexample_ne_half` |
| Footnote 2 — Repetition amplification (L129, L440) | `extractKey_repeated_success_prob_ge` |
| Claim 3.1 discussion — Linear-algebraic identities (L450–455, L552–553) | `card_candidateSolutions_eq_two_pow_sub_rank`, `rank_submatrixByVec_le_rank`, `rank_eq_card_of_rank_submatrixByVec` |
| Section 4 — Self-orthogonal parity extension & forging (L124–126, L296–297, L542–546) | `dotProduct_eq_zero_iff_of_isSelfOrthogonal_parityExtension`, `two_mul_card_orthogonal_hyperplane`, `forged_orthogonal_prob_eq_one` |

## Formalization Notes

1. **Exact success probability in Theorem 3.1 (`thm:correctprob`, `main.tex:356-362`, `arXiv:1912.05547v1`)**:
   Theorem 3.1 states that a single iteration of Algorithm 1 outputs the secret vector `s` with
   probability `1 / 2`, by counting the event that `c_d = P_s d` has even Hamming weight
   (probability `1 / 2`). When all `L` auxiliary vectors `e_1, ..., e_L` are also sampled uniformly
   at random (Algorithm 1 Step 3(a), `main.tex:328`), there is an additional disjoint event in
   which `c_d` has odd weight while every `c_{e_i} = P_s e_i` has even weight; this occurs with
   probability `(1 / 2) * (1 / 2)^L = 1 / 2^(L + 1)` and still yields `M s = 1`. Thus the exact
   single-iteration recovery probability over `(d, e_1, ..., e_L)` is
   `1 / 2 + 1 / 2^(L + 1) > 1 / 2` (`Papers.arxiv_1912_05547.extractKey_prob_exact`,
   `extractKey_prob_gt_half`), strictly exceeding `1 / 2` (and hence strengthening the algorithm's
   guarantee and repetition amplification `extractKey_repeated_success_prob_ge`). For fixed
   `e_1, ..., e_L` containing at least one odd-weight encoding `P_s e_i`, the conditional
   probability over `d` alone is literally `1 / 2`
   (`Papers.arxiv_1912_05547.extractKey_fixed_es_prob_eq_half`), matching the display
   `Pr_d[m_i · s = 1 ∀ i] = 1 / 2` at `main.tex:429`. The compiling witness
   `Papers.arxiv_1912_05547.witness_extractKey_counterexample_ne_half` demonstrates this
   discrepancy on a concrete `9 × 4` `X`-program embedding the `[7, 4, 3]` binary quadratic
   residue code at the paper's canonical `L = 2n = 8` rows, where the exact recovery probability
   is `257 / 512 ≠ 1 / 2`.

2. **Quadratic residue code prime congruence (`q ≡ 7 (mod 8)`) and Step 5(b) verification (`main.tex:275-277, 341-342`)**:
   Following Shepherd–Bremner [1] and the properties explicitly invoked in the paper — self-duality
   of the parity-extended quadratic residue code (`main.tex:275-277`) and codeword weights
   `wt(c) ∈ {-1, 0} (mod 4)` (`main.tex:341-342`) — the binary quadratic residue codes in scope
   are those of prime length `q ≡ 7 (mod 8)` (for `q ≡ 1 (mod 8)`, the extended binary QR code is
   not Euclidean self-dual and does not satisfy the doubly-even weight condition). In Algorithm 1
   Step 5(b), our formalization tests the exact embedded QR-code generator property
   (`HasEmbeddedQRCode`), matching Theorem 3.1's uniqueness hypothesis (`main.tex:357-360,
   366-367`), while also proving that every codeword of such a generator matrix satisfies the
   weight-mod-4 condition (`hammingNorm_mulVec_mod_four`).

3. **Empirical runtime claim and experimental data (`claim:runtime`, `main.tex:442-509, 590-606`)**:
   Claim 3.1 (`claim:runtime`) is explicitly labeled `(empirical)` in the source paper without a
   formal proof and is supported by numerical experiments (Figures 1–2); similarly, the `$25
   challenge` key string in Section 4 refers to an external matrix file not contained in
   `main.tex`. Both supporting linear-algebraic facts used in the discussion of Claim 3.1 —
   `card_candidateSolutions_eq_two_pow_sub_rank` (`|{s_i}| = 2^(n - rank M)`) and
   `rank_eq_card_of_rank_submatrixByVec` (`rank P = n` when `rank P_s = n`) — are formalized and
   proved under standard Lean axioms.
