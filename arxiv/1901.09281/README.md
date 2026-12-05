# A Practical Scheme for Two-Party Private Linear Least Squares (`arXiv:1901.09281`)

Lean 4 (`v4.36.0`) formalization of Mohamed Nassar, *"A Practical Scheme for Two-Party Private
Linear Least Squares"* (`arXiv:1901.09281`), verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Practical Scheme for Two-Party Private Linear Least Squares*
- **Author(s)**: Mohamed Nassar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1901.09281 (`arXiv:1901.09281`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, algebraic derivations, cryptographic
operations, protocol correctness, semi-honest privacy proofs, and cost/communication analyses in
`arXiv:1901.09281` on top of canonical shared libraries from `Mathlib`, `PaperLib`
(`PaperLib.LinearAlgebra.Matrix.BorderedGram`), and `CslibFrontier`
(`CslibFrontier.Crypto.Computational.Paillier.{Algebra,Finite,Security}` and
`CslibFrontier.Crypto.Protocols.MPC.{Basic,Advantage,Asymptotic}`).

All results are proved under standard Lean axioms without `sorry` or custom axioms. Empirical
simulation figures and benchmark timings in Section VI (`gradient_descent.pdf`,
`scaling_plots.pdf`, `crypto_time.pdf`) are experimental plots outside mathematical theorem scope;
the algebraic cost and communication formulas of Sections VI.B–C are formalized in
`ProtocolAlgebra.lean`.

## Module Map & Main Results

| Module | Paper Section (`main.tex`) | Key Declarations (`Papers.arxiv_1901_09281.*`) |
| :--- | :--- | :--- |
| `LeastSquares.lean` | §I–III, §V (`L52, 88-147, 230-256, 345-348`) | `linearMeansScore`, `linearMeans_divisionFree_literal_ne`, `linearMeans_divisionFree_eq`, `leastSquaresLoss`, `leastSquaresLoss_expand`, `hasGradientAt_leastSquaresLoss`, `normalEquations_iff_eq_lsCoeffs`, `lsCoeffs_isStrictGlobalMin`, `gdIter`, `gdIter_tendsto_lsCoeffs`, `fromRows_transpose_mul_self`, `fromRows_transpose_mulVec_sumElim`, `fixedPoint_abs_error_le`, `fixedPoint_strict_error_false`, `fixedPoint_gradient_scaling`, `finrank_finalStepUnknowns`, `finalStepEq_exists_unique_b₁` |
| `PaillierOps.lean` | §IV.A (`L153-169`) | `paillier_homomorphic_add`, `paillier_rerand_add`, `paillierDecrypt_pow`, `paillierDecrypt_zpow`, `paillierDecrypt_inv`, `paillier_cpa_le_dcr`, `paillier_indcpa_of_dcr`, `paillierEncryptVec`, `paillierEncryptMat`, `encMatAdd`, `encMatMulVec`, `paillierDecryptVec_encMatMulVec`, `eval_encVecAdd_paillierEncryptVec`, `paillierEncryptVec_advantage_le_sum_cpa`, `paillierEncryptVec_advantage_le_sum_dcr` |
| `ProtocolAlgebra.lean` | §V–VI (`L258-343, 378-412`) | `roundZeroStep`, `subProtocolRemove`, `subProtocolRemove_eq`, `loopStep`, `runProtocolState`, `roundZeroStep_invariant`, `twoStep_invariant`, `runProtocolState_invariant`, `protocolOutput_eq_gdIter`, `protocolOutput_real_partitioned`, `paillierSubProtocol_noOverflow`, `aliceRoundTime_eq`, `bobRoundTime_paper_lt_exact`, `iterationPayloadElements_le` |
| `HybridSecurity.lean` | §IV.B, §V (`L171-199, 258-348`) | `TwoPartyComplete`, `TwoPartyPerfectSemiHonestSecure`, `twoParty_asymptotic_of_perfect`, `SafeExposureMeans`, `SingleMsgMasked`, `padReuseProtocol_not_perfectSemiHonestPrivate`, `clearRevealProtocol_secure`, `clearRevealProtocol_not_masked`, `aheSpec`, `aheWorld`, `plsProtocol`, `plsProtocol_complete`, `plsProtocol_perfectSemiHonestPrivateProper`, `plsProtocol_secure`, `plsProtocol_semiHonestAdvantage_eq_zero`, `plsProtocol_vecMask_safeExposure` |
| `PaillierSecurity.lean` | §IV–V (`L263-278, 316, 336-343`) | `paillierOneStepProtocol`, `paillierOneStepProtocol_complete`, `paillierOneStepProtocol_bob_perfect`, `paillierOneStepProtocol_bob_advantage_eq_zero`, `paillierOneStepProtocol_alice_advantage_le_cpa`, `paillierOneStepProtocol_alice_advantage_le_dcr`, `additive_smudging_advantage_le`, `nonvacuity_leastSquares_gd_and_protocol`, `nonvacuity_paillier_and_hybrid` |

## Formalization Notes

During formalization of `arXiv:1901.09281`, we recorded the following statement discrepancies and
clarified conventions relative to the compiled source `main.tex`:

1. **Division-free linear means score (`main.tex:99-100`, Section II):** The expanded RHS printed
   on line 100, `(m₂ S₁ᵀ - m₁ S₂ᵀ)(m₁ m₂ x - m₂ S₁ - m₁ S₂)`, omits a factor of `2` on the
   `m₁ m₂ x` term when multiplying `2 m₁² m₂² (S₁ᵀ / m₁ - S₂ᵀ / m₂)(x - S₁ / (2 m₁) - S₂ / (2 m₂))`.
   `Papers.arxiv_1901_09281.linearMeans_divisionFree_literal_ne` exhibits a concrete
   counterexample (`n = 1`, `m₁ = m₂ = 1`, `S₁ = (1)`, `S₂ = (0)`, `x = (1)`), while
   `Papers.arxiv_1901_09281.linearMeans_divisionFree_eq` and
   `Papers.arxiv_1901_09281.linearMeans_divisionFree_pos_iff` prove the exact corrected identity
   with `2 m₁ m₂ x` and sign preservation.
2. **Fixed-point absolute rounding error (`main.tex:251`, Section V):** For
   `t = round(r · 10ˢ)` and `r' = t · 10⁻ˢ`, the strict inequality `|r' - r| < 10⁻ˢ / 2` fails at
   half-integers `r = (k + 1 / 2) · 10⁻ˢ` for every `s : ℕ` (proved for all `t : ℤ` in
   `Papers.arxiv_1901_09281.fixedPoint_strict_error_false`). The sharp unconditional bound
   `|r' - r| ≤ 10⁻ˢ / 2` is proved in `Papers.arxiv_1901_09281.fixedPoint_abs_error_le`, with
   strict inequality away from half-integers in
   `Papers.arxiv_1901_09281.fixedPoint_abs_error_lt_of_not_halfInt`.
3. **Relationship between Definition 1 and Definition 2 (`main.tex:174-199`, Section IV.B):**
   Line 195 introduces Definition 2 (safe exposure enforced on private items) as an equivalent
   formulation of simulation-based semi-honest security (Definition 1). Without additional
   requirements of pad freshness/independence across messages and output completeness, neither
   implication holds unconditionally:
   - Reusing a single uniform pad `R` across two messages `(x + R, R)` (`padReuseProtocol`)
     satisfies single-message additive masking (`padReuseProtocol_msg1_masked`,
     `padReuseProtocol_msg2_masked`) yet reveals `x = msg₁ - msg₂`, failing Definition 1 for any
     modulus `M ≥ 2` (`Papers.arxiv_1901_09281.padReuseProtocol_not_perfectSemiHonestPrivate`).
   - Conversely, for the identity functionality `f(x, ()) = (x, x)`, sending `x` in the clear
     (`clearRevealProtocol`) satisfies Definition 1 (`clearRevealProtocol_secure`) while failing
     additive masking (`clearRevealProtocol_not_masked`).
   In our formalization, we therefore prove Definition 1 directly for Nassar's protocol (both
   perfect semi-honest privacy for arbitrary `k + 1` iterations in the ideal additive-HE hybrid
   model via `plsProtocol_secure`, and concrete real-Paillier CPA/DCR security for the zero-oracle
   1-step protocol via `paillierOneStepProtocol_bob_perfect` and
   `paillierOneStepProtocol_alice_advantage_le_dcr`), alongside verifying safe exposure for masked
   messages (`plsProtocol_vecMask_safeExposure`).
4. **Bob's per-round cryptographic cost (`main.tex:311, 394`, Section VI.B):** The approximate
   formula `time^round_Bob ≈ n (D + E + MM)` on line 394 accounts for Bob's decryption and
   sub-protocol masking (`n (D + E + MM)`), but omits the encrypted matrix-vector product
   `E_A(X₂ᵀ X₂ R₀ᴮ)` performed by Bob in Figure 4 (`main.tex:311`), which adds
   `n² ME + n (n - 1) MM` cryptographic operations (`Papers.arxiv_1901_09281.bobRoundTime_paper_lt_exact`).
5. **Two-modulus arithmetic (`main.tex:208, 305-325`):** Because Bob and Alice generate distinct
   Paillier moduli `N_B ≠ N_A`, exact cross-modulus transfer in the Figure 4 sub-protocol requires
   no modular wrap-around modulo `N_A` (`paillierSubProtocol_noOverflow`), and statistical hiding
   of integer-masked sums over a finite window `Fin L` incurs total-variation advantage at most
   `x / L` (`additive_smudging_advantage_le`). Note also the minor party-index notation slip
   `i ∈ {0, 1}` on `main.tex:179` versus `i ∈ {1, 2}` on `main.tex:178`; we index parties uniformly
   by `Fin 2` (`bob = 0`, `alice = 1`).
