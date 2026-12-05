# Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes (`arXiv:1907.04401v1`)

Lean 4 formalization of E. Guerrini, R. Lebreton, and I. Zappatore, *Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes* (`arXiv:1907.04401v1`, 2019 IEEE International Symposium on Information Theory), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview & Scope

The paper studies the recovery of the unique reduced rational vector solution $y(x) = f(x) / g(x) \in K(x)^n$ (with $g(x)$ monic of degree $d_g$, $\deg f_i \le d_f$, and $\gcd(f_1, \dots, f_n, g) = 1$) of an $m \times n$ ($m \ge n$) full-column-rank polynomial linear system $A(x) y(x) = b(x)$ over a field $K$ from $L$ evaluations $(A(\alpha_\ell), b(\alpha_\ell))$ of which at most $e$ are corrupted by arbitrary errors.

All original mathematical definitions, propositions, lemmas, theorems, algorithms, and proof arguments of `arXiv:1907.04401v1` (Sections 2–3), together with the cited Kaltofen–Boyer baseline (Theorem 1), are formalized under standard Lean axioms:

- **Problem Formulation & Kaltofen–Boyer Baseline (Section 2)**: existence and uniqueness of the reduced polynomial representation $(f, g)$, the Kaltofen–Boyer evaluation bound $L_{\mathrm{BK}} = d_f + d_g + 2e + t + 1$, error and rank-drop locus analysis, error locator $\Lambda(x) = \prod_{\ell \in E}(x - \alpha_\ell)$, and unique reconstruction for the Kaltofen–Boyer key equations (Theorem 1).
- **GLZ Threshold, Pointwise Kernel Extraction & Key Equations (Section 3)**: the reduced GLZ evaluation threshold $L_{\mathrm{GLZ}} = d_f + d_g + e + 1 + \lceil e / n \rceil$ (Eq. (6)) and proof that $L_{\mathrm{GLZ}} \le L_{\mathrm{BK}}$ (Remark 2), rank and kernel characterization of the local augmented matrices $[A_\ell \mid -b_\ell]$ (Eq. (7), Remark 3, Proposition 1, Eq. (8)) in both square ($m = n$) and rectangular ($m \ge n$) regimes, construction of the homogeneous key-equation matrix $M_y$ (Eq. (9)) of size $n L \times (n(d_f + e + 1) + d_g + e + 1)$, specialization to interleaved Reed–Solomon simultaneous polynomial reconstruction when $g = 1$ (Section 2 Remark 1 & Eq. (5)), and construction of a deterministic error vector achieving $\dim \ker M_y = 1$ whenever $L \ge L_{\mathrm{GLZ}}$ (Lemma 1).
- **Probabilistic Recovery, Algorithm 1 & Rectangular Extension (Section 3)**: Schwartz–Zippel polynomial vanishing bound proving $\Pr[\dim \ker M_y > 1] \le (d_g + e) / q$ and $\Pr[\dim \ker M_y = 1] \ge 1 - (d_g + e) / q$ over $\mathbb{F}_q$ (Theorem 4), pushforward of the bound to uniform black-box matrix-vector errors $(A_\ell, b_\ell)_{\ell \in E} \in (\mathrm{GL}_n(\mathbb{F}_q) \times \mathbb{F}_q^n)^E$ (Remark 4), soundness and success probability of Algorithm 1, and extension to rectangular systems $m \ge n$.
- **Interleaved Reed–Solomon SPR Key Equations (`PaperLib`)**: this package imports `PaperLib/InformationTheory/Coding/InterleavedReedSolomon/KeyEquation.lean` to connect `glzKeyEqMatrix` at $d_g = 0$ directly to `PaperLib.InformationTheory.Coding.sprKeyEquationMatrix`. Cited prior-work literature-review theorems in Section 2 (Theorems 2 and 3, stated without proof in the source) and the SageMath numerical experiments in Section 4 are outside the scope of `Papers/arxiv_1907_04401`; independent standalone `PaperLib` modules (`InterleavedReedSolomon/{Basic,BKY,BMS}.lean`, not imported by this package) separately formalize interleaved Reed–Solomon codes and the BKY and BMS bounds.

## Module Map

| Source Location (`arXiv:1907.04401v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(2) | `Papers/arxiv_1907_04401/LinearSystemSetup.lean` | `liftRatFuncMat`, `evalPolyMat`, `tupleGcd`, `IsTupleCoprime`, `IsReducedRationalSolution`, `existsUnique_reduced_rational_solution` |
| Section 2, Eqs. (3)–(4), Theorem 1 | `Papers/arxiv_1907_04401/LinearSystemSetup.lean` | `lBK`, `errorSet`, `rankDropSet`, `errorLocator`, `IsKaltSolution`, `kalt_boyer_solution_factorization`, `kalt_boyer_reconstruction` |
| Section 3, Eq. (6), Remark 2 | `Papers/arxiv_1907_04401/KeyEquations.lean` | `lGLZ`, `le_lGLZ_iff`, `mul_sub_ge_of_lGLZ_le`, `lGLZ_le_lBK` |
| Section 3, Eqs. (7)–(8), Remark 3, Proposition 1 | `Papers/arxiv_1907_04401/KeyEquations.lean` | `augCoeffMat`, `rank_augCoeffMat_eq_of_square`, `rank_augCoeffMat_cases`, `kernel_generator_ratio_eq`, `extractedPointwiseSol`, `extractedPointwiseSol_eq_of_not_mem_errorSet` |
| Section 2 Remark 1 & Eq. (5); Section 3 Eq. (9), Lemma 1 | `Papers/arxiv_1907_04401/KeyEquations.lean` | `IsGLZKeySolution`, `glzKeyEqMatrix`, `glzKeyEqMatrix_eq_sprKeyEquationMatrix_of_dg_zero`, `kerGlzKeyEqEquiv`, `glzErrorLocatorSolution`, `glzSpliceY`, `exists_finrank_ker_glzKeyEqMatrix_eq_one` |
| Section 3, Theorem 4 & Remark 4 | `Papers/arxiv_1907_04401/MainTheorem.lean` | `glzTruncMatrix`, `finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc`, `glz_finset_card_bound`, `glz_unique_kernel_prob_bound`, `glz_blackbox_prob_bound` |
| Section 3, Algorithm 1 & Rectangular Extension | `Papers/arxiv_1907_04401/MainTheorem.lean` | `glzAlgorithmRecover`, `glzAlgorithmRecover_eq_some_of_finrank_eq_one`, `glzAlgorithmRecover_prob_success`, `glzRectangularY`, `glz_rectangular_unique_kernel_prob_bound` |
| Concrete Witnesses | `Papers/arxiv_1907_04401/WitnessesAndErrata.lean` | `witness_reduced_sol`, `witness_lGLZ_lt_lBK`, `witness_finrank_eq_one`, `witness_algorithm_recovers`, `witness_degenerate_finrank_gt_one`, `witness_prob_bound_instantiation` |
| Imported Dependency: SPR Key Equations | `PaperLib/InformationTheory/Coding/InterleavedReedSolomon/KeyEquation.lean` | `PaperLib.InformationTheory.Coding.IsSPRInstance`, `PaperLib.InformationTheory.Coding.sprErrorLocator`, `PaperLib.InformationTheory.Coding.sprKeyEquationMatrix`, `PaperLib.InformationTheory.Coding.kerSprKeyEquationEquiv` |

## Source & Attribution

- **Title**: *Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes*
- **Author(s)**: E. Guerrini, R. Lebreton, I. Zappatore
- **Copyright**: Copyright © 2019 E. Guerrini, R. Lebreton, I. Zappatore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.04401 (`arXiv:1907.04401v1`); DOI: https://doi.org/10.1109/ISIT.2019.8849582; 2019 IEEE International Symposium on Information Theory (ISIT)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
