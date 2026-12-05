# Quantum Algorithms for Second-Order Cone Programming and Support Vector Machines (`arXiv:1908.06720`)

Lean 4 (`v4.36.0`) formalization of Iordanis Kerenidis, Anupam Prakash, and Dániel Szilágyi, *"Quantum algorithms for Second-Order Cone Programming and Support Vector Machines"* (`arXiv:1908.06720`, DOI `10.22331/q-2021-04-08-427`).

Every compiled mathematical definition, proposition, claim, lemma, theorem, and SVM-to-SOCP reduction in `main.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Section 5.2 (`main.tex:796-823`) consists purely of empirical simulation plots on synthetic random instances and contains no theorem statements.

## Source & Attribution

- **Title**: *Quantum algorithms for Second-Order Cone Programming and Support Vector Machines*
- **Author(s)**: Iordanis Kerenidis, Anupam Prakash, Dániel Szilágyi
- **Copyright**: Copyright © 2019 Iordanis Kerenidis, Anupam Prakash, Dániel Szilágyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.06720 (`arXiv:1908.06720`); DOI: https://doi.org/10.22331/q-2021-04-08-427
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Libraries

The formalization is organized into 13 focused submodules re-exported by `Papers/arxiv_1908_06720.lean` under `namespace Papers.arxiv_1908_06720`:

| Module | Summary |
| :--- | :--- |
| `JordanAlgebra.lean` | Single-block Lorentz cones, spin-factor Euclidean Jordan algebra, arrow matrices, Jordan frames (Propositions 1–2), norms, quadratic representations |
| `QuadRepAnalysis.lean` | Spectral functional calculus for quadratic representations, operator-norm identities, cone preservation, arrow-matrix inversion |
| `SingleBlockBounds.lean` | Single-block `R_{x, s}`, inverse Lipschitz bound, non-associativity counterexample |
| `BlockAlgebra.lean` | Product Lorentz cones, block Jordan algebra (Claim 1, Proposition 3, Claim 3), SOCP primal/dual, central path, Lemma 1 |
| `NewtonIteration.lean` | Rescaling (Claims 2 and 4), Newton-system existence/uniqueness, Lemmas 2–5, Theorem 4 (formal and informal) |
| `NewtonWitnesses.lean` | Non-vacuity witness for Theorem 4 and counterexamples for Lemmas 4–5 and Theorem 4 |
| `QuantumBlockEncoding.lean` | Section 2.4 block-encoding definitions, unitary dilation, QRAM sum trees, Householder state preparation, Theorem 1 (`qbe`) + witness |
| `ChebyshevApproximation.lean` | Odd Chebyshev inversion polynomial (`invPoly`) and uniform singular-value amplification (`ampPoly`) |
| `AmplitudeAmplification.lean` | Exact amplitude amplification, spectral functional calculus bounds, dyadic VTAA RMS bounds, discrete QAE phase-grid error bounds |
| `QuantumLinearAlgebra.lean` | Theorem 2 (`qlsa`) Parts 1–3 (inversion, matrix-vector multiplication, norm estimation) + `2 × 2` witness |
| `VectorStateTomography.lean` | Theorem 3 (`vector state tomography`) via Bernstein concentration on product quantum measurement PMFs + witness |
| `ConvergenceAndFeasibility.lean` | Multi-iteration QIPM trace, Theorem 5 (`thm:runtime`), Theorem 6 (`thm:feasibility`) + witness |
| `SVMReduction.lean` | Soft-margin SVM & LS-SVM formulations, epigraph identity, counterexamples to unadjusted eq. (8), repaired exact SOCP reductions |

Upstream library modules reused directly:
- **`TauCeti`**: `TauCeti.Analysis.Matrix.FunctionalCalculus` (Hermitian continuous functional calculus `cfc` on real symmetric matrices).
- **`CslibFrontier` / `Cslib`**: `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`), `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup` (`Matrix.unitaryGroup`), `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.pi`).
- **`Mathlib`**: `Matrix.IsHermitian` spectral theorem (`eigenvectorBasis`, `eigenvalues`), `EuclideanSpace`, `Polynomial.Chebyshev`, `PMF`, and real/complex analysis.

## Source-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_1908_06720`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| SOCP primal & dual (`prob:SOCP primal`/`dual`, L166–190) | `SOCP`, `SOCP.IsPrimalFeasible`, `SOCP.IsDualFeasible`, `SOCP.IsStrictlyFeasible`, `SOCP.weak_duality` | `BlockAlgebra.lean` |
| Spin-factor Jordan algebra & arrow matrix (L191–220) | `lorentzCone`, `lorentzConeInterior`, `jordanUnit`, `jordanMul`, `arwMatrix` | `JordanAlgebra.lean` |
| Proposition 1: Jordan frames (L221–228) | `proposition_jordanFrame`, `counterexample_jordanFrame_dim_one` | `JordanAlgebra.lean` |
| Proposition 2: Lorentz cone via eigenvalues (L230–236) | `proposition_lorentzCone_iff`, `proposition_lorentzCone_interior_iff` | `JordanAlgebra.lean` |
| Quadratic representation `Q_x` (`qrep`, L252) | `quadRep`, `sqrtQuadRep`, `quadRep_eq_block` | `JordanAlgebra.lean` |
| Claim 1: Algebraic properties (L275–284) | `claim1_algebraic_properties`, `blockSpecNorm_eq_zero_iff` | `BlockAlgebra.lean` |
| Proposition 3: Properties of `Q_x` (L288–296) | `proposition3_quadRep_properties` | `BlockAlgebra.lean` |
| Central path & Newton system (`eq:Newton system`, L298–330) | `dualityGap`, `centralPathDist`, `centralPathNbhd`, `SOCP.IsNewtonSolution`, `newton_system_exists_unique` | `BlockAlgebra.lean`, `NewtonIteration.lean` |
| Definition: `(ζ, ℓ)` block encoding & `sym(B)` (L341–346) | `IsBlockEncoding`, `IsRectBlockEncoding`, `IsBlockEncoding.opNorm_le`, `exists_blockEncoding_of_opNorm_le` | `QuantumBlockEncoding.lean` |
| Theorem 1: Block encodings using QRAM (`qbe`, L348–354) | `QRAMTree`, `QRAMMatrixTree`, `theorem1_qram_state_prep`, `theorem1_qram_block_encoding`, `witness_theorem1_nonvacuous` | `QuantumBlockEncoding.lean` |
| Theorem 2: Quantum linear algebra (`qlsa`, L358–366) | `theorem2_qlsa_inversion`, `theorem2_qlsa_mul`, `theorem2_qlsa_norm_est`, `witness_theorem2_nonvacuous` | `QuantumLinearAlgebra.lean` |
| Theorem 3: Vector state tomography (L369–371) | `tomographyDistribution`, `theorem3_vector_state_tomography`, `witness_theorem3_nonvacuous` | `VectorStateTomography.lean` |
| Algorithm 1 (`alg:qipm`, L377–392) | `QIPMTrace`, `iterPrecision`, `qipmIterationCount` | `ConvergenceAndFeasibility.lean` |
| Theorem 4 (informal): Per-iteration correctness (`thm:main`, L396–407) | `theorem4_informal_per_iteration` | `NewtonIteration.lean` |
| Theorem 5: QIPM runtime (`thm:runtime`, L415–421, L697–702) | `theorem5_precision_sufficient`, `theorem5_iteration_complexity`, `theorem5_runtime_bound` | `ConvergenceAndFeasibility.lean` |
| Theorem 6: Linear infeasibility (`thm:feasibility`, L423–429, L706–712) | `theorem6_exact_residuals`, `theorem6_linear_infeasibility`, `witness_theorem6_nonvacuous` | `ConvergenceAndFeasibility.lean` |
| Lemma 1: Properties of central path (L439–449) | `lemma1_central_path_properties` | `BlockAlgebra.lean` |
| Theorem 4 (formal): Per-iteration correctness (L485–497) | `theorem4_per_iteration_correctness`, `witness_theorem4_nonvacuous`, `counterexample_theorem4_alpha_le_chi` | `NewtonIteration.lean`, `NewtonWitnesses.lean` |
| Claim 2: Invariants under rescaling (L532–539) | `claim2_preserved_under_scaling` | `NewtonIteration.lean` |
| Claim 3: `R_{x, s}` bound (L548–553) | `claim3_Rxs_bound` | `BlockAlgebra.lean` |
| Claim 4: Scaled increment `Δs'` expression (L554–559) | `claim4_dss_expression` | `NewtonIteration.lean` |
| Lemma 2: Bounds for increment (L563–572) | `lemma2_bounds_for_increment` | `NewtonIteration.lean` |
| Lemma 3: Maintaining strict feasibility (`l1`, L574–576) | `lemma3_strict_feasibility` | `NewtonIteration.lean` |
| Lemma 4: Closeness to central path (L596–598) | `lemma4_central_path_sigma`, `lemma4_central_path_alpha_interval`, `lemma4_central_path_actual_gap`, `counterexample_lemma4_arbitrary_alpha` | `NewtonIteration.lean`, `NewtonWitnesses.lean` |
| Lemma 5: Duality gap decrease (`gap`, L666–668) | `lemma5_duality_gap_decrease`, `counterexample_lemma5_equality` | `NewtonIteration.lean`, `NewtonWitnesses.lean` |
| Soft-margin & LS-SVM formulations (`prob:SVM`/`prob:LS-SVM`, L741–756) | `SoftMarginSVM`, `LeastSquaresSVM` | `SVMReduction.lean` |
| Epigraph characterization & SVM-to-SOCP reduction (L760–795) | `mem_lorentzCone_epigraph_iff`, `svmToSOCP`, `svmToSOCP_equiv`, `lssvmToSOCP`, `lssvmToSOCP_equiv`, `counterexample_svm_*` | `SVMReduction.lean` |

## Formalization Notes

During formalization of `arXiv:1908.06720`, we identified several places where the compiled statements in `main.tex` require minor clarifications, explicit domain conditions, or repaired formulations. In each case, we formalize both a compiling counterexample (under standard Lean axioms) illustrating the boundary behavior of the literal statement and the corresponding sharp repaired theorem used downstream:

1. **Proposition 1 (`main.tex:221-228`, `arXiv:1908.06720`)**: The Jordan frame `{c₁, c₂}` of `x ∈ ℝⁿ` satisfies `c₁ ∘ c₂ = 0`, `c₁² = c₁`, `c₂² = c₂`, `(c_i)₀ = 1/2`, `c̄₂ = -c̄₁`, and `‖c̄₁‖ = 1/2` for block dimension `n ≥ 2` (`k > 0`). In dimension `n = 1` (`k = 0`), the tail space is `ℝ⁰`, so no vector `c ∈ ℝ¹` satisfies `‖tail c‖ = 1/2` (`counterexample_jordanFrame_dim_one`). `proposition_jordanFrame` establishes all frame identities for every `k > 0`.
2. **Remark on `‖·‖₂` (`main.tex:285`, `arXiv:1908.06720`)**: The prose following Claim 1 states that `‖·‖₂` is not a norm; in fact `blockSpecNorm_eq_zero_iff` proves `blockSpecNorm x = 0 ↔ x = 0`, so together with nonnegativity, absolute homogeneity, and the triangle inequality (`blockSpecNorm_add_le`), `‖·‖₂` is a norm on the block Jordan algebra.
3. **Quadratic representation block subscript (`qrep`, `main.tex:252`, `arXiv:1908.06720`)**: The lower-right block of `Q_x` in eq. `qrep` is written `(x₀² - ‖x̄‖²) I_n + 2 x̄ x̄ᵀ`; since `x̄ ∈ ℝⁿ⁻¹`, the identity matrix has size `(n - 1) × (n - 1)` (`I_{n-1}`), as formalized in `quadRep_eq_block`.
4. **Theorem 1 Part 2 normalization (`qbe`, `main.tex:352`, `arXiv:1908.06720`)**: The scale factor `ζ(A) = ‖A‖₂⁻¹ min(‖A‖_F, s₁(A))` is the block-encoding subnormalization of the spectrally normalized matrix `‖A‖₂⁻¹ A` (and agrees with `min(‖A‖_F, s₁(A))` when `‖A‖₂ = 1`), while unnormalized `A` has block-encoding scale `min(‖A‖_F, s₁(A)) = ‖A‖₂ · ζ(A)`. `theorem1_qram_block_encoding` proves that the same `2k`-qubit unitary `U` simultaneously block-encodes `A` with scale `blockEncodingScale A` and `‖A‖₂⁻¹ A` with scale `zetaParam A`.
5. **Claim 2 and rescaling notation (`main.tex:536, 542`, `arXiv:1908.06720`)**: Line 536 writes `‖x' ∘ s' - μ e‖` without the Frobenius subscript `F`, and line 542 omits the factor `μ` in `s_next = μ T_x⁻¹ s'_next` (cf. `s = μ T_x⁻¹ s'` at `main.tex:513`). `claim2_preserved_under_scaling` formalizes the exact Frobenius-norm invariant and rescaled updates.
6. **Non-associative inverse identity in the proof of Lemma 4 (`main.tex:633`, `arXiv:1908.06720`)**: The proof step `u⁻¹ - v⁻¹ = u⁻¹ ∘ (e - u ∘ v⁻¹)` does not hold identically in the non-associative spin-factor Jordan algebra, as demonstrated by `counterexample_jordan_nonassoc_inv`. The resulting inverse Lipschitz inequality used in Lemma 4 nevertheless holds unconditionally and is proved via spectral functional calculus and one-dimensional analysis (`frobNorm_jordanInv_sub_le`, `blockFrobNorm_inv_sub_le`).
7. **Parameter range in Lemma 4 (`lemma:we stay on central path`, `main.tex:596-598`, `arXiv:1908.06720`)**: For `η = χ = 0.01` and `ξ = 0.001`, the proof at `main.tex:626` estimates `‖(α - χ) e‖_F` using `√r` instead of `‖e‖_F = √(2r)`, so the central-path inequality does not hold for arbitrary small `0 < α ≤ χ` (`counterexample_lemma4_arbitrary_alpha`). We prove the sharp central-path preservation bounds at `σ = 1 - χ / √r` (`lemma4_central_path_sigma`), uniformly on `α ∈ [0.007, 0.01]` (`lemma4_central_path_alpha_interval`), and at the actual updated scaled duality gap `σ̄ = ⟨x'_next, s'_next⟩ / (r μ)` (`lemma4_central_path_actual_gap`).
8. **Equality vs. inequality in Lemma 5 (`gap`, `main.tex:666-668`, `arXiv:1908.06720`)**: The statement of Lemma 5 asserts exact equality `r⁻¹ ⟨x'_next, s'_next⟩ = (1 - α / √r) μ`, while its proof (`main.tex:676-683`) bounds the quadratic and perturbation terms from above. `counterexample_lemma5_equality` shows exact equality can fail, and `lemma5_duality_gap_decrease` proves the unconditional two-sided bound `(1 - 0.014 / √r) μ ≤ r⁻¹ ⟨x'_next, s'_next⟩ ≤ (1 - 0.005 / √r) μ`.
9. **Theorem 4 formal statement (`main.tex:485-497`, `arXiv:1908.06720`)**: Line 486 writes `σ = 1 - χ / √n` instead of `σ = 1 - χ / √r` (the rest of Section 4 uses the cone rank `r`); full row rank of `A` (`Function.Injective (Matrix.toEuclideanLin P.A.transpose)`) and strict primal-dual feasibility are explicit standing assumptions ensuring unique Newton steps (`newton_system_exists_unique`); and under valid tomography perturbations `‖Δx - Δx̄‖_F ≤ ξ δ`, `‖Δs - Δs̄‖_F ≤ ξ δ`, the actual gap decrease rate `ᾱ` can slightly exceed `χ = 0.01` (`counterexample_theorem4_alpha_le_chi`). `theorem4_per_iteration_correctness` and `theorem4_informal_per_iteration` prove strict feasibility, central-path maintenance at the updated gap, and `0.005 ≤ ᾱ ≤ 0.014` unconditionally.
10. **Section 5.1 SVM-to-SOCP reduction (`prob:SVM SOCP primal`, `main.tex:764-788`, `arXiv:1908.06720`)**: Three discrepancies occur in the unadjusted SOCP (8):
    - Restricting the bias to `b ≥ 0` is not without loss of generality, because negating `(w, b)` negates the margins `y_i (wᵀ x_i + b)` (`counterexample_svm_nonneg_bias`).
    - Writing the margin constraints as equalities `y_i (wᵀ x_i + b) + ξ_i = 1` without non-negative surplus slacks can make strictly feasible SVM instances infeasible (`counterexample_svm_equality_infeasible`).
    - Minimizing `t + C ∑ ξ_i` over `(t + 1; t; w) ∈ ℒⁿ⁺²` minimizes `(1/2)(‖w‖² - 1) + C ∑ ξ_i`, differing by a factor of `2` on the `t` term from `‖w‖² + C ∑ ξ_i` (`counterexample_svm_objective_factor_two`).

    We prove the exact epigraph equivalence (`mem_lorentzCone_epigraph_iff`) and formalize repaired exact SOCP reductions with split free bias `b = b⁺ - b⁻`, explicit margin surplus slacks, and exact objective weighting for both soft-margin SVM (`svmToSOCP`, rank `2m + 3`, `svmToSOCP_equiv`) and least-squares SVM (`lssvmToSOCP`, constant rank `4`, `lssvmToSOCP_equiv`).
