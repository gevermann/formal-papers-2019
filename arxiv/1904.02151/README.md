# Solvable Dynamical Systems in the Plane with Polynomial Interactions (`arXiv:1904.02151v1`)

Lean 4 formalization of Francesco Calogero and Farrin Payandeh, *Solvable Dynamical Systems in the Plane with Polynomial Interactions* (`arXiv:1904.02151v1`), built on `Mathlib`, `TauCeti`, and paper-independent `PaperLib` modules.

## Source & Attribution

- **Title**: *Solvable Dynamical Systems in the Plane with Polynomial Interactions*
- **Author(s)**: Francesco Calogero, Farrin Payandeh
- **Copyright**: Copyright © 2019 Francesco Calogero, Farrin Payandeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02151 (`arXiv:1904.02151v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three minor, locally repairable sign/condition discrepancies in `main.tex` (`arXiv:1904.02151v1`) were identified during formalization; each has a verified counterexample and a sharp repaired theorem in `Papers.arxiv_1904_02151`:

1. **Subsection 3.2 polynomiality criterion and $\dot{x}_2$ argument typo (`main.tex:624–627, 641–644`, Eqs. (38)–(39))**:
   - The vanishing condition $x^2 f_1(-3x, -x^3) - f_3(-3x, -x^3) = 0$ (Eq. (39)) alone does not ensure divisibility of the numerators of Eq. (38) by $x_1(x_1 - x_2)$, as witnessed by $f_1 = 0$, $f_3(y_1, y_3) = y_1^3 - 27 y_3$ (`Papers.arxiv_1904_02151.cond3_insufficient_for_polynomiality`).
   - **Sharp repair**: Requiring additionally that $f_3(y_1, 0) = 0$ for all $y_1$ yields divisibility by $x_1(x_1 - x_2)$ and polynomial right-hand sides (`cond3_polynomiality_of_vanish_zero`, `cond3_exists_poly_rhs_of_vanish_zero`).
   - Additionally, Eq. (38) (`main.tex:624–627`) prints the second argument of $f_1, f_3$ in $\dot{x}_2$ as $x_1^2 + 2x_1x_2$ (corresponding to $y_2$) rather than $-x_1^2 x_2$ ($y_3$), breaking divisibility by $x_1(x_1 - x_2)$ (`ex3_printed_xdot2_typo_counterexample`); using $-x_1^2 x_2$ restores polynomiality.

2. **Subsection 3.2 sign conventions for Example 3 (`main.tex:673–674, 693–694`, Eqs. (13), (42), (44))**:
   - Under $\beta_1 = 3\alpha_1$, $\beta_2 = 3\alpha_2$ (Eq. (42)), substituting $a = \alpha_1$, $b = -\alpha_2$ (`main.tex:673–674`) into Eq. (30) yields $\dot{x}_n = x_n(a + b x_1^2 x_2)$ (`example3PlusVec`), which differs in the sign of $b$ from Example 3 (Eq. (13), `main.tex:265`, $\dot{x}_n = x_n(a - b x_1^2 x_2)$) whenever $b \neq 0$ (`Papers.arxiv_1904_02151.example3_paper_sign_counterexample`).
   - Likewise, Eq. (44) (`main.tex:693–694`) prints $1 - (b/a) y_3(0)[1 - \exp(3at)]$, matching $a = \alpha_1, b = -\alpha_2$ and `example3PlusVec` (`example3_paper_phi_branch_sol`, `example3_paper_phi_cpow_sol`).
   - **Sharp repair**: Literal Example 3 (Eq. (13)) corresponds to $a = \alpha_1$, $b = +\alpha_2$ and $1 + (b/a) y_3(0)[1 - \exp(3at)]$ (`example3_to_auxEx3`, `auxEx3_to_example3`, `example3_repaired_branch_sol`, `example3_repaired_cpow_sol`).

3. **Subsection 4.1 affine inverse and $\dot{\xi}_2$ coefficients (`main.tex:861–863, 891–926`, Eqs. (52), (54), (56), (58), (60), (62))**:
   - The printed inverse formula for $\xi_2(t)$ in Eq. (52) (`main.tex:861–863`) omits an overall minus sign relative to Cramer's rule $\xi_2 = u^{-1}(-u_{21}(x_1 - u_{10}) + u_{11}(x_2 - u_{20}))$ (`Papers.arxiv_1904_02151.paperInv_one_eq_neg_trueInv_one`, `paperInv_not_left_inverse`).
   - The same sign omission propagates into the printed coefficients $A_2, B_{2n}, C_{2n}, C_{23}$ (Eqs. (56), (58), (60), (62); `main.tex:891–926`) for $\dot{\xi}_2$ in Eq. (54) (`paperXiVec_one_eq_neg_invLinear_one`, `paperXiVec_ne_true_transformed_example1`).
   - **Sharp repair**: Using `trueInv` and negating the second component (`trueXiVec`) restores exact invertibility (`trueInv_forward`, `forward_trueInv`) and the exact affine conjugation of Example 1 (`invLinear_example1Vec_forward`, `isExample1SolOn_affine_iff`).

*(Prose note on Remark 1.1, `main.tex:286–289`: The Subsection 4.2 time-amplitude transformation maps a homogeneous system $\dot{x}_n = f_n(x_1, x_2)$ of degree $p \neq 1$ to $\dot{w}_n = \frac{\alpha}{p-1} w_n + f_n(w_1, w_2)$. For Examples 3 ($p=4$) and 4 ($p=3$), this linear term recovers nonzero $a$ directly from $a = 0$ (`example3_isochronous_ode`, `example4_isochronous_ode`), whereas for Examples 1 and 2 ($p=2$, where $a$ is a constant term) the $a = 0$ homogeneous systems acquire linear terms $\alpha w_n$ (`example1_isochronous_ode`, `example2_isochronous_ode`).)*

## Module Structure

### Reusable `PaperLib` Modules
- `PaperLib/Analysis/Polynomial/RootEvolution.lean`: Time-dependent monic polynomial root-coefficient derivative identities (general $N$ and $N=2$), bivariate diagonal divisibility ($X_0 - X_1 \mid P$), polynomiality quotient extraction under $x f_1(-2x, x^2) + f_2(-2x, x^2) = 0$, and double-root cubic differential identities (all three coordinate pairs and root-reconstruction converses).
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/AnharmonicOscillator.lean`: Complex and real Jacobi elliptic `sn` solutions of $\ddot{y}_1 = 8\beta_1(\beta_0 y_1 + \beta_1 y_1^3)$, algebraic modulus relation, and real initial-value existence.
- `PaperLib/Analysis/ODE/IsochronousScaling.lean`: Calogero's exponential time-amplitude scaling $w(t) = \exp(\alpha t / (p-1)) x((e^{\alpha t} - 1)/\alpha)$ for homogeneous vector fields of degree $p \neq 1$, autonomous ODE transformation theorems, and rational-period isochrony when $\alpha = i\omega$, $p \in \mathbb{Q} \setminus \{1\}$.

### Paper Modules (`Papers/arxiv_1904_02151/`)
- `Papers/arxiv_1904_02151/Defs.lean`: Vector fields and ODE solution predicates for Examples 1–4 (`example1Vec`–`example4Vec`, `example3PlusVec`), Vieta and double-root cubic maps (`vietaQuadraticMap`, `doubleRootCubicMap`), auxiliary coefficient vector fields (`auxAnharmonicVec`, `auxEx3Vec`, `auxEx4Vec`), affine parameter structures (`AffinePlaneParams`), planar Euclidean 2-vector maps (`PlaneVec`, `complexToPlaneVec`, `conjPlaneVec`, `planarTriple`, `planarEx1Vec`), and `nonvacuity_paper_carriers`.
- `Papers/arxiv_1904_02151/RootPolynomialSystems.lean`: Section 1 (general $N$-root and $N=2$ root-evolution identities, diagonal divisibility polynomiality, Remark 1.1 parameter rescalings for Examples 1–4) and Section 2 (Example 1 auxiliary system, second-order anharmonic oscillator reduction, explicit Jacobi elliptic `sn` solution, Remark 2.1 modulus quadratic, and `nonvacuity_example1_jacobi_solution`).
- `Papers/arxiv_1904_02151/DoubleRootCubicSystems.lean`: Section 3 preamble (double-root cubic factorization, Vieta relations, and three coordinate-pair ODE identities, Eqs. (25)–(31)) and Subsection 3.1 (Example 2 polynomiality, parameter condition, forward/backward ODE reductions, and complex/real Jacobi elliptic `sn` solutions).
- `Papers/arxiv_1904_02151/Example3System.lean`: Subsection 3.2 (Example 3 polynomiality counterexample/repair, Eq. (38) typo counterexample, sign discrepancy counterexample and sharp repairs A and B, explicit solutions, and Remark 3.2.1 monodromy periodicity with both $T$-strict and $T/3$-periodic non-degenerate witnesses).
- `Papers/arxiv_1904_02151/Example4System.lean`: Subsection 3.3 (Example 4 unconditional polynomiality sufficiency, parameter condition, forward/backward ODE reductions, explicit square-root solutions, and periodicity) plus `nonvacuity_doubleRootCubic_systems`.
- `Papers/arxiv_1904_02151/VariantsAndPlanarVectors.lean`: Section 4 covering Subsection 4.1 (affine conjugation, sign-error counterexample and repair, homogeneous reduction), Subsection 4.2 (isochronous scaling and periodicity for Examples 1–4 and their origin-fixing affine generalizations), Subsection 4.3 (`O(2)`-covariant real planar 2-vector reformulations for Examples 1–4), and `nonvacuity_section4_variants`.

## Source-to-Lean Correspondence

| Source Section / Equation(s) | Key Lean Declarations (`Papers.arxiv_1904_02151.*`) |
| --- | --- |
| §1 Eqs. (1)–(2) | `paperMonicPoly`, `paperMonicPoly_eval_eq_prod`, `hasDerivAt_root_eq_paper` |
| §1 Eqs. (3)–(7) | `hasDerivAt_quadraticRoot_paper`, `isRootGeneralSolOn_of_isAuxGeneralSolOn`, `isAuxGeneralSolOn_of_isRootGeneralSolOn`, `vietaQuadraticMap_poly_eq` |
| §1 Eqs. (8)–(10) | `polynomiality_of_diag_cond`, `isPolyODE_of_diag_cond` |
| §1 Examples 1–4 (Eqs. (11)–(14)) | `example1Vec`–`example4Vec`, `IsExample1SolOn`–`IsExample4SolOn` |
| §1 Remark 1.1 (`main.tex:280–292`) | `example1_rescale_to_unit`–`example4_rescale_to_unit`, `example1_rescale_transport`–`example4_rescale_transport` |
| §2 Example 1 (Eqs. (15)–(24)), Remark 2.1 | `example1_diag_cond_iff`, `isAuxAnharmonicSolOn_of_isExample1SolOn`, `isExample1SolOn_of_isAuxAnharmonicSolOn`, `hasDerivAt_deriv_example1_aux`, `isAuxAnharmonicSolOn_of_secondOrder`, `example1AnharmonicPair_solves`, `example1_real_ivp_solvable`, `remark21_modulus_quadratic_iff`, `remark21_quadratic_vieta`, `remark21_reciprocal_root`, `nonvacuity_example1_jacobi_solution` |
| §3 Preamble Eqs. (25)–(31) | `doubleRootCubic_factorization`, `doubleRootCubic_vieta_vanishing`, `doubleRootCubic_pairOneTwo` (`_converse`), `doubleRootCubic_pairOneThree` (`_converse`), `doubleRootCubic_pairTwoThree` (`_converse`) |
| §3.1 Example 2 (Eqs. (32)–(36)) | `cond2_dvd_numerators`, `cond2_exists_poly_rhs`, `example2_param_condition_iff`, `example2_to_auxAnharmonic`, `auxAnharmonic_to_example2`, `example2_auxAnharmonic_sn_sol`, `example2_auxAnharmonic_real_sn_sol` |
| §3.2 Example 3 (Eqs. (37)–(44)), Remark 3.2.1 | `cond3_insufficient_for_polynomiality`, `cond3_polynomiality_of_vanish_zero`, `ex3_printed_xdot2_typo_counterexample`, `example3_param_condition_iff`, `example3_paper_sign_counterexample`, `example3_to_auxEx3`, `auxEx3_to_example3`, `example3_repaired_branch_sol`, `example3_repaired_cpow_sol`, `example3_paper_phi_branch_sol`, `example3_paper_phi_cpow_sol`, `example3_y3_periodic_third`, `example3_branch_periodic`, `example3_remark321_T_not_Tdiv3_witness`, `example3_remark321_Tdiv3_witness` |
| §3.3 Example 4 (Eqs. (45)–(50)) | `cond4_dvd_numerators`, `cond4_exists_poly_rhs`, `example4_param_condition_iff`, `example4_to_auxEx4`, `auxEx4_to_example4`, `example4_branch_sol`, `example4_cpow_sol`, `example4_branch_periodic`, `nonvacuity_doubleRootCubic_systems` |
| §4.1 First variant (Eqs. (51)–(62)) | `trueInv_forward`, `forward_trueInv`, `paperInv_one_eq_neg_trueInv_one`, `paperInv_not_left_inverse`, `invLinear_example1Vec_forward`, `paperXiVec_one_eq_neg_invLinear_one`, `paperXiVec_ne_true_transformed_example1`, `isExample1SolOn_affine_iff`–`isExample4SolOn_affine_iff`, `trueXiVec_zero_smul` |
| §4.2 Second variant (Eqs. (63)–(66)) | `example1Vec_zero_hom`–`example4Vec_zero_hom`, `example1_isochronous_ode`–`example4_isochronous_ode`, `example1_isochronous_periodic`–`example4_isochronous_periodic`, `affine_example1_isochronous_ode`–`affine_example4_isochronous_ode` |
| §4.3 Third variant (Eqs. (67)–(69)) | `planarTriple_equivariant`, `complexToPlaneVec_example1Vec`, `isExample1SolOn_iff_planar`, `planarEx1Vec_equivariant`, `planarEx2Vec`–`planarEx4Vec`, `isExample2SolOn_iff_planar`–`isExample4SolOn_iff_planar`, `planarEx2Vec_equivariant`–`planarEx4Vec_equivariant`, `planarEx3ComplexVec`, `planarEx4ComplexVec`, `nonvacuity_section4_variants` |
