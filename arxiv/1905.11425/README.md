# Finite-Sample Analysis of Nonlinear Stochastic Approximation with Applications in Reinforcement Learning (`arXiv:1905.11425v7`)

Formalization in Lean 4 of Zaiwei Chen, Sheng Zhang, Thinh T. Doan, John-Paul Clarke, and Siva Theja Maguluri, *"Finite-Sample Analysis of Nonlinear Stochastic Approximation with Applications in Reinforcement Learning"* (`arXiv:1905.11425v7`, `math.OC`, 2019–2022), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record hypotheses made explicit during the Lean 4 formalization of `arXiv:1905.11425v7` (`QLFA_Paper.tex`).

### 1. Non-Degeneracy Guard in Lemma 6.1 (`stabilityRatio_eq_inf_inv_maxEigenvalue`)

- **Source location**: `QLFA_Paper.tex`, Appendix B.4, Lemma 6.1.
- **Note**: Lemma 6.1 expresses the stability ratio $\omega(\pi)$ over deterministic policies $b \in \mathcal{A}^{\mathcal{S}}$ as
  $$\omega(\pi) = \min_{b \in \mathcal{A}^{\mathcal{S}}} \frac{1}{\lambda_{\max}(\Sigma_{\mu,\pi}^{-1/2} \Sigma_{\mu,b} \Sigma_{\mu,\pi}^{-1/2})}.$$
  Even when $d > 0$ and the full feature matrix has linearly independent columns (making $\Sigma_{\mu,\pi}$ positive definite whenever $\mu(s) > 0$ and $\pi(a \mid s) > 0$), a particular deterministic policy $b$ can still yield $\Sigma_{\mu,b} = 0$ and hence $\lambda_{\max}(\Sigma_{\mu,\pi}^{-1/2} \Sigma_{\mu,b} \Sigma_{\mu,\pi}^{-1/2}) = 0$. For instance, with a 1-state, 2-action, $d = 1$ MDP and features $\phi(s_0, a_0) = 0$, $\phi(s_0, a_1) = 1$ under $\pi = (1/2, 1/2)$, one has $\omega(\pi) = 1/2 > 0$ whereas the deterministic policy $b \equiv a_0$ gives $\Sigma_{\mu,b} = 0$. Our formalization of `stabilityRatio_eq_inf_inv_maxEigenvalue` (`StabilityRatio.lean`) therefore states `0 < d` and `∀ b, 0 < maxEigenvalue (normalizedCovMatrix φ π μ b)` explicitly; this holds automatically whenever every deterministic policy $b$ puts nonzero mass on a nonzero feature vector $\phi(s, b(s)) \neq 0$.

### 2. Non-Degeneracy Hypotheses in Constant Step-Size Bounds (`Corollary 1` & `Theorem 3.1 (1)`)

- **Source location**: `QLFA_Paper.tex`, Section 2.1 (Corollary 1) and Section 3.2 (Theorem 3.1 (1)).
- **Note**: Using Definition 2.1's unscaled mixing time $t_\delta = \min\{k \ge 0 \mid \sup_x \|\kappa^k(x,\cdot) - \mu\|_{\mathrm{TV}} \le \delta\}$, a nontrivial measurable state space (`[Nontrivial 𝒳] [MeasurableSingletonClass 𝒳]`, or `Nontrivial (QTransition S A P π)`) together with $\epsilon < 1/2$ guarantees $1 \le t_\epsilon$. Without these non-degeneracy conditions, one can have $t_\epsilon = 0$ on a singleton state space (or for $\epsilon \ge 1/2$ on a symmetric 2-state chain), making $\epsilon\, t_\epsilon = 0$ satisfy the small step-size budget vacuously even when $\epsilon$ is near $1$. Since $t_\epsilon \ge 1$ and $\epsilon\, t_\epsilon < c_0 / (130 L^2)$ with $c_0 \le L$ and $1 \le L$ already imply $\epsilon < 1/130 < 1/2$, explicitly assuming `[Nontrivial 𝒳]` (respectively `Nontrivial (QTransition S A P π)`) and $\epsilon < 1/2$ rules out degenerate cases without narrowing the intended regime. In addition, Condition 2.1 uses the strict inequality $\alpha_{k-t_k, k-1} < c_0 / (130 L^2)$ in place of $\le$.

## Source & Attribution

- **Title**: *Finite-Sample Analysis of Nonlinear Stochastic Approximation with Applications in Reinforcement Learning*
- **Author(s)**: Zaiwei Chen, Sheng Zhang, Thinh T. Doan, John-Paul Clarke, Siva Theja Maguluri
- **Copyright**: Copyright © 2019–2022 Zaiwei Chen, Sheng Zhang, Thinh T. Doan, John-Paul Clarke, Siva Theja Maguluri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.11425 (`arXiv:1905.11425v7`, `QLFA_Paper.tex`); *Annals of Applied Probability* / arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, assumptions, lemmas, propositions, theorems, and corollaries of `arXiv:1905.11425v7` (`QLFA_Paper.tex`):

1. **Nonlinear Stochastic Approximation under Markovian and Martingale Difference Noise (Section 2 & Appendix A)**:
   - General measurable-space recursion $\theta_{k+1} = \theta_k + \alpha_k (F(X_k, \theta_k) + w_k)$, stationary mean field $\bar{F}(\theta) = \int_{\mathcal{X}} F(x, \theta)\,\mu(dx)$, uniform $L_1$-Lipschitz and affine growth bounds (Assumption 2.1), exponential dissipativeness with parameter $c_0$ (Assumption 2.2), uniform geometric ergodicity on a measurable state space $\mathcal{X}$ with total-variation mixing time $t_\delta$ and logarithmic mixing bound $t_\delta \le L_3(\ln(1/\delta) + 1)$ (Assumption 2.3), adapted martingale difference noise $\{w_k\}$ with $L = L_1 + L_2 \ge 1$ (`IsMartingaleDiffNoise`), Radon–Nikodym total-variation bound (Lemma 5.1), and step-size Condition 2.1 (`IsValidSAStepSize`).
   - One-step norm and pathwise iterate increment bounds (Lemmas 2.1 and 2.3), Markov mixing bias bound (Lemma 2.2), noise and stochastic error bounds with constants $128 L^2$ and $130 L^2$ (Lemma 2.4), one-step mean-square error recursion (Lemma 2.5), and the general finite-sample convergence bound (Theorem 2.1).
   - Explicit finite-sample convergence rates for constant step sizes $\alpha_k \equiv \epsilon$ (Corollary 1) and existential `(L₃, h, K)` bounds for diminishing step sizes $\alpha_k = \epsilon / (k + h)^\xi$ across all regimes $\xi = 1$ ($c_0 \epsilon < 1$, $c_0 \epsilon = 1$, $c_0 \epsilon > 1$) and $\xi \in (0, 1)$ (Corollary 2).

2. **$Q$-Learning with Linear Function Approximation (Section 3 & Appendix B)**:
   - Finite discounted Markov decision processes, augmented state-action-next-state Markov chain $X_k = (s_k, a_k, s_{k+1})$, linear $Q$-learning operator, normalized linearly independent features and exploratory behavior policies (Assumption 3.1), and behavior-policy contraction with margin $\kappa$ (Assumption 3.2, including equivalence with strict inequality on nonzero parameters).
   - Verification of the general stochastic approximation hypotheses for linear $Q$-learning (Proposition 3.1 (1)–(3), including 1-step total-variation mixing inheritance `jointTransitionMatrix_tvDistVec_succ_le`), and finite-sample mean-square error bounds for constant and diminishing step sizes (Theorem 3.1 (1)–(2) with $260 M^2$ and existential `(M₁, h, K')`).
   - Behavior-policy stability analysis in the one-dimensional case $d = 1$ (Example 1, Proposition 3.2) and infeasibility in the full-dimensional tabular case $d = |\mathcal{S}||\mathcal{A}|$ when $\gamma^2 \ge 1 / |\mathcal{A}|$ (Example 2, Proposition 3.3), the stability ratio $\omega(\pi)$ and its generalized-eigenvalue formula over deterministic policies (Section 3.4, Appendix B.4 Lemma 6.1), and a concrete non-degenerate 2-state, 2-action, $d = 1$ MDP witness.

3. **Scope Notes**:
   - Section 3.4 (`Figures 1–4`) and Appendix D (`Section Numerical Simulations`) report empirical simulation experiments on Baird's counterexample and gridworld/frozen-lake domains; the analytical stability criterion $\omega(\pi) > \gamma^2$ and generalized eigenvalue formula are formalized, while numerical trajectory simulations are empirical illustrations outside the theorem list.

## Module Structure

| File | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [`StochasticApproximation.lean`](Papers/arxiv_1905_11425/StochasticApproximation.lean) | Section 2, Appendix A | `saIter`, `barF`, `IsUniformLipschitzSA`, `IsExponentiallyDissipativeSA`, `IsGeomErgodicChain`, `IsMartingaleDiffNoise`, `saMixingTime`, `IsGeomErgodicChain.exists_mixingTime_le_log_add_one`, `IsIrreducibleAperiodicChain.exists_isGeomErgodicChain`, `IsValidSAStepSize`, `effectiveStepSize` |
| [`FiniteSampleBounds.lean`](Papers/arxiv_1905_11425/FiniteSampleBounds.lean) | Section 2.1–2.2, Appendix A.3–A.7 | `saIter_norm_sub_le_left`, `saIter_norm_sub_le_right`, `norm_integral_sub_integral_le_two_mul_saTvNorm`, `norm_markovExpectation_sub_barF_le`, `saIter_term_c_bound`, `saIter_term_b_bound`, `saIter_one_step_mse_bound`, `saIter_mse_bound` |
| [`StepSizeSchedules.lean`](Papers/arxiv_1905_11425/StepSizeSchedules.lean) | Section 2.1, Appendices A.1–A.2 | `constantStepSize_isValidSAStepSize`, `constantStepSize_rhs_le`, `diminishingStepSize`, `exists_diminishingStepSize_isValidSAStepSize`, `diminishingBoundRHS_xi_one_lt`, `diminishingBoundRHS_xi_one_eq`, `diminishingBoundRHS_xi_one_gt`, `diminishingBoundRHS_xi_lt_one` |
| [`QLearningBounds.lean`](Papers/arxiv_1905_11425/QLearningBounds.lean) | Section 3.1–3.2, Appendix B.1 | `QTransition`, `jointTransitionMatrix`, `jointStationaryDist`, `qLearningF`, `qLearningBarF`, `IsNormalizedLinearlyIndependentFeatures`, `IsExploratoryBehaviorPolicy`, `HasBehaviorPolicyContraction`, `exists_hasBehaviorPolicyContraction_iff_strict`, `jointChain_isIrreducibleAperiodic`, `jointTransitionMatrix_tvDistVec_succ_le`, `qLearningF_isUniformLipschitz`, `qLearningBarF_isExponentiallyDissipative` |
| [`MainCorollaries.lean`](Papers/arxiv_1905_11425/MainCorollaries.lean) | Sections 2.1 & 3.2 | `saIter_constant_step_size_bound`, `saIter_diminishing_step_size_xi_one_lt`, `saIter_diminishing_step_size_xi_one_eq`, `saIter_diminishing_step_size_xi_one_gt`, `saIter_diminishing_step_size_xi_lt_one`, `qLearning_constant_step_size_bound`, `qLearning_diminishing_step_size_bound` |
| [`StabilityExamples.lean`](Papers/arxiv_1905_11425/StabilityExamples.lean) | Section 3.3, Appendices B.2–B.3 | `oneDimWeakerCondition_imp_drift_neg`, `oneDimODE_isGloballyAsymptoticallyStableIn_iff`, `fullDimension_infeasible_of_gamma_sq_ge_inv_card` |
| [`StabilityRatio.lean`](Papers/arxiv_1905_11425/StabilityRatio.lean) | Section 3.4, Appendix B.4 | `stabilityRatio`, `exists_hasBehaviorPolicyContraction_iff_gamma_sq_lt_stabilityRatio`, `stabilityRatio_eq_inf_inv_maxEigenvalue`, `exists_nondegenerate_qLearning_witness` |
