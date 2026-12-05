# Optimal Motion of a Scallop: Some Case Studies (`arXiv:1903.00557`)

Lean 4 formalization under standard Lean axioms of Rosario Maggistro and Marta Zoppello, *Optimal motion of a scallop: some case studies* (`arXiv:1903.00557v1`), built on `Mathlib`, `TauCeti`, `PaperLib.Analysis.ODE.Caratheodory`, and `PaperLib.Optimization.Control.BoxControl`. All declarations in `Papers/arxiv_1903_00557/` are isolated inside `namespace Papers.arxiv_1903_00557`.

## Formalization Notes

All references below are to the compiled LaTeX source `IEEEletters2.tex` (`arXiv:1903.00557v1`).

### 1. Mixed-Regime Duration and Switching Time in the Linear-Quadratic Problem (Section IV, lines 706–709, 727, 735)

- **Source statement**: In the second linear-quadratic subproblem on $[t_1, t_f]$ with $\theta(t_1) = \theta_1 > \theta_* > \theta_0 > 0$, where $\theta_* := \varepsilon \sqrt{A / B}$, lines 706–709 write
  $$u(t) = \begin{cases} -\varepsilon & t < -\sqrt{\frac{A}{B}} \log\!\Bigl(\sqrt{\frac{A}{B}}\frac{\varepsilon}{\theta_1}\Bigr), \\ -\frac{\sqrt{B}}{\sqrt{A}} \theta_1 \exp\!\Bigl(-\frac{\sqrt{B}}{\sqrt{A}} t\Bigr) & t \ge -\sqrt{\frac{A}{B}} \log\!\Bigl(\sqrt{\frac{A}{B}}\frac{\varepsilon}{\theta_1}\Bigr), \end{cases}$$
  and lines 727 and 735 give $t_2 = \sqrt{A/B} \log(\theta_1 / \theta_0)$ and $t_f = (\theta_1 - \theta_0)/\varepsilon + \sqrt{A/B} \log(\theta_1 / \theta_0)$.
- **Note**: At the threshold crossing $s_* = (\theta_1 - \theta_*)/\varepsilon$ where the saturated branch $\theta(s) = \theta_1 - \varepsilon s$ reaches $\theta_*$, the exponential tail must restart from $\theta_*$ at shifted time $s - s_*$, namely $u(s) = -\varepsilon \exp\bigl(-\sqrt{B/A}(s - s_*)\bigr)$, and requires duration $\sqrt{A/B} \log(\theta_* / \theta_0)$ to reach $\theta_0$. Using the unshifted formula on $[0, \sqrt{A/B}\log(\theta_1 / \theta_0)]$ terminates strictly above $\theta_0$ at $\theta_0 + \theta_* \bigl(\theta_1 / \theta_* - 1 - \log(\theta_1 / \theta_*)\bigr) > \theta_0$ (for instance at $A = B = 1$, $\varepsilon = 1/4$, $\theta_0 = 1/6$, $\theta_1 = 1/2$).
- **Formalization**:
  - Exact terminal state and counterexample: `Papers.arxiv_1903_00557.terminalAngle_paperLQControl2_eq`, `Papers.arxiv_1903_00557.terminalAngle_paperLQControl2_gt`, `Papers.arxiv_1903_00557.not_isLQSubproblemAdmissible_paperLQ2_counterexample` in [`Papers/arxiv_1903_00557/LinearQuadratic.lean`](Papers/arxiv_1903_00557/LinearQuadratic.lean).
  - Repaired optimal controls and global optimality for both phases with common duration $s_* + \sqrt{A/B} \log(\theta_* / \theta_0)$ and total horizon $2\bigl((\theta_1 - \theta_*)/\varepsilon + \sqrt{A/B}\log(\theta_* / \theta_0)\bigr)$: `Papers.arxiv_1903_00557.repairedLQ1_optimal`, `Papers.arxiv_1903_00557.repairedLQ2_optimal` in [`Papers/arxiv_1903_00557/LinearQuadratic.lean`](Papers/arxiv_1903_00557/LinearQuadratic.lean).

### 2. Free-Horizon Minimum-Energy Equivalence When $B = 0$ (Subsection IV.A, lines 764–781)

- **Source statement**: Fixing $B = 0$ in the free-horizon linear-quadratic problem of Section IV, lines 771–781 apply Jensen's inequality $\int_0^{t_1} \dot{\theta}(s)^2\,ds \ge (\theta_1 - \theta_0)^2 / t_1$ and conclude that equality holds only for $u \equiv \pm \varepsilon$ with $t_1 = |\theta_1 - \theta_0|/\varepsilon$, making the minimum-energy problem equivalent to the minimum-time problem.
- **Note**: When $t_1 > 0$ is a free optimization variable and $\theta_0 \ne \theta_1$, any duration $t_1 \ge |\theta_1 - \theta_0| / \varepsilon$ admits the constant control $u \equiv (\theta_1 - \theta_0) / t_1 \in [-\varepsilon, \varepsilon]$, which attains Jensen's lower bound with cost $(\theta_1 - \theta_0)^2 / t_1 \to 0$ as $t_1 \to +\infty$. Thus the free-horizon infimum is $0$ and is unattained. Equivalence with the minimum-time bang-bang control holds when either the horizon is fixed to $t_1 = |\theta_1 - \theta_0|/\varepsilon$ or a positive time-penalizing running cost $A \varepsilon^2$ is included.
- **Formalization**:
  - Free-horizon counterexample and infimum-zero proof: `Papers.arxiv_1903_00557.freeHorizon_minEnergy_counterexample`, `Papers.arxiv_1903_00557.sInf_freeHorizon_minEnergy_eq_zero` in [`Papers/arxiv_1903_00557/LinearQuadraticApprox.lean`](Papers/arxiv_1903_00557/LinearQuadraticApprox.lean).
  - Fixed-horizon and time-penalized optimality theorems: `Papers.arxiv_1903_00557.minEnergy_fixedMinTime_optimal`, `Papers.arxiv_1903_00557.penalizedMinEnergy_freeHorizon_optimal` in [`Papers/arxiv_1903_00557/LinearQuadraticApprox.lean`](Papers/arxiv_1903_00557/LinearQuadraticApprox.lean).

### 3. Single-Stroke Reachability of $\Delta x = 10$ on the Benchmark Swimmer (Subsection IV.B, lines 797–805)

- **Source statement**: Lines 798–805 fix $\Delta x = x_f - x_0 = 10$ with parameters $a = 10$, $b = 0.1$, $\xi = 1$, $\eta = 2$, $m = 1$, $m_{11} = a\pi = 10\pi$, $m_{22} = b\pi = \pi/10$, $\theta_0 = \pi/6$, $A = 1$, $B = 0$, and compare single-switching cost $J^1$ against uniform $n$-subinterval partitions realizing $\Delta x / n$ per stroke up to $n = 30$.
- **Note**: For these benchmark parameters, the maximum single-stroke forward displacement over switching angles $\theta_1 \in [0, \pi/2]$ satisfies $2 < F_2(0) - F_1(0) < 10$, so $\Delta x = 10$ exceeds the single-stroke reachable interval $(F_2(\pi/2) - F_1(\pi/2), F_2(0) - F_1(0))$ and requires $n \ge 5$ uniform strokes of displacement $10/n$ each (in particular $n = 30$). Furthermore, in Proposition 4 (lines 786–796), both the unpenalized reading $J^1(u, T) = \int_0^T \ell_0\,ds$ (for which $J^1 + 1$ coincides with the $n = 1$ instance of $J^n$) and the penalized reading $J^1 = \text{multiSwitchCost}\,\ell_0\,1$ (for which both $\inf_{n, u} J^n \le \inf_u J^1$ and $\inf_{n, u} J^n \le \inf_u (J^1 + 1)$ hold) are formalized, and the switching-penalized uniform-partition cost $J^n = T(n) + n$ grows asymptotically linearly as $n \to \infty$ even when $V_1 - V_2$ is strictly increasing on $[0, \pi/6]$.
- **Formalization**:
  - Displacement bounds and $n \ge 5$ uniform-partition solvability: `Papers.arxiv_1903_00557.scallopOneSwitchDisp_benchmark_lt_ten`, `Papers.arxiv_1903_00557.two_lt_scallopOneSwitchDisp_benchmark_zero`, `Papers.arxiv_1903_00557.existsUnique_uniformPartition_benchmark_ten`, `Papers.arxiv_1903_00557.existsUnique_uniformPartition_benchmark_thirty` in [`Papers/arxiv_1903_00557/MultiSwitching.lean`](Papers/arxiv_1903_00557/MultiSwitching.lean).

## Source & Attribution

- **Title**: *Optimal motion of a scallop: some case studies*
- **Author(s)**: Rosario Maggistro, Marta Zoppello
- **Copyright**: Copyright © 2019 Rosario Maggistro, Marta Zoppello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.00557 (`arXiv:1903.00557v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, propositions, and optimal control derivations in `IEEEletters2.tex` (`arXiv:1903.00557v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-regime planar scallop hydrodynamics & Scallop Theorem**: Resistive Force Theory drag operator, viscous ($V_1$) and added-mass ideal ($V_2$) velocity profiles, Carathéodory chain-rule reduction, Purcell's Scallop Theorem for periodic strokes in any single fluid regime, exact velocity-difference factorization $V_1(\theta) - V_2(\theta)$, strict monotonicity of $\Delta x(\theta_1) = F_2(\theta_1) - F_1(\theta_1)$ on $[0, \pi/2]$, and unique switching-angle solvability.
2. **Thermostatic hysteresis switching & minimum-time optimal control**: coupling of Visintin's delayed relay `Papers.arxiv_1903_00557.symmetricRelay` to the switched swimmer velocity, global minimum-time optimality of bang-bang controls for `(P1)` and `(P2)` ($t_f = 2|\theta_0 - \theta_1|/\varepsilon$), non-attainment of the minimum time in $C^0([0, t_f])$ (`Proposition 1`), explicit continuous piecewise-linear control approximations with $u_k(0) = u_k(t_{f_k}) = u_0$, and uniform trajectory convergence (`Proposition 2`).
3. **Linear-quadratic optimal control, continuous $L^2$ approximation, and $B = 0$ minimum energy**: Pontryagin Hamiltonian minimization, global free-horizon optimality via a unified $C^1$ calibration potential across the saturated, pure-exponential, and repaired mixed regimes, uniform trajectory and cost convergence under $L^2$ control approximations (`Proposition 3`), and the $B = 0$ minimum-energy analysis (Jensen lower bound, free-horizon infimum $0$, and fixed-horizon / penalized optimality repairs).
4. **Multi-switching cost functional and monotonicity**: penalized $n$-switching cost $J^n(u, t)$, infimum upper bounds (`Proposition 4`), uniform $n$-subinterval partition lower bounds, linear divergence as $n \to \infty$, strict monotonicity governed by the monotonicity of $V_1 - V_2$, and rigorous numerical bounds on the benchmark swimmer parameters.

Three statement discrepancies in `arXiv:1903.00557v1` (the mixed-regime LQ switching formula, the free-horizon $B = 0$ equivalence claim, and single-stroke reachability of $\Delta x = 10$ on the benchmark swimmer) are documented with formal counterexamples and amended theorems in `## Formalization Notes`.

## Module & Section Correspondence

| Module | Source sections (`IEEEletters2.tex`) | Key formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_1903_00557.lean` | All sections (`arXiv:1903.00557v1`) | Top-level umbrella exporting all five formalization modules |
| [`Papers/arxiv_1903_00557/Model.lean`](Papers/arxiv_1903_00557/Model.lean) | Sections I, II.A, III (eq. 1–3, $\Delta x$), IV.B | `resistiveDragForce`, `scallopViscousVel`, `scallopIdealVel`, `scallop_zero_net_disp_of_periodic`, `scallopOneSwitchDisp_eq_add_integrals`, `existsUnique_scallopOneSwitchDisp_eq` |
| [`Papers/arxiv_1903_00557/MinimumTime.lean`](Papers/arxiv_1903_00557/MinimumTime.lean) | Sections II.B, III (thermostatic system, eq. 4–16, Propositions 1–2) | `delayedRelay`, `symmetricRelay`, `IsScallopThermostaticTrajectory`, `minTimeSubproblem1_optimal`, `minTimeSubproblem2_optimal`, `minTimeTwoPhase_optimal`, `no_continuous_minTime_optimal_control`, `minTimeApprox_converges` |
| [`Papers/arxiv_1903_00557/LinearQuadratic.lean`](Papers/arxiv_1903_00557/LinearQuadratic.lean) | Section IV (eq. 17–20, saturated, exponential, and mixed LQ regimes) | `lqCalibrationPotential`, `saturatedLQ1_optimal`, `saturatedLQ2_optimal`, `pureExpLQ1_optimal`, `pureExpLQ2_optimal`, `not_isLQSubproblemAdmissible_paperLQ2_counterexample`, `repairedLQ1_optimal`, `repairedLQ2_optimal` |
| [`Papers/arxiv_1903_00557/LinearQuadraticApprox.lean`](Papers/arxiv_1903_00557/LinearQuadraticApprox.lean) | Section IV (eq. 21, Proposition 3) & Subsection IV.A (`B = 0`, eq. 22–23) | `tendstoUniformlyOn_trajectory_and_cost_of_memLp_approx`, `approxSaturatedLQ_converges`, `freeHorizon_minEnergy_counterexample`, `minEnergy_fixedMinTime_optimal`, `penalizedMinEnergy_freeHorizon_optimal` |
| [`Papers/arxiv_1903_00557/MultiSwitching.lean`](Papers/arxiv_1903_00557/MultiSwitching.lean) | Subsection IV.B (Proposition 4 and $n$-switching analysis) | `multiSwitchCost`, `sInf_multiSwitchCost_le_sInf_singleSwitchCost_add_one`, `uniformPartitionMinTime_ge_scallop`, `uniformPartitionMinTime_lt_of_strictAntiOn`, `existsUnique_uniformPartition_benchmark_ten` |
