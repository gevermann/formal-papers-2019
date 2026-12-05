# Resilient Distributed Optimization Algorithms for Resource Allocation (`arXiv:1904.02638v2`)

## Formalization Notes

The following discrepancies were identified while formalizing `cdc_final_arxiv.tex` (`arXiv:1904.02638v2`). Each item includes a compiling counterexample on canonical carriers in [`ErrataWitnesses.lean`](Papers/arxiv_1904_02638/ErrataWitnesses.lean) and the sharp amended statement proved in the formalization.

### 1. Strong-Monotonicity Modulus Scaling and Dual Sign in Fact 1 (Section 2, Eq. (3), Eq. (7), and Fact 1, Eq. (8))

- **Source statement (`cdc_final_arxiv.tex`, lines 355–362 & 428–445)**: In Eq. (3), the regularized Lagrangian is defined as
  $$\mathcal{L}_\upsilon(\{\theta_i\}_{i=1}^N; \bm{\lambda}) = \mathcal{L}(\{\theta_i\}_{i=1}^N; \bm{\lambda}) + \frac{\upsilon}{2N}\sum_{i=1}^N \|\theta_i\|^2 - \frac{\upsilon}{2}\|\bm{\lambda}\|^2,$$
  Eq. (7) defines $\bm{\Phi}(\bm{z}^{(k)}) = \bigl(\nabla_\theta \mathcal{L}_\upsilon(\bm{z}^{(k)}),\, \nabla_\lambda \mathcal{L}_\upsilon(\bm{z}^{(k)})\bigr)^\top$, and Fact 1 (Eq. (8)) states
  $$\|\bm{z}^{(k+1)} - \bm{z}^\star\|^2 \le (1 - 2\gamma\upsilon + \gamma^2 L_\Phi^2)\|\bm{z}^{(k)} - \bm{z}^\star\|^2.$$
- **Note**:
  1. For $N \ge 2$, the primal regularizer $\frac{\upsilon}{2N}\sum_{i=1}^N \|\theta_i\|^2 = \frac{\upsilon}{2N}\|\theta\|_2^2$ has strong-convexity modulus $\upsilon / N$ (rather than $\upsilon$) with respect to the joint Euclidean norm $\|\theta\|_2 = \bigl(\sum_{i=1}^N \|\theta_i\|^2\bigr)^{1/2}$.
  2. The dual component of the monotone saddle-point operator in Eq. (7) must carry a minus sign ($-\nabla_\lambda \mathcal{L}_\upsilon$, matching $\overline{\bm{\Phi}}$ in Eq. (24)), since $\mathcal{L}_\upsilon$ is concave rather than convex in $\bm{\lambda}$.
- **Counterexample and formalization**: `fact1_scaling_counterexample` (`ErrataWitnesses.lean`) exhibits $N = 2, d = 1, T = 1, \upsilon = 1, L_\Phi = 1, \gamma = 1$ with $U_i \equiv 0, g_0 \equiv 0$, where $\|\bm{z}^{(1)} - \bm{z}^\star\|^2 = \frac{1}{4} > 0 = (1 - 2\gamma\upsilon + \gamma^2 L_\Phi^2)\|\bm{z}^{(0)} - \bm{z}^\star\|^2$. `fact1_pddra_contraction` and `fact1_pddra_contraction_opt` (`ResourceAlloc.lean`) prove the general contraction rate $1 - 2\gamma(\upsilon / N) + \gamma^2 L_\Phi^2$ for all $N \ge 1$, and `fact1_pddra_contraction_fin_one` recovers the literal $1 - \upsilon^2 / L_\Phi^2$ rate when $N = 1$.

### 2. Missing Factor of `2` on the Radical in Proposition 1 and Appendix B (Section 4, Eq. (18), and Appendix B, Eqs. (30)–(34))

- **Source statement (`cdc_final_arxiv.tex`, lines 582–590 & 796–836)**: Under $\max_{i \in \mathcal{H}} \| \theta_i^{(k)} - \overline{\theta}_{\mathcal{H}}^{(k)} \|_\infty \le r$ and $\alpha \in (0, 1/2)$, Proposition 1 (Eq. (18)) states
  $$\|\widehat{\theta}_{\mathcal{H}}^{(k)} - \overline{\theta}_{\mathcal{H}}^{(k)}\| \le \frac{\alpha}{1 - \alpha}\left(2 + \sqrt{\frac{(1-\alpha)^2}{1-2\alpha}}\right) r \sqrt{d}.$$
- **Note**: In Appendix B (Eqs. (30)–(34)), decomposing $(1-\alpha)N [\widehat{\theta}_{\mathcal{H}}^{(k)} - \overline{\theta}_{\mathcal{H}}^{(k)}]_j$ into excluded honest agents $i \in \mathcal{H} \setminus \mathcal{N}_j^{(k)}$ and included attacked neighbors $i \in \mathcal{A} \cap \mathcal{N}_j^{(k)}$ yields:
  1. For every honest agent $i \in \mathcal{H} \setminus \mathcal{N}_j^{(k)}$, $r_i^{(k)} = \theta_i^{(k)}$, so Eq. (30) directly gives $|[\theta_i^{(k)} - \overline{\theta}_{\mathcal{H}}^{(k)}]_j| \le r$.
  2. For every attacked neighbor $i \in \mathcal{A} \cap \mathcal{N}_j^{(k)}$, membership in $\mathcal{N}_j^{(k)}$ (Eq. (16)) together with Eq. (32) and $|\mathcal{H}| \ge (1-\alpha)N$ gives $|[r_i^{(k)} - \theta_{\mathrm{med}}^{(k)}]_j| \le r_j^{(k)} \le \bigl(1 + \sqrt{\frac{(1-\alpha)^2}{1-2\alpha}}\bigr) r$. Combining this with Eq. (31), $|[\theta_{\mathrm{med}}^{(k)} - \overline{\theta}_{\mathcal{H}}^{(k)}]_j| \le \sqrt{\frac{(1-\alpha)^2}{1-2\alpha}}\, r$, by the triangle inequality yields
     $$\bigl|[r_i^{(k)} - \overline{\theta}_{\mathcal{H}}^{(k)}]_j\bigr| \le \left(1 + 2\sqrt{\frac{(1-\alpha)^2}{1-2\alpha}}\right) r \qquad (i \in \mathcal{A} \cap \mathcal{N}_j^{(k)}).$$
  Summing the two sums (each having at most $\alpha N$ terms) gives $\frac{\alpha}{1-\alpha}\bigl(2 + 2\sqrt{\frac{(1-\alpha)^2}{1-2\alpha}}\bigr) r$; Eq. (34) (and Eq. (18)) omits the factor of $2$ on the radical.
- **Counterexample and formalization**: `prop1_median_radical_counterexample` (`ErrataWitnesses.lean`) constructs $N = 6, d = 1, \alpha = 1/3$ ($k = (1-\alpha)N = 4$), $\mathcal{H} = \{0, 1, 2, 3\}$, and $r = (-1, -1, 1, 1, 29/10, 29/10)$ with $r_{\mathrm{bd}} = 1$, for which $|\widehat{\theta}_{\mathcal{H}} - \overline{\theta}_{\mathcal{H}}| = \frac{39}{20} = 1.95 > 1 + \frac{1}{\sqrt{3}} \approx 1.577$. `prop1_median_error_bound_sharp` (`RobustMean.lean`) proves the sharp bound $\frac{4\alpha}{1-\alpha} r \sqrt{d}$, and `prop1_median_error_bound_radical` proves the corrected radical bound $\frac{\alpha}{1-\alpha}\bigl(2 + 2\sqrt{\frac{(1-\alpha)^2}{1-2\alpha}}\bigr) r \sqrt{d}$.

### 3. Matrix Entry Upper Bound in Algorithm 2 (Section 4, Algorithm 2, Line 3)

- **Source statement (`cdc_final_arxiv.tex`, lines 600–630)**: Line 3 of Algorithm 2 (quoting Steinhardt, Charikar, and Valiant, 2017) constrains the weight matrix $W \in \mathbb{R}^{\mathcal{B} \times \mathcal{B}}$ by
  $$0 \le W_{ij} \le \frac{4 - \alpha}{\alpha(2 + \alpha)n}, \qquad \sum_j W_{ji} = 1.$$
- **Note**: For every $\alpha \in (0, 1)$, $\alpha(2 + \alpha) < 3 < 4 - \alpha$, so $\frac{4 - \alpha}{\alpha(2 + \alpha)n} \ge 1$ whenever $\alpha(2 + \alpha)n \le 4 - \alpha$ (in particular for $n = 1$ and all $\alpha \in (0, 1)$, and for any $n \ge 1$ whenever $\alpha \le \frac{1}{n + 1}$; at $\alpha = 0$ the bound divides by zero). In all such regimes, the identity matrix $W = I_n$ is feasible, makes every residual $\theta_i^{(k)} - X_{\mathcal{B}} w_i = 0$ and the saddle-point objective identically $0 \le 4 n \sigma^2$ for arbitrary outliers (so the down-weighting loop in Lines 5–9 never triggers). Proceeding to Line 10, zeroing out all singular values of $W = I_n$ greater than $0.9$ produces $W_1 = 0$ (since every singular value of $I_n$ equals $1 > 0.9$); Line 11 then has invertible $I - W_1 = I_n$, giving $W_0 = (W - W_1)(I - W_1)^{-1} = I_n$ and $Z = X_{\mathcal{B}} W_0 = X_{\mathcal{B}}$. Consequently, Lines 12–16 output either the untrimmed average of the columns of $X_{\mathcal{B}}$ (when $\mathrm{rank}(X_{\mathcal{B}}) = 1$) or a random column of $X_{\mathcal{B}}$ (otherwise), without filtering corrupted channels.
- **Counterexample and formalization**: `algo2_identity_feasibility_counterexample` and `algo2_identity_feasibility_unit_size` (`ErrataWitnesses.lean`) verify $I_N \in \mathrm{algo2WeightSet}\,N\,\alpha$ and $\mathrm{algo2SaddleObj}\,r\,c\,Y\,I_N = 0$ whenever $0 < \alpha < 1$ and $\alpha(2 + \alpha)N \le 4 - \alpha$ (and for all $\alpha \in (0, 1)$ when $N = 1$). To establish the dimension-free statistical recovery guarantee of Proposition 2 unconditionally, `covTrimmedEstimator` (`RobustMean.lean`, backed by `PaperLib.Statistics.Robust.CovarianceTrimming`) uses a deterministic combinatorial minimum-top-eigenvalue subset search over $\lceil (1-\alpha)N \rceil$-element subsets—rather than a polynomial-time SDP repair of Steinhardt, Charikar, and Valiant (2017)—proving $\frac{2\sqrt{\alpha}}{1-2\alpha}\sigma$ ($0 \le \alpha < \frac{1}{2}$) and $4\sigma\sqrt{\alpha}$ ($0 \le \alpha < \frac{1}{4}$).

### 4. Primal Scaling and Evaluation Argument in Resilient PD-DRA and Theorem 1 (Section 4, Eqs. (19)–(23), Section 4.1, Theorem 1, Eqs. (25)–(26), and Appendix C, Eq. (35))

- **Source statement (`cdc_final_arxiv.tex`, lines 525–531, 667, 685–707, 733–747, & 840–845)**: In $\overline{\mathcal{L}}_\upsilon$ (Eq. (13)), the objective and primal regularizer are scaled by $1 / |\mathcal{H}|$ and the constraint is evaluated at $\frac{1}{N}\sum_{i \in \mathcal{H}} \theta_i = \frac{|\mathcal{H}|}{N}\overline{\theta}_{\mathcal{H}}$, whereas Eq. (19) scales $(\widehat{\bm{g}}_{\mathcal{H}}^{(k)} + \nabla U_i(\theta_i^{(k)}) + \upsilon \theta_i^{(k)})$ by $1 / N$ and Algorithm 3 Step 3(c) evaluates $\nabla \overline{g}_t$ at $\widehat{\theta}_{\mathcal{H}}^{(k)}$ rather than $\frac{|\mathcal{H}|}{N}\widehat{\theta}_{\mathcal{H}}^{(k)}$ (used in Appendix C, Eq. (35)). Likewise, Theorem 1 (Eqs. (25)–(26)) writes the strong-monotonicity modulus of $\overline{\bm{\Phi}}$ (Eq. (24)) as $\upsilon$ rather than $\mu = \upsilon / |\mathcal{H}|$, which for $|\mathcal{H}| \ge 2$ reduces the step-size ceiling by $1/|\mathcal{H}|$ to $\gamma < \upsilon / (2 |\mathcal{H}| L_\Phi^2)$ and scales the asymptotic neighborhood radius by $|\mathcal{H}|^2$.
- **Counterexample and formalization**: `thm1_card_scaling_counterexample` (`ErrataWitnesses.lean`) exhibits $N = 3, |\mathcal{H}| = 2, \upsilon = 1$ where $\langle \overline{\bm{\Phi}}(z_1) - \overline{\bm{\Phi}}(z_2), z_1 - z_2 \rangle = \frac{1}{2} < 1 = \upsilon \|z_1 - z_2\|^2$. `ResilientPDA.lean` uses the exact primal gradient scaling $1 / |\mathcal{H}|$ and evaluation point $\frac{|\mathcal{H}|}{N}\widehat{\theta}_{\mathcal{H}}^{(k)}$ matching Eq. (35), proves `thm1_resilient_pddra_one_step`, `thm1_resilient_pddra_finite_horizon`, and `thm1_resilient_pddra_limsup` with $\mu = \upsilon / |\mathcal{H}|$ for all $|\mathcal{H}| \ge 1$, and recovers the literal $\mu = \upsilon$ constants for $|\mathcal{H}| = 1$ in `thm1_resilient_pddra_card_one`.

## Source & Attribution

- **Title**: *Resilient Distributed Optimization Algorithms for Resource Allocation*
- **Author(s)**: César A. Uribe, Hoi-To Wai, Mahnoosh Alizadeh
- **Copyright**: Copyright © 2019 César A. Uribe, Hoi-To Wai, Mahnoosh Alizadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02638v2 (`arXiv:1904.02638v2`, submitted 2019-04-04, revised 2019-09-10); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algorithms, lemmas, propositions, theorems, and appendix proofs in `cdc_final_arxiv.tex` (`arXiv:1904.02638v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Multi-agent resource allocation and PD-DRA (Sections 1–2)**: convex utility minimization subject to coupled nonlinear resource constraints (Eq. (1)), regularized saddle-point Lagrangian (Eq. (3)), Primal-Dual Distributed Resource Allocation (Algorithm 1, Eq. (4)), and linear contraction toward the saddle point (Fact 1, Eq. (8), Koshal–Nedić–Shanbhag).
- **Byzantine uplink model and conservative robust optimization (Section 3 & Appendix A)**: arbitrary uplink message corruption on an unknown subset $\mathcal{A} \subset [N]$ (Eq. (9)), worst-case robust feasibility (Eq. (10)), Assumption H1, and the conservative reformulation (Eq. (12), Lemma 1).
- **Robust mean estimation subroutines (Section 4 & Appendix B)**:
  1. Coordinatewise median-anchored nearest-neighbor trimmed mean (Eq. (17), Proposition 1, Eq. (18)), establishing both the sharp $\frac{4\alpha}{1-\alpha} r \sqrt{d}$ bound and the corrected radical bound $\frac{\alpha}{1-\alpha}\bigl(2 + 2\sqrt{\frac{(1-\alpha)^2}{1-2\alpha}}\bigr) r \sqrt{d}$.
  2. Dimension-free bounded-covariance subset trimming (Proposition 2), establishing $\frac{2\sqrt{\alpha}}{1-2\alpha}\sigma$ for $0 \le \alpha < \frac{1}{2}$ and $4\sigma\sqrt{\alpha}$ for $0 \le \alpha < \frac{1}{4}$.
- **Resilient PD-DRA and neighborhood convergence (Sections 4–4.1 & Appendices C–D)**: gradient perturbation bounds (Lemma 2, Eqs. (21)–(23)), single-step contraction, finite-horizon decay, and asymptotic $\limsup$ neighborhood bounds (Theorem 1, Eqs. (25)–(26)), closed-loop coupling with both estimators ($\mathcal{O}(\alpha^2 R^2 d)$ and $\mathcal{O}(\alpha R^2)$), dual-iterate boundedness, step-size speed-versus-accuracy tradeoff, and a concrete multi-agent non-vacuity witness.

Several constant, scaling, and algorithmic discrepancies in the source preprint are documented with concrete compiling counterexamples and amended statements in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_1904_02638/ErrataWitnesses.lean).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_1904_02638/ResourceAlloc.lean`](Papers/arxiv_1904_02638/ResourceAlloc.lean) | Problem Eq. (1), regularized Lagrangian Eq. (3), PD-DRA (Algorithm 1), and repaired Fact 1 (Eq. (8)) |
| [`Papers/arxiv_1904_02638/RobustMean.lean`](Papers/arxiv_1904_02638/RobustMean.lean) | Median-anchored trimmed mean (Eq. (17), Proposition 1), bounded-covariance estimator (Proposition 2), and Algorithm 2 objects |
| [`Papers/arxiv_1904_02638/ResilientPDA.lean`](Papers/arxiv_1904_02638/ResilientPDA.lean) | Attack model Eq. (9), conservative problem (Lemma 1), Resilient PD-DRA (Algorithm 3), perturbation bounds (Lemma 2), and Theorem 1 (Eqs. (25)–(26)) |
| [`Papers/arxiv_1904_02638/EndToEnd.lean`](Papers/arxiv_1904_02638/EndToEnd.lean) | Dual-iterate boundedness, closed-loop convergence theorems, step-size tradeoff, and multi-agent non-vacuity witness |
| [`Papers/arxiv_1904_02638/ErrataWitnesses.lean`](Papers/arxiv_1904_02638/ErrataWitnesses.lean) | Compiling counterexample witnesses for the source discrepancies recorded in `## Formalization Notes` |
