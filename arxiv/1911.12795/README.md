# Discontinuous Galerkin Finite Element Methods for 1D Rosenau Equation (`arXiv:1911.12795v1`)

Formalization of P. Danumjaya and K. Balaje, *Discontinuous Galerkin Finite Element Methods for 1D Rosenau Equation* (`arXiv:1911.12795v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_1911_12795`.

## Source & Attribution

- **Title**: *Discontinuous Galerkin Finite Element Methods for 1D Rosenau Equation*
- **Author(s)**: P. Danumjaya, K. Balaje
- **Copyright**: Copyright © 2019 P. Danumjaya, K. Balaje (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.12795v1 (`arXiv:1911.12795v1`, submitted 2019-11-28; arXiv math.NA)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration across all `Papers/arxiv_1911_12795/*.lean` modules and the underlying `PaperLib` discontinuous Galerkin leaves uses **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only—zero custom axioms, zero open-conjecture hypotheses, and zero `sorry`s.
- **Mathematical coverage (`main.tex`, `arXiv:1911.12795v1`, compiled lines 1–1195)**:
  - **Section 2 (Consistency)**: broken Sobolev formulation `IsRosenauWeakSolAt` / `IsRosenauWeakSol` (Eqs. (2.9)–(2.10)), two-way Theorem 2.1 consistency (`weakFormulation_of_wkp4`, `weakFormulation_of_classical_rosenau`, `classical_rosenau_of_weakFormulation`, `classical_bc_of_weakSol_clamped_init`), and unclamped boundary counterexample (`rosenau_weak_unclamped_counterexample`).
  - **Section 3.1 (Semidiscrete Stability)**: semidiscrete IPDG formulation `IsSemidiscreteSol` (Eqs. (3.1)–(3.2)), exact energy identity (`IsSemidiscreteSol.energy_eq_add_integral`), zero-flux energy conservation (`semidiscrete_energy_conservation_zero_flux`), Theorem 3.1 *a priori* `L²` + DG-energy bound (`semidiscrete_apriori_bound`, Eq. (3.3)), and zero-data uniqueness (`eq_zero_of_isSemidiscreteSol_zero_init`).
  - **Section 3.2 (Wheeler Projection & Semidiscrete Error)**: clamped endpoint condition `IsClamped` (Eq. (1.3)), Wheeler elliptic projection `wheelerProj` (Eq. (3.8)), Lemma 3.1 energy, Aubin–Nitsche `L²`, broken `H¹`, and time-derivative error bounds (`exists_wheeler_energy_error_le`, `exists_wheeler_L2_error_le`, `exists_wheeler_H1_error_le`, `exists_wheeler_timeDeriv_error_le`), formal refutation of Lemma 3.2 (`not_lemma1_inv_second_deriv`, `neq3_18_counterexample`) with sharp `P_1(I_n)^⊥` repair (`exists_lemma1_repaired_ortho_P1`), broken nonlinear IBP (`brokenNonlinDiffPair_eq_ibp`, Eq. (3.22)), and Theorem 3.2 semidiscrete error estimates without Lemma 3.2 (`semidiscrete_error_of_three_le` and optimal `semidiscrete_error_of_five_le`).
  - **Section 4 (Backward Euler Fully Discrete DGFEM)**: discrete scheme `IsBackwardEulerSol` (Eq. (4.1)), literal Section 4.1 counterexamples (`theorem4_1_literal_eqn3_1_counterexample`, `theorem4_1_missing_energy_norm_counterexample`), unconditional zero-flux bound (`backwardEuler_zero_flux_unconditional_bound`), repaired Theorem 4.1 *a priori* stability (`backwardEuler_apriori_bound`, Eq. (4.2)), Lemma 4.1 truncation bounds (`backwardEuler_truncation_L2_le`, `backwardEuler_truncation_energy_le`), and Theorem 4.2 convergence estimates (`fullyDiscrete_error_of_three_le` and optimal `fullyDiscrete_error_of_five_le`, Eq. (4.6)).
  - **Section 5 (Analytical Benchmark, Decay Data & Joint Non-Vacuity)**: formal verification of the exact traveling-wave PDE benchmark `u(x, t) = sech(x - t)` (`sechBenchmark_satisfies_rosenau_pde`, `sechBenchmark_nonzero_boundary_on_neg10_10`, Eq. (5.1)), Section 5.1 polynomial decay flux and Gaussian initial profile (`decayFlux_formula`, `decayExp_gt_six`, `decayInitData_pos_endpoints`, Eqs. (5.2)–(5.3)), and concrete `(0, 1)` cubic finite-element witnesses proving simultaneous hypothesis satisfiability and strict error positivity (`joint_nonvacuity_witness_beta_three`, `joint_nonvacuity_witness_beta_five`, `fullyDiscrete_joint_witness_beta_three`, `fullyDiscrete_joint_witness_beta_five`).
  - **Empirical experiment tables and plots**: Table 1 and Figures 1–3 (Figure 1 with subfigures 1(a)–1(d), Figure 2, and Figure 3) report floating-point convergence tables and simulation plots that are empirical experiments rather than mathematical theorems and are not reproduced numerically.
  - **Statement discrepancies & repairs**: Minor typographical discrepancies, clarified hypotheses, and one refuted inverse inequality (Lemma 3.2) in the compiled preprint are formally documented, countered where the literal statement fails, and replaced by sharp repaired bounds in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_1911_12795/`)

| Module | Contents |
| :--- | :--- |
| [`RosenauFormulation.lean`](Papers/arxiv_1911_12795/RosenauFormulation.lean) | Polynomial flux `rosenauNonlin`, `IsQuasiUniform`, DG norm `rosenauEnergyNorm`, IPDG form `rosenauBilinear`, coercivity & continuity |
| [`RosenauBounds.lean`](Papers/arxiv_1911_12795/RosenauBounds.lean) | Broken 1D Poincaré, `L^∞` cell traces, polynomial inverse trace, mixed-order 4th-order IBP & bilinear consistency |
| [`Consistency.lean`](Papers/arxiv_1911_12795/Consistency.lean) | Weak formulation `IsRosenauWeakSolAt` / `IsRosenauWeakSol`, Theorem 2.1 consistency & converse, unclamped counterexample |
| [`SemidiscreteStability.lean`](Papers/arxiv_1911_12795/SemidiscreteStability.lean) | Nonlinear pairing `brokenNonlinDerivPair`, `IsSemidiscreteSol`, Theorem 3.1 stability & zero-flux conservation |
| [`WheelerProjection.lean`](Papers/arxiv_1911_12795/WheelerProjection.lean) | Clamped predicate `IsClamped`, Wheeler elliptic projection `wheelerProj`, Lemma 3.1 energy error |
| [`WheelerDualityError.lean`](Papers/arxiv_1911_12795/WheelerDualityError.lean) | Aubin–Nitsche `L²` (`exists_wheeler_L2_error_le`) and broken `H¹` (`exists_wheeler_H1_error_le`) projection errors |
| [`WheelerTimeDeriv.lean`](Papers/arxiv_1911_12795/WheelerTimeDeriv.lean) | `hasDerivAt_wheelerProj_of_intervalHs` and `l ∈ {0, 1}` time-derivative projection bounds |
| [`InverseSecondDeriv.lean`](Papers/arxiv_1911_12795/InverseSecondDeriv.lean) | Counterexamples refuting Lemma 3.2 and Eq. (3.18), plus sharp `P_1(I_n)^⊥` repair |
| [`SemidiscreteNonlinIBP.lean`](Papers/arxiv_1911_12795/SemidiscreteNonlinIBP.lean) | Broken nonlinear difference IBP (`brokenNonlinDiffPair_eq_ibp`, Eq. (3.22)) and cellwise trace-`H¹` bounds |
| [`TimeSobolevCalculus.lean`](Papers/arxiv_1911_12795/TimeSobolevCalculus.lean) | Banach FTC, monotone Slobodeckij cutoff, `W^{1,2}(0,T;H^s)` embedding, `H^s` backward Euler truncation |
| [`SemidiscreteNonlinError.lean`](Papers/arxiv_1911_12795/SemidiscreteNonlinError.lean) | Sound nonlinear pairing bound `abs_brokenNonlinDiffPair_error_le` (`3 ≤ β` and `5 ≤ β`) |
| [`SemidiscreteError.lean`](Papers/arxiv_1911_12795/SemidiscreteError.lean) | Semidiscrete error identity & Theorem 3.2 estimates (`semidiscrete_error_of_three_le`, `semidiscrete_error_of_five_le`) |
| [`FullyDiscreteStability.lean`](Papers/arxiv_1911_12795/FullyDiscreteStability.lean) | Backward Euler scheme `IsBackwardEulerSol`, Section 4.1 counterexamples & repaired Theorem 4.1 |
| [`FullyDiscretePairing.lean`](Papers/arxiv_1911_12795/FullyDiscretePairing.lean) | Fully discrete error step `fullyDiscrete_step_energy_error_le` and clamped global-to-broken pairing |
| [`FullyDiscreteTruncation.lean`](Papers/arxiv_1911_12795/FullyDiscreteTruncation.lean) | Lemma 4.1 truncation bounds & localized single-step energy recurrence |
| [`FullyDiscreteError.lean`](Papers/arxiv_1911_12795/FullyDiscreteError.lean) | Discrete Gronwall recurrence (Eq. (4.8)) & Theorem 4.2 (`fullyDiscrete_error_of_three_le`, `fullyDiscrete_error_of_five_le`) |
| [`BenchmarkAndWitness.lean`](Papers/arxiv_1911_12795/BenchmarkAndWitness.lean) | Exact `sech(x - t)` benchmark PDE check, Section 5.1 decay flux/data, fixed-time & semidiscrete `(0, 1)` cubic witnesses |
| [`FullyDiscreteWitness.lean`](Papers/arxiv_1911_12795/FullyDiscreteWitness.lean) | Strict error positivity & joint `(0, 1)` cubic witnesses for Theorem 3.2, Theorem 4.1, and Theorem 4.2 (`β = 3, 5`) |

### Shared Reusable `PaperLib` Foundations

- `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/BrokenSobolev.lean` — fractional interval Sobolev spaces `IntervalHs`, broken spaces `BrokenHs`, cell traces, jumps, and averages.
- `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/IntervalBrokenPoly.lean` — broken polynomial spaces `BrokenHsPolySpace`, polynomial embeddings, and clamped biharmonic inverse regularity.
- `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/HermiteTaylorApprox.lean` — local cubic Hermite and Taylor–Sobolev polynomial approximation on intervals.
- `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/BrokenHessianIP.lean` — fourth-order interior penalty DG bilinear form and coercivity on `BrokenHsPolySpace`.
- `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/HessianEnergyError.lean` — abstract Wheeler projection and energy-norm error estimates.
- `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/HessianDualityError.lean` — Aubin–Nitsche `L²` and broken `H¹` duality projection error bounds.
- `PaperLib/NumericalAnalysis/TimeIntegration/DiscreteGronwall.lean` — implicit discrete Gronwall exponential inequality `implicit_discrete_gronwall_exp`.

## Build & Verification

```bash
lake build Papers_arxiv_1911_12795
```

## Formalization Notes

This section records mathematical statement discrepancies, clarified hypotheses, and typographical omissions observed while formalizing the compiled source of P. Danumjaya and K. Balaje, *Discontinuous Galerkin Finite Element Methods for 1D Rosenau Equation* (`main.tex`, `arXiv:1911.12795v1`, lines 1–1195 up to `\end{document}`, excluding commented draft text). In each case where a literal statement fails, the formalization proves a compiling counterexample and establishes the corresponding sharp repaired theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 2.1 Weak Consistency: Omitted Second-Derivative Jump and Clamped Initial Data (`main.tex`, lines 270–346)

- **Compiled statement**: Theorem 2.1 states that any solution $u \in H^2(a, b) \cap H^s(\mathcal{E}_h)$ ($s > 7/2$) of the weak formulation Eqs. (2.9)–(2.10) satisfies Eqs. (1.1)–(1.3) (lines 282–285). In the converse proof, comparing Eqs. (2.14) and (2.15) (lines 320–336) concludes only $[u_{xxxt}(x_k)] = 0$ on line 336.
- **Discrepancy**:
  1. Comparing Eqs. (2.14) and (2.15) for arbitrary test functions $v \in H_0^2(I_{k-1} \cup I_k)$ with $v(x_k)$ and $v_x(x_k)$ varied independently yields both $[u_{xxxt}(x_k)] = 0$ and $[u_{xxt}(x_k)] = 0$; omitting $[u_{xxt}(x_k)] = 0$ would leave a Dirac distribution at $x_k$ in $u_{xxxxt}$, preventing $u_{xxxxt} \in L^2(a, b)$. In the forward direction, the spatial regularity and clamped boundary conditions are placed on the time derivative $u_t \in H^4(a, b)$ that enters the bilinear form $B(u_t, v)$.
  2. Moreover, Eq. (2.9) prescribes boundary conditions only on $u_t$ at $\{a, b\}$, not directly on $u(x, t)$. If the initial condition $u_0$ does not satisfy Eq. (1.3), the weak formulation Eqs. (2.9)–(2.10) admits solutions violating Eq. (1.3).
- **Formal counterexample & repair (`Papers/arxiv_1911_12795/Consistency.lean`)**:
  - `rosenau_weak_unclamped_counterexample` constructs $u(x, t) \equiv 1$ ($u_t \equiv 0$, $u_0 \equiv 1$) in $H^2(a, b) \cap H^s(\mathcal{E}_h)$ solving `IsRosenauWeakSol` on $[0, T]$ with $u(a, t) = u(b, t) = 1 \neq 0$.
  - `classical_rosenau_of_weakFormulation` proves both vanishing jumps $[u_{xxxt}(x_k)] = [u_{xxt}(x_k)] = 0$ and $u_t(a) = u_t(b) = u_{xt}(a) = u_{xt}(b) = 0$; `classical_bc_of_weakSol_clamped_init` recovers $u(a, t) = u(b, t) = u_x(a, t) = u_x(b, t) = 0$ on $[0, T]$ whenever $u_0$ satisfies Eq. (1.3).

---

### 2. Semidiscrete Energy Identities Omitting Factor `2` and Theorem 3.1 Standing Hypotheses (Eqs. (3.3), (3.5), (3.21), `main.tex`, lines 390–428, 650–653)

- **Compiled statement**: Integrating $\frac{1}{2}\frac{d}{dt}(\|u^h\|^2 + B(u^h, u^h)) = (f'(u^h)u^h_x, u^h)$ over $[0, t]$ is printed in Eq. (3.5) (lines 408–411) as $\|u^h(t)\|^2 + B(u^h(t), u^h(t)) = \|u^h(0)\|^2 + B(u^h(0), u^h(0)) + \int_0^t (f'(u^h)u^h_x, u^h)\,ds$ without the factor `2`. Likewise, integrating $\frac{1}{2}\frac{d}{dt}(\|\theta\|^2 + B(\theta, \theta))$ over $[0, t]$ is printed in Eq. (3.21) (lines 650–653) without the factor `2` and with upper limit $T$ in place of $t$.
- **Repair & clarified hypotheses (`SemidiscreteStability.lean`, `SemidiscreteError.lean`)**: `IsSemidiscreteSol.energy_eq_add_integral` and `semidiscrete_error_energy_identity` record the exact integral identities carrying `2 ∫ τ in 0..t`; in the subsequent Gronwall inequalities (Eqs. (3.6) and (3.25)) the missing factor `2` is absorbed into the generic constant $C$. `semidiscrete_apriori_bound` (Theorem 3.1, Eq. (3.3)) makes explicit the standing mesh quasi-uniformity (`IsQuasiUniform hx γ`), super-penalization `β ≥ 3`, sufficiently large `σ₀, σ₁`, finite horizon `T ≥ 0`, and global flux-derivative bound `|f'(y)| ≤ M_f`.

---

### 3. Lemma 3.1: Polynomial Degree `k ≥ 3`, Global `H^s(a, b)` Norm, and Missing Subscript (`main.tex`, lines 453–570)

- **Compiled statement**: Lemma 3.1 (lines 453–465) states energy-norm and $L^2$-norm error bounds for the Wheeler projection $\eta = u - \tilde{u}$ and its time derivative ($l \in \{0, 1\}$) for $s > 7/2$ without printing a lower bound on the polynomial degree $k$, and line 464 prints $\|\frac{\partial^l \eta}{\partial t^l}\| \le C h^{\min(k+1, s)} \sum_{m=0}^l |||\frac{\partial^m u}{\partial t^m}|||$, omitting the $H^s(\mathcal{E}_h)$ subscript printed on line 460 and used in the Aubin–Nitsche step (line 564).
- **Clarifications & repairs (`WheelerProjection.lean`, `WheelerDualityError.lean`, `WheelerTimeDeriv.lean`)**:
  1. **Polynomial degree restriction `3 ≤ k`**: `exists_wheeler_energy_error_le`, `exists_wheeler_L2_error_le`, `exists_wheeler_H1_error_le`, and `exists_wheeler_timeDeriv_error_le` (as well as downstream Theorems 3.2 and 4.2) require `3 ≤ k`. For `k ∈ {0, 1}`, piecewise polynomials have identically zero second derivatives (`v_{xx} ≡ 0`) and cannot approximate $u_{xx}$ in the energy norm. For `k = 2`, the paper's Aubin–Nitsche duality step in Eqs. (3.15)–(3.16) (lines 544–564) relies on approximating the clamped $H^4(a, b)$ dual solution $\phi$ in $H^q$ with order $h^{4-q}$ (in particular, $O(h^3)$ in $H^1$ and $O(h)$ in $H^3$ to control the third-derivative boundary/jump term $\{\phi_{xxx} - \tilde{\phi}_{xxx}\}[\eta]$), which cubic Hermite interpolation (`k ≥ 3`) achieves whereas piecewise quadratics (`k = 2`) do not (Section 5, Table 1 empirically tests `k = 2` alongside `k = 3` and observes third-order numerical $L^2$ convergence).
  2. **Global `H^s(a, b)` norm (`intervalHsNormSq`)**: Alongside restoring the omitted regularity norm on line 464, the formalized projection and error estimates take globally clamped smooth solutions $u \in H^s(a, b)$ (`IntervalHs a b s`) and bound the error by the **global `H^s(a, b)` norm** (`intervalHsNormSq`), which enforces global $C^3$ continuity across mesh nodes and is strictly stronger than the broken Sobolev norm $|||\cdot|||_{H^s(\mathcal{E}_h)}$ for fractional $s > 7/2$.

---

### 4. Refutation of Lemma 3.2, Global Bound `|f'| ≤ M_f`, and Downstream $L^2$ Order in Theorems 3.2 and 4.2 (`main.tex`, lines 573–725, 837–919)

- **Compiled statement**: Lemma 3.2 (lines 573–614) asserts that for every polynomial $v \in \mathbb{P}_k(I_n)$ on $I_n = (x_n, x_{n+1})$,
  $$C h_n^{-4} \|v\|_{L^2(I_n)}^2 \le \|v_{xx}\|_{L^2(I_n)}^2,$$
  derived via norm equivalence $C_0 \|\hat{v}\|_{L^2(\hat{I}_n)} \le \|\hat{v}_{xx}\|_{L^2(\hat{I}_n)}$ in Eq. (3.18) (line 603, scaled via Eq. (3.17)).
- **Discrepancy**: On any nondegenerate interval, $v \mapsto \|v_{xx}\|_{L^2}$ is only a seminorm whose kernel is $\mathbb{P}_1 = \operatorname{span}\{1, x\}$, not a norm. Thus Eq. (3.18) and Lemma 3.2 fail for every $C_0, C > 0$ on all nonzero affine polynomials.
- **Formal counterexamples & repair (`Papers/arxiv_1911_12795/InverseSecondDeriv.lean`)**:
  - `lemma1_const_one_counterexample`: $v \equiv 1$ violates Lemma 3.2 for every $k \ge 0$, every cell $I_i$, and every $C > 0$.
  - `lemma1_linear_counterexample`: $v(x) = x$ violates Lemma 3.2 for every $k \ge 1$, every cell $I_i$, and every $C > 0$.
  - `neq3_18_counterexample` and `not_lemma1_inv_second_deriv`: formalize the negation of Eq. (3.18) and Lemma 3.2.
  - `exists_lemma1_repaired_ortho_P1` and `exists_lemma1_repaired_broken_ortho_P1`: restore the exact inverse bound on $\mathbb{P}_1(I_n)^\perp \cap \mathbb{P}_k(I_n)$ ($\int_{I_n} p = \int_{I_n} t p(t) = 0$).
- **Downstream impact on Eq. (3.24), Theorem 3.2, Lemma 4.1, Eqs. (4.8)–(4.9), and Theorem 4.2 (`SemidiscreteNonlinError.lean`, `SemidiscreteError.lean`, `FullyDiscreteTruncation.lean`, `FullyDiscreteError.lean`)**:
  - Lines 684–705 invoke Lemma 3.2 on the nonlinear trace pairing $\sum_n [f(u^h) - f(u)] \{\theta(x_n)\}$ in Eq. (3.24) (and line 697 scales $h^{-\beta-1}$ to $h^{-4+(3-\beta)}$) to assert optimal $O(h^\mu)$ $L^2$ error for all $\beta \ge 3$ ($\mu = \min(k+1, s)$). Section 4.2 (Eq. (4.8), lines 886, 892; Eq. (4.9), line 905; Theorem 4.2 / Eq. (4.6), lines 854–865, 911–915) likewise uses Lemma 3.2 to print $h^{2\min(k+1,s)+\beta-3} |||u|||_{H^s(\mathcal{E}_h)}^2$, prints $\|\sigma^{n+1}\|_{\mathcal{E}}^2$ instead of $\|\sigma^{n+1}\|_{H^s}^2$ for $B(\sigma^{n+1}, \theta^{n+1})$, omits the square on $\|\theta^{n+1}\|$ in Eq. (4.9) (line 905), and prints $\partial_t U^{n+1}$ / $\partial_t U^n$ in place of $\partial_t u^{n+1}$ / $\partial_t u^n$ in $\sigma^{n+1}$ / $\sigma^n$ (lines 837, 840, Lemma 4.1).
  - **Additional standing hypotheses made explicit**: Both Theorem 3.2 (`semidiscrete_error_of_three_le`, `semidiscrete_error_of_five_le`) and Theorem 4.2 (`fullyDiscrete_error_of_three_le`, `fullyDiscrete_error_of_five_le`) assume the polynomial-degree lower bound `3 ≤ k` (Note 3), a global bounded flux derivative `|f'(y)| ≤ M_f` for all $y \in \mathbb{R}$ (explicitly stated in Theorems 3.1 and 4.1 and used to bound $f(u^h) - f(u)$ and $f(U^{n+1}) - f(u^{n+1})$), global clamped $u$ with the `intervalHsNormSq` norm, `γ`-quasi-uniformity, coercive `σ₀, σ₁`, and (in Theorem 4.2) the implicit discrete Gronwall step condition `K_step Δt ≤ 1 / 2`.
  - **Repaired convergence rates**: Without Lemma 3.2, `abs_brokenNonlinDiffPair_error_le` (`SemidiscreteNonlinError.lean`) replaces the false lower bound with the broken polynomial inverse trace on $\{\theta\}$ and the projection energy error on $[\eta]$. This yields **optimal** $O(h^{\mu - 2})$ energy convergence for all $\beta \ge 3$ and $O(h^{\mu + \min(0, (\beta - 5)/2)})$ $L^2$ convergence for $\beta \ge 3$ (`semidiscrete_error_of_three_le`, `fullyDiscrete_error_of_three_le`, losing $(5 - \beta)/2$ orders in $L^2$ on $3 \le \beta < 5$), recovering **full optimal** $O(h^\mu)$ $L^2$ convergence for super-penalization $\beta \ge 5$ (`semidiscrete_error_of_five_le`, `fullyDiscrete_error_of_five_le`).

---

### 5. Section 4.1 Scheme Typo (Eq. (4.1), line 747) and Theorem 4.1 Omitted Initial Energy Norm (Eq. (4.2), line 779)

- **Compiled statements**: Line 747 prints the backward Euler scheme Eq. (4.1) as $(\partial_t U^{n+1}, \chi) + B(\partial_t U^{n+1}, \chi) = (f(U^{n+1}), \chi)$, omitting the spatial derivative `_x` used in Eq. (4.3) (line 790). Theorem 4.1 (Eq. (4.2), line 779) prints $\|U^n\| + \|U^n\|_{\mathcal{E}} \le C(\|U_0\|)$, omitting the initial DG energy norm $\|U_0\|_{\mathcal{E}}$ appearing via $\frac{1}{2} B(U^0, U^0)$ in Eq. (4.4) and line 815.
- **Discrepancies**:
  1. Under the literal equation $(f(U^{n+1}), \chi)$, constant fluxes produce a nontrivial forcing term even when $f' \equiv 0$.
  2. Omitting $\|U_0\|_{\mathcal{E}}$ on the right-hand side of Eq. (4.2) violates scaling as $h \to 0$ when $U_0$ is constant on a mesh with homogeneous Dirichlet jump penalties $\frac{\sigma_0}{h^\beta} [U_0(x_0)]^2 + \frac{\sigma_0}{h^\beta} [U_0(x_N)]^2$.
- **Formal counterexamples & repair (`Papers/arxiv_1911_12795/FullyDiscreteStability.lean`)**:
  - `theorem4_1_literal_eqn3_1_counterexample`: with $f \equiv 1$ ($f' \equiv 0$) and zero initial data $U^0 = 0$, the literal equation `IsBackwardEulerLiteralSol` produces $U^n = (n \Delta t) w \neq 0$ for all $n \ge 1$.
  - `theorem4_1_missing_energy_norm_counterexample`: with constant $U^n \equiv 1$ ($f' = 0$) on uniform meshes $h = (b - a) / N$, $\|U_0\|_{L^2} = \sqrt{b - a}$ stays constant while $\|U_0\|_{\mathcal{E}} \to \infty$, refuting Eq. (4.2) for every constant $C > 0$.
  - `backwardEuler_zero_flux_unconditional_bound` and `backwardEuler_apriori_bound` establish unconditional stability for $f' = 0$ and the repaired bound $\|U^n\|_{L^2} + \|U^n\|_{\mathcal{E}} \le C \|U_0\|_{\mathcal{E}}$ for bounded $|f'| \le M_f$ under the implicit step-size condition $K_{\mathrm{step}} \Delta t \le 1 / 2$.

---

### 6. Section 5 Analytical Benchmark Boundary Conditions and Flux Exponents (Eq. (5.1), lines 929–940; Eqs. (5.2)–(5.3), lines 1020–1039)

- **Compiled statement**: Section 5 tests the equation $u_t + \frac{1}{2} u_{xxxxt} = f(u)_x$ (Eq. (5.1)) with $f(u) = 10 u^3 - 12 u^5 - \frac{3}{2} u$ and exact solution $u(x, t) = \operatorname{sech}(x - t)$ on $\Omega = (-10, 10)$, while referencing Eq. (1.3) (line 932) before noting nonhomogeneous boundary data (line 940); likewise Section 5.1 writes Eq. (1.3) alongside Eqs. (5.2)–(5.3) with initial profile $\phi_0(x) = 0.001 e^{-x^2}$ on $(0, 1)$ (line 1034).
- **Formalization notes (`BenchmarkAndWitness.lean`)**:
  - `sechBenchmark_nonzero_boundary_on_neg10_10` verifies $u(\pm 10, t) > 0$ for all $t$, and `benchmarkFlux_eq_rosenauNonlin` records the linear term $-(3 / 2) u$ ($p_0 = 0$, whereas Section 1 writes $p_i > 0$).
  - `decayInitData_pos_endpoints` verifies $\phi_0(0) = 10^{-3} > 0$ and $\phi_0(1) > 0$, satisfying Eq. (1.3) only approximately ($O(10^{-3})$).
