# Closed-Form Evaluation of Potential Integrals in the Boundary Element Method (`arXiv:1902.05501v1`)

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Michael Carley, *"Closed-form evaluation of potential integrals in the Boundary Element Method"* (`arXiv:1902.05501v1`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Michael Carley, *"Closed-form evaluation of potential integrals in the Boundary Element Method"* (`Manuscript.tex`, `arXiv:1902.05501v1`), several local typographical slips and implicit coordinate or indexing conventions were observed in the preprint. In each case, the formalization proves the mathematically consistent identity and documents its relation to the compiled text.

### 1. Missing imaginary unit in the numerator of Section 2, Eq. (5)

- **Source location**: `Manuscript.tex`, Section 2, Eq. (5) (line 350, `arXiv:1902.05501v1`).
- **Printed formula**:
  $$\epsilon_Q \approx \Im \frac{1+\mathrm{j}}{R_{\mathrm{mid}}}\frac{\mathrm{e}^{\mathrm{j}\phi/2}}{[\pi(Q+1)\sin\phi]^{1/2}} \frac{\left(t\cos\phi\,\mathrm{e}^{\phi}\right)^{Q+1}}{1-t\cos\phi\,\mathrm{e}^{\mathrm{j}\phi}}.$$
  The numerator prints $\mathrm{e}^{\phi}$ (real exponential) rather than $\mathrm{e}^{\mathrm{j}\phi}$ from summing the preceding geometric series $\sum_{q=Q+1}^\infty (t \cos\phi\,\mathrm{e}^{\mathrm{j}\phi})^q$ (line 345).
- **Consistent formula**:
  $$\epsilon_Q \approx \Im \frac{1+\mathrm{j}}{R_{\mathrm{mid}}}\frac{\mathrm{e}^{\mathrm{j}\phi/2}}{[\pi(Q+1)\sin\phi]^{1/2}} \frac{\left(t\cos\phi\,\mathrm{e}^{\mathrm{j}\phi}\right)^{Q+1}}{1-t\cos\phi\,\mathrm{e}^{\mathrm{j}\phi}}.$$
- **Formalization**: Proved in `asympErrorEstimate` and `asympTailSeries_eq_asympTailClosed`; the printed expression is compared against `asympErrorEstimate` at $(r_{\mathrm{mid}}, z, t, Q) = (1/2, 1/10, 1, 5)$ in `paperLine350ErrorExpr_ne_asympErrorEstimate` and `errorEnvelope_lt_paperLine350ErrorExpr` ([`LegendreErrorAnalysis.lean`](Papers/arxiv_1902_05501/LegendreErrorAnalysis.lean)).

### 2. Quadrature parameter $t$ and Legendre order indexing (Section 2, lines 416–420)

- **Source location**: `Manuscript.tex`, Section 2, lines 416–420 (`arXiv:1902.05501v1`).
- **Notation and indexing conventions**: Line 417 prints $t = (r_{\mathrm{mid}} - r_{\min}) / \overline{r}$ (where $\overline{r}$ is not introduced until Section 3.1) rather than $t = (r_{\mathrm{mid}} - r_{\min}) / r_{\mathrm{mid}}$, as required by the parametrization $r = r_{\mathrm{mid}} - t r_{\mathrm{mid}}$ (line 279) and the specialization $t = 1$ when $r_{\min} = 0$ (line 374, Eq. (7)). In addition, line 418 describes testing $E_Q$ for $Q = 1, 2, \dots$, whereas our `requiredLegendreOrder` uses 0-indexed `Nat.find` (returning $Q = 0$ whenever $E_0 < \varepsilon$).
- **Formalization**: `rParamAtMin` defines $(r_{\mathrm{mid}} - r_{\min}) / r_{\mathrm{mid}}$ (`rParam_rParamAtMin`, `rParamAtMin_zero`); `requiredLegendreOrder` satisfies `requiredLegendreOrder_spec`, `requiredLegendreOrder_min`, and `one_le_requiredLegendreOrder_of_le` (guaranteeing $1 \le Q$ whenever $\varepsilon \le E_0$) in [`LegendreErrorAnalysis.lean`](Papers/arxiv_1902_05501/LegendreErrorAnalysis.lean).

### 3. Implicit polar angle shift between Figure 7 and Eqs. (8a)–(8c) (Section 3.1)

- **Source location**: `Manuscript.tex`, Section 3.1, Figure 7, lines 505 and 512, and Eqs. (8a)–(8c) (`arXiv:1902.05501v1`).
- **Coordinate convention**: In Figure 7 and line 505, the polar angle $\theta$ is measured counterclockwise from the edge of length $r_1$ over $[0, \Theta]$, so the angle relative to the perpendicular altitude $s$ (at angle $\phi$) is $\theta - \phi$ and the printed formula $\overline{r}(\theta) = s / \cos(\theta - \phi)$ holds identically ($\overline{r}(0) = r_1$, $\overline{r}(\Theta) = r_2$). Beginning at line 512 ($\overline{R} = (\overline{r}^2 + z^2)^{1/2} = S\Delta/\cos\theta$) and in Eqs. (8a)–(8c) ($\theta \in [-\phi, \Theta - \phi]$), the paper implicitly shifts the polar angle by $\theta \mapsto \theta - \phi$ so that $\theta$ is measured from the perpendicular altitude $s$, under which the boundary radius becomes $\overline{r}(\theta) = s / \cos\theta$.
- **Formalization**: `rBarPolar s θ = s / Real.cos θ` adopts the altitude-aligned coordinate frame of line 512 and Eqs. (8a)–(8c), satisfying `rBarPolar_neg_phi`, `rBarPolar_sub_phi`, and `RBarPolar_eq_RDist`. The unshifted Figure 7 formula is recorded as `paperLine505RBarPolar`, and `erratum_line505_rBarPolar_counterexample` checks on $(r_1, r_2, \Theta) = (1, 1, \pi/3)$ that evaluating `paperLine505RBarPolar` at the shifted lower limit $\theta = -\phi$ yields $\sqrt{3} \neq 1 = r_1$ ([`ReferenceTrianglePolar.lean`](Papers/arxiv_1902_05501/ReferenceTrianglePolar.lean)).

### 4. Upper-limit notation $R$ vs. $\overline{R}$ in Section 3.1, Eq. (12)

- **Source location**: `Manuscript.tex`, Section 3.1, Eq. (12) (line 633, `arXiv:1902.05501v1`).
- **Notation slip**: When evaluating $k^q \int_0^{\overline{r}} (R - |z|)^q (r/R)\,\mathrm{d}r$, the intermediate expression prints $k^q(R - |z|)^{q+1}/(q+1)$ instead of $k^q(\overline{R} - |z|)^{q+1}/(q+1)$, before immediately substituting $\overline{R} = S\Delta/\cos\theta$ on the right-hand side.
- **Formalization**: Proved using the boundary slant distance `RDist rbar z` in `innerRadialK0_eq` and `innerRadialK0_polar_eq` ([`RadialKernelIntegrals.lean`](Papers/arxiv_1902_05501/RadialKernelIntegrals.lean)).

### 5. Fixed exponents $(-\alpha)^q (\Delta/\cos\theta)^{q-s}$ in Appendix A, Eq. (22)

- **Source location**: `Manuscript.tex`, Appendix A, Eq. (22) (line 1039, `arXiv:1902.05501v1`).
- **Printed formula**:
  $$\int \left(\frac{\Delta}{\cos\theta} - \alpha\right)^q \left(\frac{\Delta}{\cos\theta}\right)^{-s}\,\mathrm{d}\theta = \sum_{u=0}^q \binom{q}{u} (-\alpha)^q \int \left(\frac{\Delta}{\cos\theta}\right)^{q-s}\,\mathrm{d}\theta.$$
  Both exponents inside the sum omit the summation index $u$.
- **Consistent formula**:
  $$\int \left(\frac{\Delta}{\cos\theta} - \alpha\right)^q \left(\frac{\Delta}{\cos\theta}\right)^{-s}\,\mathrm{d}\theta = \sum_{u=0}^q \binom{q}{u} (-\alpha)^{q-u} \int \left(\frac{\Delta}{\cos\theta}\right)^{u-s}\,\mathrm{d}\theta.$$
- **Formalization**: Proved in `integral_sub_alpha_pow_mul_zpow_alt` (and with the equivalent reversed indexing $(-\alpha)^u (\Delta/\cos\theta)^{q-u-s}$ in `integral_sub_alpha_pow_mul_zpow`), while the printed expression is distinguished pointwise (`erratum_binomial_integrand_counterexample`) and after integration on $[0, \pi/4]$ (`erratum_binomial_integral_counterexample`) at $\alpha = 1/2$, $q = 1$, $s = 0$ in [`ElementaryIntegrals.lean`](Papers/arxiv_1902_05501/ElementaryIntegrals.lean).

### 6. Factor $1/\alpha$ vs. $1/\alpha^3$ in the $n = -3$ seed integral of Appendix A, Eq. (27)

- **Source location**: `Manuscript.tex`, Appendix A, Eq. (27) (line 1097, `arXiv:1902.05501v1`).
- **Printed formula**:
  $$\int \left(\frac{\Delta}{\cos\theta}\right)^{-3}\,\mathrm{d}\theta = -\frac{\alpha'^2}{\alpha^2}\frac{\sin\theta}{\Delta} + \frac{\sin^{-1}(\alpha\sin\theta)}{\alpha}.$$
  Differentiating the printed second term gives $\cos\theta/\Delta$ instead of $\alpha^{-2}\cos\theta/\Delta$, differing from the integrand $\cos^3\theta/\Delta^3$ by a residual of $-((1 - \alpha^2)/\alpha^2)\cos\theta/\Delta$.
- **Consistent formula**:
  $$\int \left(\frac{\Delta}{\cos\theta}\right)^{-3}\,\mathrm{d}\theta = -\frac{\alpha'^2}{\alpha^2}\frac{\sin\theta}{\Delta} + \frac{\sin^{-1}(\alpha\sin\theta)}{\alpha^3}.$$
- **Formalization**: Proved in `integral_secDeltaRatio_neg_three`, while the printed expression is distinguished at the derivative level ($\alpha = 1/2$, $\theta = 0$, `erratum_first_seed_neg_three_deriv_counterexample`) and as a definite integral on $[0, \pi/6]$ ($\alpha = 1/2$, `erratum_first_seed_neg_three_integral_counterexample`) in [`ElementaryIntegrals.lean`](Papers/arxiv_1902_05501/ElementaryIntegrals.lean).

### 7. Omitted factor of $1/4$ on $L_c$ and $L_s$ in Appendix A, Eqs. (40) and (44)

- **Source location**: `Manuscript.tex`, Appendix A, Eqs. (40) and (44) (lines 1261 and 1290, `arXiv:1902.05501v1`).
- **Printed formulas**:
  $$\frac{\partial I_{0,c}}{\partial z} = \pm L_c \pm \frac{s}{2S}\int \frac{\cos\theta}{\Delta}\,\mathrm{d}\theta, \qquad \frac{\partial I_{0,s}}{\partial z} = \pm L_s \pm \frac{s}{2S}\int \frac{\sin\theta}{\Delta}\,\mathrm{d}\theta,$$
  where $I_{0,c} = \frac{s}{2}\theta + \frac{|z|}{4}L_c$ (Eq. (38)) and $I_{0,s} = -\frac{s}{2}\log\cos\theta + \frac{|z|}{4}L_s$ (Eq. (42)). Differentiating $\frac{|z|}{4}L_c$ and $\frac{|z|}{4}L_s$ with respect to $z$ yields $\pm \frac{1}{4}L_c$ and $\pm \frac{1}{4}L_s$.
- **Consistent formulas**:
  $$\frac{\partial I_{0,c}}{\partial z} = \pm \frac{1}{4}L_c \pm \frac{s}{2S}\int \frac{\cos\theta}{\Delta}\,\mathrm{d}\theta, \qquad \frac{\partial I_{0,s}}{\partial z} = \pm \frac{1}{4}L_s \pm \frac{s}{2S}\int \frac{\sin\theta}{\Delta}\,\mathrm{d}\theta.$$
- **Formalization**: Proved in `hasDerivAt_baseICos_of_pos`/`_neg` and `hasDerivAt_baseISin_of_pos`/`_neg`, while the printed formulas are distinguished at $s = 1$, $z = 1$ over the integration interval $[0, \pi/4]$ in `erratum_baseICos_deriv_counterexample` and `erratum_baseISin_deriv_counterexample` ([`LogTrigIntegrals.lean`](Papers/arxiv_1902_05501/LogTrigIntegrals.lean)).

## Source & Attribution

- **Title**: *Closed-form evaluation of potential integrals in the Boundary Element Method*
- **Author(s)**: Michael Carley
- **Copyright**: Copyright © 2019 Michael Carley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.05501 (`arXiv:1902.05501v1`); arXiv math.NA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_1902_05501` across the eight modules in this package:

| Module | Paper Sections | Contents & Key Theorems |
|:--- |:--- |:--- |
| [`LegendreErrorAnalysis.lean`](Papers/arxiv_1902_05501/LegendreErrorAnalysis.lean) | Section 2 (Eqs. 4–7) | Legendre expansion of $1/R$ (`invR_eq_tsum_legendre_of_mem_Icc`), geometric and Stieltjes–Bernstein remainder bounds (`abs_invRRemainder_le_geometric`, `abs_invRRemainder_le_bernstein`), asymptotic error envelope `errorEnvelope`, minimal order `requiredLegendreOrder_spec` / `requiredLegendreOrder_min`, and Eq. (5) comparison (`paperLine350ErrorExpr_ne_asympErrorEstimate`). |
| [`ElementaryIntegrals.lean`](Papers/arxiv_1902_05501/ElementaryIntegrals.lean) | Appendix A (Eqs. 22–33) | Binomial expansion (`integral_sub_alpha_pow_mul_zpow`, `integral_sub_alpha_pow_mul_zpow_alt`), upward/downward recursions (`integral_secDeltaRatio_zpow_rec`, `integral_tanAlgFactor_rec`, `integral_secDeltaRatio_zpow_mul_tan_rec`), explicit antiderivatives for $n \in \{-3, -2, -1, 0\}$, and checks for Eq. (22) and Eq. (27). |
| [`LogTrigIntegrals.lean`](Papers/arxiv_1902_05501/LogTrigIntegrals.lean) | Appendix A (Eqs. 34–35, 38, 40, 42, 44) | Log-trigonometric antiderivatives `logCosIntegral` ($L_c$) and `logSinIntegral` ($L_s$), seed integrals `baseICos` ($I_{0,c}$) and `baseISin` ($I_{0,s}$), exact $z$-derivatives (`hasDerivAt_baseICos_of_pos`/`_neg`, `hasDerivAt_baseISin_of_pos`/`_neg`), and checks for Eqs. (40) and (44). |
| [`TriangleDecomposition.lean`](Papers/arxiv_1902_05501/TriangleDecomposition.lean) | Section 3 intro & 3.4 | 3D planar element orthonormal frame (`elementTangentU`, `elementTangentV`, `elementNormal`, `elementFrameBasis`), orthogonal projection (`fieldPlaneProj_eq_starProjection`), rigid affine isometry `elementPlaneIsometry`, and distance formula `norm_sub_fieldPoint_eq_sqrt`. |
| [`OriginSubtriangleDecomposition.lean`](Papers/arxiv_1902_05501/OriginSubtriangleDecomposition.lean) | Section 2 & 3 intro | Origin-anchored subtriangles `originSubtriangle`, signed area additivity (`signedArea_eq_sum_originSubtriangle`), `a.e.` signed indicator decomposition (`signedIndicator_ae_eq_sum_originSubtriangle`), Bochner integral decomposition (`signed_setIntegral_convexHull_eq_sum_originSubtriangle`), and extremal distances `triangleMinDist`, `triangleMaxDist` (`triangleMinDist_eq_zero_iff`). |
| [`ReferenceTrianglePolar.lean`](Papers/arxiv_1902_05501/ReferenceTrianglePolar.lean) | Section 3.1 (Fig. 7) | Reference-triangle polar parameterization `refTriPhi`, `refTriPerpDist`, `rBarPolar`, slant height `slantHeightS`, parameter `alphaParam`, slant distance `RBarPolar`, 2D polar change-of-variables reduction (`integral_convexHull_originSubtriangle_eq_polar`, `integral_convexHull_radial_eq_polar`), and coordinate-shift check (`erratum_line505_rBarPolar_counterexample`). |
| [`RadialKernelIntegrals.lean`](Papers/arxiv_1902_05501/RadialKernelIntegrals.lean) | Sections 3.1–3.2 (Eqs. 11–20) & Appendix A (Eqs. 36–39, 41–43) | Closed-form radial integrals $K_{q,0}$, $K_{q,x}$, $K_{q,y}$ (`kernelK0_eq`, `kernelKx_eq`, `kernelKy_eq`), $J_q$ recursion (`innerJ_succ_eq`, `innerJ_zero_eq`), angular recurrences `angularICos` ($I_{q,c}$) and `angularISin` ($I_{q,s}$), first $z$-derivatives, and Burton–Miller hypersingular second $z$-derivative (`hasDerivAt_deriv_kernelK0_of_pos`/`_neg`). |
| [`HelmholtzPotential.lean`](Papers/arxiv_1902_05501/HelmholtzPotential.lean) | Sections 1 (Eqs. 1–3), 3.1 (Eqs. 8–10), 3.3, 3.4, 4 | Helmholtz Green's function factorization (`helmholtzGreens_eq_exp_abs_z_mul`), 3D element single-layer potential decompositions (`elementSingleLayerIntegral_eq_sum_originSubtriangle`, `elementSingleLayerIntegral_const_eq_polar`), Taylor and general polynomial approximation error bounds (`norm_cexp_sub_taylorExp_le`, `norm_basicHelmholtzI0'_sub_polyApprox_le`, `tendsto_polyApproxI0'_taylor`), quadrature rule criterion (`useAnalyticalQuadrature_iff`), and end-to-end non-vacuity witness (`section4_benchmark_nonvacuous`). |
