# Formalization of `arXiv:1912.08742v2`

## Source & Attribution

- **Title**: *Computation of Kontsevich Weights of Connection and Curvature Graphs for Symplectic Poisson Structures*
- **Author(s)**: Nima Moshayedi, Fabio Musio
- **Copyright**: Copyright © 2019 Nima Moshayedi, Fabio Musio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.08742 (`arXiv:1912.08742v2`, updated 2021-04-20); DOI: https://doi.org/10.4310/ATMP.2021.v25.n5.a5; *Adv. Theor. Math. Phys.* Vol. 25, No. 5 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, explicit Kontsevich weight evaluations (including the Section 2.4 cross-family relation $w_{\Gamma_n} = \frac{1}{n+1} w_{\Upsilon_{n+1}}$), formal geometry constructions, globalization theorems, cotangent-bundle simplifications, and Appendix A binomial/hypergeometric sum evaluations in Moshayedi and Musio (`arXiv:1912.08742v2`, `Kontsevich_weights.tex`).

- **Canonical carriers**: Built on `Mathlib`, `TauCeti`, and `PaperLib` carriers including `UpperHalfPlane`, `ℂ`, `MvPowerSeries ι ℝ`, `PowerSeries (MvPowerSeries ι ℝ)`, `ContDiff ℝ ⊤`, `Matrix`, `MvPolynomial`, and `PaperLib.Analysis.Complex.KontsevichWeights.{AngleFunction,WedgeIntegral,WheelIntegral}` and `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous`.
- **Minor source discrepancies**: Four minor, repairable discrepancies in `arXiv:1912.08742v2` (`Kontsevich_weights.tex` line `1400`, Section 3.4 Eqs. `(95)` & `(101)` at lines `1599–1601` & `1628–1630`, Section 3.4 prose after Eq. `(99)` at lines `1620–1626`, and Appendix A.3 Eq. `(125)` at line `1757`) are documented with public disproof theorems and sharp repairs in `## Formalization Notes` below; all downstream globalization results are proved with the corrected signs and exactness formulations.

## Module Map

All 14 modules below live under `Papers/arxiv_1912_08742/` in `namespace Papers.arxiv_1912_08742`.

| Module | Paper Section | Key Contents |
| --- | --- | --- |
| `Papers/arxiv_1912_08742/Graphs.lean` | §2 | Upper half-plane and complex configuration spaces, positive affine gauge fixing, admissible Kontsevich graphs, and classification of symplectic families $\Gamma_n$, $\Upsilon_n$, and $\Lambda_n$. |
| `Papers/arxiv_1912_08742/BinomialSums.lean` | §2.1–§2.2, Appendix A | Evaluations of binomial and hypergeometric sums $A(n)$, $B(n)$, $C(n)$ and Tables 1–2. |
| `Papers/arxiv_1912_08742/Weights.lean` | §2.1–§2.4 | Closed-form Kontsevich weights $w_{\Gamma_n} = \frac{1 - (-1)^n}{2^{n+2}(n+1)(n+2)}$, $w_{\Upsilon_n} = \frac{1 + (-1)^n}{2^{n+1}(n+1)}$, $w_{\Lambda_n} = \frac{1}{2^n}$, verification of Tables 1–2, and the Section 2.4 Eq. `(86)` cross-family identity $w_{\Gamma_n} = \frac{1}{n+1} w_{\Upsilon_{n+1}}$ (`gammaWeight_eq_div_upsilonWeight`). |
| `Papers/arxiv_1912_08742/FormalGeometry.lean` | §1.2, §3.5 | Formal exponential maps $\phi$, fiber Jacobian $J$, Grothendieck connection $D_G = d + L_R$, polynomial pullbacks, Darboux Poisson bivector, and cotangent bundle lift $\overline{\phi}$. |
| `Papers/arxiv_1912_08742/GrothendieckCohomology.lean` | §1.2, §3.4 | Formal Poincaré lemma for $D_G$ in degrees $0$ and $1$, smooth pullback $\mathsf{T}\phi^* f$, and $H^0_{D_G}(\Gamma(\widehat{\mathrm{Sym}}(T^*M))) \cong C^\infty(M)$. |
| `Papers/arxiv_1912_08742/CotangentLift.lean` | §3.5 | Symplectomorphism property of $\overline{\phi}$ for the canonical Darboux Poisson structure and vertical degree-$0$ bound on base components of $\overline{R}$. |
| `Papers/arxiv_1912_08742/StarProduct.lean` | §3.1–§3.3 | Explicit symplectic star product $\star$ (Eq. `(87)`), associativity for constant bivectors, deformed Grothendieck connection $\mathcal{D}_G$ (Eq. `(91)`), and Weyl curvature $F^M$ (Eq. `(93)`). |
| `Papers/arxiv_1912_08742/SymplecticConnection.lean` | §3.2–§3.3 | Moyal–Hamiltonian representation of $\mathcal{D}_G$, Leibniz derivation law on $\star$, and curvature commutator $[\mathcal{D}_a, \mathcal{D}_b]\sigma = -[F_{ab}, \sigma]_\star$. |
| `Papers/arxiv_1912_08742/DegreeTwoPoincare.lean` | §3.4 | Degree-$2$ formal Poincaré lemma for $D_G$ ($H^2_{D_G} = 0$). |
| `Papers/arxiv_1912_08742/BianchiIdentity.lean` | §3.3–§3.4 | All-orders Bianchi identity $\sum_{\mathrm{cyc}} \mathcal{D}_a F^M_{bc} = 0$ and low-order consequences ($D_G F_1 = 0$). |
| `Papers/arxiv_1912_08742/ModifiedConnection.lean` | §3.4 | Modified deformed Grothendieck connection $\overline{\mathcal{D}}_G = \mathcal{D}_G + [\gamma, \cdot]_\star$ (Eq. `(94)`), modified curvature $-F^M + d_{\mathcal{D}_G}\gamma + \gamma \wedge_\star \gamma$, and modified Bianchi identity. |
| `Papers/arxiv_1912_08742/FedosovGlobalization.lean` | §3.4 | Order-by-order curvature equations in $\hbar$ (Eqs. `(95)`–`(101)`) and all-orders recursive existence of a smooth flat modification $\gamma$. |
| `Papers/arxiv_1912_08742/GlobalStarProduct.lean` | §3.4 Remark 3.1 | Naive bullet product $\bullet$ (Eqs. `(102)`, `(105)`), explicit non-associativity proof (`bulletProduct_not_assoc`), all-orders Fedosov quantization map $\rho$ (Eq. `(103)`), and associative global star product $\star_M$ (Eq. `(104)`). |
| `Papers/arxiv_1912_08742/CotangentCurvature.lean` | §3.5 & Notes | Lifted connection and curvature simplification $F^N$ on $T^*M$ (Eqs. `(106)`–`(107)`, including the sharper vanishing theorem `weylCurv_cotangentLift_eq_zero`), plus four public disproofs of minor source discrepancies. |

## Formalization Notes

Four minor, repairable mathematical discrepancies were identified in the compiled LaTeX source `Kontsevich_weights.tex` (`arXiv:1912.08742v2`). Each is witnessed by a public disproof theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_1912_08742/CotangentCurvature.lean`, and all downstream results are formalized with the corrected formulations.

1. **Sign of the Weyl curvature term in the flatness equation (Section 3.4, Eqs. `(95)` and `(101)`, `Kontsevich_weights.tex` lines `1599–1601` and `1628–1630`, `arXiv:1912.08742v2`)**:
   - With $\overline{\mathcal{D}}_G = \mathcal{D}_G + [\gamma, \cdot]_\star$ (Eq. `(94)`, line `1596`) and the explicit signs of $\star$ (Eq. `(87)`, line `1551`), $\mathcal{D}_G$ (Eq. `(91)`, line `1574`), and $F^M$ (Eq. `(93)`, line `1587`), Eq. `(95)` prints $F^M + \mathcal{D}_G \gamma + \gamma \star \gamma = 0$ and Eq. `(101)` prints $F_1 + D_G \gamma_1 + (\gamma_0 \star \gamma_0)_1 = 0$.
   - As shown by `Papers.arxiv_1912_08742.deformedConn_comm_const` and `Papers.arxiv_1912_08742.modifiedDeformedConn_comm_const`, the commutator equals $[(-F^M + d_{\mathcal{D}_G}\gamma + \gamma \wedge_\star \gamma)_{ab}, \sigma]_\star$, so flatness requires $-F^M + d_{\mathcal{D}_G}\gamma + \gamma \wedge_\star \gamma = 0$. On the symplectic cubic shear formal exponential map `shearFormalExpMap` preserving `darbouxPoisson 1` on $\mathbb{R}^2$, any smooth $1$-form $\gamma$ with $\gamma_0 = 0$ solving $F_1 + D_G \gamma_1 = 0$ yields nonzero curvature $-2F_1 \neq 0$ and non-flat $\overline{\mathcal{D}}_G$.
   - **Disproof**: `Papers.arxiv_1912_08742.fedosov_curvature_sign_disproof`.
   - **Repair**: Formalized with `-F^M` in `Papers.arxiv_1912_08742.fedosovCurvature`, `Papers.arxiv_1912_08742.coeff_one_fedosovCurvature`, and `Papers.arxiv_1912_08742.exists_flat_modifiedDeformedConn`.

2. **Prose sanity-check value for $w_{\Upsilon_0}$ (Section 2.2, prose after Table 2, `Kontsevich_weights.tex` line `1400`, `arXiv:1912.08742v2`)**:
   - The sanity-check prose after Table 2 (line `1400`) writes that $\Upsilon_0$ has weight zero, whereas Eq. `(69)` (line `1378`, $w_{\Upsilon_n} = \frac{1 + (-1)^n}{2^{n+1}(n+1)}$), Table 2 (lines `1385–1398`), and Section 3.4 Eq. `(97)` (lines `1609–1612`, $\mathcal{D}_G = D_G + \hbar^2 \mathcal{D}_2 + \cdots$ explicitly citing $w_{\Upsilon_0} = 1$) all yield $w_{\Upsilon_0} = 1 \neq 0$.
   - **Disproof**: `Papers.arxiv_1912_08742.upsilonWeight_zero_ne_zero`.
   - **Repair**: Downstream modules use `Papers.arxiv_1912_08742.upsilonWeight_zero` (`upsilonWeight 0 = 1`).

3. **Degree confusion in the order-$\hbar^0$ equation $D_G \gamma_0 = 0$ (Section 3.4, prose after Eq. `(99)`, `Kontsevich_weights.tex` lines `1620–1626`, `arXiv:1912.08742v2`)**:
   - After Eq. `(99)` ($D_G \gamma_0 = 0$, line `1621`), the prose (line `1623`, citing Eq. `(100)` at line `1624`) states that $\gamma_0 = \mathsf{T}\phi^* f$ for some $f \in C^\infty(M)$ because $H^\bullet_{D_G}$ is concentrated in degree zero. Since $\gamma_0$ is a $1$-form, $D_G \gamma_0 = 0$ is solved by $D_G$-exact $1$-forms $\gamma_0 = D_G \sigma_0$ via $H^1_{D_G} = 0$, not $0$-form pullbacks $\mathsf{T}\phi^* f \in H^0_{D_G}$; on `stdFormalExpMap`, $\gamma_0 = D_G(y_0^2)$ is $D_G$-closed yet not component-wise of the form $\mathsf{T}\phi^* f_a$.
   - **Disproof**: `Papers.arxiv_1912_08742.grothendieckConnOneForm_closed_not_pullback`.
   - **Repair**: `Papers.arxiv_1912_08742.exists_flat_modifiedDeformedConn_of_closed_zero` solves all orders for any smooth $D_G$-closed $1$-form $\gamma_0$, and `Papers.arxiv_1912_08742.exists_flat_modifiedDeformedConn` constructs the $\gamma_0 = 0$ solution.

4. **Omitted term in an intermediate display for $A(n)$ (Appendix A.3, Eq. `(125)`, `Kontsevich_weights.tex` line `1757`, `arXiv:1912.08742v2`)**:
   - The first line of the split display Eq. `(125)` (line `1757`) writes $\frac{(-1)^{n+1}}{n+1}\sum_{k=0}^{n}\binom{n+1}{k}\left(-\frac{3}{2}\right)^{n-k+1} = \frac{(-1)^n}{n+1}$ before restoring the missing term $\frac{1}{2^{n+1}(n+1)}$ on line `1758`. For every $n \in \mathbb{N}$, the left-hand side equals $\frac{1}{2^{n+1}(n+1)} + \frac{(-1)^n}{n+1} \neq \frac{(-1)^n}{n+1}$; the final identity for $A(n)$ in Eq. `(126)` (line `1763`) is unaffected.
   - **Disproof**: `Papers.arxiv_1912_08742.appendixA3_intermediate_eq_false`.
   - **Repair**: `Papers.arxiv_1912_08742.sumA_eq` proves $A(n) = \frac{(-1)^n}{2^{n+1}(n+1)}$ directly.
