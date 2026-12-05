module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Mohamd Saleem Lone,
   Pinaki Ranjan Ghosh, "Conformal image of an osculating curve on a smooth immersed surface",
   arXiv:1907.03597 (v1), https://arxiv.org/abs/1907.03597, DOI:
   https://doi.org/10.1016/j.geomphys.2020.103625. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_03597.SurfaceCurves
public import Papers.arxiv_1907_03597.ChristoffelConformal

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conformal Images of Osculating Curves and Normal-Component Relations

Formalization of the main conformal-transfer and normal-component theorems for osculating curves
on smooth immersed surfaces in $\mathbb{E}^3$ from Section 3 of `arXiv:1907.03597v1`:
- Operator partial derivatives and second-order conformal frame derivatives.
- Conformal, homothetic, isometric, and linear-homothety osculating-curve transfer theorems.
- Normal-component difference identities, Monge-patch first and second fundamental forms,
  conformal rigidity of Monge-patch dilations, and normal-component invariance characterizations.
- An intended-domain non-homothetic conformal witness via spherical inversion along the unit circle.

## Main declarations

- `partialOp`, `paramSecondDeriv_of_conformal_factor`,
  `paramSecondDeriv_01_of_conformal_factor_alt`: conformal frame differentiation formulas.
- `osculating_image_eq_linear_comb_of_conformal_cond`, `isOsculatingCurveAt_conformal_image`,
  `osculating_image_frenet_decomp`, `isOsculatingCurveAt_homothetic_image`,
  `isOsculatingCurveAt_isometric_image`, `osculating_transfer_of_linear_homothety`:
  Theorem 3.1, Corollaries 3.2 and 3.3, and the origin-preserving linear homothety case.
- `inner_osculating_unitNormal`, `inner_osculating_unitNormal_eq_normalCurvature`,
  `inner_osculating_image_unitNormal`, `inner_osculating_image_unitNormal_eq_normalCurvature`,
  `normal_component_conformal_diff`, `normal_component_conformal_diff_normalCross`,
  `mongePatch`, `firstFundForm_mongePatch`, `secondFundFormMat_mongePatch`,
  `mongePatch_conformal_dilation_sq_eq_one`, `normal_component_conformal_diff_eq_normalCurvature`,
  `normal_component_conformallyInvariant_of`, `normal_component_conformallyInvariant_iff`,
  `normal_component_homotheticallyInvariant_of`, `normal_component_isometric_invariant_of`:
  repaired Theorem 3.4, Monge-patch fundamental forms, and repaired Corollaries 3.5–3.7.
- `planeInversionParam`, `planeInversionDilation`, `planeInversionOrthOp`, `unitCircleParam`,
  `theorem_3_1_nonhomothetic_witness`: non-homothetic conformal witness for Theorem 3.1.

## Source correspondence

Corresponds to Section 3 (`main.tex:170-291`) of `arXiv:1907.03597v1`:
- Equations `\label{2.2}`, `\label{q3.7}` (`main.tex:180-192`):
  `partialOp`, `paramSecondDeriv_of_conformal_factor`,
  `paramSecondDeriv_01_of_conformal_factor_alt`.
- Theorem 3.1 (`\label{j2.2}`, `main.tex:170-209`):
  `osculating_image_eq_linear_comb_of_conformal_cond`, `isOsculatingCurveAt_conformal_image`,
  `osculating_image_frenet_decomp`.
- Corollaries 3.2 and 3.3 (`main.tex:213-228`):
  `isOsculatingCurveAt_homothetic_image`, `isOsculatingCurveAt_isometric_image`.
- Theorem 3.4 and Monge-patch formulas (`\label{k3.7}`, `main.tex:229-261`):
  `inner_osculating_unitNormal`,
  `inner_osculating_image_unitNormal`, `normal_component_conformal_diff`,
  `normal_component_conformal_diff_normalCross`, `mongePatch`, `firstFundForm_mongePatch`,
  `secondFundFormMat_mongePatch`, `mongePatch_conformal_dilation_sq_eq_one`.
- Corollaries 3.5–3.7 (`\label{cor3.5}`, `main.tex:262-291`):
  `normal_component_conformal_diff_eq_normalCurvature`,
  `normal_component_conformallyInvariant_of`, `normal_component_conformallyInvariant_iff`,
  `normal_component_homotheticallyInvariant_of`, `normal_component_isometric_invariant_of`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted square root in the Monge-patch
second fundamental form denominator (`main.tex:242,250`), the resulting powers of $\delta$ and $W$
in Theorem 3.4 (`main.tex:232,258`), the speed-rescaling factor in `main.tex:211-212,273`, and the
repaired invariance conditions in Corollaries 3.5–3.7.
-/

public section

namespace Papers.arxiv_1907_03597

open PaperLib.Curvilinear InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Operator partial derivatives and conformal frame derivatives -/

section ConformalFrameDerivatives

/-- Partial derivative $\frac{\partial Q}{\partial u_k}(p)$ of an operator-valued field
$Q : \mathbb{R}^2 \to (\mathbb{R}^3 \to_L \mathbb{R}^3)$ along the $k$-th coordinate axis. -/
def partialOp (Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)) (k : Fin 2) (p : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  fderiv ℝ Q p (EuclideanSpace.single k 1)

/-- Definitional unfolding of `partialOp`. -/
theorem partialOp_def (Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)) (k : Fin 2) (p : ℝ²) :
    partialOp Q k p = fderiv ℝ Q p (EuclideanSpace.single k 1) := by rfl

/-- Every coordinate partial derivative of a locally constant operator field vanishes. -/
theorem partialOp_const_nhds {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {L : ℝ³ →L[ℝ] ℝ³} {p : ℝ²}
    (hconst : ∀ᶠ q in 𝓝 p, Q q = L) (k : Fin 2) :
    partialOp Q k p = 0 := by
  rw [partialOp_def, Filter.EventuallyEq.fderiv_eq hconst, fderiv_const_apply]
  rfl

private lemma differentiableAt_paramTangent {Φ : ℝ² → ℝ³} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ paramTangent Φ q j) p := by
  have hft : HasFDerivAt (fun q ↦ paramTangent Φ q j)
      ((fderiv ℝ (fderiv ℝ Φ) p).flip (EuclideanSpace.single j 1)) p := by
    simpa only [paramTangent_def] using
      hΦ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  exact hft.differentiableAt

/-- Second-order partial derivatives of a surface patch whose tangent frame factors conformally as
$\tilde{\Phi}_j = \delta \cdot Q(\Phi_j)$ near $p$:
$\tilde{\Phi}_{kj} = (\partial_k \delta)\, Q(\Phi_j) + \delta\, (\partial_k Q)(\Phi_j) +
\delta\, Q(\Phi_{kj})$. -/
theorem paramSecondDeriv_of_conformal_factor {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ}
    {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hδ : DifferentiableAt ℝ δ p) (hQ : DifferentiableAt ℝ Q p)
    (hfact : ∀ᶠ q in 𝓝 p, ∀ i : Fin 2, paramTangent Ψ q i = δ q • Q q (paramTangent Φ q i))
    (k j : Fin 2) :
    paramSecondDeriv Ψ p k j =
      partialDeriv k δ p • Q p (paramTangent Φ p j) +
        δ p • partialOp Q k p (paramTangent Φ p j) +
        δ p • Q p (paramSecondDeriv Φ p k j) := by
  have hev : (fun q ↦ paramTangent Ψ q j) =ᶠ[𝓝 p]
      fun q ↦ δ q • Q q (paramTangent Φ q j) :=
    hfact.mono fun q hq ↦ hq j
  have hv : DifferentiableAt ℝ (fun q ↦ paramTangent Φ q j) p :=
    differentiableAt_paramTangent hΦ j
  have hQv : HasFDerivAt (fun q ↦ Q q (paramTangent Φ q j))
      ((Q p).comp (fderiv ℝ (fun q ↦ paramTangent Φ q j) p) +
        (fderiv ℝ Q p).flip (paramTangent Φ p j)) p :=
    hQ.hasFDerivAt.clm_apply hv.hasFDerivAt
  have hprod := hδ.hasFDerivAt.smul hQv
  rw [paramSecondDeriv_def, Filter.EventuallyEq.fderiv_eq hev,
    show (fun q ↦ δ q • Q q (paramTangent Φ q j)) = δ • fun q ↦ Q q (paramTangent Φ q j) from rfl,
    hprod.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply, ← partialDeriv_eq_fderiv, ← partialOp_def,
    ← paramSecondDeriv_def, smul_add]
  abel

/-- Alternate mixed second-derivative identity obtained by Schwarz symmetry:
$\tilde{\Phi}_{uv} = \delta_v\, Q(\Phi_u) + \delta\, (\partial_v Q)(\Phi_u) +
\delta\, Q(\Phi_{uv})$. -/
theorem paramSecondDeriv_01_of_conformal_factor_alt {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ}
    {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hΨ : ContDiffAt ℝ 2 Ψ p)
    (hδ : DifferentiableAt ℝ δ p) (hQ : DifferentiableAt ℝ Q p)
    (hfact : ∀ᶠ q in 𝓝 p, ∀ i : Fin 2, paramTangent Ψ q i = δ q • Q q (paramTangent Φ q i)) :
    paramSecondDeriv Ψ p 0 1 =
      partialDeriv 1 δ p • Q p (paramTangent Φ p 0) +
        δ p • partialOp Q 1 p (paramTangent Φ p 0) +
        δ p • Q p (paramSecondDeriv Φ p 0 1) := by
  rw [paramSecondDeriv_comm hΨ 0 1,
    paramSecondDeriv_of_conformal_factor hΦ hδ hQ hfact 1 0,
    paramSecondDeriv_comm hΦ 1 0]

end ConformalFrameDerivatives

/-! ### Conformal image of an osculating curve -/

section OsculatingTransfer

/-- Under a conformal tangent factorization $\tilde{\Phi}_i = \delta Q(\Phi_i)$ and the conformal
transfer condition, the image position vector $\tilde{\sigma}(s)$ is an explicit linear combination
of $\tilde{\sigma}'(s)$ and $\tilde{\sigma}''(s)$:
$\tilde{\sigma}(s) = \xi \tilde{\sigma}'(s) + (\mu / \kappa) \tilde{\sigma}''(s)$. -/
theorem osculating_image_eq_linear_comb_of_conformal_cond
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hQ : DifferentiableAt ℝ Q (γ s))
    (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hfact : ∀ᶠ q in 𝓝 (γ s), ∀ i : Fin 2, paramTangent Ψ q i = δ q • Q q (paramTangent Φ q i))
    (hcond : surfaceCurve Ψ γ s - δ (γ s) • Q (γ s) (surfaceCurve Φ γ s) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) •
        (deriv γ s 0 ^ 2 •
            (partialDeriv 0 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 0) +
              δ (γ s) • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 0)) +
          (2 * deriv γ s 0 * deriv γ s 1) •
            (partialDeriv 0 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 1) +
              δ (γ s) • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 1)) +
          deriv γ s 1 ^ 2 •
            (partialDeriv 1 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 1) +
              δ (γ s) • partialOp Q 1 (γ s) (paramTangent Φ (γ s) 1)))) :
    surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s := by
  have hfact_p := hfact.self_of_nhds
  have hΨ_u : paramTangent Ψ (γ s) 0 = δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 0) := hfact_p 0
  have hΨ_v : paramTangent Ψ (γ s) 1 = δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 1) := hfact_p 1
  have hΨ_uu := paramSecondDeriv_of_conformal_factor hΦ hδ hQ hfact 0 0
  have hΨ_uv := paramSecondDeriv_of_conformal_factor hΦ hδ hQ hfact 0 1
  have hΨ_vv := paramSecondDeriv_of_conformal_factor hΦ hδ hQ hfact 1 1
  have hσ := osculating_surfaceCurve_eq hΦ hγ hunit hosc
  have hQσ : δ (γ s) • Q (γ s) (surfaceCurve Φ γ s) =
      ξ • (deriv γ s 0 • paramTangent Ψ (γ s) 0 + deriv γ s 1 • paramTangent Ψ (γ s) 1) +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) •
          (deriv (deriv γ) s 0 • paramTangent Ψ (γ s) 0 +
            deriv (deriv γ) s 1 • paramTangent Ψ (γ s) 1 +
            deriv γ s 0 ^ 2 • (δ (γ s) • Q (γ s) (paramSecondDeriv Φ (γ s) 0 0)) +
            (2 * deriv γ s 0 * deriv γ s 1) •
              (δ (γ s) • Q (γ s) (paramSecondDeriv Φ (γ s) 0 1)) +
            deriv γ s 1 ^ 2 • (δ (γ s) • Q (γ s) (paramSecondDeriv Φ (γ s) 1 1))) := by
    conv_lhs => rw [hσ]
    simp only [map_add, map_smul, smul_add, hΨ_u, hΨ_v]
    simp only [smul_smul]
    module
  have hΨs : surfaceCurve Ψ γ s =
      δ (γ s) • Q (γ s) (surfaceCurve Φ γ s) +
        (surfaceCurve Ψ γ s - δ (γ s) • Q (γ s) (surfaceCurve Φ γ s)) := by
    abel
  conv_lhs => rw [hΨs, hcond, hQσ]
  rw [deriv_surfaceCurve (hΨ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num)),
    deriv_deriv_surfaceCurve hΨ hγ, hΨ_uu, hΨ_uv, hΨ_vv]
  simp only [smul_add]
  module

/-- **Conformal image of an osculating curve**: if a unit-speed osculating curve $\sigma = \Phi
\circ \gamma$ satisfies the conformal transfer condition with respect to a conformal frame
factorization $\tilde{\Phi}_i = \delta Q(\Phi_i)$, then the image curve $\tilde{\sigma} = \Psi
\circ \gamma$ is an osculating curve at $s$. -/
theorem isOsculatingCurveAt_conformal_image
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hQ : DifferentiableAt ℝ Q (γ s))
    (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hfact : ∀ᶠ q in 𝓝 (γ s), ∀ i : Fin 2, paramTangent Ψ q i = δ q • Q q (paramTangent Φ q i))
    (hcond : surfaceCurve Ψ γ s - δ (γ s) • Q (γ s) (surfaceCurve Φ γ s) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) •
        (deriv γ s 0 ^ 2 •
            (partialDeriv 0 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 0) +
              δ (γ s) • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 0)) +
          (2 * deriv γ s 0 * deriv γ s 1) •
            (partialDeriv 0 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 1) +
              δ (γ s) • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 1)) +
          deriv γ s 1 ^ 2 •
            (partialDeriv 1 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 1) +
              δ (γ s) • partialOp Q 1 (γ s) (paramTangent Φ (γ s) 1)))) :
    IsOsculatingCurveAt (surfaceCurve Ψ γ) s :=
  isOsculatingCurveAt_of_eq_linear_comb
    (osculating_image_eq_linear_comb_of_conformal_cond hΦ hΨ hδ hQ hγ hunit hosc hfact hcond)

/-- Explicit Frenet-frame decomposition of the conformal image $\tilde{\sigma} = \Psi \circ \gamma$
under the conformal transfer condition, exhibiting the exact normal coefficient
$\tilde{\mu} = (\mu / \kappa) \delta(\gamma(s))^2 \tilde{\kappa}$. -/
theorem osculating_image_frenet_decomp
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hQ : DifferentiableAt ℝ Q (γ s))
    (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hfact : ∀ᶠ q in 𝓝 (γ s), ∀ i : Fin 2, paramTangent Ψ q i = δ q • Q q (paramTangent Φ q i))
    (hcond : surfaceCurve Ψ γ s - δ (γ s) • Q (γ s) (surfaceCurve Φ γ s) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) •
        (deriv γ s 0 ^ 2 •
            (partialDeriv 0 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 0) +
              δ (γ s) • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 0)) +
          (2 * deriv γ s 0 * deriv γ s 1) •
            (partialDeriv 0 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 1) +
              δ (γ s) • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 1)) +
          deriv γ s 1 ^ 2 •
            (partialDeriv 1 δ (γ s) • Q (γ s) (paramTangent Φ (γ s) 1) +
              δ (γ s) • partialOp Q 1 (γ s) (paramTangent Φ (γ s) 1))))
    (hconf : IsLocalConformalAt Φ Ψ δ (γ s))
    (hreg : deriv (surfaceCurve Ψ γ) s ≠ 0)
    (hacc : curveNormalAccel (surfaceCurve Ψ γ) s ≠ 0) :
    surfaceCurve Ψ γ s =
      (ξ * |δ (γ s)| +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) *
          (inner ℝ (deriv (deriv (surfaceCurve Ψ γ)) s) (deriv (surfaceCurve Ψ γ) s) /
            |δ (γ s)|)) • curveTangent (surfaceCurve Ψ γ) s +
      ((μ / frenetCurvature (surfaceCurve Φ γ) s) * (δ (γ s)) ^ 2 *
        frenetCurvature (surfaceCurve Ψ γ) s) • principalNormal (surfaceCurve Ψ γ) s := by
  have hlin :=
    osculating_image_eq_linear_comb_of_conformal_cond hΦ hΨ hδ hQ hγ hunit hosc hfact hcond
  have hfr := eq_frenet_of_eq_linear_comb hreg hacc hlin
  have hnorm : ‖deriv (surfaceCurve Ψ γ) s‖ = |δ (γ s)| := by
    rw [norm_deriv_surfaceCurve_conformal (hΦ.differentiableAt (by norm_num))
      (hΨ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num)) hconf,
      hunit.self_of_nhds, mul_one]
  simpa only [hnorm, sq_abs] using hfr

/-- **Homothetic image of an osculating curve**: specialization to a locally constant dilation
factor $\delta \equiv c$, eliminating the $\delta_u, \delta_v$ terms. -/
theorem isOsculatingCurveAt_homothetic_image
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {γ : ℝ → ℝ²} {s ξ μ c : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hQ : DifferentiableAt ℝ Q (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hfact : ∀ᶠ q in 𝓝 (γ s), ∀ i : Fin 2, paramTangent Ψ q i = δ q • Q q (paramTangent Φ q i))
    (hcond : surfaceCurve Ψ γ s - c • Q (γ s) (surfaceCurve Φ γ s) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) •
        (deriv γ s 0 ^ 2 • (c • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 0)) +
          (2 * deriv γ s 0 * deriv γ s 1) •
            (c • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 1)) +
          deriv γ s 1 ^ 2 • (c • partialOp Q 1 (γ s) (paramTangent Φ (γ s) 1)))) :
    IsOsculatingCurveAt (surfaceCurve Ψ γ) s := by
  have hδ : DifferentiableAt ℝ δ (γ s) :=
    (differentiableAt_const c).congr_of_eventuallyEq hconst
  have hδp : δ (γ s) = c := hconst.self_of_nhds
  have hδ0 : partialDeriv 0 δ (γ s) = 0 := partialDeriv_const_nhds hconst 0
  have hδ1 : partialDeriv 1 δ (γ s) = 0 := partialDeriv_const_nhds hconst 1
  refine isOsculatingCurveAt_conformal_image hΦ hΨ hδ hQ hγ hunit hosc hfact ?_
  simpa only [hδp, hδ0, hδ1, zero_smul, zero_add] using hcond

/-- **Isometric image of an osculating curve**: specialization to constant unit dilation
$\delta \equiv 1$. -/
theorem isOsculatingCurveAt_isometric_image
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {Q : ℝ² → (ℝ³ →L[ℝ] ℝ³)} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hQ : DifferentiableAt ℝ Q (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = 1)
    (hfact : ∀ᶠ q in 𝓝 (γ s), ∀ i : Fin 2, paramTangent Ψ q i = δ q • Q q (paramTangent Φ q i))
    (hcond : surfaceCurve Ψ γ s - Q (γ s) (surfaceCurve Φ γ s) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) •
        (deriv γ s 0 ^ 2 • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 0) +
          (2 * deriv γ s 0 * deriv γ s 1) • partialOp Q 0 (γ s) (paramTangent Φ (γ s) 1) +
          deriv γ s 1 ^ 2 • partialOp Q 1 (γ s) (paramTangent Φ (γ s) 1))) :
    IsOsculatingCurveAt (surfaceCurve Ψ γ) s := by
  refine isOsculatingCurveAt_homothetic_image hΦ hΨ hQ hγ hunit hosc hconst hfact ?_
  simpa only [one_smul] using hcond

/-- Every origin-preserving linear homothety $\Psi(q) = c\, L(\Phi(q))$ transfers any unit-speed
osculating curve automatically to an osculating curve with the exact velocity/acceleration
combination $\tilde{\sigma}(s) = \xi \tilde{\sigma}'(s) + (\mu / \kappa) \tilde{\sigma}''(s)$. -/
theorem osculating_transfer_of_linear_homothety
    {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ c : ℝ} {L : ℝ³ →L[ℝ] ℝ³}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hΨ_eq : ∀ᶠ q in 𝓝 (γ s), Ψ q = c • L (Φ q)) :
    surfaceCurve Ψ γ s =
        ξ • deriv (surfaceCurve Ψ γ) s +
          (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s ∧
      IsOsculatingCurveAt (surfaceCurve Ψ γ) s := by
  have hΨ : ContDiffAt ℝ 2 Ψ (γ s) := by
    have hcomp : ContDiffAt ℝ 2 (fun q ↦ (c • L) (Φ q)) (γ s) :=
      (c • L).contDiff.contDiffAt.comp (γ s) hΦ
    exact hcomp.congr_of_eventuallyEq (hΨ_eq.mono fun q hq ↦ by simpa using hq)
  have hfact : ∀ᶠ q in 𝓝 (γ s), ∀ i : Fin 2,
      paramTangent Ψ q i = c • L (paramTangent Φ q i) := by
    have hevΦ : ∀ᶠ q in 𝓝 (γ s), DifferentiableAt ℝ Φ q :=
      (hΦ.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
    filter_upwards [hΨ_eq.eventually_nhds, hevΦ] with q hq hΦq i
    have hcomp : HasFDerivAt (fun r ↦ (c • L) (Φ r)) ((c • L).comp (fderiv ℝ Φ q)) q :=
      (c • L).hasFDerivAt.comp q hΦq.hasFDerivAt
    have hq' : Ψ =ᶠ[𝓝 q] fun r ↦ (c • L) (Φ r) :=
      hq.mono fun r hr ↦ by simpa using hr
    rw [paramTangent_def, Filter.EventuallyEq.fderiv_eq hq', hcomp.fderiv,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ← paramTangent_def]
  have hlin : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s := by
    refine osculating_image_eq_linear_comb_of_conformal_cond
      (δ := fun _ ↦ c) (Q := fun _ ↦ L) hΦ hΨ (differentiableAt_const c)
      (differentiableAt_const L) hγ hunit hosc hfact ?_
    have hΨp : surfaceCurve Ψ γ s = c • L (surfaceCurve Φ γ s) := by
      simp only [surfaceCurve_apply]
      exact hΨ_eq.self_of_nhds
    rw [hΨp, sub_self]
    simp only [partialDeriv_const, partialOp_def, fderiv_const_apply, zero_apply, zero_smul,
      smul_zero, add_zero]
  exact ⟨hlin, isOsculatingCurveAt_of_eq_linear_comb hlin⟩

end OsculatingTransfer

/-! ### Normal component of an osculating curve, Monge patches, and conformal invariance -/

section NormalComponent

/-- Normal component of a unit-speed osculating curve in terms of the second fundamental form:
$\langle \sigma(s), \mathbf{N} \rangle = (\mu / \kappa)(L u'^2 + 2 M u' v' + N v'^2)$. -/
theorem inner_osculating_unitNormal {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s) :
    inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) *
        (secondFundFormMat Φ (γ s) 0 0 * deriv γ s 0 ^ 2 +
          2 * secondFundFormMat Φ (γ s) 0 1 * deriv γ s 0 * deriv γ s 1 +
          secondFundFormMat Φ (γ s) 1 1 * deriv γ s 1 ^ 2) := by
  rw [osculating_surfaceCurve_eq_deriv hΦ hγ hunit hosc, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, deriv_surfaceCurve (hΦ.differentiableAt (by norm_num))
      (hγ.differentiableAt (by norm_num)),
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_paramTangent_unitNormal, inner_paramTangent_unitNormal,
    inner_deriv_deriv_unitNormal hΦ hγ]
  ring

/-- Normal component of a unit-speed osculating curve expressed via normal curvature:
$\langle \sigma(s), \mathbf{N} \rangle = (\mu / \kappa)\, \kappa_n$. -/
theorem inner_osculating_unitNormal_eq_normalCurvature {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s) :
    inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) * normalCurvature Φ γ s := by
  rw [inner_osculating_unitNormal hΦ hγ hunit hosc,
    normalCurvature_eq_secondFundForm hΦ hγ hunit.self_of_nhds]

/-- Normal component of the transferred image curve $\tilde{\sigma} = \Psi \circ \gamma$ in terms
of the image second fundamental form $(\tilde{L}, \tilde{M}, \tilde{N})$. -/
theorem inner_osculating_image_unitNormal {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s)) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) *
        (secondFundFormMat Ψ (γ s) 0 0 * deriv γ s 0 ^ 2 +
          2 * secondFundFormMat Ψ (γ s) 0 1 * deriv γ s 0 * deriv γ s 1 +
          secondFundFormMat Ψ (γ s) 1 1 * deriv γ s 1 ^ 2) := by
  rw [h_transfer, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    deriv_surfaceCurve (hΨ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num)),
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_paramTangent_unitNormal, inner_paramTangent_unitNormal,
    inner_deriv_deriv_unitNormal hΨ hγ]
  ring

/-- Normal component of the transferred conformal image expressed via the image normal curvature:
$\langle \tilde{\sigma}(s), \tilde{\mathbf{N}} \rangle = (\mu / \kappa)\, \delta^2\,
\tilde{\kappa}_n$. -/
theorem inner_osculating_image_unitNormal_eq_normalCurvature
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hγ : ContDiffAt ℝ 2 γ s) (hconf : IsLocalConformalAt Φ Ψ δ (γ s))
    (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s)) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) * (δ (γ s)) ^ 2 * normalCurvature Ψ γ s := by
  have hnorm : ‖deriv (surfaceCurve Ψ γ) s‖ ^ 2 = (δ (γ s)) ^ 2 := by
    rw [norm_deriv_surfaceCurve_conformal hΦ (hΨ.differentiableAt (by norm_num))
      (hγ.differentiableAt (by norm_num)) hconf, hunit, mul_one, sq_abs]
  have hδ_ne : δ (γ s) ≠ 0 := ((isLocalConformalAt_def Φ Ψ δ (γ s)).mp hconf).1
  rw [inner_osculating_image_unitNormal hΨ hγ h_transfer,
    normalCurvature_eq_secondFundForm_div hΨ hγ, hnorm]
  field_simp [hδ_ne]

/-- Conformal difference of normal components in terms of the second fundamental forms
$(\tilde{L} - \delta^2 L, \tilde{M} - \delta^2 M, \tilde{N} - \delta^2 N)$. -/
theorem normal_component_conformal_diff
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s)) -
        (δ (γ s)) ^ 2 * inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) *
        (deriv γ s 0 ^ 2 *
            (secondFundFormMat Ψ (γ s) 0 0 - (δ (γ s)) ^ 2 * secondFundFormMat Φ (γ s) 0 0) +
          2 * deriv γ s 0 * deriv γ s 1 *
            (secondFundFormMat Ψ (γ s) 0 1 - (δ (γ s)) ^ 2 * secondFundFormMat Φ (γ s) 0 1) +
          deriv γ s 1 ^ 2 *
            (secondFundFormMat Ψ (γ s) 1 1 - (δ (γ s)) ^ 2 * secondFundFormMat Φ (γ s) 1 1)) := by
  rw [inner_osculating_image_unitNormal hΨ hγ h_transfer,
    inner_osculating_unitNormal hΦ hγ hunit hosc]
  ring

private lemma secondFundFormMat_conformal_diff_entry
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hconf : IsLocalConformalAt Φ Ψ δ p) (i j : Fin 2) :
    secondFundFormMat Ψ p i j - (δ p) ^ 2 * secondFundFormMat Φ p i j =
      (1 / ((δ p) ^ 2 * areaElement Φ p)) *
        (inner ℝ (paramSecondDeriv Ψ p i j) (normalCross Ψ p) -
          (δ p) ^ 4 * inner ℝ (paramSecondDeriv Φ p i j) (normalCross Φ p)) := by
  rw [secondFundFormMat_apply, secondFundFormMat_apply, unitNormal_def, unitNormal_def,
    real_inner_smul_right, real_inner_smul_right, ← areaElement_eq_norm_normalCross,
    ← areaElement_eq_norm_normalCross, areaElement_of_isLocalConformalAt hconf]
  by_cases hW : areaElement Φ p = 0
  · simp [hW]
  · have hδ_ne : δ p ≠ 0 := ((isLocalConformalAt_def Φ Ψ δ p).mp hconf).1
    field_simp [hW, hδ_ne]

/-- **Conformal normal-component difference via surface normals** (general repaired form):
expresses $\tilde{\sigma} \cdot \tilde{\mathbf{N}} - \delta^2 (\sigma \cdot \mathbf{N})$ with
the exact area-element factor $1 / (\delta^2 W)$ and $\delta^4$ weight on the unnormalized normal
products $\langle \Phi_{ij}, \Phi_u \times \Phi_v \rangle$. -/
theorem normal_component_conformal_diff_normalCross
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hconf : IsLocalConformalAt Φ Ψ δ (γ s))
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s)) -
        (δ (γ s)) ^ 2 * inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) * (1 / ((δ (γ s)) ^ 2 * areaElement Φ (γ s))) *
        (deriv γ s 0 ^ 2 *
            (inner ℝ (paramSecondDeriv Ψ (γ s) 0 0) (normalCross Ψ (γ s)) -
              (δ (γ s)) ^ 4 * inner ℝ (paramSecondDeriv Φ (γ s) 0 0) (normalCross Φ (γ s))) +
          2 * deriv γ s 0 * deriv γ s 1 *
            (inner ℝ (paramSecondDeriv Ψ (γ s) 0 1) (normalCross Ψ (γ s)) -
              (δ (γ s)) ^ 4 * inner ℝ (paramSecondDeriv Φ (γ s) 0 1) (normalCross Φ (γ s))) +
          deriv γ s 1 ^ 2 *
            (inner ℝ (paramSecondDeriv Ψ (γ s) 1 1) (normalCross Ψ (γ s)) -
              (δ (γ s)) ^ 4 * inner ℝ (paramSecondDeriv Φ (γ s) 1 1) (normalCross Φ (γ s)))) := by
  rw [normal_component_conformal_diff hΦ hΨ hγ hunit hosc h_transfer,
    secondFundFormMat_conformal_diff_entry hconf 0 0,
    secondFundFormMat_conformal_diff_entry hconf 0 1,
    secondFundFormMat_conformal_diff_entry hconf 1 1]
  ring

/-! ### Monge patches and conformal dilation rigidity -/

/-- Monge patch (graph surface) $\Phi(u, v) = (u, v, f(u, v))$ determined by $f : \mathbb{R}^2 \to
\mathbb{R}$. -/
def mongePatch (f : ℝ² → ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![p 0, p 1, f p]

/-- Pointwise evaluation of `mongePatch`. -/
@[simp]
theorem mongePatch_apply (f : ℝ² → ℝ) (p : ℝ²) :
    mongePatch f p = toLp 2 ![p 0, p 1, f p] := by rfl

private lemma mongePatch_eq_sum (f : ℝ² → ℝ) :
    mongePatch f = fun p ↦
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) p •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) p •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        f p • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext p
  ext k
  fin_cases k <;> simp [mongePatch_apply]

/-- Coordinate tangent vectors of a Monge patch $\Phi(u, v) = (u, v, f(u, v))$. -/
theorem paramTangent_mongePatch {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) (i : Fin 2) :
    paramTangent (mongePatch f) p i =
      (if i = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
        else EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        partialDeriv i f p • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 := (P0.hasFDerivAt (x := p)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (P1.hasFDerivAt (x := p)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have h2 := hf.hasFDerivAt.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hsum := (h0.fun_add h1).fun_add h2
  rw [paramTangent_def, mongePatch_eq_sum, hsum.fderiv]
  fin_cases i <;>
    simp [P0, P1, partialDeriv_eq_fderiv, EuclideanSpace.single]

/-- First fundamental form coefficients and squared area element of a Monge patch:
$E = 1 + f_u^2$, $F = f_u f_v$, $G = 1 + f_v^2$, and $W^2 = 1 + f_u^2 + f_v^2$. -/
theorem firstFundForm_mongePatch {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    firstFundForm (mongePatch f) p 0 0 = 1 + partialDeriv 0 f p ^ 2 ∧
    firstFundForm (mongePatch f) p 0 1 = partialDeriv 0 f p * partialDeriv 1 f p ∧
    firstFundForm (mongePatch f) p 1 1 = 1 + partialDeriv 1 f p ^ 2 ∧
    areaElement (mongePatch f) p ^ 2 =
      1 + partialDeriv 0 f p ^ 2 + partialDeriv 1 f p ^ 2 := by
  have h0 : paramTangent (mongePatch f) p 0 = toLp 2 ![1, 0, partialDeriv 0 f p] := by
    rw [paramTangent_mongePatch hf 0]
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have h1 : paramTangent (mongePatch f) p 1 = toLp 2 ![0, 1, partialDeriv 1 f p] := by
    rw [paramTangent_mongePatch hf 1]
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have hE : firstFundForm (mongePatch f) p 0 0 = 1 + partialDeriv 0 f p ^ 2 := by
    rw [firstFundForm_apply, h0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hF : firstFundForm (mongePatch f) p 0 1 = partialDeriv 0 f p * partialDeriv 1 f p := by
    rw [firstFundForm_apply, h0, h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hG : firstFundForm (mongePatch f) p 1 1 = 1 + partialDeriv 1 f p ^ 2 := by
    rw [firstFundForm_apply, h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hW : areaElement (mongePatch f) p ^ 2 =
      1 + partialDeriv 0 f p ^ 2 + partialDeriv 1 f p ^ 2 := by
    rw [areaElement_sq_eq_EG_sub_F_sq, hE, hF, hG]
    ring
  exact ⟨hE, hF, hG, hW⟩

/-- Second fundamental form coefficients of a $C^2$ Monge patch (with the true square-root area
element $W = \sqrt{1 + f_u^2 + f_v^2}$ in the denominator):
$II_{ij} = \partial_i \partial_j f / W$. -/
theorem secondFundFormMat_mongePatch {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p)
    (i j : Fin 2) :
    secondFundFormMat (mongePatch f) p i j =
      partialDeriv i (partialDeriv j f) p / areaElement (mongePatch f) p := by
  have hfp : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  let e_base : ℝ³ := if j = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    else EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hev : (fun q ↦ paramTangent (mongePatch f) q j) =ᶠ[𝓝 p]
      fun q ↦ e_base + partialDeriv j f q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    ((hf.eventually (by norm_num)).mono fun q hq ↦
      paramTangent_mongePatch (hq.differentiableAt (by norm_num)) j)
  have hdiff_dj : DifferentiableAt ℝ (partialDeriv j f) p := differentiableAt_partialDeriv hf j
  have hsd : paramSecondDeriv (mongePatch f) p i j =
      partialDeriv i (partialDeriv j f) p • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    have hconst : HasFDerivAt (fun _ : ℝ² ↦ e_base) 0 p := hasFDerivAt_const (𝕜 := ℝ) e_base p
    have hsmul := hdiff_dj.hasFDerivAt.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    rw [paramSecondDeriv_def, Filter.EventuallyEq.fderiv_eq hev, (hconst.fun_add hsmul).fderiv]
    simp [partialDeriv_eq_fderiv]
  have hnc_z : (normalCross (mongePatch f) p) 2 = 1 := by
    have h0 := paramTangent_mongePatch hfp 0
    have h1 := paramTangent_mongePatch hfp 1
    rw [normalCross_def, h0, h1]
    simp [crossProduct, EuclideanSpace.single]
  rw [secondFundFormMat_apply, unitNormal_def, real_inner_smul_right,
    ← areaElement_eq_norm_normalCross, hsd, real_inner_smul_left,
    EuclideanSpace.inner_single_left, hnc_z, starRingEnd_apply, star_one, mul_one, mul_one,
    inv_mul_eq_div]

/-- **Conformal rigidity of Monge patches**: if two graph surfaces `(u, v, f(u, v))` and
`(u, v, g(u, v))` are locally conformally related at $p$ with dilation factor $\delta$, then
$\delta(p)^2 = 1$. -/
theorem mongePatch_conformal_dilation_sq_eq_one {f g : ℝ² → ℝ} {δ : ℝ² → ℝ} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hconf : IsLocalConformalAt (mongePatch f) (mongePatch g) δ p) :
    (δ p) ^ 2 = 1 := by
  have hEFG := (isLocalConformalAt_iff_EFG (mongePatch f) (mongePatch g) δ p).mp hconf
  have hfI := firstFundForm_mongePatch hf
  have hgI := firstFundForm_mongePatch hg
  set a := partialDeriv 0 f p
  set b := partialDeriv 1 f p
  set c := partialDeriv 0 g p
  set d := partialDeriv 1 g p
  set lam := (δ p) ^ 2
  have hE : 1 + c ^ 2 = lam * (1 + a ^ 2) := by
    rw [← hgI.1, ← hfI.1]
    exact hEFG.2.1
  have hF : c * d = lam * (a * b) := by
    rw [← hgI.2.1, ← hfI.2.1]
    exact hEFG.2.2.1
  have hG : 1 + d ^ 2 = lam * (1 + b ^ 2) := by
    rw [← hgI.2.2.1, ← hfI.2.2.1]
    exact hEFG.2.2.2
  have hsum : 2 + (c ^ 2 + d ^ 2) = lam * (2 + (a ^ 2 + b ^ 2)) := by linarith
  have hdet : 1 + (c ^ 2 + d ^ 2) = lam ^ 2 * (1 + (a ^ 2 + b ^ 2)) := by
    have h1 : (1 + c ^ 2) * (1 + d ^ 2) - (c * d) ^ 2 = 1 + (c ^ 2 + d ^ 2) := by ring
    have h2 : (1 + a ^ 2) * (1 + b ^ 2) - (a * b) ^ 2 = 1 + (a ^ 2 + b ^ 2) := by ring
    rw [← h1, hE, hG, hF]
    calc
      lam * (1 + a ^ 2) * (lam * (1 + b ^ 2)) - (lam * (a * b)) ^ 2
        = lam ^ 2 * ((1 + a ^ 2) * (1 + b ^ 2) - (a * b) ^ 2) := by ring
      _ = lam ^ 2 * (1 + (a ^ 2 + b ^ 2)) := by rw [h2]
  have hfac : (lam - 1) * (lam * (1 + (a ^ 2 + b ^ 2)) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- **Conformal normal-component difference in terms of normal curvatures**:
$\langle \tilde{\sigma}(s), \tilde{\mathbf{N}} \rangle - \delta^2 \langle \sigma(s), \mathbf{N}
\rangle = (\mu / \kappa)\, \delta^2 (\tilde{\kappa}_n - \kappa_n)$. -/
theorem normal_component_conformal_diff_eq_normalCurvature
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hconf : IsLocalConformalAt Φ Ψ δ (γ s))
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s)) -
        (δ (γ s)) ^ 2 * inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)) =
      (μ / frenetCurvature (surfaceCurve Φ γ) s) * (δ (γ s)) ^ 2 *
        (normalCurvature Ψ γ s - normalCurvature Φ γ s) := by
  rw [inner_osculating_image_unitNormal_eq_normalCurvature (hΦ.differentiableAt (by norm_num)) hΨ hγ
      hconf hunit.self_of_nhds h_transfer,
    inner_osculating_unitNormal_eq_normalCurvature hΦ hγ hunit hosc]
  ring

/-- Sufficient conditions for weight-$2$ conformal invariance of the normal component of an
osculating curve: tangent-aligned position ($\mu = 0$), joint asymptoticity, or equality of normal
curvatures $\tilde{\kappa}_n = \kappa_n$. -/
theorem normal_component_conformallyInvariant_of
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hconf : IsLocalConformalAt Φ Ψ δ (γ s))
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s)
    (hcond : μ = 0 ∨ (IsAsymptoticAt Φ γ s ∧ IsAsymptoticAt Ψ γ s) ∨
      normalCurvature Ψ γ s = normalCurvature Φ γ s) :
    IsConformallyInvariant
      (inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)))
      (inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s))) (δ (γ s)) := by
  rw [isConformallyInvariant_iff, ← sub_eq_zero,
    normal_component_conformal_diff_eq_normalCurvature hΦ hΨ hγ hunit hosc hconf h_transfer]
  rcases hcond with hμ | ⟨haΦ, haΨ⟩ | hkn
  · simp [hμ]
  · rw [isAsymptoticAt_iff] at haΦ haΨ
    simp [haΦ, haΨ]
  · simp [hkn]

/-- Necessary and sufficient characterization of conformal invariance of the normal component at a
point of nonzero Frenet curvature. -/
theorem normal_component_conformallyInvariant_iff
    {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hconf : IsLocalConformalAt Φ Ψ δ (γ s))
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s)
    (hκ : frenetCurvature (surfaceCurve Φ γ) s ≠ 0) :
    IsConformallyInvariant
        (inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)))
        (inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s))) (δ (γ s)) ↔
      μ = 0 ∨ normalCurvature Ψ γ s = normalCurvature Φ γ s := by
  rw [isConformallyInvariant_iff, ← sub_eq_zero,
    normal_component_conformal_diff_eq_normalCurvature hΦ hΨ hγ hunit hosc hconf h_transfer]
  have hδ2 : (δ (γ s)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 ((isLocalConformalAt_def Φ Ψ δ (γ s)).mp hconf).1
  simp [mul_eq_zero, div_eq_zero_iff, hκ, hδ2, sub_eq_zero]

/-- Sufficient conditions for homothetic invariance of the normal component of an osculating curve
with constant factor $c \notin \{0, 1\}$. -/
theorem normal_component_homotheticallyInvariant_of
    {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ c : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hconf : IsLocalConformalAt Φ Ψ (fun _ ↦ c) (γ s)) (hc1 : c ≠ 1)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s)
    (hcond : μ = 0 ∨ (IsAsymptoticAt Φ γ s ∧ IsAsymptoticAt Ψ γ s) ∨
      normalCurvature Ψ γ s = normalCurvature Φ γ s) :
    IsHomotheticallyInvariant
      (inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)))
      (inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s))) c := by
  have hinv := normal_component_conformallyInvariant_of hΦ hΨ hγ hunit hosc hconf h_transfer hcond
  rw [isHomotheticallyInvariant_iff]
  exact ⟨((isLocalConformalAt_def Φ Ψ (fun _ ↦ c) (γ s)).mp hconf).1, hc1,
    (isConformallyInvariant_iff _ _ _).mp hinv⟩

/-- Sufficient conditions for isometric invariance of the normal component of an osculating curve.
-/
theorem normal_component_isometric_invariant_of
    {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (hiso : IsLocalIsometryAt Φ Ψ (γ s))
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s)
    (hcond : μ = 0 ∨ (IsAsymptoticAt Φ γ s ∧ IsAsymptoticAt Ψ γ s) ∨
      normalCurvature Ψ γ s = normalCurvature Φ γ s) :
    inner ℝ (surfaceCurve Ψ γ s) (unitNormal Ψ (γ s)) =
      inner ℝ (surfaceCurve Φ γ s) (unitNormal Φ (γ s)) := by
  have hconf : IsLocalConformalAt Φ Ψ (fun _ ↦ 1) (γ s) :=
    (isLocalConformalAt_one_iff_isLocalIsometryAt Φ Ψ (γ s)).mpr hiso
  have hinv := normal_component_conformallyInvariant_of hΦ hΨ hγ hunit hosc hconf h_transfer hcond
  simpa using (isConformallyInvariant_iff _ _ _).mp hinv

end NormalComponent

/-! ### Non-homothetic conformal witness via spherical inversion -/

section NonHomotheticWitness

private def flatPlaneCLM : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

private lemma flatPlaneParam_eq_clm (p : ℝ²) : flatPlaneParam p = flatPlaneCLM p := by
  ext k
  fin_cases k <;> simp [flatPlaneParam_def, flatPlaneCLM, EuclideanSpace.single]

private lemma inner_flatPlaneCLM (p q : ℝ²) :
    inner ℝ (flatPlaneCLM p) (flatPlaneCLM q) = inner ℝ p q := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two, ← flatPlaneParam_eq_clm, flatPlaneParam_def]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Planar spherical-inversion surface patch $\Psi(p) = \|p\|^{-2} (p_0, p_1, 0)$ in $\mathbb{R}^3$.
-/
def planeInversionParam (p : ℝ²) : ℝ³ :=
  (‖p‖ ^ 2)⁻¹ • flatPlaneParam p

/-- Definitional unfolding of `planeInversionParam`. -/
theorem planeInversionParam_def (p : ℝ²) :
    planeInversionParam p = (‖p‖ ^ 2)⁻¹ • flatPlaneParam p := by rfl

/-- Conformal dilation factor $\delta(p) = \|p\|^{-2}$ of planar spherical inversion. -/
def planeInversionDilation (p : ℝ²) : ℝ :=
  (‖p‖ ^ 2)⁻¹

/-- Definitional unfolding of `planeInversionDilation`. -/
theorem planeInversionDilation_def (p : ℝ²) :
    planeInversionDilation p = (‖p‖ ^ 2)⁻¹ := by rfl

/-- Rank-one operator $w \mapsto w_i e_j$ on $\mathbb{R}^3$. -/
def rankOne3 (i j : Fin 3) : ℝ³ →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).smulRight
    (EuclideanSpace.single j (1 : ℝ))

private lemma rankOne3_apply (i j : Fin 3) (w : ℝ³) :
    rankOne3 i j w = w i • EuclideanSpace.single j (1 : ℝ) := rfl

/-- Householder reflection $Q(p)(w) = w - 2 \|p\|^{-2} \langle \Phi(p), w \rangle \Phi(p)$ serving
as the orthogonal factor in the differential of `planeInversionParam`. -/
def planeInversionOrthOp (p : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  ContinuousLinearMap.id ℝ ℝ³ -
    (2 * (‖p‖ ^ 2)⁻¹) •
      ((p 0 ^ 2) • rankOne3 0 0 + (p 0 * p 1) • (rankOne3 0 1 + rankOne3 1 0) +
        (p 1 ^ 2) • rankOne3 1 1)

/-- Definitional unfolding of `planeInversionOrthOp`. -/
theorem planeInversionOrthOp_def (p : ℝ²) :
    planeInversionOrthOp p =
      ContinuousLinearMap.id ℝ ℝ³ -
        (2 * (‖p‖ ^ 2)⁻¹) •
          ((p 0 ^ 2) • rankOne3 0 0 + (p 0 * p 1) • (rankOne3 0 1 + rankOne3 1 0) +
            (p 1 ^ 2) • rankOne3 1 1) := by rfl

private lemma planeInversionOrthOp_apply (p : ℝ²) (w : ℝ³) :
    planeInversionOrthOp p w =
      w - (2 * (‖p‖ ^ 2)⁻¹ * inner ℝ (flatPlaneParam p) w) • flatPlaneParam p := by
  ext k
  fin_cases k <;>
    simp [planeInversionOrthOp_def, rankOne3_apply, flatPlaneParam_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      EuclideanSpace.single] <;>
    ring

/-- Unit-speed circle parameter curve $\gamma(s) = (\cos s, \sin s)$ in $\mathbb{R}^2$. -/
def unitCircleParam (s : ℝ) : ℝ² :=
  toLp 2 ![Real.cos s, Real.sin s]

/-- Definitional unfolding of `unitCircleParam`. -/
theorem unitCircleParam_def (s : ℝ) :
    unitCircleParam s = toLp 2 ![Real.cos s, Real.sin s] := by rfl

private lemma hasFDerivAt_planeInversionDilation {p : ℝ²} (hp : p ≠ 0) :
    HasFDerivAt planeInversionDilation
      (-(2 * (‖p‖ ^ 2)⁻¹ ^ 2) • innerSL ℝ p) p := by
  have hnorm_sq : HasFDerivAt (fun q : ℝ² ↦ ‖q‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p := by
    have h := (hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)
    rw [show (fun t : ℝ² ↦ inner ℝ (id t) (id t)) = fun q ↦ ‖q‖ ^ 2 by
      funext q; exact real_inner_self_eq_norm_sq q] at h
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change inner ℝ p v + inner ℝ v p = (2 : ℝ) * inner ℝ p v
    rw [real_inner_comm v p]
    ring
  have hne : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt p hnorm_sq
  have hfun : planeInversionDilation = (fun y : ℝ ↦ y⁻¹) ∘ (fun q : ℝ² ↦ ‖q‖ ^ 2) := by
    funext q; exact planeInversionDilation_def q
  rw [hfun]
  refine hinv.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (-((‖p‖ ^ 2) ^ 2)⁻¹) * ((2 : ℝ) * inner ℝ p v) =
    (-(2 * (‖p‖ ^ 2)⁻¹ ^ 2)) * inner ℝ p v
  rw [← inv_pow]
  ring

private lemma hasFDerivAt_planeInversionParam {p : ℝ²} (hp : p ≠ 0) :
    HasFDerivAt planeInversionParam
      ((planeInversionDilation p • planeInversionOrthOp p).comp flatPlaneCLM) p := by
  have hfun : planeInversionParam = fun q ↦ planeInversionDilation q • flatPlaneCLM q := by
    funext q
    rw [planeInversionParam_def, planeInversionDilation_def, flatPlaneParam_eq_clm]
  rw [hfun]
  have hsmul := (hasFDerivAt_planeInversionDilation hp).smul (flatPlaneCLM.hasFDerivAt (x := p))
  refine hsmul.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change planeInversionDilation p • flatPlaneCLM v +
      ((-(2 * (‖p‖ ^ 2)⁻¹ ^ 2)) * inner ℝ p v) • flatPlaneCLM p =
    planeInversionDilation p • planeInversionOrthOp p (flatPlaneCLM v)
  rw [planeInversionOrthOp_apply, planeInversionDilation_def, flatPlaneParam_eq_clm,
    inner_flatPlaneCLM, smul_sub, smul_smul, sub_eq_add_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  ring

private lemma planeInversionOrthOp_isometry {p : ℝ²} (hp : p ≠ 0) (w₁ w₂ : ℝ³) :
    inner ℝ (planeInversionOrthOp p w₁) (planeInversionOrthOp p w₂) = inner ℝ w₁ w₂ := by
  have hnorm : inner ℝ (flatPlaneParam p) (flatPlaneParam p) = ‖p‖ ^ 2 := by
    rw [flatPlaneParam_eq_clm, inner_flatPlaneCLM, real_inner_self_eq_norm_sq]
  have hne : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hcomm : inner ℝ w₁ (flatPlaneParam p) = inner ℝ (flatPlaneParam p) w₁ :=
    real_inner_comm (flatPlaneParam p) w₁
  rw [planeInversionOrthOp_apply, planeInversionOrthOp_apply, inner_sub_left,
    inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hnorm, hcomm]
  have hr : ‖p‖ ^ 2 * ‖p‖⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_pow]
  linear_combination
    (4 * ‖p‖⁻¹ ^ 2 * inner ℝ (flatPlaneParam p) w₁ * inner ℝ (flatPlaneParam p) w₂) * hr

private lemma isLocalConformalAt_planeInversion {p : ℝ²} (hp : p ≠ 0) :
    IsLocalConformalAt flatPlaneParam planeInversionParam planeInversionDilation p := by
  rw [isLocalConformalAt_def]
  have hne : planeInversionDilation p ≠ 0 := by
    rw [planeInversionDilation_def]
    exact inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  refine ⟨hne, fun x₁ x₂ ↦ ?_⟩
  have hΦf : fderiv ℝ flatPlaneParam p = flatPlaneCLM := by
    have hfun : flatPlaneParam = fun q ↦ flatPlaneCLM q := funext flatPlaneParam_eq_clm
    rw [hfun]
    exact flatPlaneCLM.hasFDerivAt.fderiv
  rw [(hasFDerivAt_planeInversionParam hp).fderiv, hΦf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
    planeInversionOrthOp_isometry hp]
  ring

private lemma hasFDerivAt_planeInversionOrthOp {p : ℝ²} (hp : p ≠ 0) :
    HasFDerivAt planeInversionOrthOp
      (-((2 * (‖p‖ ^ 2)⁻¹) •
            (((p 0 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
                  p 0 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
                (rankOne3 0 0)) +
              ((p 0 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 +
                  p 1 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
                (rankOne3 0 1 + rankOne3 1 0)) +
              ((p 1 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 +
                  p 1 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
                (rankOne3 1 1))) +
          ((-(4 * (‖p‖ ^ 2)⁻¹ ^ 2) • innerSL ℝ p).smulRight
            ((p 0 ^ 2) • rankOne3 0 0 + (p 0 * p 1) • (rankOne3 0 1 + rankOne3 1 0) +
              (p 1 ^ 2) • rankOne3 1 1)))) p := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h00 := ((P0.hasFDerivAt (x := p)).mul (P0.hasFDerivAt (x := p))).smul_const (rankOne3 0 0)
  have h01 := ((P0.hasFDerivAt (x := p)).mul (P1.hasFDerivAt (x := p))).smul_const
    (rankOne3 0 1 + rankOne3 1 0)
  have h11 := ((P1.hasFDerivAt (x := p)).mul (P1.hasFDerivAt (x := p))).smul_const (rankOne3 1 1)
  have hM := (h00.add h01).add h11
  have hc : HasFDerivAt (fun q : ℝ² ↦ 2 * planeInversionDilation q)
      (-(4 * (‖p‖ ^ 2)⁻¹ ^ 2) • innerSL ℝ p) p := by
    have h2 := (hasFDerivAt_planeInversionDilation hp).const_mul (2 : ℝ)
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (2 : ℝ) * ((-(2 * (‖p‖ ^ 2)⁻¹ ^ 2)) * inner ℝ p v) =
      (-(4 * (‖p‖ ^ 2)⁻¹ ^ 2)) * inner ℝ p v
    ring
  have hprod := hc.smul hM
  have hsub := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ ℝ³) p).sub hprod
  have hfun : planeInversionOrthOp =
      (fun _ : ℝ² ↦ ContinuousLinearMap.id ℝ ℝ³) -
        ((fun q : ℝ² ↦ 2 * planeInversionDilation q) •
          fun q : ℝ² ↦
            (P0 q * P0 q) • rankOne3 0 0 +
              (P0 q * P1 q) • (rankOne3 0 1 + rankOne3 1 0) +
              (P1 q * P1 q) • rankOne3 1 1) := by
    funext q
    simp [planeInversionOrthOp_def, planeInversionDilation_def, P0, P1, sq]
  rw [hfun]
  refine hsub.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [zero_sub, neg_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.add_apply,
    Pi.mul_apply, ContinuousLinearMap.smulRight_apply, planeInversionDilation_def, P0, P1,
    PiLp.proj_apply, sq]

private lemma norm_unitCircleParam (s : ℝ) : ‖unitCircleParam s‖ = 1 := by
  have hsq : ‖unitCircleParam s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      unitCircleParam_def]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc := Real.cos_sq_add_sin_sq s
    nlinarith
  nlinarith [norm_nonneg (unitCircleParam s)]

private lemma hasDerivAt_unitCircleParam (s : ℝ) :
    HasDerivAt unitCircleParam (toLp 2 ![-Real.sin s, Real.cos s]) s := by
  have hfun : unitCircleParam = fun t ↦
      Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext t
    ext k
    fin_cases k <;> simp [unitCircleParam_def, EuclideanSpace.single]
  rw [hfun]
  have h := ((Real.hasDerivAt_cos s).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((Real.hasDerivAt_sin s).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  convert h using 1
  ext k
  fin_cases k <;> simp [EuclideanSpace.single]

/-- **Intended-domain non-homothetic conformal witness**: under planar spherical inversion
$\Psi(p) = \|p\|^{-2} \Phi(p)$ of the flat plane along the unit circle
$\gamma(s) = (\cos s, \sin s)$ at $s = 0$, the conformal map is genuinely non-homothetic
($\partial_u \delta(1, 0) = -2 \neq 0$), satisfies the conformal transfer condition with
$\xi = 0, \mu = -1$, and produces an osculating image curve. -/
theorem theorem_3_1_nonhomothetic_witness :
    IsLocalConformalAt flatPlaneParam planeInversionParam planeInversionDilation
        (unitCircleParam 0) ∧
      partialDeriv 0 planeInversionDilation (unitCircleParam 0) = -2 ∧
      IsOsculatingCurveAt (surfaceCurve planeInversionParam unitCircleParam) 0 := by
  set p0 : ℝ² := unitCircleParam 0
  have hp0_norm : ‖p0‖ = 1 := norm_unitCircleParam 0
  have hp0_ne : p0 ≠ 0 := by
    intro h0
    simp [h0] at hp0_norm
  have hconf : IsLocalConformalAt flatPlaneParam planeInversionParam planeInversionDilation p0 :=
    isLocalConformalAt_planeInversion hp0_ne
  have hδ_deriv := hasFDerivAt_planeInversionDilation hp0_ne
  have hδ0 : partialDeriv 0 planeInversionDilation p0 = -2 := by
    rw [partialDeriv_eq_fderiv, hδ_deriv.fderiv, hp0_norm]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, p0, unitCircleParam_def]
  have hδ1 : partialDeriv 1 planeInversionDilation p0 = 0 := by
    rw [partialDeriv_eq_fderiv, hδ_deriv.fderiv, hp0_norm]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, p0, unitCircleParam_def]
  have hΦ : ContDiffAt ℝ 2 flatPlaneParam p0 := by
    have hfun : flatPlaneParam = fun q ↦ flatPlaneCLM q := funext flatPlaneParam_eq_clm
    rw [hfun]
    exact flatPlaneCLM.contDiff.contDiffAt
  have hΨ : ContDiffAt ℝ 2 planeInversionParam p0 := by
    have hfun : planeInversionParam = fun q ↦ (inner ℝ q q)⁻¹ • flatPlaneCLM q := by
      funext q
      rw [planeInversionParam_def, real_inner_self_eq_norm_sq, flatPlaneParam_eq_clm]
    rw [hfun]
    have hsq : ContDiffAt ℝ 2 (fun q : ℝ² ↦ inner ℝ q q) p0 :=
      (contDiff_id.contDiffAt).inner ℝ (contDiff_id.contDiffAt)
    have hne : inner ℝ p0 p0 ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, hp0_norm]
      norm_num
    exact (hsq.inv hne).smul flatPlaneCLM.contDiff.contDiffAt
  have hγ : ContDiffAt ℝ 2 unitCircleParam 0 := by
    have hfun : unitCircleParam = fun t ↦
        Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext t; ext k; fin_cases k <;> simp [unitCircleParam_def, EuclideanSpace.single]
    rw [hfun]
    exact ((Real.contDiff_cos.contDiffAt).smul contDiffAt_const).add
      ((Real.contDiff_sin.contDiffAt).smul contDiffAt_const)
  have hσ_deriv (t : ℝ) : deriv (surfaceCurve flatPlaneParam unitCircleParam) t =
      toLp 2 ![-Real.sin t, Real.cos t, 0] := by
    have hfun : surfaceCurve flatPlaneParam unitCircleParam =
        ⇑flatPlaneCLM ∘ unitCircleParam := by
      rw [surfaceCurve_def]
      funext u
      exact flatPlaneParam_eq_clm (unitCircleParam u)
    rw [hfun]
    have hd := (flatPlaneCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_unitCircleParam t)).deriv
    rw [hd]
    ext k
    fin_cases k <;> simp [flatPlaneCLM, EuclideanSpace.single]
  have hunit : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv (surfaceCurve flatPlaneParam unitCircleParam) t‖ = 1 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hsq : ‖deriv (surfaceCurve flatPlaneParam unitCircleParam) t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hσ_deriv t, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      simp [dotProduct, Fin.sum_univ_three]
      have hc := Real.cos_sq_add_sin_sq t
      nlinarith
    nlinarith [norm_nonneg (deriv (surfaceCurve flatPlaneParam unitCircleParam) t)]
  have hσ_dd0 : deriv (deriv (surfaceCurve flatPlaneParam unitCircleParam)) 0 =
      toLp 2 ![-1, 0, 0] := by
    have hfun : deriv (surfaceCurve flatPlaneParam unitCircleParam) =
        fun t ↦ (-Real.sin t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          Real.cos t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      funext t
      rw [hσ_deriv t]
      ext k
      fin_cases k <;> simp [EuclideanSpace.single]
    rw [hfun]
    have hd := (((Real.hasDerivAt_sin 0).neg).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      ((Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
    have hd0 : deriv (fun t ↦ (-Real.sin t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 =
        (-Real.cos 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (-Real.sin 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := hd.deriv
    rw [hd0]
    ext k
    fin_cases k <;> simp [EuclideanSpace.single]
  have hσ2 : ContDiffAt ℝ 2 (surfaceCurve flatPlaneParam unitCircleParam) 0 :=
    contDiffAt_surfaceCurve hΦ hγ
  have hκ : frenetCurvature (surfaceCurve flatPlaneParam unitCircleParam) 0 = 1 := by
    rw [frenetCurvature_of_unitSpeed hσ2 hunit, hσ_dd0]
    have hsq : ‖toLp 2 (![-1, 0, 0] : Fin 3 → ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_three]
    nlinarith [norm_nonneg (toLp 2 (![-1, 0, 0] : Fin 3 → ℝ))]
  have hosc : surfaceCurve flatPlaneParam unitCircleParam 0 =
      (0 : ℝ) • curveTangent (surfaceCurve flatPlaneParam unitCircleParam) 0 +
        (-1 : ℝ) • principalNormal (surfaceCurve flatPlaneParam unitCircleParam) 0 := by
    rw [zero_smul, zero_add, principalNormal_def, curveNormalAccel_of_unitSpeed hσ2 hunit,
      ← frenetCurvature_of_unitSpeed hσ2 hunit, hκ, inv_one, one_smul, hσ_dd0]
    ext k
    fin_cases k <;> simp [surfaceCurve_apply, flatPlaneParam_def, unitCircleParam_def]
  have hfact : ∀ᶠ q in 𝓝 p0, ∀ i : Fin 2,
      paramTangent planeInversionParam q i =
        planeInversionDilation q • planeInversionOrthOp q (paramTangent flatPlaneParam q i) := by
    have hopen : ∀ᶠ q in 𝓝 p0, q ≠ 0 := isOpen_ne.mem_nhds hp0_ne
    refine hopen.mono fun q hq i ↦ ?_
    have hΦf : fderiv ℝ flatPlaneParam q = flatPlaneCLM := by
      have hfun : flatPlaneParam = fun r ↦ flatPlaneCLM r := funext flatPlaneParam_eq_clm
      rw [hfun]
      exact flatPlaneCLM.hasFDerivAt.fderiv
    rw [paramTangent_def, paramTangent_def, (hasFDerivAt_planeInversionParam hq).fderiv, hΦf,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply]
  have hQ_deriv := hasFDerivAt_planeInversionOrthOp hp0_ne
  have hγ'0 : deriv unitCircleParam 0 = toLp 2 ![0, 1] := by
    simpa using (hasDerivAt_unitCircleParam 0).deriv
  have hΦ_t1 : paramTangent flatPlaneParam p0 1 = EuclideanSpace.single (1 : Fin 3) 1 := by
    have hfun : flatPlaneParam = fun r ↦ flatPlaneCLM r := funext flatPlaneParam_eq_clm
    rw [paramTangent_def, hfun, flatPlaneCLM.hasFDerivAt.fderiv]
    ext k
    fin_cases k <;> simp [flatPlaneCLM, EuclideanSpace.single]
  have hcond : surfaceCurve planeInversionParam unitCircleParam 0 -
        planeInversionDilation p0 •
          planeInversionOrthOp p0 (surfaceCurve flatPlaneParam unitCircleParam 0) =
      ((-1 : ℝ) / frenetCurvature (surfaceCurve flatPlaneParam unitCircleParam) 0) •
        (deriv unitCircleParam 0 0 ^ 2 •
            (partialDeriv 0 planeInversionDilation p0 •
                planeInversionOrthOp p0 (paramTangent flatPlaneParam p0 0) +
              planeInversionDilation p0 •
                partialOp planeInversionOrthOp 0 p0 (paramTangent flatPlaneParam p0 0)) +
          (2 * deriv unitCircleParam 0 0 * deriv unitCircleParam 0 1) •
            (partialDeriv 0 planeInversionDilation p0 •
                planeInversionOrthOp p0 (paramTangent flatPlaneParam p0 1) +
              planeInversionDilation p0 •
                partialOp planeInversionOrthOp 0 p0 (paramTangent flatPlaneParam p0 1)) +
          deriv unitCircleParam 0 1 ^ 2 •
            (partialDeriv 1 planeInversionDilation p0 •
                planeInversionOrthOp p0 (paramTangent flatPlaneParam p0 1) +
              planeInversionDilation p0 •
                partialOp planeInversionOrthOp 1 p0 (paramTangent flatPlaneParam p0 1))) := by
    have hγ0_0 : deriv unitCircleParam 0 0 = 0 := by simp [hγ'0]
    have hγ0_1 : deriv unitCircleParam 0 1 = 1 := by simp [hγ'0]
    have hδp0 : planeInversionDilation p0 = 1 := by
      rw [planeInversionDilation_def, hp0_norm]
      norm_num
    have hQ1 : partialOp planeInversionOrthOp 1 p0 (paramTangent flatPlaneParam p0 1) =
        toLp 2 ![-2, 0, 0] := by
      rw [partialOp_def, hQ_deriv.fderiv, hΦ_t1, hp0_norm]
      ext k
      fin_cases k <;>
        simp [p0, unitCircleParam_def, rankOne3_apply, innerSL_apply_apply,
          EuclideanSpace.inner_single_right, EuclideanSpace.single]
    rw [hκ, hγ0_0, hγ0_1, hδ1, hδp0, hQ1]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_smul, one_pow, one_smul,
      zero_add, div_one]
    rw [planeInversionOrthOp_apply, hp0_norm]
    have hfp0_norm : ‖flatPlaneParam p0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, flatPlaneParam_eq_clm, inner_flatPlaneCLM,
        real_inner_self_eq_norm_sq, hp0_norm]
      norm_num
    rw [surfaceCurve_apply, surfaceCurve_apply, planeInversionParam_def, hp0_norm,
      real_inner_self_eq_norm_sq, hfp0_norm]
    ext k
    fin_cases k <;> simp [flatPlaneParam_def, p0, unitCircleParam_def]
  have hosc_img : IsOsculatingCurveAt (surfaceCurve planeInversionParam unitCircleParam) 0 :=
    isOsculatingCurveAt_conformal_image hΦ hΨ hδ_deriv.differentiableAt hQ_deriv.differentiableAt
      hγ hunit hosc hfact hcond
  exact ⟨hconf, hδ0, hosc_img⟩

end NonHomotheticWitness

end

end Papers.arxiv_1907_03597
