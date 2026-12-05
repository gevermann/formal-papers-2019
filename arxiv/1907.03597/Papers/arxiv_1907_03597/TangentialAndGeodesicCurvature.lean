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

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Tangential Component of Osculating Curves and Geodesic Curvature under Conformal Maps

Binormal cross-product expansion of a surface curve, conformal transformation law for the
tangential component of an osculating curve (Theorem 3.8 and Corollaries 3.9–3.10), explicit
Christoffel and first-fundamental-form formulas for geodesic curvature, and conformal, homothetic,
and isometric transformation laws for geodesic curvature (Theorem 3.11 and Corollaries 3.12–3.13)
under standard Lean axioms.

## Main declarations

- `crossProduct_deriv_surfaceCurve`: expansion of $\sigma'(s) \times \sigma''(s)$ in terms of
  $\Phi_u \times \Phi_v$ and the six cross products $\Phi_i \times \Phi_{jk}$.
- `tangentialConformalShift`, `tangentialConformalShift_def`, `tangentialConformalShift_const`:
  conformal tangential shift $h(E, F, G, \delta)$ and its vanishing under locally
  constant dilation.
- `inner_osculating_paramTangent_zero`, `inner_osculating_paramTangent_one`,
  `inner_osculating_image_paramTangent_zero`, `inner_osculating_image_paramTangent_one`:
  coordinate tangent inner products of an osculating curve and its conformal image.
- `tangential_component_conformal`, `tangential_component_const_conformal`,
  `tangential_component_homotheticallyInvariant`, `tangential_component_isometric_invariant`:
  Theorem 3.8, Corollary 3.9, and Corollary 3.10.
- `inner_deriv_deriv_normalCross_deriv_eq_christoffel`, `geodesicCurvature_eq_christoffel`,
  `areaElement_mul_geodesicCurvature_eq_EFG`: Christoffel and `(E, F, G)` formulas for geodesic
  curvature (`\label{w23}` and repaired `\label{21k}`).
- `geodesicCurvatureConformalShift`, `geodesicCurvatureConformalShift_def`,
  `geodesicCurvatureConformalShift_const`: conformal geodesic curvature shift $f(E, F, G, \delta)$
  and its vanishing under locally constant dilation.
- `darboux_geodesic_product_conformal`, `geodesicCurvature_conformal`,
  `darboux_geodesic_product_const_conformal`, `darboux_geodesic_product_homotheticallyInvariant`,
  `geodesicCurvature_const_conformal`, `geodesicCurvature_isometric_invariant`: Theorem 3.11
  (repaired `\label{q23}` for both the Darboux inner product and the unit-speed geodesic curvature),
  Corollary 3.12, and Corollary 3.13.

## Source correspondence

Corresponds to the binormal expansion (`main.tex:148-150`) and Section 3 results
(`main.tex:292-436`) of `arXiv:1907.03597v1`:
- Binormal cross-product expansion (`main.tex:148-150`): `crossProduct_deriv_surfaceCurve`.
- Theorem 3.8 (`\label{de2}`, `main.tex:292-350`): `tangentialConformalShift`,
  `inner_osculating_paramTangent_zero`, `inner_osculating_paramTangent_one`,
  `inner_osculating_image_paramTangent_zero`, `inner_osculating_image_paramTangent_one`,
  `tangential_component_conformal`.
- Corollary 3.9 (`main.tex:351-356`): `tangential_component_const_conformal`,
  `tangential_component_homotheticallyInvariant`.
- Corollary 3.10 (`main.tex:357-359`): `tangential_component_isometric_invariant`.
- Theorem 3.11 (`\label{21k}`, `main.tex:360-427`):
  `inner_deriv_deriv_normalCross_deriv_eq_christoffel`, `geodesicCurvature_eq_christoffel`,
  `areaElement_mul_geodesicCurvature_eq_EFG`, `geodesicCurvatureConformalShift`,
  `darboux_geodesic_product_conformal`, `geodesicCurvature_conformal`.
- Corollary 3.12 (`main.tex:428-433`): `darboux_geodesic_product_const_conformal`,
  `darboux_geodesic_product_homotheticallyInvariant`,
  `geodesicCurvature_const_conformal`.
- Corollary 3.13 (`main.tex:434-436`): `geodesicCurvature_isometric_invariant`.

## Formalization Notes

See `README.md#formalization-notes` for two discrepancies in the proof of Theorem 3.11:
1. In `main.tex:377, 384-387`, omitting the area-element divisor
   $W = \sqrt{EG - F^2}$ from $\mathbf{N} = (\Phi_u \times \Phi_v) / W$ yields $W \kappa_g$ rather
   than $\kappa_g$; the repaired identity is `areaElement_mul_geodesicCurvature_eq_EFG`.
2. In `main.tex:363, 424`, the conformal image $\tilde{\sigma} = \Psi \circ \gamma$
   of a unit-speed curve $\sigma = \Phi \circ \gamma$ has speed $\|\tilde{\sigma}'\| = |\delta|$
   rather than $1$, so $\delta^2(\kappa_g + f(E, F, G, \delta))$ equals the Darboux inner product
   $\langle \tilde{\sigma}'', \tilde{\mathbf{N}} \times \tilde{\sigma}' \rangle$
   (`darboux_geodesic_product_conformal`), whereas the true arc-length geodesic curvature is
   $\tilde{\kappa}_g = |\delta|^{-1}(\kappa_g + f(E, F, G, \delta))$
   (`geodesicCurvature_conformal`).
-/

public section

namespace Papers.arxiv_1907_03597

open PaperLib.Curvilinear InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Binormal cross-product expansion of a surface curve (`main.tex:148-150`) -/

section BinormalCrossProduct

/-- Full expansion of the velocity-acceleration cross product $\sigma'(s) \times \sigma''(s)$
for a $C^2$ surface curve $\sigma = \Phi \circ \gamma$ (`main.tex:148-150`). -/
theorem crossProduct_deriv_surfaceCurve {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) :
    toLp 2 (ofLp (deriv (surfaceCurve Φ γ) s) ⨯₃
        ofLp (deriv (deriv (surfaceCurve Φ γ)) s)) =
      (deriv γ s 0 * deriv (deriv γ) s 1 - deriv (deriv γ) s 0 * deriv γ s 1) •
        normalCross Φ (γ s) +
      (deriv γ s 0 ^ 3) •
        toLp 2 (ofLp (paramTangent Φ (γ s) 0) ⨯₃ ofLp (paramSecondDeriv Φ (γ s) 0 0)) +
      (2 * deriv γ s 0 ^ 2 * deriv γ s 1) •
        toLp 2 (ofLp (paramTangent Φ (γ s) 0) ⨯₃ ofLp (paramSecondDeriv Φ (γ s) 0 1)) +
      (deriv γ s 0 * deriv γ s 1 ^ 2) •
        toLp 2 (ofLp (paramTangent Φ (γ s) 0) ⨯₃ ofLp (paramSecondDeriv Φ (γ s) 1 1)) +
      (deriv γ s 0 ^ 2 * deriv γ s 1) •
        toLp 2 (ofLp (paramTangent Φ (γ s) 1) ⨯₃ ofLp (paramSecondDeriv Φ (γ s) 0 0)) +
      (2 * deriv γ s 0 * deriv γ s 1 ^ 2) •
        toLp 2 (ofLp (paramTangent Φ (γ s) 1) ⨯₃ ofLp (paramSecondDeriv Φ (γ s) 0 1)) +
      (deriv γ s 1 ^ 3) •
        toLp 2 (ofLp (paramTangent Φ (γ s) 1) ⨯₃ ofLp (paramSecondDeriv Φ (γ s) 1 1)) := by
  rw [deriv_surfaceCurve (hΦ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num)),
    deriv_deriv_surfaceCurve hΦ hγ, normalCross_def]
  apply (WithLp.ofLp_injective (p := 2))
  simp only [ofLp_add, ofLp_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [cross_self, cross_self, smul_zero, smul_zero, add_zero, zero_add]
  rw [← cross_anticomm (ofLp (paramTangent Φ (γ s) 0)) (ofLp (paramTangent Φ (γ s) 1))]
  simp only [smul_neg, neg_smul, sub_eq_add_neg, add_smul, smul_add, smul_smul]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

end BinormalCrossProduct

/-! ### Tangential component under conformal maps (Theorem 3.8, Corollaries 3.9–3.10) -/

section TangentialComponent

/-- The conformal tangential shift $h(E, F, G, \delta)$ appearing in Theorem 3.8 (`\label{de1}`,
`main.tex:298-301`). -/
def tangentialConformalShift (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (a b s μ κ : ℝ) : ℝ :=
  (μ / (2 * κ)) *
    (a *
        (2 * deriv γ s 0 ^ 2 * δ (γ s) * partialDeriv 0 δ (γ s) * firstFundForm Φ (γ s) 0 0 +
          4 * deriv γ s 0 * deriv γ s 1 * δ (γ s) * partialDeriv 1 δ (γ s) *
            firstFundForm Φ (γ s) 0 0 +
          4 * deriv γ s 1 ^ 2 * δ (γ s) * partialDeriv 1 δ (γ s) * firstFundForm Φ (γ s) 0 1 -
          2 * deriv γ s 1 ^ 2 * δ (γ s) * partialDeriv 0 δ (γ s) * firstFundForm Φ (γ s) 1 1) +
      b *
        (4 * deriv γ s 0 ^ 2 * δ (γ s) * partialDeriv 0 δ (γ s) * firstFundForm Φ (γ s) 0 1 -
          2 * deriv γ s 0 ^ 2 * δ (γ s) * partialDeriv 1 δ (γ s) * firstFundForm Φ (γ s) 0 0 +
          4 * deriv γ s 1 * deriv γ s 0 * δ (γ s) * partialDeriv 0 δ (γ s) *
            firstFundForm Φ (γ s) 1 1 +
          2 * deriv γ s 1 ^ 2 * δ (γ s) * partialDeriv 1 δ (γ s) * firstFundForm Φ (γ s) 1 1))

/-- Definitional unfolding of `tangentialConformalShift`. -/
theorem tangentialConformalShift_def (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (a b s μ κ : ℝ) :
    tangentialConformalShift Φ δ γ a b s μ κ =
      (μ / (2 * κ)) *
        (a *
            (2 * deriv γ s 0 ^ 2 * δ (γ s) * partialDeriv 0 δ (γ s) * firstFundForm Φ (γ s) 0 0 +
              4 * deriv γ s 0 * deriv γ s 1 * δ (γ s) * partialDeriv 1 δ (γ s) *
                firstFundForm Φ (γ s) 0 0 +
              4 * deriv γ s 1 ^ 2 * δ (γ s) * partialDeriv 1 δ (γ s) *
                firstFundForm Φ (γ s) 0 1 -
              2 * deriv γ s 1 ^ 2 * δ (γ s) * partialDeriv 0 δ (γ s) *
                firstFundForm Φ (γ s) 1 1) +
          b *
            (4 * deriv γ s 0 ^ 2 * δ (γ s) * partialDeriv 0 δ (γ s) * firstFundForm Φ (γ s) 0 1 -
              2 * deriv γ s 0 ^ 2 * δ (γ s) * partialDeriv 1 δ (γ s) *
                firstFundForm Φ (γ s) 0 0 +
              4 * deriv γ s 1 * deriv γ s 0 * δ (γ s) * partialDeriv 0 δ (γ s) *
                firstFundForm Φ (γ s) 1 1 +
              2 * deriv γ s 1 ^ 2 * δ (γ s) * partialDeriv 1 δ (γ s) *
                firstFundForm Φ (γ s) 1 1)) := by rfl

/-- Vanishing of `tangentialConformalShift` when the dilation factor $\delta$ is locally
constant. -/
theorem tangentialConformalShift_const {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {c : ℝ}
    {a b s μ κ : ℝ} (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c) :
    tangentialConformalShift Φ δ γ a b s μ κ = 0 := by
  rw [tangentialConformalShift_def, partialDeriv_const_nhds hconst 0,
    partialDeriv_const_nhds hconst 1]
  ring

/-- Inner product of a unit-speed osculating curve $\sigma(s)$ with the first coordinate tangent
$\Phi_u(\gamma(s))$ (`main.tex:332`). -/
theorem inner_osculating_paramTangent_zero {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s) :
    inner ℝ (surfaceCurve Φ γ s) (paramTangent Φ (γ s) 0) =
      ξ * (deriv γ s 0 * firstFundForm Φ (γ s) 0 0 +
          deriv γ s 1 * firstFundForm Φ (γ s) 0 1) +
        (μ / (2 * frenetCurvature (surfaceCurve Φ γ) s)) *
          (2 * deriv (deriv γ) s 0 * firstFundForm Φ (γ s) 0 0 +
            2 * deriv (deriv γ) s 1 * firstFundForm Φ (γ s) 0 1 +
            deriv γ s 0 ^ 2 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 0) (γ s) +
            2 * deriv γ s 0 * deriv γ s 1 *
              partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) (γ s) +
            2 * deriv γ s 1 ^ 2 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 1) (γ s) -
            deriv γ s 1 ^ 2 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) (γ s)) := by
  rw [osculating_surfaceCurve_eq hΦ hγ hunit hosc]
  simp only [inner_add_left, real_inner_smul_left, ← firstFundForm_apply,
    inner_paramSecondDeriv_00_0 hΦ, inner_paramSecondDeriv_01_0 hΦ,
    inner_paramSecondDeriv_11_0 hΦ]
  have hF10 : firstFundForm Φ (γ s) 1 0 = firstFundForm Φ (γ s) 0 1 :=
    ((firstFundForm_isSymm Φ (γ s)).apply 1 0).symm
  rw [hF10]
  ring

/-- Inner product of a unit-speed osculating curve $\sigma(s)$ with the second coordinate tangent
$\Phi_v(\gamma(s))$ (`main.tex:336`). -/
theorem inner_osculating_paramTangent_one {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s) :
    inner ℝ (surfaceCurve Φ γ s) (paramTangent Φ (γ s) 1) =
      ξ * (deriv γ s 0 * firstFundForm Φ (γ s) 0 1 +
          deriv γ s 1 * firstFundForm Φ (γ s) 1 1) +
        (μ / (2 * frenetCurvature (surfaceCurve Φ γ) s)) *
          (2 * deriv (deriv γ) s 0 * firstFundForm Φ (γ s) 0 1 +
            2 * deriv (deriv γ) s 1 * firstFundForm Φ (γ s) 1 1 +
            2 * deriv γ s 0 ^ 2 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 1) (γ s) -
            deriv γ s 0 ^ 2 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) (γ s) +
            2 * deriv γ s 1 * deriv γ s 0 *
              partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) (γ s) +
            deriv γ s 1 ^ 2 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) (γ s)) := by
  rw [osculating_surfaceCurve_eq hΦ hγ hunit hosc]
  simp only [inner_add_left, real_inner_smul_left, ← firstFundForm_apply,
    inner_paramSecondDeriv_00_1 hΦ, inner_paramSecondDeriv_01_1 hΦ,
    inner_paramSecondDeriv_11_1 hΦ]
  ring

/-- Inner product of the conformal image curve $\tilde{\sigma}(s) = \Psi(\gamma(s))$ with the
first coordinate tangent $\tilde{\Phi}_u(\gamma(s))$ (`main.tex:340-341`). -/
theorem inner_osculating_image_paramTangent_zero {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s) (paramTangent Ψ (γ s) 0) =
      ξ * (deriv γ s 0 * firstFundForm Ψ (γ s) 0 0 +
          deriv γ s 1 * firstFundForm Ψ (γ s) 0 1) +
        (μ / (2 * frenetCurvature (surfaceCurve Φ γ) s)) *
          (2 * deriv (deriv γ) s 0 * firstFundForm Ψ (γ s) 0 0 +
            2 * deriv (deriv γ) s 1 * firstFundForm Ψ (γ s) 0 1 +
            deriv γ s 0 ^ 2 * partialDeriv 0 (fun q ↦ firstFundForm Ψ q 0 0) (γ s) +
            2 * deriv γ s 0 * deriv γ s 1 *
              partialDeriv 1 (fun q ↦ firstFundForm Ψ q 0 0) (γ s) +
            2 * deriv γ s 1 ^ 2 * partialDeriv 1 (fun q ↦ firstFundForm Ψ q 0 1) (γ s) -
            deriv γ s 1 ^ 2 * partialDeriv 0 (fun q ↦ firstFundForm Ψ q 1 1) (γ s)) := by
  rw [h_transfer,
    deriv_surfaceCurve (hΨ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num)),
    deriv_deriv_surfaceCurve hΨ hγ]
  simp only [inner_add_left, real_inner_smul_left, ← firstFundForm_apply,
    inner_paramSecondDeriv_00_0 hΨ, inner_paramSecondDeriv_01_0 hΨ,
    inner_paramSecondDeriv_11_0 hΨ]
  have hF10 : firstFundForm Ψ (γ s) 1 0 = firstFundForm Ψ (γ s) 0 1 :=
    ((firstFundForm_isSymm Ψ (γ s)).apply 1 0).symm
  rw [hF10]
  ring

/-- Inner product of the conformal image curve $\tilde{\sigma}(s) = \Psi(\gamma(s))$ with the
second coordinate tangent $\tilde{\Phi}_v(\gamma(s))$ (`main.tex:341-342`). -/
theorem inner_osculating_image_paramTangent_one {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s) (paramTangent Ψ (γ s) 1) =
      ξ * (deriv γ s 0 * firstFundForm Ψ (γ s) 0 1 +
          deriv γ s 1 * firstFundForm Ψ (γ s) 1 1) +
        (μ / (2 * frenetCurvature (surfaceCurve Φ γ) s)) *
          (2 * deriv (deriv γ) s 0 * firstFundForm Ψ (γ s) 0 1 +
            2 * deriv (deriv γ) s 1 * firstFundForm Ψ (γ s) 1 1 +
            2 * deriv γ s 0 ^ 2 * partialDeriv 0 (fun q ↦ firstFundForm Ψ q 0 1) (γ s) -
            deriv γ s 0 ^ 2 * partialDeriv 1 (fun q ↦ firstFundForm Ψ q 0 0) (γ s) +
            2 * deriv γ s 1 * deriv γ s 0 *
              partialDeriv 0 (fun q ↦ firstFundForm Ψ q 1 1) (γ s) +
            deriv γ s 1 ^ 2 * partialDeriv 1 (fun q ↦ firstFundForm Ψ q 1 1) (γ s)) := by
  rw [h_transfer,
    deriv_surfaceCurve (hΨ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num)),
    deriv_deriv_surfaceCurve hΨ hγ]
  simp only [inner_add_left, real_inner_smul_left, ← firstFundForm_apply,
    inner_paramSecondDeriv_00_1 hΨ, inner_paramSecondDeriv_01_1 hΨ,
    inner_paramSecondDeriv_11_1 hΨ]
  ring

/-- **Conformal transformation law for the tangential component of an osculating curve**
(Theorem 3.8, `main.tex:292-350`). -/
theorem tangential_component_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {a b s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s)
        (a • paramTangent Ψ (γ s) 0 + b • paramTangent Ψ (γ s) 1) =
      (δ (γ s)) ^ 2 *
        inner ℝ (surfaceCurve Φ γ s)
          (a • paramTangent Φ (γ s) 0 + b • paramTangent Φ (γ s) 1) +
      tangentialConformalShift Φ δ γ a b s μ (frenetCurvature (surfaceCurve Φ γ) s) := by
  have hEFG := (isLocalConformalAt_iff_EFG Φ Ψ δ (γ s)).mp hconf.self_of_nhds
  simp only [inner_add_right, real_inner_smul_right]
  rw [inner_osculating_image_paramTangent_zero hΨ hγ h_transfer,
    inner_osculating_image_paramTangent_one hΨ hγ h_transfer,
    inner_osculating_paramTangent_zero hΦ hγ hunit hosc,
    inner_osculating_paramTangent_one hΦ hγ hunit hosc,
    tangentialConformalShift_def,
    partialDeriv_firstFundForm_conformal hΦ hδ hconf,
    partialDeriv_firstFundForm_conformal hΦ hδ hconf,
    partialDeriv_firstFundForm_conformal hΦ hδ hconf,
    partialDeriv_firstFundForm_conformal hΦ hδ hconf,
    partialDeriv_firstFundForm_conformal hΦ hδ hconf,
    partialDeriv_firstFundForm_conformal hΦ hδ hconf,
    hEFG.2.1, hEFG.2.2.1, hEFG.2.2.2]
  ring

/-- Under a conformal map with locally constant dilation factor $\delta \equiv c$, the tangential
component scales by $c^2$ (Corollary 3.9, `main.tex:351-356`). -/
theorem tangential_component_const_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {c a b s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s)
        (a • paramTangent Ψ (γ s) 0 + b • paramTangent Ψ (γ s) 1) =
      c ^ 2 *
        inner ℝ (surfaceCurve Φ γ s)
          (a • paramTangent Φ (γ s) 0 + b • paramTangent Φ (γ s) 1) := by
  have hδ : DifferentiableAt ℝ δ (γ s) :=
    (differentiableAt_const c).congr_of_eventuallyEq hconst
  rw [tangential_component_conformal hΦ hΨ hδ hγ hconf hunit hosc h_transfer,
    hconst.self_of_nhds, tangentialConformalShift_const hconst, add_zero]

/-- Homothetic invariance (Definition 2.3) of the tangential component of an osculating curve
(Corollary 3.9, `main.tex:351-356`). -/
theorem tangential_component_homotheticallyInvariant {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {c a b s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    IsHomotheticallyInvariant
      (inner ℝ (surfaceCurve Φ γ s)
        (a • paramTangent Φ (γ s) 0 + b • paramTangent Φ (γ s) 1))
      (inner ℝ (surfaceCurve Ψ γ s)
        (a • paramTangent Ψ (γ s) 0 + b • paramTangent Ψ (γ s) 1)) c :=
  (isHomotheticallyInvariant_iff _ _ _).mpr
    ⟨hc0, hc1, tangential_component_const_conformal hΦ hΨ hγ hconst hconf hunit hosc h_transfer⟩

/-- Isometric invariance of the tangential component of an osculating curve
(Corollary 3.10, `main.tex:357-359`). -/
theorem tangential_component_isometric_invariant {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²}
    {a b s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hisom : ∀ᶠ q in 𝓝 (γ s), IsLocalIsometryAt Φ Ψ q)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s)
    (h_transfer : surfaceCurve Ψ γ s =
      ξ • deriv (surfaceCurve Ψ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Ψ γ)) s) :
    inner ℝ (surfaceCurve Ψ γ s)
        (a • paramTangent Ψ (γ s) 0 + b • paramTangent Ψ (γ s) 1) =
      inner ℝ (surfaceCurve Φ γ s)
        (a • paramTangent Φ (γ s) 0 + b • paramTangent Φ (γ s) 1) := by
  have hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ (fun _ ↦ 1) q :=
    hisom.mono fun q hq ↦ (isLocalConformalAt_one_iff_isLocalIsometryAt Φ Ψ q).mpr hq
  have hconst : ∀ᶠ q in 𝓝 (γ s), (fun _ : ℝ² ↦ (1 : ℝ)) q = 1 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  rw [tangential_component_const_conformal hΦ hΨ hγ hconst hconf hunit hosc h_transfer,
    one_pow, one_mul]

end TangentialComponent

/-! ### Geodesic curvature under conformal maps (Theorem 3.11, Corollaries 3.12–3.13) -/

section GeodesicCurvatureConformal

private lemma unitNormal_cross_deriv_surfaceCurve {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (γ s)) (hγ : DifferentiableAt ℝ γ s) :
    toLp 2 (ofLp (unitNormal Φ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Φ γ) s)) =
      (areaElement Φ (γ s))⁻¹ •
        (-(deriv γ s 0 * firstFundForm Φ (γ s) 0 1 +
            deriv γ s 1 * firstFundForm Φ (γ s) 1 1) • paramTangent Φ (γ s) 0 +
          (deriv γ s 0 * firstFundForm Φ (γ s) 0 0 +
            deriv γ s 1 * firstFundForm Φ (γ s) 0 1) • paramTangent Φ (γ s) 1) := by
  have hdot0 : ofLp (paramTangent Φ (γ s) 0) ⬝ᵥ ofLp (deriv (surfaceCurve Φ γ) s) =
      deriv γ s 0 * firstFundForm Φ (γ s) 0 0 + deriv γ s 1 * firstFundForm Φ (γ s) 0 1 := by
    rw [← star_trivial (ofLp (paramTangent Φ (γ s) 0)), dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, deriv_surfaceCurve hΦ hγ, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, ← firstFundForm_apply, ← firstFundForm_apply]
  have hdot1 : ofLp (paramTangent Φ (γ s) 1) ⬝ᵥ ofLp (deriv (surfaceCurve Φ γ) s) =
      deriv γ s 0 * firstFundForm Φ (γ s) 0 1 + deriv γ s 1 * firstFundForm Φ (γ s) 1 1 := by
    rw [← star_trivial (ofLp (paramTangent Φ (γ s) 1)), dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, deriv_surfaceCurve hΦ hγ, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, ← firstFundForm_apply, ← firstFundForm_apply,
      (firstFundForm_isSymm Φ (γ s)).apply 1 0]
  rw [unitNormal_def, ← areaElement_eq_norm_normalCross, normalCross_def]
  apply (WithLp.ofLp_injective (p := 2))
  simp only [ofLp_smul, ofLp_add, LinearMap.map_smul₂]
  rw [cross_cross_eq_smul_sub_smul, hdot0, hdot1]
  simp only [sub_eq_add_neg, neg_smul]
  module

/-- Christoffel symbol expansion of the Darboux inner product
$\langle \sigma''(s), \mathbf{N} \times \sigma'(s) \rangle$ for an arbitrary regular $C^2$
surface curve (`\label{w23}`, `main.tex:420`). -/
theorem inner_deriv_deriv_normalCross_deriv_eq_christoffel {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0) :
    inner ℝ (deriv (deriv (surfaceCurve Φ γ)) s)
        (toLp 2 (ofLp (unitNormal Φ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Φ γ) s))) =
      (christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 3 +
        (2 * christoffelSecond Φ (γ s) 1 0 1 - christoffelSecond Φ (γ s) 0 0 0) *
          deriv γ s 0 ^ 2 * deriv γ s 1 +
        (christoffelSecond Φ (γ s) 1 1 1 - 2 * christoffelSecond Φ (γ s) 0 0 1) *
          deriv γ s 0 * deriv γ s 1 ^ 2 -
        christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 3 +
        deriv γ s 0 * deriv (deriv γ) s 1 - deriv (deriv γ) s 0 * deriv γ s 1) *
      areaElement Φ (γ s) := by
  have hW_ne : areaElement Φ (γ s) ≠ 0 := (areaElement_ne_zero_iff Φ (γ s)).mpr hnc
  rw [deriv_deriv_surfaceCurve_eq_covariant_add_normal hΦ hγ hnc,
    covariantDerivAlong_velocity_eq hΦ hγ,
    unitNormal_cross_deriv_surfaceCurve (hΦ.differentiableAt (by norm_num))
      (hγ.differentiableAt (by norm_num))]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_unitNormal_paramTangent, mul_zero, add_zero, ← firstFundForm_apply]
  have hF10 : firstFundForm Φ (γ s) 1 0 = firstFundForm Φ (γ s) 0 1 :=
    ((firstFundForm_isSymm Φ (γ s)).apply 1 0).symm
  rw [hF10]
  have hW2 : areaElement Φ (γ s) ^ 2 =
      firstFundForm Φ (γ s) 0 0 * firstFundForm Φ (γ s) 1 1 -
        firstFundForm Φ (γ s) 0 1 ^ 2 :=
    areaElement_sq_eq_EG_sub_F_sq Φ (γ s)
  field_simp [hW_ne]
  rw [hW2]
  ring

/-- Christoffel symbol formula for the geodesic curvature of a unit-speed surface curve
(`\label{w23}`, `main.tex:420`). -/
theorem geodesicCurvature_eq_christoffel {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0) (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    geodesicCurvature Φ γ s =
      (christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 3 +
        (2 * christoffelSecond Φ (γ s) 1 0 1 - christoffelSecond Φ (γ s) 0 0 0) *
          deriv γ s 0 ^ 2 * deriv γ s 1 +
        (christoffelSecond Φ (γ s) 1 1 1 - 2 * christoffelSecond Φ (γ s) 0 0 1) *
          deriv γ s 0 * deriv γ s 1 ^ 2 -
        christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 3 +
        deriv γ s 0 * deriv (deriv γ) s 1 - deriv (deriv γ) s 0 * deriv γ s 1) *
      areaElement Φ (γ s) := by
  rw [geodesicCurvature_def, hunit, one_pow, div_one]
  exact inner_deriv_deriv_normalCross_deriv_eq_christoffel hΦ hγ hnc

/-- Explicit `(E, F, G)` formula for $W \kappa_g$ on a unit-speed surface curve (repaired
`\label{21k}`, `main.tex:384-387`). -/
theorem areaElement_mul_geodesicCurvature_eq_EFG {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0) (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    areaElement Φ (γ s) * geodesicCurvature Φ γ s =
      (deriv γ s 0 * deriv (deriv γ) s 1 - deriv γ s 1 * deriv (deriv γ) s 0) *
        (firstFundForm Φ (γ s) 0 0 * firstFundForm Φ (γ s) 1 1 -
          firstFundForm Φ (γ s) 0 1 ^ 2) +
      (1 / 2 : ℝ) * deriv γ s 0 ^ 3 *
        (2 * firstFundForm Φ (γ s) 0 0 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 1) (γ s) -
          firstFundForm Φ (γ s) 0 0 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) (γ s) -
          firstFundForm Φ (γ s) 0 1 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 0) (γ s)) +
      (1 / 2 : ℝ) * deriv γ s 0 ^ 2 * deriv γ s 1 *
        (2 * firstFundForm Φ (γ s) 0 1 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 1) (γ s) -
          firstFundForm Φ (γ s) 0 1 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) (γ s) -
          firstFundForm Φ (γ s) 1 1 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 0) (γ s)) +
      deriv γ s 0 ^ 2 * deriv γ s 1 *
        (firstFundForm Φ (γ s) 0 0 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) (γ s) -
          firstFundForm Φ (γ s) 0 1 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) (γ s)) +
      deriv γ s 0 * deriv γ s 1 ^ 2 *
        (firstFundForm Φ (γ s) 0 1 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) (γ s) -
          firstFundForm Φ (γ s) 1 1 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) (γ s)) +
      (1 / 2 : ℝ) * deriv γ s 0 * deriv γ s 1 ^ 2 *
        (firstFundForm Φ (γ s) 0 0 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) (γ s) -
          2 * firstFundForm Φ (γ s) 0 1 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 1) (γ s) +
          firstFundForm Φ (γ s) 0 1 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) (γ s)) +
      (1 / 2 : ℝ) * deriv γ s 1 ^ 3 *
        (firstFundForm Φ (γ s) 0 1 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) (γ s) -
          2 * firstFundForm Φ (γ s) 1 1 *
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 1) (γ s) +
          firstFundForm Φ (γ s) 1 1 *
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) (γ s)) := by
  have hW_ne : areaElement Φ (γ s) ≠ 0 := (areaElement_ne_zero_iff Φ (γ s)).mpr hnc
  have hW2 : areaElement Φ (γ s) ^ 2 =
      firstFundForm Φ (γ s) 0 0 * firstFundForm Φ (γ s) 1 1 -
        firstFundForm Φ (γ s) 0 1 ^ 2 :=
    areaElement_sq_eq_EG_sub_F_sq Φ (γ s)
  rw [geodesicCurvature_eq_christoffel hΦ hγ hnc hunit, christoffelSecond_100 hΦ,
    christoffelSecond_101 hΦ, christoffelSecond_000 hΦ, christoffelSecond_111 hΦ,
    christoffelSecond_001 hΦ, christoffelSecond_011 hΦ]
  have hmul : ∀ X : ℝ,
      areaElement Φ (γ s) * (X * areaElement Φ (γ s)) = X * areaElement Φ (γ s) ^ 2 :=
    fun X ↦ by ring
  rw [hmul]
  field_simp [hW_ne]
  rw [hW2]
  ring

/-- The conformal geodesic curvature shift $f(E, F, G, \delta)$ appearing in Theorem 3.11
(`main.tex:367`). -/
def geodesicCurvatureConformalShift (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (s : ℝ) : ℝ :=
  (conformalChristoffelShift Φ δ (γ s) 1 0 0 * deriv γ s 0 ^ 3 +
    (2 * conformalChristoffelShift Φ δ (γ s) 1 0 1 -
      conformalChristoffelShift Φ δ (γ s) 0 0 0) *
      deriv γ s 0 ^ 2 * deriv γ s 1 +
    (conformalChristoffelShift Φ δ (γ s) 1 1 1 -
      2 * conformalChristoffelShift Φ δ (γ s) 0 0 1) *
      deriv γ s 0 * deriv γ s 1 ^ 2 -
    conformalChristoffelShift Φ δ (γ s) 0 1 1 * deriv γ s 1 ^ 3) *
  areaElement Φ (γ s)

/-- Definitional unfolding of `geodesicCurvatureConformalShift`. -/
theorem geodesicCurvatureConformalShift_def (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    geodesicCurvatureConformalShift Φ δ γ s =
      (conformalChristoffelShift Φ δ (γ s) 1 0 0 * deriv γ s 0 ^ 3 +
        (2 * conformalChristoffelShift Φ δ (γ s) 1 0 1 -
          conformalChristoffelShift Φ δ (γ s) 0 0 0) *
          deriv γ s 0 ^ 2 * deriv γ s 1 +
        (conformalChristoffelShift Φ δ (γ s) 1 1 1 -
          2 * conformalChristoffelShift Φ δ (γ s) 0 0 1) *
          deriv γ s 0 * deriv γ s 1 ^ 2 -
        conformalChristoffelShift Φ δ (γ s) 0 1 1 * deriv γ s 1 ^ 3) *
      areaElement Φ (γ s) := by rfl

/-- Vanishing of `geodesicCurvatureConformalShift` when the dilation factor $\delta$ is locally
constant. -/
theorem geodesicCurvatureConformalShift_const {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {c s : ℝ} (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c) :
    geodesicCurvatureConformalShift Φ δ γ s = 0 := by
  rw [geodesicCurvatureConformalShift_def,
    conformalChristoffelShift_const hconst, conformalChristoffelShift_const hconst,
    conformalChristoffelShift_const hconst, conformalChristoffelShift_const hconst,
    conformalChristoffelShift_const hconst, conformalChristoffelShift_const hconst]
  ring

/-- Conformal transformation law for the Darboux geodesic inner product
$\langle \tilde{\sigma}''(s), \tilde{\mathbf{N}} \times \tilde{\sigma}'(s) \rangle$ of a
unit-speed curve $\sigma = \Phi \circ \gamma$ (repaired `\label{q23}`, `main.tex:363, 424`). -/
theorem darboux_geodesic_product_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hnc : normalCross Φ (γ s) ≠ 0)
    (hγ : ContDiffAt ℝ 2 γ s) (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    inner ℝ (deriv (deriv (surfaceCurve Ψ γ)) s)
        (toLp 2 (ofLp (unitNormal Ψ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Ψ γ) s))) =
      (δ (γ s)) ^ 2 *
        (geodesicCurvature Φ γ s + geodesicCurvatureConformalShift Φ δ γ s) := by
  have hncΨ : normalCross Ψ (γ s) ≠ 0 :=
    normalCross_ne_zero_of_isLocalConformalAt hconf.self_of_nhds hnc
  rw [inner_deriv_deriv_normalCross_deriv_eq_christoffel hΨ hγ hncΨ,
    geodesicCurvature_eq_christoffel hΦ hγ hnc hunit,
    geodesicCurvatureConformalShift_def,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf,
    areaElement_of_isLocalConformalAt hconf.self_of_nhds]
  ring

/-- **Conformal transformation law for arc-length geodesic curvature** (Theorem 3.11,
`main.tex:360-427`): for a unit-speed curve $\sigma = \Phi \circ \gamma$,
$\tilde{\kappa}_g(s) = |\delta(\gamma(s))|^{-1}(\kappa_g(s) + f(E, F, G, \delta))$. -/
theorem geodesicCurvature_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hnc : normalCross Φ (γ s) ≠ 0)
    (hγ : ContDiffAt ℝ 2 γ s) (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    geodesicCurvature Ψ γ s =
      (|δ (γ s)|)⁻¹ *
        (geodesicCurvature Φ γ s + geodesicCurvatureConformalShift Φ δ γ s) := by
  have hδ_ne : δ (γ s) ≠ 0 :=
    ((isLocalConformalAt_iff_firstFundForm Φ Ψ δ (γ s)).mp hconf.self_of_nhds).1
  have habs_ne : |δ (γ s)| ≠ 0 := abs_ne_zero.mpr hδ_ne
  have hspd : ‖deriv (surfaceCurve Ψ γ) s‖ = |δ (γ s)| := by
    rw [norm_deriv_surfaceCurve_conformal (hΦ.differentiableAt (by norm_num))
      (hΨ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num))
      hconf.self_of_nhds, hunit, mul_one]
  rw [geodesicCurvature_def, hspd,
    darboux_geodesic_product_conformal hΦ hΨ hδ hnc hγ hconf hunit, ← sq_abs (δ (γ s))]
  field_simp [habs_ne]

/-- Under a conformal map with locally constant dilation factor $\delta \equiv c$, the Darboux
geodesic product scales by $c^2$ (Corollary 3.12, `main.tex:428-433`). -/
theorem darboux_geodesic_product_const_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {c s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hnc : normalCross Φ (γ s) ≠ 0) (hγ : ContDiffAt ℝ 2 γ s)
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    inner ℝ (deriv (deriv (surfaceCurve Ψ γ)) s)
        (toLp 2 (ofLp (unitNormal Ψ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Ψ γ) s))) =
      c ^ 2 * geodesicCurvature Φ γ s := by
  have hδ : DifferentiableAt ℝ δ (γ s) :=
    (differentiableAt_const c).congr_of_eventuallyEq hconst
  rw [darboux_geodesic_product_conformal hΦ hΨ hδ hnc hγ hconf hunit, hconst.self_of_nhds,
    geodesicCurvatureConformalShift_const hconst, add_zero]

/-- Homothetic invariance (Definition 2.3) of the Darboux geodesic product under constant dilation
$c \notin \{0, 1\}$ (Corollary 3.12, `main.tex:428-433`). -/
theorem darboux_geodesic_product_homotheticallyInvariant {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ}
    {γ : ℝ → ℝ²} {c s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hnc : normalCross Φ (γ s) ≠ 0) (hγ : ContDiffAt ℝ 2 γ s)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    IsHomotheticallyInvariant
      (geodesicCurvature Φ γ s)
      (inner ℝ (deriv (deriv (surfaceCurve Ψ γ)) s)
        (toLp 2 (ofLp (unitNormal Ψ (γ s)) ⨯₃ ofLp (deriv (surfaceCurve Ψ γ) s)))) c :=
  (isHomotheticallyInvariant_iff _ _ _).mpr
    ⟨hc0, hc1, darboux_geodesic_product_const_conformal hΦ hΨ hnc hγ hconst hconf hunit⟩

/-- Under a conformal map with locally constant dilation factor $\delta \equiv c$, the arc-length
geodesic curvature scales by $|c|^{-1}$ (Corollary 3.12, `main.tex:428-433`). -/
theorem geodesicCurvature_const_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {c s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hnc : normalCross Φ (γ s) ≠ 0) (hγ : ContDiffAt ℝ 2 γ s)
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hunit : ‖deriv (surfaceCurve Φ γ) s‖ = 1) :
    geodesicCurvature Ψ γ s = |c|⁻¹ * geodesicCurvature Φ γ s := by
  have hδ : DifferentiableAt ℝ δ (γ s) :=
    (differentiableAt_const c).congr_of_eventuallyEq hconst
  rw [geodesicCurvature_conformal hΦ hΨ hδ hnc hγ hconf hunit, hconst.self_of_nhds,
    geodesicCurvatureConformalShift_const hconst, add_zero]

/-- **Isometric invariance of geodesic curvature** (Corollary 3.13, `main.tex:434-436`), valid
for any regular $C^2$ surface curve regardless of parametrization speed. -/
theorem geodesicCurvature_isometric_invariant {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hnc : normalCross Φ (γ s) ≠ 0) (hγ : ContDiffAt ℝ 2 γ s)
    (hisom : ∀ᶠ q in 𝓝 (γ s), IsLocalIsometryAt Φ Ψ q) :
    geodesicCurvature Ψ γ s = geodesicCurvature Φ γ s := by
  have hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ (fun _ ↦ 1) q :=
    hisom.mono fun q hq ↦ (isLocalConformalAt_one_iff_isLocalIsometryAt Φ Ψ q).mpr hq
  have hconst : ∀ᶠ q in 𝓝 (γ s), (fun _ : ℝ² ↦ (1 : ℝ)) q = 1 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hncΨ : normalCross Ψ (γ s) ≠ 0 :=
    normalCross_ne_zero_of_isLocalConformalAt hconf.self_of_nhds hnc
  have hspd : ‖deriv (surfaceCurve Ψ γ) s‖ = ‖deriv (surfaceCurve Φ γ) s‖ := by
    rw [norm_deriv_surfaceCurve_conformal (hΦ.differentiableAt (by norm_num))
      (hΨ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num))
      hconf.self_of_nhds, abs_one, one_mul]
  rw [geodesicCurvature_def, geodesicCurvature_def, hspd,
    inner_deriv_deriv_normalCross_deriv_eq_christoffel hΨ hγ hncΨ,
    inner_deriv_deriv_normalCross_deriv_eq_christoffel hΦ hγ hnc,
    christoffelSecond_const_conformal hΦ hΨ hnc hconst hconf,
    christoffelSecond_const_conformal hΦ hΨ hnc hconst hconf,
    christoffelSecond_const_conformal hΦ hΨ hnc hconst hconf,
    christoffelSecond_const_conformal hΦ hΨ hnc hconst hconf,
    christoffelSecond_const_conformal hΦ hΨ hnc hconst hconf,
    christoffelSecond_const_conformal hΦ hΨ hnc hconst hconf,
    areaElement_of_isLocalConformalAt hconf.self_of_nhds, one_pow, one_mul]

end GeodesicCurvatureConformal

end

end Papers.arxiv_1907_03597
