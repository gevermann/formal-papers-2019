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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Core Definitions: Conformal Maps, Osculating Curves, and Surface Curves

Foundational definitions for *Conformal image of an osculating curve on a smooth immersed surface*
(`arXiv:1907.03597v1`), stated on the canonical parametric surface (`ParametricSurface`) and
space-curve (`InnerProductGeometry`) carriers.

## Main declarations

- `frenet_serret_unitSpeed`: unit-speed specialization of the Serret–Frenet equations.
- `IsLocalIsometryAt`, `IsLocalConformalAt`, `IsHomotheticOn`, `IsConformallyInvariant`,
  `IsHomotheticallyInvariant`: local isometry, conformal, and homothetic relations between surface
  patches, characterized via `ParametricSurface.firstFundForm`.
- `IsOsculatingCurveAt`, `IsOsculatingCurveOn`, `isOsculatingCurveAt_iff_exists_coords`,
  `isOsculatingCurveAt_of_eq_linear_comb`, `eq_frenet_of_eq_linear_comb`: osculating curves in
  $\mathbb{E}^3$ and Frenet-frame decomposition.
- `surfaceCurve`, `hasDerivAt_surfaceCurve`, `deriv_surfaceCurve`, `norm_deriv_surfaceCurve_sq`,
  `norm_deriv_surfaceCurve_conformal`, `deriv_deriv_surfaceCurve`, `principalNormal_surfaceCurve`,
  `curveBinormal_surfaceCurve`, `osculating_surfaceCurve_eq`: velocity, acceleration, normal,
  binormal, and coordinate expansion of a surface curve $\sigma = \Phi \circ \gamma$.

## Source correspondence

Corresponds to Section 2 (`main.tex:82-151`) and Section 3 opening (`main.tex:166-169`) of
`arXiv:1907.03597v1`:
- Serret–Frenet equations (`main.tex:83-93`): `frenet_serret_unitSpeed`.
- Definition 2.1 (`main.tex:97-106`): `IsLocalIsometryAt`, `isLocalIsometryAt_iff_firstFundForm`.
- Definition 2.2 (`main.tex:107-115`): `IsLocalConformalAt`, `isLocalConformalAt_iff_firstFundForm`,
  `IsHomotheticOn`, `isLocalConformalAt_one_iff_isLocalIsometryAt`.
- Definition 2.3 (`\label{def1}`, `main.tex:117-123`): `IsConformallyInvariant`,
  `IsHomotheticallyInvariant`.
- Definition 2.4 (`\label{1}`, `main.tex:125-132`): `IsOsculatingCurveAt`, `IsOsculatingCurveOn`,
  `isOsculatingCurveAt_iff_exists_coords`.
- Surface curve derivatives and osculating expansion (`\label{2}`,
  `main.tex:134-151,166-169`): `deriv_surfaceCurve`, `deriv_deriv_surfaceCurve`,
  `principalNormal_surfaceCurve`, `curveBinormal_surfaceCurve`, `osculating_surfaceCurve_eq`.

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in Definition 2.2 (reciprocal dilation
factor), Definition 2.4 (normal vs. binormal wording), and the omitted area-element factor in the
binormal display (`main.tex:149`).
-/

public section

namespace Papers.arxiv_1907_03597

open InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Serret–Frenet equations for unit-speed space curves -/

section FrenetUnitSpeed

/-- Unit-speed specialization of the Serret–Frenet equations in $\mathbb{E}^3$. -/
theorem frenet_serret_unitSpeed {σ : ℝ → ℝ³} {s : ℝ}
    (hσ : ContDiffAt ℝ 3 σ s) (hunit : ∀ᶠ t in 𝓝 s, ‖deriv σ t‖ = 1)
    (hκ : 0 < frenetCurvature σ s) :
    deriv (curveTangent σ) s = frenetCurvature σ s • principalNormal σ s ∧
      deriv (principalNormal σ) s =
        -frenetCurvature σ s • curveTangent σ s + frenetTorsion σ s • curveBinormal σ s ∧
      deriv (curveBinormal σ) s = -frenetTorsion σ s • principalNormal σ s := by
  have hnorm : ‖deriv σ s‖ = 1 := hunit.self_of_nhds
  have hreg : deriv σ s ≠ 0 := by
    intro h0
    simp [h0] at hnorm
  have hacc : curveNormalAccel σ s ≠ 0 := (frenetCurvature_pos_iff.mp hκ).2
  have hfs := frenet_serret_equations hσ hreg hacc
  simpa only [hnorm, one_mul, neg_smul] using hfs

end FrenetUnitSpeed

/-! ### Local isometries, conformal maps, and homotheties -/

section ConformalMaps

/-- Two surface parametrizations $\Phi, \Psi : \mathbb{R}^2 \to \mathbb{R}^3$ are locally isometric
at $p \in \mathbb{R}^2$ if their differentials preserve inner products of all tangent vectors at
$p$. -/
def IsLocalIsometryAt (Φ Ψ : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  ∀ x₁ x₂ : ℝ²,
    inner ℝ (fderiv ℝ Φ p x₁) (fderiv ℝ Φ p x₂) =
      inner ℝ (fderiv ℝ Ψ p x₁) (fderiv ℝ Ψ p x₂)

/-- Definitional unfolding of `IsLocalIsometryAt`. -/
theorem isLocalIsometryAt_def (Φ Ψ : ℝ² → ℝ³) (p : ℝ²) :
    IsLocalIsometryAt Φ Ψ p =
      ∀ x₁ x₂ : ℝ²,
        inner ℝ (fderiv ℝ Φ p x₁) (fderiv ℝ Φ p x₂) =
          inner ℝ (fderiv ℝ Ψ p x₁) (fderiv ℝ Ψ p x₂) := by rfl

/-- Local isometry at $p$ is equivalent to equality of the first fundamental form matrices
$I(p) = \tilde{I}(p)$. -/
theorem isLocalIsometryAt_iff_firstFundForm (Φ Ψ : ℝ² → ℝ³) (p : ℝ²) :
    IsLocalIsometryAt Φ Ψ p ↔ firstFundForm Ψ p = firstFundForm Φ p := by
  rw [isLocalIsometryAt_def]
  constructor
  · intro h
    ext i j
    rw [firstFundForm_apply, firstFundForm_apply, paramTangent_def, paramTangent_def,
      paramTangent_def, paramTangent_def]
    exact (h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).symm
  · intro h x₁ x₂
    rw [inner_fderiv_eq_dotProduct_firstFundForm_mulVec,
      inner_fderiv_eq_dotProduct_firstFundForm_mulVec, h]

/-- Local isometry at $p$ is equivalent to equality of the first fundamental form coefficients
$E = \tilde{E}$, $F = \tilde{F}$, $G = \tilde{G}$. -/
theorem isLocalIsometryAt_iff_EFG (Φ Ψ : ℝ² → ℝ³) (p : ℝ²) :
    IsLocalIsometryAt Φ Ψ p ↔
      firstFundForm Ψ p 0 0 = firstFundForm Φ p 0 0 ∧
      firstFundForm Ψ p 0 1 = firstFundForm Φ p 0 1 ∧
      firstFundForm Ψ p 1 1 = firstFundForm Φ p 1 1 := by
  rw [isLocalIsometryAt_iff_firstFundForm]
  constructor
  · intro h
    exact ⟨by rw [h], by rw [h], by rw [h]⟩
  · rintro ⟨hE, hF, hG⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact hE
    · exact hF
    · change firstFundForm Ψ p 1 0 = firstFundForm Φ p 1 0
      rw [← (firstFundForm_isSymm Ψ p).apply 1 0, ← (firstFundForm_isSymm Φ p).apply 1 0]
      exact hF
    · exact hG

/-- Two surface parametrizations $\Phi, \Psi : \mathbb{R}^2 \to \mathbb{R}^3$ are locally
conformally related at $p$ with nonzero dilation factor $\delta : \mathbb{R}^2 \to \mathbb{R}$ when
$\langle d\Psi_p(x_1), d\Psi_p(x_2) \rangle = \delta(p)^2
\langle d\Phi_p(x_1), d\Phi_p(x_2) \rangle$ for all $x_1, x_2 \in \mathbb{R}^2$. -/
def IsLocalConformalAt (Φ Ψ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) : Prop :=
  δ p ≠ 0 ∧
    ∀ x₁ x₂ : ℝ²,
      inner ℝ (fderiv ℝ Ψ p x₁) (fderiv ℝ Ψ p x₂) =
        (δ p) ^ 2 * inner ℝ (fderiv ℝ Φ p x₁) (fderiv ℝ Φ p x₂)

/-- Definitional unfolding of `IsLocalConformalAt`. -/
theorem isLocalConformalAt_def (Φ Ψ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) :
    IsLocalConformalAt Φ Ψ δ p =
      (δ p ≠ 0 ∧
        ∀ x₁ x₂ : ℝ²,
          inner ℝ (fderiv ℝ Ψ p x₁) (fderiv ℝ Ψ p x₂) =
            (δ p) ^ 2 * inner ℝ (fderiv ℝ Φ p x₁) (fderiv ℝ Φ p x₂)) := by rfl

/-- Local conformality at $p$ is equivalent to $\delta(p) \neq 0$ and
$\tilde{I}(p) = \delta(p)^2 I(p)$. -/
theorem isLocalConformalAt_iff_firstFundForm (Φ Ψ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) :
    IsLocalConformalAt Φ Ψ δ p ↔
      δ p ≠ 0 ∧ firstFundForm Ψ p = (δ p) ^ 2 • firstFundForm Φ p := by
  rw [isLocalConformalAt_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, firstFundForm_apply, paramTangent_def]
    exact h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  · intro h x₁ x₂
    rw [inner_fderiv_eq_dotProduct_firstFundForm_mulVec,
      inner_fderiv_eq_dotProduct_firstFundForm_mulVec, h, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]

/-- Local conformality at $p$ is equivalent to $\delta(p) \neq 0$ and
$\tilde{E} = \delta^2 E$, $\tilde{F} = \delta^2 F$, $\tilde{G} = \delta^2 G$. -/
theorem isLocalConformalAt_iff_EFG (Φ Ψ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) :
    IsLocalConformalAt Φ Ψ δ p ↔
      δ p ≠ 0 ∧
      firstFundForm Ψ p 0 0 = (δ p) ^ 2 * firstFundForm Φ p 0 0 ∧
      firstFundForm Ψ p 0 1 = (δ p) ^ 2 * firstFundForm Φ p 0 1 ∧
      firstFundForm Ψ p 1 1 = (δ p) ^ 2 * firstFundForm Φ p 1 1 := by
  rw [isLocalConformalAt_iff_firstFundForm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl⟩
  · rintro ⟨hE, hF, hG⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hE
    · simpa using hF
    · change firstFundForm Ψ p 1 0 = (δ p) ^ 2 * firstFundForm Φ p 1 0
      rw [← (firstFundForm_isSymm Ψ p).apply 1 0, ← (firstFundForm_isSymm Φ p).apply 1 0]
      exact hF
    · simpa using hG

/-- A local conformal map with constant dilation factor $\delta \equiv 1$ is a local isometry. -/
theorem isLocalConformalAt_one_iff_isLocalIsometryAt (Φ Ψ : ℝ² → ℝ³) (p : ℝ²) :
    IsLocalConformalAt Φ Ψ (fun _ ↦ 1) p ↔ IsLocalIsometryAt Φ Ψ p := by
  rw [isLocalConformalAt_iff_firstFundForm, isLocalIsometryAt_iff_firstFundForm]
  simp

/-- Two surface parametrizations $\Phi, \Psi$ are homothetically related on $U$ with nonzero
constant dilation factor $c \neq 0$ if they are locally conformal at every $p \in U$ with constant
factor $c$. -/
def IsHomotheticOn (Φ Ψ : ℝ² → ℝ³) (c : ℝ) (U : Set ℝ²) : Prop :=
  c ≠ 0 ∧ ∀ p ∈ U, IsLocalConformalAt Φ Ψ (fun _ ↦ c) p

/-- Definitional unfolding of `IsHomotheticOn`. -/
theorem isHomotheticOn_def (Φ Ψ : ℝ² → ℝ³) (c : ℝ) (U : Set ℝ²) :
    IsHomotheticOn Φ Ψ c U = (c ≠ 0 ∧ ∀ p ∈ U, IsLocalConformalAt Φ Ψ (fun _ ↦ c) p) := by rfl

/-- Under a local conformal relation at $p$, the first fundamental form determinant scales by
$\delta(p)^4$. -/
theorem firstFundForm_det_of_isLocalConformalAt {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hconf : IsLocalConformalAt Φ Ψ δ p) :
    (firstFundForm Ψ p).det = (δ p) ^ 4 * (firstFundForm Φ p).det := by
  have hI := (isLocalConformalAt_iff_firstFundForm Φ Ψ δ p).mp hconf
  rw [hI.2, Matrix.det_smul, Fintype.card_fin]
  ring

/-- Under a local conformal relation at $p$, the surface area element scales by $\delta(p)^2$. -/
theorem areaElement_of_isLocalConformalAt {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hconf : IsLocalConformalAt Φ Ψ δ p) :
    areaElement Ψ p = (δ p) ^ 2 * areaElement Φ p := by
  rw [areaElement_def, areaElement_def, firstFundForm_det_of_isLocalConformalAt hconf]
  have hpow : (δ p) ^ 4 = ((δ p) ^ 2) ^ 2 := by ring
  rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

/-- Regularity (`normalCross ≠ 0`) is preserved by a local conformal map. -/
theorem normalCross_ne_zero_of_isLocalConformalAt {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hconf : IsLocalConformalAt Φ Ψ δ p) (hnc : normalCross Φ p ≠ 0) :
    normalCross Ψ p ≠ 0 := by
  rw [← areaElement_ne_zero_iff, areaElement_of_isLocalConformalAt hconf]
  exact mul_ne_zero (pow_ne_zero 2 hconf.1) ((areaElement_ne_zero_iff Φ p).mpr hnc)

/-- Under a local conformal relation at $p$, the inverse first fundamental form scales by
$\delta(p)^{-2}$. -/
theorem invFirstFundForm_of_isLocalConformalAt {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hconf : IsLocalConformalAt Φ Ψ δ p) :
    invFirstFundForm Ψ p = ((δ p) ^ 2)⁻¹ • invFirstFundForm Φ p := by
  have hI := (isLocalConformalAt_iff_firstFundForm Φ Ψ δ p).mp hconf
  have hne : (δ p) ^ 2 ≠ 0 := pow_ne_zero 2 hI.1
  rw [invFirstFundForm_def, invFirstFundForm_def, hI.2, Matrix.inv_def, Matrix.inv_def,
    Matrix.det_smul, Matrix.adjugate_smul, Fintype.card_fin, Ring.inverse_eq_inv,
    Ring.inverse_eq_inv, smul_smul, smul_smul]
  congr 1
  by_cases hdet : (firstFundForm Φ p).det = 0
  · simp [hdet]
  · change (((δ p) ^ 2) ^ 2 * (firstFundForm Φ p).det)⁻¹ * ((δ p) ^ 2) ^ 1 =
      ((δ p) ^ 2)⁻¹ * (firstFundForm Φ p).det⁻¹
    field_simp

/-- Weight-$2$ conformal invariance of a scalar quantity: $\tilde{q} = \delta^2 q$ (Definition 2.3).
-/
def IsConformallyInvariant (q qTilde δ : ℝ) : Prop :=
  qTilde = δ ^ 2 * q

/-- Definitional unfolding of `IsConformallyInvariant`. -/
@[simp]
theorem isConformallyInvariant_iff (q qTilde δ : ℝ) :
    IsConformallyInvariant q qTilde δ ↔ qTilde = δ ^ 2 * q := by rfl

/-- Homothetic invariance of a scalar quantity with constant factor $c \notin \{0, 1\}$:
$\tilde{q} = c^2 q$ (Definition 2.3). -/
def IsHomotheticallyInvariant (q qTilde c : ℝ) : Prop :=
  c ≠ 0 ∧ c ≠ 1 ∧ qTilde = c ^ 2 * q

/-- Definitional unfolding of `IsHomotheticallyInvariant`. -/
@[simp]
theorem isHomotheticallyInvariant_iff (q qTilde c : ℝ) :
    IsHomotheticallyInvariant q qTilde c ↔ c ≠ 0 ∧ c ≠ 1 ∧ qTilde = c ^ 2 * q := by rfl

end ConformalMaps

/-! ### Osculating curves in $\mathbb{E}^3$ -/

section OsculatingCurves

/-- A space curve $\sigma : \mathbb{R} \to \mathbb{R}^3$ is an osculating curve at $s$ if its
position vector lies in the orthogonal complement of its binormal vector:
$\langle \sigma(s), \vec{b}(s) \rangle = 0$. -/
def IsOsculatingCurveAt (σ : ℝ → ℝ³) (s : ℝ) : Prop :=
  inner ℝ (σ s) (curveBinormal σ s) = 0

/-- Definitional unfolding of `IsOsculatingCurveAt`. -/
@[simp]
theorem isOsculatingCurveAt_iff (σ : ℝ → ℝ³) (s : ℝ) :
    IsOsculatingCurveAt σ s ↔ inner ℝ (σ s) (curveBinormal σ s) = 0 := by rfl

/-- A space curve $\sigma : \mathbb{R} \to \mathbb{R}^3$ is an osculating curve on $I \subseteq
\mathbb{R}$ if it is an osculating curve at every $s \in I$. -/
def IsOsculatingCurveOn (σ : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, IsOsculatingCurveAt σ s

/-- Definitional unfolding of `IsOsculatingCurveOn`. -/
@[simp]
theorem isOsculatingCurveOn_iff (σ : ℝ → ℝ³) (I : Set ℝ) :
    IsOsculatingCurveOn σ I ↔ ∀ s ∈ I, IsOsculatingCurveAt σ s := by rfl

/-- At a regular point with nonzero normal acceleration, a curve $\sigma$ is osculating at $s$ if
and only if its position vector is a linear combination $\sigma(s) = \xi \vec{t}(s) + \mu
\vec{n}(s)$ of its unit tangent and principal normal vectors. -/
theorem isOsculatingCurveAt_iff_exists_coords {σ : ℝ → ℝ³} {s : ℝ}
    (hreg : deriv σ s ≠ 0) (hacc : curveNormalAccel σ s ≠ 0) :
    IsOsculatingCurveAt σ s ↔
      ∃ ξ μ : ℝ, σ s = ξ • curveTangent σ s + μ • principalNormal σ s := by
  constructor
  · intro hosc
    rw [isOsculatingCurveAt_iff] at hosc
    refine ⟨inner ℝ (curveTangent σ s) (σ s), inner ℝ (principalNormal σ s) (σ s), ?_⟩
    let b := frenetOrthonormalBasis hreg hacc
    have hsum := b.sum_repr' (σ s)
    rw [Fin.sum_univ_three] at hsum
    simp only [b, frenetOrthonormalBasis_zero, frenetOrthonormalBasis_one,
      frenetOrthonormalBasis_two] at hsum
    rw [real_inner_comm] at hosc
    rw [hosc, zero_smul, add_zero] at hsum
    exact hsum.symm
  · rintro ⟨ξ, μ, hσ⟩
    rw [isOsculatingCurveAt_iff, hσ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_curveTangent_curveBinormal, inner_principalNormal_curveBinormal]
    ring

/-- The binormal vector is orthogonal to the velocity vector $\sigma'(s)$. -/
theorem inner_deriv_curveBinormal (σ : ℝ → ℝ³) (s : ℝ) :
    inner ℝ (deriv σ s) (curveBinormal σ s) = 0 := by
  rw [curveBinormal_eq_crossProduct_deriv, real_inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dot_self_cross,
    mul_zero]

/-- The binormal vector is orthogonal to the acceleration vector $\sigma''(s)$. -/
theorem inner_deriv_deriv_curveBinormal (σ : ℝ → ℝ³) (s : ℝ) :
    inner ℝ (deriv (deriv σ) s) (curveBinormal σ s) = 0 := by
  rw [curveBinormal_eq_crossProduct_deriv, real_inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dot_cross_self,
    mul_zero]

/-- Any curve whose position vector lies in $\mathrm{span}\{\sigma'(s), \sigma''(s)\}$ is an
osculating curve at $s$. -/
theorem isOsculatingCurveAt_of_eq_linear_comb {σ : ℝ → ℝ³} {s α β : ℝ}
    (h : σ s = α • deriv σ s + β • deriv (deriv σ) s) :
    IsOsculatingCurveAt σ s := by
  rw [isOsculatingCurveAt_iff, h, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_deriv_curveBinormal, inner_deriv_deriv_curveBinormal]
  ring

/-- If $\sigma(s) = \alpha \sigma'(s) + \beta \sigma''(s)$ at a regular point with nonzero normal
acceleration, then its Frenet-frame decomposition $\sigma(s) = \tilde{\xi} \vec{t}(s) + \tilde{\mu}
\vec{n}(s)$ has explicit coefficients
$\tilde{\xi} = \alpha \|\sigma'(s)\| + \beta \langle \sigma''(s), \sigma'(s) \rangle /
\|\sigma'(s)\|$ and $\tilde{\mu} = \beta \|\sigma'(s)\|^2 \kappa(s)$. -/
theorem eq_frenet_of_eq_linear_comb {σ : ℝ → ℝ³} {s α β : ℝ}
    (hreg : deriv σ s ≠ 0) (hacc : curveNormalAccel σ s ≠ 0)
    (h : σ s = α • deriv σ s + β • deriv (deriv σ) s) :
    σ s =
      (α * ‖deriv σ s‖ + β * (inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖)) •
        curveTangent σ s +
      (β * ‖deriv σ s‖ ^ 2 * frenetCurvature σ s) • principalNormal σ s := by
  have hnorm_ne : ‖deriv σ s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hacc_ne : ‖curveNormalAccel σ s‖ ≠ 0 := norm_ne_zero_iff.mpr hacc
  have hderiv : deriv σ s = ‖deriv σ s‖ • curveTangent σ s := by
    rw [curveTangent_def, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  have hnormal : curveNormalAccel σ s =
      (‖deriv σ s‖ ^ 2 * frenetCurvature σ s) • principalNormal σ s := by
    rw [frenetCurvature_def, principalNormal_def, smul_smul]
    have hmul : ‖deriv σ s‖ ^ 2 * ((‖deriv σ s‖ ^ 2)⁻¹ * ‖curveNormalAccel σ s‖) *
        ‖curveNormalAccel σ s‖⁻¹ = 1 := by
      field_simp
    rw [hmul, one_smul]
  have hproj : ((‖deriv σ s‖ ^ 2)⁻¹ * inner ℝ (deriv (deriv σ) s) (deriv σ s)) • deriv σ s =
      (inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖) • curveTangent σ s := by
    calc
      ((‖deriv σ s‖ ^ 2)⁻¹ * inner ℝ (deriv (deriv σ) s) (deriv σ s)) • deriv σ s
        = ((‖deriv σ s‖ ^ 2)⁻¹ * inner ℝ (deriv (deriv σ) s) (deriv σ s)) •
            (‖deriv σ s‖ • curveTangent σ s) := congrArg (_ • ·) hderiv
      _ = (((‖deriv σ s‖ ^ 2)⁻¹ * inner ℝ (deriv (deriv σ) s) (deriv σ s)) * ‖deriv σ s‖) •
            curveTangent σ s := by rw [smul_smul]
      _ = (inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖) • curveTangent σ s := by
            congr 1; field_simp
  have hdd : deriv (deriv σ) s =
      (inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖) • curveTangent σ s +
        (‖deriv σ s‖ ^ 2 * frenetCurvature σ s) • principalNormal σ s := by
    calc
      deriv (deriv σ) s
        = curveNormalAccel σ s +
            ((‖deriv σ s‖ ^ 2)⁻¹ * inner ℝ (deriv (deriv σ) s) (deriv σ s)) • deriv σ s := by
            rw [curveNormalAccel_def, smul_smul, sub_add_cancel]
      _ = (‖deriv σ s‖ ^ 2 * frenetCurvature σ s) • principalNormal σ s +
            (inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖) • curveTangent σ s := by
            rw [hnormal, hproj]
      _ = (inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖) • curveTangent σ s +
            (‖deriv σ s‖ ^ 2 * frenetCurvature σ s) • principalNormal σ s := add_comm _ _
  calc
    σ s = α • deriv σ s + β • deriv (deriv σ) s := h
    _ = α • (‖deriv σ s‖ • curveTangent σ s) +
          β • ((inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖) • curveTangent σ s +
            (‖deriv σ s‖ ^ 2 * frenetCurvature σ s) • principalNormal σ s) := by
          rw [congrArg (α • ·) hderiv, congrArg (β • ·) hdd]
    _ = (α * ‖deriv σ s‖ + β * (inner ℝ (deriv (deriv σ) s) (deriv σ s) / ‖deriv σ s‖)) •
          curveTangent σ s +
        (β * ‖deriv σ s‖ ^ 2 * frenetCurvature σ s) • principalNormal σ s := by
          rw [smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
          congr 2; ring

end OsculatingCurves

/-! ### Curves on a parametric surface -/

section SurfaceCurves

/-- The curve $\sigma(s) = \Phi(\gamma(s))$ traced on a parametric surface $\Phi : \mathbb{R}^2 \to
\mathbb{R}^3$ by a parameter-plane curve $\gamma : \mathbb{R} \to \mathbb{R}^2$. -/
def surfaceCurve (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) : ℝ → ℝ³ :=
  Φ ∘ γ

/-- Definitional unfolding of `surfaceCurve`. -/
theorem surfaceCurve_def (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) :
    surfaceCurve Φ γ = Φ ∘ γ := by rfl

/-- Pointwise evaluation of `surfaceCurve`. -/
@[simp]
theorem surfaceCurve_apply (Φ : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    surfaceCurve Φ γ s = Φ (γ s) := by rfl

/-- Smoothness of a surface curve $\sigma = \Phi \circ \gamma$. -/
theorem contDiffAt_surfaceCurve {n : WithTop ℕ∞} {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ n Φ (γ s)) (hγ : ContDiffAt ℝ n γ s) :
    ContDiffAt ℝ n (surfaceCurve Φ γ) s := by
  rw [surfaceCurve_def]
  exact hΦ.comp s hγ

/-- Derivative of the `i`-th coordinate of a differentiable parameter curve `γ : ℝ → ℝ²`. -/
theorem hasDerivAt_coord {γ : ℝ → ℝ²} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) (i : Fin 2) :
    HasDerivAt (fun t ↦ γ t i) (deriv γ s i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt

/-- Derivative of the `i`-th velocity coordinate of a `C²` parameter curve `γ : ℝ → ℝ²`. -/
theorem hasDerivAt_deriv_coord {γ : ℝ → ℝ²} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) (i : Fin 2) :
    HasDerivAt (fun t ↦ deriv γ t i) (deriv (deriv γ) s i) s := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ γ) s := hγ.fderiv_right (m := 1) (by norm_num)
  have hderiv_eq : deriv γ = fun t ↦ (ContinuousLinearMap.apply ℝ ℝ² (1 : ℝ)) (fderiv ℝ γ t) := rfl
  have hγ' : DifferentiableAt ℝ (deriv γ) s := by
    rw [hderiv_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ² (1 : ℝ)).contDiff.contDiffAt.comp s hf1).differentiableAt
      (by norm_num)
  exact hasDerivAt_coord hγ' i

/-- First derivative of a surface curve $\sigma = \Phi \circ \gamma$:
$\sigma'(s) = u'(s)\Phi_u + v'(s)\Phi_v$. -/
theorem hasDerivAt_surfaceCurve {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (γ s)) (hγ : DifferentiableAt ℝ γ s) :
    HasDerivAt (surfaceCurve Φ γ)
      (deriv γ s 0 • paramTangent Φ (γ s) 0 + deriv γ s 1 • paramTangent Φ (γ s) 1) s := by
  have hcomp := hΦ.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt
  simpa only [surfaceCurve, fderiv_apply_fin_two] using hcomp

/-- First derivative formula for $\sigma = \Phi \circ \gamma$:
$\sigma'(s) = u'(s)\Phi_u + v'(s)\Phi_v$ (`main.tex:140`). -/
theorem deriv_surfaceCurve {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (γ s)) (hγ : DifferentiableAt ℝ γ s) :
    deriv (surfaceCurve Φ γ) s =
      deriv γ s 0 • paramTangent Φ (γ s) 0 + deriv γ s 1 • paramTangent Φ (γ s) 1 :=
  (hasDerivAt_surfaceCurve hΦ hγ).deriv

/-- Squared speed of a surface curve in terms of the first fundamental form:
$\|\sigma'(s)\|^2 = E u'^2 + 2 F u' v' + G v'^2$. -/
theorem norm_deriv_surfaceCurve_sq {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (γ s)) (hγ : DifferentiableAt ℝ γ s) :
    ‖deriv (surfaceCurve Φ γ) s‖ ^ 2 =
      firstFundForm Φ (γ s) 0 0 * deriv γ s 0 ^ 2 +
        2 * firstFundForm Φ (γ s) 0 1 * deriv γ s 0 * deriv γ s 1 +
        firstFundForm Φ (γ s) 1 1 * deriv γ s 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, deriv_surfaceCurve hΦ hγ]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have hE : inner ℝ (paramTangent Φ (γ s) 0) (paramTangent Φ (γ s) 0) =
      firstFundForm Φ (γ s) 0 0 := (firstFundForm_apply Φ (γ s) 0 0).symm
  have hF : inner ℝ (paramTangent Φ (γ s) 0) (paramTangent Φ (γ s) 1) =
      firstFundForm Φ (γ s) 0 1 := (firstFundForm_apply Φ (γ s) 0 1).symm
  have hF' : inner ℝ (paramTangent Φ (γ s) 1) (paramTangent Φ (γ s) 0) =
      firstFundForm Φ (γ s) 0 1 := by
    rw [real_inner_comm, hF]
  have hG : inner ℝ (paramTangent Φ (γ s) 1) (paramTangent Φ (γ s) 1) =
      firstFundForm Φ (γ s) 1 1 := (firstFundForm_apply Φ (γ s) 1 1).symm
  rw [hE, hF, hF', hG]
  ring

/-- Under a local conformal relation at $\gamma(s)$, the speed of $\tilde{\sigma} = \Psi \circ
\gamma$ satisfies $\|\tilde{\sigma}'(s)\| = |\delta(\gamma(s))| \|\sigma'(s)\|$. -/
theorem norm_deriv_surfaceCurve_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (γ s)) (hΨ : DifferentiableAt ℝ Ψ (γ s))
    (hγ : DifferentiableAt ℝ γ s) (hconf : IsLocalConformalAt Φ Ψ δ (γ s)) :
    ‖deriv (surfaceCurve Ψ γ) s‖ = |δ (γ s)| * ‖deriv (surfaceCurve Φ γ) s‖ := by
  have hEFG := (isLocalConformalAt_iff_EFG Φ Ψ δ (γ s)).mp hconf
  have hsq : ‖deriv (surfaceCurve Ψ γ) s‖ ^ 2 =
      (|δ (γ s)| * ‖deriv (surfaceCurve Φ γ) s‖) ^ 2 := by
    rw [mul_pow, sq_abs, norm_deriv_surfaceCurve_sq hΨ hγ, norm_deriv_surfaceCurve_sq hΦ hγ,
      hEFG.2.1, hEFG.2.2.1, hEFG.2.2.2]
    ring
  nlinarith [norm_nonneg (deriv (surfaceCurve Ψ γ) s),
    mul_nonneg (abs_nonneg (δ (γ s))) (norm_nonneg (deriv (surfaceCurve Φ γ) s))]

private lemma hasDerivAt_paramTangent_along {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : DifferentiableAt ℝ γ s) (i : Fin 2) :
    HasDerivAt (fun t ↦ paramTangent Φ (γ t) i)
      (deriv γ s 0 • paramSecondDeriv Φ (γ s) 0 i +
        deriv γ s 1 • paramSecondDeriv Φ (γ s) 1 i) s := by
  have hft : HasFDerivAt (fun q ↦ paramTangent Φ q i)
      ((fderiv ℝ (fderiv ℝ Φ) (γ s)).flip (EuclideanSpace.single i 1)) (γ s) := by
    simpa only [paramTangent_def] using
      hΦ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  have hcomp := hft.comp_hasDerivAt s hγ.hasDerivAt
  have hv : deriv γ s =
      deriv γ s 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        deriv γ s 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    have hsum := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (deriv γ s)
    rw [Fin.sum_univ_two] at hsum
    simpa [EuclideanSpace.basisFun_apply] using hsum.symm
  have hval : ((fderiv ℝ (fderiv ℝ Φ) (γ s)).flip (EuclideanSpace.single i 1)) (deriv γ s) =
      deriv γ s 0 • paramSecondDeriv Φ (γ s) 0 i +
        deriv γ s 1 • paramSecondDeriv Φ (γ s) 1 i := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, ContinuousLinearMap.flip_apply,
      paramSecondDeriv_eq_fderiv_fderiv hΦ]
  exact hval ▸ hcomp

/-- Second derivative formula for a surface curve $\sigma = \Phi \circ \gamma$:
$\sigma''(s) = u''\Phi_u + v''\Phi_v + u'^2 \Phi_{uu} + 2 u' v' \Phi_{uv} + v'^2 \Phi_{vv}$
(`main.tex:142`). -/
theorem deriv_deriv_surfaceCurve {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s) :
    deriv (deriv (surfaceCurve Φ γ)) s =
      deriv (deriv γ) s 0 • paramTangent Φ (γ s) 0 +
        deriv (deriv γ) s 1 • paramTangent Φ (γ s) 1 +
        deriv γ s 0 ^ 2 • paramSecondDeriv Φ (γ s) 0 0 +
        (2 * deriv γ s 0 * deriv γ s 1) • paramSecondDeriv Φ (γ s) 0 1 +
        deriv γ s 1 ^ 2 • paramSecondDeriv Φ (γ s) 1 1 := by
  have hcont : ContinuousAt γ s := hγ.continuousAt
  have hevΦ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ Φ (γ t) :=
    hcont.eventually
      ((hΦ.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num))
  have hevγ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ γ t :=
    (hγ.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hev_eq : ∀ᶠ t in 𝓝 s, deriv (surfaceCurve Φ γ) t =
      deriv γ t 0 • paramTangent Φ (γ t) 0 + deriv γ t 1 • paramTangent Φ (γ t) 1 := by
    filter_upwards [hevΦ, hevγ] with t hΦt hγt
    exact deriv_surfaceCurve hΦt hγt
  have hγ_diff : DifferentiableAt ℝ γ s := hγ.differentiableAt (by norm_num)
  have h0 := (hasDerivAt_deriv_coord hγ 0).smul (hasDerivAt_paramTangent_along hΦ hγ_diff 0)
  have h1 := (hasDerivAt_deriv_coord hγ 1).smul (hasDerivAt_paramTangent_along hΦ hγ_diff 1)
  have hsum : HasDerivAt
      (fun t ↦ deriv γ t 0 • paramTangent Φ (γ t) 0 + deriv γ t 1 • paramTangent Φ (γ t) 1) _ s :=
    h0.add h1
  rw [Filter.EventuallyEq.deriv_eq hev_eq, hsum.deriv, paramSecondDeriv_comm hΦ 1 0]
  simp only [smul_add, smul_smul]
  module

/-- Principal normal expansion for a unit-speed surface curve (`main.tex:146`). -/
theorem principalNormal_surfaceCurve {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1) :
    principalNormal (surfaceCurve Φ γ) s =
      (frenetCurvature (surfaceCurve Φ γ) s)⁻¹ •
        (deriv (deriv γ) s 0 • paramTangent Φ (γ s) 0 +
          deriv (deriv γ) s 1 • paramTangent Φ (γ s) 1 +
          deriv γ s 0 ^ 2 • paramSecondDeriv Φ (γ s) 0 0 +
          (2 * deriv γ s 0 * deriv γ s 1) • paramSecondDeriv Φ (γ s) 0 1 +
          deriv γ s 1 ^ 2 • paramSecondDeriv Φ (γ s) 1 1) := by
  have hσ2 : ContDiffAt ℝ 2 (surfaceCurve Φ γ) s := hΦ.comp s hγ
  have hna := curveNormalAccel_of_unitSpeed hσ2 hunit
  have hfc := frenetCurvature_of_unitSpeed hσ2 hunit
  rw [principalNormal_def, hna, ← hfc, deriv_deriv_surfaceCurve hΦ hγ]

/-- Binormal vector expansion for a unit-speed surface curve (`main.tex:148-150`, with the area
element $W = \|\Phi_u \times \Phi_v\|$ on the $(u'v'' - u''v')\mathbf{N}$ term). -/
theorem curveBinormal_surfaceCurve {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1) :
    curveBinormal (surfaceCurve Φ γ) s =
      (frenetCurvature (surfaceCurve Φ γ) s)⁻¹ •
        toLp 2 (ofLp (deriv (surfaceCurve Φ γ) s) ⨯₃
          ofLp (deriv (deriv (surfaceCurve Φ γ)) s)) := by
  have hσ2 : ContDiffAt ℝ 2 (surfaceCurve Φ γ) s := hΦ.comp s hγ
  have hnorm1 : ‖deriv (surfaceCurve Φ γ) s‖ = 1 := hunit.self_of_nhds
  have hna := curveNormalAccel_of_unitSpeed hσ2 hunit
  have hfc := frenetCurvature_of_unitSpeed hσ2 hunit
  rw [curveBinormal_eq_crossProduct_deriv, norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel,
    hnorm1, one_mul, hna, ← hfc]

/-- Coordinate expansion of a unit-speed osculating curve $\sigma = \Phi \circ \gamma$ on a smooth
surface (`main.tex:168`). -/
theorem osculating_surfaceCurve_eq {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s) :
    surfaceCurve Φ γ s =
      ξ • (deriv γ s 0 • paramTangent Φ (γ s) 0 + deriv γ s 1 • paramTangent Φ (γ s) 1) +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) •
          (deriv (deriv γ) s 0 • paramTangent Φ (γ s) 0 +
            deriv (deriv γ) s 1 • paramTangent Φ (γ s) 1 +
            deriv γ s 0 ^ 2 • paramSecondDeriv Φ (γ s) 0 0 +
            (2 * deriv γ s 0 * deriv γ s 1) • paramSecondDeriv Φ (γ s) 0 1 +
            deriv γ s 1 ^ 2 • paramSecondDeriv Φ (γ s) 1 1) := by
  have hnorm1 : ‖deriv (surfaceCurve Φ γ) s‖ = 1 := hunit.self_of_nhds
  have ht : curveTangent (surfaceCurve Φ γ) s = deriv (surfaceCurve Φ γ) s := by
    rw [curveTangent_def, hnorm1, inv_one, one_smul]
  rw [hosc, ht, deriv_surfaceCurve (hΦ.differentiableAt (by norm_num))
    (hγ.differentiableAt (by norm_num)),
    principalNormal_surfaceCurve hΦ hγ hunit, smul_smul, div_eq_mul_inv]

/-- Compact velocity/acceleration form of a unit-speed osculating curve:
$\sigma(s) = \xi \sigma'(s) + (\mu / \kappa) \sigma''(s)$. -/
theorem osculating_surfaceCurve_eq_deriv {Φ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s ξ μ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hunit : ∀ᶠ t in 𝓝 s, ‖deriv (surfaceCurve Φ γ) t‖ = 1)
    (hosc : surfaceCurve Φ γ s =
      ξ • curveTangent (surfaceCurve Φ γ) s + μ • principalNormal (surfaceCurve Φ γ) s) :
    surfaceCurve Φ γ s =
      ξ • deriv (surfaceCurve Φ γ) s +
        (μ / frenetCurvature (surfaceCurve Φ γ) s) • deriv (deriv (surfaceCurve Φ γ)) s := by
  rw [deriv_surfaceCurve (hΦ.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num)),
    deriv_deriv_surfaceCurve hΦ hγ]
  exact osculating_surfaceCurve_eq hΦ hγ hunit hosc

end SurfaceCurves

end

end Papers.arxiv_1907_03597
