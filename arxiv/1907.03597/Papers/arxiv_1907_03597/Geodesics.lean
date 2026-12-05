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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conformal Image of Geodesics

Conformal geodesic shift functions, the conformal geodesic characterization theorem, invariance of
geodesics under homothetic and isometric motions, specialization to osculating curves, and
intended-domain geometric witnesses (unit cylinder, homothetically scaled cylinder, and 2D planar
inversion) for Section 4 of *Conformal image of an osculating curve on a smooth immersed surface*
(`arXiv:1907.03597v1`), proved under standard Lean axioms.

## Main declarations

- `geodesicConformalShift1`, `geodesicConformalShift2`, `geodesicConformalShift1_const`,
  `geodesicConformalShift2_const`: conformal geodesic shift functions $f_1, f_2$ and their
  vanishing under locally constant dilation factors.
- `conformal_isGeodesicAt_iff`, `conformal_isGeodesicAt_iff_shifts_zero`,
  `conformal_isGeodesicOn_iff_shifts_zero`: conformal geodesic characterization (Theorem 4.3).
- `homothetic_isGeodesicAt_iff`, `isometric_isGeodesicAt_iff`,
  `not_const_surfaceCurve_conformal_iff`, `homothetic_isGeodesicOn_iff`, `homothetic_isGeodesicOn`,
  `isometric_isGeodesicOn_iff`, `isometric_isGeodesicOn`: invariance of geodesics under
  homotheties and isometries (Corollary 4.4).
- `osculating_geodesic_conformal_iff`, `osculating_geodesic_homothetic_iff`: specializations to
  osculating curves (Section 4 Note).
- `cylinderParam`, `isLocalIsometryAt_flatPlane_cylinder`, `isGeodesicOn_flatPlane_diag`,
  `isGeodesicOn_cylinder_helix`, `isLocalConformalAt_const_smul`,
  `isGeodesicOn_scaledCylinder_helix`, `planarInversionParam`,
  `isLocalConformalAt_flatPlane_planarInversion`, `geodesicConformalShift1_planarInversion_zero`,
  `not_isGeodesicAt_planarInversion_zero`: intended-domain non-vacuity witnesses.

## Source correspondence

Corresponds to Section 4 (`main.tex:437-500`) of `arXiv:1907.03597v1`:
- Conformal shift terms (`main.tex:493`): `geodesicConformalShift1`, `geodesicConformalShift2`.
- Theorem 4.3 (`\label{thm4.3}`, `main.tex:444-494`):
  `conformal_isGeodesicAt_iff`, `conformal_isGeodesicAt_iff_shifts_zero`,
  `conformal_isGeodesicOn_iff_shifts_zero`.
- Corollary 4.4 (`\label{cor4.4}`, `main.tex:495-498`): `homothetic_isGeodesicAt_iff`,
  `isometric_isGeodesicAt_iff`, `homothetic_isGeodesicOn_iff`, `homothetic_isGeodesicOn`,
  `isometric_isGeodesicOn_iff`, `isometric_isGeodesicOn`.
- Section 4 Note (`main.tex:499`): `osculating_geodesic_conformal_iff`,
  `osculating_geodesic_homothetic_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_03597

open PaperLib.Curvilinear InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Conformal geodesic shift functions -/

section ConformalGeodesicShifts

/-- First conformal geodesic shift function
$f_1(E, F, G, \delta) = \vartheta^1_{11} u'^2 + 2 \vartheta^1_{12} u' v' + \vartheta^1_{22} v'^2$
along a parameter curve $\gamma = (u, v)$ at $s$. -/
def geodesicConformalShift1 (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (s : ℝ) : ℝ :=
  conformalChristoffelShift Φ δ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
    2 * conformalChristoffelShift Φ δ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
    conformalChristoffelShift Φ δ (γ s) 0 1 1 * deriv γ s 1 ^ 2

/-- Definitional unfolding of `geodesicConformalShift1`. -/
theorem geodesicConformalShift1_def (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    geodesicConformalShift1 Φ δ γ s =
      conformalChristoffelShift Φ δ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
        2 * conformalChristoffelShift Φ δ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
        conformalChristoffelShift Φ δ (γ s) 0 1 1 * deriv γ s 1 ^ 2 := by rfl

/-- Second conformal geodesic shift function
$f_2(E, F, G, \delta) = \vartheta^2_{11} u'^2 + 2 \vartheta^2_{12} u' v' + \vartheta^2_{22} v'^2$
along a parameter curve $\gamma = (u, v)$ at $s$. -/
def geodesicConformalShift2 (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (s : ℝ) : ℝ :=
  conformalChristoffelShift Φ δ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
    2 * conformalChristoffelShift Φ δ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
    conformalChristoffelShift Φ δ (γ s) 1 1 1 * deriv γ s 1 ^ 2

/-- Definitional unfolding of `geodesicConformalShift2`. -/
theorem geodesicConformalShift2_def (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    geodesicConformalShift2 Φ δ γ s =
      conformalChristoffelShift Φ δ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
        2 * conformalChristoffelShift Φ δ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
        conformalChristoffelShift Φ δ (γ s) 1 1 1 * deriv γ s 1 ^ 2 := by rfl

/-- The first conformal geodesic shift vanishes when the dilation factor $\delta$ is locally
constant near $\gamma(s)$. -/
theorem geodesicConformalShift1_const {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {c s : ℝ}
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c) :
    geodesicConformalShift1 Φ δ γ s = 0 := by
  rw [geodesicConformalShift1_def, conformalChristoffelShift_const hconst,
    conformalChristoffelShift_const hconst, conformalChristoffelShift_const hconst]
  ring

/-- The second conformal geodesic shift vanishes when the dilation factor $\delta$ is locally
constant near $\gamma(s)$. -/
theorem geodesicConformalShift2_const {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {c s : ℝ}
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c) :
    geodesicConformalShift2 Φ δ γ s = 0 := by
  rw [geodesicConformalShift2_def, conformalChristoffelShift_const hconst,
    conformalChristoffelShift_const hconst, conformalChristoffelShift_const hconst]
  ring

end ConformalGeodesicShifts

/-! ### Conformal image of geodesics (Theorem 4.3, Corollary 4.4, and Note) -/

section ConformalGeodesics

/-- Under a local conformal map between regular $C^2$ surface patches with differentiable dilation
factor $\delta$, the conformal image $\tilde{\sigma} = \Psi \circ \gamma$ satisfies the geodesic
equation at $s$ if and only if the shifted geodesic ODE system holds. -/
theorem conformal_isGeodesicAt_iff {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q) :
    IsGeodesicAt Ψ γ s ↔
      (deriv (deriv γ) s 0 +
        christoffelSecond Φ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
        2 * christoffelSecond Φ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
        christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 2 +
        geodesicConformalShift1 Φ δ γ s = 0) ∧
      (deriv (deriv γ) s 1 +
        christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
        2 * christoffelSecond Φ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
        christoffelSecond Φ (γ s) 1 1 1 * deriv γ s 1 ^ 2 +
        geodesicConformalShift2 Φ δ γ s = 0) := by
  have hncΨ : normalCross Ψ (γ s) ≠ 0 :=
    normalCross_ne_zero_of_isLocalConformalAt hconf.self_of_nhds hnc
  rw [isGeodesicAt_iff_ode hΨ hγ hncΨ,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf 0 0 0,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf 0 0 1,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf 0 1 1,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf 1 0 0,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf 1 0 1,
    christoffelSecond_conformal hΦ hΨ hδ hnc hconf 1 1 1,
    geodesicConformalShift1_def, geodesicConformalShift2_def]
  have h0 :
      deriv (deriv γ) s 0 +
          (christoffelSecond Φ (γ s) 0 0 0 + conformalChristoffelShift Φ δ (γ s) 0 0 0) *
            deriv γ s 0 ^ 2 +
          2 * (christoffelSecond Φ (γ s) 0 0 1 + conformalChristoffelShift Φ δ (γ s) 0 0 1) *
            deriv γ s 0 * deriv γ s 1 +
          (christoffelSecond Φ (γ s) 0 1 1 + conformalChristoffelShift Φ δ (γ s) 0 1 1) *
            deriv γ s 1 ^ 2 =
      deriv (deriv γ) s 0 +
          christoffelSecond Φ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
          2 * christoffelSecond Φ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
          christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 2 +
          (conformalChristoffelShift Φ δ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
            2 * conformalChristoffelShift Φ δ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
            conformalChristoffelShift Φ δ (γ s) 0 1 1 * deriv γ s 1 ^ 2) := by ring
  have h1 :
      deriv (deriv γ) s 1 +
          (christoffelSecond Φ (γ s) 1 0 0 + conformalChristoffelShift Φ δ (γ s) 1 0 0) *
            deriv γ s 0 ^ 2 +
          2 * (christoffelSecond Φ (γ s) 1 0 1 + conformalChristoffelShift Φ δ (γ s) 1 0 1) *
            deriv γ s 0 * deriv γ s 1 +
          (christoffelSecond Φ (γ s) 1 1 1 + conformalChristoffelShift Φ δ (γ s) 1 1 1) *
            deriv γ s 1 ^ 2 =
      deriv (deriv γ) s 1 +
          christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
          2 * christoffelSecond Φ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
          christoffelSecond Φ (γ s) 1 1 1 * deriv γ s 1 ^ 2 +
          (conformalChristoffelShift Φ δ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
            2 * conformalChristoffelShift Φ δ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
            conformalChristoffelShift Φ δ (γ s) 1 1 1 * deriv γ s 1 ^ 2) := by ring
  rw [h0, h1]

/-- When $\sigma = \Phi \circ \gamma$ is already geodesic at $s$, its conformal image
$\tilde{\sigma} = \Psi \circ \gamma$ is geodesic at $s$ if and only if both conformal geodesic
shift functions vanish at $s$. -/
theorem conformal_isGeodesicAt_iff_shifts_zero {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hgeo : IsGeodesicAt Φ γ s) :
    IsGeodesicAt Ψ γ s ↔
      geodesicConformalShift1 Φ δ γ s = 0 ∧ geodesicConformalShift2 Φ δ γ s = 0 := by
  rw [conformal_isGeodesicAt_iff hΦ hΨ hδ hγ hnc hconf]
  obtain ⟨h0, h1⟩ := (isGeodesicAt_iff_ode hΦ hγ hnc).mp hgeo
  rw [h0, h1, zero_add, zero_add]

/-- Pointwise invariance of the geodesic condition under homothetic conformal maps. -/
theorem homothetic_isGeodesicAt_iff {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {c s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0)
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q) :
    IsGeodesicAt Ψ γ s ↔ IsGeodesicAt Φ γ s := by
  have hδ : DifferentiableAt ℝ δ (γ s) :=
    (differentiableAt_const c).congr_of_eventuallyEq hconst
  rw [conformal_isGeodesicAt_iff hΦ hΨ hδ hγ hnc hconf,
    geodesicConformalShift1_const hconst, geodesicConformalShift2_const hconst,
    add_zero, add_zero, ← isGeodesicAt_iff_ode hΦ hγ hnc]

/-- Pointwise invariance of the geodesic condition under local isometries. -/
theorem isometric_isGeodesicAt_iff {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0)
    (hiso : ∀ᶠ q in 𝓝 (γ s), IsLocalIsometryAt Φ Ψ q) :
    IsGeodesicAt Ψ γ s ↔ IsGeodesicAt Φ γ s :=
  homothetic_isGeodesicAt_iff (δ := fun _ ↦ (1 : ℝ)) (c := 1) hΦ hΨ hγ hnc
    (Filter.Eventually.of_forall fun _ ↦ rfl)
    (hiso.mono fun q hq ↦ (isLocalConformalAt_one_iff_isLocalIsometryAt Φ Ψ q).mpr hq)

/-- On an open connected interval $I \subseteq \mathbb{R}$, non-constancy of a differentiable
surface curve is preserved and reflected by any local conformal map. -/
theorem not_const_surfaceCurve_conformal_iff {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hΦ : ∀ s ∈ I, DifferentiableAt ℝ Φ (γ s)) (hΨ : ∀ s ∈ I, DifferentiableAt ℝ Ψ (γ s))
    (hγ : ∀ s ∈ I, DifferentiableAt ℝ γ s)
    (hconf : ∀ s ∈ I, IsLocalConformalAt Φ Ψ δ (γ s)) :
    (¬ ∃ p : ℝ³, ∀ s ∈ I, surfaceCurve Ψ γ s = p) ↔
      (¬ ∃ p : ℝ³, ∀ s ∈ I, surfaceCurve Φ γ s = p) := by
  have hdiffΦ : DifferentiableOn ℝ (surfaceCurve Φ γ) I := fun s hs ↦ by
    rw [surfaceCurve_def]
    exact ((hΦ s hs).comp s (hγ s hs)).differentiableWithinAt
  have hdiffΨ : DifferentiableOn ℝ (surfaceCurve Ψ γ) I := fun s hs ↦ by
    rw [surfaceCurve_def]
    exact ((hΨ s hs).comp s (hγ s hs)).differentiableWithinAt
  have hderiv_iff : ∀ s ∈ I,
      deriv (surfaceCurve Ψ γ) s = 0 ↔ deriv (surfaceCurve Φ γ) s = 0 := by
    intro s hs
    have hnorm := norm_deriv_surfaceCurve_conformal (hΦ s hs) (hΨ s hs) (hγ s hs) (hconf s hs)
    have hδ : |δ (γ s)| ≠ 0 :=
      abs_ne_zero.mpr ((isLocalConformalAt_def Φ Ψ δ (γ s)).mp (hconf s hs)).1
    rw [← norm_eq_zero (a := deriv (surfaceCurve Ψ γ) s), hnorm, mul_eq_zero,
      or_iff_right hδ, norm_eq_zero]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    refine hI.exists_is_const_of_deriv_eq_zero hconn hdiffΦ fun s hs ↦ ?_
    have hev : surfaceCurve Ψ γ =ᶠ[𝓝 s] fun _ ↦ p :=
      Filter.eventually_of_mem (hI.mem_nhds hs) hp
    have h0 : deriv (surfaceCurve Ψ γ) s = 0 := by
      rw [hev.deriv_eq, deriv_const]
    exact (hderiv_iff s hs).mp h0
  · rintro ⟨p, hp⟩
    refine hI.exists_is_const_of_deriv_eq_zero hconn hdiffΨ fun s hs ↦ ?_
    have hev : surfaceCurve Φ γ =ᶠ[𝓝 s] fun _ ↦ p :=
      Filter.eventually_of_mem (hI.mem_nhds hs) hp
    have h0 : deriv (surfaceCurve Φ γ) s = 0 := by
      rw [hev.deriv_eq, deriv_const]
    exact (hderiv_iff s hs).mpr h0

/-- Global interval version of the conformal geodesic characterization: for a geodesic
$\sigma = \Phi \circ \gamma$ on an open connected interval $I$, its conformal image
$\tilde{\sigma} = \Psi \circ \gamma$ is a geodesic on $I$ if and only if both conformal shift
functions vanish everywhere on $I$. -/
theorem conformal_isGeodesicOn_iff_shifts_zero {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hΦ : ∀ s ∈ I, ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ∀ s ∈ I, ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : ∀ s ∈ I, DifferentiableAt ℝ δ (γ s)) (hγ : ∀ s ∈ I, ContDiffAt ℝ 2 γ s)
    (hnc : ∀ s ∈ I, normalCross Φ (γ s) ≠ 0)
    (hconf : ∀ s ∈ I, ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hgeo : IsGeodesicOn Φ γ I) :
    IsGeodesicOn Ψ γ I ↔
      ∀ s ∈ I, geodesicConformalShift1 Φ δ γ s = 0 ∧ geodesicConformalShift2 Φ δ γ s = 0 := by
  have hnonconst : ¬ ∃ p : ℝ³, ∀ s ∈ I, surfaceCurve Ψ γ s = p :=
    (not_const_surfaceCurve_conformal_iff hI hconn
      (fun s hs ↦ (hΦ s hs).differentiableAt (by norm_num))
      (fun s hs ↦ (hΨ s hs).differentiableAt (by norm_num))
      (fun s hs ↦ (hγ s hs).differentiableAt (by norm_num))
      (fun s hs ↦ (hconf s hs).self_of_nhds)).mpr ((isGeodesicOn_iff Φ γ I).mp hgeo).1
  rw [isGeodesicOn_iff, and_iff_right hnonconst]
  refine forall₂_congr fun s hs ↦
    conformal_isGeodesicAt_iff_shifts_zero (hΦ s hs) (hΨ s hs) (hδ s hs) (hγ s hs) (hnc s hs)
      (hconf s hs) (((isGeodesicOn_iff Φ γ I).mp hgeo).2 s hs)

/-- Bi-implication invariance of geodesics on an open connected interval under homothetic conformal
maps. -/
theorem homothetic_isGeodesicOn_iff {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {c : ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hΦ : ∀ s ∈ I, ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ∀ s ∈ I, ContDiffAt ℝ 2 Ψ (γ s))
    (hγ : ∀ s ∈ I, ContDiffAt ℝ 2 γ s) (hnc : ∀ s ∈ I, normalCross Φ (γ s) ≠ 0)
    (hconst : ∀ s ∈ I, ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ s ∈ I, ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q) :
    IsGeodesicOn Ψ γ I ↔ IsGeodesicOn Φ γ I := by
  rw [isGeodesicOn_iff, isGeodesicOn_iff]
  refine and_congr ?_ ?_
  · exact not_const_surfaceCurve_conformal_iff hI hconn
      (fun s hs ↦ (hΦ s hs).differentiableAt (by norm_num))
      (fun s hs ↦ (hΨ s hs).differentiableAt (by norm_num))
      (fun s hs ↦ (hγ s hs).differentiableAt (by norm_num))
      (fun s hs ↦ (hconf s hs).self_of_nhds)
  · refine forall₂_congr fun s hs ↦
      homothetic_isGeodesicAt_iff (hΦ s hs) (hΨ s hs) (hγ s hs) (hnc s hs) (hconst s hs)
        (hconf s hs)

/-- A geodesic on an open connected interval maps to a geodesic under any homothetic conformal
map. -/
theorem homothetic_isGeodesicOn {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {c : ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hΦ : ∀ s ∈ I, ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ∀ s ∈ I, ContDiffAt ℝ 2 Ψ (γ s))
    (hγ : ∀ s ∈ I, ContDiffAt ℝ 2 γ s) (hnc : ∀ s ∈ I, normalCross Φ (γ s) ≠ 0)
    (hconst : ∀ s ∈ I, ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ s ∈ I, ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q)
    (hgeo : IsGeodesicOn Φ γ I) :
    IsGeodesicOn Ψ γ I :=
  (homothetic_isGeodesicOn_iff hI hconn hΦ hΨ hγ hnc hconst hconf).mpr hgeo

/-- Bi-implication invariance of geodesics on an open connected interval under local isometries. -/
theorem isometric_isGeodesicOn_iff {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hΦ : ∀ s ∈ I, ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ∀ s ∈ I, ContDiffAt ℝ 2 Ψ (γ s))
    (hγ : ∀ s ∈ I, ContDiffAt ℝ 2 γ s) (hnc : ∀ s ∈ I, normalCross Φ (γ s) ≠ 0)
    (hiso : ∀ s ∈ I, ∀ᶠ q in 𝓝 (γ s), IsLocalIsometryAt Φ Ψ q) :
    IsGeodesicOn Ψ γ I ↔ IsGeodesicOn Φ γ I :=
  homothetic_isGeodesicOn_iff (δ := fun _ ↦ (1 : ℝ)) (c := 1) hI hconn hΦ hΨ hγ hnc
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
    (fun s hs ↦ (hiso s hs).mono fun q hq ↦
      (isLocalConformalAt_one_iff_isLocalIsometryAt Φ Ψ q).mpr hq)

/-- A geodesic on an open connected interval maps to a geodesic under any local isometry. -/
theorem isometric_isGeodesicOn {Φ Ψ : ℝ² → ℝ³} {γ : ℝ → ℝ²}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hΦ : ∀ s ∈ I, ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ∀ s ∈ I, ContDiffAt ℝ 2 Ψ (γ s))
    (hγ : ∀ s ∈ I, ContDiffAt ℝ 2 γ s) (hnc : ∀ s ∈ I, normalCross Φ (γ s) ≠ 0)
    (hiso : ∀ s ∈ I, ∀ᶠ q in 𝓝 (γ s), IsLocalIsometryAt Φ Ψ q)
    (hgeo : IsGeodesicOn Φ γ I) :
    IsGeodesicOn Ψ γ I :=
  (isometric_isGeodesicOn_iff hI hconn hΦ hΨ hγ hnc hiso).mpr hgeo

/-- Specialization of the conformal geodesic characterization to osculating surface curves. -/
theorem osculating_geodesic_conformal_iff {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s))
    (hδ : DifferentiableAt ℝ δ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q) :
    (IsOsculatingCurveAt (surfaceCurve Φ γ) s ∧ IsGeodesicAt Ψ γ s) ↔
      IsOsculatingCurveAt (surfaceCurve Φ γ) s ∧
        (deriv (deriv γ) s 0 +
          christoffelSecond Φ (γ s) 0 0 0 * deriv γ s 0 ^ 2 +
          2 * christoffelSecond Φ (γ s) 0 0 1 * deriv γ s 0 * deriv γ s 1 +
          christoffelSecond Φ (γ s) 0 1 1 * deriv γ s 1 ^ 2 +
          geodesicConformalShift1 Φ δ γ s = 0) ∧
        (deriv (deriv γ) s 1 +
          christoffelSecond Φ (γ s) 1 0 0 * deriv γ s 0 ^ 2 +
          2 * christoffelSecond Φ (γ s) 1 0 1 * deriv γ s 0 * deriv γ s 1 +
          christoffelSecond Φ (γ s) 1 1 1 * deriv γ s 1 ^ 2 +
          geodesicConformalShift2 Φ δ γ s = 0) :=
  and_congr_right fun _ ↦ conformal_isGeodesicAt_iff hΦ hΨ hδ hγ hnc hconf

/-- Specialization of homothetic geodesic invariance to osculating surface curves. -/
theorem osculating_geodesic_homothetic_iff {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {γ : ℝ → ℝ²} {c s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (γ s)) (hΨ : ContDiffAt ℝ 2 Ψ (γ s)) (hγ : ContDiffAt ℝ 2 γ s)
    (hnc : normalCross Φ (γ s) ≠ 0)
    (hconst : ∀ᶠ q in 𝓝 (γ s), δ q = c)
    (hconf : ∀ᶠ q in 𝓝 (γ s), IsLocalConformalAt Φ Ψ δ q) :
    (IsOsculatingCurveAt (surfaceCurve Φ γ) s ∧ IsGeodesicAt Ψ γ s) ↔
      (IsOsculatingCurveAt (surfaceCurve Φ γ) s ∧ IsGeodesicAt Φ γ s) :=
  and_congr_right fun _ ↦ homothetic_isGeodesicAt_iff hΦ hΨ hγ hnc hconst hconf

end ConformalGeodesics

/-! ### Intended-domain non-vacuity witnesses -/

section GeodesicWitnesses

/-- Standard unit circular cylinder parametrization $(u, v) \mapsto (\cos u, \sin u, v)$. -/
def cylinderParam (p : ℝ²) : ℝ³ :=
  toLp 2 ![Real.cos (p 0), Real.sin (p 0), p 1]

/-- Definitional unfolding of `cylinderParam`. -/
theorem cylinderParam_def (p : ℝ²) :
    cylinderParam p = toLp 2 ![Real.cos (p 0), Real.sin (p 0), p 1] := by rfl

private lemma flatPlaneParam_eq_sum :
    flatPlaneParam = fun p : ℝ² ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) p •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  funext p
  ext k
  fin_cases k <;> simp [flatPlaneParam_def]

private lemma contDiff_flatPlaneParam : ContDiff ℝ 2 flatPlaneParam := by
  rw [flatPlaneParam_eq_sum]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const)

private lemma hasFDerivAt_flatPlaneParam (p : ℝ²) :
    HasFDerivAt flatPlaneParam
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) p := by
  rw [flatPlaneParam_eq_sum]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const _).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const _)

private lemma fderiv_flatPlaneParam_apply (p h : ℝ²) :
    fderiv ℝ flatPlaneParam p h = flatPlaneParam h := by
  rw [(hasFDerivAt_flatPlaneParam p).fderiv]
  ext k
  fin_cases k <;> simp [flatPlaneParam_def]

private lemma inner_flatPlaneParam (a b : ℝ²) :
    inner ℝ (flatPlaneParam a) (flatPlaneParam b) = inner ℝ a b := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, flatPlaneParam_def, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two]

private lemma firstFundForm_flatPlaneParam (p : ℝ²) :
    firstFundForm flatPlaneParam p = 1 := by
  ext i j
  rw [firstFundForm_apply, paramTangent_def, paramTangent_def, fderiv_flatPlaneParam_apply,
    fderiv_flatPlaneParam_apply, inner_flatPlaneParam]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single]

private lemma normalCross_flatPlaneParam_ne_zero (p : ℝ²) :
    normalCross flatPlaneParam p ≠ 0 :=
  (areaElement_ne_zero_iff flatPlaneParam p).mp (by simp)

private lemma cylinderParam_eq_sum :
    cylinderParam = fun p : ℝ² ↦
      Real.cos (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) p) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) p) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) p •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext p
  ext k
  fin_cases k <;> simp [cylinderParam_def]

private lemma contDiff_cylinderParam : ContDiff ℝ 2 cylinderParam := by
  rw [cylinderParam_eq_sum]
  have hP0 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hP1 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (((Real.contDiff_cos.comp hP0).smul contDiff_const).add
    ((Real.contDiff_sin.comp hP0).smul contDiff_const)).add (hP1.smul contDiff_const)

private lemma hasFDerivAt_cylinderParam (p : ℝ²) :
    HasFDerivAt cylinderParam
      (((-Real.sin (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        ((Real.cos (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) p := by
  rw [cylinderParam_eq_sum]
  have hcos : HasFDerivAt (fun q : ℝ² ↦ Real.cos (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q))
      ((-Real.sin (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hsin : HasFDerivAt (fun q : ℝ² ↦ Real.sin (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q))
      ((Real.cos (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  exact ((hcos.smul_const _).add (hsin.smul_const _)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const _)

private lemma paramTangent_cylinderParam_zero (p : ℝ²) :
    paramTangent cylinderParam p 0 = toLp 2 ![-Real.sin (p 0), Real.cos (p 0), 0] := by
  rw [paramTangent_def, (hasFDerivAt_cylinderParam p).fderiv]
  ext k
  fin_cases k <;> simp

private lemma paramTangent_cylinderParam_one (p : ℝ²) :
    paramTangent cylinderParam p 1 = toLp 2 ![0, 0, 1] := by
  rw [paramTangent_def, (hasFDerivAt_cylinderParam p).fderiv]
  ext k
  fin_cases k <;> simp

private lemma firstFundForm_cylinderParam (p : ℝ²) :
    firstFundForm cylinderParam p = 1 := by
  have h00 : firstFundForm cylinderParam p 0 0 = 1 := by
    rw [firstFundForm_apply, paramTangent_cylinderParam_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hsin : (-Real.sin (p 0)) * (-Real.sin (p 0)) +
        Real.cos (p 0) * Real.cos (p 0) + 0 * 0 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (p 0)]
    simpa [dotProduct, Fin.sum_univ_three] using hsin
  have h01 : firstFundForm cylinderParam p 0 1 = 0 := by
    rw [firstFundForm_apply, paramTangent_cylinderParam_zero, paramTangent_cylinderParam_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, Fin.sum_univ_three]
  have h10 : firstFundForm cylinderParam p 1 0 = 0 := by
    rw [← (firstFundForm_isSymm cylinderParam p).apply 1 0, h01]
  have h11 : firstFundForm cylinderParam p 1 1 = 1 := by
    rw [firstFundForm_apply, paramTangent_cylinderParam_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma normalCross_cylinderParam_ne_zero (p : ℝ²) :
    normalCross cylinderParam p ≠ 0 := by
  rw [← firstFundForm_det_pos_iff, firstFundForm_cylinderParam, Matrix.det_one]
  norm_num

/-- Rolling the flat plane onto the unit circular cylinder is a local isometry everywhere. -/
theorem isLocalIsometryAt_flatPlane_cylinder (p : ℝ²) :
    IsLocalIsometryAt flatPlaneParam cylinderParam p := by
  rw [isLocalIsometryAt_iff_firstFundForm, firstFundForm_cylinderParam,
    firstFundForm_flatPlaneParam]

private lemma diagCurve_eq_smul :
    (fun s : ℝ ↦ (toLp 2 ![s, s] : ℝ²)) = fun s : ℝ ↦ s • (toLp 2 ![1, 1] : ℝ²) := by
  funext s
  ext k
  fin_cases k <;> simp

private lemma contDiff_diagCurve : ContDiff ℝ 2 (fun s : ℝ ↦ (toLp 2 ![s, s] : ℝ²)) := by
  rw [diagCurve_eq_smul]
  exact contDiff_id.smul contDiff_const

private lemma deriv_diagCurve :
    deriv (fun s : ℝ ↦ (toLp 2 ![s, s] : ℝ²)) = fun _ ↦ (toLp 2 ![1, 1] : ℝ²) := by
  rw [diagCurve_eq_smul]
  funext s
  have h : HasDerivAt (fun t : ℝ ↦ t • (toLp 2 ![1, 1] : ℝ²)) (toLp 2 ![1, 1] : ℝ²) s := by
    simpa using (hasDerivAt_id s).smul_const (toLp 2 ![1, 1] : ℝ²)
  exact h.deriv

/-- Witness 1a: the diagonal line $s \mapsto (s, s, 0)$ is a geodesic on the flat plane. -/
theorem isGeodesicOn_flatPlane_diag :
    IsGeodesicOn flatPlaneParam (fun s ↦ toLp 2 ![s, s]) univ := by
  rw [isGeodesicOn_iff]
  refine ⟨?_, fun s _ ↦ ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := congrArg (fun v : ℝ³ ↦ v 0) (hc 0 (mem_univ 0))
    have h1 := congrArg (fun v : ℝ³ ↦ v 0) (hc 1 (mem_univ 1))
    simp [surfaceCurve_apply, flatPlaneParam_def] at h0 h1
    linarith
  · rw [isGeodesicAt_iff_ode contDiff_flatPlaneParam.contDiffAt contDiff_diagCurve.contDiffAt
      (normalCross_flatPlaneParam_ne_zero _)]
    simp [deriv_diagCurve]

/-- Witness 1b: the circular helix $s \mapsto (\cos s, \sin s, s)$ is a geodesic on the unit
circular cylinder, obtained from the flat diagonal line via `isometric_isGeodesicOn`. -/
theorem isGeodesicOn_cylinder_helix :
    IsGeodesicOn cylinderParam (fun s ↦ toLp 2 ![s, s]) univ :=
  isometric_isGeodesicOn isOpen_univ isPreconnected_univ
    (fun _ _ ↦ contDiff_flatPlaneParam.contDiffAt)
    (fun _ _ ↦ contDiff_cylinderParam.contDiffAt)
    (fun _ _ ↦ contDiff_diagCurve.contDiffAt)
    (fun _ _ ↦ normalCross_flatPlaneParam_ne_zero _)
    (fun _ _ ↦ Filter.Eventually.of_forall isLocalIsometryAt_flatPlane_cylinder)
    isGeodesicOn_flatPlane_diag

/-- Scaling any differentiable surface parametrization by a nonzero constant $c \neq 0$ produces a
local conformal map with constant dilation factor $c$. -/
theorem isLocalConformalAt_const_smul {Φ : ℝ² → ℝ³} {c : ℝ} {p : ℝ²}
    (hΦ : DifferentiableAt ℝ Φ p) (hc : c ≠ 0) :
    IsLocalConformalAt Φ (fun q ↦ c • Φ q) (fun _ ↦ c) p := by
  rw [isLocalConformalAt_def]
  refine ⟨hc, fun x₁ x₂ ↦ ?_⟩
  have hf : fderiv ℝ (fun q ↦ c • Φ q) p = c • fderiv ℝ Φ p :=
    (hΦ.hasFDerivAt.const_smul c).fderiv
  rw [hf, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Witness 2: scaling the unit cylinder by $c = 2$ is a homothetic conformal map preserving the
helical geodesic, via `homothetic_isGeodesicOn`. -/
theorem isGeodesicOn_scaledCylinder_helix :
    IsGeodesicOn (fun p ↦ (2 : ℝ) • cylinderParam p) (fun s ↦ toLp 2 ![s, s]) univ :=
  homothetic_isGeodesicOn (δ := fun _ ↦ (2 : ℝ)) (c := 2) isOpen_univ isPreconnected_univ
    (fun _ _ ↦ contDiff_cylinderParam.contDiffAt)
    (fun _ _ ↦ (contDiff_const_smul (2 : ℝ) |>.comp contDiff_cylinderParam).contDiffAt)
    (fun _ _ ↦ contDiff_diagCurve.contDiffAt)
    (fun _ _ ↦ normalCross_cylinderParam_ne_zero _)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
    (fun _ _ ↦ Filter.Eventually.of_forall fun q ↦
      isLocalConformalAt_const_smul (contDiff_cylinderParam.differentiable (by norm_num) q)
        (by norm_num))
    isGeodesicOn_cylinder_helix

/-- Planar inversion parametrization $p \mapsto \|p\|^{-2} (p_0, p_1, 0)$ in $\mathbb{R}^3$. -/
def planarInversionParam (p : ℝ²) : ℝ³ :=
  (‖p‖ ^ 2)⁻¹ • flatPlaneParam p

/-- Definitional unfolding of `planarInversionParam`. -/
theorem planarInversionParam_def (p : ℝ²) :
    planarInversionParam p = (‖p‖ ^ 2)⁻¹ • flatPlaneParam p := by rfl

private lemma hasFDerivAt_norm_sq (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ ‖q‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p := by
  have h := (hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)
  rw [show (fun t : ℝ² ↦ inner ℝ (id t) (id t)) = fun q : ℝ² ↦ ‖q‖ ^ 2 by
    funext q; exact real_inner_self_eq_norm_sq q] at h
  refine h.congr_fderiv ?_
  ext v
  change inner ℝ p v + inner ℝ v p = (2 : ℝ) * inner ℝ p v
  rw [real_inner_comm v p]
  ring

private lemma hasFDerivAt_inv_norm_sq {p : ℝ²} (hp : p ≠ 0) :
    HasFDerivAt (fun q : ℝ² ↦ (‖q‖ ^ 2)⁻¹)
      ((-((‖p‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ p) p := by
  have hne : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hcomp := (hasDerivAt_inv hne).comp_hasFDerivAt p (hasFDerivAt_norm_sq p)
  rw [show (fun y : ℝ ↦ y⁻¹) ∘ (fun q : ℝ² ↦ ‖q‖ ^ 2) = fun q : ℝ² ↦ (‖q‖ ^ 2)⁻¹ from rfl]
    at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  change (-((‖p‖ ^ 2) ^ 2)⁻¹) * ((2 : ℝ) * inner ℝ p v) =
    (-((‖p‖ ^ 2) ^ 2)⁻¹ * 2) * inner ℝ p v
  ring

private lemma contDiffAt_planarInversionParam {p : ℝ²} (hp : p ≠ 0) :
    ContDiffAt ℝ 2 planarInversionParam p := by
  have hsq : ContDiffAt ℝ 2 (fun q : ℝ² ↦ ‖q‖ ^ 2) p := by
    have hfun : (fun q : ℝ² ↦ ‖q‖ ^ 2) = fun q : ℝ² ↦ inner ℝ q q := by
      funext q; exact (real_inner_self_eq_norm_sq q).symm
    rw [hfun]
    exact (contDiff_id.inner ℝ contDiff_id).contDiffAt
  have hne : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hfun : planarInversionParam = fun q ↦ (‖q‖ ^ 2)⁻¹ • flatPlaneParam q := by
    funext q; exact planarInversionParam_def q
  rw [hfun]
  exact (hsq.inv hne).smul contDiff_flatPlaneParam.contDiffAt

/-- Planar inversion on $\mathbb{R}^2 \setminus \{0\}$ is a non-homothetic local conformal map from
`flatPlaneParam` with dilation factor $\delta(p) = \|p\|^{-2}$. -/
theorem isLocalConformalAt_flatPlane_planarInversion {p : ℝ²} (hp : p ≠ 0) :
    IsLocalConformalAt flatPlaneParam planarInversionParam (fun q ↦ (‖q‖ ^ 2)⁻¹) p := by
  have hne : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hfp : ‖flatPlaneParam p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_flatPlaneParam, real_inner_self_eq_norm_sq]
  have hf : HasFDerivAt planarInversionParam
      ((‖p‖ ^ 2)⁻¹ • fderiv ℝ flatPlaneParam p +
        ((-((‖p‖ ^ 2) ^ 2)⁻¹ * 2) • innerSL ℝ p).smulRight (flatPlaneParam p)) p := by
    have hfun : planarInversionParam = fun q ↦ (‖q‖ ^ 2)⁻¹ • flatPlaneParam q := by
      funext q; exact planarInversionParam_def q
    rw [hfun]
    exact (hasFDerivAt_inv_norm_sq hp).smul
      (contDiff_flatPlaneParam.differentiable (by norm_num) p).hasFDerivAt
  rw [isLocalConformalAt_def]
  refine ⟨inv_ne_zero hne, fun x₁ x₂ ↦ ?_⟩
  rw [hf.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, fderiv_flatPlaneParam_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_flatPlaneParam, real_inner_self_eq_norm_sq, real_inner_comm x₁ p]
  rw [hfp, ← inv_pow]
  have hr : ‖p‖ ^ 2 * (‖p‖ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (4 * ((‖p‖ ^ 2)⁻¹) ^ 3 * inner ℝ x₁ p * inner ℝ p x₂) * hr

private lemma shiftLine_eq :
    (fun s : ℝ ↦ (toLp 2 ![1 + s, 0] : ℝ²)) =
      fun s : ℝ ↦ (toLp 2 ![1, 0] : ℝ²) + s • (toLp 2 ![1, 0] : ℝ²) := by
  funext s
  ext k
  fin_cases k <;> simp

private lemma contDiff_shiftLine : ContDiff ℝ 2 (fun s : ℝ ↦ (toLp 2 ![1 + s, 0] : ℝ²)) := by
  rw [shiftLine_eq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma deriv_shiftLine :
    deriv (fun s : ℝ ↦ (toLp 2 ![1 + s, 0] : ℝ²)) = fun _ ↦ (toLp 2 ![1, 0] : ℝ²) := by
  rw [shiftLine_eq]
  funext s
  have h : HasDerivAt (fun t : ℝ ↦ (toLp 2 ![1, 0] : ℝ²) + t • (toLp 2 ![1, 0] : ℝ²))
      (toLp 2 ![1, 0] : ℝ²) s := by
    simpa using ((hasDerivAt_id s).smul_const (toLp 2 ![1, 0] : ℝ²)).const_add
      (toLp 2 ![1, 0] : ℝ²)
  exact h.deriv

/-- Witness 3a: for 2D planar inversion along $\gamma(s) = (1 + s, 0)$ at $s = 0$, the first
conformal geodesic shift equals $-2 \neq 0$. -/
theorem geodesicConformalShift1_planarInversion_zero :
    geodesicConformalShift1 flatPlaneParam (fun q ↦ (‖q‖ ^ 2)⁻¹)
      (fun s ↦ toLp 2 ![1 + s, 0]) 0 = -2 := by
  set p₀ : ℝ² := toLp 2 ![1, 0]
  have hp₀ : p₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : ℝ² ↦ v 0) h
    simp [p₀] at h0
  have hnorm : ‖p₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [p₀, dotProduct, Fin.sum_univ_two]
  have hpd0 : partialDeriv 0 (fun q : ℝ² ↦ (‖q‖ ^ 2)⁻¹) p₀ = -2 := by
    rw [partialDeriv_eq_fderiv, (hasFDerivAt_inv_norm_sq hp₀).fderiv]
    simp [p₀, hnorm, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  have hγ0 : (toLp 2 ![1 + (0 : ℝ), 0] : ℝ²) = p₀ := by
    ext k; fin_cases k <;> simp [p₀]
  rw [geodesicConformalShift1_def, hγ0, deriv_shiftLine]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero]
  rw [conformalChristoffelShift_000 (normalCross_flatPlaneParam_ne_zero p₀),
    firstFundForm_flatPlaneParam, areaElement_flatPlaneParam, hnorm, hpd0]
  norm_num

/-- Witness 3b: the line $\gamma(s) = (1 + s, 0)$ is a geodesic on the flat plane at $s = 0$,
while its non-homothetic conformal image under 2D planar inversion fails to be a geodesic at
$s = 0$ because its first conformal geodesic shift is nonzero. -/
theorem not_isGeodesicAt_planarInversion_zero :
    IsGeodesicAt flatPlaneParam (fun s ↦ toLp 2 ![1 + s, 0]) 0 ∧
      ¬ IsGeodesicAt planarInversionParam (fun s ↦ toLp 2 ![1 + s, 0]) 0 := by
  set γ : ℝ → ℝ² := fun s ↦ toLp 2 ![1 + s, 0]
  have hγ0_ne : γ 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : ℝ² ↦ v 0) h
    simp [γ] at h0
  have hgeo : IsGeodesicAt flatPlaneParam γ 0 := by
    rw [isGeodesicAt_iff_ode contDiff_flatPlaneParam.contDiffAt contDiff_shiftLine.contDiffAt
      (normalCross_flatPlaneParam_ne_zero _)]
    simp [deriv_shiftLine]
  refine ⟨hgeo, ?_⟩
  have hconf : ∀ᶠ q in 𝓝 (γ 0),
      IsLocalConformalAt flatPlaneParam planarInversionParam (fun q ↦ (‖q‖ ^ 2)⁻¹) q :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hγ0_ne) fun q hq ↦
      isLocalConformalAt_flatPlane_planarInversion hq
  rw [conformal_isGeodesicAt_iff_shifts_zero contDiff_flatPlaneParam.contDiffAt
    (contDiffAt_planarInversionParam hγ0_ne) (hasFDerivAt_inv_norm_sq hγ0_ne).differentiableAt
    contDiff_shiftLine.contDiffAt (normalCross_flatPlaneParam_ne_zero _) hconf hgeo]
  intro h
  have hsh := geodesicConformalShift1_planarInversion_zero
  linarith [h.1]

end GeodesicWitnesses

end

end Papers.arxiv_1907_03597
