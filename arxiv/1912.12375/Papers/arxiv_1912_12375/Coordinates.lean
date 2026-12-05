module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Dods and Corey Shanbrom,
   "Self-similarity in the Kepler-Heisenberg problem", arXiv:1912.12375v2
   (https://arxiv.org/abs/1912.12375v2), J. Nonlinear Sci. 31 (2021),
   DOI: 10.1007/s00332-021-09709-1. Original work copyright (c) 2019-2021 Victor Dods and
   Corey Shanbrom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1912_12375.System

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adapted Canonical Coordinates for the Kepler-Heisenberg Problem

Formalization of the adapted Darboux coordinates $(s, \theta, u, p_s, p_\theta, p_u)$, the inverse
coordinate chart, symmetry transformation laws, continuous angular lifting along off-$z$-axis
orbits, the Hamiltonian in adapted coordinates, and the resulting coordinate differential equations
from Section 3 and Section 5.1 of Victor Dods and Corey Shanbrom, *Self-similarity in the
Kepler-Heisenberg problem* (`arXiv:1912.12375v2`).

## Main declarations

- **Adapted coordinates**: `coordS`, `coordU`, `coordPs`, `coordPtheta`, `coordPu`,
  `coordThetaPrincipal`, `coordThetaCircle`, with trigonometric/exponential identities on
  `offZAxisDomain` and `puncturedDomain`.
- **Inverse chart and Darboux property**: `chartToPhaseSpace`, `chartMap`, `contDiffOn_chartMap`,
  `sympForm_fderiv_chartMap`, coordinate recovery lemmas (`coordS_chartToPhaseSpace` through
  `sin_coordThetaPrincipal_chartToPhaseSpace`), and `chartToPhaseSpace_eq_self`.
- **Symmetry actions**: invariance and shift laws under `zAxisRotation` and `carnotDilation`.
- **Continuous angle lift**: `coordThetaDot`, `angleLift`, `hasDerivAt_angleLift`,
  `angleLift_eq_polar`, `coordThetaCircle_angleLift`, `chartToPhaseSpace_angleLift`,
  `angleLift_sub_eq_of_zAxisRotation`, and `zAxisRotation_angleLift_polar`.
- **Hamiltonian and ODEs**: `coordMatrix`, `coordQuadraticForm`, `keplerHeisenbergH_eq_coordForm`,
  `propCoordHLiteral`, `propCoordH_literal_counterexample`, `coordThetaDot_eq`,
  `hasDerivAt_coordS`, `hasDerivAt_coordU`, `hasDerivAt_coordPs`, `hasDerivAt_coordPtheta`, and
  `hasDerivAt_coordPu`.

## Source correspondence

Read against `self_sim_jnls_revision.tex`:
- Section 3 (lines 225–235): `coordS`, `coordU`, `coordPs`, `coordPtheta`, `coordPu`,
  `coordThetaPrincipal`, `coordThetaCircle`, and basic identities.
- Section 3, Proposition 3.1 (lines 240–247): `chartToPhaseSpace`, `chartMap`,
  `sympForm_fderiv_chartMap`, and transformation laws under `zAxisRotation` and `carnotDilation`.
- Section 3, Proposition 3.2 (lines 249–263): `coordMatrix`, `coordQuadraticForm`,
  `keplerHeisenbergH_eq_coordForm`, and `propCoordHLiteral`.
- Section 5.1 (lines 583–625): `angleLift`, `coordThetaDot_eq`, `hasDerivAt_coordS`,
  `hasDerivAt_coordU`, and `hasDerivAt_coordPu`.

## Implementation notes

In `self_sim_jnls_revision.tex` (Proposition 3.2, lines 252–262), the displayed formula places
the factor $1/2$ inside the parentheses in front of the quadratic form only (giving
`propCoordHLiteral` rather than `keplerHeisenbergH_eq_coordForm`), whereas the subsequent
calculations in Section 5.1 use the intended $-1/(8\pi)$ normalization. See
`propCoordH_literal_counterexample` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_1912_12375

private lemma configSpace_inner (u v : ConfigSpace) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring

private lemma offZAxis_pos_facts {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    0 < planarRadiusSq z.1 ∧ 0 < koranyiNormFourth z.1 ∧
      Real.sqrt (koranyiNormFourth z.1) ^ 2 = koranyiNormFourth z.1 := by
  have hR : 0 < planarRadiusSq z.1 :=
    (planarRadiusSq_pos_iff z.1).2 ((mem_offZAxisDomain_iff z).1 hz)
  have hμ : 0 < koranyiNormFourth z.1 :=
    (koranyiNormFourth_pos_iff z.1).2 (offZAxisDomain_subset_puncturedDomain hz)
  exact ⟨hR, hμ, Real.sq_sqrt hμ.le⟩

/-! ### Adapted coordinates on `offZAxisDomain` -/

/-- Logarithmic Korányi radial coordinate $s = \frac{1}{4}\log((x^2 + y^2)^2 + 16 z^2)$. -/
def coordS (z : PhaseSpace) : ℝ := (1 / 4 : ℝ) * Real.log (koranyiNormFourth z.1)

/-- Unfolding `coordS`. -/
theorem coordS_def (z : PhaseSpace) :
    coordS z = (1 / 4 : ℝ) * Real.log (koranyiNormFourth z.1) := rfl

/-- Inclination angle coordinate $u = \arctan(4 z / (x^2 + y^2)) \in (-\pi/2, \pi/2)$. -/
def coordU (z : PhaseSpace) : ℝ := Real.arctan (4 * z.1 2 / planarRadiusSq z.1)

/-- Unfolding `coordU`. -/
theorem coordU_def (z : PhaseSpace) :
    coordU z = Real.arctan (4 * z.1 2 / planarRadiusSq z.1) := rfl

/-- Conjugate momentum $p_s = J = x p_x + y p_y + 2 z p_z$ to `coordS`. -/
def coordPs (z : PhaseSpace) : ℝ := dilMom z

/-- Unfolding `coordPs`. -/
theorem coordPs_def (z : PhaseSpace) : coordPs z = dilMom z := rfl

/-- Conjugate momentum $p_\theta = x p_y - y p_x$ to the polar angle. -/
def coordPtheta (z : PhaseSpace) : ℝ := angMom z

/-- Unfolding `coordPtheta`. -/
theorem coordPtheta_def (z : PhaseSpace) : coordPtheta z = angMom z := rfl

/-- Conjugate momentum $p_u = \frac{1}{4} p_z R - 2 z \frac{x p_x + y p_y}{R}$ to `coordU`. -/
def coordPu (z : PhaseSpace) : ℝ :=
  (1 / 4 : ℝ) * z.2 2 * planarRadiusSq z.1 -
    2 * z.1 2 * (z.1 0 * z.2 0 + z.1 1 * z.2 1) / planarRadiusSq z.1

/-- Unfolding `coordPu`. -/
theorem coordPu_def (z : PhaseSpace) :
    coordPu z =
      (1 / 4 : ℝ) * z.2 2 * planarRadiusSq z.1 -
        2 * z.1 2 * (z.1 0 * z.2 0 + z.1 1 * z.2 1) / planarRadiusSq z.1 := rfl

/-- Principal polar angle $\theta_{\mathrm{prin}} = \arg(x + i y) \in (-\pi, \pi]$. -/
def coordThetaPrincipal (z : PhaseSpace) : ℝ := Complex.arg (z.1 0 + z.1 1 * Complex.I)

/-- Unfolding `coordThetaPrincipal`. -/
theorem coordThetaPrincipal_def (z : PhaseSpace) :
    coordThetaPrincipal z = Complex.arg (z.1 0 + z.1 1 * Complex.I) := rfl

/-- Circle-valued polar angle $\theta \in \mathbb{R} / 2\pi \mathbb{Z}$. -/
def coordThetaCircle (z : PhaseSpace) : Real.Angle := (coordThetaPrincipal z : Real.Angle)

/-- Unfolding `coordThetaCircle`. -/
theorem coordThetaCircle_def (z : PhaseSpace) :
    coordThetaCircle z = (coordThetaPrincipal z : Real.Angle) := rfl

/-- `coordU z` always lies in the open interval $(-\pi/2, \pi/2)$. -/
theorem coordU_mem_Ioo (z : PhaseSpace) :
    coordU z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- $\cos(u) > 0$ everywhere. -/
theorem cos_coordU_pos (z : PhaseSpace) : 0 < Real.cos (coordU z) :=
  Real.cos_arctan_pos _

/-- $\tan(u) = 4 z / R$. -/
theorem tan_coordU_eq (z : PhaseSpace) :
    Real.tan (coordU z) = 4 * z.1 2 / planarRadiusSq z.1 := by
  rw [coordU_def, Real.tan_arctan]

private lemma sqrt_one_add_tan_coordU_sq {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    Real.sqrt (1 + (4 * z.1 2 / planarRadiusSq z.1) ^ 2) =
      Real.sqrt (koranyiNormFourth z.1) / planarRadiusSq z.1 := by
  obtain ⟨hR_pos, _, _⟩ := offZAxis_pos_facts hz
  have hR_ne : planarRadiusSq z.1 ≠ 0 := hR_pos.ne'
  have h1 : 1 + (4 * z.1 2 / planarRadiusSq z.1) ^ 2 =
      koranyiNormFourth z.1 / planarRadiusSq z.1 ^ 2 := by
    rw [koranyiNormFourth_def]; field_simp; ring
  rw [h1, Real.sqrt_div (koranyiNormFourth_nonneg z.1), Real.sqrt_sq hR_pos.le]

/-- On `offZAxisDomain`, $\cos(u) = R / \sqrt{\mu}$. -/
theorem cos_coordU_eq {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    Real.cos (coordU z) = planarRadiusSq z.1 / Real.sqrt (koranyiNormFourth z.1) := by
  obtain ⟨hR_pos, hμ_pos, _⟩ := offZAxis_pos_facts hz
  have hsq_ne : Real.sqrt (koranyiNormFourth z.1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hR_ne : planarRadiusSq z.1 ≠ 0 := hR_pos.ne'
  rw [coordU_def, Real.cos_arctan, sqrt_one_add_tan_coordU_sq hz]
  field_simp

/-- On `offZAxisDomain`, $\sin(u) = 4 z / \sqrt{\mu}$. -/
theorem sin_coordU_eq {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    Real.sin (coordU z) = 4 * z.1 2 / Real.sqrt (koranyiNormFourth z.1) := by
  obtain ⟨hR_pos, hμ_pos, _⟩ := offZAxis_pos_facts hz
  have hsq_ne : Real.sqrt (koranyiNormFourth z.1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hR_ne : planarRadiusSq z.1 ≠ 0 := hR_pos.ne'
  rw [coordU_def, Real.sin_arctan, sqrt_one_add_tan_coordU_sq hz]
  field_simp

/-- On `puncturedDomain`, $\exp(4 s) = \mu$. -/
theorem exp_four_mul_coordS {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    Real.exp (4 * coordS z) = koranyiNormFourth z.1 := by
  have hμ_pos : 0 < koranyiNormFourth z.1 :=
    (koranyiNormFourth_pos_iff z.1).2 ((mem_puncturedDomain_iff z).1 hz)
  rw [coordS_def, show (4 : ℝ) * ((1 / 4 : ℝ) * Real.log (koranyiNormFourth z.1)) =
    Real.log (koranyiNormFourth z.1) by ring, Real.exp_log hμ_pos]

/-- On `puncturedDomain`, $\exp(2 s) = \sqrt{\mu}$. -/
theorem exp_two_mul_coordS {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    Real.exp (2 * coordS z) = Real.sqrt (koranyiNormFourth z.1) := by
  have hsq : Real.exp (2 * coordS z) ^ 2 = koranyiNormFourth z.1 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (2 * coordS z) = 4 * coordS z by ring]
    exact exp_four_mul_coordS hz
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- On `puncturedDomain`, $\exp(-2 s) = (\sqrt{\mu})^{-1}$. -/
theorem exp_neg_two_mul_coordS {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    Real.exp (-2 * coordS z) = (Real.sqrt (koranyiNormFourth z.1))⁻¹ := by
  rw [neg_mul, Real.exp_neg, exp_two_mul_coordS hz]

/-- On `offZAxisDomain`, $\exp(s)\sqrt{\cos u} = \sqrt{R}$. -/
theorem exp_coordS_mul_sqrt_cos_coordU {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    Real.exp (coordS z) * Real.sqrt (Real.cos (coordU z)) = Real.sqrt (planarRadiusSq z.1) := by
  obtain ⟨_, hμ_pos, _⟩ := offZAxis_pos_facts hz
  have hsq : (Real.exp (coordS z) * Real.sqrt (Real.cos (coordU z))) ^ 2 = planarRadiusSq z.1 := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt (cos_coordU_pos z).le,
      exp_two_mul_coordS (offZAxisDomain_subset_puncturedDomain hz), cos_coordU_eq hz]
    have hsq_ne : Real.sqrt (koranyiNormFourth z.1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
    field_simp
  rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]

/-- On `offZAxisDomain`, $u = 0 \iff z = 0$. -/
theorem coordU_eq_zero_iff {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    coordU z = 0 ↔ z.1 2 = 0 := by
  have hR_ne : planarRadiusSq z.1 ≠ 0 := (mem_offZAxisDomain_iff z).1 hz
  rw [coordU_def, Real.arctan_eq_zero_iff, div_eq_zero_iff, or_iff_left hR_ne]
  norm_num

/-- On `offZAxisDomain`, $u > 0 \iff z > 0$. -/
theorem coordU_pos_iff {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    0 < coordU z ↔ 0 < z.1 2 := by
  obtain ⟨hR_pos, _, _⟩ := offZAxis_pos_facts hz
  rw [coordU_def]
  nth_rw 1 [← Real.arctan_zero]
  rw [Real.arctan_lt_arctan_iff, lt_div_iff₀ hR_pos, zero_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On `offZAxisDomain`, $u < 0 \iff z < 0$. -/
theorem coordU_neg_iff {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    coordU z < 0 ↔ z.1 2 < 0 := by
  obtain ⟨hR_pos, _, _⟩ := offZAxis_pos_facts hz
  rw [coordU_def]
  nth_rw 1 [← Real.arctan_zero]
  rw [Real.arctan_lt_arctan_iff, div_lt_iff₀ hR_pos, zero_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma norm_coordComplex_eq (z : PhaseSpace) :
    ‖(z.1 0 : ℂ) + (z.1 1 : ℂ) * Complex.I‖ = Real.sqrt (planarRadiusSq z.1) := by
  have hns : Complex.normSq ((z.1 0 : ℂ) + (z.1 1 : ℂ) * Complex.I) = planarRadiusSq z.1 := by
    rw [Complex.normSq_add_mul_I, planarRadiusSq_def, sq, sq]
  rw [Complex.norm_def, hns]

/-- Polar $x$-coordinate identity $x = \sqrt{R} \cos(\arg(x + i y))$. -/
theorem sqrt_planarRadiusSq_mul_cos_coordThetaPrincipal (z : PhaseSpace) :
    Real.sqrt (planarRadiusSq z.1) * Real.cos (coordThetaPrincipal z) = z.1 0 := by
  rw [← norm_coordComplex_eq, coordThetaPrincipal_def, Complex.norm_mul_cos_arg]; simp

/-- Polar $y$-coordinate identity $y = \sqrt{R} \sin(\arg(x + i y))$. -/
theorem sqrt_planarRadiusSq_mul_sin_coordThetaPrincipal (z : PhaseSpace) :
    Real.sqrt (planarRadiusSq z.1) * Real.sin (coordThetaPrincipal z) = z.1 1 := by
  rw [← norm_coordComplex_eq, coordThetaPrincipal_def, Complex.norm_mul_sin_arg]; simp

/-! ### Inverse chart, coordinate recovery, and Darboux property -/

/-- Inverse coordinate chart mapping $(s, \theta, u, p_s, p_\theta, p_u)$ to
$(x, y, z, p_x, p_y, p_z) \in T^*\mathcal{H}$. -/
def chartToPhaseSpace (s theta u p_s p_theta p_u : ℝ) : PhaseSpace :=
  let r := Real.exp s * Real.sqrt (Real.cos u)
  let x := r * Real.cos theta
  let y := r * Real.sin theta
  let z := (1 / 4 : ℝ) * Real.exp (2 * s) * Real.sin u
  let rSq := r ^ 2
  let rpr := Real.cos u ^ 2 * p_s - 2 * Real.sin u * Real.cos u * p_u
  let px := (x * rpr - y * p_theta) / rSq
  let py := (y * rpr + x * p_theta) / rSq
  let pz := 2 * Real.exp (-2 * s) * (Real.sin u * p_s + 2 * Real.cos u * p_u)
  (configEquivProd.symm (x, y, z), configEquivProd.symm (px, py, pz))

/-- Unfolding `chartToPhaseSpace`. -/
theorem chartToPhaseSpace_def (s theta u p_s p_theta p_u : ℝ) :
    chartToPhaseSpace s theta u p_s p_theta p_u =
      let r := Real.exp s * Real.sqrt (Real.cos u)
      let x := r * Real.cos theta
      let y := r * Real.sin theta
      let z := (1 / 4 : ℝ) * Real.exp (2 * s) * Real.sin u
      let rSq := r ^ 2
      let rpr := Real.cos u ^ 2 * p_s - 2 * Real.sin u * Real.cos u * p_u
      let px := (x * rpr - y * p_theta) / rSq
      let py := (y * rpr + x * p_theta) / rSq
      let pz := 2 * Real.exp (-2 * s) * (Real.sin u * p_s + 2 * Real.cos u * p_u)
      (configEquivProd.symm (x, y, z), configEquivProd.symm (px, py, pz)) := rfl

@[simp] theorem chartToPhaseSpace_fst_zero (s theta u p_s p_theta p_u : ℝ) :
    (chartToPhaseSpace s theta u p_s p_theta p_u).1 0 =
      (Real.exp s * Real.sqrt (Real.cos u)) * Real.cos theta := rfl

@[simp] theorem chartToPhaseSpace_fst_one (s theta u p_s p_theta p_u : ℝ) :
    (chartToPhaseSpace s theta u p_s p_theta p_u).1 1 =
      (Real.exp s * Real.sqrt (Real.cos u)) * Real.sin theta := rfl

@[simp] theorem chartToPhaseSpace_fst_two (s theta u p_s p_theta p_u : ℝ) :
    (chartToPhaseSpace s theta u p_s p_theta p_u).1 2 =
      (1 / 4 : ℝ) * Real.exp (2 * s) * Real.sin u := rfl

@[simp] theorem chartToPhaseSpace_snd_two (s theta u p_s p_theta p_u : ℝ) :
    (chartToPhaseSpace s theta u p_s p_theta p_u).2 2 =
      2 * Real.exp (-2 * s) * (Real.sin u * p_s + 2 * Real.cos u * p_u) := rfl

/-- Squared planar radius of a point in the chart image for $u \in (-\pi/2, \pi/2)$. -/
theorem planarRadiusSq_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    planarRadiusSq (chartToPhaseSpace s theta u p_s p_theta p_u).1 =
      Real.exp (2 * s) * Real.cos u := by
  have hcos : 0 ≤ Real.cos u := (Real.cos_pos_of_mem_Ioo hu).le
  rw [planarRadiusSq_def, chartToPhaseSpace_fst_zero, chartToPhaseSpace_fst_one]
  calc
    (Real.exp s * Real.sqrt (Real.cos u) * Real.cos theta) ^ 2 +
        (Real.exp s * Real.sqrt (Real.cos u) * Real.sin theta) ^ 2
      = (Real.exp s) ^ 2 * (Real.sqrt (Real.cos u)) ^ 2 *
          (Real.cos theta ^ 2 + Real.sin theta ^ 2) := by ring
    _ = Real.exp (2 * s) * Real.cos u := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt hcos,
          Real.cos_sq_add_sin_sq, mul_one]

/-- Korányi fourth power of a point in the chart image for $u \in (-\pi/2, \pi/2)$. -/
theorem koranyiNormFourth_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    koranyiNormFourth (chartToPhaseSpace s theta u p_s p_theta p_u).1 = Real.exp (4 * s) := by
  rw [koranyiNormFourth_def, planarRadiusSq_chartToPhaseSpace hu, chartToPhaseSpace_fst_two]
  calc
    (Real.exp (2 * s) * Real.cos u) ^ 2 + 16 * ((1 / 4 : ℝ) * Real.exp (2 * s) * Real.sin u) ^ 2
      = (Real.exp (2 * s)) ^ 2 * (Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
    _ = Real.exp (4 * s) := by
        rw [← Real.exp_nat_mul, Real.cos_sq_add_sin_sq, mul_one,
          show ((2 : ℕ) : ℝ) * (2 * s) = 4 * s by ring]

/-- Any point in the chart image for $u \in (-\pi/2, \pi/2)$ lies in `offZAxisDomain`. -/
theorem chartToPhaseSpace_mem_offZAxisDomain {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    chartToPhaseSpace s theta u p_s p_theta p_u ∈ offZAxisDomain := by
  rw [mem_offZAxisDomain_iff, planarRadiusSq_chartToPhaseSpace hu]
  exact (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hu)).ne'

/-- Recovery of `coordS` from `chartToPhaseSpace`. -/
theorem coordS_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    coordS (chartToPhaseSpace s theta u p_s p_theta p_u) = s := by
  rw [coordS_def, koranyiNormFourth_chartToPhaseSpace hu, Real.log_exp]; ring

/-- Recovery of `coordU` from `chartToPhaseSpace`. -/
theorem coordU_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    coordU (chartToPhaseSpace s theta u p_s p_theta p_u) = u := by
  rw [coordU_def, planarRadiusSq_chartToPhaseSpace hu, chartToPhaseSpace_fst_two]
  have hexp : Real.exp (2 * s) ≠ 0 := (Real.exp_pos _).ne'
  have harg : 4 * ((1 / 4 : ℝ) * Real.exp (2 * s) * Real.sin u) /
      (Real.exp (2 * s) * Real.cos u) = Real.tan u := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [harg, Real.arctan_tan hu.1 hu.2]

private lemma chartToPhaseSpace_planar_pair {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let w := chartToPhaseSpace s theta u p_s p_theta p_u
    w.1 0 * w.2 0 + w.1 1 * w.2 1 =
        Real.cos u ^ 2 * p_s - 2 * Real.sin u * Real.cos u * p_u ∧
      angMom w = p_theta := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
  have hr_ne : Real.exp s * Real.sqrt (Real.cos u) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hcos)).ne'
  have hcs : Real.cos theta ^ 2 = 1 - Real.sin theta ^ 2 :=
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq theta)
  dsimp only [angMom_def, chartToPhaseSpace_def, configEquivProd_symm_apply_zero,
    configEquivProd_symm_apply_one]
  refine ⟨?_, ?_⟩
  · field_simp; ring_nf; rw [hcs]; ring
  · field_simp; ring_nf; rw [hcs]; ring

/-- Recovery of `coordPtheta` from `chartToPhaseSpace`. -/
theorem coordPtheta_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    coordPtheta (chartToPhaseSpace s theta u p_s p_theta p_u) = p_theta :=
  (chartToPhaseSpace_planar_pair hu).2

/-- Recovery of `coordPs` from `chartToPhaseSpace`. -/
theorem coordPs_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    coordPs (chartToPhaseSpace s theta u p_s p_theta p_u) = p_s := by
  rw [coordPs_def, dilMom_def, (chartToPhaseSpace_planar_pair hu).1,
    chartToPhaseSpace_fst_two, chartToPhaseSpace_snd_two, neg_mul, Real.exp_neg]
  have hexp : Real.exp (2 * s) ≠ 0 := (Real.exp_pos _).ne'
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq u)
  field_simp; ring_nf; rw [hcs]; ring

/-- Recovery of `coordPu` from `chartToPhaseSpace`. -/
theorem coordPu_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    coordPu (chartToPhaseSpace s theta u p_s p_theta p_u) = p_u := by
  have hcos_ne : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo hu).ne'
  have hexp : Real.exp (2 * s) ≠ 0 := (Real.exp_pos _).ne'
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq u)
  rw [coordPu_def, planarRadiusSq_chartToPhaseSpace hu, chartToPhaseSpace_snd_two,
    chartToPhaseSpace_fst_two, (chartToPhaseSpace_planar_pair hu).1, neg_mul, Real.exp_neg]
  field_simp; ring_nf; rw [hcs]; ring

/-- Polar angle recovery on the circle for `chartToPhaseSpace`. -/
theorem coordThetaCircle_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    coordThetaCircle (chartToPhaseSpace s theta u p_s p_theta p_u) = (theta : Real.Angle) := by
  have hr : 0 < Real.exp s * Real.sqrt (Real.cos u) :=
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (Real.cos_pos_of_mem_Ioo hu))
  rw [coordThetaCircle_def, coordThetaPrincipal_def, chartToPhaseSpace_fst_zero,
    chartToPhaseSpace_fst_one]
  have hcoe : ((Real.exp s * Real.sqrt (Real.cos u) * Real.cos theta : ℝ) : ℂ) +
      ((Real.exp s * Real.sqrt (Real.cos u) * Real.sin theta : ℝ) : ℂ) * Complex.I =
      ((Real.exp s * Real.sqrt (Real.cos u) : ℝ) : ℂ) *
        (Real.Angle.cos (theta : Real.Angle) +
          Real.Angle.sin (theta : Real.Angle) * Complex.I) := by
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_mul]; ring
  rw [hcoe]
  exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (theta : Real.Angle)

/-- Cosine recovery of `theta` from `coordThetaPrincipal (chartToPhaseSpace ...)`. -/
theorem cos_coordThetaPrincipal_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos (coordThetaPrincipal (chartToPhaseSpace s theta u p_s p_theta p_u)) =
      Real.cos theta := by
  have h := congrArg Real.Angle.cos (coordThetaCircle_chartToPhaseSpace (s := s) (theta := theta)
    (p_s := p_s) (p_theta := p_theta) (p_u := p_u) hu)
  simpa [coordThetaCircle_def] using h

/-- Sine recovery of `theta` from `coordThetaPrincipal (chartToPhaseSpace ...)`. -/
theorem sin_coordThetaPrincipal_chartToPhaseSpace {s theta u p_s p_theta p_u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin (coordThetaPrincipal (chartToPhaseSpace s theta u p_s p_theta p_u)) =
      Real.sin theta := by
  have h := congrArg Real.Angle.sin (coordThetaCircle_chartToPhaseSpace (s := s) (theta := theta)
    (p_s := p_s) (p_theta := p_theta) (p_u := p_u) hu)
  simpa [coordThetaCircle_def] using h

/-- `chartToPhaseSpace` acts as a right inverse on `offZAxisDomain` given any polar angle lift
`theta` matching `x` and `y`. -/
theorem chartToPhaseSpace_eq_self {z : PhaseSpace} (hz : z ∈ offZAxisDomain) {theta : ℝ}
    (h0 : z.1 0 = Real.sqrt (planarRadiusSq z.1) * Real.cos theta)
    (h1 : z.1 1 = Real.sqrt (planarRadiusSq z.1) * Real.sin theta) :
    chartToPhaseSpace (coordS z) theta (coordU z) (coordPs z) (coordPtheta z) (coordPu z) = z := by
  obtain ⟨hR_pos, hμ_pos, hsqμ⟩ := offZAxis_pos_facts hz
  have hR_ne : planarRadiusSq z.1 ≠ 0 := hR_pos.ne'
  have hxy_ne : z.1 0 ^ 2 + z.1 1 ^ 2 ≠ 0 := by rw [← planarRadiusSq_def]; exact hR_ne
  have hz_punc : z ∈ puncturedDomain := offZAxisDomain_subset_puncturedDomain hz
  have hsqrtμ_ne : Real.sqrt (koranyiNormFourth z.1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hr_eq : Real.exp (coordS z) * Real.sqrt (Real.cos (coordU z)) =
      Real.sqrt (planarRadiusSq z.1) := exp_coordS_mul_sqrt_cos_coordU hz
  have hcos : Real.cos (coordU z) = planarRadiusSq z.1 / Real.sqrt (koranyiNormFourth z.1) :=
    cos_coordU_eq hz
  have hsin : Real.sin (coordU z) = 4 * z.1 2 / Real.sqrt (koranyiNormFourth z.1) :=
    sin_coordU_eq hz
  have hexp2 : Real.exp (2 * coordS z) = Real.sqrt (koranyiNormFourth z.1) :=
    exp_two_mul_coordS hz_punc
  have hexp_n2 : Real.exp (-2 * coordS z) = (Real.sqrt (koranyiNormFourth z.1))⁻¹ :=
    exp_neg_two_mul_coordS hz_punc
  have hsqR : Real.sqrt (planarRadiusSq z.1) ^ 2 = planarRadiusSq z.1 :=
    Real.sq_sqrt hR_pos.le
  have hrpr : Real.cos (coordU z) ^ 2 * coordPs z -
      2 * Real.sin (coordU z) * Real.cos (coordU z) * coordPu z =
      z.1 0 * z.2 0 + z.1 1 * z.2 1 := by
    rw [hcos, hsin, coordPs_def, dilMom_def, coordPu_def]
    field_simp
    ring_nf
    rw [hsqμ, koranyiNormFourth_def]
    ring
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i
    · change (chartToPhaseSpace (coordS z) theta (coordU z) (coordPs z) (coordPtheta z)
        (coordPu z)).1 0 = z.1 0
      rw [chartToPhaseSpace_fst_zero, hr_eq, h0]
    · change (chartToPhaseSpace (coordS z) theta (coordU z) (coordPs z) (coordPtheta z)
        (coordPu z)).1 1 = z.1 1
      rw [chartToPhaseSpace_fst_one, hr_eq, h1]
    · change (chartToPhaseSpace (coordS z) theta (coordU z) (coordPs z) (coordPtheta z)
        (coordPu z)).1 2 = z.1 2
      rw [chartToPhaseSpace_fst_two, hexp2, hsin]; field_simp
  · ext i; fin_cases i
    · change (chartToPhaseSpace (coordS z) theta (coordU z) (coordPs z) (coordPtheta z)
        (coordPu z)).2 0 = z.2 0
      dsimp only [chartToPhaseSpace_def, configEquivProd_symm_apply_zero]
      rw [hr_eq, hsqR, ← h0, ← h1, hrpr, coordPtheta_def, angMom_def, planarRadiusSq_def]
      field_simp; ring
    · change (chartToPhaseSpace (coordS z) theta (coordU z) (coordPs z) (coordPtheta z)
        (coordPu z)).2 1 = z.2 1
      dsimp only [chartToPhaseSpace_def, configEquivProd_symm_apply_one]
      rw [hr_eq, hsqR, ← h0, ← h1, hrpr, coordPtheta_def, angMom_def, planarRadiusSq_def]
      field_simp; ring
    · change (chartToPhaseSpace (coordS z) theta (coordU z) (coordPs z) (coordPtheta z)
        (coordPu z)).2 2 = z.2 2
      rw [chartToPhaseSpace_snd_two, hexp_n2, hsin, hcos, coordPs_def, dilMom_def, coordPu_def]
      field_simp; ring_nf; rw [hsqμ, koranyiNormFourth_def]; ring

/-- Bundled phase-space chart map sending `((s, θ, u), (p_s, p_θ, p_u))` to
`(x, y, z, p_x, p_y, p_z)`. -/
def chartMap (w : PhaseSpace) : PhaseSpace :=
  chartToPhaseSpace (w.1 0) (w.1 1) (w.1 2) (w.2 0) (w.2 1) (w.2 2)

/-- Unfolding `chartMap`. -/
theorem chartMap_def (w : PhaseSpace) :
    chartMap w = chartToPhaseSpace (w.1 0) (w.1 1) (w.1 2) (w.2 0) (w.2 1) (w.2 2) := rfl

private lemma isOpen_chartDomain :
    IsOpen {w : PhaseSpace | w.1 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)} :=
  isOpen_Ioo.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp continuous_fst)

private def chartConfig (q : ConfigSpace) : ConfigSpace :=
  configEquivProd.symm
    (Real.exp (q 0) * Real.sqrt (Real.cos (q 2)) * Real.cos (q 1),
     Real.exp (q 0) * Real.sqrt (Real.cos (q 2)) * Real.sin (q 1),
     (1 / 4 : ℝ) * Real.exp (2 * q 0) * Real.sin (q 2))

/-- The chart map is $C^\infty$ on the domain $u \in (-\pi/2, \pi/2)$. -/
theorem contDiffOn_chartMap :
    ContDiffOn ℝ ∞ chartMap
      {w : PhaseSpace | w.1 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
  let D : Set PhaseSpace := {w : PhaseSpace | w.1 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  let qC (i : Fin 3) : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦ w.1 i) D :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp contDiff_fst).contDiffOn
  let pC (i : Fin 3) : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦ w.2 i) D :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp contDiff_snd).contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦ Real.exp (w.1 0) *
      Real.sqrt (Real.cos (w.1 2))) D :=
    (qC 0).exp.mul ((qC 2).cos.sqrt fun w hw ↦ (Real.cos_pos_of_mem_Ioo hw).ne')
  have hx := hr.mul (qC 1).cos
  have hy := hr.mul (qC 1).sin
  have hz : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦
      (1 / 4 : ℝ) * Real.exp (2 * w.1 0) * Real.sin (w.1 2)) D :=
    (contDiffOn_const.mul ((contDiffOn_const (c := (2 : ℝ))).mul (qC 0)).exp).mul (qC 2).sin
  have hrSq_ne : ∀ w ∈ D, (Real.exp (w.1 0) * Real.sqrt (Real.cos (w.1 2))) ^ 2 ≠ 0 := fun w hw ↦
    (sq_pos_of_pos (mul_pos (Real.exp_pos _)
      (Real.sqrt_pos.2 (Real.cos_pos_of_mem_Ioo hw)))).ne'
  have hrpr : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦
      Real.cos (w.1 2) ^ 2 * w.2 0 -
        2 * Real.sin (w.1 2) * Real.cos (w.1 2) * w.2 2) D :=
    (((qC 2).cos.pow 2).mul (pC 0)).sub
      ((((contDiffOn_const (c := (2 : ℝ))).mul (qC 2).sin).mul (qC 2).cos).mul (pC 2))
  have hpx := ((hx.mul hrpr).sub (hy.mul (pC 1))).div (hr.pow 2) hrSq_ne
  have hpy := ((hy.mul hrpr).add (hx.mul (pC 1))).div (hr.pow 2) hrSq_ne
  have hpz : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦
      2 * Real.exp (-2 * w.1 0) *
        (Real.sin (w.1 2) * w.2 0 + 2 * Real.cos (w.1 2) * w.2 2)) D :=
    (contDiffOn_const.mul ((contDiffOn_const (c := (-2 : ℝ))).mul (qC 0)).exp).mul
      (((qC 2).sin.mul (pC 0)).add (((contDiffOn_const (c := (2 : ℝ))).mul (qC 2).cos).mul (pC 2)))
  have hfst : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦ (chartMap w).1) D :=
    configEquivProd.symm.contDiff.comp_contDiffOn (hx.prodMk (hy.prodMk hz))
  have hsnd : ContDiffOn ℝ ∞ (fun w : PhaseSpace ↦ (chartMap w).2) D :=
    configEquivProd.symm.contDiff.comp_contDiffOn (hpx.prodMk (hpy.prodMk hpz))
  exact (hfst.prodMk hsnd).congr fun _ _ ↦ Prod.mk.eta.symm

private lemma hasFDerivAt_chartConfig {q : ConfigSpace}
    (hq : q 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let s := q 0; let th := q 1; let u := q 2
    let r := Real.exp s * Real.sqrt (Real.cos u)
    let dr : ConfigSpace →L[ℝ] ℝ :=
      r • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 -
        (Real.exp s * Real.sin u / (2 * Real.sqrt (Real.cos u))) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
    HasFDerivAt chartConfig
      (configEquivProd.symm.toContinuousLinearMap.comp
        ((Real.cos th • dr - (r * Real.sin th) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).prod
          ((Real.sin th • dr + (r * Real.cos th) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).prod
            (((1 / 2 : ℝ) * Real.exp (2 * s) * Real.sin u) •
                EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
              ((1 / 4 : ℝ) * Real.exp (2 * s) * Real.cos u) •
                EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)))) q := by
  intro s th u r dr
  have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := q)
  have p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := q)
  have p2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := q)
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hq
  have hsq_ne : Real.sqrt (Real.cos u) ≠ 0 := (Real.sqrt_pos.2 hcos_pos).ne'
  have hsqrt_cos : HasFDerivAt (fun x : ConfigSpace ↦ Real.sqrt (Real.cos (x 2)))
      ((-Real.sin u / (2 * Real.sqrt (Real.cos u))) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) q := by
    refine (p2.cos.sqrt hcos_pos.ne').congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul, u]; ring
  have hr_d : HasFDerivAt (fun x : ConfigSpace ↦ Real.exp (x 0) * Real.sqrt (Real.cos (x 2)))
      dr q := by
    refine (p0.exp.mul hsqrt_cos).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [dr, add_apply, sub_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, r, s, u]
    field_simp; ring
  have hx_d : HasFDerivAt (fun x : ConfigSpace ↦
      Real.exp (x 0) * Real.sqrt (Real.cos (x 2)) * Real.cos (x 1))
      (Real.cos th • dr - (r * Real.sin th) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) q := by
    refine (hr_d.mul p1.cos).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, r, s, th, u]
    ring
  have hy_d : HasFDerivAt (fun x : ConfigSpace ↦
      Real.exp (x 0) * Real.sqrt (Real.cos (x 2)) * Real.sin (x 1))
      (Real.sin th • dr + (r * Real.cos th) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) q := by
    refine (hr_d.mul p1.sin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, r, s, th, u]
    ring
  have hz_d : HasFDerivAt (fun x : ConfigSpace ↦
      (1 / 4 : ℝ) * Real.exp (2 * x 0) * Real.sin (x 2))
      (((1 / 2 : ℝ) * Real.exp (2 * s) * Real.sin u) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
        ((1 / 4 : ℝ) * Real.exp (2 * s) * Real.cos u) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) q := by
    have hexp2 : HasFDerivAt (fun x : ConfigSpace ↦ (1 / 4 : ℝ) * Real.exp (2 * x 0))
        (((1 / 2 : ℝ) * Real.exp (2 * s)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) q := by
      refine (((p0.const_mul 2).exp).const_mul (1 / 4 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul, s]; ring
    refine (hexp2.mul p2.sin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul, s, u]; ring
  exact configEquivProd.symm.toContinuousLinearMap.hasFDerivAt.comp q
    (hx_d.prodMk (hy_d.prodMk hz_d))

private lemma chartMap_inner_fderiv_chartConfig (w : PhaseSpace)
    (hw : w.1 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (v : ConfigSpace) :
    ⟪(chartMap w).2, fderiv ℝ chartConfig w.1 v⟫_ℝ = ⟪w.2, v⟫_ℝ := by
  have hcos_pos : 0 < Real.cos (w.1 2) := Real.cos_pos_of_mem_Ioo hw
  have hcos_ne : Real.cos (w.1 2) ≠ 0 := hcos_pos.ne'
  have hsqrt_ne : Real.sqrt (Real.cos (w.1 2)) ≠ 0 := (Real.sqrt_pos.2 hcos_pos).ne'
  have hsq_cos : Real.sqrt (Real.cos (w.1 2)) ^ 2 = Real.cos (w.1 2) := Real.sq_sqrt hcos_pos.le
  have hexp_ne : Real.exp (w.1 0) ≠ 0 := (Real.exp_pos _).ne'
  have hexp2_ne : Real.exp (2 * w.1 0) ≠ 0 := (Real.exp_pos _).ne'
  rw [(hasFDerivAt_chartConfig hw).fderiv, configSpace_inner, configSpace_inner]
  simp only [chartMap_def, chartToPhaseSpace_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
    smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, configEquivProd_symm_apply_zero,
    configEquivProd_symm_apply_one, configEquivProd_symm_apply_two]
  rw [neg_mul, Real.exp_neg]
  have hcs1 : Real.cos (w.1 1) ^ 2 = 1 - Real.sin (w.1 1) ^ 2 :=
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq _)
  have hcs2 : Real.cos (w.1 2) ^ 2 = 1 - Real.sin (w.1 2) ^ 2 :=
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq _)
  have hcs2' : Real.cos (w.1 2) ^ 3 = Real.cos (w.1 2) * (1 - Real.sin (w.1 2) ^ 2) := by
    linear_combination Real.cos (w.1 2) * hcs2
  field_simp
  ring_nf
  rw [hsq_cos]
  ring_nf
  rw [hcs1, hcs2, hcs2']
  ring

private lemma sympForm_fderiv_cotangentLift {F : ConfigSpace → ConfigSpace}
    {G : PhaseSpace → ConfigSpace} {w : PhaseSpace}
    (hF : ContDiffAt ℝ 2 F w.1) (hG : DifferentiableAt ℝ G w)
    (hpair : ∀ᶠ w' in 𝓝 w, ∀ v, ⟪G w', fderiv ℝ F w'.1 v⟫_ℝ = ⟪w'.2, v⟫_ℝ)
    (v₁ v₂ : PhaseSpace) :
    sympForm (fderiv ℝ (fun w' ↦ (F w'.1, G w')) w v₁)
      (fderiv ℝ (fun w' ↦ (F w'.1, G w')) w v₂) = sympForm v₁ v₂ := by
  have hF_diff : DifferentiableAt ℝ F w.1 := hF.differentiableAt (by norm_num)
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) w.1 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hmap : HasFDerivAt (fun w' : PhaseSpace ↦ (F w'.1, G w'))
      ((fderiv ℝ F w.1).comp (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace) |>.prod
        (fderiv ℝ G w)) w :=
    (hF_diff.hasFDerivAt.comp w hasFDerivAt_fst).prodMk hG.hasFDerivAt
  rw [hmap.fderiv, TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply]
  have hderiv_pair (a b : PhaseSpace) :
      ⟪fderiv ℝ G w a, fderiv ℝ F w.1 b.1⟫_ℝ +
        ⟪G w, fderiv ℝ (fderiv ℝ F) w.1 a.1 b.1⟫_ℝ = ⟪a.2, b.1⟫_ℝ := by
    have h1 : HasFDerivAt (fun w' : PhaseSpace ↦ fderiv ℝ F w'.1 b.1)
        ((fderiv ℝ (fderiv ℝ F) w.1).comp
          (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace) |>.flip b.1) w := by
      have hc := (hDF_diff.hasFDerivAt.comp w hasFDerivAt_fst).clm_apply
        (hasFDerivAt_const b.1 w)
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp
    have hL := hG.hasFDerivAt.inner ℝ h1
    have hR : HasFDerivAt (fun w' : PhaseSpace ↦ ⟪w'.2, b.1⟫_ℝ)
        ((innerSL ℝ b.1).comp (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)) w := by
      have hc := ((innerSL ℝ b.1).hasFDerivAt (x := w.2)).comp w hasFDerivAt_snd
      refine hc.congr_of_eventuallyEq (.of_forall fun w' ↦ ?_)
      simp [real_inner_comm]
    have heq := (hL.congr_of_eventuallyEq
      (hpair.mono fun w' hw' ↦ (hw' b.1).symm)).fderiv.symm.trans hR.fderiv
    have hap := congrArg (fun L : PhaseSpace →L[ℝ] ℝ ↦ L a) heq
    simpa [real_inner_comm, add_comm] using hap
  have h12 := hderiv_pair v₁ v₂
  have h21 := hderiv_pair v₂ v₁
  have hsymm : fderiv ℝ (fderiv ℝ F) w.1 v₁.1 v₂.1 = fderiv ℝ (fderiv ℝ F) w.1 v₂.1 v₁.1 :=
    hF.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField]) v₁.1 v₂.1
  rw [hsymm] at h12
  dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst']
  have hsw1 : ⟪fderiv ℝ F w.1 v₁.1, fderiv ℝ G w v₂⟫_ℝ =
      ⟪fderiv ℝ G w v₂, fderiv ℝ F w.1 v₁.1⟫_ℝ := real_inner_comm _ _
  have hsw2 : ⟪v₁.1, v₂.2⟫_ℝ = ⟪v₂.2, v₁.1⟫_ℝ := real_inner_comm _ _
  have hsw3 : ⟪v₂.1, v₁.2⟫_ℝ = ⟪v₁.2, v₂.1⟫_ℝ := real_inner_comm _ _
  linarith

/-- **Canonical Darboux property**: `chartMap` preserves `sympForm` on the chart domain
$u \in (-\pi/2, \pi/2)$. -/
theorem sympForm_fderiv_chartMap {w : PhaseSpace}
    (hw : w.1 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (v₁ v₂ : PhaseSpace) :
    sympForm (fderiv ℝ chartMap w v₁) (fderiv ℝ chartMap w v₂) = sympForm v₁ v₂ := by
  have hcm : ContDiffAt ℝ ∞ chartMap w :=
    contDiffOn_chartMap.contDiffAt (isOpen_chartDomain.mem_nhds hw)
  have hF : ContDiffAt ℝ 2 chartConfig w.1 :=
    (hcm.fst.comp w.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  have hG : DifferentiableAt ℝ (fun w' : PhaseSpace ↦ (chartMap w').2) w :=
    hcm.snd.differentiableAt (by simp)
  have hpair : ∀ᶠ w' in 𝓝 w, ∀ v,
      ⟪(chartMap w').2, fderiv ℝ chartConfig w'.1 v⟫_ℝ = ⟪w'.2, v⟫_ℝ := by
    filter_upwards [isOpen_chartDomain.mem_nhds hw] with w' hw' v
    exact chartMap_inner_fderiv_chartConfig w' hw' v
  have heq : (fun w' : PhaseSpace ↦ (chartConfig w'.1, (chartMap w').2)) = chartMap :=
    funext fun w' ↦ Prod.ext rfl rfl
  rw [← heq]
  exact sympForm_fderiv_cotangentLift hF hG hpair v₁ v₂

/-! ### Transformation laws under rotations and Carnot dilations -/

/-- `zAxisRotation` preserves `coordS`. -/
@[simp] theorem coordS_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    coordS (zAxisRotation phi z) = coordS z := by simp [coordS_def]

/-- `zAxisRotation` preserves `coordU`. -/
@[simp] theorem coordU_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    coordU (zAxisRotation phi z) = coordU z := by simp [coordU_def]

/-- `zAxisRotation` preserves `coordPs`. -/
@[simp] theorem coordPs_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    coordPs (zAxisRotation phi z) = coordPs z := by
  rw [coordPs_def, coordPs_def, dilMom_def, dilMom_def]
  simp only [zAxisRotation_fst_zero, zAxisRotation_fst_one, zAxisRotation_fst_two,
    zAxisRotation_snd_zero, zAxisRotation_snd_one, zAxisRotation_snd_two]
  linear_combination (z.1 0 * z.2 0 + z.1 1 * z.2 1) * Real.cos_sq_add_sin_sq phi

/-- `zAxisRotation` preserves `coordPtheta`. -/
@[simp] theorem coordPtheta_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    coordPtheta (zAxisRotation phi z) = coordPtheta z := by
  rw [coordPtheta_def, coordPtheta_def, angMom_def, angMom_def]
  simp only [zAxisRotation_fst_zero, zAxisRotation_fst_one, zAxisRotation_snd_zero,
    zAxisRotation_snd_one]
  linear_combination (z.1 0 * z.2 1 - z.1 1 * z.2 0) * Real.cos_sq_add_sin_sq phi

/-- `zAxisRotation` preserves `coordPu`. -/
@[simp] theorem coordPu_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    coordPu (zAxisRotation phi z) = coordPu z := by
  rw [coordPu_def, coordPu_def, planarRadiusSq_zAxisRotation]
  simp only [zAxisRotation_fst_zero, zAxisRotation_fst_one, zAxisRotation_fst_two,
    zAxisRotation_snd_zero, zAxisRotation_snd_one, zAxisRotation_snd_two]
  have hdot :
      (Real.cos phi * z.1 0 - Real.sin phi * z.1 1) *
          (Real.cos phi * z.2 0 - Real.sin phi * z.2 1) +
        (Real.sin phi * z.1 0 + Real.cos phi * z.1 1) *
          (Real.sin phi * z.2 0 + Real.cos phi * z.2 1) =
        z.1 0 * z.2 0 + z.1 1 * z.2 1 := by
    linear_combination (z.1 0 * z.2 0 + z.1 1 * z.2 1) * Real.cos_sq_add_sin_sq phi
  rw [hdot]

/-- `zAxisRotation` shifts the `theta` coordinate of `chartToPhaseSpace` by `phi`. -/
theorem zAxisRotation_chartToPhaseSpace (phi s theta u p_s p_theta p_u : ℝ) :
    zAxisRotation phi (chartToPhaseSpace s theta u p_s p_theta p_u) =
      chartToPhaseSpace s (theta + phi) u p_s p_theta p_u := by
  refine Prod.ext (by ext i; fin_cases i <;>
    simp [chartToPhaseSpace_def, Real.cos_add, Real.sin_add] <;> ring) ?_
  ext i
  fin_cases i <;> simp [chartToPhaseSpace_def, Real.cos_add, Real.sin_add] <;> ring

/-- On `offZAxisDomain`, `zAxisRotation phi` shifts `coordThetaCircle` by `phi`. -/
theorem coordThetaCircle_zAxisRotation (phi : ℝ) {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    coordThetaCircle (zAxisRotation phi z) = coordThetaCircle z + (phi : Real.Angle) := by
  rw [coordThetaCircle_def, coordThetaCircle_def, coordThetaPrincipal_def, coordThetaPrincipal_def]
  simp only [zAxisRotation_fst_zero, zAxisRotation_fst_one]
  have hmul : ((Real.cos phi * z.1 0 - Real.sin phi * z.1 1 : ℝ) : ℂ) +
      ((Real.sin phi * z.1 0 + Real.cos phi * z.1 1 : ℝ) : ℂ) * Complex.I =
      ((z.1 0 : ℂ) + (z.1 1 : ℂ) * Complex.I) *
        (Real.Angle.cos (phi : Real.Angle) + Real.Angle.sin (phi : Real.Angle) * Complex.I) := by
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring_nf; simp [Complex.I_sq]; ring
  have hz_ne : (z.1 0 : ℂ) + (z.1 1 : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hn : ‖(z.1 0 : ℂ) + (z.1 1 : ℂ) * Complex.I‖ = 0 := by rw [h0, norm_zero]
    rw [norm_coordComplex_eq, Real.sqrt_eq_zero (planarRadiusSq_nonneg z.1)] at hn
    exact (mem_offZAxisDomain_iff z).1 hz hn
  have hrot_ne : (Real.Angle.cos (phi : Real.Angle) +
      Real.Angle.sin (phi : Real.Angle) * Complex.I : ℂ) ≠ 0 := by
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.cos_add_sin_I]
    exact Complex.exp_ne_zero _
  rw [hmul, Complex.arg_mul_coe_angle hz_ne hrot_ne,
    Complex.arg_cos_add_sin_mul_I_coe_angle (phi : Real.Angle)]

/-- On `puncturedDomain`, `carnotDilation lam` shifts `coordS` by `Real.log lam` for `0 < lam`. -/
theorem coordS_carnotDilation {lam : ℝ} (hlam : 0 < lam) {z : PhaseSpace}
    (hz : z ∈ puncturedDomain) :
    coordS (carnotDilation lam z) = coordS z + Real.log lam := by
  have hμ_pos : 0 < koranyiNormFourth z.1 :=
    (koranyiNormFourth_pos_iff z.1).2 ((mem_puncturedDomain_iff z).1 hz)
  rw [coordS_def, coordS_def, koranyiNormFourth_carnotDilation,
    Real.log_mul (pow_pos hlam 4).ne' hμ_pos.ne', Real.log_pow, Nat.cast_ofNat]
  ring

/-- `carnotDilation lam` preserves `coordU` for `lam ≠ 0`. -/
theorem coordU_carnotDilation {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    coordU (carnotDilation lam z) = coordU z := by
  rw [coordU_def, coordU_def, planarRadiusSq_carnotDilation, carnotDilation_fst_two,
    show 4 * (lam ^ 2 * z.1 2) = lam ^ 2 * (4 * z.1 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hlam)]

/-- `carnotDilation lam` preserves `coordPs` for `lam ≠ 0`. -/
theorem coordPs_carnotDilation {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    coordPs (carnotDilation lam z) = coordPs z := by
  rw [coordPs_def, coordPs_def, dilMom_def, dilMom_def]
  simp only [carnotDilation_fst_zero, carnotDilation_fst_one, carnotDilation_fst_two,
    carnotDilation_snd_zero, carnotDilation_snd_one, carnotDilation_snd_two]
  field_simp

/-- `carnotDilation lam` preserves `coordPtheta` for `lam ≠ 0`. -/
theorem coordPtheta_carnotDilation {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    coordPtheta (carnotDilation lam z) = coordPtheta z := by
  rw [coordPtheta_def, coordPtheta_def, angMom_def, angMom_def]
  simp only [carnotDilation_fst_zero, carnotDilation_fst_one, carnotDilation_snd_zero,
    carnotDilation_snd_one]
  field_simp

/-- `carnotDilation lam` preserves `coordPu` for `lam ≠ 0`. -/
theorem coordPu_carnotDilation {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    coordPu (carnotDilation lam z) = coordPu z := by
  rw [coordPu_def, coordPu_def, planarRadiusSq_carnotDilation]
  simp only [carnotDilation_fst_zero, carnotDilation_fst_one, carnotDilation_fst_two,
    carnotDilation_snd_zero, carnotDilation_snd_one, carnotDilation_snd_two]
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have h1 : (1 / 4 : ℝ) * ((lam ^ 2)⁻¹ * z.2 2) * (lam ^ 2 * planarRadiusSq z.1) =
      (1 / 4 : ℝ) * z.2 2 * planarRadiusSq z.1 := by field_simp
  have h2 : (lam * z.1 0) * (lam⁻¹ * z.2 0) + (lam * z.1 1) * (lam⁻¹ * z.2 1) =
      z.1 0 * z.2 0 + z.1 1 * z.2 1 := by field_simp
  rw [h1, h2, show 2 * (lam ^ 2 * z.1 2) * (z.1 0 * z.2 0 + z.1 1 * z.2 1) =
    lam ^ 2 * (2 * z.1 2 * (z.1 0 * z.2 0 + z.1 1 * z.2 1)) by ring,
    mul_div_mul_left _ _ hl2]

/-- `carnotDilation lam` preserves `coordThetaPrincipal` for `0 < lam`. -/
theorem coordThetaPrincipal_carnotDilation {lam : ℝ} (hlam : 0 < lam) (z : PhaseSpace) :
    coordThetaPrincipal (carnotDilation lam z) = coordThetaPrincipal z := by
  rw [coordThetaPrincipal_def, coordThetaPrincipal_def]
  simp only [carnotDilation_fst_zero, carnotDilation_fst_one]
  have hcoe : ((lam * z.1 0 : ℝ) : ℂ) + ((lam * z.1 1 : ℝ) : ℂ) * Complex.I =
      (lam : ℂ) * ((z.1 0 : ℂ) + (z.1 1 : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_mul]; ring
  rw [hcoe, Complex.arg_real_mul _ hlam]

/-- `carnotDilation lam` preserves `coordThetaCircle` for `0 < lam`. -/
theorem coordThetaCircle_carnotDilation {lam : ℝ} (hlam : 0 < lam) (z : PhaseSpace) :
    coordThetaCircle (carnotDilation lam z) = coordThetaCircle z := by
  rw [coordThetaCircle_def, coordThetaCircle_def, coordThetaPrincipal_carnotDilation hlam]

/-- `carnotDilation lam` shifts the `s` coordinate of `chartToPhaseSpace` by `Real.log lam`. -/
theorem carnotDilation_chartToPhaseSpace {lam : ℝ} (hlam : 0 < lam)
    (s theta u p_s p_theta p_u : ℝ) :
    carnotDilation lam (chartToPhaseSpace s theta u p_s p_theta p_u) =
      chartToPhaseSpace (s + Real.log lam) theta u p_s p_theta p_u := by
  have hexp1 : Real.exp (s + Real.log lam) = lam * Real.exp s := by
    rw [Real.exp_add, Real.exp_log hlam]; ring
  have hexp2 : Real.exp (2 * (s + Real.log lam)) = lam ^ 2 * Real.exp (2 * s) := by
    rw [show 2 * (s + Real.log lam) = 2 * s + (Real.log lam + Real.log lam) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hlam]; ring
  have hexpn2 : Real.exp (-2 * (s + Real.log lam)) = (lam ^ 2)⁻¹ * Real.exp (-2 * s) := by
    rw [neg_mul, Real.exp_neg, hexp2, neg_mul, Real.exp_neg, mul_inv]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i
    · change lam * (chartToPhaseSpace s theta u p_s p_theta p_u).1 0 =
        (chartToPhaseSpace (s + Real.log lam) theta u p_s p_theta p_u).1 0
      rw [chartToPhaseSpace_fst_zero, chartToPhaseSpace_fst_zero, hexp1]; ring
    · change lam * (chartToPhaseSpace s theta u p_s p_theta p_u).1 1 =
        (chartToPhaseSpace (s + Real.log lam) theta u p_s p_theta p_u).1 1
      rw [chartToPhaseSpace_fst_one, chartToPhaseSpace_fst_one, hexp1]; ring
    · change lam ^ 2 * (chartToPhaseSpace s theta u p_s p_theta p_u).1 2 =
        (chartToPhaseSpace (s + Real.log lam) theta u p_s p_theta p_u).1 2
      rw [chartToPhaseSpace_fst_two, chartToPhaseSpace_fst_two, hexp2]; ring
  · ext i; fin_cases i
    · change lam⁻¹ * (chartToPhaseSpace s theta u p_s p_theta p_u).2 0 =
        (chartToPhaseSpace (s + Real.log lam) theta u p_s p_theta p_u).2 0
      dsimp only [chartToPhaseSpace_def, configEquivProd_symm_apply_zero]
      rw [hexp1]
      by_cases hsq : Real.sqrt (Real.cos u) = 0
      · simp [hsq]
      · have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos _).ne'
        field_simp
    · change lam⁻¹ * (chartToPhaseSpace s theta u p_s p_theta p_u).2 1 =
        (chartToPhaseSpace (s + Real.log lam) theta u p_s p_theta p_u).2 1
      dsimp only [chartToPhaseSpace_def, configEquivProd_symm_apply_one]
      rw [hexp1]
      by_cases hsq : Real.sqrt (Real.cos u) = 0
      · simp [hsq]
      · have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos _).ne'
        field_simp
    · change (lam ^ 2)⁻¹ * (chartToPhaseSpace s theta u p_s p_theta p_u).2 2 =
        (chartToPhaseSpace (s + Real.log lam) theta u p_s p_theta p_u).2 2
      rw [chartToPhaseSpace_snd_two, chartToPhaseSpace_snd_two, hexpn2]; ring

/-! ### Continuous angle lift along off-$z$-axis orbits -/

/-- Instantaneous angular velocity $\dot{\theta} = p_\theta / R + p_z / 2$ along orbits. -/
def coordThetaDot (z : PhaseSpace) : ℝ := angMom z / planarRadiusSq z.1 + z.2 2 / 2

/-- Unfolding `coordThetaDot`. -/
theorem coordThetaDot_def (z : PhaseSpace) :
    coordThetaDot z = angMom z / planarRadiusSq z.1 + z.2 2 / 2 := rfl

/-- `coordThetaDot` is invariant under `zAxisRotation`. -/
@[simp] theorem coordThetaDot_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    coordThetaDot (zAxisRotation phi z) = coordThetaDot z := by
  rw [coordThetaDot_def, coordThetaDot_def, ← coordPtheta_def, ← coordPtheta_def,
    coordPtheta_zAxisRotation, planarRadiusSq_zAxisRotation, zAxisRotation_snd_two]

/-- Continuous angle lift
$\theta(t) = \theta_{\mathrm{prin}}(c(t_0)) + \int_{t_0}^t \dot{\theta}(c(\tau))\, d\tau$
along a curve `c`. -/
def angleLift (c : ℝ → PhaseSpace) (t₀ t : ℝ) : ℝ :=
  coordThetaPrincipal (c t₀) + ∫ τ in t₀..t, coordThetaDot (c τ)

/-- Unfolding `angleLift`. -/
theorem angleLift_def (c : ℝ → PhaseSpace) (t₀ t : ℝ) :
    angleLift c t₀ t = coordThetaPrincipal (c t₀) + ∫ τ in t₀..t, coordThetaDot (c τ) := rfl

/-- `angleLift c t₀ t₀ = coordThetaPrincipal (c t₀)`. -/
@[simp] theorem angleLift_self (c : ℝ → PhaseSpace) (t₀ : ℝ) :
    angleLift c t₀ t₀ = coordThetaPrincipal (c t₀) := by simp [angleLift_def]

private lemma continuousOn_coordThetaDot {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) :
    ContinuousOn (fun τ ↦ coordThetaDot (c τ)) I := by
  let qC (i : Fin 3) : ContinuousOn (fun τ ↦ (c τ).1 i) I :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn hc.continuousOn)
  let pC (i : Fin 3) : ContinuousOn (fun τ ↦ (c τ).2 i) I :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn hc.continuousOn)
  have hang : ContinuousOn (fun τ ↦ angMom (c τ)) I := by
    rw [show (fun τ ↦ angMom (c τ)) = fun τ ↦ (c τ).1 0 * (c τ).2 1 - (c τ).1 1 * (c τ).2 0
      from funext fun τ ↦ angMom_def (c τ)]
    exact ((qC 0).mul (pC 1)).sub ((qC 1).mul (pC 0))
  have hR : ContinuousOn (fun τ ↦ planarRadiusSq (c τ).1) I := by
    rw [show (fun τ ↦ planarRadiusSq (c τ).1) = fun τ ↦ (c τ).1 0 ^ 2 + (c τ).1 1 ^ 2
      from funext fun τ ↦ planarRadiusSq_def (c τ).1]
    exact ((qC 0).pow 2).add ((qC 1).pow 2)
  rw [show (fun τ ↦ coordThetaDot (c τ)) =
      fun τ ↦ angMom (c τ) / planarRadiusSq (c τ).1 + (c τ).2 2 / 2
    from funext fun τ ↦ coordThetaDot_def (c τ)]
  exact (hang.div hR fun τ hτ ↦ (mem_offZAxisDomain_iff (c τ)).1 (hoff τ hτ)).add
    ((pC 2).div_const 2)

/-- Interior derivative of `angleLift`: if `t` lies in the interior of an order-connected orbit
domain `I` avoiding the $z$-axis, then `angleLift c t₀` has derivative `coordThetaDot (c t)` at
`t`. -/
theorem hasDerivAt_angleLift_of_mem_interior {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hI : I.OrdConnected) (hc : IsKhOrbitOn c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ interior I) :
    HasDerivAt (angleLift c t₀) (coordThetaDot (c t)) t := by
  have hcont : ContinuousOn (fun τ ↦ coordThetaDot (c τ)) I := continuousOn_coordThetaDot hc hoff
  have hint : IntervalIntegrable (fun τ ↦ coordThetaDot (c τ)) volume t₀ t :=
    (hcont.mono (hI.uIcc_subset ht₀ (interior_subset ht))).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ coordThetaDot (c τ)) (𝓝 t) :=
    (hcont.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t ht
  have hca : ContinuousAt (fun τ ↦ coordThetaDot (c τ)) t :=
    hcont.continuousAt (mem_interior_iff_mem_nhds.1 ht)
  rw [show angleLift c t₀ = fun s ↦ coordThetaPrincipal (c t₀) + ∫ τ in t₀..s, coordThetaDot (c τ)
    from funext (angleLift_def c t₀)]
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_add _

/-- Along an orbit on an open order-connected interval `I` avoiding the $z$-axis,
`angleLift c t₀` has derivative `coordThetaDot (c t)` at every `t ∈ I`. -/
theorem hasDerivAt_angleLift {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hIopen : IsOpen I) (hI : I.OrdConnected) (hc : IsKhOrbitOn c I)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivAt (angleLift c t₀) (coordThetaDot (c t)) t :=
  hasDerivAt_angleLift_of_mem_interior hI hc hoff ht₀ (by rwa [hIopen.interior_eq])

private lemma hasDerivAt_coord_fst {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    HasDerivAt (fun s ↦ (c s).1 i) ((hamiltonianField (c t)).1 i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)).hasFDerivAt.comp_hasDerivAt t
    (hc t ht).2

private lemma hasDerivAt_coord_snd {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    HasDerivAt (fun s ↦ (c s).2 i) ((hamiltonianField (c t)).2 i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
    (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)).hasFDerivAt.comp_hasDerivAt t
    (hc t ht).2

private lemma hasDerivAt_planarRadiusSq_orbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ planarRadiusSq (c s).1)
      (2 * ((c t).1 0 * (hamiltonianField (c t)).1 0 +
        (c t).1 1 * (hamiltonianField (c t)).1 1)) t := by
  rw [show (fun s ↦ planarRadiusSq (c s).1) = fun s ↦ (c s).1 0 ^ 2 + (c s).1 1 ^ 2
    from funext fun s ↦ planarRadiusSq_def (c s).1]
  exact (((hasDerivAt_coord_fst hc ht 0).pow 2).add
    ((hasDerivAt_coord_fst hc ht 1).pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_unitPolar {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun s ↦ (c s).1 0 / Real.sqrt (planarRadiusSq (c s).1))
        (-((c x).1 1 / Real.sqrt (planarRadiusSq (c x).1)) * coordThetaDot (c x)) x ∧
      HasDerivAt (fun s ↦ (c s).1 1 / Real.sqrt (planarRadiusSq (c s).1))
        (((c x).1 0 / Real.sqrt (planarRadiusSq (c x).1)) * coordThetaDot (c x)) x := by
  have hmem : c x ∈ puncturedDomain := (hc x hx).1
  obtain ⟨hR_pos, _, _⟩ := offZAxis_pos_facts (hoff x hx)
  have hr_ne : Real.sqrt (planarRadiusSq (c x).1) ≠ 0 := (Real.sqrt_pos.2 hR_pos).ne'
  have hR_ne : planarRadiusSq (c x).1 ≠ 0 := hR_pos.ne'
  have hsq : Real.sqrt (planarRadiusSq (c x).1) ^ 2 = planarRadiusSq (c x).1 :=
    Real.sq_sqrt hR_pos.le
  have hr_d : HasDerivAt (fun s ↦ Real.sqrt (planarRadiusSq (c s).1))
      (((c x).1 0 * (hamiltonianField (c x)).1 0 +
        (c x).1 1 * (hamiltonianField (c x)).1 1) /
          Real.sqrt (planarRadiusSq (c x).1)) x :=
    ((hasDerivAt_planarRadiusSq_orbit hc hx).sqrt hR_pos.ne').congr_deriv (by ring)
  refine ⟨((hasDerivAt_coord_fst hc hx 0).div hr_d hr_ne).congr_deriv ?_,
    ((hasDerivAt_coord_fst hc hx 1).div hr_d hr_ne).congr_deriv ?_⟩
  · simp only [coordThetaDot_def, angMom_def, hamiltonianField_fst_zero hmem,
      hamiltonianField_fst_one hmem, momX_apply, momY_apply]
    field_simp; rw [hsq, planarRadiusSq_def]; ring
  · simp only [coordThetaDot_def, angMom_def, hamiltonianField_fst_zero hmem,
      hamiltonianField_fst_one hmem, momX_apply, momY_apply]
    field_simp; rw [hsq, planarRadiusSq_def]; ring

private lemma eq_of_continuousOn_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : f t = f a := by
  by_contra hne
  have hat : a < t := lt_of_le_of_ne ht.1 fun h ↦ hne (by rw [← h])
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hat
    (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans_le ht.2⟩
  rcases div_eq_zero_iff.1 hslope.symm with h0 | h0
  · exact hne (sub_eq_zero.1 h0)
  · exact (sub_pos.2 hat).ne' h0

/-- Along an orbit on an order-connected interval `I` avoiding the $z$-axis, the continuous angle
lift `angleLift c t₀` recovers the planar polar coordinates `(x(t), y(t))` everywhere on `I`. -/
theorem angleLift_eq_polar {c : ℝ → PhaseSpace} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : IsKhOrbitOn c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (c t).1 0 = Real.sqrt (planarRadiusSq (c t).1) * Real.cos (angleLift c t₀ t) ∧
      (c t).1 1 = Real.sqrt (planarRadiusSq (c t).1) * Real.sin (angleLift c t₀ t) := by
  rcases eq_or_ne t t₀ with rfl | hne
  · simp [sqrt_planarRadiusSq_mul_cos_coordThetaPrincipal,
      sqrt_planarRadiusSq_mul_sin_coordThetaPrincipal]
  set a := min t₀ t; set b := max t₀ t
  have hab : a < b := min_lt_max.2 hne.symm
  have hIcc_sub : Set.Icc a b ⊆ I := hI.uIcc_subset ht₀ ht
  let qC (i : Fin 3) : ContinuousOn (fun s ↦ (c s).1 i) (Set.Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn (hc.continuousOn.mono hIcc_sub))
  have hcont_r : ContinuousOn (fun s ↦ Real.sqrt (planarRadiusSq (c s).1)) (Set.Icc a b) := by
    rw [show (fun s ↦ Real.sqrt (planarRadiusSq (c s).1)) =
        fun s ↦ Real.sqrt ((c s).1 0 ^ 2 + (c s).1 1 ^ 2)
      from funext fun s ↦ congrArg Real.sqrt (planarRadiusSq_def (c s).1)]
    exact (((qC 0).pow 2).add ((qC 1).pow 2)).sqrt
  have hr_ne : ∀ s ∈ Set.Icc a b, Real.sqrt (planarRadiusSq (c s).1) ≠ 0 := fun s hs ↦
    (Real.sqrt_pos.2 (offZAxis_pos_facts (hoff s (hIcc_sub hs))).1).ne'
  have hcont_θ : ContinuousOn (angleLift c t₀) (Set.Icc a b) := by
    have hint : IntervalIntegrable (fun τ ↦ coordThetaDot (c τ)) volume a b :=
      ((continuousOn_coordThetaDot hc hoff).mono
        (Set.uIcc_of_le hab.le ▸ hIcc_sub)).intervalIntegrable
    have ht₀_mem : t₀ ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le]; exact ⟨min_le_left t₀ t, le_max_left t₀ t⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint ht₀_mem
    rw [Set.uIcc_of_le hab.le] at hprim
    exact continuousOn_const.add hprim
  let u : ℝ → ℝ := fun s ↦ (c s).1 0 / Real.sqrt (planarRadiusSq (c s).1)
  let v : ℝ → ℝ := fun s ↦ (c s).1 1 / Real.sqrt (planarRadiusSq (c s).1)
  let A : ℝ → ℝ := fun s ↦ u s * Real.cos (angleLift c t₀ s) + v s * Real.sin (angleLift c t₀ s)
  let B : ℝ → ℝ := fun s ↦ v s * Real.cos (angleLift c t₀ s) - u s * Real.sin (angleLift c t₀ s)
  have hcont_A : ContinuousOn A (Set.Icc a b) :=
    (((qC 0).div hcont_r hr_ne).mul (Real.continuous_cos.comp_continuousOn hcont_θ)).add
      (((qC 1).div hcont_r hr_ne).mul (Real.continuous_sin.comp_continuousOn hcont_θ))
  have hcont_B : ContinuousOn B (Set.Icc a b) :=
    (((qC 1).div hcont_r hr_ne).mul (Real.continuous_cos.comp_continuousOn hcont_θ)).sub
      (((qC 0).div hcont_r hr_ne).mul (Real.continuous_sin.comp_continuousOn hcont_θ))
  have hderiv_AB : ∀ x ∈ Set.Ioo a b, HasDerivAt A 0 x ∧ HasDerivAt B 0 x := fun x hx ↦ by
    have hθ_d := hasDerivAt_angleLift_of_mem_interior hI hc hoff ht₀
      (interior_mono (Set.Ioo_subset_Icc_self.trans hIcc_sub) (by rwa [isOpen_Ioo.interior_eq]))
    obtain ⟨hu_d, hv_d⟩ := hasDerivAt_unitPolar hc hoff (hIcc_sub (Set.Ioo_subset_Icc_self hx))
    exact ⟨((hu_d.mul hθ_d.cos).add (hv_d.mul hθ_d.sin)).congr_deriv (by ring),
      ((hv_d.mul hθ_d.cos).sub (hu_d.mul hθ_d.sin)).congr_deriv (by ring)⟩
  have ht₀_Icc : t₀ ∈ Set.Icc a b := ⟨min_le_left t₀ t, le_max_left t₀ t⟩
  have ht_Icc : t ∈ Set.Icc a b := ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  have hA_eq : A t = A t₀ :=
    (eq_of_continuousOn_hasDerivAt_zero_Ioo hcont_A (fun x hx ↦ (hderiv_AB x hx).1) ht_Icc).trans
      (eq_of_continuousOn_hasDerivAt_zero_Ioo hcont_A (fun x hx ↦ (hderiv_AB x hx).1)
        ht₀_Icc).symm
  have hB_eq : B t = B t₀ :=
    (eq_of_continuousOn_hasDerivAt_zero_Ioo hcont_B (fun x hx ↦ (hderiv_AB x hx).2) ht_Icc).trans
      (eq_of_continuousOn_hasDerivAt_zero_Ioo hcont_B (fun x hx ↦ (hderiv_AB x hx).2)
        ht₀_Icc).symm
  have hr₀_ne : Real.sqrt (planarRadiusSq (c t₀).1) ≠ 0 := hr_ne t₀ ht₀_Icc
  have hu₀ : u t₀ = Real.cos (angleLift c t₀ t₀) := by
    dsimp only [u]; rw [angleLift_self, ← sqrt_planarRadiusSq_mul_cos_coordThetaPrincipal (c t₀)]
    field_simp
  have hv₀ : v t₀ = Real.sin (angleLift c t₀ t₀) := by
    dsimp only [v]; rw [angleLift_self, ← sqrt_planarRadiusSq_mul_sin_coordThetaPrincipal (c t₀)]
    field_simp
  have hA₁ : A t = 1 := by
    rw [hA_eq]; dsimp only [A]; rw [hu₀, hv₀, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hB₀ : B t = 0 := by rw [hB_eq]; dsimp only [B]; rw [hu₀, hv₀]; ring
  have hu_t : u t = Real.cos (angleLift c t₀ t) := by
    linear_combination Real.cos (angleLift c t₀ t) * hA₁ - Real.sin (angleLift c t₀ t) * hB₀ -
      u t * Real.cos_sq_add_sin_sq (angleLift c t₀ t)
  have hv_t : v t = Real.sin (angleLift c t₀ t) := by
    linear_combination Real.sin (angleLift c t₀ t) * hA₁ + Real.cos (angleLift c t₀ t) * hB₀ -
      v t * Real.cos_sq_add_sin_sq (angleLift c t₀ t)
  have hrt_ne : Real.sqrt (planarRadiusSq (c t).1) ≠ 0 := hr_ne t ht_Icc
  exact ⟨by dsimp only [u] at hu_t; exact (div_eq_iff hrt_ne).1 hu_t |>.trans (mul_comm _ _),
    by dsimp only [v] at hv_t; exact (div_eq_iff hrt_ne).1 hv_t |>.trans (mul_comm _ _)⟩

/-- The circle projection of `angleLift c t₀ t` agrees with `coordThetaCircle (c t)` on `I`. -/
theorem coordThetaCircle_angleLift {c : ℝ → PhaseSpace} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : IsKhOrbitOn c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (angleLift c t₀ t : Real.Angle) = coordThetaCircle (c t) := by
  obtain ⟨hx, hy⟩ := angleLift_eq_polar hI hc hoff ht₀ ht
  have hr : 0 < Real.sqrt (planarRadiusSq (c t).1) :=
    Real.sqrt_pos.2 (offZAxis_pos_facts (hoff t ht)).1
  rw [coordThetaCircle_def, coordThetaPrincipal_def, hx, hy]
  have hcoe : ((Real.sqrt (planarRadiusSq (c t).1) * Real.cos (angleLift c t₀ t) : ℝ) : ℂ) +
      ((Real.sqrt (planarRadiusSq (c t).1) * Real.sin (angleLift c t₀ t) : ℝ) : ℂ) * Complex.I =
      ((Real.sqrt (planarRadiusSq (c t).1) : ℝ) : ℂ) *
        (Real.Angle.cos (angleLift c t₀ t : Real.Angle) +
          Real.Angle.sin (angleLift c t₀ t : Real.Angle) * Complex.I) := by
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_mul]; ring
  rw [hcoe, Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr]

/-- Reconstructing `c t` along an off-$z$-axis orbit via `chartToPhaseSpace` and `angleLift`. -/
theorem chartToPhaseSpace_angleLift {c : ℝ → PhaseSpace} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : IsKhOrbitOn c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    chartToPhaseSpace (coordS (c t)) (angleLift c t₀ t) (coordU (c t)) (coordPs (c t))
      (coordPtheta (c t)) (coordPu (c t)) = c t :=
  chartToPhaseSpace_eq_self (hoff t ht) (angleLift_eq_polar hI hc hoff ht₀ ht).1
    (angleLift_eq_polar hI hc hoff ht₀ ht).2

/-- Angle lift increments are invariant under `zAxisRotation`. -/
theorem angleLift_sub_eq_of_zAxisRotation (c : ℝ → PhaseSpace) (phi t₀ t₂ : ℝ) :
    angleLift (fun t ↦ zAxisRotation phi (c t)) t₀ t₂ -
        angleLift (fun t ↦ zAxisRotation phi (c t)) t₀ t₀ =
      angleLift c t₀ t₂ - angleLift c t₀ t₀ := by
  simp only [angleLift_def, intervalIntegral.integral_same, add_zero, add_sub_cancel_left,
    coordThetaDot_zAxisRotation]

/-- Rotating `(c t₀)` by the angle increment `angleLift c t₀ t₂ - angleLift c t₀ t₀` aligns
its planar direction `(x, y)` with `angleLift c t₀ t₂`. -/
theorem zAxisRotation_angleLift_polar {c : ℝ → PhaseSpace} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : IsKhOrbitOn c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t₂ : ℝ}
    (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) :
    let phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
    (zAxisRotation phi (c t₀)).1 0 =
        Real.sqrt (planarRadiusSq (c t₀).1) * Real.cos (angleLift c t₀ t₂) ∧
      (zAxisRotation phi (c t₀)).1 1 =
        Real.sqrt (planarRadiusSq (c t₀).1) * Real.sin (angleLift c t₀ t₂) ∧
      coordThetaCircle (zAxisRotation phi (c t₀)) = coordThetaCircle (c t₂) := by
  intro phi
  obtain ⟨hx₀, hy₀⟩ := angleLift_eq_polar hI hc hoff ht₀ ht₀
  have hang : angleLift c t₀ t₀ + phi = angleLift c t₀ t₂ := by dsimp only [phi]; ring
  have hx' : (zAxisRotation phi (c t₀)).1 0 =
      Real.sqrt (planarRadiusSq (c t₀).1) * Real.cos (angleLift c t₀ t₂) := by
    rw [zAxisRotation_fst_zero, hx₀, hy₀, ← hang, Real.cos_add]; ring
  have hy' : (zAxisRotation phi (c t₀)).1 1 =
      Real.sqrt (planarRadiusSq (c t₀).1) * Real.sin (angleLift c t₀ t₂) := by
    rw [zAxisRotation_fst_one, hx₀, hy₀, ← hang, Real.sin_add]; ring
  refine ⟨hx', hy', ?_⟩
  rw [coordThetaCircle_zAxisRotation phi (hoff t₀ ht₀),
    ← coordThetaCircle_angleLift hI hc hoff ht₀ ht₀,
    ← coordThetaCircle_angleLift hI hc hoff ht₀ ht₂, ← Real.Angle.coe_add, hang]

/-! ### Hamiltonian in adapted coordinates and coordinate ODEs -/

/-- Symmetric $3 \times 3$ matrix entering the kinetic quadratic form in adapted coordinates. -/
def coordMatrix (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos u
    | 0, 1 => Real.sin u
    | 0, 2 => 0
    | 1, 0 => Real.sin u
    | 1, 1 => (Real.cos u)⁻¹
    | 1, 2 => 2 * Real.cos u
    | 2, 0 => 0
    | 2, 1 => 2 * Real.cos u
    | 2, 2 => 4 * Real.cos u

/-- Unfolding entries of `coordMatrix`. -/
theorem coordMatrix_apply (u : ℝ) (i j : Fin 3) :
    coordMatrix u i j = match i, j with
      | 0, 0 => Real.cos u
      | 0, 1 => Real.sin u
      | 0, 2 => 0
      | 1, 0 => Real.sin u
      | 1, 1 => (Real.cos u)⁻¹
      | 1, 2 => 2 * Real.cos u
      | 2, 0 => 0
      | 2, 1 => 2 * Real.cos u
      | 2, 2 => 4 * Real.cos u := rfl

/-- `coordMatrix u` is symmetric for every $u$. -/
theorem coordMatrix_isSymm (u : ℝ) : (coordMatrix u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Quadratic form $p^T M(u) p$ of the kinetic energy in adapted momenta $(p_s, p_\theta, p_u)$. -/
def coordQuadraticForm (u p_s p_theta p_u : ℝ) : ℝ :=
  Real.cos u * p_s ^ 2 + 2 * Real.sin u * p_s * p_theta + (Real.cos u)⁻¹ * p_theta ^ 2 +
    4 * Real.cos u * p_theta * p_u + 4 * Real.cos u * p_u ^ 2

/-- Unfolding `coordQuadraticForm`. -/
theorem coordQuadraticForm_def (u p_s p_theta p_u : ℝ) :
    coordQuadraticForm u p_s p_theta p_u =
      Real.cos u * p_s ^ 2 + 2 * Real.sin u * p_s * p_theta + (Real.cos u)⁻¹ * p_theta ^ 2 +
        4 * Real.cos u * p_theta * p_u + 4 * Real.cos u * p_u ^ 2 := rfl

/-- `coordQuadraticForm` equals the matrix quadratic form $v^T \mathrm{coordMatrix}(u) v$. -/
theorem coordQuadraticForm_eq_dotProduct (u p_s p_theta p_u : ℝ) :
    let v : Fin 3 → ℝ := fun i ↦ match i with
      | 0 => p_s
      | 1 => p_theta
      | 2 => p_u
    v ⬝ᵥ (coordMatrix u *ᵥ v) = coordQuadraticForm u p_s p_theta p_u := by
  intro v
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, coordMatrix_apply, v,
    coordQuadraticForm_def]
  ring

private lemma planarRadiusSq_mul_momSq (z : PhaseSpace) :
    planarRadiusSq z.1 * (z.2 0 ^ 2 + z.2 1 ^ 2) =
      (z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 + angMom z ^ 2 := by
  rw [planarRadiusSq_def, angMom_def]; ring

private lemma kineticEnergy_eq_polar {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    kineticEnergy z =
      ((z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 + angMom z ^ 2) / (2 * planarRadiusSq z.1) +
        angMom z * z.2 2 / 2 + planarRadiusSq z.1 * z.2 2 ^ 2 / 8 := by
  have hR_ne : planarRadiusSq z.1 ≠ 0 := (mem_offZAxisDomain_iff z).1 hz
  rw [kineticEnergy_def, momX_apply, momY_apply]
  field_simp
  rw [planarRadiusSq_def, angMom_def]
  ring

/-- **Hamiltonian in adapted coordinates**: on `offZAxisDomain`,
$H = \frac{1}{2} e^{-2s}\bigl(p^T M(u) p - \frac{1}{4\pi}\bigr)$. -/
theorem keplerHeisenbergH_eq_coordForm {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    keplerHeisenbergH z =
      (1 / 2 : ℝ) * Real.exp (-2 * coordS z) *
        (coordQuadraticForm (coordU z) (coordPs z) (coordPtheta z) (coordPu z) -
          1 / (4 * Real.pi)) := by
  obtain ⟨hR_pos, hμ_pos, hsqμ⟩ := offZAxis_pos_facts hz
  have hz_punc : z ∈ puncturedDomain := offZAxisDomain_subset_puncturedDomain hz
  have hR_ne : planarRadiusSq z.1 ≠ 0 := hR_pos.ne'
  have hμ_ne : koranyiNormFourth z.1 ≠ 0 := hμ_pos.ne'
  have hsqrtμ_ne : Real.sqrt (koranyiNormFourth z.1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hkin : kineticEnergy z =
      (1 / 2 : ℝ) * Real.exp (-2 * coordS z) *
        coordQuadraticForm (coordU z) (coordPs z) (coordPtheta z) (coordPu z) := by
    rw [kineticEnergy_eq_polar hz, exp_neg_two_mul_coordS hz_punc, coordQuadraticForm_def,
      cos_coordU_eq hz, sin_coordU_eq hz, coordPs_def, dilMom_def, coordPtheta_def, coordPu_def]
    field_simp; ring_nf; rw [hsqμ, koranyiNormFourth_def]; ring
  have hpot : keplerPotential z.1 =
      (1 / 2 : ℝ) * Real.exp (-2 * coordS z) * (-(1 / (4 * Real.pi))) := by
    rw [keplerPotential_def, exp_neg_two_mul_coordS hz_punc]; ring
  rw [keplerHeisenbergH_def, hkin, hpot]; ring

/-- Literal Hamiltonian formula $e^{-2s}\bigl(\frac{1}{2} p^T M(u) p - \frac{1}{4\pi}\bigr)$
with the missing $1/2$ factor on $-1/(4\pi)$. -/
def propCoordHLiteral (s u p_s p_theta p_u : ℝ) : ℝ :=
  Real.exp (-2 * s) * ((1 / 2 : ℝ) * coordQuadraticForm u p_s p_theta p_u - 1 / (4 * Real.pi))

/-- Unfolding `propCoordHLiteral`. -/
theorem propCoordHLiteral_def (s u p_s p_theta p_u : ℝ) :
    propCoordHLiteral s u p_s p_theta p_u =
      Real.exp (-2 * s) *
        ((1 / 2 : ℝ) * coordQuadraticForm u p_s p_theta p_u - 1 / (4 * Real.pi)) := rfl

/-- Counterexample showing `propCoordHLiteral` differs from `keplerHeisenbergH` by a factor of `2`
in the potential term at `(configEquivProd.symm (1, 0, 0), 0) ∈ offZAxisDomain`. -/
theorem propCoordH_literal_counterexample :
    let z₀ : PhaseSpace := (configEquivProd.symm (1, 0, 0), 0)
    z₀ ∈ offZAxisDomain ∧
      keplerHeisenbergH z₀ = -1 / (8 * Real.pi) ∧
      propCoordHLiteral (coordS z₀) (coordU z₀) (coordPs z₀) (coordPtheta z₀) (coordPu z₀) =
        -1 / (4 * Real.pi) ∧
      propCoordHLiteral (coordS z₀) (coordU z₀) (coordPs z₀) (coordPtheta z₀) (coordPu z₀) ≠
        keplerHeisenbergH z₀ := by
  intro z₀
  have hR : planarRadiusSq z₀.1 = 1 := by simp [z₀, planarRadiusSq_def]
  have hμ : koranyiNormFourth z₀.1 = 1 := by simp [z₀, koranyiNormFourth_def, hR]
  have hoff : z₀ ∈ offZAxisDomain := by rw [mem_offZAxisDomain_iff, hR]; exact one_ne_zero
  have hH : keplerHeisenbergH z₀ = -1 / (8 * Real.pi) := by
    simp [keplerHeisenbergH_def, kineticEnergy_def, keplerPotential_def, momX_apply, momY_apply,
      hμ, z₀]
  have hlit : propCoordHLiteral (coordS z₀) (coordU z₀) (coordPs z₀) (coordPtheta z₀)
      (coordPu z₀) = -1 / (4 * Real.pi) := by
    simp [propCoordHLiteral_def, coordQuadraticForm_def, coordS_def, coordU_def, coordPs_def,
      dilMom_def, coordPtheta_def, angMom_def, coordPu_def, hμ, z₀]; ring
  refine ⟨hoff, hH, hlit, ?_⟩
  rw [hH, hlit]
  intro heq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h8 : (-1 : ℝ) / (4 * Real.pi) * (8 * Real.pi) = -1 / (8 * Real.pi) * (8 * Real.pi) :=
    congrArg (· * (8 * Real.pi)) heq
  field_simp at h8; linarith

/-- On `offZAxisDomain`, `coordThetaDot` agrees with the Hamiltonian partial derivative
$\partial H / \partial p_\theta = e^{-2s}(\sin u\, p_s + (\cos u)^{-1} p_\theta +
2\cos u\, p_u)$. -/
theorem coordThetaDot_eq {z : PhaseSpace} (hz : z ∈ offZAxisDomain) :
    coordThetaDot z =
      Real.exp (-2 * coordS z) *
        (Real.sin (coordU z) * coordPs z + (Real.cos (coordU z))⁻¹ * coordPtheta z +
          2 * Real.cos (coordU z) * coordPu z) := by
  obtain ⟨hR_pos, hμ_pos, hsqμ⟩ := offZAxis_pos_facts hz
  have hR_ne : planarRadiusSq z.1 ≠ 0 := hR_pos.ne'
  have hsqrtμ_ne : Real.sqrt (koranyiNormFourth z.1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  rw [coordThetaDot_def, exp_neg_two_mul_coordS (offZAxisDomain_subset_puncturedDomain hz),
    sin_coordU_eq hz, cos_coordU_eq hz, coordPs_def, dilMom_def, coordPtheta_def, coordPu_def]
  field_simp
  ring_nf
  rw [hsqμ, koranyiNormFourth_def]
  ring

private lemma xy_dot_horiz {z : PhaseSpace} :
    z.1 0 * momX z + z.1 1 * momY z = z.1 0 * z.2 0 + z.1 1 * z.2 1 := by
  rw [momX_apply, momY_apply]; ring

private lemma xy_cross_horiz {z : PhaseSpace} :
    z.1 0 * momY z - z.1 1 * momX z = angMom z + planarRadiusSq z.1 * z.2 2 / 2 := by
  rw [momX_apply, momY_apply, angMom_def, planarRadiusSq_def]; ring

/-- Derivative of `coordS` along any Kepler-Heisenberg orbit passing through `offZAxisDomain` at
`t`. -/
theorem hasDerivAt_coordS {c : ℝ → PhaseSpace} {I : Set ℝ} (hc : IsKhOrbitOn c I)
    {t : ℝ} (ht : t ∈ I) (hoff : c t ∈ offZAxisDomain) :
    HasDerivAt (fun s ↦ coordS (c s))
      (Real.exp (-2 * coordS (c t)) *
        (Real.cos (coordU (c t)) * coordPs (c t) + Real.sin (coordU (c t)) * coordPtheta (c t)))
      t := by
  have hmem : c t ∈ puncturedDomain := (hc t ht).1
  obtain ⟨_, hμ_pos, hsqμ⟩ := offZAxis_pos_facts hoff
  have hμ_ne : koranyiNormFourth (c t).1 ≠ 0 := hμ_pos.ne'
  have hsqrtμ_ne : Real.sqrt (koranyiNormFourth (c t).1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hμ_d : HasDerivAt (fun s ↦ koranyiNormFourth (c s).1)
      (4 * planarRadiusSq (c t).1 * ((c t).1 0 * (hamiltonianField (c t)).1 0 +
        (c t).1 1 * (hamiltonianField (c t)).1 1) +
        32 * (c t).1 2 * (hamiltonianField (c t)).1 2) t := by
    rw [show (fun s ↦ koranyiNormFourth (c s).1) =
        fun s ↦ planarRadiusSq (c s).1 ^ 2 + 16 * (c s).1 2 ^ 2
      from funext fun s ↦ koranyiNormFourth_def (c s).1]
    exact (((hasDerivAt_planarRadiusSq_orbit hc ht).pow 2).add
      (((hasDerivAt_coord_fst hc ht 2).pow 2).const_mul 16)).congr_deriv (by ring)
  have hs_d := (HasDerivAt.log hμ_d hμ_ne).const_mul (1 / 4 : ℝ)
  change HasDerivAt (fun s ↦ coordS (c s)) _ t at hs_d
  refine hs_d.congr_deriv ?_
  rw [exp_neg_two_mul_coordS hmem, cos_coordU_eq hoff, sin_coordU_eq hoff, coordPs_def,
    dilMom_def, coordPtheta_def, hamiltonianField_fst_zero hmem, hamiltonianField_fst_one hmem,
    hamiltonianField_fst_two hmem, xy_dot_horiz, xy_cross_horiz]
  field_simp
  ring_nf
  rw [hsqμ, koranyiNormFourth_def]

/-- Derivative of `coordU` along any Kepler-Heisenberg orbit passing through `offZAxisDomain` at
`t`. -/
theorem hasDerivAt_coordU {c : ℝ → PhaseSpace} {I : Set ℝ} (hc : IsKhOrbitOn c I)
    {t : ℝ} (ht : t ∈ I) (hoff : c t ∈ offZAxisDomain) :
    HasDerivAt (fun s ↦ coordU (c s))
      (Real.exp (-2 * coordS (c t)) *
        (2 * Real.cos (coordU (c t)) * coordPtheta (c t) +
          4 * Real.cos (coordU (c t)) * coordPu (c t))) t := by
  have hmem : c t ∈ puncturedDomain := (hc t ht).1
  obtain ⟨hR_pos, hμ_pos, hsqμ⟩ := offZAxis_pos_facts hoff
  have hR_ne : planarRadiusSq (c t).1 ≠ 0 := hR_pos.ne'
  have hμ_ne : koranyiNormFourth (c t).1 ≠ 0 := hμ_pos.ne'
  have hsqrtμ_ne : Real.sqrt (koranyiNormFourth (c t).1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have htan : 1 + (4 * (c t).1 2 / planarRadiusSq (c t).1) ^ 2 =
      koranyiNormFourth (c t).1 / planarRadiusSq (c t).1 ^ 2 := by
    rw [koranyiNormFourth_def]; field_simp; ring
  have hu_d := HasDerivAt.arctan
    (((hasDerivAt_coord_fst hc ht 2).const_mul (4 : ℝ)).div
      (hasDerivAt_planarRadiusSq_orbit hc ht) hR_ne)
  change HasDerivAt (fun s ↦ coordU (c s)) _ t at hu_d
  refine hu_d.congr_deriv ?_
  dsimp only [Pi.div_apply]
  rw [htan, exp_neg_two_mul_coordS hmem, cos_coordU_eq hoff, coordPtheta_def, coordPu_def,
    hamiltonianField_fst_zero hmem, hamiltonianField_fst_one hmem,
    hamiltonianField_fst_two hmem, xy_dot_horiz, xy_cross_horiz]
  field_simp
  ring_nf
  rw [hsqμ, koranyiNormFourth_def]

/-- Derivative of `coordPs` along any Kepler-Heisenberg orbit: $\dot{p}_s = 2 H$. -/
theorem hasDerivAt_coordPs {c : ℝ → PhaseSpace} {I : Set ℝ} (hc : IsKhOrbitOn c I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ coordPs (c s)) (2 * keplerHeisenbergH (c t)) t := by
  simpa only [coordPs_def] using hasDerivAt_dilMom_of_isKhOrbitOn hc ht

/-- Derivative of `coordPtheta` along any Kepler-Heisenberg orbit: $\dot{p}_\theta = 0$. -/
theorem hasDerivAt_coordPtheta {c : ℝ → PhaseSpace} {I : Set ℝ} (hc : IsKhOrbitOn c I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ coordPtheta (c s)) 0 t := by
  simpa only [coordPtheta_def] using hasDerivAt_angMom_of_isKhOrbitOn hc ht

private lemma hasDerivAt_xy_dot_pxpy_orbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ (c s).1 0 * (c s).2 0 + (c s).1 1 * (c s).2 1)
      ((c t).2 0 ^ 2 + (c t).2 1 ^ 2 - (1 / 4 : ℝ) * planarRadiusSq (c t).1 * (c t).2 2 ^ 2 -
        planarRadiusSq (c t).1 ^ 2 /
          (4 * Real.pi * koranyiNormFourth (c t).1 * Real.sqrt (koranyiNormFourth (c t).1))) t := by
  have hmem : c t ∈ puncturedDomain := (hc t ht).1
  have hμ_pos : 0 < koranyiNormFourth (c t).1 :=
    (koranyiNormFourth_pos_iff (c t).1).2 ((mem_puncturedDomain_iff (c t)).1 hmem)
  have hμ_ne : koranyiNormFourth (c t).1 ≠ 0 := hμ_pos.ne'
  have hsqrtμ_ne : Real.sqrt (koranyiNormFourth (c t).1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd := ((hasDerivAt_coord_fst hc ht 0).mul (hasDerivAt_coord_snd hc ht 0)).add
    ((hasDerivAt_coord_fst hc ht 1).mul (hasDerivAt_coord_snd hc ht 1))
  refine hd.congr_deriv ?_
  rw [hamiltonianField_fst_zero hmem, hamiltonianField_fst_one hmem,
    hamiltonianField_snd_zero hmem, hamiltonianField_snd_one hmem, momX_apply, momY_apply]
  field_simp
  rw [planarRadiusSq_def]
  ring

/-- Derivative of `coordPu` along any Kepler-Heisenberg orbit passing through `offZAxisDomain` at
`t`, matching $-\partial H / \partial u$. -/
theorem hasDerivAt_coordPu {c : ℝ → PhaseSpace} {I : Set ℝ} (hc : IsKhOrbitOn c I)
    {t : ℝ} (ht : t ∈ I) (hoff : c t ∈ offZAxisDomain) :
    HasDerivAt (fun s ↦ coordPu (c s))
      (Real.exp (-2 * coordS (c t)) *
        ((1 / 2 : ℝ) * Real.sin (coordU (c t)) * coordPs (c t) ^ 2 -
          Real.cos (coordU (c t)) * coordPs (c t) * coordPtheta (c t) -
          (1 / 2 : ℝ) * (Real.sin (coordU (c t)) / Real.cos (coordU (c t)) ^ 2) *
            coordPtheta (c t) ^ 2 +
          2 * Real.sin (coordU (c t)) * coordPtheta (c t) * coordPu (c t) +
          2 * Real.sin (coordU (c t)) * coordPu (c t) ^ 2)) t := by
  have hmem : c t ∈ puncturedDomain := (hc t ht).1
  obtain ⟨hR_pos, hμ_pos, hsqμ⟩ := offZAxis_pos_facts hoff
  have hR_ne : planarRadiusSq (c t).1 ≠ 0 := hR_pos.ne'
  have hμ_ne : koranyiNormFourth (c t).1 ≠ 0 := hμ_pos.ne'
  have hsqrtμ_ne : Real.sqrt (koranyiNormFourth (c t).1) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR_d := hasDerivAt_planarRadiusSq_orbit hc ht
  have hS_d := hasDerivAt_xy_dot_pxpy_orbit hc ht
  have hpu_d := (((hasDerivAt_coord_snd hc ht 2).const_mul (1 / 4 : ℝ)).mul hR_d).sub
    ((((hasDerivAt_coord_fst hc ht 2).const_mul (2 : ℝ)).mul hS_d).div hR_d hR_ne)
  change HasDerivAt (fun s ↦ coordPu (c s)) _ t at hpu_d
  refine hpu_d.congr_deriv ?_
  have hmid :
      (1 / 4 : ℝ) * (hamiltonianField (c t)).2 2 * planarRadiusSq (c t).1 +
          1 / 4 * (c t).2 2 *
            (2 * ((c t).1 0 * (hamiltonianField (c t)).1 0 +
              (c t).1 1 * (hamiltonianField (c t)).1 1)) -
        ((2 * (hamiltonianField (c t)).1 2 * ((c t).1 0 * (c t).2 0 + (c t).1 1 * (c t).2 1) +
            2 * (c t).1 2 * ((c t).2 0 ^ 2 + (c t).2 1 ^ 2 -
              1 / 4 * planarRadiusSq (c t).1 * (c t).2 2 ^ 2 -
              planarRadiusSq (c t).1 ^ 2 /
                (4 * Real.pi * koranyiNormFourth (c t).1 *
                  Real.sqrt (koranyiNormFourth (c t).1)))) *
            planarRadiusSq (c t).1 -
          2 * (c t).1 2 * ((c t).1 0 * (c t).2 0 + (c t).1 1 * (c t).2 1) *
            (2 * ((c t).1 0 * (hamiltonianField (c t)).1 0 +
              (c t).1 1 * (hamiltonianField (c t)).1 1))) /
          planarRadiusSq (c t).1 ^ 2 =
        -(angMom (c t) * ((c t).1 0 * (c t).2 0 + (c t).1 1 * (c t).2 1)) /
            planarRadiusSq (c t).1 +
          2 * (c t).1 2 * ((c t).1 0 * (c t).2 0 + (c t).1 1 * (c t).2 1) ^ 2 /
            planarRadiusSq (c t).1 ^ 2 -
          2 * (c t).1 2 * angMom (c t) ^ 2 / planarRadiusSq (c t).1 ^ 2 +
          (1 / 2 : ℝ) * (c t).1 2 * (c t).2 2 ^ 2 := by
    rw [hamiltonianField_fst_zero hmem, hamiltonianField_fst_one hmem,
      hamiltonianField_fst_two hmem, hamiltonianField_snd_two hmem, xy_dot_horiz, xy_cross_horiz]
    have hpxpy : (c t).2 0 ^ 2 + (c t).2 1 ^ 2 =
        (((c t).1 0 * (c t).2 0 + (c t).1 1 * (c t).2 1) ^ 2 + angMom (c t) ^ 2) /
          planarRadiusSq (c t).1 := by
      rw [← planarRadiusSq_mul_momSq, mul_div_cancel_left₀ _ hR_ne]
    rw [show (c t).2 0 ^ 2 + (c t).2 1 ^ 2 -
          1 / 4 * planarRadiusSq (c t).1 * (c t).2 2 ^ 2 =
        ((c t).2 0 ^ 2 + (c t).2 1 ^ 2) -
          1 / 4 * planarRadiusSq (c t).1 * (c t).2 2 ^ 2 by ring, hpxpy]
    field_simp
    ring
  dsimp only [Pi.mul_apply]
  rw [hmid, exp_neg_two_mul_coordS hmem, sin_coordU_eq hoff, cos_coordU_eq hoff, coordPs_def,
    dilMom_def, coordPtheta_def, coordPu_def]
  field_simp
  ring_nf
  rw [hsqμ, koranyiNormFourth_def]
  ring

end Papers.arxiv_1912_12375

end
