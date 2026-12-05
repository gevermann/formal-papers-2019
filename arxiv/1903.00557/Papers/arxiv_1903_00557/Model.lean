module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rosario Maggistro and Marta Zoppello,
"Optimal motion of a scallop: some case studies", arXiv:1903.00557 (v1),
https://arxiv.org/abs/1903.00557. Original paper copyright (c) 2019 Rosario Maggistro and
Marta Zoppello, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Scallop Swimmer Hydrodynamic Model and One-Switching Controllability

Formalization of the two-valve planar scallop swimmer hydrodynamic equations in low-Reynolds
viscous fluid (Resistive Force Theory) and inviscid irrotational ideal fluid (added-mass geodesic
dynamics), the Carathéodory chain-rule reduction of horizontal displacement along $L^1$ angular
velocity controls, Purcell's Scallop Theorem in any single fluid regime, the one-switching net
displacement formula, the exact algebraic factorization of the regime velocity difference, strict
monotonicity and unique switching-angle solvability on $(0, \pi / 2)$, and the paper's benchmark
swimmer parameters.

## Main declarations

* `Papers.«arxiv-1903.00557».resistiveDragForce`,
  `Papers.«arxiv-1903.00557».resistiveDragForceLinearMap`: Resistive Force Theory
  linear drag force density in $\mathbb{R}^2$ and its $\mathbb{R}$-linear map bundle.
* `Papers.«arxiv-1903.00557».scallopLinkTangent`, `Papers.«arxiv-1903.00557».scallopLinkNormal`,
  `Papers.«arxiv-1903.00557».eq_inner_scallopLinkTangent_add_scallopLinkNormal`: planar valve unit
  tangent and
  normal vectors, orthonormality, Parseval decomposition, and drag power dissipation
  (`Papers.«arxiv-1903.00557».inner_resistiveDragForce_self`,
  `Papers.«arxiv-1903.00557».inner_resistiveDragForce_scallopLink_neg`).
* `Papers.«arxiv-1903.00557».scallopViscousVel`, `Papers.«arxiv-1903.00557».scallopIdealVel`,
  `Papers.«arxiv-1903.00557».scallopSwitchedVel`:
  viscous ($V_1$), ideal ($V_2$), and regime-switched ($V_w$) velocity profiles, denominator
  positivity, real-analytic $C^\omega$ smoothness (`ContDiff ℝ ⊤`), global uniform bounds, and
  positivity on $(0, \pi / 2)$.
* `Papers.«arxiv-1903.00557».scallopViscousPrim`, `Papers.«arxiv-1903.00557».scallopIdealPrim`,
  `Papers.«arxiv-1903.00557».scallopOneSwitchDisp`:
  angle primitives $F_1, F_2$ and one-switching net displacement $F_2(\theta_1) - F_1(\theta_1)$,
  with `HasDerivAt` and continuity.
* `Papers.«arxiv-1903.00557».integral_comp_mul_deriv_of_eq_add_intervalIntegral`: Carathéodory
  change-of-variables
  identity $\int_{a_t}^{b_t} V(\theta(t)) u(t)\,dt = \int_{\theta(a_t)}^{\theta(b_t)} V(s)\,ds$
  for any continuous profile $V$ and $L^1$-controlled angle trajectory $\theta$.
* `Papers.«arxiv-1903.00557».scallop_zero_net_disp_of_periodic`,
  `Papers.«arxiv-1903.00557».scallopViscousVel_integral_eq_zero_of_periodic`,
  `Papers.«arxiv-1903.00557».scallopIdealVel_integral_eq_zero_of_periodic`: Scallop Theorem (zero
  net displacement
  under periodic valve strokes in a fixed fluid regime).
* `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_eq_add_integrals`: one-switching net displacement
  identity along
  any periodic $L^1$-controlled trajectory switching once from ideal to viscous dynamics.
* `Papers.«arxiv-1903.00557».scallopViscousVel_sub_scallopIdealVel`,
  `Papers.«arxiv-1903.00557».strictAntiOn_scallopOneSwitchDisp_Icc`,
  `Papers.«arxiv-1903.00557».strictMonoOn_scallopOneSwitchDisp_Icc`,
  `Papers.«arxiv-1903.00557».existsUnique_scallopOneSwitchDisp_eq`,
  `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_pos_iff`,
  `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_neg_iff`: exact
  velocity-difference factorization, strict monotonicity on $[0, \pi / 2]$, unique switching angle
  $\theta_1 \in (0, \pi / 2)$, and forward/backward displacement sign characterizations.
* `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_benchmark_zero_pos`,
  `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_benchmark_pi_div_two_neg`: verification of
  bidirectional
  controllability on the paper's benchmark swimmer parameters.

## Source correspondence

* `IEEEletters2.tex` (`arXiv:1903.00557v1`):
  - Section I, line 91 & Section II.B, line 214 (Scallop Theorem for periodic strokes):
    `Papers.«arxiv-1903.00557».scallop_zero_net_disp_of_periodic`,
    `Papers.«arxiv-1903.00557».scallopViscousVel_integral_eq_zero_of_periodic`,
    `Papers.«arxiv-1903.00557».scallopIdealVel_integral_eq_zero_of_periodic`.
  - Section II.A, eq. (1) (`\label{ForceByResistiveTheory}`, lines 188–192):
    `Papers.«arxiv-1903.00557».resistiveDragForce`,
    `Papers.«arxiv-1903.00557».resistiveDragForceLinearMap`,
    `Papers.«arxiv-1903.00557».scallopLinkTangent`, `Papers.«arxiv-1903.00557».scallopLinkNormal`,
    `Papers.«arxiv-1903.00557».inner_resistiveDragForce_self`.
  - Section II.A, eq. (2) (`\label{x_viscous}`, line 196):
    `Papers.«arxiv-1903.00557».scallopViscousVel`.
  - Section II.A, eq. (3) (line 207): `Papers.«arxiv-1903.00557».scallopIdealVel`,
    `Papers.«arxiv-1903.00557».scallopIdealVel_eq_div`.
  - Section II.A, line 212 (primitives $F_1, F_2$): `Papers.«arxiv-1903.00557».scallopViscousPrim`,
    `Papers.«arxiv-1903.00557».scallopIdealPrim`.
  - Section II.B, lines 215, 229 (regime-dependent profile $V_w$):
    `Papers.«arxiv-1903.00557».scallopSwitchedVel`.
  - Section III, lines 293–294 (one-switching displacement
    $\Delta x = F_2(\theta_1) - F_1(\theta_1)$ and existence/uniqueness of $\theta_1$):
    `Papers.«arxiv-1903.00557».scallopOneSwitchDisp`,
    `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_eq_add_integrals`,
    `Papers.«arxiv-1903.00557».existsUnique_scallopOneSwitchDisp_eq`.
  - Section IV.B, lines 798–803 (benchmark numerical parameters):
    `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_benchmark_zero_pos`,
    `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_benchmark_pi_div_two_neg`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_1903_00557

/-! ### Resistive Force Theory drag density and planar valve frame -/

/-- Linear drag force density
$-\xi \langle v, e \rangle e - \eta \langle v, e^\perp \rangle e^\perp$ exerted by a low-Reynolds
viscous fluid on a planar link segment moving with velocity `v`, with parallel and perpendicular
drag coefficients `ξ` and `η` along `e` and `ePerp`. -/
noncomputable def resistiveDragForce (ξ η : ℝ)
    (e ePerp v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -ξ • (inner ℝ v e • e) - η • (inner ℝ v ePerp • ePerp)

/-- Definitional expansion of `Papers.«arxiv-1903.00557».resistiveDragForce` as a velocity map. -/
theorem resistiveDragForce_def (ξ η : ℝ) (e ePerp : EuclideanSpace ℝ (Fin 2)) :
    resistiveDragForce ξ η e ePerp =
      fun v ↦ -ξ • (inner ℝ v e • e) - η • (inner ℝ v ePerp • ePerp) := rfl

@[simp, grind =]
theorem resistiveDragForce_apply (ξ η : ℝ) (e ePerp v : EuclideanSpace ℝ (Fin 2)) :
    resistiveDragForce ξ η e ePerp v =
      -ξ • (inner ℝ v e • e) - η • (inner ℝ v ePerp • ePerp) := rfl

/-- Additivity of `Papers.«arxiv-1903.00557».resistiveDragForce` in the segment velocity. -/
theorem resistiveDragForce_add (ξ η : ℝ) (e ePerp x y : EuclideanSpace ℝ (Fin 2)) :
    resistiveDragForce ξ η e ePerp (x + y) =
      resistiveDragForce ξ η e ePerp x + resistiveDragForce ξ η e ePerp y := by
  simp only [resistiveDragForce_apply, inner_add_left, add_smul, smul_add]
  abel

/-- Scalar homogeneity of `Papers.«arxiv-1903.00557».resistiveDragForce` in the segment velocity. -/
theorem resistiveDragForce_smul (ξ η c : ℝ) (e ePerp x : EuclideanSpace ℝ (Fin 2)) :
    resistiveDragForce ξ η e ePerp (c • x) = c • resistiveDragForce ξ η e ePerp x := by
  ext i
  simp only [resistiveDragForce_apply, PiLp.sub_apply, PiLp.smul_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  ring

/-- `Papers.«arxiv-1903.00557».resistiveDragForce` bundled as an $\mathbb{R}$-linear operator on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def resistiveDragForceLinearMap (ξ η : ℝ)
    (e ePerp : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := resistiveDragForce ξ η e ePerp
  map_add' := resistiveDragForce_add ξ η e ePerp
  map_smul' c x := by simpa only [RingHom.id_apply] using resistiveDragForce_smul ξ η c e ePerp x

/-- Definitional characterization of `Papers.«arxiv-1903.00557».resistiveDragForceLinearMap` via its
underlying
function. -/
theorem resistiveDragForceLinearMap_def (ξ η : ℝ) (e ePerp : EuclideanSpace ℝ (Fin 2)) :
    ⇑(resistiveDragForceLinearMap ξ η e ePerp) = resistiveDragForce ξ η e ePerp := rfl

@[simp, grind =]
theorem resistiveDragForceLinearMap_apply (ξ η : ℝ) (e ePerp v : EuclideanSpace ℝ (Fin 2)) :
    resistiveDragForceLinearMap ξ η e ePerp v =
      -ξ • (inner ℝ v e • e) - η • (inner ℝ v ePerp • ePerp) := rfl

/-- Unit tangent vector $(\cos \theta, \sin \theta)$ in $\mathbb{R}^2$ along a planar scallop valve
inclined at angle `θ` to the horizontal axis. -/
noncomputable def scallopLinkTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- Definitional expansion of `Papers.«arxiv-1903.00557».scallopLinkTangent`. -/
theorem scallopLinkTangent_def (θ : ℝ) :
    scallopLinkTangent θ = !₂[Real.cos θ, Real.sin θ] := rfl

@[simp, grind =]
theorem scallopLinkTangent_apply_zero (θ : ℝ) :
    scallopLinkTangent θ 0 = Real.cos θ := rfl

@[simp, grind =]
theorem scallopLinkTangent_apply_one (θ : ℝ) :
    scallopLinkTangent θ 1 = Real.sin θ := rfl

/-- Counterclockwise unit normal vector $(-\sin \theta, \cos \theta)$ in $\mathbb{R}^2$
perpendicular to `Papers.«arxiv-1903.00557».scallopLinkTangent θ`. -/
noncomputable def scallopLinkNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin θ, Real.cos θ]

/-- Definitional expansion of `Papers.«arxiv-1903.00557».scallopLinkNormal`. -/
theorem scallopLinkNormal_def (θ : ℝ) :
    scallopLinkNormal θ = !₂[-Real.sin θ, Real.cos θ] := rfl

@[simp, grind =]
theorem scallopLinkNormal_apply_zero (θ : ℝ) :
    scallopLinkNormal θ 0 = -Real.sin θ := rfl

@[simp, grind =]
theorem scallopLinkNormal_apply_one (θ : ℝ) :
    scallopLinkNormal θ 1 = Real.cos θ := rfl

/-- `Papers.«arxiv-1903.00557».scallopLinkTangent θ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_scallopLinkTangent (θ : ℝ) : ‖scallopLinkTangent θ‖ = 1 := by
  have hsq : ‖scallopLinkTangent θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, scallopLinkTangent_apply_zero,
      scallopLinkTangent_apply_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (scallopLinkTangent θ)]

/-- `Papers.«arxiv-1903.00557».scallopLinkNormal θ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_scallopLinkNormal (θ : ℝ) : ‖scallopLinkNormal θ‖ = 1 := by
  have hsq : ‖scallopLinkNormal θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, scallopLinkNormal_apply_zero,
      scallopLinkNormal_apply_one]
    linear_combination Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (scallopLinkNormal θ)]

/-- Self inner product of `Papers.«arxiv-1903.00557».scallopLinkTangent θ` is `1`. -/
@[grind =]
theorem inner_scallopLinkTangent_self (θ : ℝ) :
    inner ℝ (scallopLinkTangent θ) (scallopLinkTangent θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_scallopLinkTangent, one_pow]

/-- Self inner product of `Papers.«arxiv-1903.00557».scallopLinkNormal θ` is `1`. -/
@[grind =]
theorem inner_scallopLinkNormal_self (θ : ℝ) :
    inner ℝ (scallopLinkNormal θ) (scallopLinkNormal θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_scallopLinkNormal, one_pow]

/-- `Papers.«arxiv-1903.00557».scallopLinkTangent θ` and
`Papers.«arxiv-1903.00557».scallopLinkNormal θ` are orthogonal in
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem inner_scallopLinkTangent_scallopLinkNormal (θ : ℝ) :
    inner ℝ (scallopLinkTangent θ) (scallopLinkNormal θ) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, scallopLinkTangent_apply_zero,
    scallopLinkNormal_apply_zero, scallopLinkTangent_apply_one, scallopLinkNormal_apply_one]
  ring

@[simp, grind =]
theorem inner_scallopLinkNormal_scallopLinkTangent (θ : ℝ) :
    inner ℝ (scallopLinkNormal θ) (scallopLinkTangent θ) = 0 := by
  rw [real_inner_comm, inner_scallopLinkTangent_scallopLinkNormal]

/-- Orthogonal frame decomposition of any planar vector `v` along
`Papers.«arxiv-1903.00557».scallopLinkTangent θ`
and `Papers.«arxiv-1903.00557».scallopLinkNormal θ`. -/
theorem eq_inner_scallopLinkTangent_add_scallopLinkNormal (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = inner ℝ v (scallopLinkTangent θ) • scallopLinkTangent θ +
      inner ℝ v (scallopLinkNormal θ) • scallopLinkNormal θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      scallopLinkTangent_apply_zero, scallopLinkTangent_apply_one,
      scallopLinkNormal_apply_zero, scallopLinkNormal_apply_one]
    linear_combination -v 0 * hcs
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      scallopLinkTangent_apply_zero, scallopLinkTangent_apply_one,
      scallopLinkNormal_apply_zero, scallopLinkNormal_apply_one]
    linear_combination -v 1 * hcs

/-- Along any unit tangent vector `e` orthogonal to `ePerp`,
`Papers.«arxiv-1903.00557».resistiveDragForce` scales
parallel velocities `c • e` by `-ξ`. -/
theorem resistiveDragForce_parallel (ξ η c : ℝ) {e ePerp : EuclideanSpace ℝ (Fin 2)}
    (he : ‖e‖ = 1) (hperp : inner ℝ e ePerp = 0) :
    resistiveDragForce ξ η e ePerp (c • e) = (-ξ * c) • e := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [resistiveDragForce_apply, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    hee, hperp, mul_one, mul_zero, zero_smul, smul_zero, sub_zero, smul_smul]

/-- Along any unit normal vector `ePerp` orthogonal to `e`,
`Papers.«arxiv-1903.00557».resistiveDragForce` scales
perpendicular velocities `c • ePerp` by `-η`. -/
theorem resistiveDragForce_perp (ξ η c : ℝ) {e ePerp : EuclideanSpace ℝ (Fin 2)}
    (hePerp : ‖ePerp‖ = 1) (hperp : inner ℝ e ePerp = 0) :
    resistiveDragForce ξ η e ePerp (c • ePerp) = (-η * c) • ePerp := by
  have hpp : inner ℝ ePerp ePerp = 1 := by rw [real_inner_self_eq_norm_sq, hePerp, one_pow]
  have hpe : inner ℝ ePerp e = 0 := by rw [real_inner_comm, hperp]
  rw [resistiveDragForce_apply, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    hpe, hpp, mul_zero, mul_one, zero_smul, smul_zero, zero_sub, ← neg_smul, smul_smul]

/-- Parallel drag evaluation on the scallop valve frame
`(Papers.«arxiv-1903.00557».scallopLinkTangent θ, Papers.«arxiv-1903.00557».scallopLinkNormal θ)`.
-/
theorem resistiveDragForce_scallopLinkTangent (ξ η c θ : ℝ) :
    resistiveDragForce ξ η (scallopLinkTangent θ) (scallopLinkNormal θ)
      (c • scallopLinkTangent θ) = (-ξ * c) • scallopLinkTangent θ :=
  resistiveDragForce_parallel ξ η c (norm_scallopLinkTangent θ)
    (inner_scallopLinkTangent_scallopLinkNormal θ)

/-- Perpendicular drag evaluation on the scallop valve frame
`(Papers.«arxiv-1903.00557».scallopLinkTangent θ, Papers.«arxiv-1903.00557».scallopLinkNormal θ)`.
-/
theorem resistiveDragForce_scallopLinkNormal (ξ η c θ : ℝ) :
    resistiveDragForce ξ η (scallopLinkTangent θ) (scallopLinkNormal θ)
      (c • scallopLinkNormal θ) = (-η * c) • scallopLinkNormal θ :=
  resistiveDragForce_perp ξ η c (norm_scallopLinkNormal θ)
    (inner_scallopLinkTangent_scallopLinkNormal θ)

/-- Instantaneous power dissipation identity for `Papers.«arxiv-1903.00557».resistiveDragForce`:
$\langle f(v), v \rangle = -\xi \langle v, e \rangle^2 - \eta \langle v, e^\perp \rangle^2$. -/
theorem inner_resistiveDragForce_self (ξ η : ℝ) (e ePerp v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (resistiveDragForce ξ η e ePerp v) v =
      -ξ * inner ℝ v e ^ 2 - η * inner ℝ v ePerp ^ 2 := by
  simp only [resistiveDragForce_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm e v, real_inner_comm ePerp v]
  ring

/-- For nonnegative drag coefficients `0 ≤ ξ` and `0 ≤ η`, the instantaneous mechanical power of
`Papers.«arxiv-1903.00557».resistiveDragForce` is nonpositive. -/
theorem inner_resistiveDragForce_self_nonpos {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    (e ePerp v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (resistiveDragForce ξ η e ePerp v) v ≤ 0 := by
  rw [inner_resistiveDragForce_self]
  nlinarith [sq_nonneg (inner ℝ v e), sq_nonneg (inner ℝ v ePerp)]

/-- For strictly positive drag coefficients `0 < ξ` and `0 < η`,
`Papers.«arxiv-1903.00557».resistiveDragForce`
on `(Papers.«arxiv-1903.00557».scallopLinkTangent θ, Papers.«arxiv-1903.00557».scallopLinkNormal θ)`
is strictly dissipative at every
nonzero velocity `v ≠ 0`. -/
theorem inner_resistiveDragForce_scallopLink_neg {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (θ : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    inner ℝ (resistiveDragForce ξ η (scallopLinkTangent θ) (scallopLinkNormal θ) v) v < 0 := by
  rw [inner_resistiveDragForce_self]
  have hnot : ¬ (inner ℝ v (scallopLinkTangent θ) = 0 ∧ inner ℝ v (scallopLinkNormal θ) = 0) := by
    rintro ⟨ht, hn⟩
    apply hv
    rw [eq_inner_scallopLinkTangent_add_scallopLinkNormal θ v, ht, hn, zero_smul, zero_smul,
      add_zero]
  have hsq : 0 < inner ℝ v (scallopLinkTangent θ) ^ 2 + inner ℝ v (scallopLinkNormal θ) ^ 2 := by
    rcases not_and_or.mp hnot with ht | hn
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  have h1 : 0 ≤ inner ℝ v (scallopLinkTangent θ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ inner ℝ v (scallopLinkNormal θ) ^ 2 := sq_nonneg _
  have hmin : 0 < min ξ η := lt_min hξ hη
  have hle1 : min ξ η * inner ℝ v (scallopLinkTangent θ) ^ 2 ≤
      ξ * inner ℝ v (scallopLinkTangent θ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left ξ η) h1
  have hle2 : min ξ η * inner ℝ v (scallopLinkNormal θ) ^ 2 ≤
      η * inner ℝ v (scallopLinkNormal θ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right ξ η) h2
  nlinarith [mul_pos hmin hsq]

/-! ### Viscous, ideal, and switched velocity profiles -/

/-- Horizontal velocity profile $V_1(\theta) = \frac{a \eta \sin \theta}{\xi \cos^2 \theta +
\eta \sin^2 \theta}$ of the scallop swimmer in a low-Reynolds viscous fluid. -/
noncomputable def scallopViscousVel (a ξ η θ : ℝ) : ℝ :=
  a * η * Real.sin θ / (ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2)

/-- Definitional formula for `Papers.«arxiv-1903.00557».scallopViscousVel`. -/
theorem scallopViscousVel_def (a ξ η θ : ℝ) :
    scallopViscousVel a ξ η θ =
      a * η * Real.sin θ / (ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2) := rfl

@[simp, grind =]
theorem scallopViscousVel_zero (a ξ η : ℝ) : scallopViscousVel a ξ η 0 = 0 := by
  simp [scallopViscousVel_def]

@[simp, grind =]
theorem scallopViscousVel_pi (a ξ η : ℝ) : scallopViscousVel a ξ η Real.pi = 0 := by
  simp [scallopViscousVel_def]

@[simp, grind =]
theorem scallopViscousVel_neg (a ξ η θ : ℝ) :
    scallopViscousVel a ξ η (-θ) = -scallopViscousVel a ξ η θ := by
  simp [scallopViscousVel_def, mul_neg, neg_div]

/-- Horizontal velocity profile
$V_2(\theta) = \frac{2 a \sin \theta (m + m_{22})}{2 (m + m_{11} \cos^2 \theta + m_{22} \sin^2
\theta)}$ of the scallop swimmer in an inviscid irrotational ideal fluid with valve mass `m` and
added-mass coefficients `m₁₁`, `m₂₂`. -/
noncomputable def scallopIdealVel (a m m₁₁ m₂₂ θ : ℝ) : ℝ :=
  2 * a * Real.sin θ * (m + m₂₂) /
    (2 * (m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2))

/-- Definitional formula for `Papers.«arxiv-1903.00557».scallopIdealVel`. -/
theorem scallopIdealVel_def (a m m₁₁ m₂₂ θ : ℝ) :
    scallopIdealVel a m m₁₁ m₂₂ θ =
      2 * a * Real.sin θ * (m + m₂₂) /
        (2 * (m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2)) := rfl

/-- Reduced ratio formula for `Papers.«arxiv-1903.00557».scallopIdealVel` after canceling the common
factor `2`. -/
theorem scallopIdealVel_eq_div (a m m₁₁ m₂₂ θ : ℝ) :
    scallopIdealVel a m m₁₁ m₂₂ θ =
      a * (m + m₂₂) * Real.sin θ / (m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2) := by
  rw [scallopIdealVel_def,
    show 2 * a * Real.sin θ * (m + m₂₂) = 2 * (a * (m + m₂₂) * Real.sin θ) by ring]
  exact mul_div_mul_left _ _ two_ne_zero

@[simp, grind =]
theorem scallopIdealVel_zero (a m m₁₁ m₂₂ : ℝ) : scallopIdealVel a m m₁₁ m₂₂ 0 = 0 := by
  simp [scallopIdealVel_def]

@[simp, grind =]
theorem scallopIdealVel_pi (a m m₁₁ m₂₂ : ℝ) : scallopIdealVel a m m₁₁ m₂₂ Real.pi = 0 := by
  simp [scallopIdealVel_def]

@[simp, grind =]
theorem scallopIdealVel_neg (a m m₁₁ m₂₂ θ : ℝ) :
    scallopIdealVel a m m₁₁ m₂₂ (-θ) = -scallopIdealVel a m m₁₁ m₂₂ θ := by
  simp [scallopIdealVel_def, mul_neg, neg_mul, neg_div]

/-- Regime-switched horizontal velocity profile $V_w(\theta)$ of the scallop swimmer, selecting
ideal-fluid dynamics (`Papers.«arxiv-1903.00557».scallopIdealVel`) when `w = true` and viscous-fluid
dynamics
(`Papers.«arxiv-1903.00557».scallopViscousVel`) when `w = false`. -/
noncomputable def scallopSwitchedVel (a ξ η m m₁₁ m₂₂ : ℝ) (w : Bool) (θ : ℝ) : ℝ :=
  if w then scallopIdealVel a m m₁₁ m₂₂ θ else scallopViscousVel a ξ η θ

/-- Definitional formula for `Papers.«arxiv-1903.00557».scallopSwitchedVel`. -/
theorem scallopSwitchedVel_def (a ξ η m m₁₁ m₂₂ : ℝ) (w : Bool) (θ : ℝ) :
    scallopSwitchedVel a ξ η m m₁₁ m₂₂ w θ =
      if w then scallopIdealVel a m m₁₁ m₂₂ θ else scallopViscousVel a ξ η θ := rfl

@[simp, grind =]
theorem scallopSwitchedVel_true (a ξ η m m₁₁ m₂₂ θ : ℝ) :
    scallopSwitchedVel a ξ η m m₁₁ m₂₂ true θ = scallopIdealVel a m m₁₁ m₂₂ θ := rfl

@[simp, grind =]
theorem scallopSwitchedVel_false (a ξ η m m₁₁ m₂₂ θ : ℝ) :
    scallopSwitchedVel a ξ η m m₁₁ m₂₂ false θ = scallopViscousVel a ξ η θ := rfl

@[simp, grind =]
theorem scallopSwitchedVel_zero (a ξ η m m₁₁ m₂₂ : ℝ) (w : Bool) :
    scallopSwitchedVel a ξ η m m₁₁ m₂₂ w 0 = 0 := by
  cases w <;> simp

@[simp, grind =]
theorem scallopSwitchedVel_neg (a ξ η m m₁₁ m₂₂ : ℝ) (w : Bool) (θ : ℝ) :
    scallopSwitchedVel a ξ η m m₁₁ m₂₂ w (-θ) = -scallopSwitchedVel a ξ η m m₁₁ m₂₂ w θ := by
  cases w <;> simp

private lemma min_le_scallopViscousDenom (ξ η θ : ℝ) :
    min ξ η ≤ ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2 := by
  have hc : min ξ η * Real.cos θ ^ 2 ≤ ξ * Real.cos θ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left ξ η) (sq_nonneg _)
  have hs : min ξ η * Real.sin θ ^ 2 ≤ η * Real.sin θ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right ξ η) (sq_nonneg _)
  calc
    min ξ η = min ξ η * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = min ξ η * Real.cos θ ^ 2 + min ξ η * Real.sin θ ^ 2 := mul_add _ _ _
    _ ≤ ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2 := add_le_add hc hs

/-- Strict positivity of the viscous denominator $\xi \cos^2 \theta + \eta \sin^2 \theta$ for all
angles $\theta \in \mathbb{R}$ when `0 < ξ` and `0 < η`. -/
theorem scallopViscousDenom_pos {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (θ : ℝ) :
    0 < ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2 :=
  (lt_min hξ hη).trans_le (min_le_scallopViscousDenom ξ η θ)

private lemma mass_le_scallopIdealDenom (m : ℝ) {m₁₁ m₂₂ : ℝ} (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (θ : ℝ) : m ≤ m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2 := by
  have hc : 0 ≤ m₁₁ * Real.cos θ ^ 2 := mul_nonneg hm₁₁ (sq_nonneg _)
  have hs : 0 ≤ m₂₂ * Real.sin θ ^ 2 := mul_nonneg hm₂₂ (sq_nonneg _)
  linarith

/-- Strict positivity of the ideal reduced denominator
$m + m_{11} \cos^2 \theta + m_{22} \sin^2 \theta$ for all angles $\theta \in \mathbb{R}$ when
`0 < m`, `0 ≤ m₁₁`, and `0 ≤ m₂₂`. -/
theorem scallopIdealDenom_pos {m m₁₁ m₂₂ : ℝ} (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (θ : ℝ) : 0 < m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2 :=
  hm.trans_le (mass_le_scallopIdealDenom m hm₁₁ hm₂₂ θ)

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of `Papers.«arxiv-1903.00557».scallopViscousVel a ξ η`
on all of
$\mathbb{R}$ when `0 < ξ` and `0 < η`. -/
theorem contDiff_scallopViscousVel (a : ℝ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    ContDiff ℝ ⊤ (scallopViscousVel a ξ η) := by
  have hnum : ContDiff ℝ ⊤ (fun θ : ℝ ↦ a * η * Real.sin θ) :=
    contDiff_const.mul Real.contDiff_sin
  have hden : ContDiff ℝ ⊤ (fun θ : ℝ ↦ ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2) :=
    (contDiff_const.mul (Real.contDiff_cos.pow 2)).add
      (contDiff_const.mul (Real.contDiff_sin.pow 2))
  exact hnum.div hden fun θ ↦ (scallopViscousDenom_pos hξ hη θ).ne'

/-- Global continuity of `Papers.«arxiv-1903.00557».scallopViscousVel a ξ η` when `0 < ξ` and `0 <
η`. -/
theorem continuous_scallopViscousVel (a : ℝ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    Continuous (scallopViscousVel a ξ η) :=
  (contDiff_scallopViscousVel a hξ hη).continuous

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of `Papers.«arxiv-1903.00557».scallopIdealVel a m m₁₁
m₂₂` on all of
$\mathbb{R}$ when `0 < m`, `0 ≤ m₁₁`, and `0 ≤ m₂₂`. -/
theorem contDiff_scallopIdealVel (a : ℝ) {m m₁₁ m₂₂ : ℝ} (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁)
    (hm₂₂ : 0 ≤ m₂₂) : ContDiff ℝ ⊤ (scallopIdealVel a m m₁₁ m₂₂) := by
  have hnum : ContDiff ℝ ⊤ (fun θ : ℝ ↦ 2 * a * Real.sin θ * (m + m₂₂)) :=
    (contDiff_const.mul Real.contDiff_sin).mul contDiff_const
  have hden : ContDiff ℝ ⊤ (fun θ : ℝ ↦ 2 * (m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2)) :=
    contDiff_const.mul ((contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.pow 2))).add
      (contDiff_const.mul (Real.contDiff_sin.pow 2)))
  exact hnum.div hden fun θ ↦ mul_ne_zero two_ne_zero (scallopIdealDenom_pos hm hm₁₁ hm₂₂ θ).ne'

/-- Global continuity of `Papers.«arxiv-1903.00557».scallopIdealVel a m m₁₁ m₂₂` when `0 < m`, `0 ≤
m₁₁`, and
`0 ≤ m₂₂`. -/
theorem continuous_scallopIdealVel (a : ℝ) {m m₁₁ m₂₂ : ℝ} (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁)
    (hm₂₂ : 0 ≤ m₂₂) : Continuous (scallopIdealVel a m m₁₁ m₂₂) :=
  (contDiff_scallopIdealVel a hm hm₁₁ hm₂₂).continuous

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of `Papers.«arxiv-1903.00557».scallopSwitchedVel` in a
fixed fluid
regime `w : Bool`. -/
theorem contDiff_scallopSwitchedVel (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) (w : Bool) :
    ContDiff ℝ ⊤ (scallopSwitchedVel a ξ η m m₁₁ m₂₂ w) := by
  cases w
  · exact contDiff_scallopViscousVel a hξ hη
  · exact contDiff_scallopIdealVel a hm hm₁₁ hm₂₂

/-- Global continuity of `Papers.«arxiv-1903.00557».scallopSwitchedVel` in a fixed fluid regime `w :
Bool`. -/
theorem continuous_scallopSwitchedVel (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) (w : Bool) :
    Continuous (scallopSwitchedVel a ξ η m m₁₁ m₂₂ w) :=
  (contDiff_scallopSwitchedVel a hξ hη hm hm₁₁ hm₂₂ w).continuous

/-- Explicit uniform upper bound $|V_1(\theta)| \le |a| \eta / \min(\xi, \eta)$ for all
$\theta \in \mathbb{R}$. -/
theorem abs_scallopViscousVel_le (a : ℝ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (θ : ℝ) :
    |scallopViscousVel a ξ η θ| ≤ |a| * η / min ξ η := by
  have hd : 0 < ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2 := scallopViscousDenom_pos hξ hη θ
  have hm : 0 < min ξ η := lt_min hξ hη
  rw [scallopViscousVel_def, abs_div, abs_mul, abs_mul, abs_of_pos hη, abs_of_pos hd]
  have hnum : |a| * η * |Real.sin θ| ≤ |a| * η :=
    mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) hη.le) (Real.abs_sin_le_one θ)
  exact (div_le_div_of_nonneg_right hnum hd.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg a) hη.le) hm
      (min_le_scallopViscousDenom ξ η θ))

/-- Global uniform boundedness of `Papers.«arxiv-1903.00557».scallopViscousVel a ξ η` on
$\mathbb{R}$. -/
theorem exists_pos_abs_scallopViscousVel_le (a : ℝ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    ∃ M > 0, ∀ θ, |scallopViscousVel a ξ η θ| ≤ M := by
  refine ⟨|a| * η / min ξ η + 1, ?_,
    fun θ ↦ (abs_scallopViscousVel_le a hξ hη θ).trans (by linarith)⟩
  have hnn : 0 ≤ |a| * η / min ξ η :=
    div_nonneg (mul_nonneg (abs_nonneg a) hη.le) (lt_min hξ hη).le
  linarith

/-- Explicit uniform upper bound $|V_2(\theta)| \le |a| (m + m_{22}) / m$ for all
$\theta \in \mathbb{R}$. -/
theorem abs_scallopIdealVel_le (a : ℝ) {m m₁₁ m₂₂ : ℝ} (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁)
    (hm₂₂ : 0 ≤ m₂₂) (θ : ℝ) :
    |scallopIdealVel a m m₁₁ m₂₂ θ| ≤ |a| * (m + m₂₂) / m := by
  have hd : 0 < m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2 :=
    scallopIdealDenom_pos hm hm₁₁ hm₂₂ θ
  have hm2 : 0 < m + m₂₂ := by linarith
  rw [scallopIdealVel_eq_div, abs_div, abs_mul, abs_mul, abs_of_pos hm2, abs_of_pos hd]
  have hnum : |a| * (m + m₂₂) * |Real.sin θ| ≤ |a| * (m + m₂₂) :=
    mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) hm2.le) (Real.abs_sin_le_one θ)
  exact (div_le_div_of_nonneg_right hnum hd.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg a) hm2.le) hm
      (mass_le_scallopIdealDenom m hm₁₁ hm₂₂ θ))

/-- Global uniform boundedness of `Papers.«arxiv-1903.00557».scallopIdealVel a m m₁₁ m₂₂` on
$\mathbb{R}$. -/
theorem exists_pos_abs_scallopIdealVel_le (a : ℝ) {m m₁₁ m₂₂ : ℝ} (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁)
    (hm₂₂ : 0 ≤ m₂₂) :
    ∃ M > 0, ∀ θ, |scallopIdealVel a m m₁₁ m₂₂ θ| ≤ M := by
  refine ⟨|a| * (m + m₂₂) / m + 1, ?_,
    fun θ ↦ (abs_scallopIdealVel_le a hm hm₁₁ hm₂₂ θ).trans (by linarith)⟩
  have hnn : 0 ≤ |a| * (m + m₂₂) / m :=
    div_nonneg (mul_nonneg (abs_nonneg a) (by linarith)) hm.le
  linarith

/-- Uniform boundedness of `Papers.«arxiv-1903.00557».scallopSwitchedVel` across both fluid regimes
`w : Bool` and
all angles $\theta \in \mathbb{R}$. -/
theorem exists_pos_forall_bool_abs_scallopSwitchedVel_le (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) :
    ∃ M > 0, ∀ w θ, |scallopSwitchedVel a ξ η m m₁₁ m₂₂ w θ| ≤ M := by
  obtain ⟨M₁, hM₁, hb₁⟩ := exists_pos_abs_scallopViscousVel_le a hξ hη
  obtain ⟨M₂, hM₂, hb₂⟩ := exists_pos_abs_scallopIdealVel_le a hm hm₁₁ hm₂₂
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left M₁ M₂), fun w θ ↦ ?_⟩
  cases w
  · exact (hb₁ θ).trans (le_max_left M₁ M₂)
  · exact (hb₂ θ).trans (le_max_right M₁ M₂)

/-- Global uniform boundedness of `Papers.«arxiv-1903.00557».scallopSwitchedVel` in a fixed fluid
regime `w`. -/
theorem exists_pos_abs_scallopSwitchedVel_le (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) (w : Bool) :
    ∃ M > 0, ∀ θ, |scallopSwitchedVel a ξ η m m₁₁ m₂₂ w θ| ≤ M := by
  obtain ⟨M, hM, hb⟩ := exists_pos_forall_bool_abs_scallopSwitchedVel_le a hξ hη hm hm₁₁ hm₂₂
  exact ⟨M, hM, hb w⟩

/-- Strict positivity of `Papers.«arxiv-1903.00557».scallopViscousVel a ξ η θ` on the open
first-quadrant valve
interval $\theta \in (0, \pi / 2)$ when `0 < a`, `0 < ξ`, and `0 < η`. -/
theorem scallopViscousVel_pos_of_mem_Ioo {a ξ η : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < scallopViscousVel a ξ η θ := by
  rw [scallopViscousVel_def]
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact div_pos (mul_pos (mul_pos ha hη) hsin) (scallopViscousDenom_pos hξ hη θ)

/-- Strict positivity of `Papers.«arxiv-1903.00557».scallopIdealVel a m m₁₁ m₂₂ θ` on $\theta \in
(0, \pi / 2)$
when `0 < a`, `0 < m`, `0 ≤ m₁₁`, and `0 ≤ m₂₂`. -/
theorem scallopIdealVel_pos_of_mem_Ioo {a m m₁₁ m₂₂ : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < scallopIdealVel a m m₁₁ m₂₂ θ := by
  rw [scallopIdealVel_eq_div]
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact div_pos (mul_pos (mul_pos ha (by linarith)) hsin) (scallopIdealDenom_pos hm hm₁₁ hm₂₂ θ)

/-- Strict positivity of `Papers.«arxiv-1903.00557».scallopSwitchedVel` on $\theta \in (0, \pi / 2)$
in both fluid
regimes. -/
theorem scallopSwitchedVel_pos_of_mem_Ioo {a ξ η m m₁₁ m₂₂ : ℝ} (ha : 0 < a) (hξ : 0 < ξ)
    (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) (w : Bool)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < scallopSwitchedVel a ξ η m m₁₁ m₂₂ w θ := by
  cases w
  · exact scallopViscousVel_pos_of_mem_Ioo ha hξ hη hθ
  · exact scallopIdealVel_pos_of_mem_Ioo ha hm hm₁₁ hm₂₂ hθ

/-! ### Primitives, Carathéodory chain rule, Scallop Theorem, and one-switching displacement -/

/-- Primitive $F_1(\theta) = \int_{\theta_0}^\theta V_1(s)\,ds$ of
`Papers.«arxiv-1903.00557».scallopViscousVel`
anchored at `θ₀`. -/
noncomputable def scallopViscousPrim (a ξ η θ₀ θ : ℝ) : ℝ :=
  ∫ s in θ₀..θ, scallopViscousVel a ξ η s

/-- Definitional formula for `Papers.«arxiv-1903.00557».scallopViscousPrim`. -/
theorem scallopViscousPrim_def (a ξ η θ₀ θ : ℝ) :
    scallopViscousPrim a ξ η θ₀ θ = ∫ s in θ₀..θ, scallopViscousVel a ξ η s := rfl

@[simp, grind =]
theorem scallopViscousPrim_self (a ξ η θ₀ : ℝ) : scallopViscousPrim a ξ η θ₀ θ₀ = 0 :=
  intervalIntegral.integral_same

/-- Reversing the endpoints of `Papers.«arxiv-1903.00557».scallopViscousPrim` negates its value. -/
theorem scallopViscousPrim_symm (a ξ η θ₀ θ : ℝ) :
    scallopViscousPrim a ξ η θ θ₀ = -scallopViscousPrim a ξ η θ₀ θ :=
  intervalIntegral.integral_symm θ₀ θ

/-- Primitive $F_2(\theta) = \int_{\theta_0}^\theta V_2(s)\,ds$ of
`Papers.«arxiv-1903.00557».scallopIdealVel`
anchored at `θ₀`. -/
noncomputable def scallopIdealPrim (a m m₁₁ m₂₂ θ₀ θ : ℝ) : ℝ :=
  ∫ s in θ₀..θ, scallopIdealVel a m m₁₁ m₂₂ s

/-- Definitional formula for `Papers.«arxiv-1903.00557».scallopIdealPrim`. -/
theorem scallopIdealPrim_def (a m m₁₁ m₂₂ θ₀ θ : ℝ) :
    scallopIdealPrim a m m₁₁ m₂₂ θ₀ θ = ∫ s in θ₀..θ, scallopIdealVel a m m₁₁ m₂₂ s := rfl

@[simp, grind =]
theorem scallopIdealPrim_self (a m m₁₁ m₂₂ θ₀ : ℝ) : scallopIdealPrim a m m₁₁ m₂₂ θ₀ θ₀ = 0 :=
  intervalIntegral.integral_same

/-- Reversing the endpoints of `Papers.«arxiv-1903.00557».scallopIdealPrim` negates its value. -/
theorem scallopIdealPrim_symm (a m m₁₁ m₂₂ θ₀ θ : ℝ) :
    scallopIdealPrim a m m₁₁ m₂₂ θ θ₀ = -scallopIdealPrim a m m₁₁ m₂₂ θ₀ θ :=
  intervalIntegral.integral_symm θ₀ θ

/-- Net horizontal displacement $\Delta x(\theta_1) = F_2(\theta_1) - F_1(\theta_1)$ achieved by
starting at angle `θ₀` in the ideal regime, switching once at angle `θ₁` to the viscous regime,
and returning to `θ₀`. -/
noncomputable def scallopOneSwitchDisp (a ξ η m m₁₁ m₂₂ θ₀ θ₁ : ℝ) : ℝ :=
  scallopIdealPrim a m m₁₁ m₂₂ θ₀ θ₁ - scallopViscousPrim a ξ η θ₀ θ₁

/-- Definitional formula for `Papers.«arxiv-1903.00557».scallopOneSwitchDisp`. -/
theorem scallopOneSwitchDisp_def (a ξ η m m₁₁ m₂₂ θ₀ θ₁ : ℝ) :
    scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ =
      scallopIdealPrim a m m₁₁ m₂₂ θ₀ θ₁ - scallopViscousPrim a ξ η θ₀ θ₁ := rfl

@[simp, grind =]
theorem scallopOneSwitchDisp_self (a ξ η m m₁₁ m₂₂ θ₀ : ℝ) :
    scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₀ = 0 := by
  simp [scallopOneSwitchDisp_def]

/-- Single-integral representation $\Delta x(\theta_1) = \int_{\theta_0}^{\theta_1} (V_2(s) -
V_1(s))\,ds$ when both regime denominators are positive. -/
theorem scallopOneSwitchDisp_eq_integral_sub (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (θ₀ θ₁ : ℝ) :
    scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ =
      ∫ s in θ₀..θ₁, (scallopIdealVel a m m₁₁ m₂₂ s - scallopViscousVel a ξ η s) := by
  rw [scallopOneSwitchDisp_def, scallopIdealPrim_def, scallopViscousPrim_def,
    ← intervalIntegral.integral_sub
      ((continuous_scallopIdealVel a hm hm₁₁ hm₂₂).intervalIntegrable θ₀ θ₁)
      ((continuous_scallopViscousVel a hξ hη).intervalIntegrable θ₀ θ₁)]

/-- Fundamental theorem of calculus for `Papers.«arxiv-1903.00557».scallopViscousPrim`: its
derivative with respect
to `θ` is `Papers.«arxiv-1903.00557».scallopViscousVel a ξ η θ` whenever `0 < ξ` and `0 < η`. -/
theorem hasDerivAt_scallopViscousPrim (a : ℝ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (θ₀ θ : ℝ) :
    HasDerivAt (scallopViscousPrim a ξ η θ₀) (scallopViscousVel a ξ η θ) θ := by
  have hc := continuous_scallopViscousVel a hξ hη
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable θ₀ θ)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Continuity of `Papers.«arxiv-1903.00557».scallopViscousPrim a ξ η θ₀` when `0 < ξ` and `0 < η`.
-/
theorem continuous_scallopViscousPrim (a : ℝ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (θ₀ : ℝ) :
    Continuous (scallopViscousPrim a ξ η θ₀) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_scallopViscousPrim a hξ hη θ₀ θ).differentiableAt.continuousAt

/-- Fundamental theorem of calculus for `Papers.«arxiv-1903.00557».scallopIdealPrim`: its derivative
with respect to
`θ` is `Papers.«arxiv-1903.00557».scallopIdealVel a m m₁₁ m₂₂ θ` whenever `0 < m`, `0 ≤ m₁₁`, and `0
≤ m₂₂`. -/
theorem hasDerivAt_scallopIdealPrim (a : ℝ) {m m₁₁ m₂₂ : ℝ} (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁)
    (hm₂₂ : 0 ≤ m₂₂) (θ₀ θ : ℝ) :
    HasDerivAt (scallopIdealPrim a m m₁₁ m₂₂ θ₀) (scallopIdealVel a m m₁₁ m₂₂ θ) θ := by
  have hc := continuous_scallopIdealVel a hm hm₁₁ hm₂₂
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable θ₀ θ)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Continuity of `Papers.«arxiv-1903.00557».scallopIdealPrim a m m₁₁ m₂₂ θ₀` when `0 < m`, `0 ≤
m₁₁`, and
`0 ≤ m₂₂`. -/
theorem continuous_scallopIdealPrim (a : ℝ) {m m₁₁ m₂₂ : ℝ} (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁)
    (hm₂₂ : 0 ≤ m₂₂) (θ₀ : ℝ) :
    Continuous (scallopIdealPrim a m m₁₁ m₂₂ θ₀) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_scallopIdealPrim a hm hm₁₁ hm₂₂ θ₀ θ).differentiableAt.continuousAt

/-- Derivative of `Papers.«arxiv-1903.00557».scallopOneSwitchDisp` with respect to the switching
angle `θ₁`. -/
theorem hasDerivAt_scallopOneSwitchDisp (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (θ₀ θ₁ : ℝ) :
    HasDerivAt (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀)
      (scallopIdealVel a m m₁₁ m₂₂ θ₁ - scallopViscousVel a ξ η θ₁) θ₁ :=
  (hasDerivAt_scallopIdealPrim a hm hm₁₁ hm₂₂ θ₀ θ₁).sub
    (hasDerivAt_scallopViscousPrim a hξ hη θ₀ θ₁)

/-- Continuity of `Papers.«arxiv-1903.00557».scallopOneSwitchDisp` with respect to the switching
angle `θ₁`. -/
theorem continuous_scallopOneSwitchDisp (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) (θ₀ : ℝ) :
    Continuous (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀) :=
  (continuous_scallopIdealPrim a hm hm₁₁ hm₂₂ θ₀).sub (continuous_scallopViscousPrim a hξ hη θ₀)

/-- **Carathéodory angle-integral change of variables.** For any continuous velocity profile
`V : ℝ → ℝ` and any $L^1$-controlled angle trajectory $\theta(t) = \theta(a_t) +
\int_{a_t}^t u(s)\,ds$ on $[a_t, b_t]$ with $a_t \le b_t$, the horizontal displacement integral
$\int_{a_t}^{b_t} V(\theta(t)) u(t)\,dt$ depends only on the endpoint angles and equals
$\int_{\theta(a_t)}^{\theta(b_t)} V(s)\,ds$. -/
theorem integral_comp_mul_deriv_of_eq_add_intervalIntegral {V θ u : ℝ → ℝ} {a_t b_t : ℝ}
    (hV : Continuous V) (hab : a_t ≤ b_t) (hu : IntervalIntegrable u volume a_t b_t)
    (hθ : ∀ t ∈ Icc a_t b_t, θ t = θ a_t + ∫ s in a_t..t, u s) :
    ∫ t in a_t..b_t, V (θ t) * u t = ∫ s in (θ a_t)..(θ b_t), V s := by
  let F : ℝ → ℝ := fun y ↦ ∫ s in (θ a_t)..y, V s
  have hF_deriv : ∀ y, HasDerivAt F (V y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable (θ a_t) y)
      hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  have hF_c1 : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hF_deriv y).differentiableAt, ?_⟩
    have hd_eq : deriv F = V := funext fun y ↦ (hF_deriv y).deriv
    rwa [hd_eq]
  have hP_ac : AbsolutelyContinuousOnInterval (fun t ↦ θ a_t + ∫ s in a_t..t, u s) a_t b_t :=
    ((LipschitzWith.const (θ a_t)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hu.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hθ_ac : AbsolutelyContinuousOnInterval θ a_t b_t :=
    hP_ac.congr fun t ht ↦ (hθ t (uIcc_of_le hab ▸ ht)).symm
  have hθ_ae : ∀ᵐ t, t ∈ uIoc a_t b_t → HasDerivAt θ (u t) t := by
    have hne_b : ∀ᵐ t : ℝ, t ≠ b_t := by simp [ae_iff, measure_singleton]
    filter_upwards [hu.ae_hasDerivAt_integral, hne_b] with t htu htb ht
    rw [uIoc_of_le hab] at ht
    refine ((htu (uIcc_of_le hab ▸ Ioc_subset_Icc_self ht) a_t left_mem_uIcc).const_add
      (θ a_t)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 (ht.2.lt_of_ne htb)] with r hr
    exact hθ r (Ioo_subset_Icc_self hr)
  have hftc := hθ_ac.integral_fderiv_apply_eq_sub hθ_ae hF_c1
  have hintegrand : ∀ t, fderiv ℝ F (θ t) (u t) = V (θ t) * u t := fun t ↦ by
    rw [(hF_deriv (θ t)).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]
  simp_rw [hintegrand] at hftc
  simpa only [F, intervalIntegral.integral_same, sub_zero] using hftc

/-- **Purcell's Scallop Theorem (general continuous profile).** Along any periodic $L^1$-controlled
angle stroke on $[0, t_f]$ satisfying $\theta(t_f) = \theta(0)$, any state-dependent velocity
profile $V(\theta) \dot{\theta}$ with continuous $V$ produces zero net displacement. -/
theorem scallop_zero_net_disp_of_periodic {V θ u : ℝ → ℝ} {tf : ℝ}
    (hV : Continuous V) (htf : 0 ≤ tf) (hu : IntervalIntegrable u volume 0 tf)
    (hθ : ∀ t ∈ Icc 0 tf, θ t = θ 0 + ∫ s in 0..t, u s) (hper : θ tf = θ 0) :
    ∫ t in 0..tf, V (θ t) * u t = 0 := by
  rw [integral_comp_mul_deriv_of_eq_add_intervalIntegral hV htf hu hθ, hper,
    intervalIntegral.integral_same]

/-- **Scallop Theorem in a viscous fluid.** Any periodic $L^1$-controlled valve stroke on $[0, t_f]$
with $\theta(t_f) = \theta(0)$ yields zero net displacement under
`Papers.«arxiv-1903.00557».scallopViscousVel`. -/
theorem scallopViscousVel_integral_eq_zero_of_periodic (a : ℝ) {ξ η : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) {θ u : ℝ → ℝ} {tf : ℝ}
    (htf : 0 ≤ tf) (hu : IntervalIntegrable u volume 0 tf)
    (hθ : ∀ t ∈ Icc 0 tf, θ t = θ 0 + ∫ s in 0..t, u s) (hper : θ tf = θ 0) :
    ∫ t in 0..tf, scallopViscousVel a ξ η (θ t) * u t = 0 :=
  scallop_zero_net_disp_of_periodic (continuous_scallopViscousVel a hξ hη) htf hu hθ hper

/-- **Scallop Theorem in an ideal fluid.** Any periodic $L^1$-controlled valve stroke on $[0, t_f]$
with $\theta(t_f) = \theta(0)$ yields zero net displacement under
`Papers.«arxiv-1903.00557».scallopIdealVel`. -/
theorem scallopIdealVel_integral_eq_zero_of_periodic (a : ℝ) {m m₁₁ m₂₂ : ℝ}
    (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) {θ u : ℝ → ℝ} {tf : ℝ}
    (htf : 0 ≤ tf) (hu : IntervalIntegrable u volume 0 tf)
    (hθ : ∀ t ∈ Icc 0 tf, θ t = θ 0 + ∫ s in 0..t, u s) (hper : θ tf = θ 0) :
    ∫ t in 0..tf, scallopIdealVel a m m₁₁ m₂₂ (θ t) * u t = 0 :=
  scallop_zero_net_disp_of_periodic (continuous_scallopIdealVel a hm hm₁₁ hm₂₂) htf hu hθ hper

/-- **Scallop Theorem in a fixed switched regime.** Without regime switching (`w` constant on
$[0, t_f]$), any periodic $L^1$-controlled valve stroke yields zero net displacement. -/
theorem scallopSwitchedVel_const_integral_eq_zero_of_periodic (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) (w : Bool)
    {θ u : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf) (hu : IntervalIntegrable u volume 0 tf)
    (hθ : ∀ t ∈ Icc 0 tf, θ t = θ 0 + ∫ s in 0..t, u s) (hper : θ tf = θ 0) :
    ∫ t in 0..tf, scallopSwitchedVel a ξ η m m₁₁ m₂₂ w (θ t) * u t = 0 :=
  scallop_zero_net_disp_of_periodic
    (continuous_scallopSwitchedVel a hξ hη hm hm₁₁ hm₂₂ w) htf hu hθ hper

/-- **One-switching net displacement identity.** For any $L^1$-integrable control `u` on $[0, t_f]$
with $0 \le t_1 \le t_f$ whose angle trajectory $\theta(t) = \theta_0 + \int_0^t u(s)\,ds$ reaches
$\theta(t_1) = \theta_1$ at the switching instant $t_1$ and returns to $\theta(t_f) = \theta_0$,
evolving in the ideal regime on $[0, t_1]$ and the viscous regime on $[t_1, t_f]$ produces net
displacement `Papers.«arxiv-1903.00557».scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁`. -/
theorem scallopOneSwitchDisp_eq_add_integrals (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    {θ u : ℝ → ℝ} {t₁ tf θ₀ θ₁ : ℝ} (ht₁ : 0 ≤ t₁) (htf : t₁ ≤ tf)
    (hu : IntervalIntegrable u volume 0 tf)
    (hθ : ∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in 0..t, u s)
    (hθ₁ : θ t₁ = θ₁) (hθf : θ tf = θ₀) :
    (∫ t in 0..t₁, scallopIdealVel a m m₁₁ m₂₂ (θ t) * u t) +
      (∫ t in t₁..tf, scallopViscousVel a ξ η (θ t) * u t) =
      scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ := by
  have h0tf : 0 ≤ tf := ht₁.trans htf
  have hθ0 : θ 0 = θ₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hθ 0 ⟨le_rfl, h0tf⟩
  have hu₁ : IntervalIntegrable u volume 0 t₁ :=
    hu.mono_set (by rw [uIcc_of_le ht₁, uIcc_of_le h0tf]; exact Icc_subset_Icc_right htf)
  have hu₂ : IntervalIntegrable u volume t₁ tf :=
    hu.mono_set (by rw [uIcc_of_le htf, uIcc_of_le h0tf]; exact Icc_subset_Icc_left ht₁)
  have hθ_first : ∀ t ∈ Icc 0 t₁, θ t = θ 0 + ∫ s in 0..t, u s := fun t ht ↦ by
    rw [hθ0]; exact hθ t ⟨ht.1, ht.2.trans htf⟩
  have hθ_second : ∀ t ∈ Icc t₁ tf, θ t = θ t₁ + ∫ s in t₁..t, u s := fun t ht ↦ by
    have hut : IntervalIntegrable u volume t₁ t :=
      hu₂.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le htf]; exact Icc_subset_Icc_right ht.2)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hu₁ hut
    rw [hθ t ⟨ht₁.trans ht.1, ht.2⟩, hθ t₁ ⟨ht₁, htf⟩, ← hadj, add_assoc]
  rw [integral_comp_mul_deriv_of_eq_add_intervalIntegral
      (continuous_scallopIdealVel a hm hm₁₁ hm₂₂) ht₁ hu₁ hθ_first,
    integral_comp_mul_deriv_of_eq_add_intervalIntegral
      (continuous_scallopViscousVel a hξ hη) htf hu₂ hθ_second,
    hθ0, hθ₁, hθf, intervalIntegral.integral_symm θ₀ θ₁,
    scallopOneSwitchDisp_def, scallopIdealPrim_def, scallopViscousPrim_def, sub_eq_add_neg]

/-! ### Velocity-difference factorization, monotonicity, and unique switching angle -/

/-- Exact algebraic factorization of $V_1(\theta) - V_2(\theta)$ showing that its sign on
$(0, \pi / 2)$ is governed entirely by the scalar parameter combination
$\eta (m + m_{11}) - \xi (m + m_{22})$. -/
theorem scallopViscousVel_sub_scallopIdealVel (a : ℝ) {ξ η m m₁₁ m₂₂ : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂) (θ : ℝ) :
    scallopViscousVel a ξ η θ - scallopIdealVel a m m₁₁ m₂₂ θ =
      a * (η * (m + m₁₁) - ξ * (m + m₂₂)) * Real.sin θ * Real.cos θ ^ 2 /
        ((ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2) *
          (m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2)) := by
  have hd₁ : ξ * Real.cos θ ^ 2 + η * Real.sin θ ^ 2 ≠ 0 := (scallopViscousDenom_pos hξ hη θ).ne'
  have hd₂ : m + m₁₁ * Real.cos θ ^ 2 + m₂₂ * Real.sin θ ^ 2 ≠ 0 :=
    (scallopIdealDenom_pos hm hm₁₁ hm₂₂ θ).ne'
  rw [scallopViscousVel_def, scallopIdealVel_eq_div, div_sub_div _ _ hd₁ hd₂]
  congr 1
  linear_combination -(a * η * m * Real.sin θ) * Real.cos_sq_add_sin_sq θ

private lemma sin_mul_cos_sq_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ * Real.cos θ ^ 2 := by
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  exact mul_pos hsin (sq_pos_of_pos hcos)

/-- When `0 < a` and `ξ * (m + m₂₂) < η * (m + m₁₁)`,
`Papers.«arxiv-1903.00557».scallopOneSwitchDisp` is strictly
decreasing in the switching angle $\theta_1$ on $[0, \pi / 2]$. -/
theorem strictAntiOn_scallopOneSwitchDisp_Icc {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (θ₀ : ℝ) :
    StrictAntiOn (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀) (Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    (continuous_scallopOneSwitchDisp a hξ hη hm hm₁₁ hm₂₂ θ₀).continuousOn ?_
  rw [interior_Icc]
  intro θ hθ
  rw [(hasDerivAt_scallopOneSwitchDisp a hξ hη hm hm₁₁ hm₂₂ θ₀ θ).deriv,
    ← neg_sub, scallopViscousVel_sub_scallopIdealVel a hξ hη hm hm₁₁ hm₂₂ θ, neg_lt_zero]
  have hnum : 0 < a * (η * (m + m₁₁) - ξ * (m + m₂₂)) * Real.sin θ * Real.cos θ ^ 2 := by
    have hsc := sin_mul_cos_sq_pos_of_mem_Ioo hθ
    have hcoef : 0 < a * (η * (m + m₁₁) - ξ * (m + m₂₂)) := mul_pos ha (sub_pos.mpr hregime)
    linarith [mul_pos hcoef hsc]
  exact div_pos hnum (mul_pos (scallopViscousDenom_pos hξ hη θ)
    (scallopIdealDenom_pos hm hm₁₁ hm₂₂ θ))

/-- When `0 < a` and `η * (m + m₁₁) < ξ * (m + m₂₂)`,
`Papers.«arxiv-1903.00557».scallopOneSwitchDisp` is strictly
increasing in the switching angle $\theta_1$ on $[0, \pi / 2]$. -/
theorem strictMonoOn_scallopOneSwitchDisp_Icc {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : η * (m + m₁₁) < ξ * (m + m₂₂)) (θ₀ : ℝ) :
    StrictMonoOn (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀) (Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuous_scallopOneSwitchDisp a hξ hη hm hm₁₁ hm₂₂ θ₀).continuousOn ?_
  rw [interior_Icc]
  intro θ hθ
  rw [(hasDerivAt_scallopOneSwitchDisp a hξ hη hm hm₁₁ hm₂₂ θ₀ θ).deriv,
    ← neg_sub (scallopViscousVel a ξ η θ),
    scallopViscousVel_sub_scallopIdealVel a hξ hη hm hm₁₁ hm₂₂ θ, neg_pos]
  have hnum : a * (η * (m + m₁₁) - ξ * (m + m₂₂)) * Real.sin θ * Real.cos θ ^ 2 < 0 := by
    have hsc := sin_mul_cos_sq_pos_of_mem_Ioo hθ
    have hcoef : a * (η * (m + m₁₁) - ξ * (m + m₂₂)) < 0 :=
      mul_neg_of_pos_of_neg ha (sub_neg.mpr hregime)
    nlinarith [mul_neg_of_neg_of_pos hcoef hsc]
  exact div_neg_of_neg_of_pos hnum (mul_pos (scallopViscousDenom_pos hξ hη θ)
    (scallopIdealDenom_pos hm hm₁₁ hm₂₂ θ))

/-- Exact open-interval image of $(0, \pi / 2)$ under
`Papers.«arxiv-1903.00557».scallopOneSwitchDisp` in the
viscous-dominant drag regime `ξ * (m + m₂₂) < η * (m + m₁₁)`. -/
theorem image_scallopOneSwitchDisp_Ioo {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (θ₀ : ℝ) :
    scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ '' Ioo 0 (Real.pi / 2) =
      Ioo (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ (Real.pi / 2))
        (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ 0) :=
  (continuous_scallopOneSwitchDisp a hξ hη hm hm₁₁ hm₂₂ θ₀).continuousOn.image_Ioo_of_strictAntiOn
    (by positivity) (strictAntiOn_scallopOneSwitchDisp_Icc ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀)

/-- Under `ξ * (m + m₂₂) < η * (m + m₁₁)`, the one-switching net displacement for angles
$\theta_0, \theta_1 \in [0, \pi / 2]$ is strictly positive if and only if $\theta_1 < \theta_0$. -/
theorem scallopOneSwitchDisp_pos_iff {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) {θ₀ θ₁ : ℝ}
    (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2)) (hθ₁ : θ₁ ∈ Icc 0 (Real.pi / 2)) :
    0 < scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ ↔ θ₁ < θ₀ := by
  have hanti := strictAntiOn_scallopOneSwitchDisp_Icc ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀
  rw [← scallopOneSwitchDisp_self a ξ η m m₁₁ m₂₂ θ₀]
  exact ⟨fun h ↦ by
    rcases lt_trichotomy θ₁ θ₀ with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (hanti hθ₀ hθ₁ hgt)),
    fun hlt ↦ hanti hθ₁ hθ₀ hlt⟩

/-- Under `ξ * (m + m₂₂) < η * (m + m₁₁)`, the one-switching net displacement for angles
$\theta_0, \theta_1 \in [0, \pi / 2]$ is strictly negative if and only if $\theta_0 < \theta_1$. -/
theorem scallopOneSwitchDisp_neg_iff {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) {θ₀ θ₁ : ℝ}
    (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2)) (hθ₁ : θ₁ ∈ Icc 0 (Real.pi / 2)) :
    scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ < 0 ↔ θ₀ < θ₁ := by
  have hanti := strictAntiOn_scallopOneSwitchDisp_Icc ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀
  rw [← scallopOneSwitchDisp_self a ξ η m m₁₁ m₂₂ θ₀]
  exact ⟨fun h ↦ by
    rcases lt_trichotomy θ₀ θ₁ with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (hanti hθ₁ hθ₀ hgt)),
    fun hlt ↦ hanti hθ₀ hθ₁ hlt⟩

/-- **Unique Switching Angle Theorem.** When `0 < a`, `0 < ξ`, `0 < η`, `0 < m`, `0 ≤ m₁₁`,
`0 ≤ m₂₂`, and `ξ * (m + m₂₂) < η * (m + m₁₁)`, for any initial angle `θ₀ : ℝ`, every target
displacement $\Delta x \in (F_2(\pi / 2) - F_1(\pi / 2), F_2(0) - F_1(0))$ is realized by a unique
switching angle $\theta_1 \in (0, \pi / 2)$. -/
theorem existsUnique_scallopOneSwitchDisp_eq {a ξ η m m₁₁ m₂₂ : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hregime : ξ * (m + m₂₂) < η * (m + m₁₁)) (θ₀ : ℝ) {Δx : ℝ}
    (hΔx : Δx ∈ Ioo (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ (Real.pi / 2))
      (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ 0)) :
    ∃! θ₁, θ₁ ∈ Ioo 0 (Real.pi / 2) ∧
      scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ = Δx := by
  have hanti := strictAntiOn_scallopOneSwitchDisp_Icc ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀
  rw [← image_scallopOneSwitchDisp_Ioo ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀] at hΔx
  rcases hΔx with ⟨θ₁, hθ₁, hval⟩
  exact ⟨θ₁, ⟨hθ₁, hval⟩, fun θ₂ ⟨hθ₂, hval₂⟩ ↦
    hanti.injOn (Ioo_subset_Icc_self hθ₂) (Ioo_subset_Icc_self hθ₁) (hval₂.trans hval.symm)⟩

/-- Unique switching angle existence for $\theta_0 \in (0, \pi / 2)$ together with the
forward/backward sign equivalences $0 < \Delta x \leftrightarrow \theta_1 < \theta_0$ and
$\Delta x < 0 \leftrightarrow \theta_0 < \theta_1$. -/
theorem existsUnique_scallopOneSwitchDisp_eq_and_sign {a ξ η m m₁₁ m₂₂ θ₀ Δx : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2)) (hregime : ξ * (m + m₂₂) < η * (m + m₁₁))
    (hΔx : Δx ∈ Ioo (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ (Real.pi / 2))
      (scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ 0)) :
    (∃! θ₁, θ₁ ∈ Ioo 0 (Real.pi / 2) ∧
      scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ = Δx) ∧
      ∀ θ₁ ∈ Ioo 0 (Real.pi / 2), scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ θ₁ = Δx →
        (0 < Δx ↔ θ₁ < θ₀) ∧ (Δx < 0 ↔ θ₀ < θ₁) := by
  refine ⟨existsUnique_scallopOneSwitchDisp_eq ha hξ hη hm hm₁₁ hm₂₂ hregime θ₀ hΔx,
    fun θ₁ hθ₁ hval ↦ ?_⟩
  rw [← hval]
  exact ⟨scallopOneSwitchDisp_pos_iff ha hξ hη hm hm₁₁ hm₂₂ hregime
      (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁),
    scallopOneSwitchDisp_neg_iff ha hξ hη hm hm₁₁ hm₂₂ hregime
      (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁)⟩

/-! ### Benchmark swimmer witness -/

/-- Strict positivity of the maximum forward one-switching displacement at $\theta_1 = 0$ for the
benchmark swimmer parameters $a = 10$, $\xi = 1$, $\eta = 2$, $m = 1$, $m_{11} = 10 \pi$,
$m_{22} = \pi / 10$, $\theta_0 = \pi / 6$. -/
theorem scallopOneSwitchDisp_benchmark_zero_pos :
    0 < scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) 0 := by
  rw [scallopOneSwitchDisp_pos_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by linarith [Real.pi_pos])
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨le_rfl, by positivity⟩]
  positivity

/-- Strict negativity of the maximum backward one-switching displacement at $\theta_1 = \pi / 2$
for the benchmark swimmer parameters $a = 10$, $\xi = 1$, $\eta = 2$, $m = 1$, $m_{11} = 10 \pi$,
$m_{22} = \pi / 10$, $\theta_0 = \pi / 6$. -/
theorem scallopOneSwitchDisp_benchmark_pi_div_two_neg :
    scallopOneSwitchDisp 10 1 2 1 (10 * Real.pi) (Real.pi / 10) (Real.pi / 6) (Real.pi / 2) <
      0 := by
  rw [scallopOneSwitchDisp_neg_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by linarith [Real.pi_pos])
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨by positivity, le_rfl⟩]
  linarith [Real.pi_pos]

end Papers.arxiv_1903_00557
