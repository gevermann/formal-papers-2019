module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Taheri, John L. Junkins, Ilya
   Kolmanovsky, Anouck Girard, "A Novel Approach for Optimal Trajectory Design with Multiple
   Operation Modes of Propulsion System, Part 1", arXiv:1910.09109 (v1),
   https://arxiv.org/abs/1910.09109. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_1910_09109.CompositeSmoothing
public import Papers.arxiv_1910_09109.InvariantEmbedding
public import Papers.arxiv_1910_09109.PowerAndPropulsion

import PaperLib.Optimization.Control.CompositeSmoothControl
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1910_09109.CostateDynamics


/-!
# Earth-to-Dionysus VIVT Mission Formulation and LVLH Steering Angles

Formalization of Section 5 (Earth-to-Dionysus low-thrust trajectory design and LVLH
thrust-steering angle parameterization) from `arXiv:1910.09109v1` (`P1.tex`).

## Main declarations

- `lvlhThrustVector`, `lvlhThrustVector_def`, `inner_lvlhThrustVector_radial`,
  `inner_lvlhThrustVector_transverse`, `inner_lvlhThrustVector_normal`,
  `norm_lvlhThrustVector`, `inertialToLvlhMatrix_mulVec_lvlhThrustVector`: LVLH thrust-steering
  angle parameterization $(\epsilon, \delta)$.
- `earthDionysus_mission_parameters`: Earth-to-Dionysus mission parameters (`P1.tex`, Section 5,
  Eqs. (60)–(61), and Table 1).
- `exists_earthDionysus_smoothing_witness`: non-degenerate smoothing witness at
  $\rho_b = \rho_c = 10^{-5}$ with state-coupled MEE kinematics, Jupiter secondary-body
  perturbation, and heliocentric available power.

## Source correspondence

From `P1.tex` (Section 5, `arXiv:1910.09109v1`):
- LVLH thrust steering angles $(\epsilon, \delta)$ (`P1.tex`, Section 5):
  `lvlhThrustVector`, `norm_lvlhThrustVector`, `inner_lvlhThrustVector_radial`,
  `inner_lvlhThrustVector_transverse`, `inner_lvlhThrustVector_normal`,
  `inertialToLvlhMatrix_mulVec_lvlhThrustVector`.
- Earth-to-Dionysus mission parameters (Eqs. (60)–(61), Table 1) and $\rho_b = \rho_c = 10^{-5}$
  smoothing witness: `earthDionysus_mission_parameters`, `exists_earthDionysus_smoothing_witness`.
-/

public section

open Filter Finset Metric PaperLib Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_1910_09109

section EarthDionysusAndSteeringAngles

/-- LVLH thrust steering unit vector parameterized by in-plane angle $\epsilon$ (measured
clockwise from $\hat{\mathbf{u}}_t$ toward $\hat{\mathbf{u}}_r$) and out-of-plane angle
$\delta$ (measured positively toward $\hat{\mathbf{u}}_h$):
$\hat{\bm{\alpha}}(\epsilon, \delta) =
\cos\delta (\sin\epsilon\,\hat{\mathbf{u}}_r + \cos\epsilon\,\hat{\mathbf{u}}_t) +
\sin\delta\,\hat{\mathbf{u}}_h$. -/
@[expose] def lvlhThrustVector (r v : EuclideanSpace ℝ (Fin 3)) (eps delta : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.cos delta * Real.sin eps) • lvlhRadial r +
    (Real.cos delta * Real.cos eps) • lvlhTransverse r v +
    Real.sin delta • lvlhNormal r v

/-- Definitional unfolding of `lvlhThrustVector`. -/
theorem lvlhThrustVector_def (r v : EuclideanSpace ℝ (Fin 3)) (eps delta : ℝ) :
    lvlhThrustVector r v eps delta =
      (Real.cos delta * Real.sin eps) • lvlhRadial r +
        (Real.cos delta * Real.cos eps) • lvlhTransverse r v +
        Real.sin delta • lvlhNormal r v := rfl

/-- Radial LVLH component $\langle \hat{\bm{\alpha}}(\epsilon, \delta), \hat{\mathbf{u}}_r \rangle
= \cos\delta \sin\epsilon$ whenever $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem inner_lvlhThrustVector_radial {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) (eps delta : ℝ) :
    inner ℝ (lvlhThrustVector r v eps delta) (lvlhRadial r) =
      Real.cos delta * Real.sin eps := by
  have hur : inner ℝ (lvlhRadial r) (lvlhRadial r) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lvlhRadial hrv, one_pow]
  have hut : inner ℝ (lvlhTransverse r v) (lvlhRadial r) = 0 := by
    rw [real_inner_comm]
    exact inner_lvlhRadial_lvlhTransverse r v
  have huh : inner ℝ (lvlhNormal r v) (lvlhRadial r) = 0 := by
    rw [real_inner_comm]
    exact inner_lvlhRadial_lvlhNormal r v
  rw [lvlhThrustVector_def, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left]
  simp only [conj_trivial, hur, hut, huh]
  ring

/-- Transverse LVLH component $\langle \hat{\bm{\alpha}}(\epsilon, \delta), \hat{\mathbf{u}}_t
\rangle = \cos\delta \cos\epsilon$ whenever $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem inner_lvlhThrustVector_transverse {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) (eps delta : ℝ) :
    inner ℝ (lvlhThrustVector r v eps delta) (lvlhTransverse r v) =
      Real.cos delta * Real.cos eps := by
  have hur := inner_lvlhRadial_lvlhTransverse r v
  have hut : inner ℝ (lvlhTransverse r v) (lvlhTransverse r v) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lvlhTransverse hrv, one_pow]
  have huh : inner ℝ (lvlhNormal r v) (lvlhTransverse r v) = 0 := by
    rw [real_inner_comm]
    exact inner_lvlhTransverse_lvlhNormal r v
  rw [lvlhThrustVector_def, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left]
  simp only [conj_trivial, hur, hut, huh]
  ring

/-- Out-of-plane LVLH component $\langle \hat{\bm{\alpha}}(\epsilon, \delta), \hat{\mathbf{u}}_h
\rangle = \sin\delta$ whenever $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem inner_lvlhThrustVector_normal {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) (eps delta : ℝ) :
    inner ℝ (lvlhThrustVector r v eps delta) (lvlhNormal r v) = Real.sin delta := by
  have hur := inner_lvlhRadial_lvlhNormal r v
  have hut := inner_lvlhTransverse_lvlhNormal r v
  have huh : inner ℝ (lvlhNormal r v) (lvlhNormal r v) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lvlhNormal hrv, one_pow]
  rw [lvlhThrustVector_def, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left]
  simp only [conj_trivial, hur, hut, huh]
  ring

/-- Unit Euclidean norm $\|\hat{\bm{\alpha}}(\epsilon, \delta)\| = 1$ across all steering angles
$(\epsilon, \delta) \in \mathbb{R}^2$ whenever $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem norm_lvlhThrustVector {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) (eps delta : ℝ) :
    ‖lvlhThrustVector r v eps delta‖ = 1 := by
  have hsq : ‖lvlhThrustVector r v eps delta‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [lvlhThrustVector_def]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_lvlhThrustVector_radial hrv, inner_lvlhThrustVector_transverse hrv,
      inner_lvlhThrustVector_normal hrv]
    have htrig : Real.cos delta ^ 2 * (Real.sin eps ^ 2 + Real.cos eps ^ 2) +
        Real.sin delta ^ 2 = 1 := by
      rw [Real.sin_sq_add_cos_sq, mul_one, Real.cos_sq_add_sin_sq]
    linarith
  nlinarith [norm_nonneg (lvlhThrustVector r v eps delta)]

/-- LVLH coordinate representation $\mathbf{C}_{I}^{\mathrm{LVLH}} \hat{\bm{\alpha}}(\epsilon,
\delta) = [\cos\delta \sin\epsilon,\, \cos\delta \cos\epsilon,\, \sin\delta]^{\top}$ whenever
$\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem inertialToLvlhMatrix_mulVec_lvlhThrustVector {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) (eps delta : ℝ) :
    Matrix.mulVec (inertialToLvlhMatrix r v) (lvlhThrustVector r v eps delta).ofLp =
      ![Real.cos delta * Real.sin eps, Real.cos delta * Real.cos eps, Real.sin delta] := by
  rw [lvlhThrustVector_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    inertialToLvlhMatrix_mulVec_radial hrv, inertialToLvlhMatrix_mulVec_transverse hrv,
    inertialToLvlhMatrix_mulVec_normal hrv]
  ext i
  fin_cases i <;> simp

/-- Section 5 Earth-to-Dionysus rendezvous mission parameters (`P1.tex`): J2000 initial Earth-SOI
boundary state $(\mathbf{r}_0, \mathbf{v}_0)$, J2000 terminal Dionysus state
$(\mathbf{r}_f, \mathbf{v}_f)$, $10\ \mathrm{kW}$ solar array with $2\%/\mathrm{yr}$ degradation,
$400\ \mathrm{W}$ PPU load, $\eta = 0.65$ VIVT thruster with $I_{\mathrm{sp}} \in [3000, 6000]\
\mathrm{s}$, $4000\ \mathrm{kg}$ initial mass, $3543$-day time of flight, and $N_{\mathrm{sb}} = 8$
planetary perturbers. -/
theorem earthDionysus_mission_parameters :
    ∃ (r0 v0 rf vf : EuclideanSpace ℝ (Fin 3))
      (spec : SolarArray) (load : SpacecraftPpuLoad) (eng : VivtThruster)
      (m0 tofDays : ℝ) (nSb : ℕ),
      tofDays = 3543 ∧ m0 = 4000 ∧ eng.eta = 65 / 100 ∧
      eng.cMin = exhaustVelocity eng.g0 3000 ∧
      eng.cMax = exhaustVelocity eng.g0 6000 ∧
      spec.p0Bol = 10000 ∧ spec.sigma = 1 / 50 ∧
      spacecraftPpuPower load 1 = 400 ∧ nSb = 8 ∧
      vecCross r0 v0 ≠ 0 ∧ vecCross rf vf ≠ 0 ∧
      inertialToLvlhMatrix r0 v0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      0 < availablePower spec load 0 1 ∧
      availablePower spec load (tofDays / (36525 / 100)) 1 < availablePower spec load 0 1 ∧
      vivtThrust eng.eta eng.pMax eng.cMax < vivtThrust eng.eta eng.pMax eng.cMin := by
  let r0 : EuclideanSpace ℝ (Fin 3) :=
    !₂[-456158865006029 / 100000000, 147076954664376 / 1000000, -225994592436179 / 100000000000]
  let v0 : EuclideanSpace ℝ (Fin 3) :=
    !₂[-302650979882182 / 10000000000000, -848685467901138 / 1000000000000000,
      505303606281563 / 10000000000000000000]
  let rf : EuclideanSpace ℝ (Fin 3) :=
    !₂[-305026788667814 / 1000000, 307051467941918 / 1000000, 828998995682193 / 10000000]
  let vf : EuclideanSpace ℝ (Fin 3) :=
    !₂[-423872656978066 / 100000000000000, -13436307899221 / 1000000000000,
      565362569286115 / 1000000000000000]
  let spec : SolarArray := inverseSquareSolarArray 10000 (1 / 50)
  let load : SpacecraftPpuLoad := ⟨400, 0, 0⟩
  let g0 : ℝ := 980665 / 100000
  let eng : VivtThruster := ⟨65 / 100, 0, 9600, 3000 * g0, 6000 * g0, g0⟩
  have hr0v0 : vecCross r0 v0 ≠ 0 := by
    intro h
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) h
    simp [vecCross_def, cross_apply, r0, v0] at h2
    norm_num at h2
  have hrfvf : vecCross rf vf ≠ 0 := by
    intro h
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) h
    simp [vecCross_def, cross_apply, rf, vf] at h2
    norm_num at h2
  have hava0 : 0 < availablePower spec load 0 1 := by
    rw [availablePower_zero_tau, solarRadialFactor_inverseSquare, spacecraftPpuPower_const]
    norm_num [spec, inverseSquareSolarArray_p0Bol]
  have hdeg :
      availablePower spec load (3543 / (36525 / 100)) 1 < availablePower spec load 0 1 := by
    refine availablePower_lt_zeroDecay spec load
      (by norm_num [spec, inverseSquareSolarArray_sigma])
      (by norm_num [spec, inverseSquareSolarArray_sigma])
      (by norm_num) ?_ (by norm_num [spec, inverseSquareSolarArray_p0Bol])
    rw [solarRadialFactor_inverseSquare]
    norm_num
  have hthrust : vivtThrust eng.eta eng.pMax eng.cMax < vivtThrust eng.eta eng.pMax eng.cMin := by
    simp only [vivtThrust_def]
    exact div_lt_div_of_pos_left (by norm_num [eng]) (by norm_num [eng, g0]) (by norm_num [eng, g0])
  exact ⟨r0, v0, rf, vf, spec, load, eng, 4000, 3543, 8, rfl, rfl, rfl,
    by simp [exhaustVelocity_def, eng], by simp [exhaustVelocity_def, eng],
    rfl, rfl, spacecraftPpuPower_const 400 1, rfl, hr0v0, hrfvf,
    inertialToLvlhMatrix_mem_specialOrthogonalGroup hr0v0, hava0, hdeg, hthrust⟩

/-- **Earth-to-Dionysus mission smoothing witness at $\rho_b = \rho_c = 10^{-5}$** with
state-coupled MEE kinematics $(\mathbf{r}(\mathbf{x}), \mathbf{v}(\mu, \mathbf{x}))$,
Jupiter secondary-body perturbation, and heliocentric solar-array available power
$P_{\mathrm{ava}}(\mathbf{x}, t)$ ($10\ \mathrm{kW}$ BOL, $2\%/\mathrm{yr}$ degradation,
$400\ \mathrm{W}$ PPU). -/
theorem exists_earthDionysus_smoothing_witness :
    ∃ (mu : ℝ) (bodies : Fin 1 → SecondaryBody)
      (rSun alphaDesired : EuclideanSpace ℝ (Fin 3))
      (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ) (pAvaMin cMin cMax tl tu : ℝ)
      (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t rhoB rhoC : ℝ),
      rhoB = 1 / 100000 ∧ rhoC = 1 / 100000 ∧ meePrimerVector mu x lam ≠ 0 ∧
      |smoothCompositeC cMin cMax (optimalExhaustVel mu x m lam lamM) rhoC -
        max cMin (min (optimalExhaustVel mu x m lam lamM) cMax)| ≤ (7 / (2 * Real.exp 1)) * rhoC ∧
      0 < (smoothedControlTriple (meePrimerVector mu x lam) alphaDesired (pAva x t) (pAva x t)
        pAvaMin cMin cMax (powerSwitchingFunction mu x m lam lamM
          (smoothCompositeC cMin cMax (optimalExhaustVel mu x m lam lamM) rhoC))
        (optimalExhaustVel mu x m lam lamM) tl tu t rhoB rhoC).2.1 ∧
      0 < (smoothedControlTriple (meePrimerVector mu x lam) alphaDesired (pAva x t) (pAva x t)
        pAvaMin cMin cMax (powerSwitchingFunction mu x m lam lamM
          (smoothCompositeC cMin cMax (optimalExhaustVel mu x m lam lamM) rhoC))
        (optimalExhaustVel mu x m lam lamM) tl tu t rhoB rhoC).2.2 ∧
      ‖(smoothedControlTriple (meePrimerVector mu x lam) alphaDesired (pAva x t) (pAva x t)
        pAvaMin cMin cMax (powerSwitchingFunction mu x m lam lamM
          (smoothCompositeC cMin cMax (optimalExhaustVel mu x m lam lamM) rhoC))
        (optimalExhaustVel mu x m lam lamM) tl tu t rhoB rhoC).1‖ ≤ 1 ∧
      ContDiffAt ℝ ⊤ (fun q : ((Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ) × ℝ ↦
        smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
          tl tu q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 rhoB rhoC) ((x, m, lam, lamM), t) ∧
      0 < (smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
        tl tu x m lam lamM t rhoB rhoC).1 5 ∧
      (smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
        tl tu x m lam lamM t rhoB rhoC).2.1 < 0 ∧
      (smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
        tl tu x m lam lamM t rhoB rhoC).2.2.2 < 0 := by
  let mu : ℝ := 132712440018
  let bodies : Fin 1 → SecondaryBody := fun _ ↦ ⟨126686534, !₂[778000000, 0, 0]⟩
  let spec : SolarArray := inverseSquareSolarArray 10000 (1 / 50)
  let load : SpacecraftPpuLoad := ⟨400, 0, 0⟩
  let au : ℝ := 149597870
  let pAva : (Fin 6 → ℝ) → ℝ → ℝ :=
    heliocentricAvailablePower spec load 0 au (fun t ↦ t / (36525 / 100))
  let alphaDesired : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let g0 : ℝ := 980665 / 100000; let cMin : ℝ := 3000 * g0; let cMax : ℝ := 6000 * g0
  let x : Fin 6 → ℝ := ![149597870, 1 / 50, -1 / 100, 1 / 20, -1 / 25, 0]
  let lam : Fin 6 → ℝ := ![0, -1, 0, 0, 0, 0]
  have hx0' : x 0 = 149597870 := rfl; have hx1' : x 1 = 1 / 50 := rfl
  have hx2' : x 2 = -1 / 100 := rfl; have hx3' : x 3 = 1 / 20 := rfl
  have hx4' : x 4 = -1 / 25 := rfl; have hx5' : x 5 = 0 := rfl
  have hl0' : lam 0 = 0 := rfl; have hl1' : lam 1 = -1 := rfl
  have hl2' : lam 2 = 0 := rfl; have hl3' : lam 3 = 0 := rfl
  have hl4' : lam 4 = 0 := rfl; have hl5' : lam 5 = 0 := rfl
  have hpos_x0 : 0 < x 0 := by norm_num [hx0']
  have hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0 := by norm_num [hx1', hx2', hx5']
  have hr_norm : ‖meePosition x‖ = 149597870 / (51 / 50) := by
    rw [norm_meePosition hpos_x0.le (by norm_num [hx1', hx2', hx5'])]
    norm_num [hx0', hx1', hx2', hx5']
  have hrSun : meePosition x ≠ 0 := by
    intro h; have hn := congrArg norm h; simp [hr_norm] at hn
  have hr0_lt : (meePosition x).ofLp (0 : Fin 3) < 200000000 := by
    simp [meePosition_def, x]; norm_num
  have hrJ_lb : (500000000 : ℝ) ≤ ‖meePosition x - (bodies 0).pos‖ := by
    have h0 : |(meePosition x - (bodies 0).pos).ofLp (0 : Fin 3)| ≤
        ‖meePosition x - (bodies 0).pos‖ :=
      PiLp.norm_apply_le (meePosition x - (bodies 0).pos) (0 : Fin 3)
    have hdiff : 778000000 - (meePosition x).ofLp (0 : Fin 3) ≤
        |(meePosition x - (bodies 0).pos).ofLp (0 : Fin 3)| := by
      simp only [PiLp.sub_apply, bodies, Matrix.cons_val_zero]
      linarith [neg_le_abs ((meePosition x).ofLp (0 : Fin 3) - 778000000)]
    linarith
  have hrj : ∀ j : Fin 1, meePosition x ≠ (bodies j).pos := fun j h ↦ by
    fin_cases j; have hn := sub_eq_zero.mpr h; rw [hn, norm_zero] at hrJ_lb; norm_num at hrJ_lb
  have hpAva_eq : pAva x 0 = 10000 * (51 / 50 : ℝ) ^ 2 - 400 := by
    simp only [pAva, heliocentricAvailablePower_def, zero_div, availablePower_zero_tau, sub_zero,
      hr_norm, spec, load, au, solarRadialFactor_inverseSquare, inverseSquareSolarArray_p0Bol,
      spacecraftPpuPower_const]
    ring
  have hpAva_pos : 0 < pAva x 0 := by rw [hpAva_eq]; norm_num
  have hpAva_lt : pAva x 0 < 10005 := by rw [hpAva_eq]; norm_num
  have hpAva_cd : ContDiffAt ℝ ⊤ (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (x, 0) := by
    have hfn : (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) = fun p ↦
        Real.exp (Real.log (1 - 1 / 50) * (p.2 / (36525 / 100))) *
          (1 / (‖meePosition p.1‖ / au) ^ 2) * 10000 - 400 := by
      ext p
      simp only [pAva, heliocentricAvailablePower_def, availablePower_def, solarArrayPower_def,
        solarDegradation_def, solarRadialFactor_inverseSquare, spacecraftPpuPower_const, spec, load,
        inverseSquareSolarArray_p0Bol, inverseSquareSolarArray_sigma, sub_zero]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 50)]
    rw [hfn]
    have hx_cd : ContDiffAt ℝ ⊤ (fun p : (Fin 6 → ℝ) × ℝ ↦ p.1) (x, 0) := contDiffAt_fst
    have hr_cd : ContDiffAt ℝ ⊤ (fun p : (Fin 6 → ℝ) × ℝ ↦ meePosition p.1) (x, 0) :=
      (contDiffAt_meePosition hw0).comp (g := meePosition) (x, 0) hx_cd
    have hnr_cd : ContDiffAt ℝ ⊤ (fun p : (Fin 6 → ℝ) × ℝ ↦ ‖meePosition p.1‖ / au) (x, 0) :=
      (hr_cd.norm ℝ hrSun).div_const au
    have hnr_ne : ‖meePosition x‖ / au ≠ 0 :=
      div_ne_zero (norm_ne_zero_iff.mpr hrSun) (by norm_num [au])
    exact ((((Real.contDiff_exp.contDiffAt.comp (x, 0)
        (contDiffAt_const.mul (contDiffAt_snd.div_const (36525 / 100)))).mul
      (contDiffAt_const.div (hnr_cd.pow 2) (pow_ne_zero 2 hnr_ne))).mul contDiffAt_const).sub
      contDiffAt_const)
  set p := meePrimerVector mu x lam; set m1 : ℝ := Real.sqrt ((149597870 : ℝ) / 132712440018)
  have hm1_eq : Real.sqrt (149597870 / mu) = m1 := rfl
  have hm1_gt : (1 / 30 : ℝ) < m1 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hm1_lt : m1 < (1 / 28 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp0_eq : p.ofLp 0 = 0 := by
    rw [meePrimerVector_apply, Fin.sum_univ_six, meeControlMat_def]
    simp [Matrix.of_apply, hx0', hx1', hx2', hx3', hx4', hx5', hl0', hl1', hl2', hl3', hl4', hl5']
  have hp1_eq : p.ofLp 1 = m1 * 2 := by
    rw [meePrimerVector_apply, Fin.sum_univ_six, meeControlMat_def]
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, one_div, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val, zero_mul, add_zero, neg_add_rev, hx0', hx1', hx2', hx3', hx4', hx5',
      hl0', hl1', hl2', hl3', hl4', hl5']
    rw [hm1_eq]; norm_num
  have hp2_eq : p.ofLp 2 = m1 * (1 / 2550) := by
    rw [meePrimerVector_apply, Fin.sum_univ_six, meeControlMat_def]
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, one_div, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_zero, zero_mul,
      Matrix.cons_val_one, zero_add, neg_add_rev, neg_neg, hx0', hx1', hx2', hx3', hx4', hx5',
      hl0', hl1', hl2', hl3', hl4', hl5']
    rw [hm1_eq]; norm_num; ring
  have hp_ne : p ≠ 0 := by
    intro h; have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) h
    rw [hp1_eq] at h1; simp only [PiLp.zero_apply] at h1; linarith
  have hp_lb : (1 / 15 : ℝ) < ‖p‖ := by
    have h1 : |p.ofLp 1| ≤ ‖p‖ := PiLp.norm_apply_le p 1
    rw [hp1_eq, abs_of_pos (by positivity)] at h1; linarith
  have hp_ub : ‖p‖ < (1 / 13 : ℝ) := by
    have hm1_sq : m1 ^ 2 < 1 / 784 := by nlinarith [hm1_gt, hm1_lt]
    have hsq : ‖p‖ ^ 2 = (m1 * 2) ^ 2 + (m1 * (1 / 2550)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hp0_eq, hp1_eq, hp2_eq]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  set cOp := optimalExhaustVel mu x 4000 lam (-1 / 3)
  have hcOp_eq : cOp = (8000 / 3 : ℝ) / ‖p‖ := by
    dsimp [cOp]; rw [optimalExhaustVel_def]; ring
  have hcOp_lb : (34666 : ℝ) < cOp := by
    rw [hcOp_eq, lt_div_iff₀ (norm_pos_iff.mpr hp_ne)]; linarith
  have hcOp_ub : cOp < (40000 : ℝ) := by
    rw [hcOp_eq, div_lt_iff₀ (norm_pos_iff.mpr hp_ne)]; linarith
  have hcc : cMin < cMax := by norm_num [cMin, cMax, g0]
  have hcerr : |smoothCompositeC cMin cMax cOp (1 / 100000) - max cMin (min cOp cMax)| ≤
      (7 / (2 * Real.exp 1)) * (1 / 100000) := by
    have h := abs_smoothCompositeC_sub_max_min_le hcc cOp (by norm_num : (0 : ℝ) < 1 / 100000)
    rwa [show (4 + (|cMin| + |cMax|) / (cMax - cMin)) / (2 * Real.exp 1) =
        7 / (2 * Real.exp 1) by norm_num [cMin, cMax, g0]] at h
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hcerr_num : |smoothCompositeC cMin cMax cOp (1 / 100000) - max cMin (min cOp cMax)| < 1 := by
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 7)
      (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * Real.exp 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    linarith
  have hclamp : max cMin (min cOp cMax) = cOp := by
    rw [min_eq_left (by norm_num [cMax, g0]; linarith),
      max_eq_right (by norm_num [cMin, g0]; linarith)]
  set c := smoothCompositeC cMin cMax cOp (1 / 100000)
  have hc_lb : (34665 : ℝ) < c := by
    rw [hclamp] at hcerr_num; linarith [(abs_sub_le_iff.mp hcerr_num.le).2]
  have hc_pos : 0 < c := by linarith
  set S := powerSwitchingFunction mu x 4000 lam (-1 / 3) c
  set uFull := smoothedControlTriple p alphaDesired (pAva x 0) (pAva x 0) 500 cMin cMax S cOp
    1000 1100 0 (1 / 100000) (1 / 100000)
  set uThr := smoothedControlTriple p alphaDesired 1 (pAva x 0) 500 cMin cMax S cOp
    1000 1100 0 (1 / 100000) (1 / 100000)
  obtain ⟨huFullPow_pos, _⟩ := smoothPowerWithZeroThrust_pos_and_lt
    hpAva_pos (pAva x 0) 500 S 1000 1100 0 (1 / 100000) (1 / 100000)
  obtain ⟨huThr_pos, huThr_lt⟩ := smoothPowerWithZeroThrust_pos_and_lt
    zero_lt_one (pAva x 0) 500 S 1000 1100 0 (1 / 100000) (1 / 100000)
  have huThr_val : uThr.2.1 =
      smoothPowerWithZeroThrust 1 (pAva x 0) 500 S 1000 1100 0 (1 / 100000) (1 / 100000) := rfl
  have hP_pos : 0 < uThr.2.1 * pAva x 0 := mul_pos (huThr_val ▸ huThr_pos) hpAva_pos
  have hP_lt : uThr.2.1 * pAva x 0 < 10005 := by
    nlinarith [huThr_val ▸ huThr_pos, huThr_val ▸ huThr_lt]
  have huAlpha_norm : ‖uFull.1‖ ≤ 1 := norm_smoothThrustDirection_le_one hp_ne
    (by rw [EuclideanSpace.norm_eq]; simp [alphaDesired, Fin.sum_univ_three])
    1000 1100 0 (1 / 100000)
  have hcd := @contDiffAt_smoothedTrajectoryRHS _ _ mu (by norm_num) bodies 0 (65 / 100) pAva
    500 cMin cMax alphaDesired 1000 1100 x 4000 lam (-1 / 3) 0 (1 / 100000) (1 / 100000)
    hpos_x0 hw0 hrSun hrj hp_ne (by norm_num) hc_pos.ne' (by norm_num) (by norm_num) ⊤
    (hpAva_cd.of_le le_top)
  have hmdot : (smoothedTrajectoryRHS mu bodies 0 (65 / 100) pAva 500 cMin cMax
      alphaDesired 1000 1100 x 4000 lam (-1 / 3) 0 (1 / 100000) (1 / 100000)).2.1 < 0 := by
    rw [smoothedTrajectoryRHS_def, vivtTrajectoryRHS_def]
    dsimp only
    rw [vivtStateMassRHS_def]
    exact vivtMassRate_neg (by norm_num) hP_pos hc_pos.ne'
  set w := zeroThrustWindow 1000 1100 0 (1 / 100000)
  have hw_nonneg : 0 ≤ w := (zeroThrustWindow_pos 1000 1100 0 (1 / 100000)).le
  have hw_lt : w < 1 / 4 := by
    have h1 := (Optimization.htsWindow_le_exp_max 1000 1100 0 (1 / 100000)).trans
      (Real.exp_le_exp.mpr (by norm_num :
        -2 * max ((1000 : ℝ) - 0) (0 - 1100) / (1 / 100000) ≤ -2))
    have h4 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by
      have h4' : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 :=
        mul_lt_mul' hexp_gt.le hexp_gt (by norm_num) (by positivity)
      linarith
    have h2 : Real.exp (-2) < 1 / 4 := by
      rw [show (-2 : ℝ) = -(1 + 1) by norm_num, Real.exp_neg, Real.exp_add,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr h4
    exact h1.trans_lt h2
  have hlamMdot : (smoothedTrajectoryRHS mu bodies 0 (65 / 100) pAva 500 cMin cMax
      alphaDesired 1000 1100 x 4000 lam (-1 / 3) 0 (1 / 100000) (1 / 100000)).2.2.2 < 0 := by
    rw [smoothedTrajectoryRHS_def, vivtTrajectoryRHS_def]; dsimp only
    have hinner_pos : 0 < inner ℝ p uThr.1 := by
      rw [show uThr.1 = (1 - w) • ((‖p‖⁻¹) • p) + w • alphaDesired from rfl, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ by
          have hne := (norm_pos_iff.mpr hp_ne).ne'; field_simp [hne]]
      have hcs : -‖p‖ ≤ inner ℝ p alphaDesired := by
        have habs := abs_real_inner_le_norm p alphaDesired
        rw [show ‖alphaDesired‖ = 1 by
          rw [EuclideanSpace.norm_eq]; simp [alphaDesired, Fin.sum_univ_three], mul_one] at habs
        exact (abs_le.mp habs).1
      have h1 : w * (-‖p‖) ≤ w * inner ℝ p alphaDesired := mul_le_mul_of_nonneg_left hcs hw_nonneg
      have h2 : 0 < (1 - 2 * w) * ‖p‖ := mul_pos (by linarith) (norm_pos_iff.mpr hp_ne)
      linarith
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos
      (div_pos (mul_pos (by norm_num) hP_pos) (mul_pos (by norm_num) hc_pos))) hinner_pos
  have hldot : 0 < (smoothedTrajectoryRHS mu bodies 0 (65 / 100) pAva 500 cMin cMax
      alphaDesired 1000 1100 x 4000 lam (-1 / 3) 0 (1 / 100000) (1 / 100000)).1 5 := by
    rw [smoothedTrajectoryRHS_def, vivtTrajectoryRHS_def]; dsimp only
    rw [vivtStateMassRHS_fst_eq]; dsimp only
    set uProp := vivtPropulsiveAccel (65 / 100) (uThr.2.1 * pAva x 0) c 4000 uThr.1
    set asb := secondaryBodyLvlhAccel bodies 0 (meePosition x) (meeVelocity mu x)
    have hrv : vecCross (meePosition x) (meeVelocity mu x) ≠ 0 :=
      vecCross_meePosition_meeVelocity_ne_zero (by norm_num [mu]) hpos_x0 hw0
    have hasb_norm := norm_secondaryBodyLvlhAccel_le bodies 0 (meePosition x) (meeVelocity mu x)
      hrv (fun _ ↦ by norm_num [bodies]) hrSun hrj
    have hasb2 : |asb.ofLp (2 : Fin 3)| ≤ 1 / 1000000 := by
      have hcomp : |asb.ofLp (2 : Fin 3)| ≤ ‖asb‖ := PiLp.norm_apply_le asb (2 : Fin 3)
      have h1 : (‖meePosition x - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2)⁻¹ ≤
          (140000000 ^ 2 : ℝ)⁻¹ := by
        rw [sub_zero, hr_norm]; norm_num
      have h2 : (‖meePosition x - (bodies 0).pos‖ ^ 2)⁻¹ ≤ (500000000 ^ 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hrJ_lb 2)
      have hle' : ‖asb‖ ≤ 126686534 * ((‖meePosition x - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2)⁻¹ +
          (‖meePosition x - (bodies 0).pos‖ ^ 2)⁻¹) := by simpa [asb, bodies] using hasb_norm
      linarith
    have huProp2 : |uProp.ofLp (2 : Fin 3)| ≤ 1 / 10000 := by
      have hu1_2 : |uThr.1.ofLp (2 : Fin 3)| ≤ 1 :=
        (PiLp.norm_apply_le uThr.1 (2 : Fin 3)).trans huAlpha_norm
      have hcoeff_lt : (1 / 4000 : ℝ) * (2 * (65 / 100) * (uThr.2.1 * pAva x 0) / c) <
          1 / 10000 := by
        have h1 := (div_lt_div_of_pos_right (by linarith :
          2 * (65 / 100 : ℝ) * (uThr.2.1 * pAva x 0) < 2 * (65 / 100 : ℝ) * 10005) hc_pos).trans
          (div_lt_div_of_pos_left (by norm_num) (by norm_num) hc_lb)
        linarith
      have hpos_c : 0 < (1 / 4000 : ℝ) * (2 * (65 / 100) * (uThr.2.1 * pAva x 0) / c) :=
        mul_pos (by norm_num) (div_pos (mul_pos (by norm_num) hP_pos) hc_pos)
      rw [show uProp.ofLp (2 : Fin 3) =
          (1 / 4000 : ℝ) * (2 * (65 / 100) * (uThr.2.1 * pAva x 0) / c) * uThr.1.ofLp (2 : Fin 3) by
        simp [uProp, vivtPropulsiveAccel_def], abs_mul, abs_of_pos hpos_c]
      exact (mul_le_mul hcoeff_lt.le hu1_2 (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    have hmu_sq : √mu ^ 2 = mu := Real.sq_sqrt (by norm_num [mu])
    have hsqrt_mu_pos : 0 < √mu := Real.sqrt_pos.mpr (by norm_num [mu])
    have hdrift_val : meeDrift mu x 5 = √mu * √149597870 * ((51 / 50 : ℝ) / 149597870) ^ 2 := by
      rw [meeDrift_five, hx0', hx1', hx2', hx5', Real.sqrt_mul (by norm_num [mu])]
      simp only [Real.cos_zero, Real.sin_zero]; ring
    have hrow5 : ∀ q : EuclideanSpace ℝ (Fin 3), Matrix.mulVec (meeControlMat mu x) q.ofLp 5 =
        √mu * √149597870 * (((50 / 51 : ℝ) * 25⁻¹ / mu) * q.ofLp (2 : Fin 3)) := by
      intro q; rw [meeControlMat_def]
      simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.of_apply,
        Fin.sum_univ_three, hx0', hx1', hx2', hx3', hx4', hx5']
      field_simp [hsqrt_mu_pos.ne']; rw [hmu_sq]; ring
    have hneg_sum : -(101 / 1000000 : ℝ) ≤ uProp.ofLp (2 : Fin 3) + asb.ofLp (2 : Fin 3) := by
      linarith [(abs_le.mp huProp2).1, (abs_le.mp hasb2).1]
    have hcoeff_pos : 0 < ((51 / 50 : ℝ) / 149597870) ^ 2 +
        ((50 / 51 : ℝ) * 25⁻¹ / mu) * (uProp.ofLp (2 : Fin 3) + asb.ofLp (2 : Fin 3)) := by
      have hb := mul_le_mul_of_nonneg_left hneg_sum
        (by norm_num [mu] : (0 : ℝ) ≤ (50 / 51) * 25⁻¹ / mu)
      norm_num [mu] at hb ⊢; linarith
    change 0 < meeDrift mu x 5 + Matrix.mulVec (meeControlMat mu x) uProp.ofLp 5 +
      Matrix.mulVec (meeControlMat mu x) asb.ofLp 5
    rw [hdrift_val, hrow5 uProp, hrow5 asb, show √mu * √149597870 *
        ((51 / 50 : ℝ) / 149597870) ^ 2 +
        √mu * √149597870 * (((50 / 51 : ℝ) * 25⁻¹ / mu) * uProp.ofLp (2 : Fin 3)) +
        √mu * √149597870 * (((50 / 51 : ℝ) * 25⁻¹ / mu) * asb.ofLp (2 : Fin 3)) =
        (√mu * √149597870) * (((51 / 50 : ℝ) / 149597870) ^ 2 +
          ((50 / 51 : ℝ) * 25⁻¹ / mu) * (uProp.ofLp (2 : Fin 3) + asb.ofLp (2 : Fin 3))) by ring]
    exact mul_pos (mul_pos hsqrt_mu_pos (Real.sqrt_pos.mpr (by norm_num))) hcoeff_pos
  exact ⟨mu, bodies, 0, alphaDesired, 65 / 100, pAva, 500, cMin, cMax, 1000, 1100,
    x, 4000, lam, -1 / 3, 0, 1 / 100000, 1 / 100000, rfl, rfl, hp_ne, hcerr, huFullPow_pos, hc_pos,
    huAlpha_norm, hcd, hldot, hmdot, hlamMdot⟩

end EarthDionysusAndSteeringAngles

end Papers.arxiv_1910_09109
