module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Shaw and Georges Kesserwani,
"Stochastic Galerkin finite volume shallow flow model: well-balanced treatment over uncertain
topography", arXiv:1907.06421v1 (staged preprint dated 2019-07-15),
https://arxiv.org/abs/1907.06421. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Shallow Water Equations, Roe Solver, and Surface Gradient Method

This module formalizes the deterministic one-dimensional shallow water equations over variable
topography, steady-state open-channel hydraulics and critical-hump regime transitions, consistent
numerical fluxes with the concrete Roe approximate Riemann solver, and the well-balanced
first-order Godunov finite volume scheme based on Zhou's surface gradient method.

## Main declarations

* `Papers.arxiv_1907_06421.FlowVec`, `Papers.arxiv_1907_06421.lakeState`: conserved flow
  state vector `[h, q]^T` with real vector space structure and lake-at-rest state `[η - z, 0]^T`.
* `Papers.arxiv_1907_06421.depthVelocity`, `Papers.arxiv_1907_06421.physicalFlux`,
  `Papers.arxiv_1907_06421.bedSource`, `Papers.arxiv_1907_06421.SatisfiesContinuousSWE`,
  `Papers.arxiv_1907_06421.lakeAtRest_satisfiesContinuousSWE`: continuous 1D shallow water
  system and exact stationarity of smooth lake-at-rest profiles.
* `Papers.arxiv_1907_06421.froudeNumber`, `Papers.arxiv_1907_06421.specificEnergy`,
  `Papers.arxiv_1907_06421.criticalDepth`,
  `Papers.arxiv_1907_06421.criticalHumpAmplitude`: open-channel Froude number, Bernoulli specific
  energy, critical depth, and critical hump threshold.
* `Papers.arxiv_1907_06421.froudeNumber_lt_one_iff`,
  `Papers.arxiv_1907_06421.one_lt_froudeNumber_iff`,
  `Papers.arxiv_1907_06421.strictAntiOn_specificEnergy_supercritical`,
  `Papers.arxiv_1907_06421.strictMonoOn_specificEnergy_subcritical`,
  `Papers.arxiv_1907_06421.steady_satisfiesContinuousSWE_iff`: Froude regime characterizations,
  strict monotonicity of specific energy on supercritical and subcritical branches, and smooth
  steady-state Bernoulli conservation.
* `Papers.arxiv_1907_06421.criticalHumpAmplitude_pos`,
  `Papers.arxiv_1907_06421.existsUnique_subcritical_depth_of_lt`,
  `Papers.arxiv_1907_06421.subcritical_depth_eq_of_zero_bed`,
  `Papers.arxiv_1907_06421.unique_pos_depth_at_criticalHumpAmplitude`,
  `Papers.arxiv_1907_06421.specificHead_gt_of_gt_criticalHumpAmplitude`,
  `Papers.arxiv_1907_06421.not_exists_pos_depth_of_gt_criticalHumpAmplitude`: regime dichotomy
  across the critical hump elevation separating smooth subcritical flow, critical crest control,
  and choked transcritical transition.
* `Papers.arxiv_1907_06421.IsConsistentFlux`,
  `Papers.arxiv_1907_06421.IsRestConsistentFlux`,
  `Papers.arxiv_1907_06421.IsPosRestConsistentFlux`,
  `Papers.arxiv_1907_06421.roeVelocity`, `Papers.arxiv_1907_06421.roeSoundSpeed`,
  `Papers.arxiv_1907_06421.roeFlux`, `Papers.arxiv_1907_06421.roeFlux_self`,
  `Papers.arxiv_1907_06421.roeFlux_zero_discharge`: numerical flux consistency predicates and
  concrete Roe approximate Riemann solver.
* `Papers.arxiv_1907_06421.interfaceBed`, `Papers.arxiv_1907_06421.freeSurface`,
  `Papers.arxiv_1907_06421.reconstructDepth`, `Papers.arxiv_1907_06421.reconstructState`,
  `Papers.arxiv_1907_06421.reconstructLeft`, `Papers.arxiv_1907_06421.reconstructRight`,
  `Papers.arxiv_1907_06421.sgmSource`, `Papers.arxiv_1907_06421.detStep`,
  `Papers.arxiv_1907_06421.detStep_lakeAtRest_of_pos`,
  `Papers.arxiv_1907_06421.detStep_lakeAtRest`,
  `Papers.arxiv_1907_06421.detStep_roeFlux_lakeAtRest`,
  `Papers.arxiv_1907_06421.detStep_iterate_lakeAtRest`: surface gradient method
  reconstructions, discrete bed-slope source term, finite volume update, and single-step and
  multi-step deterministic well-balanced preservation of lake-at-rest states.

## Source correspondence

* `method.tex`, lines 7–14, `\eqref{eqn:swe}`: continuous 1D shallow water conservation law,
  conserved flow vector, physical flux vector, and topographic slope source vector.
* `method.tex`, lines 15–42, `\eqref{eqn:swe-discrete}`, `\eqref{eqn:source}`: first-order
  finite volume discretization, Roe approximate Riemann flux, surface gradient interface
  reconstructions, centered bed-slope source discretization, and deterministic well-balancing.
* `criticalSteadyState.tex`, lines 7–36: steady-state subcritical inflow/outflow hydraulics over a
  topographic hump, critical hump threshold, subcritical branch uniqueness, and transcritical
  choking above the critical hump amplitude.
-/

@[expose] public section

namespace Papers.arxiv_1907_06421

/-! ### Conserved flow vector carrier and lake-at-rest state -/

/-- Conserved flow vector `U = [h, q]^T` of the 1D shallow water equations, storing water depth
`h` and unit-width discharge `q`. -/
@[ext]
structure FlowVec where
  /-- Water depth `h`. -/
  h : ℝ
  /-- Unit-width discharge `q = h v`. -/
  q : ℝ

/-- Zero flow vector `[0, 0]^T`. -/
instance : Zero FlowVec where zero := ⟨0, 0⟩

/-- Componentwise addition of flow vectors. -/
instance : Add FlowVec where add U V := ⟨U.h + V.h, U.q + V.q⟩

/-- Componentwise negation of flow vectors. -/
instance : Neg FlowVec where neg U := ⟨-U.h, -U.q⟩

/-- Componentwise subtraction of flow vectors. -/
instance : Sub FlowVec where sub U V := ⟨U.h - V.h, U.q - V.q⟩

/-- Componentwise real scalar multiplication of flow vectors. -/
instance : SMul ℝ FlowVec where smul c U := ⟨c * U.h, c * U.q⟩

/-- Componentwise additive commutative group structure on `FlowVec`. -/
instance : AddCommGroup FlowVec where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n U := ⟨n • U.h, n • U.q⟩
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul z U := ⟨z • U.h, z • U.q⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Componentwise real vector space structure on `FlowVec`. -/
instance : Module ℝ FlowVec where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

@[simp] theorem FlowVec.zero_h : (0 : FlowVec).h = 0 := rfl
@[simp] theorem FlowVec.zero_q : (0 : FlowVec).q = 0 := rfl
@[simp] theorem FlowVec.add_h (U V : FlowVec) : (U + V).h = U.h + V.h := rfl
@[simp] theorem FlowVec.add_q (U V : FlowVec) : (U + V).q = U.q + V.q := rfl
@[simp] theorem FlowVec.neg_h (U : FlowVec) : (-U).h = -U.h := rfl
@[simp] theorem FlowVec.neg_q (U : FlowVec) : (-U).q = -U.q := rfl
@[simp] theorem FlowVec.sub_h (U V : FlowVec) : (U - V).h = U.h - V.h := rfl
@[simp] theorem FlowVec.sub_q (U V : FlowVec) : (U - V).q = U.q - V.q := rfl
@[simp] theorem FlowVec.smul_h (c : ℝ) (U : FlowVec) : (c • U).h = c * U.h := rfl
@[simp] theorem FlowVec.smul_q (c : ℝ) (U : FlowVec) : (c • U).q = c * U.q := rfl

@[simp]
theorem FlowVec.sum_h {ι : Type*} (s : Finset ι) (f : ι → FlowVec) :
    (∑ x ∈ s, f x).h = ∑ x ∈ s, (f x).h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnotmem ih => simp [Finset.sum_insert hnotmem, ih]

@[simp]
theorem FlowVec.sum_q {ι : Type*} (s : Finset ι) (f : ι → FlowVec) :
    (∑ x ∈ s, f x).q = ∑ x ∈ s, (f x).q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnotmem ih => simp [Finset.sum_insert hnotmem, ih]

/-- Still-water (lake-at-rest) state `[η - z, 0]^T` with free-surface elevation `η` over bed
elevation `z`. -/
def lakeState (η z : ℝ) : FlowVec := ⟨η - z, 0⟩

theorem lakeState_def (η z : ℝ) : lakeState η z = ⟨η - z, 0⟩ := rfl
@[simp] theorem lakeState_h (η z : ℝ) : (lakeState η z).h = η - z := rfl
@[simp] theorem lakeState_q (η z : ℝ) : (lakeState η z).q = 0 := rfl

/-! ### Continuous 1D shallow water equations -/

/-- Depth-averaged flow velocity `v = q / h`. -/
noncomputable def depthVelocity (U : FlowVec) : ℝ := U.q / U.h

theorem depthVelocity_def (U : FlowVec) : depthVelocity U = U.q / U.h := rfl
@[simp] theorem depthVelocity_apply (h q : ℝ) : depthVelocity ⟨h, q⟩ = q / h := rfl

@[simp]
theorem depthVelocity_lakeState (η z : ℝ) : depthVelocity (lakeState η z) = 0 := by
  simp [depthVelocity_def]

/-- Physical shallow water flux vector `F(U) = [q, q^2 / h + g h^2 / 2]^T`. -/
noncomputable def physicalFlux (g : ℝ) (U : FlowVec) : FlowVec :=
  ⟨U.q, U.q ^ 2 / U.h + g * U.h ^ 2 / 2⟩

theorem physicalFlux_def (g : ℝ) (U : FlowVec) :
    physicalFlux g U = ⟨U.q, U.q ^ 2 / U.h + g * U.h ^ 2 / 2⟩ := rfl
@[simp] theorem physicalFlux_h (g : ℝ) (U : FlowVec) : (physicalFlux g U).h = U.q := rfl
@[simp] theorem physicalFlux_q (g : ℝ) (U : FlowVec) :
    (physicalFlux g U).q = U.q ^ 2 / U.h + g * U.h ^ 2 / 2 := rfl

@[simp]
theorem physicalFlux_zero_q (g h : ℝ) : physicalFlux g ⟨h, 0⟩ = ⟨0, g * h ^ 2 / 2⟩ := by
  ext <;> simp

/-- Topographic bed-slope source vector `S(U, dz/dx) = [0, -g h (dz/dx)]^T`. -/
noncomputable def bedSource (g : ℝ) (U : FlowVec) (dzdx : ℝ) : FlowVec := ⟨0, -g * U.h * dzdx⟩

theorem bedSource_def (g : ℝ) (U : FlowVec) (dzdx : ℝ) :
    bedSource g U dzdx = ⟨0, -g * U.h * dzdx⟩ := rfl
@[simp] theorem bedSource_h (g : ℝ) (U : FlowVec) (dzdx : ℝ) : (bedSource g U dzdx).h = 0 := rfl
@[simp] theorem bedSource_q (g : ℝ) (U : FlowVec) (dzdx : ℝ) :
    (bedSource g U dzdx).q = -g * U.h * dzdx := rfl

/-- Classical pointwise satisfaction of the 1D shallow water equations
`∂_t U + ∂_x F(U) = S(U, ∂_x z)` on `ℝ × ℝ`, with explicit differentiability of all state, flux,
and bed profiles. -/
def SatisfiesContinuousSWE (g : ℝ) (U : ℝ → ℝ → FlowVec) (z : ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun τ ↦ (U x τ).h) t ∧
    DifferentiableAt ℝ (fun τ ↦ (U x τ).q) t ∧
    DifferentiableAt ℝ (fun y ↦ (physicalFlux g (U y t)).h) x ∧
    DifferentiableAt ℝ (fun y ↦ (physicalFlux g (U y t)).q) x ∧
    DifferentiableAt ℝ z x ∧
    deriv (fun τ ↦ (U x τ).h) t + deriv (fun y ↦ (physicalFlux g (U y t)).h) x =
      (bedSource g (U x t) (deriv z x)).h ∧
    deriv (fun τ ↦ (U x τ).q) t + deriv (fun y ↦ (physicalFlux g (U y t)).q) x =
      (bedSource g (U x t) (deriv z x)).q

theorem satisfiesContinuousSWE_def (g : ℝ) (U : ℝ → ℝ → FlowVec) (z : ℝ → ℝ) :
    SatisfiesContinuousSWE g U z =
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun τ ↦ (U x τ).h) t ∧
        DifferentiableAt ℝ (fun τ ↦ (U x τ).q) t ∧
        DifferentiableAt ℝ (fun y ↦ (physicalFlux g (U y t)).h) x ∧
        DifferentiableAt ℝ (fun y ↦ (physicalFlux g (U y t)).q) x ∧
        DifferentiableAt ℝ z x ∧
        deriv (fun τ ↦ (U x τ).h) t + deriv (fun y ↦ (physicalFlux g (U y t)).h) x =
          (bedSource g (U x t) (deriv z x)).h ∧
        deriv (fun τ ↦ (U x τ).q) t + deriv (fun y ↦ (physicalFlux g (U y t)).q) x =
          (bedSource g (U x t) (deriv z x)).q := rfl

/-- Unfolding characterization of `SatisfiesContinuousSWE`. -/
theorem satisfiesContinuousSWE_iff (g : ℝ) (U : ℝ → ℝ → FlowVec) (z : ℝ → ℝ) :
    SatisfiesContinuousSWE g U z ↔
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun τ ↦ (U x τ).h) t ∧
        DifferentiableAt ℝ (fun τ ↦ (U x τ).q) t ∧
        DifferentiableAt ℝ (fun y ↦ (physicalFlux g (U y t)).h) x ∧
        DifferentiableAt ℝ (fun y ↦ (physicalFlux g (U y t)).q) x ∧
        DifferentiableAt ℝ z x ∧
        deriv (fun τ ↦ (U x τ).h) t + deriv (fun y ↦ (physicalFlux g (U y t)).h) x =
          (bedSource g (U x t) (deriv z x)).h ∧
        deriv (fun τ ↦ (U x τ).q) t + deriv (fun y ↦ (physicalFlux g (U y t)).q) x =
          (bedSource g (U x t) (deriv z x)).q := Iff.rfl

/-- Any stationary lake-at-rest profile with uniform free-surface elevation `η₀` over a
differentiable bed profile `z` satisfies the continuous 1D shallow water equations. -/
theorem lakeAtRest_satisfiesContinuousSWE (g η₀ : ℝ) {z : ℝ → ℝ} (hz : Differentiable ℝ z) :
    SatisfiesContinuousSWE g (fun x _ ↦ lakeState η₀ (z x)) z := by
  intro x t
  have hsub : HasDerivAt (fun y ↦ η₀ - z y) (0 - deriv z x) x :=
    (hasDerivAt_const x η₀).sub (hz x).hasDerivAt
  have hflux_q : HasDerivAt (fun y ↦ (physicalFlux g (lakeState η₀ (z y))).q)
      (g * (2 * (η₀ - z x) ^ 1 * (0 - deriv z x)) / 2) x := by
    simpa [physicalFlux_q, lakeState_h, lakeState_q] using ((hsub.pow 2).const_mul g).div_const 2
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    hflux_q.differentiableAt, hz x, by simp, ?_⟩
  rw [deriv_const, hflux_q.deriv]
  simp only [bedSource_q, lakeState_h]; ring

/-! ### Steady-state hydraulics, Froude regimes, and critical hump threshold -/

/-- Dimensionless open-channel Froude number `|q| / sqrt(g h^3)`. -/
noncomputable def froudeNumber (g : ℝ) (U : FlowVec) : ℝ := |U.q| / Real.sqrt (g * U.h ^ 3)

theorem froudeNumber_def (g : ℝ) (U : FlowVec) :
    froudeNumber g U = |U.q| / Real.sqrt (g * U.h ^ 3) := rfl

/-- Specific energy `E(h, q) = h + q^2 / (2 g h^2)` relative to the channel bed. -/
noncomputable def specificEnergy (g h q : ℝ) : ℝ := h + q ^ 2 / (2 * g * h ^ 2)

theorem specificEnergy_def (g h q : ℝ) : specificEnergy g h q = h + q ^ 2 / (2 * g * h ^ 2) := rfl

/-- Critical water depth `h_c = (q^2 / g)^(1 / 3)` at which open-channel flow is critical. -/
noncomputable def criticalDepth (g q : ℝ) : ℝ := (q ^ 2 / g) ^ ((1 : ℝ) / 3)

theorem criticalDepth_def (g q : ℝ) : criticalDepth g q = (q ^ 2 / g) ^ ((1 : ℝ) / 3) := rfl

/-- Critical hump elevation `E(h_d, q) - (3 / 2) h_c` for subcritical downstream depth `h_d` and
discharge `q`. -/
noncomputable def criticalHumpAmplitude (g q h_d : ℝ) : ℝ :=
  specificEnergy g h_d q - (3 / 2) * criticalDepth g q

theorem criticalHumpAmplitude_def (g q h_d : ℝ) :
    criticalHumpAmplitude g q h_d = specificEnergy g h_d q - (3 / 2) * criticalDepth g q := rfl

private lemma cube_lt_cube_iff {a b : ℝ} : a ^ 3 < b ^ 3 ↔ a < b := by
  have hfac : b ^ 3 - a ^ 3 = (b - a) * ((a + b / 2) ^ 2 + (3 / 4) * b ^ 2) := by ring
  constructor
  · intro h
    by_contra hba
    have hle : b ^ 3 - a ^ 3 ≤ 0 := by
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hba)) (by positivity)
    linarith
  · intro h
    have hquad : 0 < (a + b / 2) ^ 2 + (3 / 4) * b ^ 2 := by
      by_cases hb : b = 0
      · subst hb; linarith [sq_pos_of_ne_zero h.ne]
      · linarith [sq_pos_of_ne_zero hb, sq_nonneg (a + b / 2)]
    linarith [mul_pos (sub_pos.mpr h) hquad]

/-- For positive gravity `g > 0` and nonzero discharge `q ≠ 0`, the critical depth is strictly
positive. -/
theorem criticalDepth_pos {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) : 0 < criticalDepth g q :=
  Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero hq) hg) _

/-- Cubing `criticalDepth g q` recovers `q^2 / g` whenever `g > 0`. -/
theorem criticalDepth_cube {g : ℝ} (hg : 0 < g) (q : ℝ) : criticalDepth g q ^ 3 = q ^ 2 / g := by
  rw [criticalDepth_def, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (sq_nonneg q) hg.le)]
  norm_num

/-- At the critical depth `h_c`, a flow with `g > 0` and `q ≠ 0` has unit Froude number. -/
theorem froudeNumber_criticalDepth {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) :
    froudeNumber g ⟨criticalDepth g q, q⟩ = 1 := by
  rw [froudeNumber_def, criticalDepth_cube hg q, mul_div_cancel₀ (q ^ 2) hg.ne',
    Real.sqrt_sq_eq_abs]
  exact div_self (abs_ne_zero.mpr hq)

/-- For `g > 0`, `q ≠ 0`, and `h > 0`, flow is subcritical (`Fr < 1`) if and only if the depth
exceeds the critical depth. -/
theorem froudeNumber_lt_one_iff {g q h : ℝ} (hg : 0 < g) (hq : q ≠ 0) (hh : 0 < h) :
    froudeNumber g ⟨h, q⟩ < 1 ↔ criticalDepth g q < h := by
  have hsqrt_pos : 0 < Real.sqrt (g * h ^ 3) := Real.sqrt_pos.mpr (mul_pos hg (pow_pos hh 3))
  have hq_pos : 0 < |q| := abs_pos.mpr hq
  rw [froudeNumber_def, div_lt_one hsqrt_pos, Real.lt_sqrt hq_pos.le, sq_abs,
    mul_comm g (h ^ 3), ← div_lt_iff₀ hg, ← criticalDepth_cube hg q, cube_lt_cube_iff]

/-- For `g > 0`, `q ≠ 0`, and `h > 0`, flow is supercritical (`1 < Fr`) if and only if the depth
lies strictly below the critical depth. -/
theorem one_lt_froudeNumber_iff {g q h : ℝ} (hg : 0 < g) (hq : q ≠ 0) (hh : 0 < h) :
    1 < froudeNumber g ⟨h, q⟩ ↔ h < criticalDepth g q := by
  have hsqrt_pos : 0 < Real.sqrt (g * h ^ 3) := Real.sqrt_pos.mpr (mul_pos hg (pow_pos hh 3))
  rw [froudeNumber_def, one_lt_div hsqrt_pos, Real.sqrt_lt' (abs_pos.mpr hq), sq_abs,
    mul_comm g (h ^ 3), ← lt_div_iff₀ hg, ← criticalDepth_cube hg q, cube_lt_cube_iff]

/-- Specific energy evaluated at `criticalDepth g q` equals `(3 / 2) * criticalDepth g q`. -/
theorem specificEnergy_criticalDepth {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) :
    specificEnergy g (criticalDepth g q) q = (3 / 2) * criticalDepth g q := by
  have hc_ne : criticalDepth g q ≠ 0 := (criticalDepth_pos hg hq).ne'
  have hg_ne : g ≠ 0 := hg.ne'
  have hq2 : q ^ 2 = g * criticalDepth g q ^ 3 := by
    rw [criticalDepth_cube hg q]; exact (mul_div_cancel₀ _ hg_ne).symm
  rw [specificEnergy_def, hq2]; field_simp; ring

private lemma specificEnergy_sub_eq {g q h₁ h₂ : ℝ} (hg : 0 < g) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    specificEnergy g h₂ q - specificEnergy g h₁ q =
      (h₂ - h₁) * (2 * h₁ ^ 2 * h₂ ^ 2 - criticalDepth g q ^ 3 * (h₁ + h₂)) /
        (2 * h₁ ^ 2 * h₂ ^ 2) := by
  have hg_ne : g ≠ 0 := hg.ne'
  have hh₁_ne : h₁ ≠ 0 := hh₁.ne'
  have hh₂_ne : h₂ ≠ 0 := hh₂.ne'
  have hq2 : q ^ 2 = g * criticalDepth g q ^ 3 := by
    rw [criticalDepth_cube hg q]; exact (mul_div_cancel₀ _ hg_ne).symm
  rw [specificEnergy_def, specificEnergy_def, hq2]; field_simp; ring

/-- Specific energy is strictly decreasing on the supercritical depth interval `(0, h_c]`. -/
theorem strictAntiOn_specificEnergy_supercritical {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) :
    StrictAntiOn (fun h ↦ specificEnergy g h q) (Set.Ioc 0 (criticalDepth g q)) := by
  rintro h₁ ⟨hh₁_pos, _⟩ h₂ ⟨hh₂_pos, hh₂_le⟩ hlt
  have hh₁_lt : h₁ < criticalDepth g q := lt_of_lt_of_le hlt hh₂_le
  have hc_pos : 0 < criticalDepth g q := criticalDepth_pos hg hq
  have ht1 : h₁ * h₂ ^ 2 < criticalDepth g q ^ 3 := calc
    h₁ * h₂ ^ 2 ≤ h₁ * criticalDepth g q ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₂_pos.le hh₂_le 2) hh₁_pos.le
    _ < criticalDepth g q * criticalDepth g q ^ 2 :=
      mul_lt_mul_of_pos_right hh₁_lt (pow_pos hc_pos 2)
    _ = criticalDepth g q ^ 3 := by ring
  have ht2 : h₁ ^ 2 * h₂ < criticalDepth g q ^ 3 := calc
    h₁ ^ 2 * h₂ ≤ h₁ ^ 2 * criticalDepth g q :=
      mul_le_mul_of_nonneg_left hh₂_le (sq_nonneg h₁)
    _ < criticalDepth g q ^ 2 * criticalDepth g q :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hh₁_lt hh₁_pos.le (by decide)) hc_pos
    _ = criticalDepth g q ^ 3 := by ring
  have hnum : 2 * h₁ ^ 2 * h₂ ^ 2 - criticalDepth g q ^ 3 * (h₁ + h₂) < 0 := by
    linarith [mul_lt_mul_of_pos_left ht1 hh₁_pos, mul_lt_mul_of_pos_left ht2 hh₂_pos]
  have hdiff : specificEnergy g h₂ q - specificEnergy g h₁ q < 0 := by
    rw [specificEnergy_sub_eq hg hh₁_pos hh₂_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hnum) (by positivity)
  linarith

/-- Specific energy is strictly increasing on the subcritical depth ray `[h_c, ∞)`. -/
theorem strictMonoOn_specificEnergy_subcritical {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) :
    StrictMonoOn (fun h ↦ specificEnergy g h q) (Set.Ici (criticalDepth g q)) := by
  intro h₁ hh₁_le h₂ _ hlt
  have hc_pos : 0 < criticalDepth g q := criticalDepth_pos hg hq
  have hh₁_pos : 0 < h₁ := lt_of_lt_of_le hc_pos hh₁_le
  have hh₂_lt : criticalDepth g q < h₂ := lt_of_le_of_lt hh₁_le hlt
  have hh₂_pos : 0 < h₂ := lt_trans hc_pos hh₂_lt
  have ht1 : criticalDepth g q ^ 3 < h₁ * h₂ ^ 2 := calc
    criticalDepth g q ^ 3 = criticalDepth g q * criticalDepth g q ^ 2 := by ring
    _ < criticalDepth g q * h₂ ^ 2 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hh₂_lt hc_pos.le (by decide)) hc_pos
    _ ≤ h₁ * h₂ ^ 2 := mul_le_mul_of_nonneg_right hh₁_le (sq_nonneg h₂)
  have ht2 : criticalDepth g q ^ 3 < h₁ ^ 2 * h₂ := calc
    criticalDepth g q ^ 3 = criticalDepth g q ^ 2 * criticalDepth g q := by ring
    _ ≤ h₁ ^ 2 * criticalDepth g q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_pos.le hh₁_le 2) hc_pos.le
    _ < h₁ ^ 2 * h₂ := mul_lt_mul_of_pos_left hh₂_lt (pow_pos hh₁_pos 2)
  have hnum : 0 < 2 * h₁ ^ 2 * h₂ ^ 2 - criticalDepth g q ^ 3 * (h₁ + h₂) := by
    linarith [mul_lt_mul_of_pos_left ht1 hh₁_pos, mul_lt_mul_of_pos_left ht2 hh₂_pos]
  have hdiff : 0 < specificEnergy g h₂ q - specificEnergy g h₁ q := by
    rw [specificEnergy_sub_eq hg hh₁_pos hh₂_pos]
    exact div_pos (mul_pos (sub_pos.mpr hlt) hnum) (by positivity)
  linarith

/-- Every positive non-critical depth has strictly larger specific energy than the minimum value
`(3 / 2) * criticalDepth g q`. -/
theorem specificEnergy_gt_min_of_ne {g q h : ℝ} (hg : 0 < g) (hq : q ≠ 0) (hh : 0 < h)
    (hne : h ≠ criticalDepth g q) :
    (3 / 2) * criticalDepth g q < specificEnergy g h q := by
  rw [← specificEnergy_criticalDepth hg hq]
  have hc_pos : 0 < criticalDepth g q := criticalDepth_pos hg hq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_specificEnergy_supercritical hg hq ⟨hh, hlt.le⟩ ⟨hc_pos, le_rfl⟩ hlt
  · exact strictMonoOn_specificEnergy_subcritical hg hq (Set.mem_Ici.mpr le_rfl) hgt.le hgt

/-- Minimum specific energy bound `(3 / 2) * criticalDepth g q ≤ specificEnergy g h q` for all
positive depths `h > 0`. -/
theorem specificEnergy_ge_min {g q h : ℝ} (hg : 0 < g) (hq : q ≠ 0) (hh : 0 < h) :
    (3 / 2) * criticalDepth g q ≤ specificEnergy g h q := by
  by_cases hne : h = criticalDepth g q
  · rw [hne, specificEnergy_criticalDepth hg hq]
  · exact (specificEnergy_gt_min_of_ne hg hq hh hne).le

/-- Smooth steady-state Bernoulli characterization: a smooth time-independent profile
`U(x, t) = [h(x), q(x)]^T` with `g > 0` and `h(x) > 0` satisfies the continuous shallow water
equations if and only if discharge `q` is spatially conserved and total hydraulic head
`E(h, q) + z` has zero spatial derivative everywhere. -/
theorem steady_satisfiesContinuousSWE_iff {g : ℝ} {h q z : ℝ → ℝ} (hg : 0 < g)
    (hh : Differentiable ℝ h) (hq : Differentiable ℝ q) (hz : Differentiable ℝ z)
    (hh_pos : ∀ x : ℝ, 0 < h x) :
    SatisfiesContinuousSWE g (fun x _ ↦ ⟨h x, q x⟩) z ↔
      (∀ x : ℝ, deriv q x = 0) ∧
      (∀ x : ℝ, deriv (fun y ↦ specificEnergy g (h y) (q x) + z y) x = 0) := by
  have hflux_deriv : ∀ x : ℝ,
      HasDerivAt (fun y ↦ (q y) ^ 2 / h y + g * (h y) ^ 2 / 2)
        (((2 * (q x) ^ 1 * deriv q x) * h x - (q x) ^ 2 * deriv h x) / (h x) ^ 2 +
          g * (2 * (h x) ^ 1 * deriv h x) / 2) x := fun x ↦
    (((hq x).hasDerivAt.pow 2).div (hh x).hasDerivAt (hh_pos x).ne').add
      ((((hh x).hasDerivAt.pow 2).const_mul g).div_const 2)
  have hhead_deriv : ∀ x : ℝ,
      HasDerivAt (fun y ↦ specificEnergy g (h y) (q x) + z y)
        (deriv h x +
          (0 * (2 * g * (h x) ^ 2) - (q x) ^ 2 * (2 * g * (2 * (h x) ^ 1 * deriv h x))) /
            (2 * g * (h x) ^ 2) ^ 2 + deriv z x) x := by
    intro x
    have hden : HasDerivAt (fun y ↦ 2 * g * (h y) ^ 2) (2 * g * (2 * (h x) ^ 1 * deriv h x)) x :=
      ((hh x).hasDerivAt.pow 2).const_mul (2 * g)
    have hden_ne : 2 * g * (h x) ^ 2 ≠ 0 := by have := hh_pos x; positivity
    change HasDerivAt (fun y ↦ (h y + (q x) ^ 2 / (2 * g * (h y) ^ 2)) + z y) _ x
    exact ((hh x).hasDerivAt.add
      ((hasDerivAt_const x ((q x) ^ 2)).div hden hden_ne)).add (hz x).hasDerivAt
  constructor
  · intro hSWE
    refine ⟨fun x ↦ by simpa using (hSWE x 0).2.2.2.2.2.1, fun x ↦ ?_⟩
    have hq0 : deriv q x = 0 := by simpa using (hSWE x 0).2.2.2.2.2.1
    have hmom := (hSWE x 0).2.2.2.2.2.2
    simp only [deriv_const, zero_add, physicalFlux_q, bedSource_q] at hmom
    rw [(hflux_deriv x).deriv, hq0] at hmom
    rw [(hhead_deriv x).deriv]
    have hg_ne : g ≠ 0 := hg.ne'
    have hh_ne : h x ≠ 0 := (hh_pos x).ne'
    have hrel :
        deriv h x +
          (0 * (2 * g * (h x) ^ 2) - (q x) ^ 2 * (2 * g * (2 * (h x) ^ 1 * deriv h x))) /
            (2 * g * (h x) ^ 2) ^ 2 + deriv z x =
        ((((2 * (q x) ^ 1 * 0) * h x - (q x) ^ 2 * deriv h x) / (h x) ^ 2 +
          g * (2 * (h x) ^ 1 * deriv h x) / 2) - (-g * h x * deriv z x)) / (g * h x) := by
      field_simp; ring
    rw [hrel, hmom, sub_self, zero_div]
  · rintro ⟨hq0, hhead⟩ x t
    refine ⟨differentiableAt_const _, differentiableAt_const _, hq x,
      (hflux_deriv x).differentiableAt, hz x, by simp [hq0 x], ?_⟩
    simp only [deriv_const, zero_add, physicalFlux_q, bedSource_q]
    rw [(hflux_deriv x).deriv, hq0 x]
    have hhx0 := hhead x
    rw [(hhead_deriv x).deriv] at hhx0
    have hg_ne : g ≠ 0 := hg.ne'
    have hh_ne : h x ≠ 0 := (hh_pos x).ne'
    have hrel :
        (((2 * (q x) ^ 1 * 0) * h x - (q x) ^ 2 * deriv h x) / (h x) ^ 2 +
          g * (2 * (h x) ^ 1 * deriv h x) / 2) - (-g * h x * deriv z x) =
        (g * h x) * (deriv h x +
          (0 * (2 * g * (h x) ^ 2) - (q x) ^ 2 * (2 * g * (2 * (h x) ^ 1 * deriv h x))) /
            (2 * g * (h x) ^ 2) ^ 2 + deriv z x) := by
      field_simp; ring
    rw [hhx0] at hrel; linarith

/-- For subcritical downstream depth `h_d > h_c`, the critical hump amplitude is strictly
positive. -/
theorem criticalHumpAmplitude_pos {g q h_d : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hhd : criticalDepth g q < h_d) : 0 < criticalHumpAmplitude g q h_d := by
  rw [criticalHumpAmplitude_def]
  exact sub_pos.mpr (specificEnergy_gt_min_of_ne hg hq
    (lt_trans (criticalDepth_pos hg hq) hhd) hhd.ne')

/-- Subcritical solvability below the critical hump amplitude: for every bed elevation
`z₀ < criticalHumpAmplitude g q h_d`, there exists a unique subcritical water depth `h > h_c`
satisfying the Bernoulli balance `E(h, q) + z₀ = E(h_d, q)`. -/
theorem existsUnique_subcritical_depth_of_lt {g q h_d z₀ : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hz₀ : z₀ < criticalHumpAmplitude g q h_d) :
    ∃! h : ℝ, criticalDepth g q < h ∧ specificEnergy g h q + z₀ = specificEnergy g h_d q := by
  set hc := criticalDepth g q
  set target := specificEnergy g h_d q - z₀
  have hc_pos : 0 < hc := criticalDepth_pos hg hq
  have hmin_lt : (3 / 2) * hc < target := by rw [criticalHumpAmplitude_def] at hz₀; linarith
  have hc_lt_target : hc < target := by linarith
  have hE_hc : specificEnergy g hc q < target := by
    rw [specificEnergy_criticalDepth hg hq]; exact hmin_lt
  have hE_upper : target ≤ specificEnergy g target q := by
    rw [specificEnergy_def]
    have : 0 < target := lt_trans hc_pos hc_lt_target
    have : 0 ≤ q ^ 2 / (2 * g * target ^ 2) := by positivity
    linarith
  have hcont : ContinuousOn (fun h ↦ specificEnergy g h q) (Set.Icc hc target) := by
    refine continuousOn_id.add (continuousOn_const.div
      (continuousOn_const.mul (continuousOn_id.pow 2)) fun h hh ↦ ?_)
    have : 0 < h := lt_of_lt_of_le hc_pos hh.1
    positivity
  obtain ⟨h, hh_mem, hh_eq⟩ := intermediate_value_Icc hc_lt_target.le hcont ⟨hE_hc.le, hE_upper⟩
  have hh_gt : hc < h := lt_of_le_of_ne hh_mem.1 fun heq ↦ hE_hc.ne (heq ▸ hh_eq)
  refine ⟨h, ⟨hh_gt, by linarith⟩, fun h' ⟨hh'_gt, hh'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_specificEnergy_subcritical hg hq).injOn hh'_gt.le hh_gt.le (by linarith)

/-- At zero bed elevation (`z₀ = 0`), the unique subcritical depth solving the Bernoulli balance
with downstream subcritical depth `h_d > h_c` is `h_d` itself. -/
theorem subcritical_depth_eq_of_zero_bed {g q h_d h : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hhd : criticalDepth g q < h_d) (hh : criticalDepth g q < h)
    (heq : specificEnergy g h q + 0 = specificEnergy g h_d q) : h = h_d :=
  (strictMonoOn_specificEnergy_subcritical hg hq).injOn hh.le hhd.le (by linarith)

/-- Critical crest control at `z₀ = criticalHumpAmplitude g q h_d`: `criticalDepth g q` is the
unique positive depth solving `E(h, q) + z₀ = E(h_d, q)` and achieves unit Froude number. -/
theorem unique_pos_depth_at_criticalHumpAmplitude {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) (h_d : ℝ) :
    (∃! h : ℝ, 0 < h ∧
      specificEnergy g h q + criticalHumpAmplitude g q h_d = specificEnergy g h_d q) ∧
    (∀ h : ℝ,
      (0 < h ∧ specificEnergy g h q + criticalHumpAmplitude g q h_d = specificEnergy g h_d q) ↔
        h = criticalDepth g q) ∧
    froudeNumber g ⟨criticalDepth g q, q⟩ = 1 := by
  have hiff : ∀ h : ℝ,
      (0 < h ∧ specificEnergy g h q + criticalHumpAmplitude g q h_d = specificEnergy g h_d q) ↔
        h = criticalDepth g q := fun h ↦
    ⟨fun ⟨hh_pos, heq⟩ ↦ by
      by_contra hne
      have hgt := specificEnergy_gt_min_of_ne hg hq hh_pos hne
      rw [criticalHumpAmplitude_def] at heq; linarith,
     fun h_eq ↦ by
      subst h_eq
      refine ⟨criticalDepth_pos hg hq, ?_⟩
      rw [specificEnergy_criticalDepth hg hq, criticalHumpAmplitude_def]; ring⟩
  exact ⟨⟨criticalDepth g q, (hiff _).mpr rfl, fun h hh ↦ (hiff h).mp hh⟩,
    hiff, froudeNumber_criticalDepth hg hq⟩

/-- Above the critical hump amplitude (`z₀ > criticalHumpAmplitude g q h_d`), every positive crest
depth `h₀ > 0` forces total specific head strictly exceeding the unperturbed downstream head
`E(h_d, q)`. -/
theorem specificHead_gt_of_gt_criticalHumpAmplitude {g q h_d z₀ h₀ : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hz₀ : criticalHumpAmplitude g q h_d < z₀) (hh₀ : 0 < h₀) :
    specificEnergy g h_d q < specificEnergy g h₀ q + z₀ := by
  have hmin := specificEnergy_ge_min hg hq hh₀
  rw [criticalHumpAmplitude_def] at hz₀; linarith

/-- Choking above the critical hump amplitude: for `z₀ > criticalHumpAmplitude g q h_d`, no
positive water depth can satisfy the unchoked Bernoulli equation `E(h, q) + z₀ = E(h_d, q)`. -/
theorem not_exists_pos_depth_of_gt_criticalHumpAmplitude {g q h_d z₀ : ℝ} (hg : 0 < g)
    (hq : q ≠ 0) (hz₀ : criticalHumpAmplitude g q h_d < z₀) :
    ¬ ∃ h : ℝ, 0 < h ∧ specificEnergy g h q + z₀ = specificEnergy g h_d q :=
  fun ⟨_, hh, heq⟩ ↦ (specificHead_gt_of_gt_criticalHumpAmplitude hg hq hz₀ hh).ne' heq

/-! ### Consistent numerical fluxes and concrete Roe approximate Riemann solver -/

/-- Consistency of a numerical flux `Ftilde` with `physicalFlux g` on wet states (`h > 0`). -/
def IsConsistentFlux (g : ℝ) (Ftilde : FlowVec → FlowVec → FlowVec) : Prop :=
  ∀ U : FlowVec, 0 < U.h → Ftilde U U = physicalFlux g U

theorem isConsistentFlux_def (g : ℝ) (Ftilde : FlowVec → FlowVec → FlowVec) :
    IsConsistentFlux g Ftilde = ∀ U : FlowVec, 0 < U.h → Ftilde U U = physicalFlux g U := rfl

/-- Consistency of a numerical flux `Ftilde` on arbitrary zero-discharge states `[h, 0]^T`. -/
def IsRestConsistentFlux (g : ℝ) (Ftilde : FlowVec → FlowVec → FlowVec) : Prop :=
  ∀ h : ℝ, Ftilde ⟨h, 0⟩ ⟨h, 0⟩ = ⟨0, g * h ^ 2 / 2⟩

theorem isRestConsistentFlux_def (g : ℝ) (Ftilde : FlowVec → FlowVec → FlowVec) :
    IsRestConsistentFlux g Ftilde = ∀ h : ℝ, Ftilde ⟨h, 0⟩ ⟨h, 0⟩ = ⟨0, g * h ^ 2 / 2⟩ := rfl

/-- Consistency of a numerical flux `Ftilde` on positive-depth zero-discharge states `[h, 0]^T`
with `h > 0`. -/
def IsPosRestConsistentFlux (g : ℝ) (Ftilde : FlowVec → FlowVec → FlowVec) : Prop :=
  ∀ h : ℝ, 0 < h → Ftilde ⟨h, 0⟩ ⟨h, 0⟩ = ⟨0, g * h ^ 2 / 2⟩

theorem isPosRestConsistentFlux_def (g : ℝ) (Ftilde : FlowVec → FlowVec → FlowVec) :
    IsPosRestConsistentFlux g Ftilde =
      ∀ h : ℝ, 0 < h → Ftilde ⟨h, 0⟩ ⟨h, 0⟩ = ⟨0, g * h ^ 2 / 2⟩ := rfl

/-- Full rest consistency implies positive-depth rest consistency. -/
theorem IsRestConsistentFlux.isPosRestConsistentFlux {g : ℝ}
    {Ftilde : FlowVec → FlowVec → FlowVec} (hF : IsRestConsistentFlux g Ftilde) :
    IsPosRestConsistentFlux g Ftilde := fun h _ ↦ hF h

/-- Wet-state consistency with `physicalFlux g` implies positive-depth rest consistency. -/
theorem IsConsistentFlux.isPosRestConsistentFlux {g : ℝ}
    {Ftilde : FlowVec → FlowVec → FlowVec} (hF : IsConsistentFlux g Ftilde) :
    IsPosRestConsistentFlux g Ftilde :=
  fun h hh ↦ by rw [hF ⟨h, 0⟩ hh, physicalFlux_zero_q]

/-- Roe-averaged velocity `(sqrt(h_L) v_L + sqrt(h_R) v_R) / (sqrt(h_L) + sqrt(h_R))`. -/
noncomputable def roeVelocity (UL UR : FlowVec) : ℝ :=
  (Real.sqrt UL.h * depthVelocity UL + Real.sqrt UR.h * depthVelocity UR) /
    (Real.sqrt UL.h + Real.sqrt UR.h)

theorem roeVelocity_def (UL UR : FlowVec) :
    roeVelocity UL UR =
      (Real.sqrt UL.h * depthVelocity UL + Real.sqrt UR.h * depthVelocity UR) /
        (Real.sqrt UL.h + Real.sqrt UR.h) := rfl

/-- Roe-averaged shallow water wave celerity `sqrt(g * (h_L + h_R) / 2)`. -/
noncomputable def roeSoundSpeed (g : ℝ) (UL UR : FlowVec) : ℝ :=
  Real.sqrt (g * ((UL.h + UR.h) / 2))

theorem roeSoundSpeed_def (g : ℝ) (UL UR : FlowVec) :
    roeSoundSpeed g UL UR = Real.sqrt (g * ((UL.h + UR.h) / 2)) := rfl

/-- Concrete Roe approximate Riemann numerical flux for the 1D shallow water equations. -/
noncomputable def roeFlux (g : ℝ) (UL UR : FlowVec) : FlowVec :=
  let vHat := roeVelocity UL UR
  let cHat := roeSoundSpeed g UL UR
  let lam1 := vHat - cHat
  let lam2 := vHat + cHat
  let alpha1 := ((vHat + cHat) * (UR.h - UL.h) - (UR.q - UL.q)) / (2 * cHat)
  let alpha2 := ((UR.q - UL.q) - (vHat - cHat) * (UR.h - UL.h)) / (2 * cHat)
  let e1 : FlowVec := ⟨1, vHat - cHat⟩
  let e2 : FlowVec := ⟨1, vHat + cHat⟩
  (1 / 2 : ℝ) • (physicalFlux g UL + physicalFlux g UR) -
    (1 / 2 : ℝ) • ((|lam1| * alpha1) • e1 + (|lam2| * alpha2) • e2)

theorem roeFlux_def (g : ℝ) (UL UR : FlowVec) :
    roeFlux g UL UR =
      let vHat := roeVelocity UL UR
      let cHat := roeSoundSpeed g UL UR
      let lam1 := vHat - cHat
      let lam2 := vHat + cHat
      let alpha1 := ((vHat + cHat) * (UR.h - UL.h) - (UR.q - UL.q)) / (2 * cHat)
      let alpha2 := ((UR.q - UL.q) - (vHat - cHat) * (UR.h - UL.h)) / (2 * cHat)
      let e1 : FlowVec := ⟨1, vHat - cHat⟩
      let e2 : FlowVec := ⟨1, vHat + cHat⟩
      (1 / 2 : ℝ) • (physicalFlux g UL + physicalFlux g UR) -
        (1 / 2 : ℝ) • ((|lam1| * alpha1) • e1 + (|lam2| * alpha2) • e2) := rfl

/-- On identical left and right states, `roeFlux` reduces unconditionally to `physicalFlux`. -/
@[simp]
theorem roeFlux_self (g : ℝ) (U : FlowVec) : roeFlux g U U = physicalFlux g U := by
  ext <;> simp [roeFlux_def] <;> ring

/-- The Roe approximate Riemann solver is consistent with `physicalFlux g` on all wet states. -/
theorem isConsistentFlux_roeFlux (g : ℝ) : IsConsistentFlux g (roeFlux g) :=
  fun U _ ↦ roeFlux_self g U

/-- The Roe approximate Riemann solver satisfies rest consistency for all depths. -/
theorem isRestConsistentFlux_roeFlux (g : ℝ) : IsRestConsistentFlux g (roeFlux g) :=
  fun h ↦ by rw [roeFlux_self, physicalFlux_zero_q]

/-- Closed-form evaluation of `roeFlux` between two positive-depth zero-discharge states, showing
mass dissipation proportional to `h_R - h_L` and exact arithmetic averaging of hydrostatic momentum
fluxes. -/
theorem roeFlux_zero_discharge {g hL hR : ℝ} (hg : 0 < g) (hhL : 0 < hL) (hhR : 0 < hR) :
    roeFlux g ⟨hL, 0⟩ ⟨hR, 0⟩ =
      ⟨-(1 / 2) * Real.sqrt (g * ((hL + hR) / 2)) * (hR - hL),
        g * (hL ^ 2 + hR ^ 2) / 4⟩ := by
  have havg : 0 < (hL + hR) / 2 := by linarith
  have hc_pos : 0 < Real.sqrt (g * ((hL + hR) / 2)) := Real.sqrt_pos.mpr (mul_pos hg havg)
  have hc_ne : Real.sqrt (g * ((hL + hR) / 2)) ≠ 0 := hc_pos.ne'
  have hv0 : roeVelocity ⟨hL, 0⟩ ⟨hR, 0⟩ = 0 := by simp [roeVelocity_def]
  ext
  · simp only [roeFlux_def, hv0, roeSoundSpeed_def, zero_sub, zero_add, abs_neg,
      abs_of_pos hc_pos, physicalFlux_h, FlowVec.sub_h, FlowVec.smul_h, FlowVec.add_h]
    field_simp; ring
  · simp only [roeFlux_def, hv0, roeSoundSpeed_def, zero_sub, zero_add, abs_neg,
      abs_of_pos hc_pos, physicalFlux_q, FlowVec.sub_q, FlowVec.smul_q, FlowVec.add_q]
    field_simp; ring

/-! ### Surface gradient method and deterministic well-balanced finite volume scheme -/

/-- Averaged interface bed elevation `z^*_{i+1/2} = (z_L + z_R) / 2` in the surface gradient
method. -/
noncomputable def interfaceBed (zL zR : ℝ) : ℝ := (zL + zR) / 2

theorem interfaceBed_def (zL zR : ℝ) : interfaceBed zL zR = (zL + zR) / 2 := rfl
@[simp] theorem interfaceBed_self (z : ℝ) : interfaceBed z z = z := by rw [interfaceBed_def]; ring

/-- Free-surface elevation `η = h + z` associated with flow state `U` over bed elevation `z`. -/
def freeSurface (U : FlowVec) (z : ℝ) : ℝ := U.h + z

theorem freeSurface_def (U : FlowVec) (z : ℝ) : freeSurface U z = U.h + z := rfl
@[simp] theorem freeSurface_lakeState (η₀ z : ℝ) : freeSurface (lakeState η₀ z) z = η₀ := by
  simp [freeSurface_def]

/-- Reconstructed interface water depth `h^* = η - z^* = (h + z) - z^*` in the surface gradient
method. -/
def reconstructDepth (U : FlowVec) (z zStar : ℝ) : ℝ := freeSurface U z - zStar

theorem reconstructDepth_def (U : FlowVec) (z zStar : ℝ) :
    reconstructDepth U z zStar = freeSurface U z - zStar := rfl
@[simp] theorem reconstructDepth_lakeState (η₀ z zStar : ℝ) :
    reconstructDepth (lakeState η₀ z) z zStar = η₀ - zStar := by simp [reconstructDepth_def]

/-- Reconstructed Riemann state `[h^*, h^* v]^T` from cell state `U`, cell bed `z`, and interface
bed `z^*`. -/
noncomputable def reconstructState (U : FlowVec) (z zStar : ℝ) : FlowVec :=
  ⟨reconstructDepth U z zStar, reconstructDepth U z zStar * depthVelocity U⟩

theorem reconstructState_def (U : FlowVec) (z zStar : ℝ) :
    reconstructState U z zStar =
      ⟨reconstructDepth U z zStar, reconstructDepth U z zStar * depthVelocity U⟩ := rfl
@[simp] theorem reconstructState_h (U : FlowVec) (z zStar : ℝ) :
    (reconstructState U z zStar).h = reconstructDepth U z zStar := rfl
@[simp] theorem reconstructState_q (U : FlowVec) (z zStar : ℝ) :
    (reconstructState U z zStar).q = reconstructDepth U z zStar * depthVelocity U := rfl
@[simp] theorem reconstructState_lakeState (η₀ z zStar : ℝ) :
    reconstructState (lakeState η₀ z) z zStar = ⟨η₀ - zStar, 0⟩ := by ext <;> simp

/-- Left-side surface gradient Riemann state `U^{-, *}_{i+1/2}` reconstructed from `(U_L, z_L)` at
`z^* = interfaceBed z_L z_R`. -/
noncomputable def reconstructLeft (UL : FlowVec) (zL zR : ℝ) : FlowVec :=
  reconstructState UL zL (interfaceBed zL zR)

theorem reconstructLeft_def (UL : FlowVec) (zL zR : ℝ) :
    reconstructLeft UL zL zR = reconstructState UL zL (interfaceBed zL zR) := rfl
@[simp] theorem reconstructLeft_h (UL : FlowVec) (zL zR : ℝ) :
    (reconstructLeft UL zL zR).h = reconstructDepth UL zL (interfaceBed zL zR) := rfl
@[simp] theorem reconstructLeft_q (UL : FlowVec) (zL zR : ℝ) :
    (reconstructLeft UL zL zR).q =
      reconstructDepth UL zL (interfaceBed zL zR) * depthVelocity UL := rfl
@[simp] theorem reconstructLeft_lakeState (η₀ zL zR : ℝ) :
    reconstructLeft (lakeState η₀ zL) zL zR = ⟨η₀ - interfaceBed zL zR, 0⟩ := by
  simp [reconstructLeft_def]

/-- Right-side surface gradient Riemann state `U^{+, *}_{i+1/2}` reconstructed from `(U_R, z_R)`
at `z^* = interfaceBed z_L z_R`. -/
noncomputable def reconstructRight (UR : FlowVec) (zL zR : ℝ) : FlowVec :=
  reconstructState UR zR (interfaceBed zL zR)

theorem reconstructRight_def (UR : FlowVec) (zL zR : ℝ) :
    reconstructRight UR zL zR = reconstructState UR zR (interfaceBed zL zR) := rfl
@[simp] theorem reconstructRight_h (UR : FlowVec) (zL zR : ℝ) :
    (reconstructRight UR zL zR).h = reconstructDepth UR zR (interfaceBed zL zR) := rfl
@[simp] theorem reconstructRight_q (UR : FlowVec) (zL zR : ℝ) :
    (reconstructRight UR zL zR).q =
      reconstructDepth UR zR (interfaceBed zL zR) * depthVelocity UR := rfl
@[simp] theorem reconstructRight_lakeState (η₀ zL zR : ℝ) :
    reconstructRight (lakeState η₀ zR) zL zR = ⟨η₀ - interfaceBed zL zR, 0⟩ := by
  simp [reconstructRight_def]

/-- Well-balanced centered bed-slope source discretization in cell `i` constructed from the
reconstructed depths at interfaces `i - 1/2` and `i + 1/2`. -/
noncomputable def sgmSource (g dx : ℝ) (U_i : FlowVec) (z_im1 z_i z_ip1 : ℝ) : FlowVec :=
  ⟨0, -g * (((reconstructRight U_i z_im1 z_i).h + (reconstructLeft U_i z_i z_ip1).h) / 2) *
    ((interfaceBed z_i z_ip1 - interfaceBed z_im1 z_i) / dx)⟩

theorem sgmSource_def (g dx : ℝ) (U_i : FlowVec) (z_im1 z_i z_ip1 : ℝ) :
    sgmSource g dx U_i z_im1 z_i z_ip1 =
      ⟨0, -g * (((reconstructRight U_i z_im1 z_i).h + (reconstructLeft U_i z_i z_ip1).h) / 2) *
        ((interfaceBed z_i z_ip1 - interfaceBed z_im1 z_i) / dx)⟩ := rfl
@[simp] theorem sgmSource_h (g dx : ℝ) (U_i : FlowVec) (z_im1 z_i z_ip1 : ℝ) :
    (sgmSource g dx U_i z_im1 z_i z_ip1).h = 0 := rfl
@[simp] theorem sgmSource_q (g dx : ℝ) (U_i : FlowVec) (z_im1 z_i z_ip1 : ℝ) :
    (sgmSource g dx U_i z_im1 z_i z_ip1).q =
      -g * (((reconstructRight U_i z_im1 z_i).h + (reconstructLeft U_i z_i z_ip1).h) / 2) *
        ((interfaceBed z_i z_ip1 - interfaceBed z_im1 z_i) / dx) := rfl

/-- Explicit forward-Euler Godunov finite volume update in cell `i` using the surface gradient
method interface reconstructions and centered bed-slope source term. -/
noncomputable def detStep (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ)
    (U : ℤ → FlowVec) (z : ℤ → ℝ) (i : ℤ) : FlowVec :=
  U i - dt • ((dx⁻¹) •
    (Ftilde (reconstructLeft (U i) (z i) (z (i + 1)))
        (reconstructRight (U (i + 1)) (z i) (z (i + 1))) -
      Ftilde (reconstructLeft (U (i - 1)) (z (i - 1)) (z i))
        (reconstructRight (U i) (z (i - 1)) (z i))) -
    sgmSource g dx (U i) (z (i - 1)) (z i) (z (i + 1)))

theorem detStep_def (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ)
    (U : ℤ → FlowVec) (z : ℤ → ℝ) (i : ℤ) :
    detStep Ftilde g dt dx U z i =
      U i - dt • ((dx⁻¹) •
        (Ftilde (reconstructLeft (U i) (z i) (z (i + 1)))
            (reconstructRight (U (i + 1)) (z i) (z (i + 1))) -
          Ftilde (reconstructLeft (U (i - 1)) (z (i - 1)) (z i))
            (reconstructRight (U i) (z (i - 1)) (z i))) -
        sgmSource g dx (U i) (z (i - 1)) (z i) (z (i + 1))) := rfl

private lemma detStep_lakeAtRest_aux {Ftilde : FlowVec → FlowVec → FlowVec} {g dt dx η₀ : ℝ}
    {U : ℤ → FlowVec} {z : ℤ → ℝ} {i : ℤ} (hdx : dx ≠ 0)
    (hF_left : Ftilde ⟨η₀ - interfaceBed (z (i - 1)) (z i), 0⟩
      ⟨η₀ - interfaceBed (z (i - 1)) (z i), 0⟩ =
      ⟨0, g * (η₀ - interfaceBed (z (i - 1)) (z i)) ^ 2 / 2⟩)
    (hF_right : Ftilde ⟨η₀ - interfaceBed (z i) (z (i + 1)), 0⟩
      ⟨η₀ - interfaceBed (z i) (z (i + 1)), 0⟩ =
      ⟨0, g * (η₀ - interfaceBed (z i) (z (i + 1))) ^ 2 / 2⟩)
    (hU_im1 : U (i - 1) = lakeState η₀ (z (i - 1)))
    (hU_i : U i = lakeState η₀ (z i))
    (hU_ip1 : U (i + 1) = lakeState η₀ (z (i + 1))) :
    detStep Ftilde g dt dx U z i = U i := by
  rw [detStep_def, hU_im1, hU_i, hU_ip1]
  simp only [reconstructLeft_lakeState, reconstructRight_lakeState, hF_right, hF_left]
  ext
  · simp
  · simp only [sgmSource_q, reconstructRight_lakeState, reconstructLeft_lakeState, lakeState_q,
      FlowVec.sub_q, FlowVec.smul_q]
    field_simp; ring

/-- Deterministic well-balanced theorem under positive reconstructed interface depths: any
numerical flux satisfying `IsPosRestConsistentFlux` preserves a local three-cell lake-at-rest
stencil `{i - 1, i, i + 1}` identically in cell `i` for arbitrary bed elevations. -/
theorem detStep_lakeAtRest_of_pos {Ftilde : FlowVec → FlowVec → FlowVec} {g dt dx η₀ : ℝ}
    {U : ℤ → FlowVec} {z : ℤ → ℝ} {i : ℤ} (hF : IsPosRestConsistentFlux g Ftilde)
    (hdx : dx ≠ 0) (hpos_left : interfaceBed (z (i - 1)) (z i) < η₀)
    (hpos_right : interfaceBed (z i) (z (i + 1)) < η₀)
    (hU_im1 : U (i - 1) = lakeState η₀ (z (i - 1)))
    (hU_i : U i = lakeState η₀ (z i))
    (hU_ip1 : U (i + 1) = lakeState η₀ (z (i + 1))) :
    detStep Ftilde g dt dx U z i = U i :=
  detStep_lakeAtRest_aux hdx (hF _ (sub_pos.mpr hpos_left)) (hF _ (sub_pos.mpr hpos_right))
    hU_im1 hU_i hU_ip1

/-- Deterministic well-balanced theorem under unconditional rest consistency: any numerical flux
satisfying `IsRestConsistentFlux` preserves a local three-cell lake-at-rest stencil identically
in cell `i` for arbitrary bed elevations and timestep `dt`. -/
theorem detStep_lakeAtRest {Ftilde : FlowVec → FlowVec → FlowVec} {g dt dx η₀ : ℝ}
    {U : ℤ → FlowVec} {z : ℤ → ℝ} {i : ℤ} (hF : IsRestConsistentFlux g Ftilde) (hdx : dx ≠ 0)
    (hU_im1 : U (i - 1) = lakeState η₀ (z (i - 1)))
    (hU_i : U i = lakeState η₀ (z i))
    (hU_ip1 : U (i + 1) = lakeState η₀ (z (i + 1))) :
    detStep Ftilde g dt dx U z i = U i :=
  detStep_lakeAtRest_aux hdx (hF _) (hF _) hU_im1 hU_i hU_ip1

/-- Concrete deterministic well-balanced theorem for the Roe approximate Riemann solver:
`detStep (roeFlux g)` preserves any local three-cell lake-at-rest stencil identically. -/
theorem detStep_roeFlux_lakeAtRest {g dt dx η₀ : ℝ} {U : ℤ → FlowVec} {z : ℤ → ℝ} {i : ℤ}
    (hdx : dx ≠ 0)
    (hU_im1 : U (i - 1) = lakeState η₀ (z (i - 1)))
    (hU_i : U i = lakeState η₀ (z i))
    (hU_ip1 : U (i + 1) = lakeState η₀ (z (i + 1))) :
    detStep (roeFlux g) g dt dx U z i = U i :=
  detStep_lakeAtRest (isRestConsistentFlux_roeFlux g) hdx hU_im1 hU_i hU_ip1

/-- Multi-step deterministic well-balanced theorem: iterating `detStep` any number of timesteps
`n : ℕ` leaves a global lake-at-rest profile stationary across all grid cells. -/
theorem detStep_iterate_lakeAtRest {Ftilde : FlowVec → FlowVec → FlowVec} {g dt dx η₀ : ℝ}
    {U : ℤ → FlowVec} {z : ℤ → ℝ} (hF : IsRestConsistentFlux g Ftilde) (hdx : dx ≠ 0)
    (hU : ∀ j : ℤ, U j = lakeState η₀ (z j)) (n : ℕ) :
    (fun V ↦ detStep Ftilde g dt dx V z)^[n] U = U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    exact detStep_lakeAtRest hF hdx (hU (i - 1)) (hU i) (hU (i + 1))

/-- Multi-step deterministic well-balanced theorem for wet interfaces (`IsPosRestConsistentFlux`):
iterating `detStep` any number of timesteps `n : ℕ` preserves a global wet lake-at-rest profile. -/
theorem detStep_iterate_lakeAtRest_of_pos {Ftilde : FlowVec → FlowVec → FlowVec} {g dt dx η₀ : ℝ}
    {U : ℤ → FlowVec} {z : ℤ → ℝ} (hF : IsPosRestConsistentFlux g Ftilde) (hdx : dx ≠ 0)
    (hpos : ∀ j : ℤ, interfaceBed (z j) (z (j + 1)) < η₀)
    (hU : ∀ j : ℤ, U j = lakeState η₀ (z j)) (n : ℕ) :
    (fun V ↦ detStep Ftilde g dt dx V z)^[n] U = U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    have hpos_left : interfaceBed (z (i - 1)) (z i) < η₀ := by
      simpa [sub_add_cancel] using hpos (i - 1)
    exact detStep_lakeAtRest_of_pos hF hdx hpos_left (hpos i)
      (hU (i - 1)) (hU i) (hU (i + 1))

end Papers.arxiv_1907_06421

end
