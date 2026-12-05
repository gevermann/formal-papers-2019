module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
public import Papers.arxiv_1911_12795.SemidiscreteStability

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fully Discrete Backward Euler DGFEM Stability and Section 4.1 Notes

This module formalizes the backward Euler fully discrete discontinuous Galerkin finite element
method (Eq. (4.1)) and its *a priori* stability theory (Theorem 4.1) for the 1D Rosenau
equation on `(a, b)` under standard Lean axioms (`arXiv:1911.12795v1`, Section 4.1, lines 728–822):

1. **Backward Euler difference and discrete scheme**: `backwardDiff`, the corrected nonlinear
   flux-derivative formulation `IsBackwardEulerSol`, and the literal printed formulation
   `IsBackwardEulerLiteralSol`, together with zero and constant zero-flux trajectories.
2. **Counterexamples for Section 4.1 literal statements**:
   - `theorem4_1_literal_eqn3_1_counterexample`: the literal printed equation Eq. (4.1)
     (`main.tex`, line 747) omits the spatial derivative `_x` on `f(U^{n+1})`; taking `f ≡ 1`
     (`f' ≡ 0`) and `U^0 = 0` yields a strictly nonzero linear-in-`n` solution `U^n ≠ 0`
     (`n ≥ 1`), violating any `‖U^n‖ + ‖U^n‖_ℰ ≤ C ‖U^0‖` bound.
   - `theorem4_1_missing_energy_norm_counterexample`: the stated bound
     `‖U^n‖ + ‖U^n‖_ℰ ≤ C ‖U_0‖` (`main.tex`, line 779) omits `‖U_0‖_ℰ` on the right-hand side;
     testing the constant function `U^n ≡ 1` on uniform meshes `h = (b - a) / N` (`f' = 0`,
     `γ = 1`) keeps `‖U_0‖ = √(b - a)` fixed while `‖U_0‖_ℰ → ∞` as `N → ∞`.
3. **Energy step estimate and repaired Theorem 4.1**:
   - `backwardEuler_step_energy_le`: single-step energy bound via discrete polarization
     (`sub_mul_self_eq_half`), `rosenauBilinear_symm`, coercivity, and broken Poincaré.
   - `backwardEuler_zero_flux_unconditional_bound`: unconditional stability
     `‖U^n‖² + B(U^n, U^n) ≤ ‖U^0‖² + B(U^0, U^0)` for `f' = 0` and all `Δt > 0`.
   - `backwardEuler_apriori_bound`: mesh-independent *a priori* bound
     `‖U^n‖ + ‖U^n‖_ℰ ≤ C ‖U^0‖_ℰ` for bounded `|f'| ≤ M_f` under the step-size restriction
     `K_step * Δt ≤ 1 / 2` (`0 < Δt`, `(M : ℝ) * Δt ≤ T`), proved via
     `implicit_discrete_gronwall_exp`.

## Main declarations

* `backwardDiff`, `backwardDiff_apply`, `IsBackwardEulerSol`, `isBackwardEulerSol_iff`,
  `IsBackwardEulerLiteralSol`, `isBackwardEulerLiteralSol_iff`, `isBackwardEulerSol_zero`,
  `isBackwardEulerSol_const_zero_flux`
* `theorem4_1_literal_eqn3_1_counterexample`, `theorem4_1_missing_energy_norm_counterexample`
* `backwardEuler_step_energy_le`, `backwardEuler_zero_flux_unconditional_bound`,
  `backwardEuler_apriori_bound`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`, lines 728–822):
  - Lines 736–751 (Eq. (4.1)): `backwardDiff`, `IsBackwardEulerSol`,
    `IsBackwardEulerLiteralSol`.
  - Lines 775–821 (Eq. (4.3)–Eq. (4.4), Theorem 4.1):
    `backwardEuler_step_energy_le`, `backwardEuler_zero_flux_unconditional_bound`,
    `backwardEuler_apriori_bound`.

## Formalization notes

* Eq. (4.1) (`main.tex`, line 747): prints `(f(U^{n+1}), χ)` instead of
  `(f(U^{n+1})_x, χ)` (used in Eq. (4.3), line 790); refuted by
  `theorem4_1_literal_eqn3_1_counterexample`.
* Theorem 4.1 (`main.tex`, lines 775–780): prints `‖U^n‖ + ‖U^n‖_ℰ ≤ C (‖U_0‖)` omitting the
  initial DG-energy term `‖U_0‖_ℰ` used in Eq. (4.4)–line 816 via `B(U^0, U^0)`;
  refuted by `theorem4_1_missing_energy_norm_counterexample` and repaired in
  `backwardEuler_apriori_bound` (with `0 < Δt` matching `0 = t_0 < t_1 < ... < t_M = T`,
  avoiding the degenerate `0⁻¹ = 0` division in `backwardDiff`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped Topology

/-! ### 1. Backward Euler Difference and Discrete Formulations (Eq. (4.1)) -/

/-- Backward Euler time difference quotient `∂_t U^n = (U^n - U^{n-1}) / Δt`. -/
def backwardDiff (Δt : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ℕ → E) (n : ℕ) : E :=
  Δt⁻¹ • (U n - U (n - 1))

/-- Definitional formula for `backwardDiff`. -/
theorem backwardDiff_def (Δt : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E] :
    backwardDiff Δt (E := E) = fun U n ↦ Δt⁻¹ • (U n - U (n - 1)) := by
  funext U n; rw [backwardDiff]

/-- Pointwise evaluation of `backwardDiff`. -/
@[simp] theorem backwardDiff_apply (Δt : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ℕ → E) (n : ℕ) :
    backwardDiff Δt U n = Δt⁻¹ • (U n - U (n - 1)) := by
  rw [backwardDiff]

/-- Corrected backward Euler fully discrete DGFEM scheme (Eq. (4.1) with
Eq. (4.3) flux derivative `f'(U^{n+1}) U^{n+1}_x`): for every `n < M` and
`χ ∈ BrokenHsPolySpace hx s k`,
`(∂_t U^{n+1}, χ)_{L²(a,b)} + B(∂_t U^{n+1}, χ) = brokenNonlinDerivPair hx f' (U (n + 1)) χ`. -/
def IsBackwardEulerSol {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (f' : ℝ → ℝ) (Δt : ℝ) (M : ℕ) (U : ℕ → BrokenHsPolySpace hx s k) : Prop :=
  ∀ n < M, ∀ χ : BrokenHsPolySpace hx s k,
    (∫ y in Ioo a b, (backwardDiff Δt U (n + 1)).1.1 y * χ.1.1 y) +
      rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt U (n + 1)).1 χ.1 =
    brokenNonlinDerivPair hx f' (U (n + 1)).1 χ.1

/-- Equivalence characterization of `IsBackwardEulerSol`. -/
@[simp] theorem isBackwardEulerSol_iff {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (f' : ℝ → ℝ) (Δt : ℝ) (M : ℕ) (U : ℕ → BrokenHsPolySpace hx s k) :
    IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U ↔
      ∀ n < M, ∀ χ : BrokenHsPolySpace hx s k,
        (∫ y in Ioo a b, (backwardDiff Δt U (n + 1)).1.1 y * χ.1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt U (n + 1)).1 χ.1 =
        brokenNonlinDerivPair hx f' (U (n + 1)).1 χ.1 := by
  rw [IsBackwardEulerSol]

/-- Literal printed form of Eq. (4.1) (`main.tex`, line 747), pairing `f(U^{n+1})`
without spatial differentiation against `χ`. -/
def IsBackwardEulerLiteralSol {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (f : ℝ → ℝ) (Δt : ℝ) (M : ℕ) (U : ℕ → BrokenHsPolySpace hx s k) : Prop :=
  ∀ n < M, ∀ χ : BrokenHsPolySpace hx s k,
    (∫ y in Ioo a b, (backwardDiff Δt U (n + 1)).1.1 y * χ.1.1 y) +
      rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt U (n + 1)).1 χ.1 =
    ∫ y in Ioo a b, f ((U (n + 1)).1.1 y) * χ.1.1 y

/-- Equivalence characterization of `IsBackwardEulerLiteralSol`. -/
@[simp] theorem isBackwardEulerLiteralSol_iff {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (f : ℝ → ℝ) (Δt : ℝ) (M : ℕ) (U : ℕ → BrokenHsPolySpace hx s k) :
    IsBackwardEulerLiteralSol hx β σ₀ σ₁ f Δt M U ↔
      ∀ n < M, ∀ χ : BrokenHsPolySpace hx s k,
        (∫ y in Ioo a b, (backwardDiff Δt U (n + 1)).1.1 y * χ.1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt U (n + 1)).1 χ.1 =
        ∫ y in Ioo a b, f ((U (n + 1)).1.1 y) * χ.1.1 y := by
  rw [IsBackwardEulerLiteralSol]

private lemma setIntegral_zero_lp_mul_right {a b : ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ y in Ioo a b, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) y * g y = 0 := by
  have hae : (fun y ↦ (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) y * g y) =ᵐ[
      volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  exact (integral_congr_ae hae).trans (MeasureTheory.integral_zero _ _)

/-- The identically zero sequence solves `IsBackwardEulerSol` for any `f'`, `Δt`, and `M`. -/
theorem isBackwardEulerSol_zero {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ s : ℝ) (k : ℕ)
    (f' : ℝ → ℝ) (Δt : ℝ) (M : ℕ) :
    IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M (0 : ℕ → BrokenHsPolySpace hx s k) := by
  rw [isBackwardEulerSol_iff]
  refine fun n _ χ ↦ ?_
  simp only [Pi.zero_apply, backwardDiff_apply, sub_zero, smul_zero, ZeroMemClass.coe_zero,
    map_zero, LinearMap.zero_apply, add_zero, brokenNonlinDerivPair_zero_left]
  exact setIntegral_zero_lp_mul_right χ.1.1

/-- Every constant sequence `fun _ ↦ u₀` solves `IsBackwardEulerSol` when `f' = 0`. -/
theorem isBackwardEulerSol_const_zero_flux {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (Δt : ℝ) (M : ℕ) (u₀ : BrokenHsPolySpace hx s k) :
    IsBackwardEulerSol hx β σ₀ σ₁ 0 Δt M (fun _ ↦ u₀) := by
  rw [isBackwardEulerSol_iff]
  refine fun n _ χ ↦ ?_
  simp only [backwardDiff_apply, sub_self, smul_zero, ZeroMemClass.coe_zero, map_zero,
    LinearMap.zero_apply, add_zero, brokenNonlinDerivPair_zero_flux]
  exact setIntegral_zero_lp_mul_right χ.1.1

/-! ### 2. Counterexamples for Section 4.1 Literal Statements -/

private noncomputable def constOneBrokenPoly {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    BrokenHsPolySpace hx s k :=
  brokenPolyOfTuple hx s k fun _ ↦
    ⟨Polynomial.C 1, Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k)))⟩

private lemma constOneBrokenPoly_ae_eq {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    ((constOneBrokenPoly hx s k).1.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) := by
  have hcell : ∀ i : Fin N,
      ((constOneBrokenPoly hx s k).1.1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun _ ↦ (1 : ℝ) := fun i ↦ by
    have h1 := brokenCell_value_ae_eq hx i (constOneBrokenPoly hx s k).1
    have h2 : (TauCeti.Wkp.value ⌊s⌋₊
        (brokenCell hx i (constOneBrokenPoly hx s k).1).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun _ ↦ (1 : ℝ) := by
      dsimp only [constOneBrokenPoly]
      rw [brokenCell_brokenPolyOfTuple]
      exact (intervalHsOfPolynomial_value_ae_eq _ _ s (Polynomial.C 1)).trans
        (ae_of_all _ fun _ ↦ Polynomial.eval_C)
    exact h1.symm.trans h2
  have hunion : ((constOneBrokenPoly hx s k).1.1 : ℝ → ℝ) =ᵐ[
      volume.restrict (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ))] fun _ ↦ (1 : ℝ) := by
    rw [EventuallyEq, ae_restrict_iUnion_iff]
    exact hcell
  rwa [Measure.restrict_congr_set (iUnion_cells_ae_eq_Ioo hx)] at hunion

private lemma lp_two_inner_eq_integral {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    @inner ℝ _ _ f g = ∫ y in Ioo a b, f y * g y := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- **Section 4.1 Discrepancy 1 (Eq. (4.1), line 747)**: the printed equation replaces
`(f(U^{n+1})_x, χ)` with `(f(U^{n+1}), χ)`. For `f ≡ 1` (`f' ≡ 0`), zero initial data `U^0 = 0`
admits a strictly nonzero literal solution `U^n = (n Δt) w` (`U^n ≠ 0` for all `n ≥ 1`), refuting
the stability bound under the literal printed equation. -/
theorem theorem4_1_literal_eqn3_1_counterexample {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {Δt : ℝ} (hΔt : 0 < Δt) (M : ℕ) :
    let f : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    ∃ U : ℕ → BrokenHsPolySpace hx s k,
      U 0 = 0 ∧ IsBackwardEulerLiteralSol hx β σ₀ σ₁ f Δt M U ∧ ∀ n ≥ 1, U n ≠ 0 := by
  intro f
  have hab : a < b := hx.lt_of_pos (NeZero.pos N)
  let A : BrokenHsPolySpace hx s k →ₗ[ℝ] Module.Dual ℝ (BrokenHsPolySpace hx s k) :=
    { toFun := fun P ↦
        { toFun := fun Q ↦
            (∫ y in Ioo a b, P.1.1 y * Q.1.1 y) + rosenauBilinear hx β σ₀ σ₁ P.1 Q.1
          map_add' := fun Q₁ Q₂ ↦ by
            simp_rw [← lp_two_inner_eq_integral]
            rw [AddMemClass.coe_add, AddMemClass.coe_add, inner_add_right, map_add]
            ring
          map_smul' := fun c Q ↦ by
            simp_rw [← lp_two_inner_eq_integral]
            rw [RingHom.id_apply, SetLike.val_smul, SetLike.val_smul, real_inner_smul_right,
              map_smul, smul_eq_mul]
            ring }
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun Q ↦ by
        change (∫ y in Ioo a b, (P₁ + P₂).1.1 y * Q.1.1 y) +
            rosenauBilinear hx β σ₀ σ₁ (P₁ + P₂).1 Q.1 =
          ((∫ y in Ioo a b, P₁.1.1 y * Q.1.1 y) + rosenauBilinear hx β σ₀ σ₁ P₁.1 Q.1) +
            ((∫ y in Ioo a b, P₂.1.1 y * Q.1.1 y) + rosenauBilinear hx β σ₀ σ₁ P₂.1 Q.1)
        simp_rw [← lp_two_inner_eq_integral]
        rw [AddMemClass.coe_add, AddMemClass.coe_add, inner_add_left, map_add,
          LinearMap.add_apply]
        ring
      map_smul' := fun c P ↦ LinearMap.ext fun Q ↦ by
        change (∫ y in Ioo a b, (c • P).1.1 y * Q.1.1 y) +
            rosenauBilinear hx β σ₀ σ₁ (c • P).1 Q.1 =
          c • ((∫ y in Ioo a b, P.1.1 y * Q.1.1 y) + rosenauBilinear hx β σ₀ σ₁ P.1 Q.1)
        simp_rw [← lp_two_inner_eq_integral]
        rw [SetLike.val_smul, SetLike.val_smul, real_inner_smul_left, map_smul,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have hdiag : (∫ y in Ioo a b, P.1.1 y * P.1.1 y) + rosenauBilinear hx β σ₀ σ₁ P.1 P.1 = 0 :=
      LinearMap.congr_fun hP P
    rw [← lp_two_inner_eq_integral, real_inner_self_eq_norm_sq] at hdiag
    have hle := hcoerc P
    have hnn_E := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le P.1
    have hz : rosenauEnergyNormSq hx β σ₀ σ₁ P.1 = 0 := by linarith [sq_nonneg ‖P.1.1‖]
    exact eq_zero_of_rosenauEnergyNormSq_eq_zero hx β hσ₀ hσ₁ hs P hz
  have hfinrank : Module.finrank ℝ (BrokenHsPolySpace hx s k) =
      Module.finrank ℝ (Module.Dual ℝ (BrokenHsPolySpace hx s k)) :=
    (Subspace.dual_finrank_eq).symm
  have hbij : Function.Bijective A :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  let χ₀ : BrokenHsPolySpace hx s k := constOneBrokenPoly hx s k
  let F : Module.Dual ℝ (BrokenHsPolySpace hx s k) :=
    { toFun := fun Q ↦ @inner ℝ _ _ χ₀.1.1 Q.1.1
      map_add' := fun Q₁ Q₂ ↦ by rw [AddMemClass.coe_add, AddMemClass.coe_add, inner_add_right]
      map_smul' := fun c Q ↦ by
        rw [SetLike.val_smul, SetLike.val_smul, real_inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  have hF_eq : ∀ Q : BrokenHsPolySpace hx s k, F Q = ∫ y in Ioo a b, (1 : ℝ) * Q.1.1 y := fun Q ↦ by
    change @inner ℝ _ _ χ₀.1.1 Q.1.1 = _
    rw [lp_two_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [constOneBrokenPoly_ae_eq hx s k] with y hy
    rw [hy]
  obtain ⟨w, hw⟩ := hbij.2 F
  have hw_ne : w ≠ 0 := by
    intro hw0
    have htest : (∫ y in Ioo a b, w.1.1 y * χ₀.1.1 y) +
        rosenauBilinear hx β σ₀ σ₁ w.1 χ₀.1 = F χ₀ := LinearMap.congr_fun hw χ₀
    rw [hw0, show (0 : BrokenHsPolySpace hx s k).1 = (0 : BrokenHs hx s) from rfl,
      show (0 : BrokenHs hx s).1 = (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) from rfl,
      map_zero, LinearMap.zero_apply, add_zero, setIntegral_zero_lp_mul_right,
      hF_eq χ₀] at htest
    have hrhs : ∫ y in Ioo a b, (1 : ℝ) * χ₀.1.1 y = b - a := by
      have hae : (fun y ↦ (1 : ℝ) * χ₀.1.1 y) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [constOneBrokenPoly_ae_eq hx s k] with y hy
        rw [hy, one_mul]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    linarith [htest, hrhs]
  let U : ℕ → BrokenHsPolySpace hx s k := fun n ↦ ((n : ℝ) * Δt) • w
  refine ⟨U, by simp [U], ?_, fun n hn ↦ ?_⟩
  · rw [isBackwardEulerLiteralSol_iff]
    intro n _ χ
    have hdiff : backwardDiff Δt U (n + 1) = w := by
      rw [backwardDiff_apply]
      dsimp [U]
      rw [← sub_smul, smul_smul, show Δt⁻¹ * ((((n + 1 : ℕ) : ℝ) * Δt) - (n : ℝ) * Δt) = 1 by
        push_cast; field_simp [hΔt.ne']; ring, one_smul]
    rw [hdiff]
    have htest : (∫ y in Ioo a b, w.1.1 y * χ.1.1 y) +
        rosenauBilinear hx β σ₀ σ₁ w.1 χ.1 = F χ := LinearMap.congr_fun hw χ
    simpa [f] using htest.trans (hF_eq χ)
  · have hpos : (0 : ℝ) < (n : ℝ) * Δt := mul_pos (Nat.cast_pos.mpr (by omega)) hΔt
    exact smul_ne_zero hpos.ne' hw_ne

/-- **Section 4.1 Discrepancy 2 (Theorem 4.1, line 779)**: the stated *a priori* estimate
`‖U^n‖ + ‖U^n‖_ℰ ≤ C ‖U_0‖` cannot hold uniformly across `1`-quasi-uniform refinements even for
`f' = 0` (`n = 0`), because `U^n ≡ 1` keeps `‖U_0‖ = √(b - a)` fixed while the jump penalty
`σ₀ / h^β [U_0(a)]²` forces `‖U_0‖_ℰ → ∞` as `N → ∞`. -/
theorem theorem4_1_missing_energy_norm_counterexample {a b β σ₀ σ₁ s : ℝ} {k : ℕ}
    (hab : a < b) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) (_hk : 3 ≤ k) :
    ¬ ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx 1 →
      ∀ {Δt : ℝ}, 0 < Δt → ∀ M : ℕ, ∀ U : ℕ → BrokenHsPolySpace hx s k,
        IsBackwardEulerSol hx β σ₀ σ₁ 0 Δt M U →
        ∀ n ≤ M, ‖(U n).1.1‖ + rosenauEnergyNorm hx β σ₀ σ₁ (U n).1 ≤ C * ‖(U 0).1.1‖ := by
  rintro ⟨C, _hC_pos, hbd⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ 2 * (b - a) ^ (β + 1) / σ₀)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let xN : Fin (N + 1) → ℝ := fun i ↦ a + (i : ℝ) * ((b - a) / N)
  have hxN : Order.IsStrictIntervalSubdivision xN a b := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun i j hij ↦ ?_, by simp [xN], ?_⟩
    · have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [xN]
      gcongr
    · simp only [xN, Fin.val_last, mul_div_cancel₀ _ hN_real_pos.ne']
      ring
  have hcw : ∀ i : Fin N, cellWidth hxN i = (b - a) / N := fun i ↦ by
    rw [cellWidth_def]
    dsimp only [xN]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast; ring
  have hmN : meshSize hxN = (b - a) / N := by
    rw [meshSize_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [hcw i]) ?_
    simpa [hcw 0] using Finset.le_sup' (cellWidth hxN) (Finset.mem_univ (0 : Fin N))
  have hγ : IsQuasiUniform hxN 1 := by
    rw [isQuasiUniform_iff]
    exact ⟨zero_lt_one, fun i ↦ by rw [hmN, hcw i, one_mul]⟩
  let u₀ : BrokenHsPolySpace hxN s k := constOneBrokenPoly hxN s k
  have hsol : IsBackwardEulerSol hxN β σ₀ σ₁ 0 1 0 (fun _ ↦ u₀) :=
    isBackwardEulerSol_const_zero_flux hxN β σ₀ σ₁ 1 0 u₀
  have hineq := hbd hxN hγ zero_lt_one 0 (fun _ ↦ u₀) hsol 0 le_rfl
  have hnorm_sq : ‖u₀.1.1‖ ^ 2 = b - a := by
    rw [← Lp.integral_norm_sq_eq_norm_sq u₀.1.1]
    have hae : (fun y ↦ ‖u₀.1.1 y‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [constOneBrokenPoly_ae_eq hxN s k] with y hy
      rw [hy]; norm_num
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal hba.le]
  have hjmp0 : nodeJump hxN 0 0 u₀.1 = -1 := by
    rw [nodeJump_zero_node]
    exact congrArg Neg.neg ((brokenTraceRight_apply hxN 0 0 _ u₀.1).trans
      ((brokenCellTrace_brokenPolyOfTuple hxN (by linarith) (by linarith) _ _ _).trans
        (by simp)))
  have hh := meshSize_pos hxN
  have hE_ge : σ₀ / (meshSize hxN) ^ β ≤ rosenauEnergyNormSq hxN β σ₀ σ₁ u₀.1 := by
    rw [rosenauEnergyNormSq_def]
    have hvol_nn : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (xN i.castSucc) (xN i.succ),
        (wkpIntervalDeriv (xN i.castSucc) (xN i.succ) ⌊s⌋₊ 2 (brokenCell hxN i u₀.1).1 t) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hterm_nn : ∀ n : Fin (N + 1), 0 ≤ σ₀ / (meshSize hxN) ^ β * (nodeJump hxN 0 n u₀.1) ^ 2 +
        σ₁ / meshSize hxN * (nodeJump hxN 1 n u₀.1) ^ 2 := fun _ ↦ by positivity
    have h0_le : σ₀ / (meshSize hxN) ^ β * (nodeJump hxN 0 0 u₀.1) ^ 2 +
        σ₁ / meshSize hxN * (nodeJump hxN 1 0 u₀.1) ^ 2 ≤
        ∑ n : Fin (N + 1), (σ₀ / (meshSize hxN) ^ β * (nodeJump hxN 0 n u₀.1) ^ 2 +
          σ₁ / meshSize hxN * (nodeJump hxN 1 n u₀.1) ^ 2) :=
      Finset.single_le_sum (fun n _ ↦ hterm_nn n) (Finset.mem_univ (0 : Fin (N + 1)))
    have hj1_nn : 0 ≤ σ₁ / meshSize hxN * (nodeJump hxN 1 0 u₀.1) ^ 2 := by positivity
    simp only [hjmp0, neg_sq, one_pow, mul_one] at h0_le
    linarith
  have hE_le : rosenauEnergyNormSq hxN β σ₀ σ₁ u₀.1 ≤ C ^ 2 * (b - a) := by
    have h1 : rosenauEnergyNorm hxN β σ₀ σ₁ u₀.1 ≤ C * ‖u₀.1.1‖ := by
      linarith [norm_nonneg u₀.1.1]
    have h2 : (rosenauEnergyNorm hxN β σ₀ σ₁ u₀.1) ^ 2 ≤ (C * ‖u₀.1.1‖) ^ 2 :=
      pow_le_pow_left₀ (rosenauEnergyNorm_nonneg hxN β σ₀ σ₁ u₀.1) h1 2
    rw [rosenauEnergyNorm_def, Real.sq_sqrt (rosenauEnergyNormSq_nonneg hxN β hσ₀.le hσ₁.le u₀.1),
      mul_pow, hnorm_sq] at h2
    exact h2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ β := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hpow_eq : (meshSize hxN) ^ β = (b - a) ^ β / (N : ℝ) ^ β := by
    rw [hmN, Real.div_rpow hba.le hN_real_pos.le]
  have hN_le : σ₀ * (N : ℝ) / (b - a) ^ β ≤ C ^ 2 * (b - a) := by
    have hb_pos : 0 < (b - a) ^ β := Real.rpow_pos_of_pos hba β
    have h1 : σ₀ * (N : ℝ) / (b - a) ^ β ≤ σ₀ / (meshSize hxN) ^ β := by
      rw [hpow_eq, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_pow hσ₀.le) hb_pos.le
    exact h1.trans (hE_ge.trans hE_le)
  have hN_upper : (N : ℝ) ≤ C ^ 2 * (b - a) ^ (β + 1) / σ₀ := by
    have hpow_add : (b - a) ^ (β + 1) = (b - a) ^ β * (b - a) := Real.rpow_add_one hba.ne' β
    rw [hpow_add, le_div_iff₀ hσ₀]
    have hb_pos : 0 < (b - a) ^ β := Real.rpow_pos_of_pos hba β
    rw [div_le_iff₀ hb_pos] at hN_le
    linarith
  have hN0_lt : (N₀ : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
  linarith [hN₀, hN0_lt, hN_upper]

/-! ### 3. Energy Step Estimate and Repaired Theorem 4.1 (`Eqn3.2`–`eq:3-40`) -/

private lemma rosenauBilinear_sub_left_self {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (w v : BrokenHs hx s) :
    rosenauBilinear hx β σ₀ σ₁ (w - v) w =
      (1 / 2 : ℝ) * (rosenauBilinear hx β σ₀ σ₁ w w - rosenauBilinear hx β σ₀ σ₁ v v +
        rosenauBilinear hx β σ₀ σ₁ (w - v) (w - v)) := by
  simp only [map_sub, LinearMap.sub_apply, rosenauBilinear_symm hx β σ₀ σ₁ w v]
  ring

private lemma integrable_lp_two_sq {a b : ℝ} (z : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Integrable (fun y ↦ (z y) ^ 2) (volume.restrict (Ioo a b)) :=
  ((Lp.memLp z).integrable_mul (Lp.memLp z)).congr (ae_of_all _ fun y ↦ (sq (z y)).symm)

private lemma lp_two_norm_sq_eq_integral {a b : ℝ} (z : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖z‖ ^ 2 = ∫ y in Ioo a b, (z y) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq z]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])

private lemma integral_sub_mul_self_eq_half {a b : ℝ}
    (w v : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ y in Ioo a b, (w - v : Lp ℝ 2 (volume.restrict (Ioo a b))) y * w y =
      (1 / 2 : ℝ) * (‖w‖ ^ 2 - ‖v‖ ^ 2 + ‖w - v‖ ^ 2) := by
  have hae : (fun y ↦ (w - v : Lp ℝ 2 (volume.restrict (Ioo a b))) y * w y) =ᵐ[
      volume.restrict (Ioo a b)] fun y ↦
      (1 / 2 : ℝ) * ((w y) ^ 2 - (v y) ^ 2 +
        ((w - v : Lp ℝ 2 (volume.restrict (Ioo a b))) y) ^ 2) := by
    filter_upwards [Lp.coeFn_sub w v] with y hy
    rw [hy, Pi.sub_apply, sub_mul_self_eq_half (w y) (v y)]
  have hsub_int : Integrable (fun y ↦ (w y) ^ 2 - (v y) ^ 2) (volume.restrict (Ioo a b)) :=
    (integrable_lp_two_sq w).sub (integrable_lp_two_sq v)
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add hsub_int (integrable_lp_two_sq (w - v)),
    integral_sub (integrable_lp_two_sq w) (integrable_lp_two_sq v),
    ← lp_two_norm_sq_eq_integral w, ← lp_two_norm_sq_eq_integral v,
    ← lp_two_norm_sq_eq_integral (w - v)]

private lemma backwardEuler_step_identity_le {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) {s : ℝ} {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f' : ℝ → ℝ} {Δt : ℝ} (hΔt : 0 < Δt) {M : ℕ}
    {U : ℕ → BrokenHsPolySpace hx s k} (hsol : IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U)
    {n : ℕ} (hn : n < M) :
    (‖(U (n + 1)).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (U (n + 1)).1 (U (n + 1)).1) -
      (‖(U n).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (U n).1 (U n).1) ≤
      2 * Δt * brokenNonlinDerivPair hx f' (U (n + 1)).1 (U (n + 1)).1 := by
  have heq := (isBackwardEulerSol_iff hx β σ₀ σ₁ f' Δt M U).mp hsol n hn (U (n + 1))
  rw [backwardDiff_apply, Nat.add_sub_cancel] at heq
  have hl2_smul : ∫ y in Ioo a b, (Δt⁻¹ • (U (n + 1) - U n)).1.1 y * (U (n + 1)).1.1 y =
      Δt⁻¹ * ∫ y in Ioo a b, ((U (n + 1)).1.1 - (U n).1.1) y * (U (n + 1)).1.1 y := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hcoe : (Δt⁻¹ • (U (n + 1) - U n)).1.1 = Δt⁻¹ • ((U (n + 1)).1.1 - (U n).1.1) := by
      simp only [SetLike.val_smul, AddSubgroupClass.coe_sub]
    rw [hcoe]
    filter_upwards [Lp.coeFn_smul Δt⁻¹ ((U (n + 1)).1.1 - (U n).1.1)] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hB_smul : rosenauBilinear hx β σ₀ σ₁ (Δt⁻¹ • (U (n + 1) - U n)).1 (U (n + 1)).1 =
      Δt⁻¹ * rosenauBilinear hx β σ₀ σ₁ ((U (n + 1)).1 - (U n).1) (U (n + 1)).1 := by
    simp only [SetLike.val_smul, AddSubgroupClass.coe_sub, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  rw [hl2_smul, hB_smul, ← mul_add] at heq
  have hmul := congrArg (Δt * ·) heq
  rw [← mul_assoc, mul_inv_cancel₀ hΔt.ne', one_mul] at hmul
  rw [integral_sub_mul_self_eq_half, rosenauBilinear_sub_left_self] at hmul
  have hB_nn : 0 ≤ rosenauBilinear hx β σ₀ σ₁ ((U (n + 1)).1 - (U n).1)
      ((U (n + 1)).1 - (U n).1) := by
    have h1 := hcoerc (U (n + 1) - U n)
    have h2 := rosenauEnergyNormSq_nonneg hx β hσ₀ hσ₁ (U (n + 1) - U n).1
    have h3 : 0 ≤ rosenauBilinear hx β σ₀ σ₁ (U (n + 1) - U n).1 (U (n + 1) - U n).1 := by
      linarith
    rwa [AddSubgroupClass.coe_sub] at h3
  have hdiff_nn : 0 ≤ ‖(U (n + 1)).1.1 - (U n).1.1‖ ^ 2 := sq_nonneg _
  linarith

/-- **Single-step discrete energy inequality** (Eq. (4.3)–Eq. (4.4)): on
`γ`-quasi-uniform meshes (`3 ≤ β`, `0 < σ₀, σ₁`, `7 / 2 < s`, coercivity `hcoerc`, bounded
`|f'| ≤ M_f`, `0 < Δt`), any backward Euler solution satisfies
`E (n + 1) - E n ≤ K * Δt * (‖U^{n+1}‖² + ‖U^{n+1}‖_ℰ²)` with `K > 0` depending only on
`a, b, γ, β, σ₀, σ₁, M_f`. -/
theorem backwardEuler_step_energy_le {a b γ β σ₀ σ₁ M_f : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hMf : 0 ≤ M_f) :
    ∃ K > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      ∀ {s : ℝ} (_hs : 7 / 2 < s) {k : ℕ},
        (∀ v : BrokenHsPolySpace hx s k,
          (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
            rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
        ∀ {f' : ℝ → ℝ} (_hf' : ∀ y, |f' y| ≤ M_f) {Δt : ℝ} (_hΔt : 0 < Δt) {M : ℕ}
          {U : ℕ → BrokenHsPolySpace hx s k},
          IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U →
          ∀ n < M,
            let E := fun m ↦
              ‖(U m).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (U m).1 (U m).1
            E (n + 1) - E n ≤ K * Δt *
              (‖(U (n + 1)).1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1) := by
  obtain ⟨C_P, hCP_pos, hP⟩ :=
    exists_broken_poincare_le hab hγ_pos (by linarith : 1 ≤ β) hσ₀ hσ₁
  set K := 1 + M_f * Real.sqrt C_P
  refine ⟨K, by positivity, fun {N} _ {x} hx hγ {s} hs {k} hcoerc {f'} hf' {Δt} hΔt {M} {U}
      hsol n hn ↦ ?_⟩
  dsimp only
  have hstep := backwardEuler_step_identity_le hx β hσ₀.le hσ₁.le hcoerc hΔt hsol hn
  have hcs := abs_brokenNonlinDerivPair_le hx hMf hf' (U (n + 1)).1 (U (n + 1)).1
  have hEsq_nn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (U (n + 1)).1
  have hsqrt_le : Real.sqrt (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
        (brokenCell hx i (U (n + 1)).1).1 y) ^ 2) ≤
      Real.sqrt C_P * rosenauEnergyNorm hx β σ₀ σ₁ (U (n + 1)).1 := by
    rw [rosenauEnergyNorm_def, ← Real.sqrt_mul hCP_pos.le]
    exact Real.sqrt_le_sqrt (hP hx hγ hs (U (n + 1)).1).1
  set en := rosenauEnergyNorm hx β σ₀ σ₁ (U (n + 1)).1
  set nr := ‖(U (n + 1)).1.1‖
  have hen_sq : en ^ 2 = rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1 := by
    dsimp only [en]; rw [rosenauEnergyNorm_def, Real.sq_sqrt hEsq_nn]
  have hamgm : 2 * (en * nr) ≤ nr ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1 := by
    linarith [sq_nonneg (en - nr), hen_sq]
  have h1 : brokenNonlinDerivPair hx f' (U (n + 1)).1 (U (n + 1)).1 ≤
      M_f * Real.sqrt C_P * (en * nr) := by
    have hb := (le_abs_self _).trans (hcs.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hMf) (norm_nonneg _)))
    linarith
  have hnl : 2 * brokenNonlinDerivPair hx f' (U (n + 1)).1 (U (n + 1)).1 ≤
      K * (nr ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1) := by
    calc 2 * brokenNonlinDerivPair hx f' (U (n + 1)).1 (U (n + 1)).1
        ≤ (M_f * Real.sqrt C_P) * (2 * (en * nr)) := by linarith
      _ ≤ (M_f * Real.sqrt C_P) * (nr ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ ≤ K * (nr ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1) :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (add_nonneg (sq_nonneg nr) hEsq_nn)
  have hmul : 2 * Δt * brokenNonlinDerivPair hx f' (U (n + 1)).1 (U (n + 1)).1 ≤
      K * Δt * (nr ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1) := by
    calc 2 * Δt * brokenNonlinDerivPair hx f' (U (n + 1)).1 (U (n + 1)).1
        = Δt * (2 * brokenNonlinDerivPair hx f' (U (n + 1)).1 (U (n + 1)).1) := by ring
      _ ≤ Δt * (K * (nr ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1)) :=
          mul_le_mul_of_nonneg_left hnl hΔt.le
      _ = K * Δt * (nr ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (n + 1)).1) := by ring
  exact hstep.trans hmul

/-- **Unconditional discrete energy bound for zero flux (`f' = 0`)**: for any coercive
`rosenauBilinear` with `0 ≤ σ₀, σ₁` and any `0 < Δt`, the discrete energy
`‖U^n‖² + B(U^n, U^n)` is nonincreasing in `n ≤ M`. -/
theorem backwardEuler_zero_flux_unconditional_bound {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) {s : ℝ} {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {Δt : ℝ} (hΔt : 0 < Δt) {M : ℕ} {U : ℕ → BrokenHsPolySpace hx s k}
    (hsol : IsBackwardEulerSol hx β σ₀ σ₁ 0 Δt M U) :
    ∀ n ≤ M,
      ‖(U n).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (U n).1 (U n).1 ≤
        ‖(U 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (U 0).1 (U 0).1 := by
  intro n hn
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    have hstep := backwardEuler_step_identity_le hx β hσ₀ hσ₁ hcoerc hΔt hsol (by omega : m < M)
    rw [brokenNonlinDerivPair_zero_flux, mul_zero] at hstep
    linarith [ih (Nat.le_of_succ_le hn)]

/-- **Repaired Theorem 4.1 (mesh-independent *a priori* `L²` + DG-energy bound for backward Euler
DGFEM)**: for `k : ℕ`, `a < b`, `0 < γ`, and `3 ≤ β`, there exist `σ₀_min, σ₁_min > 0` such that
for all `σ₀ ≥ σ₀_min`, `σ₁ ≥ σ₁_min`, `M_f ≥ 0`, and `T ≥ 0`, there exist `K_step > 0` and
`C > 0` (independent of `N`, `x`, `s`, `Δt`, `M`, `U`) such that for any backward Euler solution
with `|f'| ≤ M_f`, `0 < Δt`, `K_step * Δt ≤ 1 / 2`, and `(M : ℝ) * Δt ≤ T`,
`‖U^n‖_{L²(a, b)} + ‖U^n‖_ℰ ≤ C * ‖U^0‖_ℰ` for all `n ≤ M`. -/
theorem backwardEuler_apriori_bound (k : ℕ) {a b γ β : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) :
    ∃ σ₀_min > 0, ∃ σ₁_min > 0,
      ∀ {σ₀ σ₁ M_f T : ℝ}, σ₀_min ≤ σ₀ → σ₁_min ≤ σ₁ → 0 ≤ M_f → 0 ≤ T →
      ∃ K_step > 0, ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
        (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
        ∀ {s : ℝ} (_hs : 7 / 2 < s) {f' : ℝ → ℝ} (_hf' : ∀ y, |f' y| ≤ M_f)
          {Δt : ℝ} (_hΔt : 0 < Δt) (_hΔt_step : K_step * Δt ≤ 1 / 2)
          {M : ℕ} (_hT_grid : (M : ℝ) * Δt ≤ T) {U : ℕ → BrokenHsPolySpace hx s k},
          IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U →
          ∀ n ≤ M,
            ‖(U n).1.1‖ + rosenauEnergyNorm hx β σ₀ σ₁ (U n).1 ≤
              C * rosenauEnergyNorm hx β σ₀ σ₁ (U 0).1 := by
  obtain ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min, hcoerc⟩ :=
    exists_rosenauBilinear_coercive k (a := a) (b := b) hγ_pos hβ
  refine ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min, fun {σ₀ σ₁ M_f T} hσ₀ hσ₁ hMf hT ↦ ?_⟩
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le hσ₀_min hσ₀
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le hσ₁_min hσ₁
  obtain ⟨K, hK_pos, hstep_all⟩ :=
    backwardEuler_step_energy_le hab hγ_pos hβ hσ₀_pos hσ₁_pos hMf
  obtain ⟨C_cont, _hCcont_pos, hcont⟩ :=
    exists_rosenauBilinear_cont_on_poly k (a := a) (b := b) hγ_pos hβ hσ₀_pos hσ₁_pos
  obtain ⟨C_P, _hCP_pos, hP⟩ :=
    exists_broken_poincare_le hab hγ_pos (by linarith : 1 ≤ β) hσ₀_pos hσ₁_pos
  set K_step := 2 * K
  have hKstep_pos : 0 < K_step := by positivity
  set C := 2 * Real.sqrt (2 * (C_P + C_cont) * Real.exp (2 * K_step * T))
  have hC_pos : 0 < C := by positivity
  refine ⟨K_step, hKstep_pos, C, hC_pos,
    fun {N} _ {x} hx hγ {s} hs {f'} hf' {Δt} hΔt hΔt_step {M} hT_grid {U} hsol n hnM ↦ ?_⟩
  let E : ℕ → ℝ := fun m ↦ ‖(U m).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (U m).1 (U m).1
  have hE_lo : ∀ m : ℕ,
      ‖(U m).1.1‖ ^ 2 + (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ (U m).1 ≤ E m :=
    fun m ↦ by linarith [hcoerc hσ₀ hσ₁ hx hγ hs (U m)]
  have hE_nn : ∀ m : ℕ, 0 ≤ E m := fun m ↦ by
    linarith [hE_lo m, sq_nonneg ‖(U m).1.1‖,
      rosenauEnergyNormSq_nonneg hx β hσ₀_pos.le hσ₁_pos.le (U m).1]
  have hstep_E : ∀ j < M, E (j + 1) - E j ≤ K_step * Δt * E (j + 1) := by
    intro j hj
    have h1 := hstep_all hx hγ hs (hcoerc hσ₀ hσ₁ hx hγ hs) hf' hΔt hsol j hj
    have h2 : ‖(U (j + 1)).1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (U (j + 1)).1 ≤
        2 * E (j + 1) := by
      linarith [hE_lo (j + 1), sq_nonneg ‖(U (j + 1)).1.1‖]
    exact h1.trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by dsimp [K_step]; ring))
  have hineq : ∀ m, 1 ≤ m → m ≤ M →
      E m ≤ 1 * E 0 + K_step * Δt * ∑ i ∈ Finset.Icc 1 m, E i := by
    intro m _hm1 hmM
    have htele : E m - E 0 = ∑ j ∈ Finset.range m, (E (j + 1) - E j) :=
      (Finset.sum_range_sub E m).symm
    have hsum_le : ∑ j ∈ Finset.range m, (E (j + 1) - E j) ≤
        ∑ j ∈ Finset.range m, K_step * Δt * E (j + 1) :=
      Finset.sum_le_sum fun j hj ↦ hstep_E j ((Finset.mem_range.mp hj).trans_le hmM)
    have hbij : ∑ j ∈ Finset.range m, E (j + 1) = ∑ i ∈ Finset.Icc 1 m, E i := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, add_comm 1]
    rw [← Finset.mul_sum, hbij] at hsum_le
    linarith [htele, hsum_le]
  have hEn_bd : E n ≤ 2 * Real.exp (2 * K_step * T) * E 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have hexp1 : 1 ≤ Real.exp (2 * K_step * T) := Real.one_le_exp (by positivity)
      nlinarith [hE_nn 0]
    · have hgron := implicit_discrete_gronwall_exp (A := E) (R := fun _ ↦ E 0) (C₀ := 1)
        (C₁ := K_step) (k := Δt) (m := n) (J := M) hE_nn (hE_nn 0)
        (fun _ _ _ _ _ ↦ le_rfl) zero_le_one hKstep_pos.le hΔt.le hΔt_step hineq hn1 hnM
      have hexp : Real.exp (2 * K_step * Δt * (M : ℝ)) ≤ Real.exp (2 * K_step * T) :=
        Real.exp_le_exp.mpr (by
          linarith [mul_le_mul_of_nonneg_left hT_grid (by positivity : 0 ≤ 2 * K_step)])
      have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg zero_le_two (hE_nn 0))
      exact (hgron.trans_eq (by ring)).trans (hmul.trans_eq (by ring))
  have hE0_nn := rosenauEnergyNormSq_nonneg hx β hσ₀_pos.le hσ₁_pos.le (U 0).1
  have hEn_nn := rosenauEnergyNormSq_nonneg hx β hσ₀_pos.le hσ₁_pos.le (U n).1
  have hL2_0 := (hP hx hγ hs (U 0).1).2.1
  have hB_0 : rosenauBilinear hx β σ₀ σ₁ (U 0).1 (U 0).1 ≤
      C_cont * rosenauEnergyNormSq hx β σ₀ σ₁ (U 0).1 := by
    have hb := (le_abs_self _).trans (hcont hx hγ hs (U 0) (U 0))
    rwa [mul_assoc, ← sq, rosenauEnergyNorm_def, Real.sq_sqrt hE0_nn] at hb
  have hrhs_le : 2 * Real.exp (2 * K_step * T) * E 0 ≤ 2 * (C_P + C_cont) *
      Real.exp (2 * K_step * T) * rosenauEnergyNormSq hx β σ₀ σ₁ (U 0).1 := by
    have hE0_le : E 0 ≤ (C_P + C_cont) * rosenauEnergyNormSq hx β σ₀ σ₁ (U 0).1 := by
      dsimp only [E]; linarith
    exact (mul_le_mul_of_nonneg_left hE0_le (by positivity)).trans_eq (by ring)
  set X := ‖(U n).1.1‖
  set Y := rosenauEnergyNorm hx β σ₀ σ₁ (U n).1
  have hY_sq : Y ^ 2 = rosenauEnergyNormSq hx β σ₀ σ₁ (U n).1 := by
    dsimp only [Y]; rw [rosenauEnergyNorm_def, Real.sq_sqrt hEn_nn]
  have hXY_sq : (X + Y) ^ 2 ≤ 4 * (X ^ 2 + (1 / 2 : ℝ) * Y ^ 2) := by
    nlinarith [sq_nonneg X, sq_nonneg (X - Y)]
  have hC_sq : (C * rosenauEnergyNorm hx β σ₀ σ₁ (U 0).1) ^ 2 =
      4 * (2 * (C_P + C_cont) * Real.exp (2 * K_step * T) *
        rosenauEnergyNormSq hx β σ₀ σ₁ (U 0).1) := by
    rw [mul_pow, show C ^ 2 = 4 * (2 * (C_P + C_cont) * Real.exp (2 * K_step * T)) by
        dsimp [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num,
      rosenauEnergyNorm_def, Real.sq_sqrt hE0_nn, mul_assoc]
  exact le_of_sq_le_sq (by rw [hC_sq]; linarith [hE_lo n, hEn_bd, hrhs_le, hY_sq])
    (mul_nonneg hC_pos.le (rosenauEnergyNorm_nonneg hx β σ₀ σ₁ (U 0).1))

end Papers.arxiv_1911_12795
