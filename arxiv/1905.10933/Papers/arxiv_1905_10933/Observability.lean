module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Markus Schöberl,
   "System-theoretic Analysis of Nonlinear Infinite-dimensional Systems with Generalized
   Symmetries", arXiv:1905.10933v1, https://arxiv.org/abs/1905.10933v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1905_10933.GeneralizedSymmetry
public import Papers.arxiv_1905_10933.GroupAction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Observability Analysis via Generalized Symmetries and Unconditional Non-Observability

Formalizes Section 3 of Bernd Kolar and Markus Schöberl, *System-theoretic Analysis of Nonlinear
Infinite-dimensional Systems with Generalized Symmetries* (`arXiv:1905.10933v1`), in Lean with
standard axioms.

## Main declarations

* `IsIoIndistinguishable`, `IsIoObservable`, `IsAutonomousIndistinguishable`,
  `IsAutonomousObservable`, `IsPdeBoundaryTraj`, `IsPdeBoundaryObservable`,
  `not_isIoObservable_of_symmetry`, `not_isPdeBoundaryObservable_of_symmetry_family`:
  input-output and `C^∞` boundary-PDE observability and symmetry-to-non-observability principles.
* `exampleDelta`, `exampleDeltaBC`, `exampleOutput`, `exampleDelta_hasFullRankJacobian1`,
  `exampleDeltaBC_hasFullRankJacobian1`: nonlinear transport PDE, boundary condition, and output.
* `no_nontrivial_vertical_classical_symmetry`,
  `no_nontrivial_vertical_classical_symmetry_exampleDom`: nonexistence of nontrivial vertical
  classical infinitesimal symmetries for the transport PDE.
* `exampleVecField`, `evolutionaryChar_exampleVecField`, `lieDeriv1_exampleVecField_exampleDelta`,
  `lieDeriv1Gen_ev_exampleDelta`, `lieDeriv1Gen_ev_exampleDeltaBC`,
  `lieDeriv1Gen_ev_exampleOutput`, `exampleVecField_isPdeInfSymmetryOn1`,
  `exampleVecField_isBcInfSymmetryOn1`, `exampleVecField_isPdeWithBcInfSymmetry1`:
  verification of the non-vertical symmetry, its evolutionary form, and output invariance.
* `exampleFamily`, `exampleFamily_isPdeBoundarySolution1`, `exampleFamily_cauchy`,
  `example_pde_solution_unique_on_Icc`, `example_pair_indistinguishable`,
  `not_isExampleObservableOn`, `not_isExampleObservable`:
  solution of the symmetry Cauchy problem, energy-method uniqueness on `[0, 1] × [0, T]`, and
  unconditional non-observability of the nonlinear transport example.

## Source correspondence

`Nolcos_2019_Kolar.tex`, Section 3: Eqs. `(8)`–`(16)`.
-/

@[expose] public section

namespace Papers.arxiv_1905_10933

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Input-Output and Smooth Boundary-PDE Observability -/

/-- Two initial states `x₁` and `x₂` of an input-output trajectory relation are indistinguishable if
for every admissible input trajectory `u`, both states generate a common output trajectory `y` and
their generated output trajectories agree uniquely. -/
def IsIoIndistinguishable {State Input Output : Type*}
    (Admissible : Set Input) (Traj : Input → State → Output → Prop)
    (x₁ x₂ : State) : Prop :=
  ∀ u ∈ Admissible,
    (∃ y, Traj u x₁ y ∧ Traj u x₂ y) ∧
      ∀ y₁ y₂, Traj u x₁ y₁ → Traj u x₂ y₂ → y₁ = y₂

/-- Definitional characterization of `IsIoIndistinguishable`. -/
theorem isIoIndistinguishable_def {State Input Output : Type*}
    (Admissible : Set Input) (Traj : Input → State → Output → Prop) (x₁ x₂ : State) :
    IsIoIndistinguishable Admissible Traj x₁ x₂ ↔
      ∀ u ∈ Admissible,
        (∃ y, Traj u x₁ y ∧ Traj u x₂ y) ∧
          ∀ y₁ y₂, Traj u x₁ y₁ → Traj u x₂ y₂ → y₁ = y₂ :=
  Iff.rfl

/-- For a deterministic input-output map `out`, indistinguishability reduces to equality of output
trajectories for every admissible input. -/
theorem isIoIndistinguishable_of_map {State Input Output : Type*}
    (Admissible : Set Input) (out : Input → State → Output) (x₁ x₂ : State) :
    IsIoIndistinguishable Admissible (fun u x y ↦ y = out u x) x₁ x₂ ↔
      ∀ u ∈ Admissible, out u x₁ = out u x₂ := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ⟨⟨out u x₁, rfl, h u hu⟩, ?_⟩⟩
  · obtain ⟨_, huniq⟩ := h u hu
    exact huniq (out u x₁) (out u x₂) rfl rfl
  · intro y₁ y₂ hy₁ hy₂
    rw [hy₁, hy₂, h u hu]

/-- An input-output system is observable if there exists no pair of distinct indistinguishable
initial states. -/
def IsIoObservable {State Input Output : Type*}
    (Admissible : Set Input) (Traj : Input → State → Output → Prop) : Prop :=
  ¬ ∃ x₁ x₂, x₁ ≠ x₂ ∧ IsIoIndistinguishable Admissible Traj x₁ x₂

/-- Definitional characterization of `IsIoObservable`. -/
theorem isIoObservable_def {State Input Output : Type*}
    (Admissible : Set Input) (Traj : Input → State → Output → Prop) :
    IsIoObservable Admissible Traj ↔
      ¬ ∃ x₁ x₂, x₁ ≠ x₂ ∧ IsIoIndistinguishable Admissible Traj x₁ x₂ :=
  Iff.rfl

/-- Exhibiting a distinct indistinguishable pair refutes `IsIoObservable`. -/
theorem not_isIoObservable_of_indistinguishable {State Input Output : Type*}
    {Admissible : Set Input} {Traj : Input → State → Output → Prop} {x₁ x₂ : State}
    (hne : x₁ ≠ x₂) (hind : IsIoIndistinguishable Admissible Traj x₁ x₂) :
    ¬ IsIoObservable Admissible Traj :=
  fun hobs ↦ hobs ⟨x₁, x₂, hne, hind⟩

/-- Indistinguishability for a fixed-input (autonomous, possibly time-variant) system. -/
def IsAutonomousIndistinguishable {State Output : Type*}
    (Traj : State → Output → Prop) (x₁ x₂ : State) : Prop :=
  IsIoIndistinguishable (Set.univ : Set Unit) (fun _u ↦ Traj) x₁ x₂

/-- Autonomous indistinguishability unfolds to common output generation and output agreement. -/
theorem isAutonomousIndistinguishable_iff {State Output : Type*}
    (Traj : State → Output → Prop) (x₁ x₂ : State) :
    IsAutonomousIndistinguishable Traj x₁ x₂ ↔
      (∃ y, Traj x₁ y ∧ Traj x₂ y) ∧ ∀ y₁ y₂, Traj x₁ y₁ → Traj x₂ y₂ → y₁ = y₂ := by
  refine ⟨fun h ↦ h () (mem_univ ()), fun h _u _hu ↦ h⟩

/-- An autonomous system is observable if there exists no distinct indistinguishable pair. -/
def IsAutonomousObservable {State Output : Type*} (Traj : State → Output → Prop) : Prop :=
  ¬ ∃ x₁ x₂, x₁ ≠ x₂ ∧ IsAutonomousIndistinguishable Traj x₁ x₂

/-- Autonomous observability coincides with `IsIoObservable` on the unit input set. -/
theorem isAutonomousObservable_iff_io {State Output : Type*} (Traj : State → Output → Prop) :
    IsAutonomousObservable Traj ↔
      IsIoObservable (Set.univ : Set Unit) (fun _u ↦ Traj) :=
  Iff.rfl

/-- Symmetry-to-non-observability principle: a state transformation preserving all output
trajectories of a deterministic system while moving at least one initial state produces an
indistinguishable pair and refutes observability. -/
theorem not_isIoObservable_of_symmetry {State Input Output : Type*}
    {Admissible : Set Input} {Traj : Input → State → Output → Prop}
    (T : State → State) (x₀ : State) (hne : x₀ ≠ T x₀)
    (huniq : ∀ u ∈ Admissible, ∀ x y₁ y₂, Traj u x y₁ → Traj u x y₂ → y₁ = y₂)
    (hexist : ∀ u ∈ Admissible, ∃ y, Traj u x₀ y)
    (hpres : ∀ u ∈ Admissible, ∀ y, Traj u x₀ y → Traj u (T x₀) y) :
    IsIoIndistinguishable Admissible Traj x₀ (T x₀) ∧ ¬ IsIoObservable Admissible Traj := by
  have hind : IsIoIndistinguishable Admissible Traj x₀ (T x₀) := by
    intro u hu
    obtain ⟨y, hy⟩ := hexist u hu
    refine ⟨⟨y, hy, hpres u hu y hy⟩, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    have h₁ : y₁ = y := huniq u hu x₀ y₁ y hy₁ hy
    have h₂ : y₂ = y := huniq u hu (T x₀) y₂ y hy₂ (hpres u hu y hy)
    exact h₁.trans h₂.symm
  exact ⟨hind, not_isIoObservable_of_indistinguishable hne hind⟩

/-- Trajectory relation for a first-order `C^∞` boundary-value PDE `(Δ, Δ_BC)` on interior `U`,
boundary `B`, ambient regularity domain `W`, spatial domain `Ω` at initial time `t₀`, observation
horizon `J`, output location `zOut`, output jet map `hOut`, and admissibility predicate `Adm`. -/
def IsPdeBoundaryTraj {q l m : ℕ} (U B W : Set (ℝ × ℝ)) (Ω J : Set ℝ)
    (t₀ zOut : ℝ) (Δ : Jet1 q → Fin l → ℝ) (Δ_BC : Jet1 q → Fin m → ℝ)
    (hOut : Jet1 q → ℝ) (Adm : (ℝ × ℝ → Fin q → ℝ) → Prop)
    (x₀ : ↥Ω → Fin q → ℝ) (y : ↥J → ℝ) : Prop :=
  ∃ γ : ℝ × ℝ → Fin q → ℝ,
    IsPdeBoundarySolution1 U B W Δ Δ_BC γ ∧ Adm γ ∧
      (∀ z : ↥Ω, γ (z.1, t₀) = x₀ z) ∧ ∀ t : ↥J, hOut (jet1Lift γ (zOut, t.1)) = y t

/-- Definitional unfolding of `IsPdeBoundaryTraj`. -/
theorem isPdeBoundaryTraj_def {q l m : ℕ} (U B W : Set (ℝ × ℝ)) (Ω J : Set ℝ)
    (t₀ zOut : ℝ) (Δ : Jet1 q → Fin l → ℝ) (Δ_BC : Jet1 q → Fin m → ℝ)
    (hOut : Jet1 q → ℝ) (Adm : (ℝ × ℝ → Fin q → ℝ) → Prop)
    (x₀ : ↥Ω → Fin q → ℝ) (y : ↥J → ℝ) :
    IsPdeBoundaryTraj U B W Ω J t₀ zOut Δ Δ_BC hOut Adm x₀ y ↔
      ∃ γ : ℝ × ℝ → Fin q → ℝ,
        IsPdeBoundarySolution1 U B W Δ Δ_BC γ ∧ Adm γ ∧
          (∀ z : ↥Ω, γ (z.1, t₀) = x₀ z) ∧ ∀ t : ↥J, hOut (jet1Lift γ (zOut, t.1)) = y t :=
  Iff.rfl

/-- Autonomous observability of a `C^∞` boundary-value PDE with point/jet output. -/
def IsPdeBoundaryObservable {q l m : ℕ} (U B W : Set (ℝ × ℝ)) (Ω J : Set ℝ)
    (t₀ zOut : ℝ) (Δ : Jet1 q → Fin l → ℝ) (Δ_BC : Jet1 q → Fin m → ℝ)
    (hOut : Jet1 q → ℝ) (Adm : (ℝ × ℝ → Fin q → ℝ) → Prop) : Prop :=
  IsAutonomousObservable (IsPdeBoundaryTraj U B W Ω J t₀ zOut Δ Δ_BC hOut Adm)

/-- If two admissible `C^∞` PDE+BC solutions generate the same output trajectory and have distinct
initial profiles on `Ω`, and admissible solutions agreeing with either initial profile on `Ω` yield
the same output trajectory, then those initial profiles are indistinguishable and the PDE system is
not observable. -/
theorem not_isPdeBoundaryObservable_of_symmetry_family {q l m : ℕ}
    {U B W : Set (ℝ × ℝ)} {Ω J : Set ℝ} {t₀ zOut : ℝ}
    {Δ : Jet1 q → Fin l → ℝ} {Δ_BC : Jet1 q → Fin m → ℝ}
    {hOut : Jet1 q → ℝ} {Adm : (ℝ × ℝ → Fin q → ℝ) → Prop}
    {γ₁ γ₂ : ℝ × ℝ → Fin q → ℝ}
    (hsol₁ : IsPdeBoundarySolution1 U B W Δ Δ_BC γ₁) (hadm₁ : Adm γ₁)
    (hsol₂ : IsPdeBoundarySolution1 U B W Δ Δ_BC γ₂) (hadm₂ : Adm γ₂)
    (huniq₁ : ∀ η, IsPdeBoundarySolution1 U B W Δ Δ_BC η → Adm η →
      (∀ z ∈ Ω, γ₁ (z, t₀) = η (z, t₀)) →
      ∀ t ∈ J, hOut (jet1Lift γ₁ (zOut, t)) = hOut (jet1Lift η (zOut, t)))
    (huniq₂ : ∀ η, IsPdeBoundarySolution1 U B W Δ Δ_BC η → Adm η →
      (∀ z ∈ Ω, γ₂ (z, t₀) = η (z, t₀)) →
      ∀ t ∈ J, hOut (jet1Lift γ₂ (zOut, t)) = hOut (jet1Lift η (zOut, t)))
    (hout : ∀ t ∈ J, hOut (jet1Lift γ₁ (zOut, t)) = hOut (jet1Lift γ₂ (zOut, t)))
    (hne : ∃ z ∈ Ω, γ₁ (z, t₀) ≠ γ₂ (z, t₀)) :
    IsAutonomousIndistinguishable (IsPdeBoundaryTraj U B W Ω J t₀ zOut Δ Δ_BC hOut Adm)
      (fun z : ↥Ω ↦ γ₁ (z.1, t₀)) (fun z : ↥Ω ↦ γ₂ (z.1, t₀)) ∧
      ¬ IsPdeBoundaryObservable U B W Ω J t₀ zOut Δ Δ_BC hOut Adm := by
  let x₁ : ↥Ω → Fin q → ℝ := fun z ↦ γ₁ (z.1, t₀)
  let x₂ : ↥Ω → Fin q → ℝ := fun z ↦ γ₂ (z.1, t₀)
  let y₀ : ↥J → ℝ := fun t ↦ hOut (jet1Lift γ₁ (zOut, t.1))
  have hxne : x₁ ≠ x₂ := by
    intro heq
    obtain ⟨z, hz, hz_ne⟩ := hne
    exact hz_ne (congrFun heq ⟨z, hz⟩)
  have h1 : IsPdeBoundaryTraj U B W Ω J t₀ zOut Δ Δ_BC hOut Adm x₁ y₀ :=
    ⟨γ₁, hsol₁, hadm₁, fun _z ↦ rfl, fun _t ↦ rfl⟩
  have h2 : IsPdeBoundaryTraj U B W Ω J t₀ zOut Δ Δ_BC hOut Adm x₂ y₀ :=
    ⟨γ₂, hsol₂, hadm₂, fun _z ↦ rfl, fun t ↦ (hout t.1 t.2).symm⟩
  have hind : IsAutonomousIndistinguishable
      (IsPdeBoundaryTraj U B W Ω J t₀ zOut Δ Δ_BC hOut Adm) x₁ x₂ := by
    rw [isAutonomousIndistinguishable_iff]
    refine ⟨⟨y₀, h1, h2⟩, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    obtain ⟨η₁, hη₁, hadm_η₁, hinit₁, hout₁⟩ := hy₁
    obtain ⟨η₂, hη₂, hadm_η₂, hinit₂, hout₂⟩ := hy₂
    ext t
    rw [← hout₁ t, ← hout₂ t]
    have h₁eq : hOut (jet1Lift η₁ (zOut, t.1)) = hOut (jet1Lift γ₁ (zOut, t.1)) :=
      (huniq₁ η₁ hη₁ hadm_η₁ (fun z hz ↦ (hinit₁ ⟨z, hz⟩).symm) t.1 t.2).symm
    have h₂eq : hOut (jet1Lift η₂ (zOut, t.1)) = hOut (jet1Lift γ₂ (zOut, t.1)) :=
      (huniq₂ η₂ hη₂ hadm_η₂ (fun z hz ↦ (hinit₂ ⟨z, hz⟩).symm) t.1 t.2).symm
    exact h₁eq.trans ((hout t.1 t.2).trans h₂eq.symm)
  exact ⟨hind, fun hobs ↦ hobs ⟨x₁, x₂, hxne, hind⟩⟩

/-! ### 2. Concrete Example PDE, Boundary Condition, and Output -/

/-- PDE residual `Δ(j¹ x) = x_t - (x + 1) x_z` for the nonlinear transport example. -/
def exampleDelta : Jet1 1 → Fin 1 → ℝ :=
  fun j _ν ↦ j.xt 0 - (j.x 0 + 1) * j.xz 0

/-- Boundary residual `Δ_BC(j¹ x) = x` evaluated at the boundary `z = 1`. -/
def exampleDeltaBC : Jet1 1 → Fin 1 → ℝ :=
  fun j _ν ↦ j.x 0

/-- Point output functional `h_out(j¹ x) = x_z / x` (evaluated at `z = 0`). -/
noncomputable def exampleOutput (j : Jet1 1) : ℝ :=
  j.xz 0 / j.x 0

/-- Evaluation formula for `exampleDelta`. -/
@[simp, grind =]
theorem exampleDelta_apply (j : Jet1 1) (ν : Fin 1) :
    exampleDelta j ν = j.xt 0 - (j.x 0 + 1) * j.xz 0 :=
  rfl

/-- Definitional unfolding of `exampleDelta`. -/
theorem exampleDelta_def :
    exampleDelta = fun (j : Jet1 1) (_ν : Fin 1) ↦ j.xt 0 - (j.x 0 + 1) * j.xz 0 :=
  rfl

/-- Evaluation formula for `exampleDeltaBC`. -/
@[simp, grind =]
theorem exampleDeltaBC_apply (j : Jet1 1) (ν : Fin 1) :
    exampleDeltaBC j ν = j.x 0 :=
  rfl

/-- Definitional unfolding of `exampleDeltaBC`. -/
theorem exampleDeltaBC_def :
    exampleDeltaBC = fun (j : Jet1 1) (_ν : Fin 1) ↦ j.x 0 :=
  rfl

/-- Evaluation formula for `exampleOutput`. -/
@[simp, grind =]
theorem exampleOutput_apply (j : Jet1 1) :
    exampleOutput j = j.xz 0 / j.x 0 :=
  rfl

/-- Definitional unfolding of `exampleOutput`. -/
theorem exampleOutput_def :
    exampleOutput = fun (j : Jet1 1) ↦ j.xz 0 / j.x 0 :=
  rfl

private def jet1ZCLM : Jet1 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private def jet1X0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private def jet1Xz0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

private def jet1Xt0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

private lemma jet1ZCLM_apply (w : Jet1 1) : jet1ZCLM w = w.z := rfl
private lemma jet1X0CLM_apply (w : Jet1 1) : jet1X0CLM w = w.x 0 := rfl
private lemma jet1Xz0CLM_apply (w : Jet1 1) : jet1Xz0CLM w = w.xz 0 := rfl
private lemma jet1Xt0CLM_apply (w : Jet1 1) : jet1Xt0CLM w = w.xt 0 := rfl

private lemma exampleDelta_jet1Lift (γ : ℝ × ℝ → Fin 1 → ℝ) (p : ℝ × ℝ) :
    exampleDelta (jet1Lift γ p) 0 = partialSnd γ p 0 - (γ p 0 + 1) * partialFst γ p 0 :=
  rfl

private lemma exampleOutput_jet1Lift (γ : ℝ × ℝ → Fin 1 → ℝ) (p : ℝ × ℝ) :
    exampleOutput (jet1Lift γ p) = partialFst γ p 0 / γ p 0 :=
  rfl

private lemma pdeEvolutionaryForm_eq (v : PdeVectorField 1) :
    evolutionaryForm v = v.toGen1.evolutionaryForm :=
  rfl

private lemma jet1CLM_basis :
    jet1ZCLM (Jet1.basisX 0) = 0 ∧ jet1ZCLM (Jet1.basisXz 0) = 0 ∧
      jet1ZCLM (Jet1.basisXt 0) = 0 ∧
    jet1X0CLM (Jet1.basisX 0) = 1 ∧ jet1X0CLM (Jet1.basisXz 0) = 0 ∧
      jet1X0CLM (Jet1.basisXt 0) = 0 ∧
    jet1Xz0CLM (Jet1.basisX 0) = 0 ∧ jet1Xz0CLM (Jet1.basisXz 0) = 1 ∧
      jet1Xz0CLM (Jet1.basisXt 0) = 0 ∧
    jet1Xt0CLM (Jet1.basisX 0) = 0 ∧ jet1Xt0CLM (Jet1.basisXz 0) = 0 ∧
      jet1Xt0CLM (Jet1.basisXt 0) = 1 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩ <;>
    exact @Pi.single_eq_same (Fin 1) (fun _ ↦ ℝ) _ _ 0 1

private lemma hasFDerivAt_exampleDelta (j : Jet1 1) :
    HasFDerivAt exampleDelta
      (ContinuousLinearMap.pi fun _ν : Fin 1 ↦
        jet1Xt0CLM - ((j.x 0 + 1) • jet1Xz0CLM + j.xz 0 • jet1X0CLM)) j := by
  refine hasFDerivAt_pi.mpr fun ν ↦ ?_
  fin_cases ν
  have hfn : (fun p : Jet1 1 ↦ exampleDelta p 0) =
      fun p : Jet1 1 ↦ jet1Xt0CLM p - (jet1X0CLM p + 1) * jet1Xz0CLM p := by
    ext p
    simp [jet1Xt0CLM_apply, jet1X0CLM_apply, jet1Xz0CLM_apply]
  change HasFDerivAt (fun p : Jet1 1 ↦ exampleDelta p 0) _ j
  rw [hfn]
  have hd := (jet1Xt0CLM.hasFDerivAt (x := j)).sub
    (((jet1X0CLM.hasFDerivAt (x := j)).add (hasFDerivAt_const 1 j)).mul
      (jet1Xz0CLM.hasFDerivAt (x := j)))
  convert hd using 1
  apply ContinuousLinearMap.ext; intro w
  simp [jet1X0CLM_apply, jet1Xz0CLM_apply, jet1Xt0CLM_apply]

private lemma differentiableAt_exampleDelta (j : Jet1 1) :
    DifferentiableAt ℝ exampleDelta j :=
  (hasFDerivAt_exampleDelta j).differentiableAt

private lemma fderiv_exampleDelta_basisX (j : Jet1 1) :
    fderiv ℝ exampleDelta j (Jet1.basisX 0) 0 = -j.xz 0 := by
  rw [(hasFDerivAt_exampleDelta j).fderiv]
  simp [jet1CLM_basis]

private lemma fderiv_exampleDelta_basisXz (j : Jet1 1) :
    fderiv ℝ exampleDelta j (Jet1.basisXz 0) 0 = -(j.x 0 + 1) := by
  rw [(hasFDerivAt_exampleDelta j).fderiv]
  simp [jet1CLM_basis]

private lemma fderiv_exampleDelta_basisXt (j : Jet1 1) :
    fderiv ℝ exampleDelta j (Jet1.basisXt 0) 0 = 1 := by
  rw [(hasFDerivAt_exampleDelta j).fderiv]
  simp [jet1CLM_basis]

private lemma hasFDerivAt_exampleDeltaBC (j : Jet1 1) :
    HasFDerivAt exampleDeltaBC (ContinuousLinearMap.pi fun _ν : Fin 1 ↦ jet1X0CLM) j :=
  hasFDerivAt_pi.mpr fun _ν ↦ jet1X0CLM.hasFDerivAt

private lemma differentiableAt_exampleDeltaBC (j : Jet1 1) :
    DifferentiableAt ℝ exampleDeltaBC j :=
  (hasFDerivAt_exampleDeltaBC j).differentiableAt

private lemma hasFDerivAt_exampleOutput {j : Jet1 1} (hx : j.x 0 ≠ 0) :
    HasFDerivAt exampleOutput
      ((j.x 0)⁻¹ • jet1Xz0CLM - (j.xz 0 / j.x 0 ^ 2) • jet1X0CLM) j := by
  have hinv_eq : (-ContinuousLinearMap.mulLeftRight ℝ ℝ (j.x 0)⁻¹ (j.x 0)⁻¹).comp jet1X0CLM =
      -(j.x 0 ^ 2)⁻¹ • jet1X0CLM := by
    apply ContinuousLinearMap.ext; intro w
    simp [ContinuousLinearMap.mulLeftRight_apply, jet1X0CLM_apply]
    field_simp [hx]
  have hinv : HasFDerivAt (fun p : Jet1 1 ↦ (jet1X0CLM p)⁻¹)
      (-(j.x 0 ^ 2)⁻¹ • jet1X0CLM) j := by
    rw [← hinv_eq]
    exact (hasFDerivAt_inv' hx).comp j (jet1X0CLM.hasFDerivAt (x := j))
  have hmul := (jet1Xz0CLM.hasFDerivAt (x := j)).mul hinv
  have hfun : (⇑jet1Xz0CLM * fun p : Jet1 1 ↦ (jet1X0CLM p)⁻¹) = exampleOutput := by
    ext p
    simp [jet1Xz0CLM_apply, jet1X0CLM_apply, div_eq_mul_inv]
  have hder : jet1Xz0CLM j • -(j.x 0 ^ 2)⁻¹ • jet1X0CLM + (jet1X0CLM j)⁻¹ • jet1Xz0CLM =
      (j.x 0)⁻¹ • jet1Xz0CLM - (j.xz 0 / j.x 0 ^ 2) • jet1X0CLM := by
    apply ContinuousLinearMap.ext; intro w
    simp [jet1X0CLM_apply, jet1Xz0CLM_apply]
    field_simp [hx]
    ring
  rw [hfun, hder] at hmul
  exact hmul

private lemma fderiv_exampleOutput_basisX {j : Jet1 1} (hx : j.x 0 ≠ 0) :
    fderiv ℝ exampleOutput j (Jet1.basisX 0) = -(j.xz 0 / j.x 0 ^ 2) := by
  rw [(hasFDerivAt_exampleOutput hx).fderiv]
  simp [jet1CLM_basis]

private lemma fderiv_exampleOutput_basisXz {j : Jet1 1} (hx : j.x 0 ≠ 0) :
    fderiv ℝ exampleOutput j (Jet1.basisXz 0) = (j.x 0)⁻¹ := by
  rw [(hasFDerivAt_exampleOutput hx).fderiv]
  simp [jet1CLM_basis]

private lemma fderiv_exampleOutput_basisXt {j : Jet1 1} (hx : j.x 0 ≠ 0) :
    fderiv ℝ exampleOutput j (Jet1.basisXt 0) = 0 := by
  rw [(hasFDerivAt_exampleOutput hx).fderiv]
  simp [jet1CLM_basis]

private lemma differentiableAt_exampleOutput {j : Jet1 1} (hx : j.x 0 ≠ 0) :
    DifferentiableAt ℝ exampleOutput j :=
  (hasFDerivAt_exampleOutput hx).differentiableAt

/-- `exampleDelta` has full-rank Jacobian everywhere on `Jet1 1`. -/
theorem exampleDelta_hasFullRankJacobian1 : HasFullRankJacobian1 exampleDelta := by
  simpa [exampleDelta_def] using wavePde_hasFullRankJacobian1

/-- `exampleDeltaBC` has full-rank Jacobian everywhere on `Jet1 1`. -/
theorem exampleDeltaBC_hasFullRankJacobian1 : HasFullRankJacobian1 exampleDeltaBC := by
  refine hasFullRankJacobianOn1_finOne (fun j _hj _h0 ↦ differentiableAt_exampleDeltaBC j)
    fun j _hj _h0 ↦ ⟨Jet1.basisX 0, ?_⟩
  rw [(hasFDerivAt_exampleDeltaBC j).fderiv]
  simp [jet1CLM_basis]

/-! ### 3. Nonexistence of Vertical Classical Symmetries -/

private noncomputable def linCharSol (z₀ t₀ x₀ p : ℝ) (q : ℝ × ℝ) : Fin 1 → ℝ :=
  fun _ν ↦ (x₀ + p * (q.1 - z₀ + q.2 - t₀)) / (1 - p * (q.2 - t₀))

private lemma linCharSol_contDiffOn {z₀ t₀ x₀ p : ℝ} {U : Set (ℝ × ℝ)}
    (hden : ∀ q ∈ U, 1 - p * (q.2 - t₀) ≠ 0) :
    ContDiffOn ℝ ⊤ (linCharSol z₀ t₀ x₀ p) U := by
  refine contDiffOn_pi.mpr fun _ν ↦ ContDiffOn.div ?_ ?_ hden
  · exact contDiffOn_const.add
      (contDiffOn_const.mul
        (((contDiffOn_fst.sub contDiffOn_const).add contDiffOn_snd).sub contDiffOn_const))
  · exact contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_snd.sub contDiffOn_const))

private lemma linCharSol_partials {z₀ t₀ x₀ p : ℝ} {q : ℝ × ℝ}
    (hden : 1 - p * (q.2 - t₀) ≠ 0) :
    partialFst (linCharSol z₀ t₀ x₀ p) q 0 = p / (1 - p * (q.2 - t₀)) ∧
      partialSnd (linCharSol z₀ t₀ x₀ p) q 0 =
        (linCharSol z₀ t₀ x₀ p q 0 + 1) * (p / (1 - p * (q.2 - t₀))) := by
  have hfst : HasDerivAt (fun z : ℝ ↦ linCharSol z₀ t₀ x₀ p (z, q.2))
      (fun _ν ↦ p / (1 - p * (q.2 - t₀))) q.1 := by
    refine hasDerivAt_pi.mpr fun _ν ↦ ?_
    have hnum : HasDerivAt (fun z : ℝ ↦ x₀ + p * (z - z₀ + q.2 - t₀)) p q.1 := by
      have hz : HasDerivAt (fun z : ℝ ↦ z - z₀ + q.2 - t₀) 1 q.1 := by
        simpa using (((hasDerivAt_id q.1).sub_const z₀).add_const q.2).sub_const t₀
      have hm : HasDerivAt (fun z : ℝ ↦ x₀ + p * (z - z₀ + q.2 - t₀)) (0 + p * 1) q.1 :=
        (hasDerivAt_const q.1 x₀).add ((hasDerivAt_const q.1 p).mul hz |>.congr_deriv (by ring))
      simpa using hm
    exact hnum.div_const (1 - p * (q.2 - t₀))
  have hsnd : HasDerivAt (fun t : ℝ ↦ linCharSol z₀ t₀ x₀ p (q.1, t))
      (fun _ν ↦ (linCharSol z₀ t₀ x₀ p q 0 + 1) * (p / (1 - p * (q.2 - t₀)))) q.2 := by
    refine hasDerivAt_pi.mpr fun _ν ↦ ?_
    have hnum : HasDerivAt (fun t : ℝ ↦ x₀ + p * (q.1 - z₀ + t - t₀)) p q.2 := by
      have ht : HasDerivAt (fun t : ℝ ↦ q.1 - z₀ + t - t₀) 1 q.2 := by
        simpa using (((hasDerivAt_id q.2).const_add (q.1 - z₀)).sub_const t₀)
      have hm : HasDerivAt (fun t : ℝ ↦ x₀ + p * (q.1 - z₀ + t - t₀)) (0 + p * 1) q.2 :=
        (hasDerivAt_const q.2 x₀).add ((hasDerivAt_const q.2 p).mul ht |>.congr_deriv (by ring))
      simpa using hm
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - p * (t - t₀)) (-p) q.2 := by
      have ht := ((hasDerivAt_id q.2).sub_const t₀).const_mul p
      simpa using ht.const_sub 1
    refine (hnum.div hd hden).congr_deriv ?_
    dsimp only [linCharSol]
    field_simp [hden]
    ring
  rw [partialFst_def, partialSnd_def, hfst.deriv, hsnd.deriv]
  exact ⟨rfl, rfl⟩

private lemma linCharSol_isSmoothPdeSolution1 {z₀ t₀ x₀ p : ℝ} {U : Set (ℝ × ℝ)}
    (hden : ∀ q ∈ U, 1 - p * (q.2 - t₀) ≠ 0) :
    IsSmoothPdeSolution1 U exampleDelta (linCharSol z₀ t₀ x₀ p) := by
  refine ⟨(linCharSol_contDiffOn hden).of_le le_top, fun q hq ↦ ?_⟩
  obtain ⟨hfst, hsnd⟩ := linCharSol_partials (z₀ := z₀) (t₀ := t₀) (x₀ := x₀) (hden q hq)
  ext ν; fin_cases ν; dsimp
  rw [jet1Lift_x, jet1Lift_xz, jet1Lift_xt, hfst, hsnd]; ring

private lemma lieDeriv1Gen_vertical_exampleDelta {v : PdeVectorField 1} (hv : v.IsVertical)
    {j : Jet2 1} (hsol : exampleDelta (jet2ToJet1 j) = 0) :
    lieDeriv1Gen v.toGen1 exampleDelta j 0 =
      fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisT 1) 0 -
        ((jet2ToJet1 j).x 0 + 1) * fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisZ 1) 0 -
        (jet2ToJet1 j).xz 0 * v.vx (jet2ToJet0 j) 0 := by
  have hvgen : v.toGen1.IsVertical :=
    ⟨by funext p; simp [hv.1], by funext p; simp [hv.2]⟩
  have hD : (jet2ToJet1 j).xt 0 = ((jet2ToJet1 j).x 0 + 1) * (jet2ToJet1 j).xz 0 :=
    sub_eq_zero.mp (congrFun hsol 0)
  have hz_sum : totalDz1 v.vx (jet2ToJet1 j) 0 =
      fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisZ 1) 0 +
        (jet2ToJet1 j).xz 0 * fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisX 0) 0 := by
    simpa [Fin.sum_univ_one] using congrFun (totalDz1_eq_sum v.vx (jet2ToJet1 j)) 0
  have ht_sum : totalDt1 v.vx (jet2ToJet1 j) 0 =
      fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisT 1) 0 +
        (jet2ToJet1 j).xt 0 * fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisX 0) 0 := by
    simpa [Fin.sum_univ_one] using congrFun (totalDt1_eq_sum v.vx (jet2ToJet1 j)) 0
  have hpxz : v.toGen1.prolong1Vxz j 0 = totalDz1 v.vx (jet2ToJet1 j) 0 := by
    rw [Gen1VectorField.prolong1Vxz_of_isVertical hvgen]
    exact congrFun (totalDz2_comp_jet1ToJet0 v.vx j) 0
  have hpxt : v.toGen1.prolong1Vxt j 0 = totalDt1 v.vx (jet2ToJet1 j) 0 := by
    rw [Gen1VectorField.prolong1Vxt_of_isVertical hvgen]
    exact congrFun (totalDt2_comp_jet1ToJet0 v.vx j) 0
  have hsum := congrFun (lieDeriv1Gen_eq_sum v.toGen1 exampleDelta j) 0
  simp only [hvgen.1, hvgen.2, Pi.zero_apply, zero_smul, Fin.sum_univ_one,
    PdeVectorField.toGen1_vx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    zero_add, add_zero] at hsum
  rw [fderiv_exampleDelta_basisX, fderiv_exampleDelta_basisXz, fderiv_exampleDelta_basisXt] at hsum
  rw [hpxz, hpxt, hz_sum, ht_sum, hD] at hsum
  rw [hsum]
  change v.vx (jet2ToJet0 j) 0 * -(jet2ToJet1 j).xz 0 +
      (fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisZ 1) 0 +
        (jet2ToJet1 j).xz 0 * fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisX 0) 0) *
        -((jet2ToJet1 j).x 0 + 1) +
      (fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisT 1) 0 +
        ((jet2ToJet1 j).x 0 + 1) * (jet2ToJet1 j).xz 0 *
          fderiv ℝ v.vx (jet2ToJet0 j) (Jet0.basisX 0) 0) * 1 = _
  ring

/-- On any open domain `U` with `|t - t₀| < 1` around `(z₀, t₀) ∈ U`, a vertical classical
symmetry of `exampleDelta` vanishes at `(z₀, t₀, x₀)`. -/
theorem vertical_classical_symmetry_vanishes_on_bounded {U : Set (ℝ × ℝ)}
    {z₀ t₀ x₀ : ℝ} (hz₀t₀ : (z₀, t₀) ∈ U) (hbound : ∀ q ∈ U, |q.2 - t₀| < 1)
    {v : PdeVectorField 1} (hv : v.IsVertical)
    (hsym : IsPdeInfSymmetryOn1 U v.toGen1 exampleDelta) :
    v.vx (z₀, t₀, fun _ν ↦ x₀) = 0 := by
  have heval : ∀ p : ℝ, (∀ q ∈ U, 1 - p * (q.2 - t₀) ≠ 0) →
      fderiv ℝ v.vx (z₀, t₀, fun _ν ↦ x₀) (Jet0.basisT 1) 0 -
        (x₀ + 1) * fderiv ℝ v.vx (z₀, t₀, fun _ν ↦ x₀) (Jet0.basisZ 1) 0 -
        p * v.vx (z₀, t₀, fun _ν ↦ x₀) 0 = 0 := by
    intro p hden
    have hsol := linCharSol_isSmoothPdeSolution1 (z₀ := z₀) (t₀ := t₀) (x₀ := x₀) (p := p) hden
    have hlie := congrFun (hsym (linCharSol z₀ t₀ x₀ p) hsol (z₀, t₀) hz₀t₀) 0
    have hden0 : 1 - p * (t₀ - t₀) ≠ 0 := hden (z₀, t₀) hz₀t₀
    obtain ⟨hfst, _hsnd⟩ := linCharSol_partials (z₀ := z₀) (t₀ := t₀) (x₀ := x₀)
      (q := (z₀, t₀)) hden0
    have hval0 : linCharSol z₀ t₀ x₀ p (z₀, t₀) = fun _ν ↦ x₀ := by
      ext ν
      simp [linCharSol]
    have hfst0 : partialFst (linCharSol z₀ t₀ x₀ p) (z₀, t₀) 0 = p := by
      simpa using hfst
    have hj0 : jet2ToJet0 (jet2Lift (linCharSol z₀ t₀ x₀ p) (z₀, t₀)) = (z₀, t₀, fun _ν ↦ x₀) := by
      rw [jet2ToJet0_jet2Lift, jet0Lift_def, hval0]
    have hj1x : (jet2ToJet1 (jet2Lift (linCharSol z₀ t₀ x₀ p) (z₀, t₀))).x 0 = x₀ := by
      rw [jet2ToJet1_jet2Lift, jet1Lift_x, hval0]
    have hj1xz : (jet2ToJet1 (jet2Lift (linCharSol z₀ t₀ x₀ p) (z₀, t₀))).xz 0 = p := by
      rw [jet2ToJet1_jet2Lift, jet1Lift_xz, hfst0]
    have hsol0 : exampleDelta (jet2ToJet1 (jet2Lift (linCharSol z₀ t₀ x₀ p) (z₀, t₀))) = 0 := by
      rw [jet2ToJet1_jet2Lift]
      exact hsol.2 (z₀, t₀) hz₀t₀
    have hvert := lieDeriv1Gen_vertical_exampleDelta hv hsol0
    rw [hlie, hj0, hj1x, hj1xz] at hvert
    exact hvert.symm
  have h0 := heval 0 (fun _q _hq ↦ by norm_num)
  have h1 := heval 1 (fun q hq ↦ by
    have hlt := (abs_lt.1 (hbound q hq)).2
    linarith)
  have hvx0 : v.vx (z₀, t₀, fun _ν ↦ x₀) 0 = 0 := by linarith
  ext ν
  fin_cases ν
  exact hvx0

/-- The transport PDE `exampleDelta` admits no nontrivial vertical classical symmetry on all open
planar domains. -/
theorem no_nontrivial_vertical_classical_symmetry {v : PdeVectorField 1} (hv : v.IsVertical)
    (hsym : IsPdeInfSymmetry1 v.toGen1 exampleDelta) :
    v = ⟨0, 0, 0⟩ := by
  ext j ν
  · exact congrFun hv.1 j
  · exact congrFun hv.2 j
  · rcases j with ⟨z₀, t₀, x⟩
    let U : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo (t₀ - 1 / 2) (t₀ + 1 / 2)
    have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
    have hz₀t₀ : (z₀, t₀) ∈ U := ⟨trivial, by linarith, by linarith⟩
    have hbound : ∀ q ∈ U, |q.2 - t₀| < 1 := fun q hq ↦ abs_lt.2
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hx_eq : (fun _ν : Fin 1 ↦ x 0) = x := by
      ext μ
      fin_cases μ
      rfl
    have hzero := vertical_classical_symmetry_vanishes_on_bounded (U := U) (x₀ := x 0) hz₀t₀ hbound
      hv (hsym U hU)
    have hzero' := congrFun hzero ν
    simpa [hx_eq] using hzero'

/-- On the transport PDE domain `Ioo 0 1 ×ˢ Ioo (-1 / 16) (1 / 16)`, any vertical classical
symmetry of the PDE with boundary condition vanishes identically on the domain. -/
theorem no_nontrivial_vertical_classical_symmetry_exampleDom {B W : Set (ℝ × ℝ)}
    {v : PdeVectorField 1} (hv : v.IsVertical)
    (hsym : IsPdeWithBcInfSymmetry1
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 / 16 : ℝ) (1 / 16)) B W v.toGen1 exampleDelta exampleDeltaBC) :
    ∀ j : Jet0 1, j.z ∈ Ioo (0 : ℝ) 1 → j.t ∈ Ioo (-1 / 16 : ℝ) (1 / 16) → v.vx j = 0 := by
  rintro ⟨z₀, t₀, x⟩ hz₀ ht₀
  have hbound : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 / 16 : ℝ) (1 / 16), |q.2 - t₀| < 1 := fun q hq ↦
    abs_lt.2 ⟨by linarith [hq.2.1, ht₀.2], by linarith [hq.2.2, ht₀.1]⟩
  have hx_eq : (fun _ν : Fin 1 ↦ x 0) = x := by
    ext μ
    fin_cases μ
    rfl
  have hzero := vertical_classical_symmetry_vanishes_on_bounded
    (U := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 / 16 : ℝ) (1 / 16)) (z₀ := z₀) (t₀ := t₀) (x₀ := x 0)
    ⟨hz₀, ht₀⟩ hbound hv hsym.1
  simpa [hx_eq] using hzero

/-! ### 4. Candidate Non-Vertical Symmetry `v` and Lie Derivative Identities -/

/-- Candidate non-vertical classical symmetry `v = z x ∂_z + (x + 1) x ∂_x` for the transport
PDE `x_t = (x + 1) x_z`. -/
def exampleVecField : PdeVectorField 1 where
  vz := fun j ↦ j.z * j.x 0
  vt := 0
  vx := fun j _ν ↦ (j.x 0 + 1) * j.x 0

/-- Component `v_z` of `exampleVecField`. -/
@[simp, grind =]
theorem exampleVecField_vz (j : Jet0 1) :
    exampleVecField.vz j = j.z * j.x 0 :=
  rfl

/-- Component `v_t` of `exampleVecField`. -/
@[simp, grind =]
theorem exampleVecField_vt (j : Jet0 1) :
    exampleVecField.vt j = 0 :=
  rfl

/-- Component `v_x` of `exampleVecField`. -/
@[simp, grind =]
theorem exampleVecField_vx (j : Jet0 1) (ν : Fin 1) :
    exampleVecField.vx j ν = (j.x 0 + 1) * j.x 0 :=
  rfl

/-- Evolutionary characteristic `v_Q = (x + 1 - z x_z) x ∂_x` of `exampleVecField`. -/
theorem evolutionaryChar_exampleVecField (j : Jet1 1) :
    evolutionaryChar exampleVecField j 0 = (j.x 0 + 1 - j.z * j.xz 0) * j.x 0 := by
  rw [evolutionaryChar_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exampleVecField_vx, exampleVecField_vz,
    exampleVecField_vt, jet1ToJet0_z, jet1ToJet0_x]
  ring

private lemma hasFDerivAt_evolutionaryChar_exampleVecField (j : Jet1 1) :
    HasFDerivAt (evolutionaryChar exampleVecField)
      (ContinuousLinearMap.pi fun _ν : Fin 1 ↦
        (-j.xz 0 * j.x 0) • jet1ZCLM +
          (2 * j.x 0 + 1 - j.z * j.xz 0) • jet1X0CLM +
          (-j.z * j.x 0) • jet1Xz0CLM) j := by
  refine hasFDerivAt_pi.mpr fun ν ↦ ?_
  fin_cases ν
  change HasFDerivAt (fun p : Jet1 1 ↦ evolutionaryChar exampleVecField p 0) _ j
  have hfn : (fun p : Jet1 1 ↦ evolutionaryChar exampleVecField p 0) =
      fun p : Jet1 1 ↦ (jet1X0CLM p + 1 - jet1ZCLM p * jet1Xz0CLM p) * jet1X0CLM p := by
    ext p
    rw [evolutionaryChar_exampleVecField]
    simp [jet1X0CLM_apply, jet1ZCLM_apply, jet1Xz0CLM_apply]
  rw [hfn]
  have hf := (((jet1X0CLM.hasFDerivAt (x := j)).add (hasFDerivAt_const 1 j)).sub
    ((jet1ZCLM.hasFDerivAt (x := j)).mul (jet1Xz0CLM.hasFDerivAt (x := j)))).mul
    (jet1X0CLM.hasFDerivAt (x := j))
  convert hf using 1
  apply ContinuousLinearMap.ext; intro w
  simp [jet1ZCLM_apply, jet1X0CLM_apply, jet1Xz0CLM_apply]
  ring

private lemma totalDz2_evolutionaryChar_exampleVecField (j : Jet2 1) :
    totalDz2 (evolutionaryChar exampleVecField) j 0 =
      ((jet2ToJet1 j).x 0 + 1 - (jet2ToJet1 j).z * j.xz 0) * j.xz 0 -
        (jet2ToJet1 j).z * (jet2ToJet1 j).x 0 * j.xzz 0 := by
  rw [totalDz2_def, (hasFDerivAt_evolutionaryChar_exampleVecField (jet2ToJet1 j)).fderiv]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, smul_eq_mul,
    jet1ZCLM_apply, jet1X0CLM_apply, jet1Xz0CLM_apply, jet2ToJet1_xz]
  change (-j.xz 0 * (jet2ToJet1 j).x 0) * 1 +
      (2 * (jet2ToJet1 j).x 0 + 1 - (jet2ToJet1 j).z * j.xz 0) * j.xz 0 +
      (-(jet2ToJet1 j).z * (jet2ToJet1 j).x 0) * j.xzz 0 = _
  ring

private lemma totalDt2_evolutionaryChar_exampleVecField (j : Jet2 1) :
    totalDt2 (evolutionaryChar exampleVecField) j 0 =
      (2 * (jet2ToJet1 j).x 0 + 1 - (jet2ToJet1 j).z * j.xz 0) * j.xt 0 -
        (jet2ToJet1 j).z * (jet2ToJet1 j).x 0 * j.xzt 0 := by
  rw [totalDt2_def, (hasFDerivAt_evolutionaryChar_exampleVecField (jet2ToJet1 j)).fderiv]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, smul_eq_mul,
    jet1ZCLM_apply, jet1X0CLM_apply, jet1Xz0CLM_apply, jet2ToJet1_xz]
  change (-j.xz 0 * (jet2ToJet1 j).x 0) * 0 +
      (2 * (jet2ToJet1 j).x 0 + 1 - (jet2ToJet1 j).z * j.xz 0) * j.xt 0 +
      (-(jet2ToJet1 j).z * (jet2ToJet1 j).x 0) * j.xzt 0 = _
  ring

private lemma totalDz2_exampleDelta_scalar (j : Jet2 1) :
    totalDz2 (fun p ↦ exampleDelta p 0) j =
      j.xzt 0 - j.xz 0 ^ 2 - ((jet2ToJet1 j).x 0 + 1) * j.xzz 0 := by
  have hcomp := (ContinuousLinearMap.proj (0 : Fin 1)).hasFDerivAt.comp (jet2ToJet1 j)
    (hasFDerivAt_exampleDelta (jet2ToJet1 j))
  have hder : (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.pi fun _ν : Fin 1 ↦
      jet1Xt0CLM - (((jet2ToJet1 j).x 0 + 1) • jet1Xz0CLM +
        (jet2ToJet1 j).xz 0 • jet1X0CLM)) =
      jet1Xt0CLM - ((jet2ToJet1 j).x 0 + 1) • jet1Xz0CLM -
        (jet2ToJet1 j).xz 0 • jet1X0CLM := by
    apply ContinuousLinearMap.ext; intro w
    simp [jet1Xt0CLM_apply, jet1Xz0CLM_apply, jet1X0CLM_apply]
    ring
  rw [hder] at hcomp
  change HasFDerivAt (fun p : Jet1 1 ↦ exampleDelta p 0) _ (jet2ToJet1 j) at hcomp
  rw [totalDz2_def, hcomp.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, jet1Xt0CLM_apply, jet1Xz0CLM_apply,
    jet1X0CLM_apply, jet2ToJet1_xz]
  change j.xzt 0 - ((jet2ToJet1 j).x 0 + 1) * j.xzz 0 - j.xz 0 * j.xz 0 = _
  ring

private lemma totalDz2_exampleDelta_zero (j : Jet2 1) :
    totalDz2 exampleDelta j 0 = totalDz2 (fun p ↦ exampleDelta p 0) j := by
  rw [totalDz2_def, (hasFDerivAt_exampleDelta (jet2ToJet1 j)).fderiv, totalDz2_exampleDelta_scalar]
  simp only [ContinuousLinearMap.pi_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
    jet1Xt0CLM_apply, jet1Xz0CLM_apply, jet1X0CLM_apply, jet2ToJet1_xz]
  change j.xzt 0 - (((jet2ToJet1 j).x 0 + 1) * j.xzz 0 + j.xz 0 * j.xz 0) = _
  ring

/-- Prolonged Lie derivative of `exampleDelta` along the evolutionary form `v_Q`. -/
theorem lieDeriv1Gen_ev_exampleDelta (j : Jet2 1) :
    lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDelta j 0 =
      (2 * (jet2ToJet1 j).x 0 + 1 - (jet2ToJet1 j).z * j.xz 0) * exampleDelta (jet2ToJet1 j) 0 -
        (jet2ToJet1 j).z * (jet2ToJet1 j).x 0 * totalDz2 (fun p ↦ exampleDelta p 0) j := by
  have hv : exampleVecField.toGen1.evolutionaryForm.IsVertical :=
    Gen1VectorField.isVertical_evolutionaryForm exampleVecField.toGen1
  have hsum := congrFun (lieDeriv1Gen_eq_sum (evolutionaryForm exampleVecField) exampleDelta j) 0
  rw [pdeEvolutionaryForm_eq, Gen1VectorField.prolong1Vxz_of_isVertical hv,
    Gen1VectorField.prolong1Vxt_of_isVertical hv] at hsum
  simp only [hv.1, hv.2, Pi.zero_apply, zero_smul, Fin.sum_univ_one,
    Gen1VectorField.evolutionaryForm_vx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    zero_add, add_zero] at hsum
  rw [fderiv_exampleDelta_basisX, fderiv_exampleDelta_basisXz, fderiv_exampleDelta_basisXt] at hsum
  change lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDelta j 0 =
    evolutionaryChar exampleVecField (jet2ToJet1 j) 0 * -(jet2ToJet1 j).xz 0 +
      totalDz2 (evolutionaryChar exampleVecField) j 0 * -((jet2ToJet1 j).x 0 + 1) +
      totalDt2 (evolutionaryChar exampleVecField) j 0 * 1 at hsum
  rw [evolutionaryChar_exampleVecField, totalDz2_evolutionaryChar_exampleVecField,
    totalDt2_evolutionaryChar_exampleVecField] at hsum
  rw [hsum, totalDz2_exampleDelta_scalar, exampleDelta_apply, jet2ToJet1_xz, jet2ToJet1_xt]
  ring

private def jet0ZCLM : Jet0 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private def jet0X0CLM : Jet0 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- Prolonged Lie derivative of `exampleDelta` along `v = z x ∂_z + (x + 1) x ∂_x` on `Jet1 1`:
`L_{j¹(v)} Δ = (2 x + 1 - z x_z) Δ`. -/
theorem lieDeriv1_exampleVecField_exampleDelta (j : Jet1 1) :
    lieDeriv1 exampleVecField exampleDelta j 0 =
      (2 * j.x 0 + 1 - j.z * j.xz 0) * exampleDelta j 0 := by
  let p : Jet2 1 := (j.1, j.2.1, j.2.2.1, j.2.2.2.1, j.2.2.2.2, 0, 0, 0)
  have hp1 : jet2ToJet1 p = j := by rw [jet2ToJet1_apply]
  have hvz : DifferentiableAt ℝ exampleVecField.vz (jet2ToJet0 p) :=
    (jet0ZCLM.hasFDerivAt.mul jet0X0CLM.hasFDerivAt).differentiableAt
  have hvt : DifferentiableAt ℝ exampleVecField.vt (jet2ToJet0 p) :=
    differentiableAt_const (0 : ℝ)
  have hvx : DifferentiableAt ℝ exampleVecField.vx (jet2ToJet0 p) := by
    change DifferentiableAt ℝ (fun q : Jet0 1 ↦ fun _ν : Fin 1 ↦ (q.x 0 + 1) * q.x 0)
      (jet2ToJet0 p)
    refine differentiableAt_pi.mpr fun _ν ↦ ?_
    exact ((jet0X0CLM.hasFDerivAt.add (hasFDerivAt_const 1 (jet2ToJet0 p))).mul
      jet0X0CLM.hasFDerivAt).differentiableAt
  have hdec := congrFun (lieDeriv1_eq_lieDeriv1_ev_add exampleDelta hvz hvt hvx) 0
  rw [hp1] at hdec; rw [hdec]
  change lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDelta p 0 +
      exampleVecField.vz (jet2ToJet0 p) * totalDz2 exampleDelta p 0 +
      exampleVecField.vt (jet2ToJet0 p) * totalDt2 exampleDelta p 0 =
    (2 * j.x 0 + 1 - j.z * j.xz 0) * exampleDelta j 0
  rw [lieDeriv1Gen_ev_exampleDelta p, totalDz2_exampleDelta_zero p]
  simp only [hp1, exampleVecField_vz, exampleVecField_vt, zero_mul, add_zero]
  change (2 * j.x 0 + 1 - j.z * j.xz 0) * exampleDelta j 0 -
      j.z * j.x 0 * totalDz2 (fun q ↦ exampleDelta q 0) p +
      j.z * j.x 0 * totalDz2 (fun q ↦ exampleDelta q 0) p = _
  ring

/-- `exampleVecField` is an infinitesimal symmetry of `exampleDelta` on every set `U`. -/
theorem exampleVecField_isPdeInfSymmetryOn1 (U : Set (ℝ × ℝ)) :
    IsPdeInfSymmetryOn1 U exampleVecField.toGen1 exampleDelta := by
  intro γ hγ p hp; ext ν; fin_cases ν
  change lieDeriv1Gen exampleVecField.toGen1 exampleDelta (jet2Lift γ p) 0 = 0
  rw [lieDeriv1Gen_toGen1, jet2ToJet1_jet2Lift, lieDeriv1_exampleVecField_exampleDelta]
  have hsol : exampleDelta (jet1Lift γ p) 0 = 0 := congrFun (hγ.2 p hp) 0
  rw [hsol, mul_zero]

/-- `exampleVecField` is a classical infinitesimal symmetry of `exampleDelta`. -/
theorem exampleVecField_isPdeInfSymmetry1 :
    IsPdeInfSymmetry1 exampleVecField.toGen1 exampleDelta :=
  fun U _hU ↦ exampleVecField_isPdeInfSymmetryOn1 U

/-- The evolutionary form of `exampleVecField` is an infinitesimal symmetry of `exampleDelta` on
every open set `U`. -/
theorem exampleVecField_ev_isPdeInfSymmetryOn1 {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    IsPdeInfSymmetryOn1 U (evolutionaryForm exampleVecField) exampleDelta := by
  intro γ hγ p hp; ext ν; fin_cases ν
  change lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDelta (jet2Lift γ p) 0 = 0
  rw [lieDeriv1Gen_ev_exampleDelta]
  have hsol0 : exampleDelta (jet1Lift γ p) 0 = 0 := congrFun (hγ.2 p hp) 0
  have hdz : totalDz2 (fun q ↦ exampleDelta q 0) (jet2Lift γ p) = 0 := by
    have hd : DifferentiableAt ℝ (fun q : Jet1 1 ↦ exampleDelta q 0) (jet1Lift γ p) :=
      (differentiableAt_pi.mp (differentiableAt_exampleDelta (jet1Lift γ p))) 0
    exact totalDz2_comp_jet2Lift_eq_zero hU (hγ.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))
      (fun r hr ↦ congrFun (hγ.2 r hr) 0) hp hd
  rw [jet2ToJet1_jet2Lift, hsol0, hdz]; ring

/-- Lie derivative of `exampleDeltaBC` along the evolutionary form `v_Q`:
`L_{v_Q} Δ_BC = (x + 1 - z x_z) x`. -/
theorem lieDeriv1Gen_ev_exampleDeltaBC (j : Jet2 1) :
    lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDeltaBC j 0 =
      ((jet2ToJet1 j).x 0 + 1 - (jet2ToJet1 j).z * j.xz 0) * (jet2ToJet1 j).x 0 := by
  have hv : exampleVecField.toGen1.evolutionaryForm.IsVertical :=
    Gen1VectorField.isVertical_evolutionaryForm exampleVecField.toGen1
  have hsum := congrFun (lieDeriv1Gen_eq_sum (evolutionaryForm exampleVecField) exampleDeltaBC j) 0
  rw [pdeEvolutionaryForm_eq] at hsum
  rw [(hasFDerivAt_exampleDeltaBC (jet2ToJet1 j)).fderiv] at hsum
  simp only [hv.1, hv.2, Pi.zero_apply, zero_smul, Fin.sum_univ_one,
    Gen1VectorField.evolutionaryForm_vx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.pi_apply, jet1CLM_basis, mul_one, mul_zero, add_zero, zero_add] at hsum
  change lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDeltaBC j 0 =
    evolutionaryChar exampleVecField (jet2ToJet1 j) 0 at hsum
  rw [evolutionaryChar_exampleVecField, jet2ToJet1_xz] at hsum
  exact hsum

/-- Evaluation of `L_{v_Q} Δ_BC` at the boundary `z = 1`: `(x + 1 - x_z) x`. -/
theorem lieDeriv1Gen_ev_exampleDeltaBC_at_one {j : Jet2 1} (hz : (jet2ToJet1 j).z = 1) :
    lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDeltaBC j 0 =
      ((jet2ToJet1 j).x 0 + 1 - j.xz 0) * (jet2ToJet1 j).x 0 := by
  rw [lieDeriv1Gen_ev_exampleDeltaBC, hz, one_mul]

/-- `exampleVecField` satisfies the boundary-condition symmetry criterion for `exampleDeltaBC` on
arbitrary `(U, B, W)`. -/
theorem exampleVecField_isBcInfSymmetryOn1 (U B W : Set (ℝ × ℝ)) :
    IsBcInfSymmetryOn1 U B W exampleVecField.toGen1 exampleDelta exampleDeltaBC := by
  intro γ hγ p hp; ext ν; fin_cases ν
  change lieDeriv1Gen (evolutionaryForm exampleVecField) exampleDeltaBC (jet2Lift γ p) 0 = 0
  rw [lieDeriv1Gen_ev_exampleDeltaBC, jet2ToJet1_jet2Lift, jet1Lift_x]
  have hbc : γ p 0 = 0 := congrFun (hγ.2.2 p hp) 0
  rw [hbc, mul_zero]

/-- `exampleVecField` is an infinitesimal symmetry of the transport PDE with boundary condition. -/
theorem exampleVecField_isPdeWithBcInfSymmetry1 (U B W : Set (ℝ × ℝ)) :
    IsPdeWithBcInfSymmetry1 U B W exampleVecField.toGen1 exampleDelta exampleDeltaBC :=
  ⟨exampleVecField_isPdeInfSymmetryOn1 U, exampleVecField_isBcInfSymmetryOn1 U B W⟩

/-- Prolonged Lie derivative of the point output `x_z / x` along `j¹(v_Q)` away from `x = 0`:
`L_{j¹(v_Q)} (x_z / x) = -z x_{zz}`. -/
theorem lieDeriv1Gen_ev_exampleOutput {j : Jet2 1} (hx : (jet2ToJet1 j).x 0 ≠ 0) :
    lieDeriv1Gen (evolutionaryForm exampleVecField) exampleOutput j =
      -(jet2ToJet1 j).z * j.xzz 0 := by
  have hv : exampleVecField.toGen1.evolutionaryForm.IsVertical :=
    Gen1VectorField.isVertical_evolutionaryForm exampleVecField.toGen1
  have hsum := lieDeriv1Gen_eq_sum (evolutionaryForm exampleVecField) exampleOutput j
  rw [pdeEvolutionaryForm_eq, Gen1VectorField.prolong1Vxz_of_isVertical hv,
    Gen1VectorField.prolong1Vxt_of_isVertical hv] at hsum
  simp only [hv.1, hv.2, Pi.zero_apply, Fin.sum_univ_one,
    Gen1VectorField.evolutionaryForm_vx, smul_eq_mul, zero_mul, zero_add] at hsum
  rw [fderiv_exampleOutput_basisX hx, fderiv_exampleOutput_basisXz hx,
    fderiv_exampleOutput_basisXt hx] at hsum
  change lieDeriv1Gen (evolutionaryForm exampleVecField) exampleOutput j =
    evolutionaryChar exampleVecField (jet2ToJet1 j) 0 *
        -((jet2ToJet1 j).xz 0 / (jet2ToJet1 j).x 0 ^ 2) +
      totalDz2 (evolutionaryChar exampleVecField) j 0 * ((jet2ToJet1 j).x 0)⁻¹ +
      totalDt2 (evolutionaryChar exampleVecField) j 0 * 0 at hsum
  rw [evolutionaryChar_exampleVecField, totalDz2_evolutionaryChar_exampleVecField,
    jet2ToJet1_xz] at hsum
  rw [hsum]; field_simp [hx]; ring

/-- At `z = 0` (with `x ≠ 0`), the prolonged Lie derivative of the point output vanishes. -/
theorem lieDeriv1Gen_ev_exampleOutput_at_zero {j : Jet2 1} (hz : (jet2ToJet1 j).z = 0)
    (hx : (jet2ToJet1 j).x 0 ≠ 0) :
    lieDeriv1Gen (evolutionaryForm exampleVecField) exampleOutput j = 0 := by
  rw [lieDeriv1Gen_ev_exampleOutput hx, hz, neg_zero, zero_mul]

/-! ### 5. Group Action, Uniqueness, and Unconditional Non-Observability -/

/-- Spatial domain `Ω = (0, 1)`. -/
noncomputable def exampleSpatialDom : Set ℝ :=
  Ioo 0 1

/-- Open ambient domain `(-1/2, 3/2) × (-1/16, 1/16)` containing `[0, 1] × {0}`. -/
noncomputable def exampleAmbientDom : Set (ℝ × ℝ) :=
  Ioo (-1 / 2) (3 / 2) ×ˢ Ioo (-1 / 16) (1 / 16)

/-- Interior space-time domain `(0, 1) × (-1/16, 1/16)` for the example PDE. -/
noncomputable def examplePdeDom : Set (ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo (-1 / 16) (1 / 16)

/-- Boundary strip `{1} × (-1/16, 1/16)` for `x(1, t) = 0`. -/
noncomputable def exampleBcDom : Set (ℝ × ℝ) :=
  {(1 : ℝ)} ×ˢ Ioo (-1 / 16) (1 / 16)

/-- Default observation time horizon `[0, 1/32] ⊆ (-1/16, 1/16)`. -/
noncomputable def exampleTimeHoriz : Set ℝ :=
  Icc 0 (1 / 32)

/-- 1-parameter family `γ_ε(z, t)` of `C^∞` solutions packaged into `Fin 1 → ℝ`. -/
noncomputable def exampleFamily (ε : ℝ) (p : ℝ × ℝ) : Fin 1 → ℝ :=
  fun _ν ↦ gammaSymm p.1 p.2 ε

/-- Evaluation formula for `exampleFamily`. -/
@[simp, grind =]
theorem exampleFamily_apply (ε : ℝ) (p : ℝ × ℝ) (ν : Fin 1) :
    exampleFamily ε p ν = gammaSymm p.1 p.2 ε :=
  rfl

/-- Definitional unfolding of `exampleFamily`. -/
theorem exampleFamily_def (ε : ℝ) :
    exampleFamily ε = fun (p : ℝ × ℝ) (_ν : Fin 1) ↦ gammaSymm p.1 p.2 ε :=
  rfl

private lemma partialFst_const_fin1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q (_ν : Fin 1) ↦ f q) p 0 = partialFst f p := by
  by_cases h : DifferentiableAt ℝ (fun z ↦ f (z, p.2)) p.1
  · have hp : HasDerivAt (fun z (_ν : Fin 1) ↦ f (z, p.2)) (fun _ν ↦ partialFst f p) p.1 :=
      hasDerivAt_pi.mpr fun _ν ↦ by simpa [partialFst_def] using h.hasDerivAt
    simpa [partialFst_def] using congrFun hp.deriv 0
  · have hpi : ¬ DifferentiableAt ℝ (fun z (_ν : Fin 1) ↦ f (z, p.2)) p.1 := fun hd ↦
      h ((differentiableAt_pi.mp hd) 0)
    rw [partialFst_def, partialFst_def, deriv_zero_of_not_differentiableAt h,
      deriv_zero_of_not_differentiableAt hpi]
    rfl

private lemma partialSnd_const_fin1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q (_ν : Fin 1) ↦ f q) p 0 = partialSnd f p := by
  by_cases h : DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2
  · have hp : HasDerivAt (fun t (_ν : Fin 1) ↦ f (p.1, t)) (fun _ν ↦ partialSnd f p) p.2 :=
      hasDerivAt_pi.mpr fun _ν ↦ by simpa [partialSnd_def] using h.hasDerivAt
    simpa [partialSnd_def] using congrFun hp.deriv 0
  · have hpi : ¬ DifferentiableAt ℝ (fun t (_ν : Fin 1) ↦ f (p.1, t)) p.2 := fun hd ↦
      h ((differentiableAt_pi.mp hd) 0)
    rw [partialSnd_def, partialSnd_def, deriv_zero_of_not_differentiableAt h,
      deriv_zero_of_not_differentiableAt hpi]
    rfl

/-- For `|ε| < 1/16`, `exampleFamily ε` is `C^∞` on `exampleAmbientDom`. -/
theorem contDiffOn_exampleFamily_slice {ε : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    ContDiffOn ℝ ∞ (exampleFamily ε) exampleAmbientDom :=
  contDiffOn_pi.mpr fun _ν ↦ contDiffOn_gammaSymm_slice hε

/-- For every `ε ∈ (-1/16, 1/16)`, `exampleFamily ε` is a `C^∞` solution of the transport PDE
`x_t = (x + 1) x_z` with boundary condition `x(1, t) = 0`. -/
theorem exampleFamily_isPdeBoundarySolution1 {ε : ℝ}
    (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    IsPdeBoundarySolution1 examplePdeDom exampleBcDom exampleAmbientDom
      exampleDelta exampleDeltaBC (exampleFamily ε) := by
  refine ⟨contDiffOn_exampleFamily_slice hε, ?_, ?_⟩
  · intro p hp
    have hbox : (p.1, p.2, ε) ∈ paramBox := mem_paramBox_iff.2
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2, hε⟩
    have hpde := gammaSymm_pde hbox
    ext ν; fin_cases ν; dsimp
    rw [jet1Lift_x, jet1Lift_xz, jet1Lift_xt]
    simp only [exampleFamily_def, partialFst_const_fin1, partialSnd_const_fin1]
    change partialSnd (fun q ↦ gammaSymm q.1 q.2 ε) (p.1, p.2) -
      (gammaSymm p.1 p.2 ε + 1) * partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (p.1, p.2) = 0
    rw [hpde, sub_self]
  · intro p hp
    have ht : |p.2| < 1 / 16 := abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩
    have hε' : |ε| < 1 / 16 := abs_lt.2 ⟨by linarith [hε.1], hε.2⟩
    ext ν; fin_cases ν; dsimp
    rw [jet1Lift_x, exampleFamily_apply, hp.1]
    exact gammaSymm_bc ht hε'

/-- `exampleFamily` solves the evolutionary Cauchy problem `∂_ε x = (x + 1 - z x_z) x` on
`paramBox`. -/
theorem exampleFamily_cauchy {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    HasDerivAt (fun e ↦ exampleFamily e (z, t) 0)
        (evolutionaryChar exampleVecField (jet1Lift (exampleFamily ε) (z, t)) 0) ε ∧
      deriv (fun e ↦ exampleFamily e (z, t) 0) ε =
        evolutionaryChar exampleVecField (jet1Lift (exampleFamily ε) (z, t)) 0 := by
  have hdiff : DifferentiableAt ℝ (fun e ↦ gammaSymm z t e) ε := by
    have hcd := contDiffOn_gammaSymm.contDiffAt (isOpen_paramBox.mem_nhds hp)
    have hcurve : HasDerivAt (fun e : ℝ ↦ (z, t, e)) (0, 0, 1) ε :=
      (hasDerivAt_const ε z).prodMk ((hasDerivAt_const ε t).prodMk (hasDerivAt_id ε))
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ε hcurve).differentiableAt
  have heq : deriv (fun e ↦ exampleFamily e (z, t) 0) ε =
      evolutionaryChar exampleVecField (jet1Lift (exampleFamily ε) (z, t)) 0 := by
    rw [evolutionaryChar_exampleVecField, jet1Lift_x, jet1Lift_xz]
    change deriv (fun e ↦ gammaSymm z t e) ε =
      (exampleFamily ε (z, t) 0 + 1 - z * partialFst (exampleFamily ε) (z, t) 0) *
        exampleFamily ε (z, t) 0
    simp only [exampleFamily_def, partialFst_const_fin1]
    exact gammaSymm_cauchy hp
  refine ⟨?_, heq⟩
  have hd : HasDerivAt (fun e ↦ exampleFamily e (z, t) 0)
      (deriv (fun e ↦ exampleFamily e (z, t) 0) ε) ε :=
    hdiff.hasDerivAt
  rwa [heq] at hd

/-- At `t = 0` and `ε = 0`, `exampleFamily 0 (z, 0) 0` recovers `baseProfile z`. -/
theorem exampleFamily_init {z : ℝ} (hz : z ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    exampleFamily 0 (z, 0) 0 = baseProfile z :=
  gammaSymm_init_zero hz

/-- At `z = 0`, `exampleFamily ε (0, t) 0` is strictly positive for `|t| < 1/16`, `|ε| < 1/16`. -/
theorem exampleFamily_zero_pos {t ε : ℝ} (ht : t ∈ Ioo (-1 / 16 : ℝ) (1 / 16))
    (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    0 < exampleFamily ε (0, t) 0 :=
  gammaSymm_zero_pos (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)
    (abs_lt.2 ⟨by linarith [hε.1], hε.2⟩)

/-- For all `t, ε ∈ (-1/16, 1/16)`, the point output `exampleOutput` is invariant under `ε`. -/
theorem exampleFamily_output_eq {t ε : ℝ} (ht : t ∈ Ioo (-1 / 16 : ℝ) (1 / 16))
    (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    exampleOutput (jet1Lift (exampleFamily ε) (0, t)) =
      exampleOutput (jet1Lift (exampleFamily 0) (0, t)) := by
  rw [exampleOutput_jet1Lift, exampleOutput_jet1Lift]
  simp only [exampleFamily_def, partialFst_const_fin1]
  exact gammaSymm_output_eq (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)
    (abs_lt.2 ⟨by linarith [hε.1], hε.2⟩)

/-- For any `ε ∈ (-1/16, 1/16)` with `ε ≠ 0`, `exampleFamily ε` and `exampleFamily 0` have
distinct initial profiles on `Ω = (0, 1)`. -/
theorem exampleFamily_init_ne {ε : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) (hne : ε ≠ 0) :
    ∃ z ∈ exampleSpatialDom, exampleFamily ε (z, 0) ≠ exampleFamily 0 (z, 0) := by
  obtain ⟨z, hz, hne_z⟩ := gammaSymm_init_ne hε hne
  exact ⟨z, hz, fun heq ↦ hne_z (congrFun heq 0)⟩

private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (heq : ∀ z ∈ Ioo (0 : ℝ) 1, f z = g z) :
    ∀ z ∈ Icc (0 : ℝ) 1, f z = g z := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    have hl : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT zero_lt_one)).trans
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have hev : f =ᶠ[𝓝[>] (0 : ℝ)] g := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx; exact heq x hx
    exact tendsto_nhds_unique (((hf 0 ⟨le_rfl, zero_le_one⟩).mono_left hl).congr' hev)
      ((hg 0 ⟨le_rfl, zero_le_one⟩).mono_left hl)
  · by_cases hz1 : z = 1
    · subst hz1
      have hl : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
        (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)).trans
          (nhdsWithin_mono 1 Ioo_subset_Icc_self)
      have hev : f =ᶠ[𝓝[<] (1 : ℝ)] g := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; exact heq x hx
      exact tendsto_nhds_unique (((hf 1 ⟨zero_le_one, le_rfl⟩).mono_left hl).congr' hev)
        ((hg 1 ⟨zero_le_one, le_rfl⟩).mono_left hl)
    · exact heq z ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hz1⟩

private lemma eq_zero_of_intervalIntegral_sq_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hint : (∫ z in (0 : ℝ)..1, f z ^ 2) = 0) :
    ∀ z ∈ Icc (0 : ℝ) 1, f z = 0 := by
  intro z₀ hz₀
  by_contra hne
  have hpos0 : 0 < f z₀ ^ 2 := sq_pos_iff.mpr hne
  have hcont_sq : ContinuousOn (fun z ↦ f z ^ 2) (Icc (0 : ℝ) 1) := hf.pow 2
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hcont_sq z₀ hz₀) (Ioi_mem_nhds (half_lt_self hpos0)))
  let a : ℝ := max 0 (z₀ - δ / 2)
  let b : ℝ := min 1 (z₀ + δ / 2)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [hz₀.1]))
    (lt_min (by linarith [hz₀.2]) (by linarith))
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hb1 : b ≤ 1 := min_le_left 1 _
  have hsub_ball : ∀ z ∈ Icc a b, f z ^ 2 ≥ f z₀ ^ 2 / 2 := fun z hz ↦ by
    refine le_of_lt (hδ_sub ⟨Metric.mem_ball.mpr ?_, ⟨ha0.trans hz.1, hz.2.trans hb1⟩⟩)
    rw [Real.dist_eq, abs_lt]
    have ha' : z₀ - δ / 2 ≤ a := le_max_right _ _
    have hb' : b ≤ z₀ + δ / 2 := min_le_right _ _
    constructor <;> linarith [hz.1, hz.2]
  have hint_sq : IntervalIntegrable (fun z ↦ f z ^ 2) volume 0 1 :=
    hcont_sq.intervalIntegrable_of_Icc zero_le_one
  have hint_a := hint_sq.mono_set (by
    rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (hab.le.trans hb1))
  have hint_ab := hint_sq.mono_set (by
    rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0 hb1)
  have hint_b := hint_sq.mono_set (by
    rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc (ha0.trans hab.le) le_rfl)
  have h0a : 0 ≤ ∫ z in (0 : ℝ)..a, f z ^ 2 :=
    intervalIntegral.integral_nonneg ha0 fun _z _hz ↦ sq_nonneg _
  have hb1_nn : 0 ≤ ∫ z in b..1, f z ^ 2 :=
    intervalIntegral.integral_nonneg hb1 fun _z _hz ↦ sq_nonneg _
  have hab_pos : (b - a) * (f z₀ ^ 2 / 2) ≤ ∫ z in a..b, f z ^ 2 := by
    have hc : (∫ _z in a..b, f z₀ ^ 2 / 2) = (b - a) * (f z₀ ^ 2 / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hc]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint_ab hsub_ball
  have h0b := intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab
  have h01 := intervalIntegral.integral_add_adjacent_intervals (hint_a.trans hint_ab) hint_b
  linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos0)]

private lemma continuousOn_slice_Icc {W : Set (ℝ × ℝ)} {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hKW : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ W) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F W) :
    ContinuousOn (fun z : ℝ ↦ F (z, t)) (Icc 0 1) :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _z hz ↦ hKW ⟨hz, ht⟩

private lemma partialFst_apply_zero {γ : ℝ × ℝ → Fin 1 → ℝ} {W : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hγ : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) γ W) (hW : IsOpen W) (hp : p ∈ W) :
    partialFst (fun q ↦ γ q 0) p = partialFst γ p 0 := by
  have hd :=
    (ContDiffOn.differentiableAt_fst hγ hW (by norm_num : (1 : WithTop ℕ∞) ≤ 1 + 1) hp).hasDerivAt
  rw [partialFst_def]; exact (hasDerivAt_pi.mp hd 0).deriv

private lemma partialSnd_apply_zero {γ : ℝ × ℝ → Fin 1 → ℝ} {W : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hγ : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) γ W) (hW : IsOpen W) (hp : p ∈ W) :
    partialSnd (fun q ↦ γ q 0) p = partialSnd γ p 0 := by
  have hd :=
    (ContDiffOn.differentiableAt_snd hγ hW (by norm_num : (1 : WithTop ℕ∞) ≤ 1 + 1) hp).hasDerivAt
  rw [partialSnd_def]; exact (hasDerivAt_pi.mp hd 0).deriv

/-- Forward-in-time energy uniqueness for `C^∞` solutions of the transport PDE `x_t = (x + 1) x_z`
with boundary condition `x(1, t) = 0` on `[0, 1] × [0, T]` with `γ₁(0, t) ≥ -1`: identical initial
profiles on `(0, 1)` yield identical solutions on `[0, 1] × [0, T]` and identical point outputs
`x_z / x` at `z = 0`. -/
theorem example_pde_solution_unique_on_Icc {U B W : Set (ℝ × ℝ)} {T : ℝ} (hT : 0 ≤ T)
    (hW : IsOpen W) (hKW : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ W)
    (hUW : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T ⊆ U)
    (hBW : {(1 : ℝ)} ×ˢ Icc (0 : ℝ) T ⊆ B)
    {γ₁ γ₂ : ℝ × ℝ → Fin 1 → ℝ}
    (hsol₁ : IsPdeBoundarySolution1 U B W exampleDelta exampleDeltaBC γ₁)
    (hsol₂ : IsPdeBoundarySolution1 U B W exampleDelta exampleDeltaBC γ₂)
    (hinit : ∀ z ∈ Ioo (0 : ℝ) 1, γ₁ (z, 0) = γ₂ (z, 0))
    (hlower : ∀ t ∈ Icc (0 : ℝ) T, -1 ≤ γ₁ (0, t) 0) :
    (∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, γ₁ (z, t) = γ₂ (z, t)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        exampleOutput (jet1Lift γ₁ (0, t)) = exampleOutput (jet1Lift γ₂ (0, t)) := by
  have hγ₁_cd : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) γ₁ W :=
    hsol₁.1.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ∞)
  have hγ₂_cd : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) γ₂ W :=
    hsol₂.1.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ∞)
  let u₁ : ℝ × ℝ → ℝ := fun p ↦ γ₁ p 0
  let u₂ : ℝ × ℝ → ℝ := fun p ↦ γ₂ p 0
  let w : ℝ × ℝ → ℝ := fun p ↦ u₁ p - u₂ p
  have hu₁ : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u₁ W := (contDiffOn_pi.mp hγ₁_cd) 0
  have hu₂ : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u₂ W := (contDiffOn_pi.mp hγ₂_cd) 0
  have hw_cd : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) w W := hu₁.sub hu₂
  have hw0 : ∀ z ∈ Icc (0 : ℝ) 1, w (z, 0) = 0 := by
    have hcont_w := continuousOn_slice_Icc ⟨le_rfl, hT⟩ hKW hw_cd.continuousOn
    exact eqOn_Icc_of_eqOn_Ioo hcont_w continuousOn_const fun z hz ↦ by
      simp [w, u₁, u₂, congrFun (hinit z hz) 0]
  have hmain_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, w (z, t) = 0 := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · intro z hz t ht; rw [le_antisymm ht.2 ht.1]; exact hw0 z hz
    · let g : ℝ × ℝ → ℝ := fun p ↦ 2 * partialFst u₂ p - partialFst u₁ p
      have hg_cont : ContinuousOn g W :=
        (continuousOn_const.mul (ContDiffOn.partialFst hu₂ hW).continuousOn).sub
          (ContDiffOn.partialFst hu₁ hW).continuousOn
      obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hg_cont.mono hKW)
      let C : ℝ := max C₀ 0
      have hg_le : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T, g p ≤ C := fun p hp ↦
        (le_abs_self (g p)).trans ((hC₀ p hp).trans (le_max_left _ _))
      let E : ℝ → ℝ := fun t ↦ ∫ z in (0 : ℝ)..1, w (z, t) ^ 2
      have hE0 : E 0 = 0 := by
        have hEq0 : ∀ z ∈ uIcc (0 : ℝ) 1, w (z, 0) ^ 2 = 0 := fun z hz ↦ by
          rw [uIcc_of_le zero_le_one] at hz; rw [hw0 z hz, sq_eq_zero_iff]
        rw [show E 0 = ∫ z in (0 : ℝ)..1, w (z, 0) ^ 2 from rfl,
          intervalIntegral.integral_congr hEq0, intervalIntegral.integral_zero]
      let Wswap : Set (ℝ × ℝ) := Prod.swap ⁻¹' W
      have hWswap : IsOpen Wswap := hW.preimage continuous_swap
      have hsq_swap : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ w (q.2, q.1) ^ 2) Wswap :=
        ((hw_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 1 + 1)).comp
          (contDiffOn_snd.prodMk contDiffOn_fst) fun _q hq ↦ hq).pow 2
      have hE_deriv : ∀ t ∈ Icc (0 : ℝ) T,
          HasDerivAt E (∫ z in (0 : ℝ)..1, 2 * w (z, t) * partialSnd w (z, t)) t := by
        intro t ht
        have hsub : {t} ×ˢ uIcc (0 : ℝ) 1 ⊆ Wswap := by
          rintro ⟨s, z⟩ ⟨rfl, hz⟩
          rw [uIcc_of_le zero_le_one] at hz
          exact hKW ⟨hz, ht⟩
        have hdi := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hWswap hsq_swap hsub).2
        have hcongr : ∀ z ∈ uIcc (0 : ℝ) 1,
            fderiv ℝ (fun q : ℝ × ℝ ↦ w (q.2, q.1) ^ 2) (t, z) (1, 0) =
              2 * w (z, t) * partialSnd w (z, t) := by
          intro z hz
          rw [uIcc_of_le zero_le_one] at hz
          have hzt : (z, t) ∈ W := hKW ⟨hz, ht⟩
          have hw_snd := ContDiffOn.differentiableAt_snd (hw_cd.of_le (by norm_num)) hW le_rfl hzt
          have hcurve : HasDerivAt (fun s : ℝ ↦ w (z, s) ^ 2)
              (2 * w (z, t) * partialSnd w (z, t)) t := by
            refine (hw_snd.hasDerivAt.pow 2).congr_deriv ?_
            rw [partialSnd_def]; ring
          have hmem_tz : (t, z) ∈ Wswap := hzt
          have hfd := ((hsq_swap.contDiffAt (hWswap.mem_nhds hmem_tz)).differentiableAt
            one_ne_zero).hasFDerivAt
          have hslice := hfd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
          change HasDerivAt (fun s : ℝ ↦ w (z, s) ^ 2)
            (fderiv ℝ (fun q : ℝ × ℝ ↦ w (q.2, q.1) ^ 2) (t, z) (1, 0)) t at hslice
          exact hslice.unique hcurve
        rw [intervalIntegral.integral_congr hcongr] at hdi
        exact hdi
      have hE_le : ∀ t ∈ Ioo (0 : ℝ) T, deriv E t ≤ C * E t := by
        intro t ht
        have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
        rw [(hE_deriv t ht_icc).deriv]
        let H : ℝ → ℝ := fun z ↦ (u₁ (z, t) + 1) * w (z, t) ^ 2
        have hH_deriv : ∀ z ∈ Icc (0 : ℝ) 1,
            HasDerivAt H (partialFst u₁ (z, t) * w (z, t) ^ 2 +
              (u₁ (z, t) + 1) * (2 * w (z, t) * partialFst w (z, t))) z := by
          intro z hz
          have hzt : (z, t) ∈ W := hKW ⟨hz, ht_icc⟩
          have hd1 :=
            (ContDiffOn.differentiableAt_fst (hu₁.of_le (by norm_num)) hW le_rfl hzt).hasDerivAt
          have hdw :=
            (ContDiffOn.differentiableAt_fst (hw_cd.of_le (by norm_num)) hW le_rfl hzt).hasDerivAt
          refine ((hd1.add_const 1).mul (hdw.pow 2)).congr_deriv ?_
          simp only [Pi.pow_apply]; rw [partialFst_def, partialFst_def]; ring
        have hu₁c := continuousOn_slice_Icc ht_icc hKW hu₁.continuousOn
        have hwc := continuousOn_slice_Icc ht_icc hKW hw_cd.continuousOn
        have hu₁f := continuousOn_slice_Icc ht_icc hKW (ContDiffOn.partialFst hu₁ hW).continuousOn
        have hwf := continuousOn_slice_Icc ht_icc hKW (ContDiffOn.partialFst hw_cd hW).continuousOn
        have hgc := continuousOn_slice_Icc ht_icc hKW hg_cont
        have hHc : ContinuousOn (fun z ↦ partialFst u₁ (z, t) * w (z, t) ^ 2 +
            (u₁ (z, t) + 1) * (2 * w (z, t) * partialFst w (z, t))) (Icc 0 1) :=
          (hu₁f.mul (hwc.pow 2)).add
            ((hu₁c.add continuousOn_const).mul ((continuousOn_const.mul hwc).mul hwf))
        have hH_int : (∫ z in (0 : ℝ)..1,
            (partialFst u₁ (z, t) * w (z, t) ^ 2 +
              (u₁ (z, t) + 1) * (2 * w (z, t) * partialFst w (z, t)))) = H 1 - H 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun z hz ↦ hH_deriv z (by rwa [uIcc_of_le zero_le_one] at hz))
            (hHc.intervalIntegrable_of_Icc zero_le_one)
        have hH1 : H 1 = 0 := by
          have h11 : u₁ (1, t) = 0 := congrFun (hsol₁.2.2 (1, t) (hBW ⟨rfl, ht_icc⟩)) 0
          have h12 : u₂ (1, t) = 0 := congrFun (hsol₂.2.2 (1, t) (hBW ⟨rfl, ht_icc⟩)) 0
          simp [H, w, h11, h12]
        have hH0 : 0 ≤ H 0 := mul_nonneg (by linarith [hlower t ht_icc]) (sq_nonneg _)
        have hident_ioo : ∀ z ∈ Ioo (0 : ℝ) 1,
            2 * w (z, t) * partialSnd w (z, t) =
              (partialFst u₁ (z, t) * w (z, t) ^ 2 +
                (u₁ (z, t) + 1) * (2 * w (z, t) * partialFst w (z, t))) +
                g (z, t) * w (z, t) ^ 2 := by
          intro z hz
          have hztU : (z, t) ∈ U := hUW ⟨hz, ht⟩
          have hztW : (z, t) ∈ W := hKW ⟨Ioo_subset_Icc_self hz, ht_icc⟩
          have h1 := congrFun (hsol₁.2.1 (z, t) hztU) 0
          have h2 := congrFun (hsol₂.2.1 (z, t) hztU) 0
          have hp1f := partialFst_apply_zero hγ₁_cd hW hztW
          have hp1s := partialSnd_apply_zero hγ₁_cd hW hztW
          have hp2f := partialFst_apply_zero hγ₂_cd hW hztW
          have hp2s := partialSnd_apply_zero hγ₂_cd hW hztW
          have hw_f : partialFst w (z, t) = partialFst u₁ (z, t) - partialFst u₂ (z, t) :=
            partialFst_sub
              (ContDiffOn.differentiableAt_fst (hu₁.of_le (by norm_num)) hW le_rfl hztW)
              (ContDiffOn.differentiableAt_fst (hu₂.of_le (by norm_num)) hW le_rfl hztW)
          have hw_s : partialSnd w (z, t) = partialSnd u₁ (z, t) - partialSnd u₂ (z, t) :=
            partialSnd_sub
              (ContDiffOn.differentiableAt_snd (hu₁.of_le (by norm_num)) hW le_rfl hztW)
              (ContDiffOn.differentiableAt_snd (hu₂.of_le (by norm_num)) hW le_rfl hztW)
          rw [exampleDelta_jet1Lift] at h1 h2
          have hs1 : partialSnd u₁ (z, t) = (u₁ (z, t) + 1) * partialFst u₁ (z, t) := by
            rw [hp1s, hp1f]; exact sub_eq_zero.mp h1
          have hs2 : partialSnd u₂ (z, t) = (u₂ (z, t) + 1) * partialFst u₂ (z, t) := by
            rw [hp2s, hp2f]; exact sub_eq_zero.mp h2
          dsimp only [g, w] at hw_f hw_s ⊢; rw [hw_s, hw_f, hs1, hs2]; ring
        have hident_icc : ∀ z ∈ uIcc (0 : ℝ) 1,
            2 * w (z, t) * partialSnd w (z, t) =
              (partialFst u₁ (z, t) * w (z, t) ^ 2 +
                (u₁ (z, t) + 1) * (2 * w (z, t) * partialFst w (z, t))) +
                g (z, t) * w (z, t) ^ 2 := by
          intro z hz; rw [uIcc_of_le zero_le_one] at hz
          have hcL : ContinuousOn (fun z ↦ 2 * w (z, t) * partialSnd w (z, t)) (Icc 0 1) :=
            (continuousOn_const.mul hwc).mul
              (continuousOn_slice_Icc ht_icc hKW (ContDiffOn.partialSnd hw_cd hW).continuousOn)
          exact eqOn_Icc_of_eqOn_Ioo hcL (hHc.add (hgc.mul (hwc.pow 2))) hident_ioo z hz
        have hint_a := hHc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
        have hint_b : IntervalIntegrable (fun z ↦ g (z, t) * w (z, t) ^ 2) volume 0 1 :=
          (hgc.mul (hwc.pow 2)).intervalIntegrable_of_Icc zero_le_one
        have hint_c : IntervalIntegrable (fun z ↦ C * w (z, t) ^ 2) volume 0 1 :=
          (continuousOn_const.mul (hwc.pow 2)).intervalIntegrable_of_Icc zero_le_one
        have hmono : (∫ z in (0 : ℝ)..1, g (z, t) * w (z, t) ^ 2) ≤
            ∫ z in (0 : ℝ)..1, C * w (z, t) ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one hint_b hint_c fun z hz ↦
            mul_le_mul_of_nonneg_right (hg_le (z, t) ⟨hz, ht_icc⟩) (sq_nonneg _)
        rw [intervalIntegral.integral_congr hident_icc, intervalIntegral.integral_add hint_a hint_b,
          hH_int, hH1, zero_sub]
        have hCE : (∫ z in (0 : ℝ)..1, C * w (z, t) ^ 2) = C * E t := by
          rw [intervalIntegral.integral_const_mul]
        linarith
      let G : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * E t
      have hG_anti : AntitoneOn G (Icc 0 T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
        · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt)
        · intro t ht
          exact (((hasDerivAt_id t).const_mul (-C)).exp.mul
            (hE_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
          have hexp : HasDerivAt (fun s ↦ Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
            simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-C)).exp
          have hGd : HasDerivAt G
              (-C * Real.exp (-C * t) * E t + Real.exp (-C * t) * deriv E t) t := by
            convert hexp.mul (hE_deriv t ht_icc) using 1
            rw [(hE_deriv t ht_icc).deriv]
          rw [hGd.deriv]
          linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-C * t)).le
            (sub_nonpos.mpr (hE_le t ht))]
      intro z hz t ht
      have hGt0 : G t ≤ 0 := by simpa [G, hE0] using hG_anti ⟨le_rfl, hT⟩ ht ht.1
      have hEt_le : E t ≤ 0 := by
        by_contra hpos; push Not at hpos; linarith [mul_pos (Real.exp_pos (-C * t)) hpos]
      have hEt_nn : 0 ≤ E t := intervalIntegral.integral_nonneg zero_le_one fun _z _hz ↦ sq_nonneg _
      exact eq_zero_of_intervalIntegral_sq_eq_zero
        (continuousOn_slice_Icc ht hKW hw_cd.continuousOn) (le_antisymm hEt_le hEt_nn) z hz
  have hγ_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, γ₁ (z, t) = γ₂ (z, t) := by
    intro z hz t ht; ext ν; fin_cases ν; exact sub_eq_zero.mp (hmain_eq z hz t ht)
  refine ⟨hγ_eq, fun t ht ↦ ?_⟩
  have h0_eq : γ₁ (0, t) 0 = γ₂ (0, t) 0 := congrFun (hγ_eq 0 ⟨le_rfl, zero_le_one⟩ t ht) 0
  have hp_ioo : ∀ z ∈ Ioo (0 : ℝ) 1, partialFst γ₁ (z, t) 0 = partialFst γ₂ (z, t) 0 := by
    intro z hz
    have hcongr : (fun x ↦ γ₁ (x, t)) =ᶠ[𝓝 z] fun x ↦ γ₂ (x, t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
      exact hγ_eq x (Ioo_subset_Icc_self hx) t ht
    exact congrFun (partialFst_congr_of_eventuallyEq (p := (z, t)) hcongr) 0
  have hc1 := continuousOn_slice_Icc ht hKW
    ((continuous_apply 0).comp_continuousOn (ContDiffOn.partialFst hγ₁_cd hW).continuousOn)
  have hc2 := continuousOn_slice_Icc ht hKW
    ((continuous_apply 0).comp_continuousOn (ContDiffOn.partialFst hγ₂_cd hW).continuousOn)
  have hp0_eq : partialFst γ₁ (0, t) 0 = partialFst γ₂ (0, t) 0 :=
    eqOn_Icc_of_eqOn_Ioo hc1 hc2 hp_ioo 0 ⟨le_rfl, zero_le_one⟩
  rw [exampleOutput_jet1Lift, exampleOutput_jet1Lift, h0_eq, hp0_eq]

/-- Admissibility condition for the transport system output `(∂_z x / x)|_{z=0}`: nonvanishing
denominator `x(0, t) ≠ 0` across the observation time set `J`. -/
def exampleAdm (J : Set ℝ) (γ : ℝ × ℝ → Fin 1 → ℝ) : Prop :=
  ∀ t ∈ J, γ (0, t) 0 ≠ 0

/-- Observability of the nonlinear transport PDE `x_t = (x + 1) x_z` with boundary condition
`x(1, t) = 0` and point output `(x_z / x)|_{z=0}` on an observation horizon `J`. -/
def IsExampleObservableOn (J : Set ℝ) : Prop :=
  IsPdeBoundaryObservable examplePdeDom exampleBcDom exampleAmbientDom
    exampleSpatialDom J 0 0 exampleDelta exampleDeltaBC exampleOutput (exampleAdm J)

/-- Observability of the nonlinear transport PDE `x_t = (x + 1) x_z` with boundary condition
`x(1, t) = 0` and point output `(x_z / x)|_{z=0}` on `exampleTimeHoriz = [0, 1/32]`. -/
def IsExampleObservable : Prop :=
  IsExampleObservableOn exampleTimeHoriz

/-- For any `T ∈ (0, 1/16)` and any `ε ∈ (-1/16, 1/16)` with `ε ≠ 0`, the transformed initial
profile `exampleFamily ε (·, 0)` and reference initial profile `exampleFamily 0 (·, 0)` are
distinct on `Ω = (0, 1)` and indistinguishable on `[0, T]`. -/
theorem example_pair_indistinguishable {T ε : ℝ} (hT : T ∈ Ioo (0 : ℝ) (1 / 16))
    (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) (hne : ε ≠ 0) :
    (fun z : ↥exampleSpatialDom ↦ exampleFamily 0 (z.1, 0)) ≠
        (fun z : ↥exampleSpatialDom ↦ exampleFamily ε (z.1, 0)) ∧
      IsAutonomousIndistinguishable
        (IsPdeBoundaryTraj examplePdeDom exampleBcDom exampleAmbientDom
          exampleSpatialDom (Icc 0 T) 0 0 exampleDelta exampleDeltaBC exampleOutput
          (exampleAdm (Icc 0 T)))
        (fun z : ↥exampleSpatialDom ↦ exampleFamily 0 (z.1, 0))
        (fun z : ↥exampleSpatialDom ↦ exampleFamily ε (z.1, 0)) ∧
      ¬ IsExampleObservableOn (Icc 0 T) := by
  have h0m : (0 : ℝ) ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := ⟨by norm_num, by norm_num⟩
  have hJ_sub : Icc (0 : ℝ) T ⊆ Ioo (-1 / 16 : ℝ) (1 / 16) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2, hT.2]⟩
  have hKW : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ exampleAmbientDom := fun ⟨z, t⟩ ⟨hz, ht⟩ ↦
    ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hJ_sub ht⟩
  have hUW : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T ⊆ examplePdeDom := fun ⟨z, t⟩ ⟨hz, ht⟩ ↦
    ⟨hz, hJ_sub (Ioo_subset_Icc_self ht)⟩
  have hBW : {(1 : ℝ)} ×ˢ Icc (0 : ℝ) T ⊆ exampleBcDom := fun ⟨z, t⟩ ⟨hz, ht⟩ ↦
    ⟨hz, hJ_sub ht⟩
  have huniq₀ : ∀ η,
      IsPdeBoundarySolution1 examplePdeDom exampleBcDom exampleAmbientDom
        exampleDelta exampleDeltaBC η → exampleAdm (Icc 0 T) η →
      (∀ z ∈ exampleSpatialDom, exampleFamily 0 (z, 0) = η (z, 0)) →
      ∀ t ∈ Icc (0 : ℝ) T,
        exampleOutput (jet1Lift (exampleFamily 0) (0, t)) = exampleOutput (jet1Lift η (0, t)) :=
    fun η hη _hadm hinit t ht ↦
      (example_pde_solution_unique_on_Icc hT.1.le (isOpen_Ioo.prod isOpen_Ioo) hKW hUW hBW
        (exampleFamily_isPdeBoundarySolution1 h0m) hη hinit
        (fun s hs ↦ by linarith [exampleFamily_zero_pos (hJ_sub hs) h0m])).2 t ht
  have huniqε : ∀ η,
      IsPdeBoundarySolution1 examplePdeDom exampleBcDom exampleAmbientDom
        exampleDelta exampleDeltaBC η → exampleAdm (Icc 0 T) η →
      (∀ z ∈ exampleSpatialDom, exampleFamily ε (z, 0) = η (z, 0)) →
      ∀ t ∈ Icc (0 : ℝ) T,
        exampleOutput (jet1Lift (exampleFamily ε) (0, t)) = exampleOutput (jet1Lift η (0, t)) :=
    fun η hη _hadm hinit t ht ↦
      (example_pde_solution_unique_on_Icc hT.1.le (isOpen_Ioo.prod isOpen_Ioo) hKW hUW hBW
        (exampleFamily_isPdeBoundarySolution1 hε) hη hinit
        (fun s hs ↦ by linarith [exampleFamily_zero_pos (hJ_sub hs) hε])).2 t ht
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := exampleFamily_init_ne hε hne
  obtain ⟨hind, hnobs⟩ := not_isPdeBoundaryObservable_of_symmetry_family
    (exampleFamily_isPdeBoundarySolution1 h0m)
    (fun t ht ↦ (exampleFamily_zero_pos (hJ_sub ht) h0m).ne')
    (exampleFamily_isPdeBoundarySolution1 hε)
    (fun t ht ↦ (exampleFamily_zero_pos (hJ_sub ht) hε).ne')
    huniq₀ huniqε (fun t ht ↦ (exampleFamily_output_eq (hJ_sub ht) hε).symm)
    ⟨z₀, hz₀, hz₀_ne.symm⟩
  exact ⟨fun heq ↦ hz₀_ne.symm (congrFun heq ⟨z₀, hz₀⟩), hind, hnobs⟩

/-- **Unconditional non-observability**: for every observation horizon `T ∈ (0, 1/16)`, the
nonlinear transport PDE `x_t = (x + 1) x_z` with boundary condition `x(1, t) = 0` and point
output `(x_z / x)|_{z=0}` is not observable. -/
theorem not_isExampleObservableOn {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) (1 / 16)) :
    ¬ IsExampleObservableOn (Icc 0 T) :=
  (example_pair_indistinguishable hT (ε := 1 / 32) ⟨by norm_num, by norm_num⟩
    (by norm_num)).2.2

/-- **Unconditional non-observability** of the nonlinear transport PDE `x_t = (x + 1) x_z` with
boundary condition `x(1, t) = 0` and point output `(x_z / x)|_{z=0}` on `exampleTimeHoriz`. -/
theorem not_isExampleObservable : ¬ IsExampleObservable :=
  not_isExampleObservableOn ⟨by norm_num, by norm_num⟩

end Papers.arxiv_1905_10933
