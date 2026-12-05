module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Westenbroek, David Fridovich-Keil,
   Eric Mazumdar, Shreyas Arora, Valmik Prabhu, S. Shankar Sastry, Claire J. Tomlin, "Feedback
   Linearization for Unknown Systems via Reinforcement Learning", arXiv:1910.13272,
   https://arxiv.org/abs/1910.13272. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_13272.Mimo
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Continuous-Time Learning of Feedback-Linearizing Controllers

Formalization of Sections 3, 3.1, and Appendix A of:
Tyler Westenbroek, David Fridovich-Keil, Eric Mazumdar, Shreyas Arora, Valmik Prabhu,
S. Shankar Sastry, and Claire J. Tomlin,
*Feedback Linearization for Unknown Systems via Reinforcement Learning*, `arXiv:1910.13272`.

## Main declarations

* **Uniform virtual-input measure**: `Papers.arxiv_1910_13272.unitBallMeasure`,
  `isProbabilityMeasure_unitBallMeasure`, `support_unitBallMeasure`.
* **Linearizing decomposition and shared relative degree**:
  `linearizingBeta`, `linearizingAlpha`, `mimoFeedbackLinearizingInput_eq_beta_add_alpha`,
  `SameRelativeDegreeOn`, `continuousOn_mimoNormalDrift`, `continuousOn_mimoDecouplingMatrix`,
  `continuousOn_linearizingBeta`, `continuousOn_linearizingAlpha`.
* **Learned controller and continuous-time learning objective**:
  `learnedController`, `closedLoopOutputMap`, `pointwiseLoss`, `expectedLoss`,
  `expectedLoss_eq_zero_of_eq_plant`, `isMinOn_expectedLoss_of_eq_plant`.
* **Linear-in-parameter controllers, strong convexity, and unique optimality**:
  `paramTheta1`, `paramTheta2`, `paramProductSet`, `convex_paramProductSet`,
  `linParamBeta`, `linParamAlpha`, `convexOn_expectedLoss_of_linParam`,
  `strongConvexOn_expectedLoss_of_linParam`, `unique_minimizer_expectedLoss_of_linParam`.
* **Coupled MIMO witness**: `witnessNominalDrift`, `witnessNominalInput`, `witnessBoxD`,
  `witnessStateMeasure`, `witnessBetaBasis`, `witnessAlphaBasis`, `witnessThetaStar`,
  `witnessContinuousOpt_unique_minimizer`.

## Source correspondence

* `main.tex`:
  - Section 3, Assumption 1:
    `SameRelativeDegreeOn`, `linearizingBeta`, `linearizingAlpha`, `learnedController`.
  - Section 3.1:
    `unitBallMeasure`, `closedLoopOutputMap`, `pointwiseLoss`, `expectedLoss`,
    `isMinOn_expectedLoss_of_eq_plant`.
  - Section 3.1 and Appendix A:
    `linParamBeta`, `linParamAlpha`, `convexOn_expectedLoss_of_linParam`,
    `strongConvexOn_expectedLoss_of_linParam`, `unique_minimizer_expectedLoss_of_linParam`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_1910_13272

/-! ### 1. Normalized Uniform Measure on the Closed Unit Ball -/

section UnitBallMeasure

private lemma support_smul_of_ne_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {c : ENNReal} (hc : c ≠ 0) (μ : Measure α) : (c • μ).support = μ.support := by
  ext x
  simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul, pos_iff_ne_zero]
  exact ⟨fun h U hU ↦ (mul_ne_zero_iff.mp (h U hU)).2,
    fun h U hU ↦ mul_ne_zero hc (h U hU)⟩

private lemma support_cond_of_closure_interior_eq {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {s : Set α} (hs_closed : IsClosed s) (hs_cl_int : closure (interior s) = s)
    (hs_ne_top : μ s ≠ ⊤) :
    (ProbabilityTheory.cond μ s).support = s := by
  have hc : (μ s)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hs_ne_top
  rw [ProbabilityTheory.cond, support_smul_of_ne_zero hc]
  refine Set.Subset.antisymm ?_ ?_
  · exact (Measure.support_restrict_subset).trans
      (Set.inter_subset_left.trans hs_closed.closure_eq.subset)
  · have hint : interior s ⊆ (μ.restrict s).support := by
      have hsup : interior s ∩ μ.support ⊆ (μ.restrict s).support := Measure.interior_inter_support
      rwa [Measure.support_eq_univ, Set.inter_univ] at hsup
    have hcl : closure (interior s) ⊆ (μ.restrict s).support :=
      closure_minimal hint Measure.isClosed_support
    rwa [hs_cl_int] at hcl

/-- Normalized uniform probability measure on the closed unit $\ell_2$-ball in
`EuclideanSpace ℝ (Fin q)`. -/
noncomputable def unitBallMeasure (q : ℕ) : Measure (EuclideanSpace ℝ (Fin q)) :=
  ProbabilityTheory.cond volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)

/-- Definitional unfolding of `unitBallMeasure`. -/
theorem unitBallMeasure_def (q : ℕ) :
    unitBallMeasure q =
      ProbabilityTheory.cond volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := rfl

/-- `unitBallMeasure q` is a probability measure for every `q : ℕ`. -/
theorem isProbabilityMeasure_unitBallMeasure (q : ℕ) :
    IsProbabilityMeasure (unitBallMeasure q) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact (hpos.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
  · exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin q)) 1).measure_lt_top.ne

/-- The topological support of `unitBallMeasure q` is the closed unit ball
`Metric.closedBall 0 1` for every `q : ℕ`. -/
theorem support_unitBallMeasure (q : ℕ) :
    (unitBallMeasure q).support = Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
  refine support_cond_of_closure_interior_eq Metric.isClosed_closedBall ?_
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin q)) 1).measure_lt_top.ne
  refine Set.Subset.antisymm (closure_minimal interior_subset Metric.isClosed_closedBall) ?_
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1 ⊆
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) ⊆
      closure (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)) :=
    closure_mono hsub
  rwa [closure_ball (0 : EuclideanSpace ℝ (Fin q)) one_ne_zero] at hcl

end UnitBallMeasure

/-! ### 2. Feedback-Linearizing Decomposition and Shared Relative Degree -/

section FeedbackDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- State-dependent drift-cancellation term $\beta(x) = -A(x)^{-1} a(x)$ of the MIMO
feedback-linearizing control law. -/
noncomputable def linearizingBeta {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) : Fin q → ℝ :=
  (mimoDecouplingMatrix f g h γ x)⁻¹ *ᵥ (-mimoNormalDrift f h γ x)

/-- Definitional unfolding of `linearizingBeta`. -/
theorem linearizingBeta_def {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) :
    linearizingBeta f g h γ x =
      (mimoDecouplingMatrix f g h γ x)⁻¹ *ᵥ (-mimoNormalDrift f h γ x) := rfl

/-- State-dependent input-decoupling gain $\alpha(x) = A(x)^{-1}$ of the MIMO
feedback-linearizing control law. -/
noncomputable def linearizingAlpha {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) : Matrix (Fin q) (Fin q) ℝ :=
  (mimoDecouplingMatrix f g h γ x)⁻¹

/-- Definitional unfolding of `linearizingAlpha`. -/
theorem linearizingAlpha_def {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) :
    linearizingAlpha f g h γ x = (mimoDecouplingMatrix f g h γ x)⁻¹ := rfl

/-- Decomposition of `mimoFeedbackLinearizingInput` into `linearizingBeta` plus
`linearizingAlpha *ᵥ v`. -/
theorem mimoFeedbackLinearizingInput_eq_beta_add_alpha {q : ℕ} (f : E → E) (g : Fin q → E → E)
    (h : E → Fin q → ℝ) (γ : Fin q → ℕ) (x : E) (v : Fin q → ℝ) :
    mimoFeedbackLinearizingInput f g h γ x v =
      linearizingBeta f g h γ x + (linearizingAlpha f g h γ x) *ᵥ v := by
  rw [mimoFeedbackLinearizingInput_def, linearizingBeta_def, linearizingAlpha_def,
    Matrix.mulVec_add]

/-- Predicate asserting that the plant `(f_p, g_p, h_p)` and nominal model `(f_m, g_m, h_m)` share
the same vector relative degree `γ` on `D`. -/
def SameRelativeDegreeOn {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E) (h_p : E → Fin q → ℝ)
    (f_m : E → E) (g_m : Fin q → E → E) (h_m : E → Fin q → ℝ)
    (D : Set E) (γ : Fin q → ℕ) : Prop :=
  HasVectorRelativeDegreeOn f_p g_p h_p D γ ∧
    HasVectorRelativeDegreeOn f_m g_m h_m D γ

/-- Definitional unfolding of `SameRelativeDegreeOn`. -/
theorem sameRelativeDegreeOn_def {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E)
    (h_p : E → Fin q → ℝ) (f_m : E → E) (g_m : Fin q → E → E) (h_m : E → Fin q → ℝ)
    (D : Set E) (γ : Fin q → ℕ) :
    SameRelativeDegreeOn f_p g_p h_p f_m g_m h_m D γ =
      (HasVectorRelativeDegreeOn f_p g_p h_p D γ ∧
        HasVectorRelativeDegreeOn f_m g_m h_m D γ) := rfl

/-- Equivalence characterization of `SameRelativeDegreeOn`. -/
@[simp, grind =]
theorem sameRelativeDegreeOn_iff {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E)
    (h_p : E → Fin q → ℝ) (f_m : E → E) (g_m : Fin q → E → E) (h_m : E → Fin q → ℝ)
    (D : Set E) (γ : Fin q → ℕ) :
    SameRelativeDegreeOn f_p g_p h_p f_m g_m h_m D γ ↔
      HasVectorRelativeDegreeOn f_p g_p h_p D γ ∧
        HasVectorRelativeDegreeOn f_m g_m h_m D γ := Iff.rfl

private lemma continuousOn_matrix_of_entries {X m n R : Type*} [TopologicalSpace X]
    [TopologicalSpace R] {s : Set X} {A : X → Matrix m n R}
    (h : ∀ i j, ContinuousOn (fun x ↦ A x i j) s) : ContinuousOn A s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (h i j)

private lemma continuousOn_matrix_elem {X m n R : Type*} [TopologicalSpace X]
    [TopologicalSpace R] {s : Set X} {A : X → Matrix m n R}
    (hA : ContinuousOn A s) (i : m) (j : n) : ContinuousOn (fun x ↦ A x i j) s :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hA).matrix_elem i j)

private lemma contDiff_iteratedLieDeriv_top {f : E → E} {φ : E → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hφ : ContDiff ℝ ⊤ φ) (k : ℕ) :
    ContDiff ℝ ⊤ (Dynamics.iteratedLieDeriv f k φ) := by
  rw [← contDiffOn_univ] at hf hφ ⊢
  exact Dynamics.contDiffOn_iteratedLieDeriv isOpen_univ hf hφ k
    (fun _ ↦ le_top) le_top

/-- Continuity of `mimoNormalDrift` on `D` for `ContDiff ℝ ⊤` systems. -/
theorem continuousOn_mimoNormalDrift {q : ℕ} {f : E → E} {h : E → Fin q → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hh : ContDiff ℝ ⊤ h) (D : Set E) (γ : Fin q → ℕ) :
    ContinuousOn (mimoNormalDrift f h γ) D := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  have hj : ContDiff ℝ ⊤ (fun y ↦ h y j) := (contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) j).comp hh
  exact (contDiff_iteratedLieDeriv_top hf hj (γ j)).continuous.continuousOn

/-- Continuity of `mimoDecouplingMatrix` on `D` for `ContDiff ℝ ⊤` systems. -/
theorem continuousOn_mimoDecouplingMatrix {q : ℕ} {f : E → E} {g : Fin q → E → E}
    {h : E → Fin q → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ∀ i, ContDiff ℝ ⊤ (g i))
    (hh : ContDiff ℝ ⊤ h) (D : Set E) (γ : Fin q → ℕ) :
    ContinuousOn (mimoDecouplingMatrix f g h γ) D := by
  refine continuousOn_matrix_of_entries fun j i ↦ ?_
  have hj : ContDiff ℝ ⊤ (fun y ↦ h y j) := (contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) j).comp hh
  have hiter := contDiff_iteratedLieDeriv_top hf hj (γ j - 1)
  have hlie : ContDiff ℝ ⊤
      (Dynamics.lieDeriv (g i) (Dynamics.iteratedLieDeriv f (γ j - 1) (fun y ↦ h y j))) := by
    rw [← contDiffOn_univ]
    exact Dynamics.contDiffOn_lieDeriv isOpen_univ (hg i).contDiffOn hiter.contDiffOn le_top
  exact hlie.continuous.continuousOn

omit [NormedSpace ℝ E] in
private lemma continuousOn_matrix_inv_of_det_ne_zero {q : ℕ} {A : E → Matrix (Fin q) (Fin q) ℝ}
    {D : Set E} (hA : ContinuousOn A D) (hdet : ∀ x ∈ D, (A x).det ≠ 0) :
    ContinuousOn (fun x ↦ (A x)⁻¹) D := by
  have hdet_cont := (continuous_id.matrix_det).comp_continuousOn hA
  have hadj_cont := (continuous_id.matrix_adjugate).comp_continuousOn hA
  have hinv_det : ContinuousOn (fun x ↦ Ring.inverse (A x).det) D :=
    (hdet_cont.inv₀ hdet).congr fun x _ ↦ by simp [Ring.inverse_eq_inv]
  have heq : (fun x ↦ (A x)⁻¹) = fun x ↦ Ring.inverse (A x).det • (A x).adjugate := by
    ext x i j; rw [Matrix.inv_def]
  rw [heq]
  exact hinv_det.smul hadj_cont

/-- Continuity of `linearizingAlpha` on `D` for `ContDiff ℝ ⊤` systems with vector relative
degree `γ` on `D`. -/
theorem continuousOn_linearizingAlpha {q : ℕ} {f : E → E} {g : Fin q → E → E}
    {h : E → Fin q → ℝ} {D : Set E} {γ : Fin q → ℕ}
    (hf : ContDiff ℝ ⊤ f) (hg : ∀ i, ContDiff ℝ ⊤ (g i)) (hh : ContDiff ℝ ⊤ h)
    (hγ : HasVectorRelativeDegreeOn f g h D γ) :
    ContinuousOn (linearizingAlpha f g h γ) D :=
  continuousOn_matrix_inv_of_det_ne_zero (continuousOn_mimoDecouplingMatrix hf hg hh D γ)
    fun _ hx ↦ hγ.decoupling_det_ne_zero hx

/-- Continuity of `linearizingBeta` on `D` for `ContDiff ℝ ⊤` systems with vector relative
degree `γ` on `D`. -/
theorem continuousOn_linearizingBeta {q : ℕ} {f : E → E} {g : Fin q → E → E}
    {h : E → Fin q → ℝ} {D : Set E} {γ : Fin q → ℕ}
    (hf : ContDiff ℝ ⊤ f) (hg : ∀ i, ContDiff ℝ ⊤ (g i)) (hh : ContDiff ℝ ⊤ h)
    (hγ : HasVectorRelativeDegreeOn f g h D γ) :
    ContinuousOn (linearizingBeta f g h γ) D := by
  have ha := (continuousOn_mimoNormalDrift hf hh D γ).neg
  have hα := continuousOn_linearizingAlpha hf hg hh hγ
  rw [continuousOn_pi]
  intro j
  simp only [linearizingBeta, Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_matrix_elem hα j i).mul ((continuousOn_pi.mp ha) i)

end FeedbackDecomposition

/-! ### 3. Learned Controller, Closed-Loop Map, and Continuous-Time Objective -/

section ContinuousObjective

/-- Learned augmented feedback-linearizing control law combining nominal terms `(β_m, α_m)` with
parameterized correction terms `(β_θ₁, α_θ₂)`. -/
def learnedController {E P₁ P₂ : Type*} {q : ℕ}
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → E → Fin q → ℝ) (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x : E) (v : EuclideanSpace ℝ (Fin q)) : Fin q → ℝ :=
  (β_m x + β_θ₁ θ.1 x) + (α_m x + α_θ₂ θ.2 x) *ᵥ v.ofLp

/-- Definitional unfolding of `learnedController`. -/
theorem learnedController_def {E P₁ P₂ : Type*} {q : ℕ}
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → E → Fin q → ℝ) (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x : E) (v : EuclideanSpace ℝ (Fin q)) :
    learnedController β_m α_m β_θ₁ α_θ₂ θ x v =
      (β_m x + β_θ₁ θ.1 x) + (α_m x + α_θ₂ θ.2 x) *ᵥ v.ofLp := rfl

/-- Closed-loop output-derivative map $W_\theta(x, v) = b_p(x) + A_p(x)\hat{u}_\theta(x, v)$ in
`EuclideanSpace ℝ (Fin q)`. -/
noncomputable def closedLoopOutputMap {E P₁ P₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E) (h_p : E → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ) (β_θ₁ : P₁ → E → Fin q → ℝ)
    (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ) (θ : P₁ × P₂) (x : E)
    (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (mimoNormalDrift f_p h_p γ x +
    mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ
      learnedController β_m α_m β_θ₁ α_θ₂ θ x v)

/-- Definitional unfolding of `closedLoopOutputMap`. -/
theorem closedLoopOutputMap_def {E P₁ P₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E) (h_p : E → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ) (β_θ₁ : P₁ → E → Fin q → ℝ)
    (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ) (θ : P₁ × P₂) (x : E)
    (v : EuclideanSpace ℝ (Fin q)) :
    closedLoopOutputMap f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ θ x v =
      WithLp.toLp 2 (mimoNormalDrift f_p h_p γ x +
        mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ
          learnedController β_m α_m β_θ₁ α_θ₂ θ x v) := rfl

/-- Pointwise squared $\ell_2$ error $\ell(x, v, \theta) = \|v - W_\theta(x, v)\|_2^2$. -/
noncomputable def pointwiseLoss {E P₁ P₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E) (h_p : E → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ) (β_θ₁ : P₁ → E → Fin q → ℝ)
    (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ) (x : E) (v : EuclideanSpace ℝ (Fin q))
    (θ : P₁ × P₂) : ℝ :=
  ‖v - closedLoopOutputMap f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ θ x v‖ ^ 2

/-- Definitional unfolding of `pointwiseLoss`. -/
theorem pointwiseLoss_def {E P₁ P₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E) (h_p : E → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ) (β_θ₁ : P₁ → E → Fin q → ℝ)
    (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ) (x : E) (v : EuclideanSpace ℝ (Fin q))
    (θ : P₁ × P₂) :
    pointwiseLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ x v θ =
      ‖v - closedLoopOutputMap f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ θ x v‖ ^ 2 := rfl

/-- Nonnegativity of `pointwiseLoss`. -/
theorem pointwiseLoss_nonneg {E P₁ P₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (f_p : E → E) (g_p : Fin q → E → E) (h_p : E → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ) (β_θ₁ : P₁ → E → Fin q → ℝ)
    (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ) (x : E) (v : EuclideanSpace ℝ (Fin q))
    (θ : P₁ × P₂) : 0 ≤ pointwiseLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ x v θ := sq_nonneg _

/-- Expected continuous-time linearization loss
$L(\theta) = \mathbb{E}_{x \sim X,\, v \sim V}[\ell(x, v, \theta)]$ over state space `Fin n → ℝ`
and virtual input space `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def expectedLoss {P₁ P₂ : Type*} {n q : ℕ} (f_p : (Fin n → ℝ) → (Fin n → ℝ))
    (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)) (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (X : Measure (Fin n → ℝ)) (θ : P₁ × P₂) : ℝ :=
  ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
    pointwiseLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ p.1 p.2 θ ∂(X.prod (unitBallMeasure q))

/-- Definitional unfolding of `expectedLoss`. -/
theorem expectedLoss_def {P₁ P₂ : Type*} {n q : ℕ} (f_p : (Fin n → ℝ) → (Fin n → ℝ))
    (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)) (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (X : Measure (Fin n → ℝ)) (θ : P₁ × P₂) :
    expectedLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ X θ =
      ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
        pointwiseLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ p.1 p.2 θ ∂(X.prod (unitBallMeasure q)) :=
  rfl

/-- Nonnegativity of `expectedLoss`. -/
theorem expectedLoss_nonneg {P₁ P₂ : Type*} {n q : ℕ} (f_p : (Fin n → ℝ) → (Fin n → ℝ))
    (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)) (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (X : Measure (Fin n → ℝ)) (θ : P₁ × P₂) :
    0 ≤ expectedLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ X θ :=
  integral_nonneg fun p ↦ pointwiseLoss_nonneg f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ p.1 p.2 θ

end ContinuousObjective

/-! ### 4. Global Optimality under Exact Recovery -/

section GlobalOptimality

private lemma ae_mem_prod_support {n q : ℕ} {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X]
    {D : Set (Fin n → ℝ)} (hsupp : X.support = D) :
    ∀ᵐ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ∂(X.prod (unitBallMeasure q)),
      p.1 ∈ D ∧ p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
  have : IsProbabilityMeasure (unitBallMeasure q) := isProbabilityMeasure_unitBallMeasure q
  have hX : ∀ᵐ x ∂X, x ∈ D := hsupp ▸ Measure.support_mem_ae
  have hV : ∀ᵐ v ∂(unitBallMeasure q),
      v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
    support_unitBallMeasure q ▸ Measure.support_mem_ae
  exact (MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae hX).and
    (MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hV)

private lemma integrable_of_continuousOn_prod {n q : ℕ} {X : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)} (hsupp : X.support = D) (hD : IsCompact D)
    {F : Type*} [NormedAddCommGroup F]
    {φ : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) → F}
    (hφ : ContinuousOn φ (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)) :
    Integrable φ (X.prod (unitBallMeasure q)) := by
  classical
  have : IsProbabilityMeasure (unitBallMeasure q) := isProbabilityMeasure_unitBallMeasure q
  have hcomp : IsCompact (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    hD.prod (isCompact_closedBall 0 1)
  have hint_on : IntegrableOn φ (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)
      (X.prod (unitBallMeasure q)) := hφ.integrableOn_compact hcomp
  let ψ : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) → F :=
    fun p ↦ if p ∈ D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 then φ p else 0
  have hψ_on : IntegrableOn ψ (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)
      (X.prod (unitBallMeasure q)) :=
    hint_on.congr_fun (fun p hp ↦ by dsimp only [ψ]; split_ifs; rfl) hcomp.measurableSet
  have hψ : Integrable ψ (X.prod (unitBallMeasure q)) :=
    hψ_on.integrable_of_forall_notMem_eq_zero fun p hp ↦ by dsimp only [ψ]; split_ifs; rfl
  refine hψ.congr ?_
  filter_upwards [ae_mem_prod_support hsupp] with p hp
  dsimp only [ψ]
  split_ifs with h
  · rfl
  · exact absurd hp h

private lemma continuousOn_prod_fst {n q : ℕ} (D : Set (Fin n → ℝ)) :
    ContinuousOn (Prod.fst : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) → Fin n → ℝ)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := continuousOn_fst

private lemma continuousOn_prod_snd_ofLp {n q : ℕ} (D : Set (Fin n → ℝ)) :
    ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦ p.2.ofLp)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
  ((PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ)).comp continuous_snd).continuousOn

private lemma continuousOn_matrix_mulVec_prod {n q : ℕ} {D : Set (Fin n → ℝ)}
    {M : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {u : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) → Fin q → ℝ}
    (hM : ContinuousOn M D)
    (hu : ContinuousOn u (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)) :
    ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦ M p.1 *ᵥ u p)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := by
  rw [continuousOn_pi]
  intro j
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuousOn_matrix_elem hM j i).comp (continuousOn_prod_fst D) fun _ hp ↦ hp.1).mul
      ((continuousOn_pi.mp hu) i)

private lemma continuousOn_pointwiseLoss {P₁ P₂ : Type*} {n q : ℕ} {D : Set (Fin n → ℝ)}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    (hbp : ContinuousOn (mimoNormalDrift f_p h_p γ) D)
    (hAp : ContinuousOn (mimoDecouplingMatrix f_p g_p h_p γ) D)
    (hβm : ContinuousOn β_m D) (hαm : ContinuousOn α_m D)
    (θ : P₁ × P₂) (hβθ : ContinuousOn (β_θ₁ θ.1) D) (hαθ : ContinuousOn (α_θ₂ θ.2) D) :
    ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
      pointwiseLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ p.1 p.2 θ)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := by
  have hctrl : ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
      learnedController β_m α_m β_θ₁ α_θ₂ θ p.1 p.2)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    ((hβm.add hβθ).comp (continuousOn_prod_fst D) fun _ hp ↦ hp.1).add
      (continuousOn_matrix_mulVec_prod (hαm.add hαθ) (continuousOn_prod_snd_ofLp D))
  have hW : ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
      closedLoopOutputMap f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ θ p.1 p.2)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp_continuousOn
      ((hbp.comp (continuousOn_prod_fst D) fun _ hp ↦ hp.1).add
        (continuousOn_matrix_mulVec_prod hAp hctrl))
  exact ((continuousOn_snd.sub hW).norm).pow 2

/-- Zero expected loss when `learnedController` agrees with the plant's feedback-linearizing
control law on `D × Metric.closedBall 0 1`. -/
theorem expectedLoss_eq_zero_of_eq_plant {P₁ P₂ : Type*} {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D)
    (hγp : HasVectorRelativeDegreeOn f_p g_p h_p D γ)
    {θstar : P₁ × P₂}
    (heq : ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      learnedController β_m α_m β_θ₁ α_θ₂ θstar x v =
        mimoFeedbackLinearizingInput f_p g_p h_p γ x v.ofLp) :
    expectedLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ X θstar = 0 := by
  have hae : ∀ᵐ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ∂(X.prod (unitBallMeasure q)),
      pointwiseLoss f_p g_p h_p γ β_m α_m β_θ₁ α_θ₂ p.1 p.2 θstar = 0 := by
    filter_upwards [ae_mem_prod_support hsupp] with p ⟨hxD, hvB⟩
    rw [pointwiseLoss_def, closedLoopOutputMap_def, heq p.1 hxD p.2 hvB,
      mimoFeedbackLinearizingInput_identity (hγp.decoupling_det_ne_zero hxD)]
    simp
  rw [expectedLoss_def, integral_congr_ae hae, integral_zero]

/-- Global optimality under exact recovery on `D × Metric.closedBall 0 1` for a plant and nominal
model sharing vector relative degree `γ` on `D`. -/
theorem isMinOn_expectedLoss_of_eq_plant {P₁ P₂ : Type*} {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ}
    {f_m : (Fin n → ℝ) → (Fin n → ℝ)} {g_m : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_m : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    (hγ : SameRelativeDegreeOn f_p g_p h_p f_m g_m h_m D γ)
    (hfp : ContDiff ℝ ⊤ f_p) (hgp : ∀ i, ContDiff ℝ ⊤ (g_p i)) (hhp : ContDiff ℝ ⊤ h_p)
    (hfm : ContDiff ℝ ⊤ f_m) (hgm : ∀ i, ContDiff ℝ ⊤ (g_m i)) (hhm : ContDiff ℝ ⊤ h_m)
    {Θ : Set (P₁ × P₂)}
    (hβθ : ∀ θ ∈ Θ, ContinuousOn (β_θ₁ θ.1) D)
    (hαθ : ∀ θ ∈ Θ, ContinuousOn (α_θ₂ θ.2) D)
    {θstar : P₁ × P₂} (hθstar : θstar ∈ Θ)
    (heq : ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      learnedController (linearizingBeta f_m g_m h_m γ) (linearizingAlpha f_m g_m h_m γ)
        β_θ₁ α_θ₂ θstar x v = mimoFeedbackLinearizingInput f_p g_p h_p γ x v.ofLp) :
    θstar ∈ Θ ∧ IsMinOn (expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
      (linearizingAlpha f_m g_m h_m γ) β_θ₁ α_θ₂ X) Θ θstar := by
  refine ⟨hθstar, fun θ hθ ↦ ?_⟩
  have hint := integrable_of_continuousOn_prod hsupp hD
    (continuousOn_pointwiseLoss (continuousOn_mimoNormalDrift hfp hhp D γ)
      (continuousOn_mimoDecouplingMatrix hfp hgp hhp D γ)
      (continuousOn_linearizingBeta hfm hgm hhm hγ.2)
      (continuousOn_linearizingAlpha hfm hgm hhm hγ.2) θ (hβθ θ hθ) (hαθ θ hθ))
  have hzero := expectedLoss_eq_zero_of_eq_plant hsupp hγ.1 heq
  have hpos : (∫ _, (0 : ℝ) ∂(X.prod (unitBallMeasure q))) ≤
      expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
        (linearizingAlpha f_m g_m h_m γ) β_θ₁ α_θ₂ X θ :=
    integral_mono_ae (integrable_zero _ _ _) hint (ae_of_all _ fun p ↦
      pointwiseLoss_nonneg _ _ _ _ _ _ _ _ p.1 p.2 θ)
  rw [integral_zero] at hpos
  change expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
      (linearizingAlpha f_m g_m h_m γ) β_θ₁ α_θ₂ X θstar ≤
    expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
      (linearizingAlpha f_m g_m h_m γ) β_θ₁ α_θ₂ X θ
  rw [hzero]
  exact hpos

end GlobalOptimality

/-! ### 5. Linear-in-Parameter Controllers, Strong Convexity, and Uniqueness -/

section LinearInParameter

/-- First parameter block projection
`EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) → EuclideanSpace ℝ (Fin K₁)`. -/
def paramTheta1 {K₁ K₂ : ℕ} (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    EuclideanSpace ℝ (Fin K₁) := WithLp.toLp 2 (fun k ↦ θ.ofLp (Sum.inl k))

/-- Definitional unfolding of `paramTheta1`. -/
theorem paramTheta1_def {K₁ K₂ : ℕ} (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    paramTheta1 θ = WithLp.toLp 2 (fun k ↦ θ.ofLp (Sum.inl k)) := rfl

/-- Coordinate evaluation of `paramTheta1`. -/
@[simp, grind =] theorem paramTheta1_ofLp {K₁ K₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) (k : Fin K₁) :
    (paramTheta1 θ).ofLp k = θ.ofLp (Sum.inl k) := rfl

@[simp, grind =] theorem paramTheta1_add {K₁ K₂ : ℕ}
    (θ η : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    paramTheta1 (θ + η) = paramTheta1 θ + paramTheta1 η := rfl

@[simp, grind =] theorem paramTheta1_smul {K₁ K₂ : ℕ} (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) : paramTheta1 (r • θ) = r • paramTheta1 θ := rfl

/-- Second parameter block projection
`EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) → EuclideanSpace ℝ (Fin K₂)`. -/
def paramTheta2 {K₁ K₂ : ℕ} (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    EuclideanSpace ℝ (Fin K₂) := WithLp.toLp 2 (fun k ↦ θ.ofLp (Sum.inr k))

/-- Definitional unfolding of `paramTheta2`. -/
theorem paramTheta2_def {K₁ K₂ : ℕ} (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    paramTheta2 θ = WithLp.toLp 2 (fun k ↦ θ.ofLp (Sum.inr k)) := rfl

/-- Coordinate evaluation of `paramTheta2`. -/
@[simp, grind =] theorem paramTheta2_ofLp {K₁ K₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) (k : Fin K₂) :
    (paramTheta2 θ).ofLp k = θ.ofLp (Sum.inr k) := rfl

@[simp, grind =] theorem paramTheta2_add {K₁ K₂ : ℕ}
    (θ η : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    paramTheta2 (θ + η) = paramTheta2 θ + paramTheta2 η := rfl

@[simp, grind =] theorem paramTheta2_smul {K₁ K₂ : ℕ} (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) : paramTheta2 (r • θ) = r • paramTheta2 θ := rfl

/-- Product constraint set `Θ₁ × Θ₂` embedded in `EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)`. -/
def paramProductSet {K₁ K₂ : ℕ} (Θ₁ : Set (EuclideanSpace ℝ (Fin K₁)))
    (Θ₂ : Set (EuclideanSpace ℝ (Fin K₂))) : Set (EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :=
  {θ | paramTheta1 θ ∈ Θ₁ ∧ paramTheta2 θ ∈ Θ₂}

/-- Definitional unfolding of `paramProductSet`. -/
theorem paramProductSet_def {K₁ K₂ : ℕ} (Θ₁ : Set (EuclideanSpace ℝ (Fin K₁)))
    (Θ₂ : Set (EuclideanSpace ℝ (Fin K₂))) :
    paramProductSet Θ₁ Θ₂ = {θ | paramTheta1 θ ∈ Θ₁ ∧ paramTheta2 θ ∈ Θ₂} := rfl

/-- Membership characterization for `paramProductSet`. -/
@[simp, grind =] theorem mem_paramProductSet {K₁ K₂ : ℕ} {Θ₁ : Set (EuclideanSpace ℝ (Fin K₁))}
    {Θ₂ : Set (EuclideanSpace ℝ (Fin K₂))} {θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)} :
    θ ∈ paramProductSet Θ₁ Θ₂ ↔ paramTheta1 θ ∈ Θ₁ ∧ paramTheta2 θ ∈ Θ₂ := Iff.rfl

/-- Convexity of `paramProductSet Θ₁ Θ₂` when `Θ₁` and `Θ₂` are convex. -/
theorem convex_paramProductSet {K₁ K₂ : ℕ} {Θ₁ : Set (EuclideanSpace ℝ (Fin K₁))}
    {Θ₂ : Set (EuclideanSpace ℝ (Fin K₂))} (h₁ : Convex ℝ Θ₁) (h₂ : Convex ℝ Θ₂) :
    Convex ℝ (paramProductSet Θ₁ Θ₂) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  exact ⟨by simpa using h₁ hθ₁.1 hθ₂.1 ha hb hab, by simpa using h₂ hθ₁.2 hθ₂.2 ha hb hab⟩

/-- Linear-in-parameter drift-correction basis expansion $\beta_{\theta_1}(x) =
\sum_{k=1}^{K_1} \theta_{1,k} \beta_k(x)$. -/
def linParamBeta {E : Type*} {q K₁ : ℕ} (β : Fin K₁ → E → Fin q → ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin K₁)) (x : E) : Fin q → ℝ :=
  ∑ k : Fin K₁, θ₁.ofLp k • β k x

/-- Definitional unfolding of `linParamBeta`. -/
theorem linParamBeta_def {E : Type*} {q K₁ : ℕ} (β : Fin K₁ → E → Fin q → ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin K₁)) (x : E) :
    linParamBeta β θ₁ x = ∑ k : Fin K₁, θ₁.ofLp k • β k x := rfl

/-- Linear-in-parameter gain-correction basis expansion $\alpha_{\theta_2}(x) =
\sum_{k=1}^{K_2} \theta_{2,k} \alpha_k(x)$. -/
def linParamAlpha {E : Type*} {q K₂ : ℕ} (α : Fin K₂ → E → Matrix (Fin q) (Fin q) ℝ)
    (θ₂ : EuclideanSpace ℝ (Fin K₂)) (x : E) : Matrix (Fin q) (Fin q) ℝ :=
  ∑ k : Fin K₂, θ₂.ofLp k • α k x

/-- Definitional unfolding of `linParamAlpha`. -/
theorem linParamAlpha_def {E : Type*} {q K₂ : ℕ} (α : Fin K₂ → E → Matrix (Fin q) (Fin q) ℝ)
    (θ₂ : EuclideanSpace ℝ (Fin K₂)) (x : E) :
    linParamAlpha α θ₂ x = ∑ k : Fin K₂, θ₂.ofLp k • α k x := rfl

private lemma continuousOn_linParamBeta {E : Type*} [TopologicalSpace E] {q K₁ : ℕ}
    {β : Fin K₁ → E → Fin q → ℝ} {D : Set E} (hβ : ∀ k, ContinuousOn (β k) D)
    (θ₁ : EuclideanSpace ℝ (Fin K₁)) : ContinuousOn (linParamBeta β θ₁) D := by
  rw [continuousOn_pi]
  intro j
  simp only [linParamBeta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    continuousOn_const.mul ((continuousOn_pi.mp (hβ k)) j)

private lemma continuousOn_linParamAlpha {E : Type*} [TopologicalSpace E] {q K₂ : ℕ}
    {α : Fin K₂ → E → Matrix (Fin q) (Fin q) ℝ} {D : Set E} (hα : ∀ k, ContinuousOn (α k) D)
    (θ₂ : EuclideanSpace ℝ (Fin K₂)) : ContinuousOn (linParamAlpha α θ₂) D := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  refine (continuousOn_finsetSum Finset.univ (f := fun k x ↦ θ₂.ofLp k * α k x i j)
    fun k _ ↦ continuousOn_const.mul (continuousOn_matrix_elem (hα k) i j)).congr
    fun x _ ↦ ?_
  simp [linParamAlpha, Matrix.sum_apply, Matrix.smul_apply]

private noncomputable def basisFeatureMatrix {n q K₁ K₂ : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ)
    (α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (x : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin q)) : Matrix (Fin q) (Fin K₁ ⊕ Fin K₂) ℝ :=
  Matrix.of fun j k ↦ match k with
    | Sum.inl k₁ => (mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ β k₁ x) j
    | Sum.inr k₂ => (mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ (α k₂ x *ᵥ v.ofLp)) j

private noncomputable def nominalClosedLoopResidual {n q : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (x : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  v - WithLp.toLp 2 (mimoNormalDrift f_p h_p γ x +
    mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ (β_m x + α_m x *ᵥ v.ofLp))

private lemma basisFeatureMatrix_mulVec {n q K₁ K₂ : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ)
    (α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (x : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    basisFeatureMatrix f_p g_p h_p γ β α x v *ᵥ θ.ofLp =
      mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ
        (linParamBeta β (paramTheta1 θ) x + linParamAlpha α (paramTheta2 θ) x *ᵥ v.ofLp) := by
  ext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [basisFeatureMatrix, Matrix.of_apply]
  rw [Matrix.mulVec_add, Pi.add_apply, linParamBeta_def, linParamAlpha_def, Matrix.sum_mulVec,
    Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm, paramTheta1_ofLp]
  · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
      paramTheta2_ofLp]

private lemma closedLoopOutputMap_linParam_sub {n q K₁ K₂ : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ)
    (α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) (x : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    v - closedLoopOutputMap f_p g_p h_p γ β_m α_m (linParamBeta β) (linParamAlpha α)
        (paramTheta1 θ, paramTheta2 θ) x v =
      nominalClosedLoopResidual f_p g_p h_p γ β_m α_m x v -
        WithLp.toLp 2 (basisFeatureMatrix f_p g_p h_p γ β α x v *ᵥ θ.ofLp) := by
  ext j
  simp only [PiLp.sub_apply, closedLoopOutputMap_def, learnedController_def,
    nominalClosedLoopResidual, basisFeatureMatrix_mulVec]
  have hre : (β_m x + linParamBeta β (paramTheta1 θ) x) +
      (α_m x + linParamAlpha α (paramTheta2 θ) x) *ᵥ v.ofLp =
      (β_m x + α_m x *ᵥ v.ofLp) +
        (linParamBeta β (paramTheta1 θ) x +
          linParamAlpha α (paramTheta2 θ) x *ᵥ v.ofLp) := by
    rw [Matrix.add_mulVec]; abel
  rw [hre, Matrix.mulVec_add, ← add_assoc, Pi.add_apply]
  ring

private lemma continuousOn_basisFeatureMatrix {n q K₁ K₂ : ℕ} {D : Set (Fin n → ℝ)}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    (hAp : ContinuousOn (mimoDecouplingMatrix f_p g_p h_p γ) D)
    (hβ : ∀ k, ContinuousOn (β k) D) (hα : ∀ k, ContinuousOn (α k) D) :
    ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
      basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := by
  refine continuousOn_matrix_of_entries fun j k ↦ ?_
  cases k with
  | inl k₁ =>
    exact (continuousOn_pi.mp (continuousOn_matrix_mulVec_prod hAp
      ((hβ k₁).comp (continuousOn_prod_fst D) fun _ hp ↦ hp.1))) j
  | inr k₂ =>
    exact (continuousOn_pi.mp (continuousOn_matrix_mulVec_prod hAp
      (continuousOn_matrix_mulVec_prod (hα k₂) (continuousOn_prod_snd_ofLp D)))) j

private lemma continuousOn_nominalClosedLoopResidual {n q : ℕ} {D : Set (Fin n → ℝ)}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    (hbp : ContinuousOn (mimoNormalDrift f_p h_p γ) D)
    (hAp : ContinuousOn (mimoDecouplingMatrix f_p g_p h_p γ) D)
    (hβm : ContinuousOn β_m D) (hαm : ContinuousOn α_m D) :
    ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
      nominalClosedLoopResidual f_p g_p h_p γ β_m α_m p.1 p.2)
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := by
  have hctrl := (hβm.comp (continuousOn_prod_fst D) fun _ hp ↦ hp.1).add
    (continuousOn_matrix_mulVec_prod hαm (continuousOn_prod_snd_ofLp D))
  have hW := (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp_continuousOn
    ((hbp.comp (continuousOn_prod_fst D) fun _ hp ↦ hp.1).add
      (continuousOn_matrix_mulVec_prod hAp hctrl))
  exact continuousOn_snd.sub hW

private lemma norm_sq_toLp_mulVec {q r : Type*} [Fintype q] [Fintype r]
    (M : Matrix q r ℝ) (v : r → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = ∑ i : r, ∑ j : r, v i * (Mᵀ * M) i j * v j := by
  rw [← real_inner_self_eq_norm_sq, Optimization.inner_eq_dotProduct_ofLp]
  change dotProduct (M *ᵥ v) (M *ᵥ v) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private noncomputable def linParamGramian {n q K₁ K₂ : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ)
    (β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ) (α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (X : Measure (Fin n → ℝ)) : Matrix (Fin K₁ ⊕ Fin K₂) (Fin K₁ ⊕ Fin K₂) ℝ :=
  Matrix.of fun i j ↦ ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
    ((basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2)ᵀ *
      basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2) i j ∂(X.prod (unitBallMeasure q))

private noncomputable def linParamLinearTerm {n q K₁ K₂ : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ) (β_m : (Fin n → ℝ) → Fin q → ℝ)
    (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ) (β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ)
    (α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ) (X : Measure (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) :=
  WithLp.toLp 2 fun i ↦ ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
    (-2 * ((basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2)ᵀ *ᵥ
      (nominalClosedLoopResidual f_p g_p h_p γ β_m α_m p.1 p.2).ofLp) i)
      ∂(X.prod (unitBallMeasure q))

private lemma linParamGramian_isSymm {n q K₁ K₂ : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (h_p : (Fin n → ℝ) → Fin q → ℝ) (γ : Fin q → ℕ) (β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ)
    (α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ) (X : Measure (Fin n → ℝ)) :
    (linParamGramian f_p g_p h_p γ β α X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, linParamGramian, Matrix.of_apply]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hsym : ((basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2)ᵀ *
      basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2)ᵀ =
      (basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2)ᵀ *
        basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (congrArg (fun M ↦ M j i) hsym).symm

private lemma inner_linParamGramian_eq {n q K₁ K₂ : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    (hAp : ContinuousOn (mimoDecouplingMatrix f_p g_p h_p γ) D)
    (hβ : ∀ k, ContinuousOn (β k) D) (hα : ∀ k, ContinuousOn (α k) D)
    (z : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    inner ℝ z (Optimization.euclideanLin (linParamGramian f_p g_p h_p γ β α X) z) =
      ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
        ‖WithLp.toLp 2 (basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2 *ᵥ z.ofLp)‖ ^ 2
        ∂(X.prod (unitBallMeasure q)) := by
  let μ := X.prod (unitBallMeasure q)
  let M := fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
    basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2
  have hMcont := continuousOn_basisFeatureMatrix hAp hβ hα
  have hint_gram : ∀ i j : Fin K₁ ⊕ Fin K₂,
      Integrable (fun p ↦ ((M p)ᵀ * M p) i j) μ := fun i j ↦ by
    refine integrable_of_continuousOn_prod hsupp hD ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum Finset.univ fun r _ ↦
      (continuousOn_matrix_elem hMcont r i).mul (continuousOn_matrix_elem hMcont r j)
  have hint_term : ∀ i j : Fin K₁ ⊕ Fin K₂,
      Integrable (fun p ↦ z.ofLp i * ((M p)ᵀ * M p) i j * z.ofLp j) μ := fun i j ↦
    ((hint_gram i j).const_mul (z.ofLp i)).mul_const (z.ofLp j)
  have hint_row : ∀ i : Fin K₁ ⊕ Fin K₂,
      Integrable (fun p ↦ ∑ j : Fin K₁ ⊕ Fin K₂, z.ofLp i * ((M p)ᵀ * M p) i j * z.ofLp j) μ :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j
  rw [Optimization.inner_euclideanLin_right]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc ∑ i, ∑ j, z.ofLp i * (linParamGramian f_p g_p h_p γ β α X i j * z.ofLp j)
      = ∑ i, ∑ j, ∫ p, z.ofLp i * ((M p)ᵀ * M p) i j * z.ofLp j ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [linParamGramian, Matrix.of_apply, ← mul_assoc, ← integral_const_mul,
          ← integral_mul_const]
    _ = ∑ i, ∫ p, (∑ j, z.ofLp i * ((M p)ᵀ * M p) i j * z.ofLp j) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_term i j).symm
    _ = ∫ p, (∑ i, ∑ j, z.ofLp i * ((M p)ᵀ * M p) i j * z.ofLp j) ∂μ :=
        (integral_finsetSum _ fun i _ ↦ hint_row i).symm
    _ = ∫ p, ‖WithLp.toLp 2 (M p *ᵥ z.ofLp)‖ ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ fun p ↦ (norm_sq_toLp_mulVec (M p) z.ofLp).symm)

private lemma expectedLoss_linParam_quadratic {n q K₁ K₂ : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    (hbp : ContinuousOn (mimoNormalDrift f_p h_p γ) D)
    (hAp : ContinuousOn (mimoDecouplingMatrix f_p g_p h_p γ) D)
    (hβm : ContinuousOn β_m D) (hαm : ContinuousOn α_m D)
    (hβ : ∀ k, ContinuousOn (β k) D) (hα : ∀ k, ContinuousOn (α k) D)
    (θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) :
    expectedLoss f_p g_p h_p γ β_m α_m (linParamBeta β) (linParamAlpha α) X
        (paramTheta1 θ, paramTheta2 θ) =
      inner ℝ θ (Optimization.euclideanLin (linParamGramian f_p g_p h_p γ β α X) θ) +
      inner ℝ (linParamLinearTerm f_p g_p h_p γ β_m α_m β α X) θ +
      ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
        ‖nominalClosedLoopResidual f_p g_p h_p γ β_m α_m p.1 p.2‖ ^ 2
        ∂(X.prod (unitBallMeasure q)) := by
  let μ := X.prod (unitBallMeasure q)
  let M := fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
    basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2
  let c := fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
    nominalClosedLoopResidual f_p g_p h_p γ β_m α_m p.1 p.2
  have hMcont := continuousOn_basisFeatureMatrix hAp hβ hα
  have hccont := continuousOn_nominalClosedLoopResidual hbp hAp hβm hαm
  have hint_quad : Integrable (fun p ↦ ‖WithLp.toLp 2 (M p *ᵥ θ.ofLp)‖ ^ 2) μ := by
    refine integrable_of_continuousOn_prod hsupp hD ?_
    have hmul : ContinuousOn (fun p ↦ M p *ᵥ θ.ofLp) (D ×ˢ Metric.closedBall 0 1) := by
      rw [continuousOn_pi]; intro j
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun k _ ↦
        (continuousOn_matrix_elem hMcont j k).mul continuousOn_const
    exact (((PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp_continuousOn hmul).norm).pow 2
  have hint_lin_i : ∀ i : Fin K₁ ⊕ Fin K₂,
      Integrable (fun p ↦ -2 * ((M p)ᵀ *ᵥ (c p).ofLp) i) μ := fun i ↦ by
    refine integrable_of_continuousOn_prod hsupp hD (continuousOn_const.mul ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_matrix_elem hMcont j i).mul
        ((continuousOn_pi.mp ((PiLp.continuous_ofLp 2 _).comp_continuousOn hccont)) j)
  have hint_lin : Integrable (fun p ↦ ∑ i, (-2 * ((M p)ᵀ *ᵥ (c p).ofLp) i) * θ.ofLp i) μ :=
    integrable_finsetSum _ fun i _ ↦ (hint_lin_i i).mul_const (θ.ofLp i)
  have hint_d : Integrable (fun p ↦ ‖c p‖ ^ 2) μ :=
    integrable_of_continuousOn_prod hsupp hD ((hccont.norm).pow 2)
  have hpoint : ∀ p, pointwiseLoss f_p g_p h_p γ β_m α_m (linParamBeta β) (linParamAlpha α)
        p.1 p.2 (paramTheta1 θ, paramTheta2 θ) =
      ‖WithLp.toLp 2 (M p *ᵥ θ.ofLp)‖ ^ 2 +
      (∑ i, (-2 * ((M p)ᵀ *ᵥ (c p).ofLp) i) * θ.ofLp i) + ‖c p‖ ^ 2 := fun p ↦ by
    rw [pointwiseLoss_def, closedLoopOutputMap_linParam_sub, norm_sub_sq_real]
    change ‖c p‖ ^ 2 - 2 * inner ℝ (c p) (WithLp.toLp 2 (M p *ᵥ θ.ofLp)) +
        ‖WithLp.toLp 2 (M p *ᵥ θ.ofLp)‖ ^ 2 = _
    have hinner : -2 * inner ℝ (c p) (WithLp.toLp 2 (M p *ᵥ θ.ofLp)) =
        ∑ i, (-2 * ((M p)ᵀ *ᵥ (c p).ofLp) i) * θ.ofLp i := by
      rw [Optimization.inner_eq_dotProduct_ofLp]
      change -2 * dotProduct (c p).ofLp (M p *ᵥ θ.ofLp) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith [hinner]
  have hint_ql : Integrable (fun p ↦ ‖WithLp.toLp 2 (M p *ᵥ θ.ofLp)‖ ^ 2 +
      ∑ i, (-2 * ((M p)ᵀ *ᵥ (c p).ofLp) i) * θ.ofLp i) μ := hint_quad.add hint_lin
  change (∫ p, pointwiseLoss f_p g_p h_p γ β_m α_m (linParamBeta β) (linParamAlpha α)
      p.1 p.2 (paramTheta1 θ, paramTheta2 θ) ∂μ) = _
  simp_rw [hpoint]
  rw [integral_add hint_ql hint_d, integral_add hint_quad hint_lin,
    ← inner_linParamGramian_eq hsupp hD hAp hβ hα θ]
  congr 2
  rw [Optimization.inner_eq_dotProduct_ofLp, dotProduct,
    integral_finsetSum _ fun i _ ↦ (hint_lin_i i).mul_const (θ.ofLp i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const]
  rfl

private lemma strongConvexOn_quadratic_of_rayleigh_ge {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (F : EuclideanSpace ℝ ι) (d : ℝ)
    {Θ : Set (EuclideanSpace ℝ ι)} (hΘ : Convex ℝ Θ) {lam : ℝ}
    (hray : ∀ z : EuclideanSpace ℝ ι, lam * ‖z‖ ^ 2 ≤ inner ℝ z (Optimization.euclideanLin W z)) :
    StrongConvexOn Θ (2 * lam)
      (fun θ ↦ inner ℝ θ (Optimization.euclideanLin W θ) + inner ℝ F θ + d) := by
  refine ⟨hΘ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsym : inner ℝ x (Optimization.euclideanLin W y) =
      inner ℝ y (Optimization.euclideanLin W x) := by
    rw [Optimization.inner_euclideanLin_symm hW, real_inner_comm]
  have hq : inner ℝ (a • x + b • y) (Optimization.euclideanLin W (a • x + b • y)) =
      a * inner ℝ x (Optimization.euclideanLin W x) +
      b * inner ℝ y (Optimization.euclideanLin W y) -
      a * b * inner ℝ (x - y) (Optimization.euclideanLin W (x - y)) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hsym]
    have ha1 : a * a = a - a * b := by nlinarith
    have hb1 : b * b = b - a * b := by nlinarith
    calc a * (a * inner ℝ x (Optimization.euclideanLin W x)) +
          a * (b * inner ℝ y (Optimization.euclideanLin W x)) +
          (b * (a * inner ℝ y (Optimization.euclideanLin W x)) +
            b * (b * inner ℝ y (Optimization.euclideanLin W y)))
        = (a * a) * inner ℝ x (Optimization.euclideanLin W x) +
          (b * b) * inner ℝ y (Optimization.euclideanLin W y) +
          2 * (a * b) * inner ℝ y (Optimization.euclideanLin W x) := by ring
      _ = (a - a * b) * inner ℝ x (Optimization.euclideanLin W x) +
          (b - a * b) * inner ℝ y (Optimization.euclideanLin W y) +
          2 * (a * b) * inner ℝ y (Optimization.euclideanLin W x) := by rw [ha1, hb1]
      _ = _ := by ring
  have hlin : inner ℝ F (a • x + b • y) + d = a * (inner ℝ F x + d) + b * (inner ℝ F y + d) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ F x + b * inner ℝ F y + d
        = a * inner ℝ F x + b * inner ℝ F y + (a + b) * d := by rw [hab, one_mul]
      _ = _ := by ring
  have hbound : a * b * (lam * ‖x - y‖ ^ 2) ≤
      a * b * inner ℝ (x - y) (Optimization.euclideanLin W (x - y)) :=
    mul_le_mul_of_nonneg_left (hray (x - y)) (mul_nonneg ha hb)
  have hdiv : 2 * lam / 2 = lam := by ring
  simp only [smul_eq_mul, hdiv]
  rw [hq]
  linarith [hlin, hbound]

/-- Convexity of the continuous-time learning objective under linear-in-parameter controllers. -/
theorem convexOn_expectedLoss_of_linParam {n q K₁ K₂ : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ}
    {f_m : (Fin n → ℝ) → (Fin n → ℝ)} {g_m : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_m : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    (hγ : SameRelativeDegreeOn f_p g_p h_p f_m g_m h_m D γ)
    (hfp : ContDiff ℝ ⊤ f_p) (hgp : ∀ i, ContDiff ℝ ⊤ (g_p i)) (hhp : ContDiff ℝ ⊤ h_p)
    (hfm : ContDiff ℝ ⊤ f_m) (hgm : ∀ i, ContDiff ℝ ⊤ (g_m i)) (hhm : ContDiff ℝ ⊤ h_m)
    (hβ : ∀ k, ContinuousOn (β k) D) (hα : ∀ k, ContinuousOn (α k) D)
    {Θ : Set (EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂))} (hΘ : Convex ℝ Θ) :
    ConvexOn ℝ Θ (fun θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) ↦
      expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
        (linearizingAlpha f_m g_m h_m γ) (linParamBeta β) (linParamAlpha α)
        X (paramTheta1 θ, paramTheta2 θ)) := by
  have hbp := continuousOn_mimoNormalDrift hfp hhp D γ
  have hAp := continuousOn_mimoDecouplingMatrix hfp hgp hhp D γ
  have hβm := continuousOn_linearizingBeta hfm hgm hhm hγ.2
  have hαm := continuousOn_linearizingAlpha hfm hgm hhm hγ.2
  have hsc := strongConvexOn_quadratic_of_rayleigh_ge (linParamGramian_isSymm f_p g_p h_p γ β α X)
    (linParamLinearTerm f_p g_p h_p γ
      (linearizingBeta f_m g_m h_m γ) (linearizingAlpha f_m g_m h_m γ) β α X)
    (∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
      ‖nominalClosedLoopResidual f_p g_p h_p γ
        (linearizingBeta f_m g_m h_m γ) (linearizingAlpha f_m g_m h_m γ) p.1 p.2‖ ^ 2
      ∂(X.prod (unitBallMeasure q))) hΘ (lam := 0) fun z ↦ by
    rw [zero_mul, inner_linParamGramian_eq hsupp hD hAp hβ hα z]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [mul_zero, strongConvexOn_zero] at hsc
  refine ⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa only [← expectedLoss_linParam_quadratic hsupp hD hbp hAp hβm hαm hβ hα] using
    hsc.2 hx hy ha hb hab

private lemma eq_zero_of_integral_norm_sq_eq_zero {n q : ℕ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    {F : Type*} [NormedAddCommGroup F]
    {φ : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) → F}
    (hφ : ContinuousOn φ (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1))
    (hint : ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
      ‖φ p‖ ^ 2 ∂(X.prod (unitBallMeasure q)) = 0) :
    ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, φ (x, v) = 0 := by
  have : IsProbabilityMeasure (unitBallMeasure q) := isProbabilityMeasure_unitBallMeasure q
  let μ := X.prod (unitBallMeasure q)
  have hint_sq : Integrable (fun p ↦ ‖φ p‖ ^ 2) μ :=
    integrable_of_continuousOn_prod hsupp hD ((hφ.norm).pow 2)
  have hae : (fun p ↦ ‖φ p‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq).mp hint
  intro x hx v hv
  by_contra hne
  have hpos : 0 < ‖φ (x, v)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcont_at : ContinuousWithinAt (fun p ↦ ‖φ p‖ ^ 2)
      (D ×ˢ Metric.closedBall 0 1) (x, v) :=
    ((hφ.norm).pow 2).continuousWithinAt ⟨hx, hv⟩
  have hmem_nhds : (fun p ↦ ‖φ p‖ ^ 2) ⁻¹' Set.Ioi (‖φ (x, v)‖ ^ 2 / 2) ∈
      𝓝[D ×ˢ Metric.closedBall 0 1] (x, v) :=
    hcont_at.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (half_lt_self hpos))
  rw [mem_nhdsWithin] at hmem_nhds
  obtain ⟨U, hUopen, hxU, hUsub⟩ := hmem_nhds
  have hU_nhds : U ∈ 𝓝 x ×ˢ 𝓝 v := by
    rw [← nhds_prod_eq]
    exact hUopen.mem_nhds hxU
  obtain ⟨UX, hUX_nhds, UV, hUV_nhds, hUV_sub⟩ := Filter.mem_prod_iff.mp hU_nhds
  obtain ⟨UX', hUX'_sub, hUX'open, hxUX'⟩ := mem_nhds_iff.mp hUX_nhds
  obtain ⟨UV', hUV'_sub, hUV'open, hvUV'⟩ := mem_nhds_iff.mp hUV_nhds
  have hUX_pos : 0 < X (UX' ∩ D) := by
    have hpos_open : 0 < X UX' := by
      rw [← hsupp] at hx
      exact (Measure.mem_support_iff_forall x).mp hx UX' (hUX'open.mem_nhds hxUX')
    have hcompl : X Dᶜ = 0 := hsupp ▸ Measure.measure_compl_support
    have hle : X UX' ≤ X (UX' ∩ D) + X Dᶜ :=
      (measure_mono (μ := X) fun y hy ↦ by
        by_cases hyD : y ∈ D <;> [exact Or.inl ⟨hy, hyD⟩; exact Or.inr hyD]).trans
        (measure_union_le _ _)
    rw [hcompl, add_zero] at hle
    exact hpos_open.trans_le hle
  have hUV_pos : 0 < unitBallMeasure q (UV' ∩ Metric.closedBall 0 1) := by
    have hpos_open : 0 < unitBallMeasure q UV' := by
      rw [← support_unitBallMeasure q] at hv
      exact (Measure.mem_support_iff_forall v).mp hv UV' (hUV'open.mem_nhds hvUV')
    have hcompl : unitBallMeasure q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)ᶜ = 0 :=
      support_unitBallMeasure q ▸ Measure.measure_compl_support
    have hle : unitBallMeasure q UV' ≤
        unitBallMeasure q (UV' ∩ Metric.closedBall 0 1) +
          unitBallMeasure q (Metric.closedBall 0 1)ᶜ :=
      (measure_mono (μ := unitBallMeasure q) fun w hw ↦ by
        by_cases hwB : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 <;>
          [exact Or.inl ⟨hw, hwB⟩; exact Or.inr hwB]).trans
        (measure_union_le _ _)
    rw [hcompl, add_zero] at hle
    exact hpos_open.trans_le hle
  have hprod_pos : 0 < μ ((UX' ∩ D) ×ˢ (UV' ∩ Metric.closedBall 0 1)) := by
    change 0 < (X.prod (unitBallMeasure q)) ((UX' ∩ D) ×ˢ (UV' ∩ Metric.closedBall 0 1))
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hUX_pos.ne' hUV_pos.ne'
  have hsub_ae : (UX' ∩ D) ×ˢ (UV' ∩ Metric.closedBall 0 1) ⊆ {p | ‖φ p‖ ^ 2 ≠ 0} := by
    intro p ⟨⟨hpX, hpD⟩, ⟨hpV, hpB⟩⟩
    exact (lt_trans (half_pos hpos) (hUsub ⟨hUV_sub ⟨hUX'_sub hpX, hUV'_sub hpV⟩, ⟨hpD, hpB⟩⟩)).ne'
  have hzero_set : μ {p | ‖φ p‖ ^ 2 ≠ 0} = 0 := ae_iff.mp hae
  exact hprod_pos.ne' (measure_mono_null hsub_ae hzero_set)

private lemma linParamGramian_posDef {n q K₁ K₂ : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    (hγp : HasVectorRelativeDegreeOn f_p g_p h_p D γ)
    (hAp : ContinuousOn (mimoDecouplingMatrix f_p g_p h_p γ) D)
    (hβ : ∀ k, ContinuousOn (β k) D) (hα : ∀ k, ContinuousOn (α k) D)
    (hβ_li : LinearIndependent ℝ (fun k (x : D) ↦ β k x))
    (hα_li : LinearIndependent ℝ (fun k (x : D) ↦ α k x)) :
    (linParamGramian f_p g_p h_p γ β α X).PosDef := by
  refine (Matrix.posDef_iff_dotProduct_mulVec).mpr
    ⟨linParamGramian_isSymm f_p g_p h_p γ β α X, fun z_raw hz_raw ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) := WithLp.toLp 2 z_raw
  have hz : z ≠ 0 := fun h ↦ hz_raw (congrArg WithLp.ofLp h)
  change 0 < dotProduct z.ofLp (linParamGramian f_p g_p h_p γ β α X *ᵥ z.ofLp)
  rw [← Optimization.inner_euclideanLin_right]
  have hnonneg : 0 ≤ inner ℝ z
      (Optimization.euclideanLin (linParamGramian f_p g_p h_p γ β α X) z) := by
    rw [inner_linParamGramian_eq hsupp hD hAp hβ hα z]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ hz ?_)
  rw [inner_linParamGramian_eq hsupp hD hAp hβ hα z] at hzero
  have hMcont := continuousOn_basisFeatureMatrix hAp hβ hα
  have hφcont : ContinuousOn (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q) ↦
      WithLp.toLp 2 (basisFeatureMatrix f_p g_p h_p γ β α p.1 p.2 *ᵥ z.ofLp))
      (D ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]; intro j
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      (continuousOn_matrix_elem hMcont j k).mul continuousOn_const
  have hvanish := eq_zero_of_integral_norm_sq_eq_zero hsupp hD hφcont hzero
  have hvanish_mul : ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      linParamBeta β (paramTheta1 z) x + linParamAlpha α (paramTheta2 z) x *ᵥ v.ofLp = 0 := by
    intro x hx v hv
    have h0 : mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ
        (linParamBeta β (paramTheta1 z) x + linParamAlpha α (paramTheta2 z) x *ᵥ v.ofLp) = 0 := by
      simpa [basisFeatureMatrix_mulVec] using congrArg WithLp.ofLp (hvanish x hx v hv)
    have hA_mul : (mimoDecouplingMatrix f_p g_p h_p γ x)⁻¹ *ᵥ
        (mimoDecouplingMatrix f_p g_p h_p γ x *ᵥ
          (linParamBeta β (paramTheta1 z) x +
            linParamAlpha α (paramTheta2 z) x *ᵥ v.ofLp)) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (hγp.decoupling_det_ne_zero hx)), Matrix.one_mulVec] at hA_mul
  have hz1 : ∀ k₁ : Fin K₁, z.ofLp (Sum.inl k₁) = 0 := by
    have hsum0 : ∑ k₁ : Fin K₁, z.ofLp (Sum.inl k₁) • (fun (x : D) ↦ β k₁ x) = 0 := by
      ext x j
      have hv0 : linParamBeta β (paramTheta1 z) x.1 = 0 := by
        simpa using hvanish_mul x.1 x.2 0 (Metric.mem_closedBall_self zero_le_one)
      simpa [linParamBeta_def] using congrFun hv0 j
    exact (Fintype.linearIndependent_iff.mp hβ_li) (fun k₁ ↦ z.ofLp (Sum.inl k₁)) hsum0
  have hz2 : ∀ k₂ : Fin K₂, z.ofLp (Sum.inr k₂) = 0 := by
    have hsum0 : ∑ k₂ : Fin K₂, z.ofLp (Sum.inr k₂) • (fun (x : D) ↦ α k₂ x) = 0 := by
      ext x i j
      have he_mem : PiLp.single 2 j (1 : ℝ) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
        simp [PiLp.norm_single]
      have hve := hvanish_mul x.1 x.2 (PiLp.single 2 j (1 : ℝ)) he_mem
      have hβ0 : linParamBeta β (paramTheta1 z) x.1 = 0 := by
        simp [linParamBeta_def, hz1]
      rw [hβ0, zero_add] at hve
      have hmat : linParamAlpha α (paramTheta2 z) x.1 i j = 0 := by
        simpa [Matrix.mulVec, dotProduct, PiLp.ofLp_single, Pi.single_apply] using congrFun hve i
      simpa [linParamAlpha_def] using hmat
    exact (Fintype.linearIndependent_iff.mp hα_li) (fun k₂ ↦ z.ofLp (Sum.inr k₂)) hsum0
  ext k
  cases k with
  | inl k₁ => exact hz1 k₁
  | inr k₂ => exact hz2 k₂

/-- Strong convexity of the continuous-time learning objective under linear-in-parameter controllers
with linearly independent basis functions. -/
theorem strongConvexOn_expectedLoss_of_linParam {n q K₁ K₂ : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ}
    {f_m : (Fin n → ℝ) → (Fin n → ℝ)} {g_m : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_m : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    (hγ : SameRelativeDegreeOn f_p g_p h_p f_m g_m h_m D γ)
    (hfp : ContDiff ℝ ⊤ f_p) (hgp : ∀ i, ContDiff ℝ ⊤ (g_p i)) (hhp : ContDiff ℝ ⊤ h_p)
    (hfm : ContDiff ℝ ⊤ f_m) (hgm : ∀ i, ContDiff ℝ ⊤ (g_m i)) (hhm : ContDiff ℝ ⊤ h_m)
    (hβ : ∀ k, ContinuousOn (β k) D) (hα : ∀ k, ContinuousOn (α k) D)
    (hβ_li : LinearIndependent ℝ (fun k (x : D) ↦ β k x))
    (hα_li : LinearIndependent ℝ (fun k (x : D) ↦ α k x))
    {Θ : Set (EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂))} (hΘ : Convex ℝ Θ) :
    ∃ m : ℝ, 0 < m ∧ StrongConvexOn Θ m (fun θ : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) ↦
      expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
        (linearizingAlpha f_m g_m h_m γ) (linParamBeta β) (linParamAlpha α)
        X (paramTheta1 θ, paramTheta2 θ)) := by
  have hbp := continuousOn_mimoNormalDrift hfp hhp D γ
  have hAp := continuousOn_mimoDecouplingMatrix hfp hgp hhp D γ
  have hβm := continuousOn_linearizingBeta hfm hgm hhm hγ.2
  have hαm := continuousOn_linearizingAlpha hfm hgm hhm hγ.2
  have heq_quad := expectedLoss_linParam_quadratic hsupp hD hbp hAp hβm hαm hβ hα
  have hW := linParamGramian_posDef hsupp hD hγ.1 hAp hβ hα hβ_li hα_li
  rcases isEmpty_or_nonempty (Fin K₁ ⊕ Fin K₂) with h_empty | h_ne
  · refine ⟨1, zero_lt_one, ⟨hΘ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    rw [← add_smul, hab, one_smul]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, smul_eq_mul]
    set Lx := expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
      (linearizingAlpha f_m g_m h_m γ) (linParamBeta β) (linParamAlpha α)
      X (paramTheta1 x, paramTheta2 x)
    calc Lx = (a + b) * Lx := by rw [hab, one_mul]
      _ ≤ a * Lx + b * Lx := by linarith [show (a + b) * Lx = a * Lx + b * Lx by ring]
  · obtain ⟨k₀⟩ := h_ne
    let S : Set (EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨PiLp.single 2 k₀ (1 : ℝ), by simp [S, PiLp.norm_single]⟩
    let rayleigh : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) → ℝ := fun z ↦
      inner ℝ z (Optimization.euclideanLin (linParamGramian f_p g_p h_p γ β α X) z)
    have hray_cont : Continuous rayleigh := Continuous.inner continuous_id
      (Optimization.euclideanLin
        (linParamGramian f_p g_p h_p γ β α X)).continuous_of_finiteDimensional
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)) 1).exists_isMinOn
        hS_ne hray_cont.continuousOn
    have hz₀_ne : z₀ ≠ 0 := by
      have hn : ‖z₀‖ = 1 := by simpa [S] using hz₀_mem
      exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    have hlam_pos : 0 < rayleigh z₀ := Optimization.inner_euclideanLin_pos_of_posDef hW hz₀_ne
    have hray_bound : ∀ z : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂),
        rayleigh z₀ * ‖z‖ ^ 2 ≤ rayleigh z := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; simp [rayleigh]
      · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let u : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) := (‖z‖⁻¹) • z
        have hu_mem : u ∈ S := by simp [u, S, norm_smul, inv_mul_cancel₀ hnz.ne']
        have hmin_u : rayleigh z₀ ≤ rayleigh u := hz₀_min hu_mem
        have hscale : rayleigh u = (‖z‖⁻¹) ^ 2 * rayleigh z := by
          change inner ℝ ((‖z‖⁻¹) • z)
              (Optimization.euclideanLin (linParamGramian f_p g_p h_p γ β α X) ((‖z‖⁻¹) • z)) = _
          rw [LinearMap.map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hscale] at hmin_u
        calc rayleigh z₀ * ‖z‖ ^ 2
            ≤ ((‖z‖⁻¹) ^ 2 * rayleigh z) * ‖z‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖z‖)
          _ = rayleigh z := by field_simp [hnz.ne']
    refine ⟨2 * rayleigh z₀, by positivity, hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsc := strongConvexOn_quadratic_of_rayleigh_ge hW.isSymm_real
      (linParamLinearTerm f_p g_p h_p γ
        (linearizingBeta f_m g_m h_m γ) (linearizingAlpha f_m g_m h_m γ) β α X)
      (∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin q),
        ‖nominalClosedLoopResidual f_p g_p h_p γ
          (linearizingBeta f_m g_m h_m γ) (linearizingAlpha f_m g_m h_m γ) p.1 p.2‖ ^ 2
        ∂(X.prod (unitBallMeasure q))) hΘ hray_bound
    simpa only [← heq_quad] using hsc.2 hx hy ha hb hab

/-- Uniqueness of the global and local minimizer of the continuous-time learning objective under
linear-in-parameter controllers with exact plant recovery. -/
theorem unique_minimizer_expectedLoss_of_linParam {n q K₁ K₂ : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ}
    {f_m : (Fin n → ℝ) → (Fin n → ℝ)} {g_m : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_m : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    {β : Fin K₁ → (Fin n → ℝ) → Fin q → ℝ}
    {α : Fin K₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D)
    (hγ : SameRelativeDegreeOn f_p g_p h_p f_m g_m h_m D γ)
    (hfp : ContDiff ℝ ⊤ f_p) (hgp : ∀ i, ContDiff ℝ ⊤ (g_p i)) (hhp : ContDiff ℝ ⊤ h_p)
    (hfm : ContDiff ℝ ⊤ f_m) (hgm : ∀ i, ContDiff ℝ ⊤ (g_m i)) (hhm : ContDiff ℝ ⊤ h_m)
    (hβ : ∀ k, ContinuousOn (β k) D) (hα : ∀ k, ContinuousOn (α k) D)
    (hβ_li : LinearIndependent ℝ (fun k (x : D) ↦ β k x))
    (hα_li : LinearIndependent ℝ (fun k (x : D) ↦ α k x))
    {Θ : Set (EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂))} (hΘ : Convex ℝ Θ)
    {θstar : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)} (hθstar : θstar ∈ Θ)
    (heq : ∀ x ∈ D, ∀ v : EuclideanSpace ℝ (Fin q),
      learnedController (linearizingBeta f_m g_m h_m γ) (linearizingAlpha f_m g_m h_m γ)
          (linParamBeta β) (linParamAlpha α) (paramTheta1 θstar, paramTheta2 θstar) x v =
        mimoFeedbackLinearizingInput f_p g_p h_p γ x v.ofLp) :
    let L : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) → ℝ := fun θ ↦
      expectedLoss f_p g_p h_p γ (linearizingBeta f_m g_m h_m γ)
        (linearizingAlpha f_m g_m h_m γ) (linParamBeta β) (linParamAlpha α)
        X (paramTheta1 θ, paramTheta2 θ)
    (IsMinOn L Θ θstar ∧ ∀ θ ∈ Θ, IsMinOn L Θ θ → θ = θstar) ∧
      (IsLocalMinOn L Θ θstar ∧ ∀ θ ∈ Θ, IsLocalMinOn L Θ θ → θ = θstar) := by
  dsimp only
  set β_m := linearizingBeta f_m g_m h_m γ
  set α_m := linearizingAlpha f_m g_m h_m γ
  set L : EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂) → ℝ := fun θ ↦
    expectedLoss f_p g_p h_p γ β_m α_m (linParamBeta β) (linParamAlpha α)
      X (paramTheta1 θ, paramTheta2 θ)
  let Θ' : Set (EuclideanSpace ℝ (Fin K₁) × EuclideanSpace ℝ (Fin K₂)) :=
    {p | ∃ θ ∈ Θ, p = (paramTheta1 θ, paramTheta2 θ)}
  have hmin_raw : IsMinOn (expectedLoss f_p g_p h_p γ β_m α_m (linParamBeta β) (linParamAlpha α) X)
      Θ' (paramTheta1 θstar, paramTheta2 θstar) :=
    (isMinOn_expectedLoss_of_eq_plant (Θ := Θ') hsupp hD hγ hfp hgp hhp hfm hgm hhm
      (fun _ ⟨θ, _, hp⟩ ↦ hp ▸ continuousOn_linParamBeta hβ (paramTheta1 θ))
      (fun _ ⟨θ, _, hp⟩ ↦ hp ▸ continuousOn_linParamAlpha hα (paramTheta2 θ))
      ⟨θstar, hθstar, rfl⟩ fun x hx v _ ↦ heq x hx v).2
  have hmin : IsMinOn L Θ θstar := fun θ hθ ↦ hmin_raw ⟨θ, hθ, rfl⟩
  obtain ⟨m, hm_pos, hsc⟩ := strongConvexOn_expectedLoss_of_linParam hsupp hD hγ
    hfp hgp hhp hfm hgm hhm hβ hα hβ_li hα_li hΘ
  have hstrict : StrictConvexOn ℝ Θ L := hsc.strictConvexOn hm_pos
  have huniq : ∀ θ ∈ Θ, IsMinOn L Θ θ → θ = θstar := fun θ hθ hθmin ↦
    hstrict.eq_of_isMinOn hθmin hmin hθ hθstar
  exact ⟨⟨hmin, huniq⟩, ⟨hmin.isLocalMinOn, fun θ hθ hθloc ↦
    huniq θ hθ (IsMinOn.of_isLocalMinOn_of_convexOn hθ hθloc hstrict.convexOn)⟩⟩

end LinearInParameter

/-! ### 6. Joint Non-Vacuous Coupled MIMO Witness -/

section Witness

/-- Nominal drift vector field `f_m(x) = (x₁, 0, x₃, 0)` (distinct from
`witnessMimoDrift`). -/
def witnessNominalDrift (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 1, 0, x 3, 0]

/-- Definitional unfolding of `witnessNominalDrift`. -/
theorem witnessNominalDrift_def (x : Fin 4 → ℝ) :
    witnessNominalDrift x = ![x 1, 0, x 3, 0] := rfl
/-- Nominal input vector fields `g_m,₀(x) = (0, 1, 0, 0)` and `g_m,₁(x) = (0, 0, 0, 1)`
(distinct from `witnessMimoInput`). -/
def witnessNominalInput : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  ![fun _ ↦ ![0, 1, 0, 0], fun _ ↦ ![0, 0, 0, 1]]
/-- Definitional unfolding of `witnessNominalInput`. -/
theorem witnessNominalInput_def :
    witnessNominalInput = ![fun _ : Fin 4 → ℝ ↦ ![0, 1, 0, 0], fun _ ↦ ![0, 0, 0, 1]] := rfl
/-- Compact state-space box `[-1, 1]^4` in `Fin 4 → ℝ`. -/
def witnessBoxD : Set (Fin 4 → ℝ) := Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc (-1 : ℝ) 1)
/-- Definitional unfolding of `witnessBoxD`. -/
theorem witnessBoxD_def :
    witnessBoxD = Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc (-1 : ℝ) 1) := rfl
/-- Normalized uniform state probability measure on `witnessBoxD`. -/
noncomputable def witnessStateMeasure : Measure (Fin 4 → ℝ) :=
  ProbabilityTheory.cond volume witnessBoxD
/-- Definitional unfolding of `witnessStateMeasure`. -/
theorem witnessStateMeasure_def :
    witnessStateMeasure = ProbabilityTheory.cond volume witnessBoxD := rfl
/-- Basis vector `β₀(x)` matching the drift-cancellation mismatch `β_p(x) - β_m(x)`. -/
def witnessBetaBasis : Fin 1 → (Fin 4 → ℝ) → Fin 2 → ℝ :=
  fun _ x ↦ ![-2 * x 2 * (x 3 + x 0 ^ 2),
    2 * x 0 * x 2 * (x 3 + x 0 ^ 2) - 2 * x 0 * (x 1 + x 2 ^ 2)]
/-- Definitional unfolding of `witnessBetaBasis`. -/
theorem witnessBetaBasis_def (k : Fin 1) (x : Fin 4 → ℝ) :
    witnessBetaBasis k x = ![-2 * x 2 * (x 3 + x 0 ^ 2),
      2 * x 0 * x 2 * (x 3 + x 0 ^ 2) - 2 * x 0 * (x 1 + x 2 ^ 2)] := rfl
/-- Basis matrix `α₀(x)` matching the gain mismatch `α_p(x) - α_m(x)`. -/
def witnessAlphaBasis : Fin 1 → (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ x ↦ !![0, 0; -x 0, 0]
/-- Definitional unfolding of `witnessAlphaBasis`. -/
theorem witnessAlphaBasis_def (k : Fin 1) (x : Fin 4 → ℝ) :
    witnessAlphaBasis k x = !![0, 0; -x 0, 0] := rfl
/-- Exact recovery parameter `θ* = (1, 1)` in `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
noncomputable def witnessThetaStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim ![1] ![1])
/-- Definitional unfolding of `witnessThetaStar`. -/
theorem witnessThetaStar_def :
    witnessThetaStar = WithLp.toLp 2 (Sum.elim ![1] ![1]) := rfl

private lemma witnessNominal_lieDeriv_one_zero :
    Dynamics.lieDeriv witnessNominalDrift (fun y ↦ witnessMimoOutput y 0) =
      fun y : Fin 4 → ℝ ↦ y 1 := by
  funext y
  rw [show (fun y ↦ witnessMimoOutput y 0) = fun y : Fin 4 → ℝ ↦ y 0 from
    funext fun z ↦ by simp [witnessMimoOutput_def]]
  rw [Dynamics.lieDeriv_apply, witnessNominalDrift_def]; simp

private lemma witnessNominal_lieDeriv_one_one :
    Dynamics.lieDeriv witnessNominalDrift (fun y ↦ witnessMimoOutput y 1) =
      fun y : Fin 4 → ℝ ↦ y 3 := by
  funext y
  rw [show (fun y ↦ witnessMimoOutput y 1) = fun y : Fin 4 → ℝ ↦ y 2 from
    funext fun z ↦ by simp [witnessMimoOutput_def]]
  rw [Dynamics.lieDeriv_apply, witnessNominalDrift_def]; simp

/-- Decoupling matrix of the nominal model `(witnessNominalDrift, witnessNominalInput,
witnessMimoOutput)` at vector relative degree `![2, 2]`. -/
theorem witnessNominal_decouplingMatrix (x : Fin 4 → ℝ) :
    mimoDecouplingMatrix witnessNominalDrift witnessNominalInput
        witnessMimoOutput ![2, 2] x = 1 := by
  ext j i; rw [mimoDecouplingMatrix_apply, Matrix.one_apply]
  fin_cases j
  · fin_cases i <;>
      simp [witnessNominal_lieDeriv_one_zero, Dynamics.lieDeriv_apply, witnessNominalInput_def]
  · fin_cases i <;>
      simp [witnessNominal_lieDeriv_one_one, Dynamics.lieDeriv_apply, witnessNominalInput_def]

/-- The nominal model `(witnessNominalDrift, witnessNominalInput, witnessMimoOutput)`
has vector relative degree `![2, 2]` on `Set.univ`. -/
theorem witnessNominal_hasVectorRelativeDegreeOn :
    HasVectorRelativeDegreeOn witnessNominalDrift witnessNominalInput
      witnessMimoOutput Set.univ ![2, 2] := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j k hk i x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hk0 : k = 0 := by fin_cases j <;> (dsimp at hk; omega)
    subst hk0; rw [Dynamics.iteratedLieDeriv_zero]
    fin_cases j <;> fin_cases i <;>
      simp [witnessMimoOutput_def, Dynamics.lieDeriv_apply, witnessNominalInput_def]
  · rw [witnessNominal_decouplingMatrix, Matrix.det_one]; exact one_ne_zero

/-- Normal drift of the nominal model `(witnessNominalDrift, witnessMimoOutput)` at
vector relative degree `![2, 2]` vanishes identically. -/
theorem witnessNominal_normalDrift (x : Fin 4 → ℝ) :
    mimoNormalDrift witnessNominalDrift witnessMimoOutput ![2, 2] x = 0 := by
  ext j; rw [mimoNormalDrift_apply, Pi.zero_apply]; fin_cases j
  · simp [witnessNominal_lieDeriv_one_zero, Dynamics.lieDeriv_apply, witnessNominalDrift_def]
  · simp [witnessNominal_lieDeriv_one_one, Dynamics.lieDeriv_apply, witnessNominalDrift_def]

/-- `witnessStateMeasure` is a probability measure on `Fin 4 → ℝ`. -/
theorem witnessStateMeasure_isProbability : IsProbabilityMeasure witnessStateMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · have hvol : volume witnessBoxD = ∏ _ : Fin 4, ENNReal.ofReal (1 - (-1 : ℝ)) := by
      rw [witnessBoxD, MeasureTheory.volume_pi_pi]
      exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc
    rw [hvol]; norm_num
  · exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne

/-- The topological support of `witnessStateMeasure` is `witnessBoxD`. -/
theorem witnessStateMeasure_support : witnessStateMeasure.support = witnessBoxD := by
  have hclosed : IsClosed witnessBoxD := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hcl : closure (interior witnessBoxD) = witnessBoxD := by
    rw [witnessBoxD, interior_pi_set Set.finite_univ, closure_pi_set]
    congr 1; ext _; rw [interior_Icc, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact support_cond_of_closure_interior_eq hclosed hcl
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne

/-- Joint non-vacuous coupled MIMO witness instantiating `unique_minimizer_expectedLoss_of_linParam`
on `witnessMimoDrift`, `witnessMimoInput`, `witnessMimoOutput`,
`witnessBoxD`, `witnessStateMeasure`, and the distinct nominal model `(witnessNominalDrift,
witnessNominalInput, witnessMimoOutput)`. -/
theorem witnessContinuousOpt_unique_minimizer :
    let β_m := linearizingBeta witnessNominalDrift witnessNominalInput
      witnessMimoOutput ![2, 2]
    let α_m := linearizingAlpha witnessNominalDrift witnessNominalInput
      witnessMimoOutput ![2, 2]
    let L : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun θ ↦
      expectedLoss witnessMimoDrift witnessMimoInput witnessMimoOutput
        ![2, 2] β_m α_m (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis)
        witnessStateMeasure (paramTheta1 θ, paramTheta2 θ)
    let Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := paramProductSet Set.univ Set.univ
    (witnessNominalDrift ![0, 0, 1, 0] ≠ witnessMimoDrift ![0, 0, 1, 0]) ∧
    (witnessNominalInput 0 ![1, 0, 0, 0] ≠ witnessMimoInput 0 ![1, 0, 0, 0]) ∧
    (IsMinOn L Θ witnessThetaStar ∧ ∀ θ ∈ Θ, IsMinOn L Θ θ → θ = witnessThetaStar) ∧
    (IsLocalMinOn L Θ witnessThetaStar ∧ ∀ θ ∈ Θ, IsLocalMinOn L Θ θ → θ = witnessThetaStar) ∧
    (L witnessThetaStar = 0) := by
  have : IsProbabilityMeasure witnessStateMeasure := witnessStateMeasure_isProbability
  have hD_comp : IsCompact witnessBoxD := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hγ : SameRelativeDegreeOn witnessMimoDrift witnessMimoInput
      witnessMimoOutput witnessNominalDrift witnessNominalInput
      witnessMimoOutput witnessBoxD ![2, 2] :=
    ⟨witnessMimo_hasVectorRelativeDegreeOn.mono (Set.subset_univ _),
      witnessNominal_hasVectorRelativeDegreeOn.mono (Set.subset_univ _)⟩
  have hfm : ContDiff ℝ ⊤ witnessNominalDrift := by
    rw [contDiff_pi]; intro i
    fin_cases i <;> first | exact contDiff_const | exact contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) _
  have hgm : ∀ i : Fin 2, ContDiff ℝ ⊤ (witnessNominalInput i) := fun i ↦ by
    fin_cases i <;> rw [contDiff_pi] <;> intro j <;> fin_cases j <;> exact contDiff_const
  have hβ : ∀ k : Fin 1, ContinuousOn (witnessBetaBasis k) witnessBoxD := fun _ ↦
    (continuous_pi fun j ↦ by
      simp only [witnessBetaBasis_def]; fin_cases j <;> fun_prop).continuousOn
  have hα : ∀ k : Fin 1, ContinuousOn (witnessAlphaBasis k) witnessBoxD := fun _ ↦
    continuousOn_matrix_of_entries fun j i ↦ by
      fin_cases j <;> fin_cases i <;>
        first | exact continuousOn_const | exact (continuous_apply 0).neg.continuousOn
  have hβ_li : LinearIndependent ℝ (fun k (x : witnessBoxD) ↦ witnessBetaBasis k x) := by
    rw [linearIndependent_unique_iff]; intro h0
    let x₀ : Fin 4 → ℝ := ![0, 0, 1, 1]
    have hx₀ : x₀ ∈ witnessBoxD := fun i _ ↦ by fin_cases i <;> simp [x₀]
    have hv := congrFun (congrFun h0 ⟨x₀, hx₀⟩) 0; simp [witnessBetaBasis, x₀] at hv
  have hα_li : LinearIndependent ℝ (fun k (x : witnessBoxD) ↦ witnessAlphaBasis k x) := by
    rw [linearIndependent_unique_iff]; intro h0
    have hx₁ : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ witnessBoxD := fun i _ ↦ by fin_cases i <;> simp
    have hv := congrFun (congrFun (congrFun h0 ⟨![1, 0, 0, 0], hx₁⟩) 1) 0
    simp [witnessAlphaBasis] at hv
  have heq : ∀ x ∈ witnessBoxD, ∀ v : EuclideanSpace ℝ (Fin 2),
      learnedController
          (linearizingBeta witnessNominalDrift witnessNominalInput
            witnessMimoOutput ![2, 2])
          (linearizingAlpha witnessNominalDrift witnessNominalInput
            witnessMimoOutput ![2, 2])
          (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis)
          (paramTheta1 witnessThetaStar, paramTheta2 witnessThetaStar) x v =
        mimoFeedbackLinearizingInput witnessMimoDrift witnessMimoInput
          witnessMimoOutput ![2, 2] x v.ofLp := by
    intro x _ v
    have hβm : linearizingBeta witnessNominalDrift witnessNominalInput
        witnessMimoOutput ![2, 2] x = 0 := by
      rw [linearizingBeta_def, witnessNominal_normalDrift, neg_zero, Matrix.mulVec_zero]
    have hαm : linearizingAlpha witnessNominalDrift witnessNominalInput
        witnessMimoOutput ![2, 2] x = 1 := by
      rw [linearizingAlpha_def, witnessNominal_decouplingMatrix, inv_one]
    rw [witnessMimo_linearizes.2.1 x v.ofLp, learnedController_def, hβm, hαm,
      linParamBeta_def, linParamAlpha_def]
    ext j; fin_cases j
    · simp [witnessThetaStar, witnessBetaBasis, witnessAlphaBasis, Matrix.mulVec, dotProduct]
    · simp [witnessThetaStar, witnessBetaBasis, witnessAlphaBasis, Matrix.mulVec, dotProduct]; ring
  have huniq := unique_minimizer_expectedLoss_of_linParam witnessStateMeasure_support hD_comp hγ
    witnessMimoDrift_contDiff witnessMimoInput_contDiff
    witnessMimoOutput_contDiff hfm hgm witnessMimoOutput_contDiff
    hβ hα hβ_li hα_li (convex_paramProductSet convex_univ convex_univ)
    (mem_paramProductSet.mpr ⟨trivial, trivial⟩) heq
  have hzero := expectedLoss_eq_zero_of_eq_plant witnessStateMeasure_support hγ.1
    fun x hx v _ ↦ heq x hx v
  refine ⟨?_, ?_, huniq.1, huniq.2, hzero⟩
  · intro h; have h0 := congrFun h 0
    rw [witnessNominalDrift_def, witnessMimoDrift_def] at h0; norm_num at h0
  · intro h; have h3 := congrFun h 3
    rw [witnessNominalInput_def, witnessMimoInput_def] at h3; norm_num at h3
end Witness
end Papers.arxiv_1910_13272
