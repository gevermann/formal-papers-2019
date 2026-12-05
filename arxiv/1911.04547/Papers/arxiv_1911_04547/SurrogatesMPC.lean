module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Baumann, Sara Grundel, Philipp
   Sauerteig, and Karl Worthmann, "Surrogate Models in Bidirectional Optimization of Coupled
   Microgrids", arXiv:1911.04547 (v1), https://arxiv.org/abs/1911.04547. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_1911_04547.ADMM
public import Papers.arxiv_1911_04547.Bidirectional

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Surrogate Models and Receding-Horizon MPC for Coupled Microgrids (`arXiv:1911.04547`)

Formalization of Sections 4 and 5 of Manuel Baumann, Sara Grundel, Philipp Sauerteig, and Karl
Worthmann, *Surrogate Models in Bidirectional Optimization of Coupled Microgrids*
(`arXiv:1911.04547v1`): Proposition 1 (Eq. (11)) well-posedness and stability, Remark 2
counterexamples, post-surrogate ADMM safeguard, RBF surrogates (Eq. (12)) with Micchelli
saddle-point unisolvency, smooth sigmoid feedforward neural network surrogates (Eq. (13)) over
`NeuralNetwork.ANN`, and Algorithm 2 receding-horizon MPC closed-loop feasibility and realized
stage costs (Eq. (14)) with the Section 5.2 4-microgrid benchmark witness.

## Main declarations

Inside `namespace Papers.arxiv_1911_04547`:

- **Well-posedness, stability & Remark 2**: `lowerSolutionMap`, `prop1_wellPosed`,
  `lowerSolutionMap_eq_mgAvg_of_isLowerOptimal`, `tendsto_mgAvg_admmIter_lowerSolutionMap`,
  `norm_lowerSolutionMap_sub_le`, `norm_lowerSolutionMap_sub_wBar_le`, `abs_sqrt_upperCost_sub_le`,
  `abs_upperCost_sub_le`, `tendsto_upperCost_perturbation`, `remark2_depends_on_wBar`,
  `remark2_depends_on_x0`, `remark2_not_determined_by_zetaBar_alone`.
- **Post-surrogate safeguard**: `exists_surrogate_infeasible_witness`,
  `exists_surrogate_worse_than_zeroControl_witness`, `IsSurrogateAlg1Step`,
  `IsSurrogateAlg1Trajectory`, `surrogateSafeguardStep`,
  `surrogateSafeguard_feasible_and_beats_zeroControl`.
- **RBF surrogates**: `surrogateInputDim`, `packSurrogateInput`, `rbfSurrogate`,
  `continuous_rbfSurrogate`, `affineReg_mem_euclideanPolySubspace`,
  `existsUnique_rbfSurrogate_interpolation`, `simplexAnchorNodes`,
  `isPolyUnisolventOn_simplexAnchorNodes`, `existsUnique_gaussianRbf_interpolation`,
  `existsUnique_polyharmonicRbf_interpolation`, `paperMG1Rbf_interpolation_witness`.
- **Neural network surrogates**: `nnSurrogateRaw`, `nnSurrogateActivated`,
  `nnSurrogateActivated_two_layer`, `contDiff_nnSurrogateRaw`, `contDiff_nnSurrogateActivated`,
  `nnSurrogateActivated_mem_Ioo`, `paperNNArchitecture`, `paperNNSurrogate_witness`.
- **Algorithm 2 MPC & Section 5.2 witness**: `mpcStep`, `mpcStep_mem_stateSet`,
  `alg1ControlPlan`, `alg1ControlPlan_spec`, `mpcClosedLoopTrajectory`,
  `mpcClosedLoopTrajectory_mem_stateSet`, `alg2ClosedLoopTrajectory`,
  `alg2ClosedLoopTrajectory_mem_stateSet`, `mpcStageCost`, `mpcStageCost_le_upperCost`,
  `mpcTotalCost`, `paperCoupledMPC_joint_witness`.

## Source correspondence

In `arxiv-version.tex` (`arXiv:1911.04547v1`):
- Section 4 (Eq. (11), lines 459–481): `lowerSolutionMap`, `norm_lowerSolutionMap_sub_le`,
  `abs_upperCost_sub_le`, `tendsto_upperCost_perturbation`, `IsSurrogateAlg1Trajectory`,
  `surrogateSafeguardStep`, `surrogateSafeguard_feasible_and_beats_zeroControl`.
- Section 4.1 (Proposition 1, Remark 2, lines 486–512): `prop1_wellPosed`,
  `lowerSolutionMap_eq_mgAvg_of_isLowerOptimal`, `tendsto_mgAvg_admmIter_lowerSolutionMap`,
  `remark2_not_determined_by_zetaBar_alone`.
- Section 4.2 (Eq. (12), lines 516–539): `packSurrogateInput`, `rbfSurrogate`,
  `existsUnique_rbfSurrogate_interpolation`, `simplexAnchorNodes`,
  `existsUnique_gaussianRbf_interpolation`, `paperMG1Rbf_interpolation_witness`.
- Section 4.3 (Eq. (13), lines 542–555): `nnSurrogateRaw`, `nnSurrogateActivated`,
  `contDiff_nnSurrogateActivated`, `paperNNArchitecture`, `paperNNSurrogate_witness`.
- Section 5 (Algorithm 2, Eq. (14), lines 560–651): `mpcStep`, `alg1ControlPlan`,
  `mpcClosedLoopTrajectory`, `alg2ClosedLoopTrajectory`, `mpcStageCost`, `mpcTotalCost`,
  `paperCoupledMPC_joint_witness`.

## Formalization notes

The line-501 proof formula note for Proposition 1 is documented in `README.md` (`## Formalization
Notes`) and established in `LowerModel.lean`; Proposition 1 itself holds unconditionally as stated.
-/

public section

namespace Papers.arxiv_1911_04547

open Filter Set Topology BigOperators
open scoped InnerProductSpace Matrix

/-! ### Lower-level solution map, Proposition 1, and stability bounds -/

section Prop1AndStability

/-- Well-defined lower-level input-output map `\varphi(\bar{w}, x(k), \bar{\zeta}) = \bar{z}`
(Eq. (11)), selecting the unique optimal average demand in `mgAvgFeasibleSet`. -/
@[expose] noncomputable def lowerSolutionMap {I N : ℕ} (params : Fin I → BatteryParams)
    (x0 : Fin I → ℝ) (wBar zetaBar : Fin N → ℝ)
    (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) : Fin N → ℝ :=
  Classical.choose (existsUnique_isMinOn_lowerCost_mgAvgFeasibleSet params x0 wBar zetaBar hx0)

/-- Definitional unfolding of `Papers.arxiv_1911_04547.lowerSolutionMap`. -/
theorem lowerSolutionMap_def {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar zetaBar : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    lowerSolutionMap params x0 wBar zetaBar hx0 =
      Classical.choose
        (existsUnique_isMinOn_lowerCost_mgAvgFeasibleSet params x0 wBar zetaBar hx0) := rfl

/-- Specification of `lowerSolutionMap`: feasibility, optimality, and uniqueness on
`mgAvgFeasibleSet`. -/
theorem lowerSolutionMap_spec {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar zetaBar : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    let zBar := lowerSolutionMap params x0 wBar zetaBar hx0
    (zBar ∈ mgAvgFeasibleSet params x0 wBar ∧
        IsMinOn (lowerCost zetaBar) (mgAvgFeasibleSet params x0 wBar) zBar) ∧
      ∀ y, y ∈ mgAvgFeasibleSet params x0 wBar ∧
        IsMinOn (lowerCost zetaBar) (mgAvgFeasibleSet params x0 wBar) y → y = zBar :=
  Classical.choose_spec
    (existsUnique_isMinOn_lowerCost_mgAvgFeasibleSet params x0 wBar zetaBar hx0)

/-- `lowerSolutionMap params x0 wBar zetaBar hx0` lies in `mgAvgFeasibleSet params x0 wBar`. -/
theorem lowerSolutionMap_mem {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar zetaBar : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    lowerSolutionMap params x0 wBar zetaBar hx0 ∈ mgAvgFeasibleSet params x0 wBar :=
  (lowerSolutionMap_spec params x0 wBar zetaBar hx0).1.1

/-- `lowerSolutionMap` minimizes `lowerCost zetaBar` on `mgAvgFeasibleSet params x0 wBar`. -/
theorem lowerSolutionMap_isMinOn {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar zetaBar : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    IsMinOn (lowerCost zetaBar) (mgAvgFeasibleSet params x0 wBar)
      (lowerSolutionMap params x0 wBar zetaBar hx0) :=
  (lowerSolutionMap_spec params x0 wBar zetaBar hx0).1.2

/-- Uniqueness of `lowerSolutionMap`: any optimal feasible average output coincides with
`lowerSolutionMap`. -/
theorem eq_lowerSolutionMap_of_isMinOn {I N : ℕ} {params : Fin I → BatteryParams}
    {x0 : Fin I → ℝ} {wBar zetaBar : Fin N → ℝ}
    (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) {y : Fin N → ℝ}
    (hy : y ∈ mgAvgFeasibleSet params x0 wBar)
    (hymin : IsMinOn (lowerCost zetaBar) (mgAvgFeasibleSet params x0 wBar) y) :
    y = lowerSolutionMap params x0 wBar zetaBar hx0 :=
  (lowerSolutionMap_spec params x0 wBar zetaBar hx0).2 y ⟨hy, hymin⟩

/-- `w_i`-independence of Eq. (6): for any individual net consumptions `w` whose
average equals `wBar`, every optimal solution `z` has average output equal to
`lowerSolutionMap params x0 wBar zetaBar hx0`. -/
theorem lowerSolutionMap_eq_mgAvg_of_isLowerOptimal {I N : ℕ}
    {params : Fin I → BatteryParams} {x0 : Fin I → ℝ} {w : Fin I → Fin N → ℝ}
    {wBar zetaBar : Fin N → ℝ} (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i))
    (hw : mgAvg w = wBar) {z : Fin I → Fin N → ℝ} (hz : IsLowerOptimal params x0 w zetaBar z) :
    mgAvg z = lowerSolutionMap params x0 wBar zetaBar hx0 := by
  refine eq_lowerSolutionMap_of_isMinOn hx0 ?_ ?_
  · exact (mem_mgAvg_image_iff_mem_mgAvgFeasibleSet params x0 w hw.symm _).mp ⟨z, hz.1, rfl⟩
  · rintro y hy
    obtain ⟨y', hy', rfl⟩ :=
      (mem_mgAvg_image_iff_mem_mgAvgFeasibleSet params x0 w hw.symm y).mpr hy
    exact hz.2 hy'

/-- **Proposition 1 (`arxiv-version.tex:489–492`)**: for every feasible input
`(w̄, x0, ζ̄)` (`x0 i ∈ stateSet (params i)`), there exists a unique `zBar ∈ mgAvgFeasibleSet`
minimizing `lowerCost zetaBar`, and every optimal solution `z` of Eq. (6) for any
disaggregation `w` with `mgAvg w = wBar` satisfies `mgAvg z = zBar`. -/
theorem prop1_wellPosed {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar zetaBar : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    ∃! zBar : Fin N → ℝ,
      zBar ∈ mgAvgFeasibleSet params x0 wBar ∧
      IsMinOn (lowerCost zetaBar) (mgAvgFeasibleSet params x0 wBar) zBar ∧
      ∀ (w : Fin I → Fin N → ℝ) (z : Fin I → Fin N → ℝ),
        mgAvg w = wBar → IsLowerOptimal params x0 w zetaBar z → mgAvg z = zBar := by
  refine ⟨lowerSolutionMap params x0 wBar zetaBar hx0,
    ⟨lowerSolutionMap_mem params x0 wBar zetaBar hx0,
     lowerSolutionMap_isMinOn params x0 wBar zetaBar hx0,
     fun _ _ hw hz ↦ (lowerSolutionMap_eq_mgAvg_of_isLowerOptimal hx0 hw hz)⟩,
    fun y ⟨hy, hymin, _⟩ ↦ eq_lowerSolutionMap_of_isMinOn hx0 hy hymin⟩

private lemma continuous_mgAvg_surr {I N : ℕ} :
    Continuous (mgAvg : (Fin I → Fin N → ℝ) → Fin N → ℝ) :=
  continuous_pi fun _ ↦ by simp only [mgAvg_apply]; fun_prop

/-- Identification of the ADMM limit with `lowerSolutionMap`: for `0 < rho`, the averaged ADMM
iterates `mgAvg (iter l).1` and `mgAvg (iter l).2.1` converge to
`lowerSolutionMap params x0 wBar zetaBar hx0` whenever `mgAvg w = wBar`. -/
theorem tendsto_mgAvg_admmIter_lowerSolutionMap {I N : ℕ}
    (params : Fin I → BatteryParams) (x0 : Fin I → ℝ) (w : Fin I → Fin N → ℝ)
    {wBar zetaBar : Fin N → ℝ} (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i))
    (hw : mgAvg w = wBar) {rho : ℝ} (hrho : 0 < rho) (z0 a0 lam0 : Fin I → Fin N → ℝ) :
    let D : Fin I → Set (Fin N → ℝ) := fun i ↦ feasibleOutputSet (params i) (x0 i) (w i)
    let iter := admmIter D (lowerCost zetaBar) rho z0 a0 lam0
    Tendsto (fun l ↦ mgAvg (iter l).1) atTop
        (𝓝 (lowerSolutionMap params x0 wBar zetaBar hx0)) ∧
      Tendsto (fun l ↦ mgAvg (iter l).2.1) atTop
        (𝓝 (lowerSolutionMap params x0 wBar zetaBar hx0)) := by
  dsimp only
  let D : Fin I → Set (Fin N → ℝ) := fun i ↦ feasibleOutputSet (params i) (x0 i) (w i)
  have hD : ∀ i, (D i).Nonempty ∧ IsCompact (D i) ∧ Convex ℝ (D i) := fun i ↦
    ⟨feasibleOutputSet_nonempty (params i) (hx0 i) (w i),
      isCompact_feasibleOutputSet (params i) (x0 i) (w i),
      convex_feasibleOutputSet (params i) (x0 i) (w i)⟩
  obtain ⟨_, _, _, ⟨zStar, hzStar, hzLim, haLim, _⟩⟩ :=
    thm_ADMM hD (strictConvexOn_lowerCost zetaBar) hrho z0 a0 lam0
  have hzLow : IsLowerOptimal params x0 w zetaBar zStar :=
    ((isAdmmPrimalOptimal_lowerCost_iff_isLowerOptimal params x0 w zetaBar zStar zStar).mp hzStar).2
  have heq : mgAvg zStar = lowerSolutionMap params x0 wBar zetaBar hx0 :=
    lowerSolutionMap_eq_mgAvg_of_isLowerOptimal hx0 hw hzLow
  exact ⟨heq ▸ continuous_mgAvg_surr.continuousAt.tendsto.comp hzLim,
    heq ▸ continuous_mgAvg_surr.continuousAt.tendsto.comp haLim⟩

private lemma lowerSolutionMap_wBar_add {I N : ℕ} (params : Fin I → BatteryParams)
    (x0 : Fin I → ℝ) (wBar zetaBar delta : Fin N → ℝ)
    (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    lowerSolutionMap params x0 (wBar + delta) (zetaBar + delta) hx0 =
      lowerSolutionMap params x0 wBar zetaBar hx0 + delta := by
  let zBar := lowerSolutionMap params x0 wBar zetaBar hx0
  obtain ⟨u, hu, hzEq⟩ := (mem_mgAvgFeasibleSet_iff params x0 wBar zBar).mp
    (lowerSolutionMap_mem params x0 wBar zetaBar hx0)
  have hmem : zBar + delta ∈ mgAvgFeasibleSet params x0 (wBar + delta) :=
    (mem_mgAvgFeasibleSet_iff params x0 (wBar + delta) (zBar + delta)).mpr
      ⟨u, hu, by rw [hzEq]; ext n; simp only [Pi.add_apply]; ring⟩
  have hmin : IsMinOn (lowerCost (zetaBar + delta))
      (mgAvgFeasibleSet params x0 (wBar + delta)) (zBar + delta) := by
    intro y hy
    obtain ⟨uy, huy, hyEq⟩ := (mem_mgAvgFeasibleSet_iff params x0 (wBar + delta) y).mp hy
    have hySub : y - delta ∈ mgAvgFeasibleSet params x0 wBar :=
      (mem_mgAvgFeasibleSet_iff params x0 wBar (y - delta)).mpr
        ⟨uy, huy, by rw [hyEq]; ext n; simp only [Pi.sub_apply, Pi.add_apply]; ring⟩
    have hc1 : lowerCost (zetaBar + delta) (zBar + delta) = lowerCost zetaBar zBar := by
      simp only [lowerCost_apply, Pi.add_apply]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc2 : lowerCost (zetaBar + delta) y = lowerCost zetaBar (y - delta) := by
      simp only [lowerCost_apply, Pi.add_apply, Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc
      lowerCost (zetaBar + delta) (zBar + delta)
          = lowerCost zetaBar zBar := hc1
      _ ≤ lowerCost zetaBar (y - delta) :=
          lowerSolutionMap_isMinOn params x0 wBar zetaBar hx0 hySub
      _ = lowerCost (zetaBar + delta) y := hc2.symm
  exact (eq_lowerSolutionMap_of_isMinOn hx0 hmem hmin).symm

/-- **Reference stability (1-Lipschitzness in `ζ̄`)**: for fixed `(w̄, x0)`, the lower-level
solution map `lowerSolutionMap params x0 w̄ · hx0` is 1-Lipschitz in `ζ̄` with respect to the
Euclidean `L²` norm. -/
theorem norm_lowerSolutionMap_sub_le {I N : ℕ} (params : Fin I → BatteryParams) (x0 : Fin I → ℝ)
    (wBar zetaBar₁ zetaBar₂ : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    ‖WithLp.toLp 2 (lowerSolutionMap params x0 wBar zetaBar₁ hx0) -
        WithLp.toLp 2 (lowerSolutionMap params x0 wBar zetaBar₂ hx0)‖ ≤
      ‖WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 zetaBar₂‖ := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := WithLp.toLp 2 '' mgAvgFeasibleSet params x0 wBar
  have hK_conv : Convex ℝ K := (convex_mgAvgFeasibleSet params x0 wBar).linear_image
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
  let u₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 zetaBar₁
  let u₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 zetaBar₂
  let v₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (lowerSolutionMap params x0 wBar zetaBar₁ hx0)
  let v₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (lowerSolutionMap params x0 wBar zetaBar₂ hx0)
  have hv₁ : v₁ ∈ K := ⟨_, lowerSolutionMap_mem params x0 wBar zetaBar₁ hx0, rfl⟩
  have hv₂ : v₂ ∈ K := ⟨_, lowerSolutionMap_mem params x0 wBar zetaBar₂ hx0, rfl⟩
  have hproj : ∀ (ζ : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin N)),
      v = WithLp.toLp 2 (lowerSolutionMap params x0 wBar ζ hx0) →
      v ∈ K → ‖WithLp.toLp 2 ζ - v‖ = ⨅ w : K, ‖WithLp.toLp 2 ζ - ↑w‖ := by
    intro ζ v hvEq hvK
    have : Nonempty K := ⟨⟨v, hvK⟩⟩
    have hbdd : BddBelow (Set.range fun w : K ↦ ‖WithLp.toLp 2 ζ - ↑w‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    refine le_antisymm (le_ciInf fun w ↦ ?_) (ciInf_le hbdd ⟨v, hvK⟩)
    obtain ⟨y, hy, hyEq⟩ := w.2
    have hsq : ‖WithLp.toLp 2 ζ - v‖ ^ 2 ≤ ‖WithLp.toLp 2 ζ - ↑w‖ ^ 2 := by
      have hmin : lowerCost ζ (lowerSolutionMap params x0 wBar ζ hx0) ≤ lowerCost ζ y :=
        isMinOn_iff.mp (lowerSolutionMap_isMinOn params x0 wBar ζ hx0) y hy
      rwa [lowerCost_eq_norm_sq, lowerCost_eq_norm_sq, ← hvEq, hyEq] at hmin
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hi₁ : ⟪u₁ - v₁, v₂ - v₁⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hv₁).mp (hproj zetaBar₁ v₁ rfl hv₁) v₂ hv₂
  have hi₂ : ⟪u₂ - v₂, v₁ - v₂⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hv₂).mp (hproj zetaBar₂ v₂ rfl hv₂) v₁ hv₁
  have hvec : (v₁ - v₂) - (u₁ - u₂) = -(u₁ - v₁) + (u₂ - v₂) := by abel
  have hinner_diff : ⟪v₁ - v₂, (v₁ - v₂) - (u₁ - u₂)⟫_ℝ ≤ 0 := by
    rw [hvec, inner_add_right, inner_neg_right, real_inner_comm (u₁ - v₁),
      real_inner_comm (u₂ - v₂), ← inner_neg_right (u₁ - v₁), show -(v₁ - v₂) = v₂ - v₁ by abel]
    linarith
  have hsq : ‖v₁ - v₂‖ ^ 2 ≤ ⟪v₁ - v₂, u₁ - u₂⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    linarith [@inner_sub_right ℝ (EuclideanSpace ℝ (Fin N)) _ _ _ (v₁ - v₂) (v₁ - v₂) (u₁ - u₂)]
  have hcs := hsq.trans (real_inner_le_norm (v₁ - v₂) (u₁ - u₂))
  rcases eq_or_lt_of_le (norm_nonneg (v₁ - v₂)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa [sq] using hcs) hpos

/-- **Joint `(w̄, ζ̄)` Lipschitz stability**: `lowerSolutionMap` is 2-Lipschitz in `w̄` and
1-Lipschitz in `ζ̄` with respect to the Euclidean `L²` norm. -/
theorem norm_lowerSolutionMap_sub_wBar_le {I N : ℕ} (params : Fin I → BatteryParams)
    (x0 : Fin I → ℝ) (wBar₁ wBar₂ zetaBar₁ zetaBar₂ : Fin N → ℝ)
    (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i)) :
    ‖WithLp.toLp 2 (lowerSolutionMap params x0 wBar₁ zetaBar₁ hx0) -
        WithLp.toLp 2 (lowerSolutionMap params x0 wBar₂ zetaBar₂ hx0)‖ ≤
      2 * ‖WithLp.toLp 2 wBar₁ - WithLp.toLp 2 wBar₂‖ +
        ‖WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 zetaBar₂‖ := by
  let d : Fin N → ℝ := wBar₁ - wBar₂
  have hshift : lowerSolutionMap params x0 wBar₁ (zetaBar₂ + d) hx0 =
      lowerSolutionMap params x0 wBar₂ zetaBar₂ hx0 + d := by
    simpa [d, add_sub_cancel] using lowerSolutionMap_wBar_add params x0 wBar₂ zetaBar₂ d hx0
  let v₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (lowerSolutionMap params x0 wBar₁ zetaBar₁ hx0)
  let v₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (lowerSolutionMap params x0 wBar₂ zetaBar₂ hx0)
  let vm : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (lowerSolutionMap params x0 wBar₁ (zetaBar₂ + d) hx0)
  have h1 := norm_lowerSolutionMap_sub_le params x0 wBar₁ zetaBar₁ (zetaBar₂ + d) hx0
  have h2 : ‖WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 (zetaBar₂ + d)‖ ≤
      ‖WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 zetaBar₂‖ +
        ‖WithLp.toLp 2 wBar₁ - WithLp.toLp 2 wBar₂‖ := by
    rw [show WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 (zetaBar₂ + d) =
        (WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 zetaBar₂) -
          (WithLp.toLp 2 wBar₁ - WithLp.toLp 2 wBar₂) from
      WithLp.ofLp_injective 2 (by
        ext n; simp only [PiLp.sub_apply, Pi.add_apply, Pi.sub_apply, d]; ring)]
    exact norm_sub_le _ _
  have hm : vm - v₂ = WithLp.toLp 2 wBar₁ - WithLp.toLp 2 wBar₂ :=
    WithLp.ofLp_injective 2 (by ext n; simp [vm, v₂, hshift, d])
  calc
    ‖v₁ - v₂‖ = ‖(v₁ - vm) + (vm - v₂)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖v₁ - vm‖ + ‖vm - v₂‖ := norm_add_le _ _
    _ ≤ (‖WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 zetaBar₂‖ +
          ‖WithLp.toLp 2 wBar₁ - WithLp.toLp 2 wBar₂‖) +
        ‖WithLp.toLp 2 wBar₁ - WithLp.toLp 2 wBar₂‖ := by
      rw [hm]; exact add_le_add (h1.trans h2) le_rfl
    _ = 2 * ‖WithLp.toLp 2 wBar₁ - WithLp.toLp 2 wBar₂‖ +
          ‖WithLp.toLp 2 zetaBar₁ - WithLp.toLp 2 zetaBar₂‖ := by ring

/-- **Upper-cost square-root Lipschitz bound**: for any upper-feasible exchange policy `delta`,
`√(upperCost net zetaBar · delta)` is Lipschitz in `z̄` with constant
`√(∑ ν, (net.agentCount ν : ℝ) ^ 2)`. -/
theorem abs_sqrt_upperCost_sub_le {Xi N : ℕ} {net : UpperNetwork Xi}
    (zetaBar : Fin N → ℝ) (zBar₁ zBar₂ : Fin Xi → Fin N → ℝ)
    {delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} (hdelta : delta ∈ upperFeasibleSet net N) :
    |Real.sqrt (upperCost net zetaBar zBar₁ delta) -
        Real.sqrt (upperCost net zetaBar zBar₂ delta)| ≤
      Real.sqrt (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) *
        Real.sqrt (gridNormSq (zBar₁ - zBar₂)) := by
  let R (zBar : Fin Xi → Fin N → ℝ) : EuclideanSpace ℝ (Fin N × Fin Xi) :=
    WithLp.toLp 2 fun p ↦ zetaBar p.1 * (net.agentCount p.2 : ℝ) -
      ∑ ν : Fin Xi, delta p.1 ν p.2 * net.eta ν p.2 * (net.agentCount ν : ℝ) * zBar ν p.1
  have hR_norm : ∀ zBar, ‖R zBar‖ = Real.sqrt (upperCost net zetaBar zBar delta) := fun zBar ↦ by
    symm
    refine (Real.sqrt_eq_iff_mul_self_eq (upperCost_nonneg net zetaBar zBar delta)
      (norm_nonneg (R zBar))).mpr ?_
    rw [← sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, upperCost_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
    simp [R, Real.norm_eq_abs, sq_abs]
  rw [← hR_norm zBar₁, ← hR_norm zBar₂]
  have hd_mem := mem_upperFeasibleSet_iff.mp hdelta
  have hdiff_sq : ‖R zBar₁ - R zBar₂‖ ^ 2 ≤
      (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) * gridNormSq (zBar₁ - zBar₂) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    have hstage : ∀ n : Fin N, ∑ κ : Fin Xi, ‖(R zBar₁ - R zBar₂) (n, κ)‖ ^ 2 ≤
        (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) *
          ∑ ν : Fin Xi, (zBar₁ ν n - zBar₂ ν n) ^ 2 := fun n ↦ by
      have hterm : ∀ κ : Fin Xi, ‖(R zBar₁ - R zBar₂) (n, κ)‖ ^ 2 ≤
          (∑ ν : Fin Xi, delta n ν κ * (net.agentCount ν : ℝ) ^ 2) *
            ∑ ν : Fin Xi, (zBar₁ ν n - zBar₂ ν n) ^ 2 := fun κ ↦ by
        have hcoord : ‖(R zBar₁ - R zBar₂) (n, κ)‖ ^ 2 =
            (∑ ν : Fin Xi, (delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ)) *
              (zBar₁ ν n - zBar₂ ν n)) ^ 2 := by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hsub : R zBar₁ (n, κ) - R zBar₂ (n, κ) = -(∑ ν : Fin Xi,
              (delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ)) *
                (zBar₁ ν n - zBar₂ ν n)) := by
            change (_ - _) - (_ - _) = _
            rw [sub_sub_sub_cancel_left, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun ν _ ↦ by ring
          rw [hsub, neg_sq]
        rw [hcoord]
        refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun ν _ ↦ ?_)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hd0 := hd_mem.1 n ν κ; have hd1 := hd_mem.2.1 n ν κ
        have he0 := net.eta_nonneg ν κ; have he1 := net.eta_le_one ν κ
        have hprod1 : delta n ν κ * net.eta ν κ ≤ 1 := by nlinarith
        have hsq_le : (delta n ν κ * net.eta ν κ) ^ 2 ≤ delta n ν κ := by
          rw [sq]
          exact (mul_le_mul_of_nonneg_right hprod1 (mul_nonneg hd0 he0)).trans
            (by rw [one_mul]; exact mul_le_of_le_one_right hd0 he1)
        calc (delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ)) ^ 2
            = (delta n ν κ * net.eta ν κ) ^ 2 * (net.agentCount ν : ℝ) ^ 2 := by ring
          _ ≤ delta n ν κ * (net.agentCount ν : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      calc ∑ κ : Fin Xi, ‖(R zBar₁ - R zBar₂) (n, κ)‖ ^ 2
          ≤ ∑ κ : Fin Xi, (∑ ν : Fin Xi, delta n ν κ * (net.agentCount ν : ℝ) ^ 2) *
              ∑ ν : Fin Xi, (zBar₁ ν n - zBar₂ ν n) ^ 2 := Finset.sum_le_sum fun κ _ ↦ hterm κ
        _ = (∑ κ : Fin Xi, ∑ ν : Fin Xi, delta n ν κ * (net.agentCount ν : ℝ) ^ 2) *
              ∑ ν : Fin Xi, (zBar₁ ν n - zBar₂ ν n) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) *
              ∑ ν : Fin Xi, (zBar₁ ν n - zBar₂ ν n) ^ 2 := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ν _ ↦ by
              rw [← Finset.sum_mul, hd_mem.2.2.2.1 n ν, one_mul]
    calc ∑ n : Fin N, ∑ κ : Fin Xi, ‖(R zBar₁ - R zBar₂) (n, κ)‖ ^ 2
        ≤ ∑ n : Fin N, (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) *
            ∑ ν : Fin Xi, (zBar₁ ν n - zBar₂ ν n) ^ 2 := Finset.sum_le_sum fun n _ ↦ hstage n
      _ = (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) * gridNormSq (zBar₁ - zBar₂) := by
          rw [← Finset.mul_sum, gridNormSq_apply, Finset.sum_comm]; simp only [Pi.sub_apply]
  have hsqrt : ‖R zBar₁ - R zBar₂‖ ≤ Real.sqrt (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) *
      Real.sqrt (gridNormSq (zBar₁ - zBar₂)) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hdiff_sq
  exact (abs_norm_sub_norm_le (R zBar₁) (R zBar₂)).trans hsqrt

/-- **Upper-cost disturbance bound**: for any upper-feasible `delta`, the absolute difference
`|𝓙(zBar₁, delta) - 𝓙(zBar₂, delta)|` is explicitly bounded via `gridNormSq (zBar₁ - zBar₂)`. -/
theorem abs_upperCost_sub_le {Xi N : ℕ} {net : UpperNetwork Xi}
    (zetaBar : Fin N → ℝ) (zBar₁ zBar₂ : Fin Xi → Fin N → ℝ)
    {delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} (hdelta : delta ∈ upperFeasibleSet net N) :
    |upperCost net zetaBar zBar₁ delta - upperCost net zetaBar zBar₂ delta| ≤
      Real.sqrt (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) *
        (Real.sqrt (upperCost net zetaBar zBar₁ delta) +
          Real.sqrt (upperCost net zetaBar zBar₂ delta)) *
        Real.sqrt (gridNormSq (zBar₁ - zBar₂)) := by
  let s₁ := Real.sqrt (upperCost net zetaBar zBar₁ delta)
  let s₂ := Real.sqrt (upperCost net zetaBar zBar₂ delta)
  have hs_diff : upperCost net zetaBar zBar₁ delta - upperCost net zetaBar zBar₂ delta =
      (s₁ - s₂) * (s₁ + s₂) := by
    have h1 := Real.sq_sqrt (upperCost_nonneg net zetaBar zBar₁ delta)
    have h2 := Real.sq_sqrt (upperCost_nonneg net zetaBar zBar₂ delta)
    linarith [show (s₁ - s₂) * (s₁ + s₂) = s₁ ^ 2 - s₂ ^ 2 by ring]
  rw [hs_diff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc |s₁ - s₂| * (s₁ + s₂)
      ≤ (Real.sqrt (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) *
          Real.sqrt (gridNormSq (zBar₁ - zBar₂))) * (s₁ + s₂) :=
        mul_le_mul_of_nonneg_right (abs_sqrt_upperCost_sub_le zetaBar zBar₁ zBar₂ hdelta)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = Real.sqrt (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2) * (s₁ + s₂) *
          Real.sqrt (gridNormSq (zBar₁ - zBar₂)) := by ring

/-- **Sensitivity under `10^(-p) • d` ADMM disturbances (`arxiv-version.tex:478`)**: for any
bounded disturbance family `d : ℕ → Fin Xi → Fin N → ℝ` (`|d p ν n| ≤ 1`), the perturbed
upper-level cost `𝓙(z̄ + 10^(-p) • d p, delta p)` converges to `𝓙(z̄, delta p)` as `p → ∞`. -/
theorem tendsto_upperCost_perturbation {Xi N : ℕ} {net : UpperNetwork Xi}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    {delta : ℕ → Fin N → Matrix (Fin Xi) (Fin Xi) ℝ}
    (hdelta : ∀ p : ℕ, delta p ∈ upperFeasibleSet net N)
    {d : ℕ → Fin Xi → Fin N → ℝ} (hd : ∀ p : ℕ, ∀ ν n, |d p ν n| ≤ 1) :
    Tendsto (fun p : ℕ ↦
        upperCost net zetaBar (zBar + fun ν n ↦ (10 : ℝ) ^ (-(p : ℤ)) * d p ν n) (delta p) -
          upperCost net zetaBar zBar (delta p)) atTop (𝓝 0) := by
  let C : ℝ := Real.sqrt (∑ ν : Fin Xi, (net.agentCount ν : ℝ) ^ 2)
  let Bz : ℝ := Real.sqrt (gridNormSq zBar)
  let B0 : ℝ := Real.sqrt (upperCost net zetaBar 0 (identityExchange Xi N))
  let eps (p : ℕ) : Fin Xi → Fin N → ℝ := fun ν n ↦ (10 : ℝ) ^ (-(p : ℤ)) * d p ν n
  have heps_norm : ∀ p : ℕ,
      Real.sqrt (gridNormSq (eps p)) ≤ (10 : ℝ) ^ (-(p : ℤ)) * Real.sqrt ((Xi : ℝ) * (N : ℝ)) :=
    fun p ↦ by
      have hsq : gridNormSq (eps p) ≤ ((10 : ℝ) ^ (-(p : ℤ))) ^ 2 * ((Xi : ℝ) * (N : ℝ)) := by
        rw [gridNormSq_apply]
        calc ∑ ν : Fin Xi, ∑ n : Fin N, (eps p ν n) ^ 2
            ≤ ∑ ν : Fin Xi, ∑ n : Fin N, ((10 : ℝ) ^ (-(p : ℤ))) ^ 2 :=
              Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun n _ ↦ by
                have hdn : (d p ν n) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; nlinarith [hd p ν n, abs_nonneg (d p ν n)]
                calc ((10 : ℝ) ^ (-(p : ℤ)) * d p ν n) ^ 2
                    = ((10 : ℝ) ^ (-(p : ℤ))) ^ 2 * (d p ν n) ^ 2 := by ring
                  _ ≤ ((10 : ℝ) ^ (-(p : ℤ))) ^ 2 * 1 := mul_le_mul_of_nonneg_left hdn (sq_nonneg _)
                  _ = ((10 : ℝ) ^ (-(p : ℤ))) ^ 2 := mul_one _
          _ = ((10 : ℝ) ^ (-(p : ℤ))) ^ 2 * ((Xi : ℝ) * (N : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      refine (Real.sqrt_le_sqrt hsq).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zpow_nonneg (by norm_num) _)]
  have hsqrt_bound : ∀ (p : ℕ) (y : Fin Xi → Fin N → ℝ),
      Real.sqrt (upperCost net zetaBar y (delta p)) ≤ B0 + C * Real.sqrt (gridNormSq y) := by
    intro p y
    have hcost0 : upperCost net zetaBar 0 (delta p) =
        upperCost net zetaBar 0 (identityExchange Xi N) := by
      rw [upperCost_eq_sum, upperCost_eq_sum]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun κ _ ↦ by simp
    have hdiff := (abs_le.mp (abs_sqrt_upperCost_sub_le zetaBar y 0 (hdelta p))).2
    rw [sub_zero, hcost0] at hdiff
    change Real.sqrt (upperCost net zetaBar y (delta p)) - B0 ≤
      C * Real.sqrt (gridNormSq y) at hdiff
    linarith
  let M : ℝ := 2 * (B0 + C * (Bz + Real.sqrt ((Xi : ℝ) * (N : ℝ))))
  have hgrid_add : ∀ p : ℕ,
      Real.sqrt (gridNormSq (zBar + eps p)) ≤ Bz + Real.sqrt ((Xi : ℝ) * (N : ℝ)) := fun p ↦ by
    have hp1 : (10 : ℝ) ^ (-(p : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    let u : EuclideanSpace ℝ (Fin Xi × Fin N) := WithLp.toLp 2 fun q ↦ zBar q.1 q.2
    let v : EuclideanSpace ℝ (Fin Xi × Fin N) := WithLp.toLp 2 fun q ↦ eps p q.1 q.2
    have hnorm : ∀ (f : Fin Xi → Fin N → ℝ) (w : EuclideanSpace ℝ (Fin Xi × Fin N)),
        w = WithLp.toLp 2 (fun q ↦ f q.1 q.2) → Real.sqrt (gridNormSq f) = ‖w‖ := by
      intro f w hw
      refine (Real.sqrt_eq_iff_mul_self_eq (gridNormSq_nonneg _) (norm_nonneg w)).mpr ?_
      rw [← sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, gridNormSq_apply]
      simp [hw, Real.norm_eq_abs, sq_abs]
    have htri : Real.sqrt (gridNormSq (zBar + eps p)) ≤ Bz + Real.sqrt (gridNormSq (eps p)) := by
      rw [hnorm (zBar + eps p) (u + v) rfl, hnorm (eps p) v rfl]
      change ‖u + v‖ ≤ Real.sqrt (gridNormSq zBar) + ‖v‖
      rw [hnorm zBar u rfl]; exact norm_add_le u v
    have heps1 := (heps_norm p).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hp1)
    linarith
  have hbound : ∀ p : ℕ,
      ‖upperCost net zetaBar (zBar + eps p) (delta p) - upperCost net zetaBar zBar (delta p)‖ ≤
        (C * M * Real.sqrt ((Xi : ℝ) * (N : ℝ))) * (10 : ℝ) ^ (-(p : ℤ)) := fun p ↦ by
    rw [Real.norm_eq_abs]
    have hsub := abs_upperCost_sub_le zetaBar (zBar + eps p) zBar (hdelta p)
    rw [add_sub_cancel_left] at hsub
    have hs1 := hsqrt_bound p (zBar + eps p)
    have hs2 := hsqrt_bound p zBar
    have hs_sum : Real.sqrt (upperCost net zetaBar (zBar + eps p) (delta p)) +
        Real.sqrt (upperCost net zetaBar zBar (delta p)) ≤ M := by
      have h1 : Real.sqrt (upperCost net zetaBar (zBar + eps p) (delta p)) ≤
          B0 + C * (Bz + Real.sqrt ((Xi : ℝ) * (N : ℝ))) :=
        hs1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgrid_add p) (Real.sqrt_nonneg _)))
      have h2 : Real.sqrt (upperCost net zetaBar zBar (delta p)) ≤
          B0 + C * (Bz + Real.sqrt ((Xi : ℝ) * (N : ℝ))) :=
        hs2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
      dsimp only [M]; linarith
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hs_nn : 0 ≤ Real.sqrt (upperCost net zetaBar (zBar + eps p) (delta p)) +
        Real.sqrt (upperCost net zetaBar zBar (delta p)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc |upperCost net zetaBar (zBar + eps p) (delta p) - upperCost net zetaBar zBar (delta p)|
        ≤ C * (Real.sqrt (upperCost net zetaBar (zBar + eps p) (delta p)) +
            Real.sqrt (upperCost net zetaBar zBar (delta p))) *
            Real.sqrt (gridNormSq (eps p)) := hsub
      _ ≤ (C * M) * ((10 : ℝ) ^ (-(p : ℤ)) * Real.sqrt ((Xi : ℝ) * (N : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_sum hC_nn) (heps_norm p)
            (Real.sqrt_nonneg _) (mul_nonneg hC_nn (hs_nn.trans hs_sum))
      _ = (C * M * Real.sqrt ((Xi : ℝ) * (N : ℝ))) * (10 : ℝ) ^ (-(p : ℤ)) := by ring
  have h10 : Tendsto (fun p : ℕ ↦ (10 : ℝ) ^ (-(p : ℤ))) atTop (𝓝 0) := by
    simpa [zpow_neg, zpow_natCast, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (10 : ℝ)⁻¹) (by norm_num) (by norm_num))
  exact squeeze_zero_norm hbound (by simpa only [mul_zero] using h10.const_mul _)

private lemma paperBatteryMean_fields :
    paperBatteryMean.T = 0.5 ∧ paperBatteryMean.alpha = 1 ∧ paperBatteryMean.beta = 1 ∧
      paperBatteryMean.gamma = 1 ∧ paperBatteryMean.capacity = 0.98 ∧
      paperBatteryMean.uMin = -0.24 ∧ paperBatteryMean.uMax = 0.25 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma paperInitialSoc_eq : paperInitialSoc = 0.49 := rfl

/-- **Remark 2 (`w̄`-dependence)**: changing `w̄` alone with fixed `x0` and `ζ̄` can change the
unique lower-level optimal average demand `lowerSolutionMap`. -/
theorem remark2_depends_on_wBar :
    ∃ (x0 : Fin 1 → ℝ) (wBar₁ wBar₂ zetaBar : Fin 2 → ℝ)
      (hx0 : ∀ i, x0 i ∈ stateSet paperBatteryMean),
      lowerSolutionMap (fun _ ↦ paperBatteryMean) x0 wBar₁ zetaBar hx0 ≠
        lowerSolutionMap (fun _ ↦ paperBatteryMean) x0 wBar₂ zetaBar hx0 := by
  let x0 : Fin 1 → ℝ := fun _ ↦ 0
  let wBar₁ : Fin 2 → ℝ := ![0, 0]
  let wBar₂ : Fin 2 → ℝ := ![1, 1]
  let zetaBar : Fin 2 → ℝ := ![0, 0]
  have hx0 : ∀ i : Fin 1, x0 i ∈ stateSet paperBatteryMean := fun _ ↦
    zero_mem_stateSet paperBatteryMean
  refine ⟨x0, wBar₁, wBar₂, zetaBar, hx0, fun heq ↦ ?_⟩
  have hw1 : mgAvg (fun (_ : Fin 1) ↦ wBar₁) = wBar₁ := by ext n; simp [mgAvg_apply]
  have hopt1 : IsLowerOptimal (fun _ : Fin 1 ↦ paperBatteryMean) x0 (fun _ ↦ wBar₁) zetaBar
      (fun _ ↦ controlOutputMap paperBatteryMean wBar₁ 0) := by
    refine ⟨(mem_mgFeasibleSet_iff _ _ _ _).mpr fun _ ↦
      ⟨0, zero_mem_feasibleControlSet 2 paperBatteryMean (hx0 0), rfl⟩, fun y _ ↦ ?_⟩
    have havg : mgAvg (fun (_ : Fin 1) ↦ controlOutputMap paperBatteryMean wBar₁ 0) = wBar₁ := by
      ext n; simp [mgAvg_apply]
    change lowerCost zetaBar (mgAvg (fun (_ : Fin 1) ↦ controlOutputMap paperBatteryMean wBar₁ 0)) ≤
      lowerCost zetaBar (mgAvg y)
    rw [havg, show wBar₁ = zetaBar from rfl, lowerCost_self]
    exact lowerCost_nonneg _ _
  have h01 := lowerSolutionMap_eq_mgAvg_of_isLowerOptimal hx0 hw1 hopt1
  have hmem2 := (mem_mgAvgFeasibleSet_iff (fun _ : Fin 1 ↦ paperBatteryMean) x0 wBar₂ _).mp
    (lowerSolutionMap_mem (fun _ ↦ paperBatteryMean) x0 wBar₂ zetaBar hx0)
  obtain ⟨u, hu, huEq⟩ := hmem2
  have hu0 := (hu 0).1 0
  rw [mem_controlSet_iff, paperBatteryMean_fields.2.2.2.2.2.1,
    paperBatteryMean_fields.2.2.2.2.2.2] at hu0
  have hval2 := congrFun huEq 0
  rw [← heq] at hval2
  have hval1 : lowerSolutionMap (fun _ ↦ paperBatteryMean) x0 wBar₁ zetaBar hx0 0 = 0 := by
    rw [← h01]; simp [mgAvg_apply, wBar₁]
  rw [hval1, Pi.add_apply] at hval2
  simp only [mgAvg_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Nat.cast_one, inv_one, one_mul, controlZeroOutputMap_apply,
    paperBatteryMean_fields.2.2.2.1, Matrix.cons_val_zero, wBar₂] at hval2
  linarith [hu0.1, hu0.2.1, hu0.2.2.1, hu0.2.2.2.1]

/-- **Remark 2 (`x0`-dependence)**: changing `x0` alone with fixed `w̄` and `ζ̄` can change the
unique lower-level optimal average demand `lowerSolutionMap`. -/
theorem remark2_depends_on_x0 :
    ∃ (x0₁ x0₂ : Fin 1 → ℝ) (wBar zetaBar : Fin 2 → ℝ)
      (hx0₁ : ∀ i, x0₁ i ∈ stateSet paperBatteryMean)
      (hx0₂ : ∀ i, x0₂ i ∈ stateSet paperBatteryMean),
      lowerSolutionMap (fun _ ↦ paperBatteryMean) x0₁ wBar zetaBar hx0₁ ≠
        lowerSolutionMap (fun _ ↦ paperBatteryMean) x0₂ wBar zetaBar hx0₂ := by
  let x0₁ : Fin 1 → ℝ := fun _ ↦ 0; let x0₂ : Fin 1 → ℝ := fun _ ↦ paperBatteryMean.capacity
  let wBar : Fin 2 → ℝ := ![0, 0]; let zetaBar : Fin 2 → ℝ := ![-0.2, 0]
  have hx0₁ : ∀ i : Fin 1, x0₁ i ∈ stateSet paperBatteryMean := fun _ ↦ zero_mem_stateSet _
  have hx0₂ : ∀ i : Fin 1, x0₂ i ∈ stateSet paperBatteryMean :=
    fun _ ↦ ⟨paperBatteryMean.capacity_nonneg, le_rfl⟩
  refine ⟨x0₁, x0₂, wBar, zetaBar, hx0₁, hx0₂, fun heq ↦ ?_⟩
  have hw1 : mgAvg (fun (_ : Fin 1) ↦ wBar) = wBar := by ext n; simp [mgAvg_apply]
  have hopt1 : IsLowerOptimal (fun _ : Fin 1 ↦ paperBatteryMean) x0₁ (fun _ ↦ wBar) zetaBar
      (fun _ ↦ controlOutputMap paperBatteryMean wBar 0) := by
    refine ⟨(mem_mgFeasibleSet_iff _ _ _ _).mpr fun _ ↦
      ⟨0, zero_mem_feasibleControlSet 2 paperBatteryMean (hx0₁ 0), rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨uy, huy, hyEq⟩ := (mem_mgAvg_image_iff_mem_mgAvgFeasibleSet
      (fun _ : Fin 1 ↦ paperBatteryMean) x0₁ (fun _ ↦ wBar) hw1.symm (mgAvg y)).mp ⟨y, hy, rfl⟩
    have hy0_0 : mgAvg y 0 ≥ 0 := by
      have hsoc1 := (huy 0).2 1
      change socTrajectory ((fun _ : Fin 1 ↦ paperBatteryMean) 0) (x0₁ 0)
        (extendControl (uy 0)) 1 ∈ stateSet ((fun _ : Fin 1 ↦ paperBatteryMean) 0) at hsoc1
      rw [socTrajectory_succ, socTrajectory_zero, socTransition_apply,
        extendControl_of_lt _ (by decide), mem_stateSet_iff, paperBatteryMean_fields.1,
        paperBatteryMean_fields.2.1, paperBatteryMean_fields.2.2.1] at hsoc1
      have havg_y : mgAvg y 0 = y 0 0 := by simp [mgAvg_apply]
      have hy_val := congrFun hyEq 0
      simp only [Pi.add_apply, mgAvg_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, controlZeroOutputMap_apply,
        paperBatteryMean_fields.2.2.2.1, wBar, Matrix.cons_val_zero] at hy_val
      have hstep : 0 ≤ 1 * (0 : ℝ) + 0.5 * (1 * (uy 0 0).1 + (uy 0 0).2) := hsoc1.1
      have hgamma : (uy 0 0).1 + (uy 0 0).2 ≥ 0 := by linarith
      linarith
    have hy_sum : mgAvg (fun (_ : Fin 1) ↦ controlOutputMap paperBatteryMean wBar 0) = wBar := by
      ext n; simp [mgAvg_apply]
    change lowerCost zetaBar
        (mgAvg (fun (_ : Fin 1) ↦ controlOutputMap paperBatteryMean wBar 0)) ≤
      lowerCost zetaBar (mgAvg y)
    rw [hy_sum]
    simp only [lowerCost_apply, Fin.sum_univ_two, wBar, zetaBar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (mgAvg y 1)]
  have h1_val : lowerSolutionMap (fun _ ↦ paperBatteryMean) x0₁ wBar zetaBar hx0₁ 0 = 0 := by
    have hmap := lowerSolutionMap_eq_mgAvg_of_isLowerOptimal hx0₁ hw1 hopt1
    rw [← hmap]; simp [mgAvg_apply, wBar]
  let u2 : Fin 2 → ℝ × ℝ := ![((0 : ℝ), (-0.2 : ℝ)), (0, 0)]
  have hu2 : IsFeasibleControl paperBatteryMean (x0₂ 0) u2 := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · fin_cases n
      · simp [u2, mem_controlSet_iff, paperBatteryMean_fields.2.2.2.2.2.1,
          paperBatteryMean_fields.2.2.2.2.2.2]; norm_num
      · exact zero_mem_controlSet paperBatteryMean
    · fin_cases n <;>
        simp [socTrajectory_succ, socTransition_apply, extendControl_of_lt, u2, x0₂,
          mem_stateSet_iff, paperBatteryMean_fields.1, paperBatteryMean_fields.2.1,
          paperBatteryMean_fields.2.2.1, paperBatteryMean_fields.2.2.2.2.1] <;> norm_num
  have hcand2_mem : zetaBar ∈ mgAvgFeasibleSet (fun _ : Fin 1 ↦ paperBatteryMean) x0₂ wBar :=
    ⟨fun _ ↦ u2, fun _ ↦ hu2, by
      ext n; fin_cases n <;>
        simp [mgAvg_apply, wBar, zetaBar, u2, controlZeroOutputMap_apply,
          paperBatteryMean_fields.2.2.2.1]⟩
  have h2_eq := eq_lowerSolutionMap_of_isMinOn hx0₂ hcand2_mem
    (fun y _ ↦ by rw [lowerCost_self]; exact lowerCost_nonneg _ _)
  rw [← h2_eq] at heq
  have h0_eq := congrFun heq 0; rw [h1_val] at h0_eq; simp [zetaBar] at h0_eq; norm_num at h0_eq

/-- **Remark 2 (`arxiv-version.tex:510–512`)**: knowing only `ζ̄` does not uniquely determine the
lower-level optimal average power demand `z̄`; it depends nontrivially on both `w̄` and `x0`. -/
theorem remark2_not_determined_by_zetaBar_alone :
    (∃ (x0 : Fin 1 → ℝ) (wBar₁ wBar₂ zetaBar : Fin 2 → ℝ)
      (hx0 : ∀ i, x0 i ∈ stateSet paperBatteryMean),
      lowerSolutionMap (fun _ ↦ paperBatteryMean) x0 wBar₁ zetaBar hx0 ≠
        lowerSolutionMap (fun _ ↦ paperBatteryMean) x0 wBar₂ zetaBar hx0) ∧
    (∃ (x0₁ x0₂ : Fin 1 → ℝ) (wBar zetaBar : Fin 2 → ℝ)
      (hx0₁ : ∀ i, x0₁ i ∈ stateSet paperBatteryMean)
      (hx0₂ : ∀ i, x0₂ i ∈ stateSet paperBatteryMean),
      lowerSolutionMap (fun _ ↦ paperBatteryMean) x0₁ wBar zetaBar hx0₁ ≠
        lowerSolutionMap (fun _ ↦ paperBatteryMean) x0₂ wBar zetaBar hx0₂) :=
  ⟨remark2_depends_on_wBar, remark2_depends_on_x0⟩

end Prop1AndStability

/-! ### Post-surrogate ADMM safeguard (`arxiv-version.tex:480–481`) -/

section SurrogateSafeguard

/-- Concrete witness illustrating that a naive surrogate prediction `zBarHat` for `lowerSolutionMap`
need not correspond to any feasible battery control sequence (`zBarHat ∉ mgAvgFeasibleSet`). -/
theorem exists_surrogate_infeasible_witness :
    ∃ (x0 : Fin 1 → ℝ) (wBar zBarHat : Fin 2 → ℝ),
      (∀ i, x0 i ∈ stateSet paperBatteryMean) ∧
      zBarHat ∉ mgAvgFeasibleSet (fun _ : Fin 1 ↦ paperBatteryMean) x0 wBar := by
  refine ⟨fun _ ↦ paperInitialSoc, ![0, 0], ![1, 0], fun _ ↦ paperInitialSoc_mem_stateSet, ?_⟩
  rintro ⟨u, hu, huEq⟩
  have hu0 := (hu 0).1 0
  rw [mem_controlSet_iff, paperBatteryMean_fields.2.2.2.2.2.1,
    paperBatteryMean_fields.2.2.2.2.2.2] at hu0
  have hval := congrFun huEq 0
  simp only [Pi.add_apply, mgAvg_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, controlZeroOutputMap_apply,
    paperBatteryMean_fields.2.2.2.1, Matrix.cons_val_zero] at hval
  linarith [hu0.1, hu0.2.1, hu0.2.2.1, hu0.2.2.2.1]

/-- Concrete witness illustrating that a feasible naive surrogate prediction `zBarHat` can incur
strictly higher tracking cost than zero control `w̄` (`lowerCost ζ̄ w̄ < lowerCost ζ̄ z̄̂`). -/
theorem exists_surrogate_worse_than_zeroControl_witness :
    ∃ (x0 : Fin 1 → ℝ) (wBar zetaBar zBarHat : Fin 2 → ℝ),
      (∀ i, x0 i ∈ stateSet paperBatteryMean) ∧
      zBarHat ∈ mgAvgFeasibleSet (fun _ : Fin 1 ↦ paperBatteryMean) x0 wBar ∧
      lowerCost zetaBar wBar < lowerCost zetaBar zBarHat := by
  let x0 : Fin 1 → ℝ := fun _ ↦ paperInitialSoc
  let wBar : Fin 2 → ℝ := ![0, 0]; let zetaBar : Fin 2 → ℝ := ![0, 0]
  let zBarHat : Fin 2 → ℝ := ![0.1, 0]
  refine ⟨x0, wBar, zetaBar, zBarHat, fun _ ↦ paperInitialSoc_mem_stateSet, ?_, ?_⟩
  · let u : Fin 2 → ℝ × ℝ := ![((0.1 : ℝ), (0 : ℝ)), (0, 0)]
    refine ⟨fun _ ↦ u, fun _ ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩, ?_⟩
    · fin_cases n
      · simp [u, mem_controlSet_iff, paperBatteryMean_fields.2.2.2.2.2.1,
          paperBatteryMean_fields.2.2.2.2.2.2]; norm_num
      · exact zero_mem_controlSet paperBatteryMean
    · fin_cases n <;>
        simp [socTrajectory_succ, socTransition_apply, extendControl_of_lt, u, x0,
          mem_stateSet_iff, paperInitialSoc_eq, paperBatteryMean_fields.1,
          paperBatteryMean_fields.2.1, paperBatteryMean_fields.2.2.1,
          paperBatteryMean_fields.2.2.2.2.1] <;> norm_num
    · ext n; fin_cases n <;>
        simp [mgAvg_apply, wBar, zBarHat, u, controlZeroOutputMap_apply,
          paperBatteryMean_fields.2.2.2.1]
  · simp [lowerCost_apply, Fin.sum_univ_two, wBar, zetaBar, zBarHat]; norm_num

/-- One surrogate-assisted bidirectional iteration replacing Step 4(b) of Algorithm 1 with an
arbitrary surrogate map `surr` and solving Eq. (2) for `deltaNext`. -/
@[expose] def IsSurrogateAlg1Step {Xi N : ℕ} (net : UpperNetwork Xi)
    (surr : (κ : Fin Xi) → (Fin N → ℝ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (zBarNext : Fin Xi → Fin N → ℝ) (deltaNext : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) : Prop :=
  (∀ κ : Fin Xi, zBarNext κ = surr κ (updatedReference net zetaBar zBarPrev deltaPrev κ)) ∧
    IsUpperOptimal net zetaBar zBarNext deltaNext

/-- Definitional identity for `Papers.arxiv_1911_04547.IsSurrogateAlg1Step`. -/
theorem isSurrogateAlg1Step_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (surr : (κ : Fin Xi) → (Fin N → ℝ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (zBarNext : Fin Xi → Fin N → ℝ) (deltaNext : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsSurrogateAlg1Step net surr zetaBar zBarPrev deltaPrev zBarNext deltaNext =
      ((∀ κ : Fin Xi, zBarNext κ = surr κ (updatedReference net zetaBar zBarPrev deltaPrev κ)) ∧
        IsUpperOptimal net zetaBar zBarNext deltaNext) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsSurrogateAlg1Step`. -/
@[simp, grind =]
theorem isSurrogateAlg1Step_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (surr : (κ : Fin Xi) → (Fin N → ℝ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (zBarNext : Fin Xi → Fin N → ℝ) (deltaNext : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsSurrogateAlg1Step net surr zetaBar zBarPrev deltaPrev zBarNext deltaNext ↔
      (∀ κ : Fin Xi, zBarNext κ = surr κ (updatedReference net zetaBar zBarPrev deltaPrev κ)) ∧
        IsUpperOptimal net zetaBar zBarNext deltaNext := Iff.rfl

/-- Trajectory of `jMax` surrogate-assisted Algorithm 1 iterations starting from exact initial
lower-level averages and an optimal initial upper-level exchange policy. -/
@[expose] def IsSurrogateAlg1Trajectory {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (surr : (κ : Fin Xi) → (Fin N → ℝ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (seq : ℕ → (Fin Xi → Fin N → ℝ) × (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) : Prop :=
  ((∀ κ : Fin Xi,
      ∃ z0_κ, IsLowerOptimal (params κ) (x0 κ) (w κ) zetaBar z0_κ ∧
        (seq 0).1 κ = mgAvg z0_κ) ∧
    IsUpperOptimal net zetaBar (seq 0).1 (seq 0).2) ∧
    ∀ j : ℕ, IsSurrogateAlg1Step net surr zetaBar (seq j).1 (seq j).2
      (seq (j + 1)).1 (seq (j + 1)).2

/-- Definitional identity for `Papers.arxiv_1911_04547.IsSurrogateAlg1Trajectory`. -/
theorem isSurrogateAlg1Trajectory_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (surr : (κ : Fin Xi) → (Fin N → ℝ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (seq : ℕ → (Fin Xi → Fin N → ℝ) × (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) :
    IsSurrogateAlg1Trajectory net params x0 w surr zetaBar seq =
      (((∀ κ : Fin Xi, ∃ z0_κ, IsLowerOptimal (params κ) (x0 κ) (w κ) zetaBar z0_κ ∧
          (seq 0).1 κ = mgAvg z0_κ) ∧ IsUpperOptimal net zetaBar (seq 0).1 (seq 0).2) ∧
        ∀ j : ℕ, IsSurrogateAlg1Step net surr zetaBar (seq j).1 (seq j).2
          (seq (j + 1)).1 (seq (j + 1)).2) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsSurrogateAlg1Trajectory`. -/
@[simp, grind =]
theorem isSurrogateAlg1Trajectory_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (surr : (κ : Fin Xi) → (Fin N → ℝ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (seq : ℕ → (Fin Xi → Fin N → ℝ) × (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) :
    IsSurrogateAlg1Trajectory net params x0 w surr zetaBar seq ↔
      ((∀ κ : Fin Xi, ∃ z0_κ, IsLowerOptimal (params κ) (x0 κ) (w κ) zetaBar z0_κ ∧
          (seq 0).1 κ = mgAvg z0_κ) ∧ IsUpperOptimal net zetaBar (seq 0).1 (seq 0).2) ∧
        ∀ j : ℕ, IsSurrogateAlg1Step net surr zetaBar (seq j).1 (seq j).2
          (seq (j + 1)).1 (seq (j + 1)).2 := Iff.rfl

/-- Post-surrogate ADMM/SQP safeguard (`arxiv-version.tex:480–481`): after terminating a
surrogate-assisted loop at `(zBarHat, deltaHat)`, execute one final lower-level ADMM pass
(yielding exact modified lower-level optima `zSafe`) and one upper-level solve (`deltaSafe`). -/
@[expose] noncomputable def surrogateSafeguardStep {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zetaBar : Fin N → ℝ) (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i))
    (zBarHat : Fin Xi → Fin N → ℝ) (deltaHat : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :=
  let zSafe : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ := fun κ ↦
    Classical.choose (exists_isModifiedLowerOptimal net params x0 w zetaBar zBarHat deltaHat κ
      (hx0 κ))
  (zSafe, Classical.choose (exists_isUpperOptimal net zetaBar (coupledAvg zSafe)))

/-- Definitional identity for `Papers.arxiv_1911_04547.surrogateSafeguardStep`. -/
theorem surrogateSafeguardStep_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zetaBar : Fin N → ℝ) (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i))
    (zBarHat : Fin Xi → Fin N → ℝ) (deltaHat : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    surrogateSafeguardStep net params x0 w zetaBar hx0 zBarHat deltaHat =
      let zSafe : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ := fun κ ↦
        Classical.choose (exists_isModifiedLowerOptimal net params x0 w zetaBar zBarHat deltaHat κ
          (hx0 κ))
      (zSafe, Classical.choose (exists_isUpperOptimal net zetaBar (coupledAvg zSafe))) := rfl

/-- **Safeguard feasibility and zero-control dominance (`arxiv-version.tex:480–481`)**: the
post-surrogate ADMM/SQP step always produces a jointly feasible `(zSafe, deltaSafe)` in
`coupledFeasibleSet × upperFeasibleSet`, solves each modified lower-level subproblem (which
coincides with the ADMM limit), never worsens the modified lower-level cost relative to zero
control `u ≡ 0`, and never worsens `upperCost` relative to `deltaHat` or `identityExchange`. -/
theorem surrogateSafeguard_feasible_and_beats_zeroControl {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zetaBar : Fin N → ℝ) (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i))
    (zBarHat : Fin Xi → Fin N → ℝ) (deltaHat : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (hdeltaHat : deltaHat ∈ upperFeasibleSet net N) :
    let res := surrogateSafeguardStep net params x0 w zetaBar hx0 zBarHat deltaHat
    res.1 ∈ coupledFeasibleSet net params x0 w ∧
    res.2 ∈ upperFeasibleSet net N ∧
    (∀ κ : Fin Xi, IsModifiedLowerOptimal net params x0 w zetaBar zBarHat deltaHat κ (res.1 κ)) ∧
    (∀ κ : Fin Xi,
      let zeroOut : Fin (net.agentCount κ) → Fin N → ℝ :=
        fun i ↦ controlOutputMap (params κ i) (w κ i) 0
      lowerCost (updatedReference net zetaBar zBarHat deltaHat κ) (mgAvg (res.1 κ)) ≤
        lowerCost (updatedReference net zetaBar zBarHat deltaHat κ) (mgAvg zeroOut)) ∧
    upperCost net zetaBar (coupledAvg res.1) res.2 ≤
      upperCost net zetaBar (coupledAvg res.1) deltaHat ∧
    upperCost net zetaBar (coupledAvg res.1) res.2 ≤
      upperCost net zetaBar (coupledAvg res.1) (identityExchange Xi N) := by
  dsimp only [surrogateSafeguardStep]
  let zSafe : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ := fun κ ↦
    Classical.choose (exists_isModifiedLowerOptimal net params x0 w zetaBar zBarHat deltaHat κ
      (hx0 κ))
  let deltaSafe : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ :=
    Classical.choose (exists_isUpperOptimal net zetaBar (coupledAvg zSafe))
  have hzSafe : ∀ κ : Fin Xi,
      IsModifiedLowerOptimal net params x0 w zetaBar zBarHat deltaHat κ (zSafe κ) := fun κ ↦
    Classical.choose_spec (exists_isModifiedLowerOptimal net params x0 w zetaBar zBarHat deltaHat κ
      (hx0 κ))
  have hdeltaSafe : IsUpperOptimal net zetaBar (coupledAvg zSafe) deltaSafe :=
    Classical.choose_spec (exists_isUpperOptimal net zetaBar (coupledAvg zSafe))
  refine ⟨(mem_coupledFeasibleSet_iff _ _ _ _ _).mpr fun κ ↦ (hzSafe κ).1, hdeltaSafe.1, hzSafe,
    fun κ ↦ (hzSafe κ).2 ((mem_mgFeasibleSet_iff _ _ _ _).mpr fun i ↦
      ⟨0, zero_mem_feasibleControlSet N (params κ i) (hx0 κ i), rfl⟩),
    hdeltaSafe.2 hdeltaHat, hdeltaSafe.2 (identityExchange_mem_upperFeasibleSet net N)⟩

end SurrogateSafeguard

/-! ### Radial Basis Function (RBF) surrogates (Eq. (12)) -/

section RbfSurrogate

/-- Euclidean input dimension `d = 2 * N + I` of `(w̄, x0, ζ̄) ∈ ℝ^N × ℝ^I × ℝ^N` in
Eq. (11) and Eq. (12). -/
@[expose] def surrogateInputDim (I N : ℕ) : ℕ := 2 * N + I

@[simp]
theorem surrogateInputDim_eq (I N : ℕ) : surrogateInputDim I N = 2 * N + I := rfl

/-- Pack a lower-level input triple `(w̄, x0, ζ̄)` into `EuclideanSpace ℝ (Fin (2 * N + I))`. -/
@[expose] noncomputable def packSurrogateInput {I N : ℕ} (wBar : Fin N → ℝ) (x0 : Fin I → ℝ)
    (zetaBar : Fin N → ℝ) : EuclideanSpace ℝ (Fin (surrogateInputDim I N)) :=
  WithLp.toLp 2 fun k : Fin (surrogateInputDim I N) ↦
    if h1 : k.1 < N then wBar ⟨k.1, h1⟩
    else if h2 : k.1 < N + I then x0 ⟨k.1 - N, by omega⟩
    else zetaBar ⟨k.1 - (N + I), by
      have hk : k.1 < 2 * N + I := k.2
      omega⟩

/-- Definitional identity for `Papers.arxiv_1911_04547.packSurrogateInput`. -/
theorem packSurrogateInput_def {I N : ℕ} (wBar : Fin N → ℝ) (x0 : Fin I → ℝ)
    (zetaBar : Fin N → ℝ) :
    packSurrogateInput wBar x0 zetaBar =
      WithLp.toLp 2 fun k : Fin (surrogateInputDim I N) ↦
        if h1 : k.1 < N then wBar ⟨k.1, h1⟩
        else if h2 : k.1 < N + I then x0 ⟨k.1 - N, by omega⟩
        else zetaBar ⟨k.1 - (N + I), by have hk : k.1 < 2 * N + I := k.2; omega⟩ := rfl

/-- Vector-valued Radial Basis Function surrogate `\varphi^{\mathrm{RBF}}(\chi)` with affine
regularization `q(χ) = β₀ + B χ` (Eq. (12), `arxiv-version.tex:523–526`). -/
@[expose] noncomputable def rbfSurrogate {d M N : ℕ} (phi : ℝ → ℝ)
    (nodes : Fin M → EuclideanSpace ℝ (Fin d)) (alpha : Fin M → Fin N → ℝ)
    (beta0 : Fin N → ℝ) (B : Matrix (Fin N) (Fin d) ℝ)
    (chi : EuclideanSpace ℝ (Fin d)) (n : Fin N) : ℝ :=
  (∑ m : Fin M, phi ‖chi - nodes m‖ * alpha m n) + beta0 n + ∑ j : Fin d, B n j * chi.ofLp j

/-- Definitional identity for `Papers.arxiv_1911_04547.rbfSurrogate`. -/
theorem rbfSurrogate_def {d M N : ℕ} (phi : ℝ → ℝ) (nodes : Fin M → EuclideanSpace ℝ (Fin d))
    (alpha : Fin M → Fin N → ℝ) (beta0 : Fin N → ℝ) (B : Matrix (Fin N) (Fin d) ℝ)
    (chi : EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    rbfSurrogate phi nodes alpha beta0 B chi n =
      (∑ m : Fin M, phi ‖chi - nodes m‖ * alpha m n) + beta0 n +
        ∑ j : Fin d, B n j * chi.ofLp j := rfl

/-- Continuity of `rbfSurrogate` whenever the radial kernel profile `phi` is continuous. -/
theorem continuous_rbfSurrogate {d M N : ℕ} {phi : ℝ → ℝ} (hphi : Continuous phi)
    (nodes : Fin M → EuclideanSpace ℝ (Fin d)) (alpha : Fin M → Fin N → ℝ)
    (beta0 : Fin N → ℝ) (B : Matrix (Fin N) (Fin d) ℝ) :
    Continuous (rbfSurrogate phi nodes alpha beta0 B) := by
  refine continuous_pi fun n ↦ ?_; unfold rbfSurrogate
  exact ((continuous_finsetSum _ fun m _ ↦ (hphi.comp (continuous_norm.comp
    (continuous_id.sub continuous_const))).mul continuous_const).add continuous_const).add
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)))

/-- Every affine-linear functional `χ ↦ β₀ + ∑ j, B j * χ.ofLp j` lies in the degree-`1`
multivariate Euclidean polynomial subspace `RadialBasis.euclideanPolySubspace d 1`. -/
theorem affineReg_mem_euclideanPolySubspace (d : ℕ) (beta0 : ℝ) (B : Fin d → ℝ) :
    (fun z : EuclideanSpace ℝ (Fin d) ↦ beta0 + ∑ j : Fin d, B j * z.ofLp j) ∈
      RadialBasis.euclideanPolySubspace d 1 := by
  have hlin : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, B j * z.ofLp j) =
      ∑ j : Fin d, B j • RadialBasis.euclideanMonomial d (Pi.single j 1) := by
    ext z
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RadialBasis.euclideanMonomial_single_one]
  refine (RadialBasis.euclideanPolySubspace d 1).add_mem
    (RadialBasis.const_mem_euclideanPolySubspace d 1 beta0) ?_
  rw [hlin]; refine (RadialBasis.euclideanPolySubspace d 1).sum_mem fun j _ ↦
    (RadialBasis.euclideanPolySubspace d 1).smul_mem (B j)
      (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace ?_)
  classical simp [Pi.single_apply]

private lemma affinePoly_decompose {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ RadialBasis.euclideanPolySubspace d 1) :
    ∃ (c0 : ℝ) (c : Fin d → ℝ), ∀ z : EuclideanSpace ℝ (Fin d),
      q z = c0 + ∑ j : Fin d, c j * z.ofLp j := by
  induction hq using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu; have hsum_le : ∑ j : Fin d, α.1 j ≤ 1 := α.2
    by_cases hall : ∀ j : Fin d, α.1 j = 0
    · exact ⟨1, 0, fun z ↦ by simp [RadialBasis.euclideanMonomial_def, hall]⟩
    · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
      have hval1 : α.1 j₀ = 1 := by
        have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α.1 j)) (Finset.mem_univ j₀)
        omega
      have hother : ∀ j : Fin d, j ≠ j₀ → α.1 j = 0 := fun j hj ↦ by
        have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ α.1 k) (Finset.mem_univ j₀)
        have hle := Finset.single_le_sum (fun (k : Fin d) _ ↦ Nat.zero_le (α.1 k))
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        omega
      refine ⟨0, fun j ↦ if j = j₀ then 1 else 0, fun z ↦ ?_⟩
      have hprod : RadialBasis.euclideanMonomial d α.1 z = z.ofLp j₀ := by
        rw [RadialBasis.euclideanMonomial_def, Finset.prod_eq_single j₀
          (fun j _ hj ↦ by simp [hother j hj]) (fun h ↦ False.elim (h (Finset.mem_univ j₀)))]
        simp [hval1]
      change RadialBasis.euclideanMonomial d α.1 z =
        0 + ∑ j : Fin d, (if j = j₀ then (1 : ℝ) else 0) * z.ofLp j
      rw [hprod]; simp
  | zero => exact ⟨0, 0, fun _ ↦ by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨c0, c, hcu⟩ := hu; obtain ⟨d0, d', hcv⟩ := hv
    exact ⟨c0 + d0, c + d', fun z ↦ by
      simp only [Pi.add_apply, hcu z, hcv z, Finset.sum_add_distrib, add_mul]; ring⟩
  | smul r u _ hu =>
    obtain ⟨c0, c, hcu⟩ := hu
    exact ⟨r * c0, r • c, fun z ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hcu z, mul_add, Finset.mul_sum, mul_assoc]⟩

/-- **Unique RBF saddle-point interpolation (Eq. (12))**: for any continuous radial
profile `phi` whose radial kernel is strictly conditionally positive definite with respect to
`euclideanPolySubspace d 1`, pairwise distinct affine-unisolvent training nodes `nodes`, and target
samples `targets`, there exists a unique tuple `(alpha, beta0, B)` satisfying both the exact
interpolation equations `rbfSurrogate phi nodes alpha beta0 B (nodes m) = targets m` and the
polynomial moment vanishing conditions. -/
theorem existsUnique_rbfSurrogate_interpolation {d M N : ℕ} {phi : ℝ → ℝ}
    (hcpd : Matrix.IsStrictlyCPD (RadialBasis.euclideanPolySubspace d 1)
      (fun u v : EuclideanSpace ℝ (Fin d) ↦ phi ‖u - v‖))
    {nodes : Fin M → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective nodes)
    (huni : RadialBasis.IsPolyUnisolventOn d 1 nodes)
    (targets : Fin M → Fin N → ℝ) :
    ∃! sol : (Fin M → Fin N → ℝ) × (Fin N → ℝ) × Matrix (Fin N) (Fin d) ℝ,
      (∀ m n, rbfSurrogate phi nodes sol.1 sol.2.1 sol.2.2 (nodes m) n = targets m n) ∧
      (∀ n, ∑ m : Fin M, sol.1 m n = 0) ∧
      (∀ n j, ∑ m : Fin M, sol.1 m n * (nodes m).ofLp j = 0) := by
  classical
  let Q := Fintype.card (MvPolynomial.PrincipalLattice d 1)
  let eQ : Fin Q ≃ MvPolynomial.PrincipalLattice d 1 := (Fintype.equivFin _).symm
  let b : Module.Basis (Fin Q) ℝ (RadialBasis.euclideanPolySubspace d 1) :=
    (RadialBasis.euclideanPolyBasis d 1).reindex eQ.symm
  have hcoord : ∀ n : Fin N, ∃! cd : (Fin M → ℝ) × (Fin Q → ℝ),
      (∀ m, ∑ j, cd.1 j * phi ‖nodes m - nodes j‖ +
          ∑ l, cd.2 l * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes m) = targets m n) ∧
        (∀ l, ∑ j, cd.1 j * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes j) = 0) :=
    fun n ↦ Matrix.existsUnique_cpdSaddlePoint hcpd b hinj huni (fun m ↦ targets m n)
  let cF : Fin N → Fin M → ℝ := fun n ↦ (Classical.choose (hcoord n)).1
  let dF : Fin N → Fin Q → ℝ := fun n ↦ (Classical.choose (hcoord n)).2
  have hspec : ∀ n : Fin N,
      (∀ m, ∑ j, cF n j * phi ‖nodes m - nodes j‖ +
          ∑ l, dF n l * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes m) = targets m n) ∧
        (∀ l, ∑ j, cF n j * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes j) = 0) :=
    fun n ↦ (Classical.choose_spec (hcoord n)).1
  let qFun : Fin N → RadialBasis.euclideanPolySubspace d 1 := fun n ↦ ∑ l, dF n l • b l
  have haff : ∀ n, ∃ c0 : ℝ, ∃ c : Fin d → ℝ, ∀ z : EuclideanSpace ℝ (Fin d),
      (qFun n : EuclideanSpace ℝ (Fin d) → ℝ) z = c0 + ∑ j : Fin d, c j * z.ofLp j :=
    fun n ↦ affinePoly_decompose (qFun n).2
  let alpha0 : Fin M → Fin N → ℝ := fun m n ↦ cF n m
  let beta0 : Fin N → ℝ := fun n ↦ Classical.choose (haff n)
  let B0 : Matrix (Fin N) (Fin d) ℝ :=
    Matrix.of fun n j ↦ Classical.choose (Classical.choose_spec (haff n)) j
  have hq_eval : ∀ n (z : EuclideanSpace ℝ (Fin d)),
      ∑ l, dF n l * (b l : EuclideanSpace ℝ (Fin d) → ℝ) z =
        beta0 n + ∑ j : Fin d, B0 n j * z.ofLp j := fun n z ↦ by
    simpa [qFun, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, beta0, B0] using
      Classical.choose_spec (Classical.choose_spec (haff n)) z
  have hann_poly : ∀ (n : Fin N) {p : EuclideanSpace ℝ (Fin d) → ℝ},
      p ∈ RadialBasis.euclideanPolySubspace d 1 → ∑ m : Fin M, cF n m * p (nodes m) = 0 := by
    intro n p hp
    have hp_exp : p = ∑ l, b.repr ⟨p, hp⟩ l • (b l : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa only [Submodule.subtype_apply, map_sum, map_smul] using
        congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace d 1))
          ((b.sum_repr ⟨p, hp⟩).symm)
    calc ∑ m : Fin M, cF n m * p (nodes m)
        = ∑ m : Fin M, ∑ l, cF n m * (b.repr ⟨p, hp⟩ l *
            (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes m)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [show p (nodes m) = ∑ l, b.repr ⟨p, hp⟩ l *
                (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes m) from by
              conv_lhs => rw [hp_exp]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul],
              Finset.mul_sum]
      _ = ∑ l, b.repr ⟨p, hp⟩ l * ∑ m : Fin M,
            cF n m * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes m) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = 0 := by simp [(hspec n).2]
  refine ⟨(alpha0, beta0, B0), ⟨fun m n ↦ ?_, fun n ↦ ?_, fun n j ↦ ?_⟩, ?_⟩
  · unfold rbfSurrogate
    rw [Finset.sum_congr rfl (f := fun m' ↦ phi ‖nodes m - nodes m'‖ * alpha0 m' n)
      (fun _ _ ↦ mul_comm _ _), add_assoc, ← hq_eval n (nodes m)]
    exact (hspec n).1 m
  · simpa [alpha0] using hann_poly n (RadialBasis.const_mem_euclideanPolySubspace d 1 1)
  · have hm : RadialBasis.euclideanMonomial d (Pi.single j 1) ∈
        RadialBasis.euclideanPolySubspace d 1 :=
      RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp [Pi.single_apply])
    simpa [alpha0, RadialBasis.euclideanMonomial_single_one] using hann_poly n hm
  · rintro ⟨alpha', beta', B'⟩ ⟨hInterp, hM0, hMj⟩
    have huniq_n : ∀ n : Fin N, (fun m ↦ alpha' m n) = cF n ∧
        (fun z : EuclideanSpace ℝ (Fin d) ↦ beta' n + ∑ j, B' n j * z.ofLp j) =
          (fun z : EuclideanSpace ℝ (Fin d) ↦ beta0 n + ∑ j, B0 n j * z.ofLp j) := by
      intro n
      let q' : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ beta' n + ∑ j, B' n j * z.ofLp j
      have hq'_mem : q' ∈ RadialBasis.euclideanPolySubspace d 1 :=
        affineReg_mem_euclideanPolySubspace d (beta' n) (fun j ↦ B' n j)
      let d' : Fin Q → ℝ := b.repr ⟨q', hq'_mem⟩
      have hq'_exp : ∀ z, ∑ l, d' l * (b l : EuclideanSpace ℝ (Fin d) → ℝ) z = q' z := fun z ↦ by
        simpa only [Submodule.subtype_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, d'] using congrFun (congrArg
            (Submodule.subtype (RadialBasis.euclideanPolySubspace d 1))
            (b.sum_repr ⟨q', hq'_mem⟩)) z
      have hsol' : (∀ m, ∑ j, alpha' j n * phi ‖nodes m - nodes j‖ +
            ∑ l, d' l * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes m) = targets m n) ∧
          (∀ l, ∑ j, alpha' j n * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes j) = 0) := by
        refine ⟨fun m ↦ ?_, fun l ↦ ?_⟩
        · rw [hq'_exp (nodes m)]; have hin := hInterp m n; unfold rbfSurrogate at hin
          simpa only [q', mul_comm (phi _), add_assoc] using hin
        · obtain ⟨c0, c, hc⟩ := affinePoly_decompose (b l).2
          have hsum_c : ∑ j : Fin M, alpha' j n * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes j) =
              c0 * ∑ j : Fin M, alpha' j n +
                ∑ k : Fin d, c k * ∑ j : Fin M, alpha' j n * (nodes j).ofLp k :=
            calc ∑ j : Fin M, alpha' j n * (b l : EuclideanSpace ℝ (Fin d) → ℝ) (nodes j)
                = ∑ j : Fin M, (alpha' j n * c0 +
                    ∑ k : Fin d, alpha' j n * (c k * (nodes j).ofLp k)) :=
                  Finset.sum_congr rfl fun j _ ↦ by rw [hc (nodes j), mul_add, Finset.mul_sum]
              _ = c0 * ∑ j : Fin M, alpha' j n +
                    ∑ k : Fin d, c k * ∑ j : Fin M, alpha' j n * (nodes j).ofLp k := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
                  congr 1
                  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
                  · exact Finset.sum_congr rfl fun k _ ↦ by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_c, hM0 n, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [hMj n k, mul_zero]
      have hcd_eq : ((fun m ↦ alpha' m n), d') = (cF n, dF n) := (hcoord n).unique hsol' (hspec n)
      refine ⟨congrArg Prod.fst hcd_eq, ?_⟩
      ext z
      have hq'z : q' z = ∑ l, d' l * (b l : EuclideanSpace ℝ (Fin d) → ℝ) z := (hq'_exp z).symm
      have hq0z := hq_eval n z; have hd_eq : d' = dF n := congrArg Prod.snd hcd_eq
      change q' z = beta0 n + ∑ j, B0 n j * z.ofLp j; rw [hq'z, hd_eq, hq0z]
    have ha_eq : alpha' = alpha0 := funext fun m ↦ funext fun n ↦ congrFun (huniq_n n).1 m
    have hb_eq : beta' = beta0 := funext fun n ↦ by simpa using congrFun (huniq_n n).2 0
    have hB_eq : B' = B0 := by
      ext n j
      have hsub := congrFun (huniq_n n).2 (EuclideanSpace.single j (1 : ℝ))
      have h0 := congrFun (huniq_n n).2 0
      simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
      have heq_j : beta' n + B' n j = beta0 n + B0 n j := by
        simpa [EuclideanSpace.single, Pi.single_apply] using hsub
      rw [h0] at heq_j; exact add_left_cancel heq_j
    exact Prod.ext ha_eq (Prod.ext hb_eq hB_eq)

/-- Canonical `(d + 1)`-point simplex anchor stencil `{0, e_0, ..., e_{d-1}}` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def simplexAnchorNodes (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d)
  | ⟨0, _⟩ => 0
  | ⟨i + 1, hi⟩ => EuclideanSpace.single ⟨i, Nat.lt_of_succ_lt_succ hi⟩ 1

/-- The simplex anchor stencil `simplexAnchorNodes d` is injective. -/
theorem simplexAnchorNodes_injective (d : ℕ) : Function.Injective (simplexAnchorNodes d) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · exfalso
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨j, by omega⟩) hij
    simp [simplexAnchorNodes, EuclideanSpace.single] at h
  · exfalso
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨i, by omega⟩) hij
    simp [simplexAnchorNodes, EuclideanSpace.single] at h
  · congr 1; by_contra hne
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨i, by omega⟩) hij
    simp [simplexAnchorNodes, EuclideanSpace.single, Fin.ext_iff, show i ≠ j from by omega] at h

/-- The simplex anchor stencil `simplexAnchorNodes d` is unisolvent for affine linear functions
`RadialBasis.euclideanPolySubspace d 1`. -/
theorem isPolyUnisolventOn_simplexAnchorNodes (d : ℕ) :
    RadialBasis.IsPolyUnisolventOn d 1 (simplexAnchorNodes d) := by
  intro p hp hvan
  obtain ⟨c0, c, hce⟩ := affinePoly_decompose hp
  have hc0 : c0 = 0 := by
    have h0 := hvan ⟨0, Nat.zero_lt_succ d⟩; rw [hce] at h0; simpa [simplexAnchorNodes] using h0
  have hc : ∀ j : Fin d, c j = 0 := fun j ↦ by
    have hj := hvan ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    rw [hce, hc0, zero_add] at hj; simpa [simplexAnchorNodes, EuclideanSpace.single] using hj
  ext z; rw [hce z, hc0, zero_add]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hc j, zero_mul]

/-- Unique Gaussian RBF interpolant (`phi r = exp (-t * r^2)`, `t > 0`) on any pairwise distinct
affine-unisolvent stencil `nodes`. -/
theorem existsUnique_gaussianRbf_interpolation {d M N : ℕ} {t : ℝ} (ht : 0 < t)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective nodes)
    (huni : RadialBasis.IsPolyUnisolventOn d 1 nodes) (targets : Fin M → Fin N → ℝ) :
    ∃! sol : (Fin M → Fin N → ℝ) × (Fin N → ℝ) × Matrix (Fin N) (Fin d) ℝ,
      (∀ m n, rbfSurrogate (fun r ↦ Real.exp (-t * r ^ 2))
          nodes sol.1 sol.2.1 sol.2.2 (nodes m) n = targets m n) ∧
      (∀ n, ∑ m : Fin M, sol.1 m n = 0) ∧
      (∀ n j, ∑ m : Fin M, sol.1 m n * (nodes m).ofLp j = 0) :=
  existsUnique_rbfSurrogate_interpolation
    ((RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht).mono
      bot_le) hinj huni targets

/-- Unique polyharmonic spline RBF interpolant (`polyharmonicProfile ℓ`, `1 ≤ ℓ ≤ 3`) on any
pairwise distinct affine-unisolvent stencil `nodes` with `(-1)^(ℓ/2+1)` absorbed in the signed
radial weights. -/
theorem existsUnique_polyharmonicRbf_interpolation {d M N ℓ : ℕ} (hℓ : 0 < ℓ) (hℓ_le : ℓ / 2 ≤ 1)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective nodes)
    (huni : RadialBasis.IsPolyUnisolventOn d 1 nodes) (targets : Fin M → Fin N → ℝ) :
    ∃! sol : (Fin M → Fin N → ℝ) × (Fin N → ℝ) × Matrix (Fin N) (Fin d) ℝ,
      (∀ m n, rbfSurrogate (fun r ↦ (-1 : ℝ) ^ (ℓ / 2 + 1) * RadialBasis.polyharmonicProfile ℓ r)
          nodes sol.1 sol.2.1 sol.2.2 (nodes m) n = targets m n) ∧
      (∀ n, ∑ m : Fin M, sol.1 m n = 0) ∧
      (∀ n j, ∑ m : Fin M, sol.1 m n * (nodes m).ofLp j = 0) :=
  existsUnique_rbfSurrogate_interpolation
    (RadialBasis.isStrictlyCPD_signedPolyharmonicKernel (d := d) hℓ hℓ_le) hinj huni targets

/-- Concrete Section 5.2 Microgrid 1 RBF interpolation witness (`N = 6`, `I = 50`, input
dimension `d = 62`, 63 simplex anchor nodes): the Gaussian RBF surrogate admits a unique
interpolant matching exact `lowerSolutionMap` values at the anchor inputs. -/
theorem paperMG1Rbf_interpolation_witness :
    let d := surrogateInputDim 50 6; let nodes := simplexAnchorNodes d
    let params : Fin 50 → BatteryParams := fun _ ↦ paperBatteryMean
    let x0 : Fin 50 → ℝ := fun _ ↦ paperInitialSoc
    let hx0 : ∀ i : Fin 50, x0 i ∈ stateSet (params i) := fun _ ↦ paperInitialSoc_mem_stateSet
    let targets : Fin (d + 1) → Fin 6 → ℝ := fun m ↦ lowerSolutionMap params x0
      (fun k ↦ (nodes m).ofLp ⟨k.1, by dsimp [d, surrogateInputDim]; omega⟩)
      (fun k ↦ (nodes m).ofLp ⟨56 + k.1, by dsimp [d, surrogateInputDim]; omega⟩) hx0
    d = 62 ∧ Function.Injective nodes ∧ RadialBasis.IsPolyUnisolventOn d 1 nodes ∧
    ∃! sol : (Fin (d + 1) → Fin 6 → ℝ) × (Fin 6 → ℝ) × Matrix (Fin 6) (Fin d) ℝ,
      (∀ m n, rbfSurrogate (fun r ↦ Real.exp (-r ^ 2)) nodes sol.1 sol.2.1 sol.2.2 (nodes m) n =
        targets m n) ∧
      (∀ n, ∑ m : Fin (d + 1), sol.1 m n = 0) ∧
      (∀ n j, ∑ m : Fin (d + 1), sol.1 m n * (nodes m).ofLp j = 0) := by
  dsimp only [surrogateInputDim]
  refine ⟨rfl, simplexAnchorNodes_injective 62, isPolyUnisolventOn_simplexAnchorNodes 62, ?_⟩
  simpa only [neg_one_mul] using existsUnique_gaussianRbf_interpolation (t := 1) one_pos
    (simplexAnchorNodes_injective 62) (isPolyUnisolventOn_simplexAnchorNodes 62) _

end RbfSurrogate

/-! ### Sigmoid Feedforward Neural Network surrogates (Eq. (13)) -/

section NNSurrogate

/-- Unactivated coordinate realization `Fin d → Fin N` of a feedforward neural network
`Φ : NeuralNetwork.ANN` using `Real.sigmoid` hidden-layer activations. -/
@[expose] noncomputable def nnSurrogateRaw (Φ : NeuralNetwork.ANN) {d N : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = N) (chi : EuclideanSpace ℝ (Fin d)) : Fin N → ℝ :=
  Φ.realizeAt Real.sigmoid hin hout chi.ofLp

/-- Definitional identity for `Papers.arxiv_1911_04547.nnSurrogateRaw`. -/
theorem nnSurrogateRaw_def (Φ : NeuralNetwork.ANN) {d N : ℕ} (hin : Φ.inDim = d)
    (hout : Φ.outDim = N) (chi : EuclideanSpace ℝ (Fin d)) :
    nnSurrogateRaw Φ hin hout chi = Φ.realizeAt Real.sigmoid hin hout chi.ofLp := rfl

/-- Activated sigmoid feedforward surrogate `\varphi^{\mathrm{NN}}(\chi)` applying `Real.sigmoid`
at the output layer (Eq. (13), `arxiv-version.tex:550–553`). -/
@[expose] noncomputable def nnSurrogateActivated (Φ : NeuralNetwork.ANN) {d N : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = N) (chi : EuclideanSpace ℝ (Fin d)) : Fin N → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (nnSurrogateRaw Φ hin hout chi)

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.nnSurrogateActivated`. -/
@[simp, grind =]
theorem nnSurrogateActivated_apply (Φ : NeuralNetwork.ANN) {d N : ℕ} (hin : Φ.inDim = d)
    (hout : Φ.outDim = N) (chi : EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    nnSurrogateActivated Φ hin hout chi n = Real.sigmoid (nnSurrogateRaw Φ hin hout chi n) := rfl

/-- Explicit two-layer formula for `nnSurrogateActivated` (`l = 2`, one hidden layer of width `h`):
`\sigma(W₂ \sigma(W₁ \chi + b₁) + b₂)`. -/
theorem nnSurrogateActivated_two_layer {d h N : ℕ} (L₁ : NeuralNetwork.AffineLayer d h)
    (L₂ : NeuralNetwork.AffineLayer h N) (chi : EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    let Φ : NeuralNetwork.ANN :=
      ⟨d, N, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩
    nnSurrogateActivated Φ rfl rfl chi n =
      Real.sigmoid (L₂.eval (fun j ↦ Real.sigmoid (L₁.eval chi.ofLp j)) n) := rfl

private theorem contDiff_nnChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) {k : WithTop ℕ∞}
    {a : ℝ → ℝ} (ha : ContDiff ℝ k a) : ContDiff ℝ k (c.realize a) := by
  have hAff : ∀ {p q : ℕ} (L : NeuralNetwork.AffineLayer p q), ContDiff ℝ k L.eval := fun L ↦ by
    refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ k fun x : Fin _ → ℝ ↦ (∑ j, L.weight i j * x j) + L.bias i
    exact (ContDiff.sum fun j _ ↦
      contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin _ ↦ ℝ) j)).add contDiff_const
  induction c with
  | single L => exact hAff L
  | cons head tail ih =>
    exact ih.comp ((contDiff_pi.mpr fun i ↦ ha.comp (contDiff_apply ℝ _ i)).comp (hAff head))

/-- Global `C^∞` smoothness of `nnSurrogateRaw`. -/
theorem contDiff_nnSurrogateRaw (Φ : NeuralNetwork.ANN) {d N : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = N) {k : WithTop ℕ∞} :
    ContDiff ℝ k (nnSurrogateRaw Φ hin hout) :=
  ((contDiff_pi.mpr fun i ↦ contDiff_apply ℝ _ (i.cast hout.symm)).comp
    ((contDiff_nnChain Φ.chain (contDiff_sigmoid.of_le le_top)).comp
      (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ _ (i.cast hin)))).comp
    (PiLp.contDiff_ofLp (p := 2))

/-- Global `C^∞` smoothness of `nnSurrogateActivated`. -/
theorem contDiff_nnSurrogateActivated (Φ : NeuralNetwork.ANN) {d N : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = N) {k : WithTop ℕ∞} :
    ContDiff ℝ k (nnSurrogateActivated Φ hin hout) :=
  (contDiff_pi.mpr fun i ↦
    (contDiff_sigmoid.of_le le_top).comp (contDiff_apply ℝ _ i)).comp
    (contDiff_nnSurrogateRaw Φ hin hout)

/-- Every coordinate of `nnSurrogateActivated` lies strictly in `(0, 1)`. -/
theorem nnSurrogateActivated_mem_Ioo (Φ : NeuralNetwork.ANN) {d N : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = N) (chi : EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    nnSurrogateActivated Φ hin hout chi n ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Concrete Section 4.3 / 5.2 two-layer feedforward architecture for Microgrid 1 (`N = 6`,
`I = 50`, dimensions `[62, 10, 6]`). -/
@[expose] def paperNNArchitecture (L₁ : NeuralNetwork.AffineLayer 62 10)
    (L₂ : NeuralNetwork.AffineLayer 10 6) : NeuralNetwork.ANN :=
  ⟨62, 6, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩

/-- Section 4.3 / 5.2 neural network surrogate witness: `paperNNArchitecture` has dimensions
`[62, 10, 6]`, `696` trainable scalar parameters, `HasPosDims`, and globally smooth `(0, 1)`-bounded
realization. -/
theorem paperNNSurrogate_witness (L₁ : NeuralNetwork.AffineLayer 62 10)
    (L₂ : NeuralNetwork.AffineLayer 10 6) :
    let Φ := paperNNArchitecture L₁ L₂
    Φ.dims = [62, 10, 6] ∧ Φ.paramCount = 696 ∧ Φ.HasPosDims ∧
      ContDiff ℝ ⊤ (nnSurrogateActivated Φ rfl rfl) ∧
      ∀ chi n, nnSurrogateActivated Φ rfl rfl chi n ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨rfl, rfl, by simp [paperNNArchitecture], contDiff_nnSurrogateActivated _ rfl rfl,
    fun chi n ↦ nnSurrogateActivated_mem_Ioo _ rfl rfl chi n⟩

end NNSurrogate

/-! ### Receding-horizon MPC (Algorithm 2 & Eq. (14)) -/

section MPC

/-- Single receding-horizon MPC state update applying the first control `u k 0` of a horizon-`N`
feasible control plan `(u k)` to advance the microgrid states `x k ↦ x (k + 1)`. -/
@[expose] def mpcStep {Xi : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (u0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ × ℝ) :
    (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ :=
  fun κ i ↦ socTransition (params κ i) (x κ i) (u0 κ i)

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.mpcStep`. -/
@[simp, grind =]
theorem mpcStep_apply {Xi : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (u0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ × ℝ)
    (κ : Fin Xi) (i : Fin (net.agentCount κ)) :
    mpcStep net params x u0 κ i = socTransition (params κ i) (x κ i) (u0 κ i) := rfl

/-- If `x` is state-feasible and `uPlan` is a feasible horizon-`N` control plan (`1 ≤ N`), then
`mpcStep` preserves `stateSet` for every agent in every microgrid. -/
theorem mpcStep_mem_stateSet {Xi N : ℕ} (hN : 1 ≤ N) (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (uPlan : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ × ℝ)
    (hu : ∀ κ i, IsFeasibleControl (params κ i) (x κ i) (uPlan κ i)) :
    ∀ κ i, mpcStep net params x (fun κ i ↦ uPlan κ i ⟨0, hN⟩) κ i ∈ stateSet (params κ i) := by
  intro κ i
  have h1 := (hu κ i).2 ⟨1, Nat.succ_lt_succ hN⟩
  change socTrajectory (params κ i) (x κ i) (extendControl (uPlan κ i)) 1 ∈
    stateSet (params κ i) at h1
  rwa [socTrajectory_succ, socTrajectory_zero, extendControl_of_lt (uPlan κ i) hN] at h1

/-- Extract a feasible joint control plan implementing a feasible Algorithm 1 output `zStar` at the
current state `x`. -/
@[expose] noncomputable def alg1ControlPlan {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zStar : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (hz : zStar ∈ coupledFeasibleSet net params x w) :
    (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ × ℝ :=
  fun κ i ↦ Classical.choose
    ((mem_feasibleOutputSet_iff (params κ i) (x κ i) (w κ i) (zStar κ i)).mp
      ((mem_mgFeasibleSet_iff (params κ) (x κ) (w κ) (zStar κ)).mp
        ((mem_coupledFeasibleSet_iff net params x w zStar).mp hz κ) i))

/-- Specification of `alg1ControlPlan`: each extracted control is feasible and realizes `zStar`. -/
theorem alg1ControlPlan_spec {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zStar : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (hz : zStar ∈ coupledFeasibleSet net params x w)
    (κ : Fin Xi) (i : Fin (net.agentCount κ)) :
    IsFeasibleControl (params κ i) (x κ i) (alg1ControlPlan net params x w zStar hz κ i) ∧
      controlOutputMap (params κ i) (w κ i) (alg1ControlPlan net params x w zStar hz κ i) =
        zStar κ i :=
  Classical.choose_spec
    ((mem_feasibleOutputSet_iff (params κ i) (x κ i) (w κ i) (zStar κ i)).mp
      ((mem_mgFeasibleSet_iff (params κ) (x κ) (w κ) (zStar κ)).mp
        ((mem_coupledFeasibleSet_iff net params x w zStar).mp hz κ) i))

/-- Causal receding-horizon closed-loop state trajectory via `Dynamics.stateRollout`. -/
@[expose] def mpcClosedLoopTrajectory {Xi : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (uSeq : ℕ → (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ × ℝ) :
    ℕ → (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ :=
  Dynamics.stateRollout (fun _ ↦ mpcStep net params) x0 uSeq

/-- Evaluation of `mpcClosedLoopTrajectory` at time `0`. -/
@[simp, grind =]
theorem mpcClosedLoopTrajectory_zero {Xi : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (uSeq : ℕ → (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ × ℝ) :
    mpcClosedLoopTrajectory net params x0 uSeq 0 = x0 := rfl

/-- One-step recurrence for `mpcClosedLoopTrajectory`. -/
@[simp, grind =]
theorem mpcClosedLoopTrajectory_succ {Xi : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (uSeq : ℕ → (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ × ℝ) (k : ℕ) :
    mpcClosedLoopTrajectory net params x0 uSeq (k + 1) =
      mpcStep net params (mpcClosedLoopTrajectory net params x0 uSeq k) (uSeq k) := rfl

/-- If each step control `uSeq k` comes from a feasible horizon-`N` plan at the current closed-loop
state, then `mpcClosedLoopTrajectory` remains in `stateSet` for all `k : ℕ`. -/
theorem mpcClosedLoopTrajectory_mem_stateSet {Xi N : ℕ} (hN : 1 ≤ N) (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i))
    (uSeq : ℕ → (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ × ℝ)
    (hstep : ∀ k, ∃ uPlan : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ × ℝ,
      (∀ κ i, IsFeasibleControl (params κ i)
        (mpcClosedLoopTrajectory net params x0 uSeq k κ i) (uPlan κ i)) ∧
      uSeq k = fun κ i ↦ uPlan κ i ⟨0, hN⟩) (k : ℕ) :
    ∀ κ i, mpcClosedLoopTrajectory net params x0 uSeq k κ i ∈ stateSet (params κ i) := by
  induction k with
  | zero => exact fun κ i ↦ hx0 κ i
  | succ k _ =>
    intro κ i; obtain ⟨uPlan, huPlan, huEq⟩ := hstep k
    rw [mpcClosedLoopTrajectory_succ, huEq]
    exact mpcStep_mem_stateSet hN net params _ uPlan huPlan κ i

/-- Closed-loop Algorithm 2 MPC trajectory (`arxiv-version.tex:571–581`): at each step `k`, runs
Algorithm 1 from the current state `x(k)`, forecast `wPred k`, and sliding reference `zetaSeq k`,
stops at `algorithm1StopIndex`, and implements the first control `u*(0)`. -/
@[expose]
noncomputable def alg2ClosedLoopTrajectory {Xi N : ℕ} (hN : 1 ≤ N) (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (wPred : ℕ → (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zetaSeq : ℕ → Fin N → ℝ) (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i))
    (jMax : ℕ) (eps : ℝ) :
    ℕ → Σ' x : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ,
      (∀ κ i, x κ i ∈ stateSet (params κ i))
  | 0 => ⟨x0, hx0⟩
  | k + 1 =>
    let prev := alg2ClosedLoopTrajectory hN net params x0 wPred zetaSeq hx0 jMax eps k
    let seq := algorithm1Iter net params prev.1 (wPred k) (zetaSeq k) prev.2
    let stop := algorithm1StopIndex net (zetaSeq k) seq jMax eps
    let zStar := (seq stop).1
    let hzStar := (isFeasible_of_isAlgorithm1Trajectory
      (algorithm1Iter_isAlgorithm1Trajectory net params prev.1 (wPred k) (zetaSeq k) prev.2) stop).1
    let uPlan := alg1ControlPlan net params prev.1 (wPred k) zStar hzStar
    let huPlan : ∀ κ i, IsFeasibleControl (params κ i) (prev.1 κ i) (uPlan κ i) :=
      fun κ i ↦ (alg1ControlPlan_spec net params prev.1 (wPred k) zStar hzStar κ i).1
    ⟨mpcStep net params prev.1 (fun κ i ↦ uPlan κ i ⟨0, hN⟩),
      mpcStep_mem_stateSet hN net params prev.1 uPlan huPlan⟩

/-- Every state along `alg2ClosedLoopTrajectory` satisfies the SoC constraints `stateSet`. -/
theorem alg2ClosedLoopTrajectory_mem_stateSet {Xi N : ℕ} (hN : 1 ≤ N) (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (wPred : ℕ → (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zetaSeq : ℕ → Fin N → ℝ) (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i))
    (jMax : ℕ) (eps : ℝ) (k : ℕ) (κ : Fin Xi) (i : Fin (net.agentCount κ)) :
    (alg2ClosedLoopTrajectory hN net params x0 wPred zetaSeq hx0 jMax eps k).1 κ i ∈
      stateSet (params κ i) :=
  (alg2ClosedLoopTrajectory hN net params x0 wPred zetaSeq hx0 jMax eps k).2 κ i

/-- Realized closed-loop MPC stage cost at step `k` (Eq. (14),
`arxiv-version.tex:585–587`). -/
@[expose] noncomputable def mpcStageCost {Xi : ℕ} (net : UpperNetwork Xi) (zetaBar_k : ℝ)
    (zBar_k : Fin Xi → ℝ) (delta_k : Matrix (Fin Xi) (Fin Xi) ℝ) : ℝ :=
  upperStageCost net zetaBar_k zBar_k delta_k

/-- Definitional identity for `Papers.arxiv_1911_04547.mpcStageCost`. -/
theorem mpcStageCost_def {Xi : ℕ} (net : UpperNetwork Xi) (zetaBar_k : ℝ)
    (zBar_k : Fin Xi → ℝ) (delta_k : Matrix (Fin Xi) (Fin Xi) ℝ) :
    mpcStageCost net zetaBar_k zBar_k delta_k = upperStageCost net zetaBar_k zBar_k delta_k := rfl

/-- For any horizon-`N` trajectory `(zetaBar, zBar, delta)` with `1 ≤ N`, the realized stage cost at
horizon index `0` is bounded above by the open-loop objective `upperCost`. -/
theorem mpcStageCost_le_upperCost {Xi N : ℕ} (hN : 1 ≤ N) (net : UpperNetwork Xi)
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    mpcStageCost net (zetaBar ⟨0, hN⟩) (fun ν ↦ zBar ν ⟨0, hN⟩) (delta ⟨0, hN⟩) ≤
      upperCost net zetaBar zBar delta := by
  rw [mpcStageCost_def, upperCost_def]
  exact Finset.single_le_sum (fun n _ ↦ upperStageCost_nonneg net (zetaBar n) (fun ν ↦ zBar ν n)
    (delta n)) (Finset.mem_univ (⟨0, hN⟩ : Fin N))

/-- Cumulative closed-loop MPC cost `\sum_{k=0}^{K-1} mpcStageCost(...)` over `K` steps
(`Table 1` caption, `arxiv-version.tex:630`). -/
@[expose] noncomputable def mpcTotalCost {Xi : ℕ} (net : UpperNetwork Xi) (K : ℕ)
    (zetaSeq : ℕ → ℝ) (zBarSeq : ℕ → Fin Xi → ℝ)
    (deltaSeq : ℕ → Matrix (Fin Xi) (Fin Xi) ℝ) : ℝ :=
  ∑ k : Fin K, mpcStageCost net (zetaSeq k) (zBarSeq k) (deltaSeq k)

/-- Definitional identity for `Papers.arxiv_1911_04547.mpcTotalCost`. -/
theorem mpcTotalCost_def {Xi : ℕ} (net : UpperNetwork Xi) (K : ℕ)
    (zetaSeq : ℕ → ℝ) (zBarSeq : ℕ → Fin Xi → ℝ)
    (deltaSeq : ℕ → Matrix (Fin Xi) (Fin Xi) ℝ) :
    mpcTotalCost net K zetaSeq zBarSeq deltaSeq =
      ∑ k : Fin K, mpcStageCost net (zetaSeq k) (zBarSeq k) (deltaSeq k) := rfl

/-- **Joint Section 5.2 intended-domain witness (`\Xi = 4`, agent counts `50, 10, 10, 10`,
`N = 6`, `K = 48`)**: simultaneously instantiates `paperUpperNetwork`, `paperBatteryMean`,
`paperInitialSoc`, an Algorithm 2 closed-loop MPC trajectory over 48 steps preserving `stateSet`,
and nonnegative cumulative closed-loop cost. -/
theorem paperCoupledMPC_joint_witness
    (wPred : ℕ → (κ : Fin 4) → Fin (paperUpperNetwork.agentCount κ) → Fin 6 → ℝ)
    (zetaSeq : ℕ → Fin 6 → ℝ) (jMax : ℕ) (eps : ℝ) :
    let params : (κ : Fin 4) → Fin (paperUpperNetwork.agentCount κ) → BatteryParams :=
      fun _ _ ↦ paperBatteryMean
    let x0 : (κ : Fin 4) → Fin (paperUpperNetwork.agentCount κ) → ℝ := fun _ _ ↦ paperInitialSoc
    let hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i) := fun _ _ ↦ paperInitialSoc_mem_stateSet
    let traj := alg2ClosedLoopTrajectory (N := 6) (by decide) paperUpperNetwork params x0 wPred
      zetaSeq hx0 jMax eps
    (∀ k κ i, (traj k).1 κ i ∈ stateSet (params κ i)) ∧
    0 ≤ mpcTotalCost paperUpperNetwork 48 (fun k ↦ zetaSeq k 0)
      (fun k κ ↦ mgAvg ((algorithm1Iter paperUpperNetwork params (traj k).1 (wPred k) (zetaSeq k)
        (traj k).2 0).1 κ) 0)
      (fun k ↦ (algorithm1Iter paperUpperNetwork params (traj k).1 (wPred k) (zetaSeq k)
        (traj k).2 0).2 0) :=
  ⟨fun k κ i ↦ alg2ClosedLoopTrajectory_mem_stateSet _ _ _ _ _ _ _ _ _ k κ i,
    Finset.sum_nonneg fun _ _ ↦ upperStageCost_nonneg paperUpperNetwork _ _ _⟩

end MPC

end Papers.arxiv_1911_04547
