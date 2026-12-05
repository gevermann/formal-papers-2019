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

public import Papers.arxiv_1911_04547.LowerModel
public import Papers.arxiv_1911_04547.UpperModel

/-!
# Bidirectional Optimization Scheme for Coupled Microgrids (`arXiv:1911.04547`)

Formalization of the fully coupled optimization problem, bidirectional demand and reference
trajectory updates, exact quadratic cost decomposition, modified lower-level problems, iterative
bidirectional optimization scheme (Algorithm 1), bounded stopping criterion, concrete 4-microgrid
benchmark instantiation, and non-monotonicity of isolated modified lower-level updates (Remark 1)
from Manuel Baumann, Sara Grundel, Philipp Sauerteig, and Karl Worthmann, *Surrogate Models in
Bidirectional Optimization of Coupled Microgrids* (`arXiv:1911.04547v1`).

## Main declarations

Inside `namespace Papers.arxiv_1911_04547`:

- **Coupled problem**: `coupledFeasibleSet`, `coupledFeasibleSet_nonempty`,
  `isCompact_coupledFeasibleSet`, `convex_coupledFeasibleSet`, `coupledAvg`,
  `coupledCost_identityExchange`, `IsFullOptimal`, `exists_isFullOptimal`.
- **Bidirectional update & decomposition**: `updatedDemand`, `demandShift`, `updatedReference`,
  `upperCost_eq_sum_lowerCost_updatedDemand`, `upperCost_eq_sum_lowerCost_updatedReference`,
  `IsModifiedLowerOptimal`, `exists_isModifiedLowerOptimal`, `mgAvg_eq_of_isModifiedLowerOptimal`.
- **Algorithm 1**: `IsAlgorithm1Init`, `IsAlgorithm1Step`, `IsAlgorithm1Trajectory`,
  `algorithm1Iter`, `exists_algorithm1Trajectory`, `algorithm1StopIndex`,
  `algorithm1StopIndex_le_jMax`, `isFeasible_of_isAlgorithm1Trajectory`,
  `algorithm1_init_le_identityExchange`, `algorithm1_upper_step_descent`.
- **Section 5.2 & Remark 1**: `paperAlgorithm1_exists`,
  `remark1_modifiedLower_not_jointly_monotone`.

## Source correspondence

`arxiv-version.tex` (`arXiv:1911.04547v1`):
- Section 2.2 decoupling identity (`lines 268–283`): `coupledCost_identityExchange`.
- Section 2.3 (Eq. (7), `lines 288–298`): `coupledFeasibleSet`, `coupledAvg`,
  `IsFullOptimal`, `exists_isFullOptimal`.
- Section 3.1 (`lines 315–352`, Eq. (8)): `updatedDemand`, `demandShift`,
  `updatedReference`, `upperCost_eq_sum_lowerCost_updatedDemand`,
  `upperCost_eq_sum_lowerCost_updatedReference`, `IsModifiedLowerOptimal`,
  `exists_isModifiedLowerOptimal`, `mgAvg_eq_of_isModifiedLowerOptimal`.
- Algorithm 1 (`lines 353–375`): `IsAlgorithm1Init`,
  `IsAlgorithm1Step`, `IsAlgorithm1Trajectory`, `algorithm1Iter`,
  `exists_algorithm1Trajectory`, `algorithm1StopIndex`, `algorithm1StopIndex_le_jMax`,
  `isFeasible_of_isAlgorithm1Trajectory`, `algorithm1_init_le_identityExchange`,
  `algorithm1_upper_step_descent`.
- Section 3.1 Remark 1 (`lines 379–397`) and Section 5.2 (`lines 593–608`):
  `paperAlgorithm1_exists`, `remark1_modifiedLower_not_jointly_monotone`.

-/

public section

namespace Papers.arxiv_1911_04547

/-! ### Coupled feasible set, average demand, and fully coupled problem Eq. (7) -/

section CoupledProblem

/-- Joint feasible power-demand set `\prod_{\kappa=1}^{\Xi} \mathbb{D}^{(\kappa)}` across all
coupled microgrids in `net` over horizon `N`. -/
@[expose] def coupledFeasibleSet {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) :
    Set ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) :=
  Set.univ.pi fun κ ↦ mgFeasibleSet (params κ) (x0 κ) (w κ)

/-- Definitional unfolding of `Papers.arxiv_1911_04547.coupledFeasibleSet`. -/
theorem coupledFeasibleSet_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) :
    coupledFeasibleSet net params x0 w =
      Set.univ.pi fun κ ↦ mgFeasibleSet (params κ) (x0 κ) (w κ) := rfl

/-- Membership characterization for `Papers.arxiv_1911_04547.coupledFeasibleSet`. -/
@[simp, grind =]
theorem mem_coupledFeasibleSet_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w z : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) :
    z ∈ coupledFeasibleSet net params x0 w ↔
      ∀ κ : Fin Xi, z κ ∈ mgFeasibleSet (params κ) (x0 κ) (w κ) := by simp [coupledFeasibleSet_def]

/-- When every subsystem in every microgrid starts at a feasible SoC, `coupledFeasibleSet` is
nonempty. -/
theorem coupledFeasibleSet_nonempty {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i)) :
    (coupledFeasibleSet net params x0 w).Nonempty :=
  Set.univ_pi_nonempty_iff.mpr fun κ ↦ mgFeasibleSet_nonempty (params κ) (x0 κ) (w κ) (hx0 κ)

/-- Compactness of `Papers.arxiv_1911_04547.coupledFeasibleSet`. -/
theorem isCompact_coupledFeasibleSet {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) :
    IsCompact (coupledFeasibleSet net params x0 w) :=
  isCompact_univ_pi fun κ ↦ isCompact_mgFeasibleSet (params κ) (x0 κ) (w κ)

/-- Convexity of `Papers.arxiv_1911_04547.coupledFeasibleSet`. -/
theorem convex_coupledFeasibleSet {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) :
    Convex ℝ (coupledFeasibleSet net params x0 w) :=
  convex_pi fun κ _ ↦ convex_mgFeasibleSet (params κ) (x0 κ) (w κ)

/-- Per-microgrid average power demand profile `\bar{z}_\kappa = \mathrm{mgAvg}(z^{(\kappa)})`
across `Xi` coupled microgrids. -/
@[expose] noncomputable def coupledAvg {Xi N : ℕ} {agentCount : Fin Xi → ℕ}
    (z : (κ : Fin Xi) → Fin (agentCount κ) → Fin N → ℝ) : Fin Xi → Fin N → ℝ := fun κ ↦ mgAvg (z κ)

/-- Definitional identity for `Papers.arxiv_1911_04547.coupledAvg`. -/
theorem coupledAvg_def {Xi N : ℕ} {agentCount : Fin Xi → ℕ}
    (z : (κ : Fin Xi) → Fin (agentCount κ) → Fin N → ℝ) :
    coupledAvg z = fun κ ↦ mgAvg (z κ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.coupledAvg` at microgrid `κ`. -/
@[simp, grind =]
lemma coupledAvg_apply {Xi N : ℕ} {agentCount : Fin Xi → ℕ}
    (z : (κ : Fin Xi) → Fin (agentCount κ) → Fin N → ℝ) (κ : Fin Xi) :
    coupledAvg z κ = mgAvg (z κ) := rfl

/-- Decoupling identity at the identity exchange policy `identityExchange Xi N`
(`arxiv-version.tex:270–276`): `upperCost` splits as a weighted sum of per-microgrid
lower-level costs `lowerCost`. -/
theorem coupledCost_identityExchange {Xi N : ℕ} (net : UpperNetwork Xi)
    (zetaBar : Fin N → ℝ) (z : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) :
    upperCost net zetaBar (coupledAvg z) (identityExchange Xi N) =
      ∑ κ : Fin Xi, (net.agentCount κ : ℝ) ^ 2 * lowerCost zetaBar (mgAvg (z κ)) := by
  rw [upperCost_identityExchange]
  exact Finset.sum_congr rfl fun κ _ ↦ by rw [coupledAvg_apply, lowerCost_apply]

/-- Global optimality predicate for the fully coupled optimization problem Eq. (7) over
joint microgrid outputs `zStar` and upper-level exchange policies `deltaStar`. -/
@[expose] def IsFullOptimal {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zStar : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaStar : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) : Prop :=
  zStar ∈ coupledFeasibleSet net params x0 w ∧ deltaStar ∈ upperFeasibleSet net N ∧
    ∀ z ∈ coupledFeasibleSet net params x0 w, ∀ delta ∈ upperFeasibleSet net N,
      upperCost net zetaBar (coupledAvg zStar) deltaStar ≤
        upperCost net zetaBar (coupledAvg z) delta

/-- Definitional identity for `Papers.arxiv_1911_04547.IsFullOptimal`. -/
theorem isFullOptimal_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zStar : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaStar : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsFullOptimal net params x0 w zetaBar zStar deltaStar =
      (zStar ∈ coupledFeasibleSet net params x0 w ∧ deltaStar ∈ upperFeasibleSet net N ∧
        ∀ z ∈ coupledFeasibleSet net params x0 w, ∀ delta ∈ upperFeasibleSet net N,
          upperCost net zetaBar (coupledAvg zStar) deltaStar ≤
            upperCost net zetaBar (coupledAvg z) delta) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsFullOptimal`. -/
@[simp, grind =]
theorem isFullOptimal_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zStar : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaStar : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsFullOptimal net params x0 w zetaBar zStar deltaStar ↔
      zStar ∈ coupledFeasibleSet net params x0 w ∧ deltaStar ∈ upperFeasibleSet net N ∧
        ∀ z ∈ coupledFeasibleSet net params x0 w, ∀ delta ∈ upperFeasibleSet net N,
          upperCost net zetaBar (coupledAvg zStar) deltaStar ≤
            upperCost net zetaBar (coupledAvg z) delta := Iff.rfl

private theorem continuous_coupledAvg {Xi N : ℕ} {agentCount : Fin Xi → ℕ} :
    Continuous (coupledAvg : ((κ : Fin Xi) → Fin (agentCount κ) → Fin N → ℝ) →
      Fin Xi → Fin N → ℝ) := by
  refine continuous_pi fun κ ↦ continuous_pi fun n ↦ ?_
  simp only [coupledAvg_apply, mgAvg_apply]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_apply n).comp ((continuous_apply i).comp (continuous_apply κ)))

private theorem continuous_upperCost_joint {Xi N : ℕ} (net : UpperNetwork Xi)
    (zetaBar : Fin N → ℝ) :
    Continuous (fun q : (Fin Xi → Fin N → ℝ) × (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) ↦
      upperCost net zetaBar q.1 q.2) := by
  have hfun : (fun q : (Fin Xi → Fin N → ℝ) × (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) ↦
        upperCost net zetaBar q.1 q.2) =
      fun q ↦ ∑ n : Fin N, ∑ κ : Fin Xi, (zetaBar n * (net.agentCount κ : ℝ) -
        ∑ ν : Fin Xi, q.2 n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * q.1 ν n) ^ 2 := by
    funext q; exact upperCost_eq_sum net zetaBar q.1 q.2
  rw [hfun]
  refine continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun κ _ ↦ ?_
  refine Continuous.pow (continuous_const.sub (continuous_finsetSum _ fun ν _ ↦ ?_)) 2
  have hdelta : Continuous (fun q : (Fin Xi → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) ↦ q.2 n ν κ) :=
    ((continuous_apply n).comp continuous_snd).matrix_elem ν κ
  have hz : Continuous (fun q : (Fin Xi → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) ↦ q.1 ν n) :=
    (continuous_apply n).comp ((continuous_apply ν).comp continuous_fst)
  exact (((hdelta.mul continuous_const).mul continuous_const).mul hz)

/-- Existence of a global optimal pair `(zStar, deltaStar)` for the fully coupled optimization
problem Eq. (7) whenever every subsystem starts at a feasible initial SoC. -/
theorem exists_isFullOptimal {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (zetaBar : Fin N → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i)) :
    ∃ zStar deltaStar, IsFullOptimal net params x0 w zetaBar zStar deltaStar := by
  have hKAvg : IsCompact ((coupledAvg '' coupledFeasibleSet net params x0 w) ×ˢ
      upperFeasibleSet net N) :=
    ((isCompact_coupledFeasibleSet net params x0 w).image continuous_coupledAvg).prod
      (isCompact_upperFeasibleSet net N)
  have hneAvg : ((coupledAvg '' coupledFeasibleSet net params x0 w) ×ˢ
      upperFeasibleSet net N).Nonempty :=
    ((coupledFeasibleSet_nonempty net params x0 w hx0).image coupledAvg).prod
      (nonempty_upperFeasibleSet net N)
  obtain ⟨p, hp, hmin⟩ :=
    hKAvg.exists_isMinOn hneAvg (continuous_upperCost_joint net zetaBar).continuousOn
  rcases p with ⟨zBarStar, deltaStar⟩; rcases hp with ⟨⟨zStar, hzStar, hzBar⟩, hdStar⟩
  refine ⟨zStar, deltaStar, hzStar, hdStar, fun z hz delta hd ↦ ?_⟩
  have hle : upperCost net zetaBar zBarStar deltaStar ≤
      upperCost net zetaBar (coupledAvg z) delta :=
    hmin (a := (coupledAvg z, delta)) ⟨⟨z, hz, rfl⟩, hd⟩
  dsimp only at hzBar; rwa [hzBar]

end CoupledProblem

/-! ### Bidirectional demand update, exact cost decomposition, and modified lower problem -/

section BidirectionalUpdate

/-- Updated average power demand `\bar{z}_\kappa^+(n)` after applying upper-level energy
exchange `delta` (`arxiv-version.tex:322`). -/
@[expose] noncomputable def updatedDemand {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (n : Fin N) : ℝ :=
  (net.agentCount κ : ℝ)⁻¹ *
    ∑ ν : Fin Xi, delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * zBar ν n

/-- Curried definitional identity for `Papers.arxiv_1911_04547.updatedDemand`. -/
theorem updatedDemand_def {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) :
    updatedDemand net zBar delta κ = fun n ↦
      (net.agentCount κ : ℝ)⁻¹ *
        ∑ ν : Fin Xi, delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * zBar ν n := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.updatedDemand`. -/
@[simp, grind =]
lemma updatedDemand_apply {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (n : Fin N) :
    updatedDemand net zBar delta κ n =
      (net.agentCount κ : ℝ)⁻¹ *
        ∑ ν : Fin Xi, delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * zBar ν n := rfl

/-- At the identity exchange policy `identityExchange Xi N`, `updatedDemand` reduces to `zBar`. -/
theorem updatedDemand_identityExchange {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (κ : Fin Xi) (n : Fin N) :
    updatedDemand net zBar (identityExchange Xi N) κ n = zBar κ n := by
  have hne : (net.agentCount κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (net.agentCount_pos κ).ne'
  rw [updatedDemand_apply]
  have hsum : (∑ ν : Fin Xi, identityExchange Xi N n ν κ * net.eta ν κ *
      (net.agentCount ν : ℝ) * zBar ν n) = (net.agentCount κ : ℝ) * zBar κ n := by
    simp [identityExchange_apply, Matrix.one_apply]
  rw [hsum, inv_mul_cancel_left₀ hne]

/-- Bidirectional demand shift `\Delta \bar{z}_\kappa(n) = \bar{z}_\kappa(n) - \bar{z}_\kappa^+(n)`
(`arxiv-version.tex:325`). -/
@[expose] noncomputable def demandShift {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (n : Fin N) : ℝ :=
  zBar κ n - updatedDemand net zBar delta κ n

/-- Curried definitional identity for `Papers.arxiv_1911_04547.demandShift`. -/
theorem demandShift_def {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) :
    demandShift net zBar delta κ = fun n ↦ zBar κ n - updatedDemand net zBar delta κ n := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.demandShift`. -/
@[simp, grind =]
lemma demandShift_apply {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (n : Fin N) :
    demandShift net zBar delta κ n = zBar κ n - updatedDemand net zBar delta κ n := rfl

/-- At `identityExchange Xi N`, the bidirectional demand shift vanishes identically. -/
theorem demandShift_identityExchange {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zBar : Fin Xi → Fin N → ℝ) (κ : Fin Xi) (n : Fin N) :
    demandShift net zBar (identityExchange Xi N) κ n = 0 := by
  rw [demandShift_apply, updatedDemand_identityExchange, sub_self]

/-- Updated per-microgrid reference trajectory
`\bar{\zeta}_\kappa^+(n) = \bar{\zeta}(n) + \Delta \bar{z}_\kappa(n)`
(`arxiv-version.tex:347`). -/
@[expose] noncomputable def updatedReference {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) (κ : Fin Xi) (n : Fin N) : ℝ :=
  zetaBar n + demandShift net zBar delta κ n

/-- Curried definitional identity for `Papers.arxiv_1911_04547.updatedReference`. -/
theorem updatedReference_def {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) (κ : Fin Xi) :
    updatedReference net zetaBar zBar delta κ =
      fun n ↦ zetaBar n + demandShift net zBar delta κ n := rfl

/-- Pointwise evaluation of `Papers.arxiv_1911_04547.updatedReference`. -/
@[simp, grind =]
lemma updatedReference_apply {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) (κ : Fin Xi) (n : Fin N) :
    updatedReference net zetaBar zBar delta κ n =
      zetaBar n + demandShift net zBar delta κ n := rfl

/-- At `identityExchange Xi N`, `updatedReference` equals the original reference `zetaBar`. -/
theorem updatedReference_identityExchange {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ) (κ : Fin Xi) :
    updatedReference net zetaBar zBar (identityExchange Xi N) κ = zetaBar := by
  ext n; rw [updatedReference_apply, demandShift_identityExchange, add_zero]

/-- Exact equivalence between tracking `updatedReference` with `zBar κ` and tracking `zetaBar`
with `updatedDemand` (`arxiv-version.tex:335`). -/
theorem lowerCost_updatedReference_eq {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) (κ : Fin Xi) :
    lowerCost (updatedReference net zetaBar zBar delta κ) (zBar κ) =
      lowerCost zetaBar (updatedDemand net zBar delta κ) := by
  simp only [lowerCost_apply, updatedReference_apply, demandShift_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- First exact cost decomposition (`arxiv-version.tex:327–335`): `upperCost` equals the
`(agentCount κ)^2`-weighted sum of `lowerCost zetaBar (updatedDemand net zBar delta κ)`. -/
theorem upperCost_eq_sum_lowerCost_updatedDemand {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    upperCost net zetaBar zBar delta =
      ∑ κ : Fin Xi, (net.agentCount κ : ℝ) ^ 2 *
        lowerCost zetaBar (updatedDemand net zBar delta κ) := by
  rw [upperCost_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hne : (net.agentCount κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (net.agentCount_pos κ).ne'
  rw [lowerCost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hupd : ∑ ν : Fin Xi, delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * zBar ν n =
      (net.agentCount κ : ℝ) * updatedDemand net zBar delta κ n := by
    rw [updatedDemand_apply, mul_inv_cancel_left₀ hne]
  rw [hupd]; ring

/-- Second exact cost decomposition (`arxiv-version.tex:335–336`): `upperCost` equals the
`(agentCount κ)^2`-weighted sum of `lowerCost (updatedReference net zetaBar zBar delta κ) (zBar κ)`.
-/
theorem upperCost_eq_sum_lowerCost_updatedReference {Xi : ℕ} (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    upperCost net zetaBar zBar delta =
      ∑ κ : Fin Xi, (net.agentCount κ : ℝ) ^ 2 *
        lowerCost (updatedReference net zetaBar zBar delta κ) (zBar κ) := by
  rw [upperCost_eq_sum_lowerCost_updatedDemand]
  exact Finset.sum_congr rfl fun κ _ ↦ by rw [lowerCost_updatedReference_eq]

/-- Modified lower-level optimization problem Eq. (8) for microgrid `κ` with
reference trajectory updated from `(zBarPrev, deltaPrev)`. -/
@[expose] def IsModifiedLowerOptimal {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (z_κ : Fin (net.agentCount κ) → Fin N → ℝ) : Prop :=
  IsLowerOptimal (params κ) (x0 κ) (w κ)
    (updatedReference net zetaBar zBarPrev deltaPrev κ) z_κ

/-- Definitional identity for `Papers.arxiv_1911_04547.IsModifiedLowerOptimal`. -/
theorem isModifiedLowerOptimal_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (z_κ : Fin (net.agentCount κ) → Fin N → ℝ) :
    IsModifiedLowerOptimal net params x0 w zetaBar zBarPrev deltaPrev κ z_κ =
      IsLowerOptimal (params κ) (x0 κ) (w κ)
        (updatedReference net zetaBar zBarPrev deltaPrev κ) z_κ := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsModifiedLowerOptimal`. -/
@[simp, grind =]
theorem isModifiedLowerOptimal_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (z_κ : Fin (net.agentCount κ) → Fin N → ℝ) :
    IsModifiedLowerOptimal net params x0 w zetaBar zBarPrev deltaPrev κ z_κ ↔
      IsLowerOptimal (params κ) (x0 κ) (w κ)
        (updatedReference net zetaBar zBarPrev deltaPrev κ) z_κ := Iff.rfl

/-- At `identityExchange Xi N`, Eq. (8) reduces to Eq. (6). -/
theorem isModifiedLowerOptimal_identityExchange_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (κ : Fin Xi) (z_κ : Fin (net.agentCount κ) → Fin N → ℝ) :
    IsModifiedLowerOptimal net params x0 w zetaBar zBarPrev (identityExchange Xi N) κ z_κ ↔
      IsLowerOptimal (params κ) (x0 κ) (w κ) zetaBar z_κ := by
  rw [isModifiedLowerOptimal_iff, updatedReference_identityExchange]

/-- Existence of a solution to the modified lower-level problem Eq. (8) for
microgrid `κ` whenever every agent in microgrid `κ` starts in `stateSet`. -/
theorem exists_isModifiedLowerOptimal {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zBarPrev : Fin Xi → Fin N → ℝ) (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (κ : Fin Xi) (hx0 : ∀ i, x0 κ i ∈ stateSet (params κ i)) :
    ∃ z_κ, IsModifiedLowerOptimal net params x0 w zetaBar zBarPrev deltaPrev κ z_κ :=
  exists_isLowerOptimal (params κ) (x0 κ) (w κ)
    (updatedReference net zetaBar zBarPrev deltaPrev κ) hx0

/-- Uniqueness of the optimal microgrid average output `mgAvg z_κ` in
Eq. (8). -/
theorem mgAvg_eq_of_isModifiedLowerOptimal {Xi N : ℕ} {net : UpperNetwork Xi}
    {params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams}
    {x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ}
    {w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ} {zetaBar : Fin N → ℝ}
    {zBarPrev : Fin Xi → Fin N → ℝ} {deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ}
    {κ : Fin Xi} {z₁ z₂ : Fin (net.agentCount κ) → Fin N → ℝ}
    (hz₁ : IsModifiedLowerOptimal net params x0 w zetaBar zBarPrev deltaPrev κ z₁)
    (hz₂ : IsModifiedLowerOptimal net params x0 w zetaBar zBarPrev deltaPrev κ z₂) :
    mgAvg z₁ = mgAvg z₂ :=
  mgAvg_eq_of_isLowerOptimal hz₁ hz₂

end BidirectionalUpdate

/-! ### Algorithm 1: Iterative bidirectional optimization scheme -/

section Algorithm1

/-- Initialization condition (step `j = 0`) of Algorithm 1 (lines
358–361): each microgrid solves Eq. (6) against `zetaBar`, and `delta0` solves
Eq. (2) for `coupledAvg z0`. -/
@[expose] def IsAlgorithm1Init {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (z0 : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (delta0 : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) : Prop :=
  (∀ κ : Fin Xi, IsLowerOptimal (params κ) (x0 κ) (w κ) zetaBar (z0 κ)) ∧
    IsUpperOptimal net zetaBar (coupledAvg z0) delta0

/-- Definitional identity for `Papers.arxiv_1911_04547.IsAlgorithm1Init`. -/
theorem isAlgorithm1Init_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (z0 : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (delta0 : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsAlgorithm1Init net params x0 w zetaBar z0 delta0 =
      ((∀ κ : Fin Xi, IsLowerOptimal (params κ) (x0 κ) (w κ) zetaBar (z0 κ)) ∧
        IsUpperOptimal net zetaBar (coupledAvg z0) delta0) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsAlgorithm1Init`. -/
@[simp, grind =]
theorem isAlgorithm1Init_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (z0 : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (delta0 : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsAlgorithm1Init net params x0 w zetaBar z0 delta0 ↔
      (∀ κ : Fin Xi, IsLowerOptimal (params κ) (x0 κ) (w κ) zetaBar (z0 κ)) ∧
        IsUpperOptimal net zetaBar (coupledAvg z0) delta0 := Iff.rfl

/-- One bidirectional iteration step `j ↦ j + 1` of Algorithm 1 (lines
365–371): each microgrid solves Eq. (8) using `(coupledAvg zPrev, deltaPrev)`,
and `deltaNext` solves Eq. (2) for `coupledAvg zNext`. -/
@[expose] def IsAlgorithm1Step {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zPrev : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (zNext : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaNext : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) : Prop :=
  (∀ κ : Fin Xi,
    IsModifiedLowerOptimal net params x0 w zetaBar (coupledAvg zPrev) deltaPrev κ (zNext κ)) ∧
    IsUpperOptimal net zetaBar (coupledAvg zNext) deltaNext

/-- Definitional identity for `Papers.arxiv_1911_04547.IsAlgorithm1Step`. -/
theorem isAlgorithm1Step_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zPrev : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (zNext : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaNext : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsAlgorithm1Step net params x0 w zetaBar zPrev deltaPrev zNext deltaNext =
      ((∀ κ : Fin Xi, IsModifiedLowerOptimal net params x0 w zetaBar
          (coupledAvg zPrev) deltaPrev κ (zNext κ)) ∧
        IsUpperOptimal net zetaBar (coupledAvg zNext) deltaNext) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsAlgorithm1Step`. -/
@[simp, grind =]
theorem isAlgorithm1Step_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (zPrev : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaPrev : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
    (zNext : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ)
    (deltaNext : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsAlgorithm1Step net params x0 w zetaBar zPrev deltaPrev zNext deltaNext ↔
      (∀ κ : Fin Xi, IsModifiedLowerOptimal net params x0 w zetaBar
          (coupledAvg zPrev) deltaPrev κ (zNext κ)) ∧
        IsUpperOptimal net zetaBar (coupledAvg zNext) deltaNext := Iff.rfl

/-- Infinite trajectory predicate for Algorithm 1: `seq 0` satisfies
`IsAlgorithm1Init` and every transition `seq j ↦ seq (j + 1)` satisfies `IsAlgorithm1Step`. -/
@[expose] def IsAlgorithm1Trajectory {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) : Prop :=
  IsAlgorithm1Init net params x0 w zetaBar (seq 0).1 (seq 0).2 ∧
    ∀ j : ℕ, IsAlgorithm1Step net params x0 w zetaBar
      (seq j).1 (seq j).2 (seq (j + 1)).1 (seq (j + 1)).2

/-- Definitional identity for `Papers.arxiv_1911_04547.IsAlgorithm1Trajectory`. -/
theorem isAlgorithm1Trajectory_def {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) :
    IsAlgorithm1Trajectory net params x0 w zetaBar seq =
      (IsAlgorithm1Init net params x0 w zetaBar (seq 0).1 (seq 0).2 ∧
        ∀ j : ℕ, IsAlgorithm1Step net params x0 w zetaBar
          (seq j).1 (seq j).2 (seq (j + 1)).1 (seq (j + 1)).2) := rfl

/-- Characterization of `Papers.arxiv_1911_04547.IsAlgorithm1Trajectory`. -/
@[simp, grind =]
theorem isAlgorithm1Trajectory_iff {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) :
    IsAlgorithm1Trajectory net params x0 w zetaBar seq ↔
      IsAlgorithm1Init net params x0 w zetaBar (seq 0).1 (seq 0).2 ∧
        ∀ j : ℕ, IsAlgorithm1Step net params x0 w zetaBar
          (seq j).1 (seq j).2 (seq (j + 1)).1 (seq (j + 1)).2 := Iff.rfl

/-- Canonical recursively constructed iterate sequence for Algorithm 1 starting from feasible
initial states of charge `hx0`. -/
@[expose] noncomputable def algorithm1Iter {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i)) :
    ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)
  | 0 =>
    let z0 : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ := fun κ ↦
      Classical.choose (exists_isLowerOptimal (params κ) (x0 κ) (w κ) zetaBar (hx0 κ))
    let delta0 : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ :=
      Classical.choose (exists_isUpperOptimal net zetaBar (coupledAvg z0))
    (z0, delta0)
  | j + 1 =>
    let prev := algorithm1Iter net params x0 w zetaBar hx0 j
    let zNext : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ := fun κ ↦
      Classical.choose (exists_isModifiedLowerOptimal net params x0 w zetaBar
        (coupledAvg prev.1) prev.2 κ (hx0 κ))
    let deltaNext : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ :=
      Classical.choose (exists_isUpperOptimal net zetaBar (coupledAvg zNext))
    (zNext, deltaNext)

/-- Evaluation of `algorithm1Iter` at step `0`. -/
theorem algorithm1Iter_zero {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i)) :
    algorithm1Iter net params x0 w zetaBar hx0 0 =
      let z0 : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ := fun κ ↦
        Classical.choose (exists_isLowerOptimal (params κ) (x0 κ) (w κ) zetaBar (hx0 κ))
      (z0, Classical.choose (exists_isUpperOptimal net zetaBar (coupledAvg z0))) := rfl

/-- Evaluation of `algorithm1Iter` at successor step `j + 1`. -/
theorem algorithm1Iter_succ {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i)) (j : ℕ) :
    algorithm1Iter net params x0 w zetaBar hx0 (j + 1) =
      let prev := algorithm1Iter net params x0 w zetaBar hx0 j
      let zNext : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ := fun κ ↦
        Classical.choose (exists_isModifiedLowerOptimal net params x0 w zetaBar
          (coupledAvg prev.1) prev.2 κ (hx0 κ))
      (zNext, Classical.choose (exists_isUpperOptimal net zetaBar (coupledAvg zNext))) := rfl

/-- The canonical recursive sequence `algorithm1Iter` satisfies `IsAlgorithm1Trajectory`. -/
theorem algorithm1Iter_isAlgorithm1Trajectory {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i)) :
    IsAlgorithm1Trajectory net params x0 w zetaBar
      (algorithm1Iter net params x0 w zetaBar hx0) := by
  refine ⟨⟨fun κ ↦ Classical.choose_spec
      (exists_isLowerOptimal (params κ) (x0 κ) (w κ) zetaBar (hx0 κ)),
    Classical.choose_spec (exists_isUpperOptimal net zetaBar _)⟩, fun j ↦ ?_⟩
  exact ⟨fun κ ↦ Classical.choose_spec (exists_isModifiedLowerOptimal net params x0 w zetaBar
      (coupledAvg (algorithm1Iter net params x0 w zetaBar hx0 j).1)
      (algorithm1Iter net params x0 w zetaBar hx0 j).2 κ (hx0 κ)),
    Classical.choose_spec (exists_isUpperOptimal net zetaBar _)⟩

/-- Existence of an Algorithm 1 trajectory whenever all subsystems start in `stateSet`. -/
theorem exists_algorithm1Trajectory {Xi N : ℕ} (net : UpperNetwork Xi)
    (params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams)
    (x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ)
    (w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) (zetaBar : Fin N → ℝ)
    (hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i)) :
    ∃ seq, IsAlgorithm1Trajectory net params x0 w zetaBar seq :=
  ⟨algorithm1Iter net params x0 w zetaBar hx0,
    algorithm1Iter_isAlgorithm1Trajectory net params x0 w zetaBar hx0⟩

/-- Bounded stopping index for Algorithm 1 (line 363): the first index
`1 ≤ j ≤ jMax` where the cost improvement `J(z^{j-1}, δ^{j-1}) - J(z^j, δ^j) ≤ eps`, or `jMax`
if no earlier index satisfies the tolerance check (and `0` when `jMax = 0`). -/
@[expose]
noncomputable def algorithm1StopIndex {Xi N : ℕ} (net : UpperNetwork Xi) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) (jMax : ℕ) (eps : ℝ) : ℕ :=
  sInf {j : ℕ | (1 ≤ j ∧
    upperCost net zetaBar (coupledAvg (seq (j - 1)).1) (seq (j - 1)).2 -
      upperCost net zetaBar (coupledAvg (seq j).1) (seq j).2 ≤ eps) ∨ j = jMax}

/-- Definitional identity for `Papers.arxiv_1911_04547.algorithm1StopIndex`. -/
theorem algorithm1StopIndex_def {Xi N : ℕ} (net : UpperNetwork Xi) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) (jMax : ℕ) (eps : ℝ) :
    algorithm1StopIndex net zetaBar seq jMax eps =
      sInf {j : ℕ | (1 ≤ j ∧
        upperCost net zetaBar (coupledAvg (seq (j - 1)).1) (seq (j - 1)).2 -
          upperCost net zetaBar (coupledAvg (seq j).1) (seq j).2 ≤ eps) ∨ j = jMax} := rfl

/-- The stopping index of Algorithm 1 never exceeds the iteration cap `jMax`. -/
theorem algorithm1StopIndex_le_jMax {Xi N : ℕ} (net : UpperNetwork Xi) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) (jMax : ℕ) (eps : ℝ) :
    algorithm1StopIndex net zetaBar seq jMax eps ≤ jMax :=
  Nat.sInf_le (Or.inr rfl)

/-- When `jMax = 0`, `algorithm1StopIndex` equals `0`. -/
@[simp]
theorem algorithm1StopIndex_zero {Xi N : ℕ} (net : UpperNetwork Xi) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) (eps : ℝ) :
    algorithm1StopIndex net zetaBar seq 0 eps = 0 :=
  Nat.eq_zero_of_le_zero (algorithm1StopIndex_le_jMax net zetaBar seq 0 eps)

/-- When `1 ≤ jMax`, the stopping index satisfies `1 ≤ algorithm1StopIndex`. -/
theorem one_le_algorithm1StopIndex {Xi N : ℕ} (net : UpperNetwork Xi) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) {jMax : ℕ} (hjMax : 1 ≤ jMax) (eps : ℝ) :
    1 ≤ algorithm1StopIndex net zetaBar seq jMax eps := by
  have hmem := Nat.sInf_mem (⟨jMax, Or.inr rfl⟩ : {j : ℕ | (1 ≤ j ∧
    upperCost net zetaBar (coupledAvg (seq (j - 1)).1) (seq (j - 1)).2 -
      upperCost net zetaBar (coupledAvg (seq j).1) (seq j).2 ≤ eps) ∨ j = jMax}.Nonempty)
  rcases hmem with ⟨h1, _⟩ | heq
  · exact h1
  · calc
      1 ≤ jMax := hjMax
      _ = algorithm1StopIndex net zetaBar seq jMax eps := heq.symm

/-- Exact characterization of `algorithm1StopIndex net zetaBar seq jMax eps = k` when `1 ≤ jMax`:
`1 ≤ k ≤ jMax`, every earlier index `1 ≤ j < k` exceeds the improvement threshold `eps`, and if
`k < jMax` then the improvement at `k` is at most `eps`. -/
theorem algorithm1StopIndex_eq_iff {Xi N : ℕ} (net : UpperNetwork Xi) (zetaBar : Fin N → ℝ)
    (seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)) {jMax : ℕ} (hjMax : 1 ≤ jMax) (eps : ℝ) (k : ℕ) :
    algorithm1StopIndex net zetaBar seq jMax eps = k ↔
      (1 ≤ k ∧ k ≤ jMax) ∧
      (∀ j, 1 ≤ j → j < k →
        eps < upperCost net zetaBar (coupledAvg (seq (j - 1)).1) (seq (j - 1)).2 -
          upperCost net zetaBar (coupledAvg (seq j).1) (seq j).2) ∧
      (k < jMax →
        upperCost net zetaBar (coupledAvg (seq (k - 1)).1) (seq (k - 1)).2 -
          upperCost net zetaBar (coupledAvg (seq k).1) (seq k).2 ≤ eps) := by
  let S : Set ℕ := {j : ℕ | (1 ≤ j ∧
    upperCost net zetaBar (coupledAvg (seq (j - 1)).1) (seq (j - 1)).2 -
      upperCost net zetaBar (coupledAvg (seq j).1) (seq j).2 ≤ eps) ∨ j = jMax}
  have hne : S.Nonempty := ⟨jMax, Or.inr rfl⟩
  constructor
  · rintro rfl
    refine ⟨⟨one_le_algorithm1StopIndex net zetaBar seq hjMax eps,
      algorithm1StopIndex_le_jMax net zetaBar seq jMax eps⟩, fun j hj1 hjlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hle
      exact hle (lt_of_not_ge fun h ↦ not_le_of_gt hjlt (Nat.sInf_le (Or.inl ⟨hj1, h⟩)))
    · rcases Nat.sInf_mem hne with ⟨_, hle⟩ | heq
      · exact hle
      · exact False.elim (hlt.ne heq)
  · rintro ⟨⟨hk1, hkMax⟩, hgt, hstop⟩
    have hkS : k ∈ S := by
      rcases eq_or_lt_of_le hkMax with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hk1, hstop hlt⟩
    refine le_antisymm (Nat.sInf_le hkS) ?_
    by_contra hlt
    have hsLt : sInf S < k := lt_of_not_ge hlt
    rcases Nat.sInf_mem hne with ⟨hs1, hsle⟩ | heq
    · exact not_le_of_gt (hgt (sInf S) hs1 hsLt) hsle
    · exact (lt_of_lt_of_le hsLt hkMax).ne heq

/-- Every iterate `(seq j).1, (seq j).2` along an Algorithm 1 trajectory is feasible for
Eq. (7). -/
theorem isFeasible_of_isAlgorithm1Trajectory {Xi N : ℕ} {net : UpperNetwork Xi}
    {params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams}
    {x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ}
    {w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ} {zetaBar : Fin N → ℝ}
    {seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)}
    (hseq : IsAlgorithm1Trajectory net params x0 w zetaBar seq) (j : ℕ) :
    (seq j).1 ∈ coupledFeasibleSet net params x0 w ∧ (seq j).2 ∈ upperFeasibleSet net N := by
  cases j with
  | zero =>
    exact ⟨(mem_coupledFeasibleSet_iff _ _ _ _ _).mpr fun κ ↦ (hseq.1.1 κ).1, hseq.1.2.1⟩
  | succ k =>
    exact ⟨(mem_coupledFeasibleSet_iff _ _ _ _ _).mpr fun κ ↦ ((hseq.2 k).1 κ).1, (hseq.2 k).2.1⟩

/-- At initialization `j = 0`, solving the upper-level problem gives an objective value no larger
than the decoupled identity exchange cost `J(z^0, I_Ξ)`. -/
theorem algorithm1_init_le_identityExchange {Xi N : ℕ} {net : UpperNetwork Xi}
    {params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams}
    {x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ}
    {w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ} {zetaBar : Fin N → ℝ}
    {z0 : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ}
    {delta0 : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ}
    (hInit : IsAlgorithm1Init net params x0 w zetaBar z0 delta0) :
    upperCost net zetaBar (coupledAvg z0) delta0 ≤
      upperCost net zetaBar (coupledAvg z0) (identityExchange Xi N) :=
  hInit.2.2 (identityExchange_mem_upperFeasibleSet net N)

/-- Combined initialization bound: `J(z^0, δ^0)` is at most the decoupled lower-level optimum
against any feasible joint profile `z ∈ coupledFeasibleSet`. -/
theorem algorithm1_init_le_decoupled {Xi N : ℕ} {net : UpperNetwork Xi}
    {params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams}
    {x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ}
    {w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ} {zetaBar : Fin N → ℝ}
    {z0 : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ}
    {delta0 : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ}
    (hInit : IsAlgorithm1Init net params x0 w zetaBar z0 delta0)
    {z : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ}
    (hz : z ∈ coupledFeasibleSet net params x0 w) :
    upperCost net zetaBar (coupledAvg z0) delta0 ≤
      upperCost net zetaBar (coupledAvg z) (identityExchange Xi N) := by
  refine (algorithm1_init_le_identityExchange hInit).trans ?_
  rw [coupledCost_identityExchange, coupledCost_identityExchange]
  refine Finset.sum_le_sum fun κ _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (hInit.1 κ).2 ((mem_coupledFeasibleSet_iff _ _ _ _ _).mp hz κ)

/-- Upper-level descent within every iteration `j` of Algorithm 1: updating the exchange policy
from `δ^j` to `δ^{j+1}` for fixed `z^{j+1}` never increases `upperCost`. -/
theorem algorithm1_upper_step_descent {Xi N : ℕ} {net : UpperNetwork Xi}
    {params : (κ : Fin Xi) → Fin (net.agentCount κ) → BatteryParams}
    {x0 : (κ : Fin Xi) → Fin (net.agentCount κ) → ℝ}
    {w : (κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ} {zetaBar : Fin N → ℝ}
    {seq : ℕ → ((κ : Fin Xi) → Fin (net.agentCount κ) → Fin N → ℝ) ×
      (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ)}
    (hseq : IsAlgorithm1Trajectory net params x0 w zetaBar seq) (j : ℕ) :
    upperCost net zetaBar (coupledAvg (seq (j + 1)).1) (seq (j + 1)).2 ≤
      upperCost net zetaBar (coupledAvg (seq (j + 1)).1) (seq j).2 :=
  (hseq.2 j).2.2 (isFeasible_of_isAlgorithm1Trajectory hseq j).2

end Algorithm1

/-! ### Section 5.2 instantiation and Remark 1 non-monotonicity counterexample -/

section Section52AndRemark1

/-- Instantiation of Algorithm 1 trajectory existence and fully coupled optimal existence on the
Section 5.2 benchmark `paperUpperNetwork` (`Xi = 4`, `N = 6`) with `paperBatteryMean` and
`paperInitialSoc`. -/
theorem paperAlgorithm1_exists
    (w : (κ : Fin 4) → Fin (paperUpperNetwork.agentCount κ) → Fin 6 → ℝ)
    (zetaBar : Fin 6 → ℝ) :
    (∃ seq, IsAlgorithm1Trajectory paperUpperNetwork (fun _ _ ↦ paperBatteryMean)
      (fun _ _ ↦ paperInitialSoc) w zetaBar seq) ∧
    (∃ zStar deltaStar, IsFullOptimal paperUpperNetwork (fun _ _ ↦ paperBatteryMean)
      (fun _ _ ↦ paperInitialSoc) w zetaBar zStar deltaStar) :=
  ⟨exists_algorithm1Trajectory paperUpperNetwork (fun _ _ ↦ paperBatteryMean)
      (fun _ _ ↦ paperInitialSoc) w zetaBar (fun _ _ ↦ paperInitialSoc_mem_stateSet),
    exists_isFullOptimal paperUpperNetwork (fun _ _ ↦ paperBatteryMean)
      (fun _ _ ↦ paperInitialSoc) w zetaBar (fun _ _ ↦ paperInitialSoc_mem_stateSet)⟩

/-- Remark 1 counterexample (`Xi = 2`, `N = 2`): at a fixed feasible exchange policy `delta`, a
valid Eq. (8) lower-level update `zPrev ↦ zNext` can strictly increase
`upperCost net zetaBar (coupledAvg z) delta` (`1 < 32 / 25`), showing that joint monotonicity of
Algorithm 1 does not hold automatically from the lower-level step alone. -/
theorem remark1_modifiedLower_not_jointly_monotone :
    ∃ (net : UpperNetwork 2)
      (params : (κ : Fin 2) → Fin (net.agentCount κ) → BatteryParams)
      (x0 : (κ : Fin 2) → Fin (net.agentCount κ) → ℝ)
      (w : (κ : Fin 2) → Fin (net.agentCount κ) → Fin 2 → ℝ)
      (zetaBar : Fin 2 → ℝ)
      (zPrev zNext : (κ : Fin 2) → Fin (net.agentCount κ) → Fin 2 → ℝ)
      (delta : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ κ i, x0 κ i ∈ stateSet (params κ i)) ∧
      zPrev ∈ coupledFeasibleSet net params x0 w ∧
      delta ∈ upperFeasibleSet net 2 ∧
      (∀ κ, IsModifiedLowerOptimal net params x0 w zetaBar
        (coupledAvg zPrev) delta κ (zNext κ)) ∧
      upperCost net zetaBar (coupledAvg zPrev) delta <
        upperCost net zetaBar (coupledAvg zNext) delta := by
  let net : UpperNetwork 2 := {
    agentCount := fun _ ↦ 1
    agentCount_pos := fun _ ↦ Nat.one_pos
    hasLine := fun _ _ ↦ True
    hasLine_self := fun _ ↦ trivial
    eta := Matrix.of fun _ _ ↦ 1
    eta_mem_Icc := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
    eta_symm := by ext ν κ; rfl
    eta_diag := fun _ ↦ rfl
  }
  let bp : BatteryParams := ⟨1, 1, 1, 1, 2, -2, 2, by norm_num, ⟨by norm_num, le_rfl⟩,
    ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, by norm_num, by norm_num, by norm_num⟩
  let params : (κ : Fin 2) → Fin (net.agentCount κ) → BatteryParams := fun _ _ ↦ bp
  let x0 : (κ : Fin 2) → Fin (net.agentCount κ) → ℝ := fun _ _ ↦ 1
  let w0 : Fin 2 → ℝ := ![5, 0]
  let w1 : Fin 2 → ℝ := ![-4, 0]
  let w : (κ : Fin 2) → Fin (net.agentCount κ) → Fin 2 → ℝ := fun κ _ ↦ if κ = 0 then w0 else w1
  let zetaBar : Fin 2 → ℝ := ![0, 0]
  let zPrev : (κ : Fin 2) → Fin (net.agentCount κ) → Fin 2 → ℝ := w
  let zNext0 : Fin 2 → ℝ := ![4, 0]
  let zNext : (κ : Fin 2) → Fin (net.agentCount κ) → Fin 2 → ℝ :=
    fun κ _ ↦ if κ = 0 then zNext0 else w1
  let dMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun ν κ ↦ if ν = 0 then (if κ = 0 then 1 / 5 else 4 / 5) else if κ = 0 then 0 else 1
  let delta : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ dMat
  have hx0 : ∀ κ i, x0 κ i ∈ stateSet (params κ i) := fun _ _ ↦ by
    rw [mem_stateSet_iff]; exact ⟨by norm_num, by norm_num⟩
  have hzPrev : zPrev ∈ coupledFeasibleSet net params x0 w := by
    rw [mem_coupledFeasibleSet_iff]
    refine fun κ ↦ (mem_mgFeasibleSet_iff _ _ _ _).mpr fun i ↦
      (mem_feasibleOutputSet_iff _ _ _ _).mpr ⟨0, zero_mem_feasibleControlSet 2 bp (hx0 κ i), ?_⟩
    ext n; simp [controlOutputMap_apply, outputAt_apply, zPrev]
  have hdelta : delta ∈ upperFeasibleSet net 2 := by
    rw [mem_upperFeasibleSet_iff]
    refine ⟨fun _ ν κ ↦ ?_, fun _ ν κ ↦ ?_, fun _ ν κ hno ↦ ?_, fun _ ν ↦ ?_, fun _ ν κ hne ↦ ?_⟩
    · fin_cases ν <;> fin_cases κ <;> simp [delta, dMat]; norm_num
    · fin_cases ν <;> fin_cases κ <;> simp [delta, dMat] <;> norm_num
    · exact False.elim (hno trivial)
    · fin_cases ν <;> simp [delta, dMat, Fin.sum_univ_two]; norm_num
    · fin_cases ν <;> fin_cases κ <;> simp [delta, dMat] at hne ⊢
  have hu0 : IsFeasibleControl bp (1 : ℝ) ![((0 : ℝ), (-1 : ℝ)), (0, 0)] := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · fin_cases n
      · rw [mem_controlSet_iff]; dsimp [bp]; norm_num
      · exact zero_mem_controlSet bp
    · fin_cases n
      · rw [socTrajectory_zero, mem_stateSet_iff]; dsimp [bp]; norm_num
      · rw [socTrajectory_succ, socTrajectory_zero, socTransition_apply,
          extendControl_of_lt _ (by decide), mem_stateSet_iff]; dsimp [bp]; norm_num
      · rw [socTrajectory_succ, socTrajectory_succ, socTrajectory_zero, socTransition_apply,
          socTransition_apply, extendControl_of_lt _ (by decide),
          extendControl_of_lt _ (by decide), mem_stateSet_iff]; dsimp [bp]; norm_num
  have href0 : updatedReference net zetaBar (coupledAvg zPrev) delta 0 = zNext0 := by
    ext n; fin_cases n <;>
      simp [updatedReference_apply, demandShift_apply, updatedDemand_apply, coupledAvg_apply,
        mgAvg_apply, net, zetaBar, zPrev, w, w0, w1, delta, dMat, zNext0]; norm_num
  have href1 : updatedReference net zetaBar (coupledAvg zPrev) delta 1 = w1 := by
    ext n; fin_cases n <;>
      simp [updatedReference_apply, demandShift_apply, updatedDemand_apply, coupledAvg_apply,
        mgAvg_apply, Fin.sum_univ_two, net, zetaBar, zPrev, w, w0, w1, delta, dMat]
  have hmod : ∀ κ, IsModifiedLowerOptimal net params x0 w zetaBar
      (coupledAvg zPrev) delta κ (zNext κ) := by
    intro κ
    rw [isModifiedLowerOptimal_iff, isLowerOptimal_iff]
    have h01 : κ = 0 ∨ κ = 1 := by fin_cases κ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases h01 with rfl | rfl
    · refine ⟨(mem_mgFeasibleSet_iff _ _ _ _).mpr fun i ↦
        (mem_feasibleOutputSet_iff _ _ _ _).mpr ⟨![((0 : ℝ), (-1 : ℝ)), (0, 0)], hu0, ?_⟩, ?_⟩
      · ext n; fin_cases n <;>
          simp [controlOutputMap_apply, outputAt_apply, w, w0, zNext, zNext0]; norm_num
      · intro y _
        have havg : mgAvg (zNext 0) = zNext0 := by ext n; simp [mgAvg_apply, net, zNext]
        rw [href0, havg, lowerCost_self]; exact lowerCost_nonneg _ _
    · refine ⟨(mem_mgFeasibleSet_iff _ _ _ _).mpr fun i ↦
        (mem_feasibleOutputSet_iff _ _ _ _).mpr ⟨0, zero_mem_feasibleControlSet 2 bp (hx0 1 i), ?_⟩,
        ?_⟩
      · ext n; simp [controlOutputMap_apply, outputAt_apply, w, zNext]
      · intro y _
        have havg : mgAvg (zNext 1) = w1 := by ext n; simp [mgAvg_apply, net, zNext]
        rw [href1, havg, lowerCost_self]; exact lowerCost_nonneg _ _
  have hPrevCost : upperCost net zetaBar (coupledAvg zPrev) delta = 1 := by
    rw [upperCost_eq_sum]
    simp [coupledAvg_apply, mgAvg_apply, Fin.sum_univ_two, net, zetaBar, zPrev, w, w0, w1,
      delta, dMat]
  have hNextCost : upperCost net zetaBar (coupledAvg zNext) delta = 32 / 25 := by
    rw [upperCost_eq_sum]
    simp [coupledAvg_apply, mgAvg_apply, Fin.sum_univ_two, net, zetaBar, zNext, zNext0, w1,
      delta, dMat]
    norm_num
  refine ⟨net, params, x0, w, zetaBar, zPrev, zNext, delta, hx0, hzPrev, hdelta, hmod, ?_⟩
  rw [hPrevCost, hNextCost]; norm_num

end Section52AndRemark1

end Papers.arxiv_1911_04547
