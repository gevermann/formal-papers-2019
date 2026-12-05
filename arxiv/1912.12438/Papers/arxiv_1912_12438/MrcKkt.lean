module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Pilot and Payload Power Allocation for
   Massive-MIMO-enabled URLLC IIoT Networks", arXiv:1912.12438 (v1),
   https://arxiv.org/abs/1912.12438. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GeometricProgramming.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.MrcAlgorithm
public import Papers.arxiv_1912_12438.MrcConvergence
public import Papers.arxiv_1912_12438.ProblemEquivalence
public import Papers.arxiv_1912_12438.RateCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Sequences

/-!
# MRC Algorithm 1 Constraint Regularity, LICQ, and KKT Convergence to Problem `(24)`

Continuation of `MrcConvergence.lean` completing Section 3.2.3
(`Massive_MIMO_URLLC.tex:541-543`, *Solution Analysis*) for *Joint Pilot and Payload Power
Allocation for Massive-MIMO-enabled URLLC IIoT Networks* (`arXiv:1912.12438v1`), under standard
Lean axioms:

1. **Constraint $C^1$ regularity and KKT existence for Problem `(26)`**:
   `contDiffAt_mrcProblem20IneqCon` and `mrcAlgIterates_clusterPt_isKKTPoint_problem20` proving
   every LICQ cluster point of `MrcAlgIterates` is a KKT point of `mrcProblem20NLP`.
2. **Smooth Problem `(24)` NLP, LICQ under strict QoS slack, and KKT projection**:
   - `MrcProblem17VarIdx`, `mrc17Pack`, `mrcTo17`, `mrcLift20`, `MrcProblem17IneqIdx`,
     `mrcProblem17IneqCon`, and `mrcProblem17NLP` with exact feasibility equivalence.
   - `mrcProblem20NLP_hasLICQ_of_strictRate`: unconditional LICQ whenever QoS slack is strict.
   - `rateDerivFactor` and `isKKTPoint_mrcProblem17_of_mrcProblem20`: positive rate derivative
     forces SINR saturation `χ* = mrcEffSinr ...` and projects `(26)`-KKT multipliers to `(24)`.
   - `mrcAlgIterates_clusterPt_isKKTPoint_problem17` and
     `mrcAlgIterates_exists_kkt_clusterPt_problem17`: full Algorithm 1 subsequence KKT convergence
     to Problem `(24)`.
3. **Concrete non-vacuity witness**: `(K = 2, M = 20, L = 100)` parameters witnessing `init30GP`
   feasibility (`φ = 1`), `mrcSubproblemGP` feasibility, a strict improvement step, and `HasLICQ`.

## Main declarations

- `Papers.arxiv_1912_12438.contDiffAt_mrcProblem20IneqCon`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_clusterPt_isKKTPoint_problem20`.
- `Papers.arxiv_1912_12438.MrcProblem17VarIdx`,
  `Papers.arxiv_1912_12438.mrc17Pack`, `Papers.arxiv_1912_12438.mrcTo17`,
  `Papers.arxiv_1912_12438.mrcLift20`, `Papers.arxiv_1912_12438.mrcProblem17NLP`,
  `Papers.arxiv_1912_12438.mrcProblem20NLP_hasLICQ_of_strictRate`,
  `Papers.arxiv_1912_12438.rateDerivFactor`,
  `Papers.arxiv_1912_12438.isKKTPoint_mrcProblem17_of_mrcProblem20`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_clusterPt_isKKTPoint_problem17`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_exists_kkt_clusterPt_problem17`.
- `Papers.arxiv_1912_12438.witness_mrcSubproblemGP_init30GP_and_step_fin_two`.

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Section 3.2.3 (`:541-543`): `contDiffAt_mrcProblem20IneqCon`,
  `mrcProblem20NLP_hasLICQ_of_strictRate`, `mrcAlgIterates_clusterPt_isKKTPoint_problem20`,
  `isKKTPoint_mrcProblem17_of_mrcProblem20`, `mrcAlgIterates_clusterPt_isKKTPoint_problem17`,
  `mrcAlgIterates_exists_kkt_clusterPt_problem17`.
- Section 3.1–3.2 (`:445-543`): `witness_mrcSubproblemGP_init30GP_and_step_fin_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Filter Finset Optimization Real Set
open scoped BigOperators Topology

/-! ### 1. Constraint $C^1$ Regularity and KKT Convergence for Problem `(26)` -/

private lemma contDiffAt_mrcCoord {K : ℕ} (v : MrcVarIdx K) (x : MrcVarIdx K → ℝ) :
    ContDiffAt ℝ 1 (fun y : MrcVarIdx K → ℝ ↦ y v) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) v).contDiff.contDiffAt

private lemma contDiffAt_mrcPilotEstVar {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (i : Fin K) {x : MrcVarIdx K → ℝ} (hpP : 0 ≤ mrcPilotP x i) :
    ContDiffAt ℝ 1 (fun y : MrcVarIdx K → ℝ ↦ pilotEstVar (α i) K (mrcPilotP y i)) x := by
  have heq : (fun y : MrcVarIdx K → ℝ ↦ pilotEstVar (α i) K (mrcPilotP y i)) =
      fun y ↦ α i ^ 2 * (K : ℝ) * y (.inr (.inl i)) /
        (α i * (K : ℝ) * y (.inr (.inl i)) + 1) :=
    funext fun y ↦ by rw [pilotEstVar_def, mrcPilotP_apply]
  rw [heq]
  have hden : α i * (K : ℝ) * x (.inr (.inl i)) + 1 ≠ 0 := by
    have := hα i; have := hpP; rw [mrcPilotP_apply] at this; positivity
  exact (contDiffAt_const.mul (contDiffAt_mrcCoord (.inr (.inl i)) x)).div
    ((contDiffAt_const.mul (contDiffAt_mrcCoord (.inr (.inl i)) x)).add contDiffAt_const) hden

private lemma contDiffAt_mrcPilotErrVar {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (i : Fin K) {x : MrcVarIdx K → ℝ} (hpP : 0 ≤ mrcPilotP x i) :
    ContDiffAt ℝ 1 (fun y : MrcVarIdx K → ℝ ↦ pilotErrVar (α i) K (mrcPilotP y i)) x := by
  have heq : (fun y : MrcVarIdx K → ℝ ↦ pilotErrVar (α i) K (mrcPilotP y i)) =
      fun y ↦ α i / (α i * (K : ℝ) * y (.inr (.inl i)) + 1) :=
    funext fun y ↦ by rw [pilotErrVar_def, mrcPilotP_apply]
  rw [heq]
  have hden : α i * (K : ℝ) * x (.inr (.inl i)) + 1 ≠ 0 := by
    have := hα i; have := hpP; rw [mrcPilotP_apply] at this; positivity
  exact contDiffAt_const.div
    ((contDiffAt_const.mul (contDiffAt_mrcCoord (.inr (.inl i)) x)).add contDiffAt_const) hden

private lemma contDiffAt_mrcEffSinr {K M : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {x : MrcVarIdx K → ℝ} (hpP : ∀ i, 0 ≤ mrcPilotP x i) (hpD : ∀ i, 0 ≤ mrcPayloadP x i)
    (k : Fin K) :
    ContDiffAt ℝ 1
      (fun y : MrcVarIdx K → ℝ ↦ mrcEffSinr K M α (mrcPilotP y) (mrcPayloadP y) k) x := by
  have heq :
      (fun y : MrcVarIdx K → ℝ ↦ mrcEffSinr K M α (mrcPilotP y) (mrcPayloadP y) k) =
      fun y ↦ y (.inr (.inr k)) * ((M : ℝ) - 1) * pilotEstVar (α k) K (mrcPilotP y k) /
        ((∑ i ∈ Finset.univ.erase k, y (.inr (.inr i)) * pilotEstVar (α i) K (mrcPilotP y i)) +
          (∑ i : Fin K, y (.inr (.inr i)) * pilotErrVar (α i) K (mrcPilotP y i)) + 1) :=
    funext fun y ↦ by simp_rw [mrcEffSinr_def, mrcPayloadP_apply]
  rw [heq]
  have hnum : ContDiffAt ℝ 1 (fun y : MrcVarIdx K → ℝ ↦
      y (.inr (.inr k)) * ((M : ℝ) - 1) * pilotEstVar (α k) K (mrcPilotP y k)) x :=
    ((contDiffAt_mrcCoord (.inr (.inr k)) x).mul contDiffAt_const).mul
      (contDiffAt_mrcPilotEstVar hα k (hpP k))
  have hden1 : ContDiffAt ℝ 1 (fun y : MrcVarIdx K → ℝ ↦
      ∑ i ∈ Finset.univ.erase k, y (.inr (.inr i)) * pilotEstVar (α i) K (mrcPilotP y i)) x :=
    ContDiffAt.sum fun i _ ↦
      (contDiffAt_mrcCoord (.inr (.inr i)) x).mul (contDiffAt_mrcPilotEstVar hα i (hpP i))
  have hden2 : ContDiffAt ℝ 1 (fun y : MrcVarIdx K → ℝ ↦
      ∑ i : Fin K, y (.inr (.inr i)) * pilotErrVar (α i) K (mrcPilotP y i)) x :=
    ContDiffAt.sum fun i _ ↦
      (contDiffAt_mrcCoord (.inr (.inr i)) x).mul (contDiffAt_mrcPilotErrVar hα i (hpP i))
  have hden_ne : (∑ i ∈ Finset.univ.erase k,
      x (.inr (.inr i)) * pilotEstVar (α i) K (mrcPilotP x i)) +
      (∑ i : Fin K, x (.inr (.inr i)) * pilotErrVar (α i) K (mrcPilotP x i)) + 1 ≠ 0 := by
    simpa only [← mrcPayloadP_apply] using
      (lt_of_lt_of_le zero_lt_one (mrcEffSinr_denom_ge_one hα hpP hpD k)).ne'
  exact hnum.div ((hden1.add hden2).add contDiffAt_const) hden_ne

/-- $C^1$ regularity of every constraint `mrcProblem20IneqCon ... j` at any nonnegative power
vector `x : MrcVarIdx K → ℝ`. -/
theorem contDiffAt_mrcProblem20IneqCon {K L M : ℕ} {α ε Rreq E : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {x : MrcVarIdx K → ℝ}
    (hpP : ∀ i, 0 ≤ mrcPilotP x i) (hpD : ∀ i, 0 ≤ mrcPayloadP x i)
    (j : MrcProblem20IneqIdx K) :
    ContDiffAt ℝ 1 (mrcProblem20IneqCon K L M α ε Rreq E j) x := by
  have heq : mrcProblem20IneqCon K L M α ε Rreq E j = fun y ↦ match j with
      | .inl k => mrcEffSinr K M α (mrcPilotP y) (mrcPayloadP y) k - y (.inl k)
      | .inr (.inl k) => y (.inl k) - reqSinrThreshold K L (ε k) (Rreq k)
      | .inr (.inr (.inl k)) =>
        E k - ((K : ℝ) * y (.inr (.inl k)) + ((L : ℝ) - (K : ℝ)) * y (.inr (.inr k)))
      | .inr (.inr (.inr (.inl k))) => y (.inr (.inl k))
      | .inr (.inr (.inr (.inr k))) => y (.inr (.inr k)) :=
    funext fun y ↦ by
      rw [mrcProblem20IneqCon_def]
      rcases j with k | (k | (k | (k | k))) <;>
        simp [mrcChi_apply, mrcPilotP_apply, mrcPayloadP_apply]
  rw [heq]
  rcases j with k | (k | (k | (k | k)))
  · exact (contDiffAt_mrcEffSinr hα hpP hpD k).sub (contDiffAt_mrcCoord (.inl k) x)
  · exact (contDiffAt_mrcCoord (.inl k) x).sub contDiffAt_const
  · exact contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_mrcCoord (.inr (.inl k)) x)).add
      (contDiffAt_const.mul (contDiffAt_mrcCoord (.inr (.inr k)) x)))
  · exact contDiffAt_mrcCoord (.inr (.inl k)) x
  · exact contDiffAt_mrcCoord (.inr (.inr k)) x

/-- **KKT convergence for Problem `(26)` (`:541-543`)**: every cluster point `xStar` of
`MrcAlgIterates` satisfying `(mrcProblem20NLP ...).HasLICQ xStar` is a KKT point of
`mrcProblem20NLP` with some multipliers `(μ, lam)`. -/
theorem mrcAlgIterates_clusterPt_isKKTPoint_problem20 {K L M : ℕ} {hK : 0 < K} {hKL : K < L}
    {hM : 2 ≤ M} {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    {xStar : MrcVarIdx K → ℝ}
    (hclust : MapClusterPt xStar atTop fun n ↦ mrcPack (χ n) (pP n) (pD n))
    (hlicq : (mrcProblem20NLP K L M α w ε Rreq E).HasLICQ xStar) :
    ∃ (μ : Empty → ℝ) (lam : MrcProblem20IneqIdx K → ℝ),
      (mrcProblem20NLP K L M α w ε Rreq E).IsKKTPoint xStar μ lam := by
  obtain ⟨hxStar, _, _⟩ := mrcAlgIterates_clusterPt_feasible hw hThresh halg hclust
  have hmin := mrcAlgIterates_clusterPt_isMinOn_surrogate hw hThresh halg hclust
  rw [mrcProblem20NLP_feasibleSet_eq,
    ← mrcSurrogateNLP_feasibleSet_eq (w := w) (χTilde := mrcChi xStar)] at hmin
  have hχPos := problem20Feasible_chi_pos hKL hε0 hεHalf hR hxStar
  obtain ⟨hpP_nn, hpD_nn, _⟩ := (energyBudgetFeasible_iff K L E
    (mrcPilotP xStar) (mrcPayloadP xStar)).mp
      ((problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi xStar) (mrcPilotP xStar) (mrcPayloadP xStar)).mp hxStar).1
  have hObjDiff :
      DifferentiableAt ℝ (mrcSurrogateNLP K L M α w ε Rreq E (mrcChi xStar)).obj xStar := by
    rw [mrcSurrogateNLP_obj]
    exact (hasFDerivAt_neg_mrcSurrogateFullObj_self hχPos).differentiableAt
  obtain ⟨μ, lam, hkktSurr⟩ :=
    Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      (mrcSurrogateNLP K L M α w ε Rreq E (mrcChi xStar))
      ((mrcSurrogateNLP_isFeasible_iff K L M α w ε Rreq E (mrcChi xStar) xStar).mpr hxStar)
      hmin.isLocalMinOn hObjDiff (fun i ↦ Empty.elim i)
      (fun j ↦ by
        rw [mrcSurrogateNLP_ineqCon]
        exact contDiffAt_mrcProblem20IneqCon hα hpP_nn hpD_nn j)
      ((mrcSurrogateNLP_hasLICQ_iff K L M α w ε Rreq E (mrcChi xStar) xStar).mpr hlicq)
  exact ⟨μ, lam, (isKKTPoint_mrcSubproblem_self_iff_problem20 hKL α w ε Rreq E hε0 hεHalf hR
    xStar μ lam).mp hkktSurr⟩

/-! ### 2. Problem `(24)` NLP, Strict-Slack LICQ, and KKT Projection -/

/-- Variable index type `Fin K ⊕ Fin K` representing `(pP, pD)` in Problem `(24)`. -/
abbrev MrcProblem17VarIdx (K : ℕ) : Type := Fin K ⊕ Fin K

/-- Pack `(pP, pD)` into a vector `MrcProblem17VarIdx K → ℝ`. -/
def mrc17Pack {K : ℕ} (pP pD : Fin K → ℝ) : MrcProblem17VarIdx K → ℝ := Sum.elim pP pD

/-- Definitional unfolding of `mrc17Pack`. -/
theorem mrc17Pack_def {K : ℕ} (pP pD : Fin K → ℝ) :
    mrc17Pack pP pD = Sum.elim pP pD := by rfl

/-- Evaluation of `mrc17Pack` on pilot power coordinates. -/
@[simp] theorem mrc17Pack_inl {K : ℕ} (pP pD : Fin K → ℝ) (k : Fin K) :
    mrc17Pack pP pD (.inl k) = pP k := by rfl

/-- Evaluation of `mrc17Pack` on payload power coordinates. -/
@[simp] theorem mrc17Pack_inr {K : ℕ} (pP pD : Fin K → ℝ) (k : Fin K) :
    mrc17Pack pP pD (.inr k) = pD k := by rfl

/-- Extract pilot powers `pP` from `z : MrcProblem17VarIdx K → ℝ`. -/
def mrc17PilotP {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) : Fin K → ℝ := fun k ↦ z (.inl k)

/-- Definitional unfolding of `mrc17PilotP`. -/
theorem mrc17PilotP_def {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) :
    mrc17PilotP z = fun k ↦ z (.inl k) := by rfl

/-- Coordinate evaluation of `mrc17PilotP`. -/
@[simp] theorem mrc17PilotP_apply {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) (k : Fin K) :
    mrc17PilotP z k = z (.inl k) := by rfl

/-- Extract payload powers `pD` from `z : MrcProblem17VarIdx K → ℝ`. -/
def mrc17PayloadP {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) : Fin K → ℝ := fun k ↦ z (.inr k)

/-- Definitional unfolding of `mrc17PayloadP`. -/
theorem mrc17PayloadP_def {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) :
    mrc17PayloadP z = fun k ↦ z (.inr k) := by rfl

/-- Coordinate evaluation of `mrc17PayloadP`. -/
@[simp] theorem mrc17PayloadP_apply {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) (k : Fin K) :
    mrc17PayloadP z k = z (.inr k) := by rfl

/-- Extracting `pP` from `mrc17Pack pP pD` recovers `pP`. -/
@[simp] theorem mrc17PilotP_mrc17Pack {K : ℕ} (pP pD : Fin K → ℝ) :
    mrc17PilotP (mrc17Pack pP pD) = pP := by rfl

/-- Extracting `pD` from `mrc17Pack pP pD` recovers `pD`. -/
@[simp] theorem mrc17PayloadP_mrc17Pack {K : ℕ} (pP pD : Fin K → ℝ) :
    mrc17PayloadP (mrc17Pack pP pD) = pD := by rfl

/-- Linear projection `(χ, pP, pD) ↦ (pP, pD)` from `MrcVarIdx K → ℝ` to
`MrcProblem17VarIdx K → ℝ`. -/
def mrcTo17 (K : ℕ) : (MrcVarIdx K → ℝ) →L[ℝ] (MrcProblem17VarIdx K → ℝ) where
  toFun x := mrc17Pack (mrcPilotP x) (mrcPayloadP x)
  map_add' x y := by ext (k | k) <;> simp [mrc17Pack_def, mrcPilotP_def, mrcPayloadP_def]
  map_smul' c x := by ext (k | k) <;> simp [mrc17Pack_def, mrcPilotP_def, mrcPayloadP_def]
  cont := continuous_pi fun v ↦ by
    rcases v with k | k
    · simpa [mrc17Pack_def, mrcPilotP_def] using
        continuous_apply (Sum.inr (Sum.inl k) : MrcVarIdx K)
    · simpa [mrc17Pack_def, mrcPayloadP_def] using
        continuous_apply (Sum.inr (Sum.inr k) : MrcVarIdx K)

/-- Definitional evaluation of `mrcTo17`. -/
@[simp] theorem mrcTo17_apply {K : ℕ} (x : MrcVarIdx K → ℝ) :
    mrcTo17 K x = mrc17Pack (mrcPilotP x) (mrcPayloadP x) := by rfl

/-- Linear injection `(pP, pD) ↦ (0, pP, pD)` from `MrcProblem17VarIdx K → ℝ` into
`MrcVarIdx K → ℝ`. -/
def mrcLift20 (K : ℕ) : (MrcProblem17VarIdx K → ℝ) →L[ℝ] (MrcVarIdx K → ℝ) where
  toFun z := mrcPack 0 (mrc17PilotP z) (mrc17PayloadP z)
  map_add' z w := by ext (k | (k | k)) <;> simp [mrcPack_def, mrc17PilotP_def, mrc17PayloadP_def]
  map_smul' c z := by
    ext (k | (k | k)) <;> simp [mrcPack_def, mrc17PilotP_def, mrc17PayloadP_def]
  cont := continuous_pi fun v ↦ by
    rcases v with k | (k | k)
    · simpa [mrcPack_def] using continuous_const
    · simpa [mrcPack_def, mrc17PilotP_def] using continuous_apply (Sum.inl k : MrcProblem17VarIdx K)
    · simpa [mrcPack_def, mrc17PayloadP_def] using
        continuous_apply (Sum.inr k : MrcProblem17VarIdx K)

/-- Definitional evaluation of `mrcLift20`. -/
@[simp] theorem mrcLift20_apply {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) :
    mrcLift20 K z = mrcPack 0 (mrc17PilotP z) (mrc17PayloadP z) := by rfl

@[simp] private lemma mrc17Pack_mrc17PilotP_mrc17PayloadP {K : ℕ}
    (z : MrcProblem17VarIdx K → ℝ) :
    mrc17Pack (mrc17PilotP z) (mrc17PayloadP z) = z := by
  ext (k | k) <;> simp [mrc17PilotP_def, mrc17PayloadP_def]

private lemma mrcTo17_mrcLift20 {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) :
    mrcTo17 K (mrcLift20 K z) = z := by
  ext (k | k) <;>
    simp [mrcTo17_apply, mrcLift20_apply, mrcPilotP_def, mrcPayloadP_def,
      mrcPack_def, mrc17PilotP_def, mrc17PayloadP_def]

private lemma mrcTo17_pi_single_inl {K : ℕ} (m : Fin K) (r : ℝ) :
    mrcTo17 K (Pi.single (.inl m) r) = 0 := by
  ext (k | k) <;> simp [mrcTo17_apply, mrcPilotP_def, mrcPayloadP_def]

private lemma mrcPilotP_mrcLift20 {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) :
    mrcPilotP (mrcLift20 K z) = mrc17PilotP z := by
  ext k; simp [mrcLift20_apply, mrcPack_def]

private lemma mrcPayloadP_mrcLift20 {K : ℕ} (z : MrcProblem17VarIdx K → ℝ) :
    mrcPayloadP (mrcLift20 K z) = mrc17PayloadP z := by
  ext k; simp [mrcLift20_apply, mrcPack_def]

/-- Inequality constraint index type for Problem `(24)`: rate
requirements `(24b)`, energy budgets `(24c)`, and nonnegative pilot and payload powers. -/
abbrev MrcProblem17IneqIdx (K : ℕ) : Type := Fin K ⊕ (Fin K ⊕ (Fin K ⊕ Fin K))

/-- Lower-bounded inequality constraint family `0 ≤ g_j(z)` for Problem `(24)`
using `effRateAlt` so zero-SINR boundary points evaluate to
`0 - Rreq k < 0`. -/
def mrcProblem17IneqCon (K L M : ℕ) (α ε Rreq E : Fin K → ℝ) :
    MrcProblem17IneqIdx K → (MrcProblem17VarIdx K → ℝ) → ℝ
  | .inl k, z =>
    effRateAlt K L (ε k) (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) - Rreq k
  | .inr (.inl k), z =>
    E k - ((K : ℝ) * mrc17PilotP z k + ((L : ℝ) - (K : ℝ)) * mrc17PayloadP z k)
  | .inr (.inr (.inl k)), z => mrc17PilotP z k
  | .inr (.inr (.inr k)), z => mrc17PayloadP z k

/-- Definitional unfolding of `mrcProblem17IneqCon`. -/
theorem mrcProblem17IneqCon_def (K L M : ℕ) (α ε Rreq E : Fin K → ℝ)
    (j : MrcProblem17IneqIdx K) (z : MrcProblem17VarIdx K → ℝ) :
    mrcProblem17IneqCon K L M α ε Rreq E j z =
      match j with
      | .inl k =>
        effRateAlt K L (ε k) (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) - Rreq k
      | .inr (.inl k) =>
        E k - ((K : ℝ) * mrc17PilotP z k + ((L : ℝ) - (K : ℝ)) * mrc17PayloadP z k)
      | .inr (.inr (.inl k)) => mrc17PilotP z k
      | .inr (.inr (.inr k)) => mrc17PayloadP z k := by
  cases j with
  | inl _ => rfl
  | inr j => cases j with
    | inl _ => rfl
    | inr j => cases j <;> rfl

/-- Nonlinear program formulation of Problem `(24)` minimizing `-weightedSumRate` subject to
`mrcProblem17IneqCon`. -/
def mrcProblem17NLP (K L M : ℕ) (α w ε Rreq E : Fin K → ℝ) :
    Optimization.NonlinearProgram (MrcProblem17VarIdx K → ℝ) Empty (MrcProblem17IneqIdx K) where
  obj := fun z ↦ -weightedSumRate K L w ε (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z))
  eqCon := Empty.elim
  ineqCon := mrcProblem17IneqCon K L M α ε Rreq E

/-- Feasibility equivalence between `mrcProblem17NLP` and `Problem17Feasible`. -/
theorem mrcProblem17NLP_isFeasible_iff {K L M : ℕ} (hM : 1 ≤ M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hR : ∀ k, 0 < Rreq k)
    (z : MrcProblem17VarIdx K → ℝ) :
    (mrcProblem17NLP K L M α w ε Rreq E).IsFeasible z ↔
      Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrc17PilotP z) (mrc17PayloadP z) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  dsimp only [mrcProblem17NLP]
  refine ⟨fun ⟨_, hineq⟩ ↦ ?_, fun h17 ↦ ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩⟩
  · have hpP : ∀ k, 0 ≤ mrc17PilotP z k := fun k ↦ hineq (.inr (.inr (.inl k)))
    have hpD : ∀ k, 0 ≤ mrc17PayloadP z k := fun k ↦ hineq (.inr (.inr (.inr k)))
    have hE : EnergyBudgetFeasible K L E (mrc17PilotP z) (mrc17PayloadP z) :=
      (energyBudgetFeasible_iff K L E (mrc17PilotP z) (mrc17PayloadP z)).mpr
        ⟨hpP, hpD, fun k ↦ sub_nonneg.mp (hineq (.inr (.inl k)))⟩
    exact problem17Feasible_of_effRateAlt_ge hR hE
      (fun k ↦ mrcEffSinr_nonneg hM hα hpP hpD k)
      fun k ↦ sub_nonneg.mp (hineq (.inl k))
  · obtain ⟨hE, hpos, hrate⟩ := (problem17Feasible_iff K L (mrcEffSinr K M α) ε Rreq E
      (mrc17PilotP z) (mrc17PayloadP z)).mp h17
    obtain ⟨hpP, hpD, hbud⟩ :=
      (energyBudgetFeasible_iff K L E (mrc17PilotP z) (mrc17PayloadP z)).mp hE
    rcases j with k | (k | (k | k))
    · rw [mrcProblem17IneqCon_def]; dsimp only
      rw [sub_nonneg, ← effRateFromSinr_eq_effRateAlt K L (ε k) (hpos k)]
      exact hrate k
    · exact sub_nonneg.mpr (hbud k)
    · exact hpP k
    · exact hpD k

private lemma differentiableAt_mrc17EffSinr {K M : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {z : MrcProblem17VarIdx K → ℝ} (hpP : ∀ i, 0 ≤ mrc17PilotP z i)
    (hpD : ∀ i, 0 ≤ mrc17PayloadP z i) (k : Fin K) :
    DifferentiableAt ℝ
      (fun w : MrcProblem17VarIdx K → ℝ ↦
        mrcEffSinr K M α (mrc17PilotP w) (mrc17PayloadP w) k)
      z := by
  have heq :
      (fun w : MrcProblem17VarIdx K → ℝ ↦
        mrcEffSinr K M α (mrc17PilotP w) (mrc17PayloadP w) k) =
      (fun y : MrcVarIdx K → ℝ ↦ mrcEffSinr K M α (mrcPilotP y) (mrcPayloadP y) k) ∘
        mrcLift20 K :=
    funext fun w ↦ by simp
  rw [heq]
  exact ((contDiffAt_mrcEffSinr hα (by simpa) (by simpa) k).differentiableAt one_ne_zero).comp z
    (mrcLift20 K).differentiableAt

private lemma fderiv_mrcProblem20IneqCon_single_inl {K L M : ℕ} {α ε Rreq E : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {x : MrcVarIdx K → ℝ} (hpP : ∀ i, 0 ≤ mrcPilotP x i)
    (hpD : ∀ i, 0 ≤ mrcPayloadP x i) (j : MrcProblem20IneqIdx K) (m : Fin K) :
    fderiv ℝ (mrcProblem20IneqCon K L M α ε Rreq E j) x (Pi.single (.inl m) 1) =
      match j with
      | .inl k => if k = m then -1 else 0
      | .inr (.inl k) => if k = m then 1 else 0
      | .inr (.inr _) => 0 := by
  rcases j with k | (k | (k | (k | k)))
  · have hsinr : HasFDerivAt
        (fun y ↦ mrcEffSinr K M α (mrcPilotP y) (mrcPayloadP y) k)
        ((fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
          mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) (mrcTo17 K x)).comp (mrcTo17 K))
        x := by
      have hdiff : DifferentiableAt ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
          mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) (mrcTo17 K x) :=
        differentiableAt_mrc17EffSinr hα
          (fun i ↦ by simpa only [mrcTo17_apply, mrc17PilotP_apply, mrc17Pack_inl] using hpP i)
          (fun i ↦ by simpa only [mrcTo17_apply, mrc17PayloadP_apply, mrc17Pack_inr] using hpD i)
          k
      have heq : (fun y : MrcVarIdx K → ℝ ↦ mrcEffSinr K M α (mrcPilotP y) (mrcPayloadP y) k) =
          (fun z ↦ mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) ∘ mrcTo17 K :=
        funext fun y ↦ by simp [mrcTo17_apply]
      rw [heq]
      exact hdiff.hasFDerivAt.comp x (mrcTo17 K).hasFDerivAt
    have hd := (hsinr.sub (hasFDerivAt_mrcChiCoord k x)).fderiv
    have heq2 : mrcProblem20IneqCon K L M α ε Rreq E (.inl k) =
        (fun y ↦ mrcEffSinr K M α (mrcPilotP y) (mrcPayloadP y) k) - (fun y ↦ mrcChi y k) :=
      funext fun y ↦ by rw [mrcProblem20IneqCon_def]; rfl
    rw [heq2, hd]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      mrcTo17_pi_single_inl, map_zero, ContinuousLinearMap.proj_apply, Pi.single_apply,
      Sum.inl.injEq, zero_sub]
    by_cases hkm : k = m <;> simp [hkm]
  · have heq : mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inl k)) =
        fun y ↦ mrcChi y k - reqSinrThreshold K L (ε k) (Rreq k) :=
      funext fun y ↦ by rw [mrcProblem20IneqCon_def]
    rw [heq, ((hasFDerivAt_mrcChiCoord k x).sub_const _).fderiv]
    simp [Pi.single_apply, eq_comm]
  · have hp1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
      (.inr (.inl k))).hasFDerivAt (x := x)).const_mul (K : ℝ)
    have hp2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
      (.inr (.inr k))).hasFDerivAt (x := x)).const_mul ((L : ℝ) - (K : ℝ))
    have heq : mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inr (.inl k))) = fun y ↦
        E k - ((K : ℝ) * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
          (.inr (.inl k)) y +
        ((L : ℝ) - (K : ℝ)) * ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : MrcVarIdx K ↦ ℝ) (.inr (.inr k)) y) :=
      funext fun y ↦ by simp [mrcProblem20IneqCon_def, mrcPilotP_apply, mrcPayloadP_apply]
    have hE : fderiv ℝ (fun y : MrcVarIdx K → ℝ ↦
        E k - ((K : ℝ) * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
          (.inr (.inl k)) y +
        ((L : ℝ) - (K : ℝ)) * ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : MrcVarIdx K ↦ ℝ) (.inr (.inr k)) y)) x =
        -((K : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
            (.inr (.inl k)) +
          ((L : ℝ) - (K : ℝ)) • ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : MrcVarIdx K ↦ ℝ) (.inr (.inr k))) :=
      ((hp1.fun_add hp2).const_sub (E k)).fderiv
    rw [heq, hE]
    simp
  · have heq : mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inr (.inr (.inl k)))) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (.inr (.inl k)) := by
      ext y; simp [mrcProblem20IneqCon_def, mrcPilotP_apply]
    rw [heq, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
      (.inr (.inl k))).hasFDerivAt.fderiv]
    simp
  · have heq : mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inr (.inr (.inr k)))) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (.inr (.inr k)) := by
      ext y; simp [mrcProblem20IneqCon_def, mrcPayloadP_apply]
    rw [heq, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
      (.inr (.inr k))).hasFDerivAt.fderiv]
    simp

/-- **LICQ under strict QoS slack**: at any feasible point `x` of `mrcProblem20NLP` with
`∀ k, reqSinrThreshold K L (ε k) (Rreq k) < mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k`,
no device can have both SINR and rate-threshold constraints active simultaneously, so
`(mrcProblem20NLP ...).HasLICQ x` holds unconditionally. -/
theorem mrcProblem20NLP_hasLICQ_of_strictRate {K L M : ℕ} (hK : 0 < K) (hKL : K < L)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) {x : MrcVarIdx K → ℝ}
    (hfeas : (mrcProblem20NLP K L M α w ε Rreq E).IsFeasible x)
    (hstrict : ∀ k, reqSinrThreshold K L (ε k) (Rreq k) <
      mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k) :
    (mrcProblem20NLP K L M α w ε Rreq E).HasLICQ x := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  intro μ lam hzero hsum
  have hμ : μ = 0 := funext fun i ↦ Empty.elim i
  have h20 := (mrcProblem20NLP_isFeasible_iff K L M α w ε Rreq E x).mp hfeas
  obtain ⟨_, hpP_pos, hpD_pos⟩ := problem20Feasible_mrc_pos hKL hε0 hεHalf hR h20
  have hpP_nn : ∀ i, 0 ≤ mrcPilotP x i := fun i ↦ (hpP_pos i).le
  have hpD_nn : ∀ i, 0 ≤ mrcPayloadP x i := fun i ↦ (hpD_pos i).le
  have hlam_pP : ∀ k, lam (.inr (.inr (.inr (.inl k)))) = 0 := fun k ↦
    hzero _ (by
      simpa [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def, mrcPilotP_apply] using
        (hpP_pos k).ne')
  have hlam_pD : ∀ k, lam (.inr (.inr (.inr (.inr k)))) = 0 := fun k ↦
    hzero _ (by
      simpa [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def, mrcPayloadP_apply] using
        (hpD_pos k).ne')
  have hlam_chi : ∀ m : Fin K, lam (.inl m) = lam (.inr (.inl m)) := fun m ↦ by
    have heval := congr_arg (fun L ↦ L (Pi.single (.inl m) 1)) hsum
    rw [mrcProblem20NLP_eqCon, mrcProblem20NLP_ineqCon] at heval
    simp only [Fintype.sum_empty, zero_add, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, zero_apply] at heval
    simp_rw [fderiv_mrcProblem20IneqCon_single_inl hα hpP_nn hpD_nn _ m,
      Fintype.sum_sum_type] at heval
    simp only [mul_ite, mul_zero, mul_neg, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero] at heval
    linarith
  have hlam_sinr : ∀ m : Fin K, lam (.inl m) = 0 := fun m ↦ by
    by_cases hact : mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) m - mrcChi x m = 0
    · have hnot : Sum.inr (Sum.inl m) ∉ (mrcProblem20NLP K L M α w ε Rreq E).activeSet x := by
        simp only [Optimization.NonlinearProgram.mem_activeSet_iff, mrcProblem20NLP_ineqCon,
          mrcProblem20IneqCon_def]
        linarith [hstrict m, sub_eq_zero.mp hact]
      rw [hlam_chi m, hzero _ hnot]
    · exact hzero _ (by simpa [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def] using hact)
  have hlam_th : ∀ m : Fin K, lam (.inr (.inl m)) = 0 := fun m ↦ by
    rw [← hlam_chi m, hlam_sinr m]
  have hlam_eng : ∀ m : Fin K, lam (.inr (.inr (.inl m))) = 0 := fun m ↦ by
    have heval := congr_arg (fun L ↦ L (Pi.single (.inr (.inl m)) 1)) hsum
    rw [mrcProblem20NLP_eqCon, mrcProblem20NLP_ineqCon] at heval
    simp only [Fintype.sum_empty, zero_add, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, zero_apply] at heval
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      at heval
    simp_rw [hlam_sinr, hlam_th, hlam_pP, hlam_pD, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero] at heval
    have hderivE : ∀ k : Fin K,
        fderiv ℝ (mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inr (.inl k)))) x =
        -((K : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
            (.inr (.inl k)) +
          ((L : ℝ) - (K : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
            (.inr (.inr k))) := fun k ↦ by
      have hp1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
        (.inr (.inl k))).hasFDerivAt (x := x)).const_mul (K : ℝ)
      have hp2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
        (.inr (.inr k))).hasFDerivAt (x := x)).const_mul ((L : ℝ) - (K : ℝ))
      have heq : mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inr (.inl k))) = fun y ↦
          E k - ((K : ℝ) * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ)
            (.inr (.inl k)) y +
          ((L : ℝ) - (K : ℝ)) * ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : MrcVarIdx K ↦ ℝ) (.inr (.inr k)) y) :=
        funext fun y ↦ by simp [mrcProblem20IneqCon_def, mrcPilotP_apply, mrcPayloadP_apply]
      rw [heq]
      simpa using ((hp1.add hp2).const_sub (E k)).fderiv
    simp_rw [hderivE] at heval
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul] at heval
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hterm : ∀ k : Fin K, lam (.inr (.inr (.inl k))) *
        -((K : ℝ) *
            (if (Sum.inr (Sum.inl k) : MrcVarIdx K) = Sum.inr (Sum.inl m) then 1 else 0) +
          ((L : ℝ) - (K : ℝ)) *
            (if (Sum.inr (Sum.inr k) : MrcVarIdx K) = Sum.inr (Sum.inl m) then 1 else 0)) =
        if k = m then -(K : ℝ) * lam (.inr (.inr (.inl m))) else 0 := fun k ↦ by
      by_cases hkm : k = m <;> simp [hkm, mul_comm]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
    nlinarith
  refine ⟨hμ, funext fun j ↦ ?_⟩
  rcases j with k | (k | (k | (k | k)))
  · exact hlam_sinr k
  · exact hlam_th k
  · exact hlam_eng k
  · exact hlam_pP k
  · exact hlam_pD k

/-- Derivative factor of `effRateAlt K L ε` at `x`:
`((1 - β) / ln 2) * ((1 + x)⁻¹ - a * G'(x))`. -/
def rateDerivFactor (K L : ℕ) (ε x : ℝ) : ℝ :=
  (1 - pilotFraction K L) / Real.log 2 *
    ((1 + x)⁻¹ - penaltyCoeff K L ε * sqrtDispersionDeriv x)

/-- Definitional unfolding of `rateDerivFactor`. -/
theorem rateDerivFactor_def (K L : ℕ) (ε x : ℝ) :
    rateDerivFactor K L ε x =
      (1 - pilotFraction K L) / Real.log 2 *
        ((1 + x)⁻¹ - penaltyCoeff K L ε * sqrtDispersionDeriv x) := by rfl

/-- Exact derivative of `effRateAlt K L ε` on `(0, ∞)`. -/
theorem hasDerivAt_effRateAlt {K L : ℕ} {ε x : ℝ} (hx : 0 < x) :
    HasDerivAt (effRateAlt K L ε) (rateDerivFactor K L ε x) x := by
  have heq : effRateAlt K L ε = fun t ↦ (1 - pilotFraction K L) / Real.log 2 *
      (Real.log (1 + t) - penaltyCoeff K L ε * sqrtDispersion t) :=
    funext fun t ↦ effRateAlt_def K L ε t
  rw [heq, rateDerivFactor_def]
  exact ((hasDerivAt_log_one_add hx).sub
    ((hasDerivAt_sqrtDispersion hx).const_mul (penaltyCoeff K L ε))).const_mul _

/-- Identity linking `gpWeightCoeff` at `w = 1` to `rateDerivFactor`:
`gpWeightCoeff K L 1 ε x = x * rateDerivFactor K L ε x` for `0 < x`. -/
theorem gpWeightCoeff_one_eq_mul_rateDerivFactor (K L : ℕ) {ε x : ℝ} (hx : 0 < x) :
    gpWeightCoeff K L 1 ε x = x * rateDerivFactor K L ε x := by
  rw [gpWeightCoeff_def, scaledWeight_def, logOneAddApproxCoeff_def,
    sqrtDispersionApproxCoeff_eq hx, rateDerivFactor_def]
  ring

/-- Strict positivity of `rateDerivFactor K L ε x` on `[reqSinrThreshold K L ε Rreq, ∞)` when
`K < L`, `ε ∈ (0, 1 / 2)`, and `0 ≤ Rreq`. -/
theorem rateDerivFactor_pos_of_reqSinrThreshold {K L : ℕ} (hKL : K < L) {ε Rreq x : ℝ}
    (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) (hR : 0 ≤ Rreq)
    (hx : reqSinrThreshold K L ε Rreq ≤ x) :
    0 < rateDerivFactor K L ε x := by
  have hx0 : 0 < x := (reqSinrThreshold_pos hKL hε0 hεHalf hR).trans_le hx
  have hgp := gpWeightCoeff_pos_of_reqSinrThreshold (w := 1) hKL zero_lt_one hε0 hεHalf hR hx
  rw [gpWeightCoeff_one_eq_mul_rateDerivFactor K L hx0] at hgp
  exact pos_of_mul_pos_right hgp hx0.le

/-- **KKT projection from Problem `(26)` to Problem `(24)`**: any KKT point `xStar` of
`mrcProblem20NLP` with positive weights `w k > 0` automatically saturates every SINR constraint
`mrcChi xStar k = mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k` and projects to a
KKT point `mrcTo17 K xStar` of `mrcProblem17NLP` (Problem `(24)`). -/
theorem isKKTPoint_mrcProblem17_of_mrcProblem20 {K L M : ℕ} (hKL : K < L)
    (hM : 2 ≤ M) {α w ε Rreq E : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) (hw : ∀ k, 0 < w k)
    {xStar : MrcVarIdx K → ℝ} {μ20 : Empty → ℝ} {lam20 : MrcProblem20IneqIdx K → ℝ}
    (hkkt20 : (mrcProblem20NLP K L M α w ε Rreq E).IsKKTPoint xStar μ20 lam20) :
    (∀ k, mrcChi xStar k = mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k) ∧
      ∃ (μ17 : Empty → ℝ) (lam17 : MrcProblem17IneqIdx K → ℝ),
        (mrcProblem17NLP K L M α w ε Rreq E).IsKKTPoint (mrcTo17 K xStar) μ17 lam17 := by
  have hfeas20 := (mrcProblem20NLP_isFeasible_iff K L M α w ε Rreq E xStar).mp hkkt20.1
  have hχPos := problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas20
  obtain ⟨_, hpP_pos, hpD_pos⟩ := problem20Feasible_mrc_pos hKL hε0 hεHalf hR hfeas20
  have hpP_nn : ∀ i, 0 ≤ mrcPilotP xStar i := fun i ↦ (hpP_pos i).le
  have hpD_nn : ∀ i, 0 ≤ mrcPayloadP xStar i := fun i ↦ (hpD_pos i).le
  have hfeas20_unp := (problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E
    (mrcChi xStar) (mrcPilotP xStar) (mrcPayloadP xStar)).mp hfeas20
  have hrfPos : ∀ k, 0 < rateDerivFactor K L (ε k) (mrcChi xStar k) := fun k ↦
    rateDerivFactor_pos_of_reqSinrThreshold hKL (hε0 k) (hεHalf k) (hR k).le (hfeas20_unp.2.2 k)
  have hlam_eq : ∀ k : Fin K,
      lam20 (.inl k) =
        w k * rateDerivFactor K L (ε k) (mrcChi xStar k) + lam20 (.inr (.inl k)) := fun k ↦ by
    have heval := congr_arg (fun L ↦ L (Pi.single (.inl k) 1)) hkkt20.stationarity
    rw [mrcProblem20NLP_obj, mrcProblem20NLP_eqCon, mrcProblem20NLP_ineqCon] at heval
    simp only [Fintype.sum_empty, sub_zero, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, zero_apply] at heval
    have hobj_d : fderiv ℝ (fun y ↦ -weightedSumAuxObj K L w ε (mrcChi y)) xStar
        (Pi.single (.inl k) 1) =
        -(w k * rateDerivFactor K L (ε k) (mrcChi xStar k)) := by
      rw [(hasFDerivAt_neg_weightedSumAuxObj (L := L) hχPos).fderiv, problem20ObjFDeriv_def]
      simp [scaledWeight_def, rateDerivFactor_def, Pi.single_apply, eq_comm]; ring
    rw [hobj_d] at heval
    simp_rw [fderiv_mrcProblem20IneqCon_single_inl hα hpP_nn hpD_nn _ k,
      Fintype.sum_sum_type] at heval
    simp only [mul_ite, mul_zero, mul_neg, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero] at heval
    linarith
  have hsat : ∀ k : Fin K,
      mrcChi xStar k = mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k := fun k ↦ by
    have hlam_pos : 0 < lam20 (.inl k) := by
      rw [hlam_eq k]
      exact add_pos_of_pos_of_nonneg (mul_pos (hw k) (hrfPos k)) (hkkt20.2.1 (.inr (.inl k)))
    have hcs := hkkt20.compl_slackness (.inl k)
    rw [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def] at hcs
    dsimp only at hcs
    linarith [(mul_eq_zero.mp hcs).resolve_left hlam_pos.ne']
  let zStar : MrcProblem17VarIdx K → ℝ := mrcTo17 K xStar
  have hγPos : ∀ k, 0 < mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k := fun k ↦ by
    change 0 < mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k
    rw [← hsat k]; exact hχPos k
  have hrfPos17 : ∀ k, 0 < rateDerivFactor K L (ε k)
      (mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k) := fun k ↦ by
    change 0 < rateDerivFactor K L (ε k) (mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k)
    rw [← hsat k]; exact hrfPos k
  let lam17 : MrcProblem17IneqIdx K → ℝ := fun j ↦ match j with
    | .inl k => lam20 (.inr (.inl k)) / rateDerivFactor K L (ε k)
        (mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k)
    | .inr (.inl k) => lam20 (.inr (.inr (.inl k)))
    | .inr (.inr (.inl k)) => lam20 (.inr (.inr (.inr (.inl k))))
    | .inr (.inr (.inr k)) => lam20 (.inr (.inr (.inr (.inr k))))
  have h17Feas : (mrcProblem17NLP K L M α w ε Rreq E).IsFeasible zStar :=
    (mrcProblem17NLP_isFeasible_iff (le_trans (by norm_num) hM) hα hR zStar).mpr
      (problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR hfeas20)
  have h17Dual : ∀ j, 0 ≤ lam17 j := by
    rintro (k | (k | (k | k)))
    · exact div_nonneg (hkkt20.2.1 (.inr (.inl k))) (hrfPos17 k).le
    · exact hkkt20.2.1 (.inr (.inr (.inl k)))
    · exact hkkt20.2.1 (.inr (.inr (.inr (.inl k))))
    · exact hkkt20.2.1 (.inr (.inr (.inr (.inr k))))
  have h17CS : ∀ j, lam17 j * mrcProblem17IneqCon K L M α ε Rreq E j zStar = 0 := by
    rintro (k | (k | (k | k)))
    · by_cases hl : lam20 (.inr (.inl k)) = 0
      · simp [lam17, hl]
      · have hcs := hkkt20.compl_slackness (.inr (.inl k))
        rw [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def] at hcs
        dsimp only at hcs
        have hth_eq : mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k =
            reqSinrThreshold K L (ε k) (Rreq k) := by
          change mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k = _
          rw [← hsat k]; linarith [(mul_eq_zero.mp hcs).resolve_left hl]
        have hrate_eq : effRateAlt K L (ε k) (reqSinrThreshold K L (ε k) (Rreq k)) = Rreq k := by
          have hth_pos := reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le
          rw [← effRateFromSinr_eq_effRateAlt K L (ε k) hth_pos, effRateFromSinr_def,
            reqSinrThreshold_def, inv_inv]
          have h1b := one_sub_pilotFraction_pos hKL
          have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hRk := hR k
          rw [rateCoreFun_rateCoreInv (penaltyCoeff_pos hKL (hε0 k) (hεHalf k)) (by positivity)]
          field_simp [h1b.ne', hln2.ne']
        rw [mrcProblem17IneqCon_def]; dsimp only
        rw [hth_eq, hrate_eq, sub_self, mul_zero]
    · have hcs := hkkt20.compl_slackness (.inr (.inr (.inl k)))
      rw [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def] at hcs
      simpa [lam17, mrcProblem17IneqCon_def, zStar, mrcTo17_apply] using hcs
    · have hcs := hkkt20.compl_slackness (.inr (.inr (.inr (.inl k))))
      rw [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def] at hcs
      simpa [lam17, mrcProblem17IneqCon_def, zStar, mrcTo17_apply] using hcs
    · have hcs := hkkt20.compl_slackness (.inr (.inr (.inr (.inr k))))
      rw [mrcProblem20NLP_ineqCon, mrcProblem20IneqCon_def] at hcs
      simpa [lam17, mrcProblem17IneqCon_def, zStar, mrcTo17_apply] using hcs
  have hpP17 : ∀ i, 0 ≤ mrc17PilotP zStar i := fun i ↦ by
    simpa only [zStar, mrcTo17_apply, mrc17PilotP_mrc17Pack] using hpP_nn i
  have hpD17 : ∀ i, 0 ≤ mrc17PayloadP zStar i := fun i ↦ by
    simpa only [zStar, mrcTo17_apply, mrc17PayloadP_mrc17Pack] using hpD_nn i
  have hγDiff : ∀ k : Fin K, DifferentiableAt ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
      mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar := fun k ↦
    differentiableAt_mrc17EffSinr hα hpP17 hpD17 k
  have h17Stat : fderiv ℝ (mrcProblem17NLP K L M α w ε Rreq E).obj zStar -
      (∑ i : Empty, μ20 i • fderiv ℝ ((mrcProblem17NLP K L M α w ε Rreq E).eqCon i) zStar) -
      (∑ j : MrcProblem17IneqIdx K,
        lam17 j • fderiv ℝ (mrcProblem17IneqCon K L M α ε Rreq E j) zStar) = 0 := by
    ext v
    have hstat20 := congr_arg (fun L ↦ L (mrcLift20 K v)) hkkt20.stationarity
    rw [mrcProblem20NLP_obj, mrcProblem20NLP_eqCon, mrcProblem20NLP_ineqCon] at hstat20
    simp only [Fintype.sum_empty, sub_zero, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, zero_apply] at hstat20 ⊢
    have hobj20 : fderiv ℝ (fun y ↦ -weightedSumAuxObj K L w ε (mrcChi y)) xStar
        (mrcLift20 K v) = 0 := by
      rw [(hasFDerivAt_neg_weightedSumAuxObj (L := L) hχPos).fderiv, problem20ObjFDeriv_def]
      simp [mrcLift20_apply, mrcPack_def]
    rw [hobj20, zero_sub] at hstat20
    have hinl20 : ∀ k : Fin K, fderiv ℝ (mrcProblem20IneqCon K L M α ε Rreq E (.inl k)) xStar
        (mrcLift20 K v) = fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
          mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar v := fun k ↦ by
      have heq : mrcProblem20IneqCon K L M α ε Rreq E (.inl k) =
          ((fun z ↦ mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) ∘ mrcTo17 K) -
            (fun y ↦ mrcChi y k) :=
        funext fun y ↦ by rw [mrcProblem20IneqCon_def]; rfl
      rw [heq, (((hγDiff k).hasFDerivAt.comp xStar (mrcTo17 K).hasFDerivAt).sub
        (hasFDerivAt_mrcChiCoord k xStar)).fderiv]
      simp [zStar, ContinuousLinearMap.comp_apply]
    have hth20 : ∀ k : Fin K, fderiv ℝ (mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inl k))) xStar
        (mrcLift20 K v) = 0 := fun k ↦ by
      have heq : mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inl k)) =
          fun y ↦ mrcChi y k - reqSinrThreshold K L (ε k) (Rreq k) :=
        funext fun y ↦ by rw [mrcProblem20IneqCon_def]
      rw [heq, ((hasFDerivAt_mrcChiCoord k xStar).sub_const _).fderiv]
      simp [mrcLift20_apply, mrcPack_def]
    have hrest20 : ∀ (j : Fin K ⊕ (Fin K ⊕ Fin K)),
        fderiv ℝ (mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inr j))) xStar (mrcLift20 K v) =
        fderiv ℝ (mrcProblem17IneqCon K L M α ε Rreq E (.inr j)) zStar v := fun j ↦ by
      have hdiff17 : DifferentiableAt ℝ
          (mrcProblem17IneqCon K L M α ε Rreq E (.inr j)) zStar := by
        rcases j with k | (k | k)
        · have hp1 := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inl k)).hasFDerivAt (x := zStar)).const_mul
              (K : ℝ)
          have hp2 := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inr k)).hasFDerivAt (x := zStar)).const_mul
              ((L : ℝ) - (K : ℝ))
          have heq17 : mrcProblem17IneqCon K L M α ε Rreq E (.inr (.inl k)) = fun z ↦
              E k - ((K : ℝ) * ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inl k) z +
              ((L : ℝ) - (K : ℝ)) * ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inr k) z) :=
            funext fun z ↦ by
              simp [mrcProblem17IneqCon_def, mrc17PilotP_apply, mrc17PayloadP_apply]
          rw [heq17]
          exact ((hp1.add hp2).const_sub (E k)).differentiableAt
        · have heq17 : mrcProblem17IneqCon K L M α ε Rreq E (.inr (.inr (.inl k))) =
              ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inl k) := by
            ext z; simp [mrcProblem17IneqCon_def, mrc17PilotP_apply]
          rw [heq17]
          exact (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inl k)).differentiableAt
        · have heq17 : mrcProblem17IneqCon K L M α ε Rreq E (.inr (.inr (.inr k))) =
              ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inr k) := by
            ext z; simp [mrcProblem17IneqCon_def, mrc17PayloadP_apply]
          rw [heq17]
          exact (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : MrcProblem17VarIdx K ↦ ℝ) (.inr k)).differentiableAt
      have heq20 : mrcProblem20IneqCon K L M α ε Rreq E (.inr (.inr j)) =
          (mrcProblem17IneqCon K L M α ε Rreq E (.inr j)) ∘ mrcTo17 K := by
        ext y; rcases j with k | (k | k) <;>
          simp [mrcProblem20IneqCon_def, mrcProblem17IneqCon_def, mrcTo17_apply]
      rw [heq20, (hdiff17.hasFDerivAt.comp xStar (mrcTo17 K).hasFDerivAt).fderiv]
      simp [zStar, ContinuousLinearMap.comp_apply]
    have hobj17 : fderiv ℝ (mrcProblem17NLP K L M α w ε Rreq E).obj zStar v =
        -∑ k : Fin K, w k * rateDerivFactor K L (ε k)
          (mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k) *
          fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
            mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar v := by
      have hevt : (mrcProblem17NLP K L M α w ε Rreq E).obj =ᶠ[𝓝 zStar]
          fun z ↦ -∑ k : Fin K, w k * effRateAlt K L (ε k)
            (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) := by
        have hall : ∀ᶠ z in 𝓝 zStar, ∀ k : Fin K,
            0 < mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k :=
          Filter.eventually_all.mpr fun k ↦
            (hγDiff k).continuousAt.eventually (Ioi_mem_nhds (hγPos k))
        filter_upwards [hall] with z hz
        simp only [mrcProblem17NLP, weightedSumRate_def, effRateFromSinr_eq_effRateAlt K L _ (hz _)]
      have hterm17 : ∀ k : Fin K, HasFDerivAt (fun z : MrcProblem17VarIdx K → ℝ ↦
          w k * effRateAlt K L (ε k) (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k))
          (w k • (rateDerivFactor K L (ε k)
            (mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k) •
            fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
              mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar)) zStar := fun k ↦ by
        simpa only [Function.comp_def] using
          ((hasDerivAt_effRateAlt (hγPos k)).comp_hasFDerivAt zStar
            (hγDiff k).hasFDerivAt).const_mul (w k)
      have hf17 := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K)))
        fun k _ ↦ hterm17 k).fun_neg
      have heqf : fderiv ℝ (mrcProblem17NLP K L M α w ε Rreq E).obj zStar =
          fderiv ℝ (fun z ↦ -∑ k : Fin K, w k * effRateAlt K L (ε k)
            (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k)) zStar := hevt.fderiv_eq
      change (fderiv ℝ (mrcProblem17NLP K L M α w ε Rreq E).obj zStar) v = _
      rw [heqf, hf17.fderiv]
      simp [smul_smul, mul_assoc]
    have hinl17 : ∀ k : Fin K,
        lam17 (.inl k) * fderiv ℝ (mrcProblem17IneqCon K L M α ε Rreq E (.inl k)) zStar v =
        lam20 (.inr (.inl k)) * fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
          mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar v := fun k ↦ by
      have heq : mrcProblem17IneqCon K L M α ε Rreq E (.inl k) =
          fun z ↦ effRateAlt K L (ε k)
            (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) - Rreq k := funext fun z ↦ rfl
      have hcomp17 : HasFDerivAt (fun z : MrcProblem17VarIdx K → ℝ ↦
          effRateAlt K L (ε k) (mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) - Rreq k)
          (rateDerivFactor K L (ε k)
            (mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k) •
            fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
              mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar) zStar := by
        simpa only [Function.comp_def] using
          ((hasDerivAt_effRateAlt (hγPos k)).comp_hasFDerivAt zStar
            (hγDiff k).hasFDerivAt).sub_const (Rreq k)
      rw [heq, hcomp17.fderiv]
      simp only [lam17, smul_apply, smul_eq_mul]
      field_simp [(hrfPos17 k).ne']
    rw [hobj17, Fintype.sum_sum_type]
    simp_rw [hinl17]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hstat20
    simp_rw [hinl20, hth20, mul_zero, Finset.sum_const_zero, zero_add, hrest20] at hstat20
    have hsum_rest :
        ∑ a₂ : Fin K ⊕ (Fin K ⊕ Fin K),
          lam17 (.inr a₂) * fderiv ℝ (mrcProblem17IneqCon K L M α ε Rreq E (.inr a₂)) zStar v =
        ∑ x : Fin K ⊕ (Fin K ⊕ Fin K),
          lam20 (.inr (.inr x)) *
            fderiv ℝ (mrcProblem17IneqCon K L M α ε Rreq E (.inr x)) zStar v := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases j with k | (k | k) <;> rfl
    have hsum_combine :
        (∑ k : Fin K, w k * rateDerivFactor K L (ε k)
            (mrcEffSinr K M α (mrc17PilotP zStar) (mrc17PayloadP zStar) k) *
            fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
              mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar v) +
          (∑ k : Fin K, lam20 (.inr (.inl k)) *
            fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
              mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar v) =
        ∑ k : Fin K, lam20 (.inl k) *
          fderiv ℝ (fun z : MrcProblem17VarIdx K → ℝ ↦
            mrcEffSinr K M α (mrc17PilotP z) (mrc17PayloadP z) k) zStar v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul]
      congr 1
      change w k * rateDerivFactor K L (ε k)
          (mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k) +
          lam20 (.inr (.inl k)) = lam20 (.inl k)
      rw [← hsat k, hlam_eq k]
    linarith [hsum_rest, hsum_combine, hstat20]
  exact ⟨hsat, μ20, lam17, h17Feas, h17Dual, h17CS, h17Stat⟩

/-- **Cluster-point KKT convergence for Algorithm 1 (`:541-543`)**: every cluster point `xStar`
of `MrcAlgIterates` satisfying `(mrcProblem20NLP ...).HasLICQ xStar` satisfies SINR saturation
`mrcChi xStar k = mrcEffSinr ... k`, is a KKT point of Problem `(26)`, and projects via `mrcTo17`
to a KKT point of Problem `(24)` (`mrcProblem17NLP`). -/
theorem mrcAlgIterates_clusterPt_isKKTPoint_problem17 {K L M : ℕ} {hK : 0 < K} {hKL : K < L}
    {hM : 2 ≤ M} {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    {xStar : MrcVarIdx K → ℝ}
    (hclust : MapClusterPt xStar atTop fun n ↦ mrcPack (χ n) (pP n) (pD n))
    (hlicq : (mrcProblem20NLP K L M α w ε Rreq E).HasLICQ xStar) :
    Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi xStar) (mrcPilotP xStar) (mrcPayloadP xStar) ∧
      Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcPilotP xStar) (mrcPayloadP xStar) ∧
      (∀ k, mrcChi xStar k = mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k) ∧
      (∃ (μ20 : Empty → ℝ) (lam20 : MrcProblem20IneqIdx K → ℝ),
        (mrcProblem20NLP K L M α w ε Rreq E).IsKKTPoint xStar μ20 lam20) ∧
      (∃ (μ17 : Empty → ℝ) (lam17 : MrcProblem17IneqIdx K → ℝ),
        (mrcProblem17NLP K L M α w ε Rreq E).IsKKTPoint (mrcTo17 K xStar) μ17 lam17) ∧
      Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop
        (𝓝 (weightedSumAuxObj K L w ε (mrcChi xStar))) := by
  obtain ⟨h20, h17, htend⟩ := mrcAlgIterates_clusterPt_feasible hw hThresh halg hclust
  obtain ⟨μ20, lam20, hkkt20⟩ :=
    mrcAlgIterates_clusterPt_isKKTPoint_problem20 hw hThresh halg hclust hlicq
  obtain ⟨hsat, μ17, lam17, hkkt17⟩ :=
    isKKTPoint_mrcProblem17_of_mrcProblem20 hKL hM hα hε0 hεHalf hR hw hkkt20
  exact ⟨h20, h17, hsat, ⟨μ20, lam20, hkkt20⟩, ⟨μ17, lam17, hkkt17⟩, htend⟩

/-- **Full Algorithm 1 KKT subsequence convergence theorem (`:541-543`)**: every `MrcAlgIterates`
sequence admits a convergent subsequence `(χ (φ m), pP (φ m), pD (φ m)) → xStar` feasible for
`(26)` and `(24)` whose limit minimizes the self-anchored surrogate and, under LICQ at `xStar`
(guaranteed unconditionally under strict QoS slack via `mrcProblem20NLP_hasLICQ_of_strictRate`),
projects to a KKT point of Problem `(24)` (`mrcProblem17NLP`). -/
theorem mrcAlgIterates_exists_kkt_clusterPt_problem17 {K L M : ℕ} {hK : 0 < K} {hKL : K < L}
    {hM : 2 ≤ M} {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    ∃ (xStar : MrcVarIdx K → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun m ↦ mrcPack (χ (φ m)) (pP (φ m)) (pD (φ m))) atTop (𝓝 xStar) ∧
        Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
          (mrcChi xStar) (mrcPilotP xStar) (mrcPayloadP xStar) ∧
        Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E
          (mrcPilotP xStar) (mrcPayloadP xStar) ∧
        Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop
          (𝓝 (weightedSumAuxObj K L w ε (mrcChi xStar))) ∧
        IsMinOn (mrcSurrogateNLP K L M α w ε Rreq E (mrcChi xStar)).obj
          (mrcProblem20NLP K L M α w ε Rreq E).feasibleSet xStar ∧
        ((mrcProblem20NLP K L M α w ε Rreq E).HasLICQ xStar →
          (∀ k, mrcChi xStar k = mrcEffSinr K M α (mrcPilotP xStar) (mrcPayloadP xStar) k) ∧
          (∃ (μ20 : Empty → ℝ) (lam20 : MrcProblem20IneqIdx K → ℝ),
            (mrcProblem20NLP K L M α w ε Rreq E).IsKKTPoint xStar μ20 lam20) ∧
          (∃ (μ17 : Empty → ℝ) (lam17 : MrcProblem17IneqIdx K → ℝ),
            (mrcProblem17NLP K L M α w ε Rreq E).IsKKTPoint (mrcTo17 K xStar) μ17 lam17)) := by
  obtain ⟨xStar, φ, hmono, htend, h20, h17, hobj⟩ :=
    mrcAlgIterates_exists_subseq_tendsto hw hThresh halg
  have hcl : MapClusterPt xStar atTop fun n ↦ mrcPack (χ n) (pP n) (pD n) :=
    htend.mapClusterPt.of_comp hmono.tendsto_atTop
  refine ⟨xStar, φ, hmono, htend, h20, h17, hobj,
    mrcAlgIterates_clusterPt_isMinOn_surrogate hw hThresh halg hcl, fun hlicq ↦ ?_⟩
  obtain ⟨_, _, hsat, hkkt20, hkkt17, _⟩ :=
    mrcAlgIterates_clusterPt_isKKTPoint_problem17 hw hThresh halg hcl hlicq
  exact ⟨hsat, hkkt20, hkkt17⟩

/-! ### 3. Concrete Non-Vacuity Witness (`K = 2, M = 20, L = 100`) -/

/-- Non-vacuity witness (`K = 2, M = 20, L = 100`): concrete parameters satisfy all standing
hypotheses and the Lemma 3 threshold `(√17 - 3)/4 ≤ reqSinrThreshold`, inhabit `init30GP`
feasibility at `φ = 1` (`1 ≤ φ`), inhabit `mrcSubproblemGP` feasibility at `(χ₀, pP₀, pD₀)`,
admit a feasible Algorithm 1 improvement `(χ₁, pP₁, pD₁)` with strictly larger objective
`weightedSumAuxObj`, and satisfy `(mrcProblem20NLP ...).HasLICQ` on the SINR-saturated point.
-/
theorem witness_mrcSubproblemGP_init30GP_and_step_fin_two :
    ∃ (α w ε Rreq E χ₀ pP₀ pD₀ χ₁ pP₁ pD₁ : Fin 2 → ℝ)
      (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
      (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
      (hR : ∀ k, 0 < Rreq k),
      (∀ k, 0 < w k) ∧
      (∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold 2 100 (ε k) (Rreq k)) ∧
      (init30GP 2 100 20 α ε Rreq E (by norm_num) (by norm_num) (by norm_num)
        hα hE hε0 hεHalf hR).IsFeasible (init30Pack 1 pP₀ pD₀) ∧
      (mrcSubproblemGP 2 100 20 α w ε Rreq E χ₀ (by norm_num) (by norm_num) (by norm_num)
        hα hE hε0 hεHalf hR).IsFeasible (mrcPack χ₀ pP₀ pD₀) ∧
      (mrcSubproblemGP 2 100 20 α w ε Rreq E χ₀ (by norm_num) (by norm_num) (by norm_num)
        hα hE hε0 hεHalf hR).IsFeasible (mrcPack χ₁ pP₁ pD₁) ∧
      weightedSumAuxObj 2 100 w ε χ₀ < weightedSumAuxObj 2 100 w ε χ₁ ∧
      (mrcProblem20NLP 2 100 20 α w ε Rreq E).HasLICQ
        (mrcPack (mrcEffSinr 2 20 α pP₀ pD₀) pP₀ pD₀) := by
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let ε : Fin 2 → ℝ := fun _ ↦ ProbabilityTheory.gaussianQ 1
  let Rreq : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let E : Fin 2 → ℝ := fun _ ↦ 400
  let χ₀ : Fin 2 → ℝ := fun _ ↦ 5
  let pP₀ : Fin 2 → ℝ := fun _ ↦ 1
  let pD₀ : Fin 2 → ℝ := fun _ ↦ 1
  let χ₁ : Fin 2 → ℝ := fun _ ↦ 38 / 7
  let pP₁ : Fin 2 → ℝ := fun _ ↦ 1
  let pD₁ : Fin 2 → ℝ := fun _ ↦ 1
  have hα : ∀ k, 0 < α k := fun _ ↦ by norm_num
  have hE : ∀ k, 0 < E k := fun _ ↦ by norm_num
  have hε0 : ∀ k, 0 < ε k := fun _ ↦ ProbabilityTheory.gaussianQ_pos 1
  have hεHalf : ∀ k, ε k < 1 / 2 := fun _ ↦ by
    simpa [ε, ProbabilityTheory.gaussianQ_zero] using ProbabilityTheory.strictAnti_gaussianQ one_pos
  have hR : ∀ k, 0 < Rreq k := fun _ ↦ by norm_num
  have hw : ∀ k, 0 < w k := fun _ ↦ by norm_num
  have hln2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have h1b : 1 - pilotFraction 2 100 = 49 / 50 := by rw [pilotFraction_def]; norm_num
  have hpen_pos : 0 < penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) :=
    penaltyCoeff_pos (by norm_num) (hε0 0) (hεHalf 0)
  have hpen : penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) < 1 / 9 := by
    rw [penaltyCoeff_def, ProbabilityTheory.stdNormalUpperQuantile_gaussianQ 1, h1b]
    norm_num [show (100 : ℝ) * (49 / 50) = 98 by norm_num]
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (9 : ℝ) ^ 2 < 98)]
  have hreq_le_one : ∀ k, reqSinrThreshold 2 100 (ε k) (Rreq k) ≤ 1 := fun k ↦ by
    refine (effRateFromSinr_ge_iff (by norm_num) (hε0 k) (hεHalf k) (hR k).le one_pos).mp ?_
    rw [effRateFromSinr_eq_effRateAlt 2 100 _ one_pos, effRateAlt_def]
    have hmul : penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) * sqrtDispersion 1 < 1 / 9 :=
      (mul_le_mul_of_nonneg_left (sqrtDispersion_lt_one zero_le_one).le hpen_pos.le).trans_lt
        (by simpa using hpen)
    have hfac : (49 / 50 : ℝ) / (3 / 4) < (1 - pilotFraction 2 100) / Real.log 2 := by
      rw [h1b]; exact div_lt_div_of_pos_left (by norm_num) (Real.log_pos one_lt_two) hln2_lt
    have hsub : 5 / 9 < Real.log (1 + 1) - penaltyCoeff 2 100 (ε k) * sqrtDispersion 1 := by
      norm_num
      change 5 / 9 < Real.log 2 - penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) *
        sqrtDispersion 1
      linarith
    have hprod := mul_lt_mul' hfac.le hsub (by positivity) (lt_trans (by norm_num) hfac)
    have hnum : (1 / 2 : ℝ) ≤ (49 / 50) / (3 / 4) * (5 / 9) := by norm_num
    exact hnum.trans hprod.le
  have hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold 2 100 (ε k) (Rreq k) := fun k ↦ by
    have h17 : Real.sqrt 17 < 13 / 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h13_gt : effRateFromSinr 2 100 (ε k) (1 / 3) < Rreq k := by
      rw [effRateFromSinr_eq_effRateAlt 2 100 _ (by norm_num), effRateAlt_def]
      have hlog43 : Real.log (1 + 1 / 3) ≤ 1 / 3 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 3 by norm_num)]
      have hsub : Real.log (1 + 1 / 3) - penaltyCoeff 2 100 (ε k) * sqrtDispersion (1 / 3) ≤
          1 / 3 := by
        have := mul_nonneg hpen_pos.le (sqrtDispersion_nonneg (1 / 3 : ℝ)); linarith
      have hfac : (1 - pilotFraction 2 100) / Real.log 2 < (49 / 50) / (2 / 3) := by
        rw [h1b]; exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hln2_gt
      have hpos_fac : 0 ≤ (1 - pilotFraction 2 100) / Real.log 2 := by rw [h1b]; positivity
      have hm1 := mul_le_mul_of_nonneg_left hsub hpos_fac
      have hm2 := mul_lt_mul_of_pos_right hfac (by norm_num : (0 : ℝ) < 1 / 3)
      have h49 : (49 / 50 : ℝ) / (2 / 3) * (1 / 3) < 1 / 2 := by norm_num
      change (1 - pilotFraction 2 100) / Real.log 2 *
        (Real.log (1 + 1 / 3) - penaltyCoeff 2 100 (ε k) * sqrtDispersion (1 / 3)) < 1 / 2
      linarith
    have hlt_th : (1 / 3 : ℝ) < reqSinrThreshold 2 100 (ε k) (Rreq k) := by
      by_contra hle; push Not at hle
      linarith [(effRateFromSinr_ge_iff (by norm_num) (hε0 k) (hεHalf k) (hR k).le
        (by norm_num : (0 : ℝ) < 1 / 3)).mpr hle]
    linarith
  have hmrc_val : ∀ k : Fin 2, mrcEffSinr 2 20 α pP₀ pD₀ k = 38 / 7 := fun k ↦ by
    fin_cases k <;>
      · simp only [mrcEffSinr_def, pilotEstVar_def, pilotErrVar_def, α, pP₀, pD₀]
        norm_num [Fin.sum_univ_two]
  have hbud0 : EnergyBudgetFeasible 2 100 E pP₀ pD₀ :=
    (energyBudgetFeasible_iff 2 100 E pP₀ pD₀).mpr
      ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num [E, pP₀, pD₀]⟩
  have hinit0 :
      (init30GP 2 100 20 α ε Rreq E (by norm_num) (by norm_num) (by norm_num)
        hα hE hε0 hεHalf hR).IsFeasible (init30Pack 1 pP₀ pD₀) := by
    refine (init30GP_isFeasible_iff (K := 2) (L := 100) (M := 20)
      (by norm_num) (by norm_num) (by norm_num) hα hE hε0 hεHalf hR).mpr
      ⟨one_pos, (init30Feasible_iff 2 100 (mrcEffSinr 2 20 α) ε Rreq E 1 pP₀ pD₀).mpr
        ⟨zero_le_one, hbud0, fun k ↦ ?_⟩⟩
    rw [one_mul, hmrc_val k]
    exact (hreq_le_one k).trans (by norm_num)
  have hfeas0 :
      (mrcSubproblemGP 2 100 20 α w ε Rreq E χ₀ (by norm_num) (by norm_num) (by norm_num)
        hα hE hε0 hεHalf hR).IsFeasible (mrcPack χ₀ pP₀ pD₀) := by
    refine (mrcSubproblemGP_isFeasible_iff (K := 2) (L := 100) (M := 20)
      (by norm_num) (by norm_num) (by norm_num) hα hE hε0 hεHalf hR).mpr
      ((problem20Feasible_iff 2 100 (mrcEffSinr 2 20 α) ε Rreq E χ₀ pP₀ pD₀).mpr
        ⟨hbud0, fun k ↦ by rw [hmrc_val k]; norm_num [χ₀],
          fun k ↦ (hreq_le_one k).trans (by norm_num [χ₀])⟩)
  have hfeas1 :
      (mrcSubproblemGP 2 100 20 α w ε Rreq E χ₀ (by norm_num) (by norm_num) (by norm_num)
        hα hE hε0 hεHalf hR).IsFeasible (mrcPack χ₁ pP₁ pD₁) := by
    refine (mrcSubproblemGP_isFeasible_iff (K := 2) (L := 100) (M := 20)
      (by norm_num) (by norm_num) (by norm_num) hα hE hε0 hεHalf hR).mpr
      ((problem20Feasible_iff 2 100 (mrcEffSinr 2 20 α) ε Rreq E χ₁ pP₁ pD₁).mpr
        ⟨hbud0, fun k ↦ by rw [show pP₁ = pP₀ from rfl, show pD₁ = pD₀ from rfl, hmrc_val k],
          fun k ↦ (hreq_le_one k).trans (by norm_num [χ₁])⟩)
  have hobj_lt : weightedSumAuxObj 2 100 w ε χ₀ < weightedSumAuxObj 2 100 w ε χ₁ := by
    have hm := strictMonoOn_effRateAlt (K := 2) (L := 100) (by norm_num) (hε0 0) (hεHalf 0)
    have hmem0 : (5 : ℝ) ∈ Set.Ici (rateThresholdInv (penaltyCoeff 2 100 (ε 0)))⁻¹ :=
      (reqSinrThreshold_ge_inv_rateThresholdInv (by norm_num) (hε0 0) (hεHalf 0) (hR 0).le).trans
        ((hreq_le_one 0).trans (by norm_num))
    have hlt_rate := hm hmem0 (hmem0.trans (by norm_num)) (by norm_num : (5 : ℝ) < 38 / 7)
    rw [weightedSumAuxObj_eq_sum_effRateAlt, weightedSumAuxObj_eq_sum_effRateAlt,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [w, χ₀, χ₁]
    linarith
  have hlicq_sat : (mrcProblem20NLP 2 100 20 α w ε Rreq E).HasLICQ
      (mrcPack (mrcEffSinr 2 20 α pP₀ pD₀) pP₀ pD₀) := by
    refine mrcProblem20NLP_hasLICQ_of_strictRate (by norm_num) (by norm_num) hα hε0 hεHalf hR ?_
      fun k ↦ by
        simp only [mrcPilotP_mrcPack, mrcPayloadP_mrcPack, hmrc_val k]
        linarith [hreq_le_one k]
    rw [mrcProblem20NLP_isFeasible_iff, mrcChi_mrcPack, mrcPilotP_mrcPack, mrcPayloadP_mrcPack,
      problem20Feasible_iff]
    exact ⟨hbud0, fun _ ↦ le_rfl, fun k ↦ by rw [hmrc_val k]; linarith [hreq_le_one k]⟩
  exact ⟨α, w, ε, Rreq, E, χ₀, pP₀, pD₀, χ₁, pP₁, pD₁, hα, hE, hε0, hεHalf, hR,
    hw, hThresh, hinit0, hfeas0, hfeas1, hobj_lt, hlicq_sat⟩

end Papers.arxiv_1912_12438

end
