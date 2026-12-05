module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel LeJeune, Richard G. Baraniuk,
   Reinhard Heckel, "Adaptive Estimation for Approximate k-Nearest-Neighbor Computations",
   arXiv:1902.09465, https://arxiv.org/abs/1902.09465. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BinaryKL
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1902_09465.Defs

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Basic
import Papers.arxiv_1902_09465.BinaryKLBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bandit Change-of-Measure Inequality (Lemma 7) and Fixed-Schedule Coupling

This module formalizes randomized adaptive bandit algorithms, proves Lemma 7
(`lem:changemeasure`, Kaufmann, Cappé, and Garivier 2016, Lemma 1, `main.tex:736-746`) of LeJeune,
Baraniuk, and Heckel (`arXiv:1902.09465`), and establishes an exact infinite-product coupling for
deterministic fixed-schedule stopping-time bandit algorithms.

All results are proved under standard Lean axioms using Mathlib's `InformationTheory.klDiv`,
data processing (`InformationTheory.klDiv_map_le`, `InformationTheory.klDiv_comp_right_le`),
TauCeti's chain rule (`TauCeti.klDiv_compProd_eq_add_lintegral`), and CslibFrontier's
`Cslib.Probability.binaryKL`.

## Main definitions

* `Papers.arxiv_1902_09465.BanditAlgorithm`: general randomized adaptive `n`-arm bandit
  algorithm outputting a subset of `Fin n` upon stopping.
* `Papers.arxiv_1902_09465.BanditAlgorithm.expectedPulls`: expected number of pulls `𝔼_ν[N_i]`
  of arm `i` up to the stopping time.
* `Papers.arxiv_1902_09465.BanditAlgorithm.expectedSamples`: expected total samples `𝔼_ν[ξ]`.
* `Papers.arxiv_1902_09465.BanditAlgorithm.outputProb`: probability of an output-set event upon
  termination.
* `Papers.arxiv_1902_09465.BanditAlgorithm.IsApproxKNNCorrect`: `(h, δ)`-correctness on a
  bandit instance with distances `d` (`main.tex:516-520`).
* `Papers.arxiv_1902_09465.detBanditAlg`: deterministic fixed-schedule stopping-time bandit
  algorithm.

## Main results

* `Papers.arxiv_1902_09465.lemma_changemeasure`: Lemma 7 (`lem:changemeasure`,
  `main.tex:736-746`).
* `Papers.arxiv_1902_09465.detBanditAlg_outputProb`: exact infinite-product output probability.
* `Papers.arxiv_1902_09465.detBanditAlg_expectedSamples_eq`: exact expected sample complexity.
-/

public section

namespace Papers.arxiv_1902_09465

open Finset MeasureTheory ProbabilityTheory InformationTheory Real Cslib.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Subset Masks, Bandit Algorithms, and Horizon Transitions -/

/-- Bitmask representation of a subset of `Fin n` with canonical product measurable space. -/
abbrev SubsetMask (n : ℕ) : Type := Fin n → Bool

/-- Convert a `SubsetMask n` to its corresponding `Finset (Fin n)`. -/
def maskToFinset {n : ℕ} (b : SubsetMask n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ b i = true

/-- Convert a `Finset (Fin n)` to its indicator `SubsetMask n`. -/
def finsetToMask {n : ℕ} (S : Finset (Fin n)) : SubsetMask n :=
  fun i ↦ decide (i ∈ S)

/-- Membership characterization for `maskToFinset`. -/
theorem mem_maskToFinset_iff {n : ℕ} {b : SubsetMask n} {i : Fin n} :
    i ∈ maskToFinset b ↔ b i = true := by
  rw [maskToFinset]
  simp

/-- Round-trip identity `maskToFinset (finsetToMask S) = S`. -/
theorem maskToFinset_finsetToMask {n : ℕ} (S : Finset (Fin n)) :
    maskToFinset (finsetToMask S) = S := by
  ext i
  rw [mem_maskToFinset_iff, finsetToMask]
  simp

/-- Round-trip identity `finsetToMask (maskToFinset b) = b`. -/
theorem finsetToMask_maskToFinset {n : ℕ} (b : SubsetMask n) :
    finsetToMask (maskToFinset b) = b := by
  funext i
  rw [finsetToMask]
  simp [mem_maskToFinset_iff]

/-- Length-`t` bandit history of `(arm, reward)` pairs. -/
abbrev BanditHist (n t : ℕ) : Type := Fin t → Fin n × ℝ

/-- Action at step `t`: either stop and emit a subset mask (`Sum.inl b`), or pull arm `i`
(`Sum.inr i`). -/
abbrev BanditAction (n : ℕ) : Type := SubsetMask n ⊕ Fin n

/-- General randomized adaptive `n`-arm bandit algorithm (`main.tex:516-520, 736-746`):
at each step `t`, a Markov kernel `policy t` maps the length-`t` history to either a stopping
decision with output set (`Sum.inl b`) or the next arm to sample (`Sum.inr i`). -/
structure BanditAlgorithm (n : ℕ) where
  /-- Randomized policy kernel at step `t`. -/
  policy : ∀ t : ℕ, Kernel (BanditHist n t) (BanditAction n)
  /-- Each policy kernel is a Markov kernel. -/
  isMarkov : ∀ t : ℕ, IsMarkovKernel (policy t)

/-- Terminated transcript before horizon `t`: stopping time `s < t`, history of length `s`, and
output subset mask. -/
abbrev StoppedTranscript (n t : ℕ) : Type :=
  (Σ s : Fin t, BanditHist n s.1) × SubsetMask n

/-- Horizon-`t` execution state: either still running (`Sum.inl h`) or already stopped at some
time `s < t` (`Sum.inr st`). -/
abbrev HorizonState (n t : ℕ) : Type :=
  BanditHist n t ⊕ StoppedTranscript n t

/-- Post-policy, pre-reward state at step `t`: either stopped at some `s ≤ t` (`Sum.inl st`) or
continuing by pulling arm `i` (`Sum.inr (h, i)`). -/
abbrev PreRewardState (n t : ℕ) : Type :=
  StoppedTranscript n (t + 1) ⊕ (BanditHist n t × Fin n)

/-- Combine two kernels on a sum type via `Sum.elim`. -/
private def sumElimKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ₁ : Kernel α γ) (κ₂ : Kernel β γ) : Kernel (α ⊕ β) γ where
  toFun := Sum.elim κ₁ κ₂
  measurable' := κ₁.measurable.sumElim κ₂.measurable

private theorem sumElimKernel_inl {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ₁ : Kernel α γ) (κ₂ : Kernel β γ) (a : α) :
    sumElimKernel κ₁ κ₂ (Sum.inl a) = κ₁ a := rfl

private theorem sumElimKernel_inr {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ₁ : Kernel α γ) (κ₂ : Kernel β γ) (b : β) :
    sumElimKernel κ₁ κ₂ (Sum.inr b) = κ₂ b := rfl

private theorem isMarkovKernel_sumElimKernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (κ₁ : Kernel α γ) (κ₂ : Kernel β γ)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (sumElimKernel κ₁ κ₂) := by
  refine ⟨fun x ↦ ?_⟩
  cases x with
  | inl a => rw [sumElimKernel_inl]; exact IsMarkovKernel.isProbabilityMeasure a
  | inr b => rw [sumElimKernel_inr]; exact IsMarkovKernel.isProbabilityMeasure b

/-- Embed a transcript stopped before `t` into one stopped before `t + 1`. -/
private def liftStopped {n t : ℕ} (st : StoppedTranscript n t) : StoppedTranscript n (t + 1) :=
  (⟨st.1.1.castSucc, st.1.2⟩, st.2)

private theorem measurable_liftStopped {n t : ℕ} :
    Measurable (@liftStopped n t) := by
  refine Measurable.prodMk ?_ measurable_snd
  have h1 : Measurable (fun p : Σ s : Fin t, BanditHist n s.1 ↦
      (⟨p.1.castSucc, p.2⟩ : Σ s : Fin (t + 1), BanditHist n s.1)) := by
    intro A hA
    exact MeasurableSpace.measurableSet_iInf.mpr fun s ↦
      MeasurableSpace.measurableSet_iInf.mp hA s.castSucc
  exact h1.comp measurable_fst

/-- Map a `(history, action)` pair at step `t` into `PreRewardState n t`. -/
private def applyAction {n t : ℕ} (p : BanditHist n t × BanditAction n) :
    PreRewardState n t :=
  match p.2 with
  | Sum.inl b => Sum.inl (⟨⟨t, Nat.lt_succ_self t⟩, p.1⟩, b)
  | Sum.inr i => Sum.inr (p.1, i)

private theorem measurable_applyAction {n t : ℕ} :
    Measurable (@applyAction n t) := by
  let post : (BanditHist n t × SubsetMask n) ⊕ (BanditHist n t × Fin n) → PreRewardState n t :=
    Sum.elim
      (fun p : BanditHist n t × SubsetMask n ↦
        (Sum.inl (⟨⟨t, Nat.lt_succ_self t⟩, p.1⟩, p.2) : PreRewardState n t))
      (fun p : BanditHist n t × Fin n ↦ (Sum.inr p : PreRewardState n t))
  have hmk : Measurable (fun h : BanditHist n t ↦
      (⟨⟨t, Nat.lt_succ_self t⟩, h⟩ : Σ s : Fin (t + 1), BanditHist n s.1)) :=
    fun A hA ↦ MeasurableSpace.measurableSet_iInf.mp hA ⟨t, Nat.lt_succ_self t⟩
  have hpost : Measurable post := by
    refine Measurable.sumElim ?_ measurable_inr
    exact measurable_inl.comp ((hmk.comp measurable_fst).prodMk measurable_snd)
  have hcomp : (@applyAction n t) =
      post ∘ MeasurableEquiv.prodSumDistrib (BanditHist n t) (SubsetMask n) (Fin n) := by
    funext ⟨h, a⟩; cases a <;> rfl
  rw [hcomp]
  exact hpost.comp (MeasurableEquiv.prodSumDistrib _ _ _).measurable

/-- Policy-only Markov kernel from `HorizonState n t` to `PreRewardState n t` (independent of the
bandit instance `ν`). -/
private noncomputable def policyStepKernel {n : ℕ} (A : BanditAlgorithm n) (t : ℕ) :
    Kernel (HorizonState n t) (PreRewardState n t) :=
  sumElimKernel
    ((Kernel.deterministic id measurable_id ×ₖ A.policy t).map applyAction)
    (Kernel.deterministic (fun st ↦ Sum.inl (liftStopped st))
      (measurable_inl.comp measurable_liftStopped))

private theorem isMarkovKernel_policyStepKernel {n : ℕ} (A : BanditAlgorithm n) (t : ℕ) :
    IsMarkovKernel (policyStepKernel A t) := by
  have := A.isMarkov t
  have h1 :
      IsMarkovKernel ((Kernel.deterministic id measurable_id ×ₖ A.policy t).map applyAction) :=
    Kernel.IsMarkovKernel.map _ measurable_applyAction
  exact isMarkovKernel_sumElimKernel _ _

/-- Reward-only Markov kernel from `PreRewardState n t` to `ℝ`: draws from `ν i` when pulling
arm `i`, and emits deterministic dummy `0` when already stopped. -/
private noncomputable def rewardKernel {n : ℕ} (ν : Fin n → Measure ℝ) (t : ℕ) :
    Kernel (PreRewardState n t) ℝ :=
  sumElimKernel
    (Kernel.const (StoppedTranscript n (t + 1)) (Measure.dirac (0 : ℝ)))
    (Kernel.comap ⟨ν, measurable_of_countable _⟩ Prod.snd measurable_snd)

private theorem isMarkovKernel_rewardKernel {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (t : ℕ) :
    IsMarkovKernel (rewardKernel ν t) := by
  have hfin : IsMarkovKernel (⟨ν, measurable_of_countable _⟩ : Kernel (Fin n) ℝ) :=
    ⟨fun i ↦ inferInstance⟩
  exact isMarkovKernel_sumElimKernel _ _

/-- Append a newly observed `(arm, reward)` pair to a length-`t` history. -/
private def appendSample {n t : ℕ} (h : BanditHist n t) (i : Fin n) (y : ℝ) :
    BanditHist n (t + 1) :=
  fun r ↦ if hr : r.1 < t then h ⟨r.1, hr⟩ else (i, y)

/-- Merge the pre-reward state and observed reward into the next `HorizonState n (t + 1)`. -/
private def mergeReward {n t : ℕ} (p : PreRewardState n t × ℝ) : HorizonState n (t + 1) :=
  match p.1 with
  | Sum.inl st => Sum.inr st
  | Sum.inr (h, i) => Sum.inl (appendSample h i p.2)

private theorem measurable_mergeReward {n t : ℕ} : Measurable (@mergeReward n t) := by
  let post : (StoppedTranscript n (t + 1) × ℝ) ⊕ ((BanditHist n t × Fin n) × ℝ) →
      HorizonState n (t + 1) :=
    Sum.elim
      (fun p : StoppedTranscript n (t + 1) × ℝ ↦ (Sum.inr p.1 : HorizonState n (t + 1)))
      (fun p : (BanditHist n t × Fin n) × ℝ ↦
        (Sum.inl (appendSample p.1.1 p.1.2 p.2) : HorizonState n (t + 1)))
  have hpost : Measurable post := by
    refine Measurable.sumElim (measurable_inr.comp measurable_fst) ?_
    refine measurable_inl.comp (Measurable.of_eval fun r ↦ ?_)
    dsimp only [appendSample]
    split_ifs with hr
    · exact (measurable_pi_apply (⟨r.1, hr⟩ : Fin t)).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hcomp : (@mergeReward n t) =
      post ∘ MeasurableEquiv.sumProdDistrib (StoppedTranscript n (t + 1))
        (BanditHist n t × Fin n) ℝ := by
    funext ⟨x, y⟩; cases x <;> rfl
  rw [hcomp]
  exact hpost.comp (MeasurableEquiv.sumProdDistrib _ _ _).measurable

/-- Horizon-`t` state distribution of algorithm `A` interacting with bandit instance `ν`. -/
noncomputable def BanditAlgorithm.stateMeasure {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) : ∀ t : ℕ, Measure (HorizonState n t)
  | 0 => Measure.dirac (Sum.inl Fin.elim0)
  | t + 1 =>
    (((policyStepKernel A t) ∘ₘ (A.stateMeasure ν t)) ⊗ₘ rewardKernel ν t).map mergeReward

/-- Post-policy, pre-reward distribution of `A` at step `t` under `ν`. -/
noncomputable def BanditAlgorithm.preMeasure {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (t : ℕ) : Measure (PreRewardState n t) :=
  (policyStepKernel A t) ∘ₘ (A.stateMeasure ν t)

/-- `stateMeasure` is a probability measure at every horizon `t`. -/
theorem BanditAlgorithm.isProbabilityMeasure_stateMeasure {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (t : ℕ) :
    IsProbabilityMeasure (A.stateMeasure ν t) := by
  induction t with
  | zero =>
    rw [BanditAlgorithm.stateMeasure]
    infer_instance
  | succ t ih =>
    rw [BanditAlgorithm.stateMeasure]
    have := isMarkovKernel_policyStepKernel A t
    have := isMarkovKernel_rewardKernel ν t
    exact (Measure.isProbabilityMeasure_map_iff measurable_mergeReward.aemeasurable).mpr
      inferInstance

/-- `preMeasure` is a probability measure at every step `t`. -/
theorem BanditAlgorithm.isProbabilityMeasure_preMeasure {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (t : ℕ) :
    IsProbabilityMeasure (A.preMeasure ν t) := by
  have := A.isProbabilityMeasure_stateMeasure ν t
  have := isMarkovKernel_policyStepKernel A t
  rw [BanditAlgorithm.preMeasure]
  infer_instance

/-- Extract the arm chosen at step `t` (`Fin.last n` if already stopped, `i.castSucc` if pulling
arm `i`). -/
private def chosenArm {n t : ℕ} : PreRewardState n t → Fin (n + 1)
  | Sum.inl _ => Fin.last n
  | Sum.inr (_, i) => i.castSucc

private theorem measurable_chosenArm {n t : ℕ} : Measurable (@chosenArm n t) :=
  measurable_const.sumElim ((measurable_of_countable _).comp measurable_snd)

/-- Probability that algorithm `A` pulls arm `i` at step `t` under bandit `ν`. -/
noncomputable def BanditAlgorithm.pullProb {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (t : ℕ) (i : Fin n) : ℝ≥0∞ :=
  A.preMeasure ν t (chosenArm ⁻¹' {i.castSucc})

/-- Expected number of pulls `𝔼_ν[N_i]` of arm `i` by algorithm `A` under bandit `ν`
(`main.tex:740`). -/
noncomputable def BanditAlgorithm.expectedPulls {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (i : Fin n) : ℝ≥0∞ :=
  ∑' t : ℕ, A.pullProb ν t i

/-- Expected total number of arm pulls `𝔼_ν[ξ] = ∑_i 𝔼_ν[N_i]` by algorithm `A` under `ν`
(`main.tex:524`). -/
noncomputable def BanditAlgorithm.expectedSamples {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, A.expectedPulls ν i

/-- Sum-over-arms formula for `expectedSamples`. -/
theorem BanditAlgorithm.expectedSamples_eq_sum {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) :
    A.expectedSamples ν = ∑ i : Fin n, A.expectedPulls ν i := by
  rw [BanditAlgorithm.expectedSamples]

/-- Stopped-with-output-in-`E` event at horizon `T`. -/
private def outputEventSetAt {n T : ℕ} (E : Set (Finset (Fin n))) : Set (HorizonState n T) :=
  {x | Sum.elim (fun _ ↦ False) (fun st ↦ maskToFinset st.2 ∈ E) x}

/-- Probability that `A` has stopped strictly before step `T` with an output set in `E`. -/
noncomputable def BanditAlgorithm.outputEventProbAt {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (T : ℕ) (E : Set (Finset (Fin n))) : ℝ≥0∞ :=
  A.stateMeasure ν T (outputEventSetAt E)

/-- Termination probability that `A` stops with an output set in `E`:
`P_ν(Ŝ ∈ E) = sup_T P_ν(ξ < T ∧ Ŝ ∈ E)`. -/
noncomputable def BanditAlgorithm.outputProb {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (E : Set (Finset (Fin n))) : ℝ≥0∞ :=
  ⨆ T : ℕ, A.outputEventProbAt ν T E

/-- Supremum formula for `outputProb`. -/
theorem BanditAlgorithm.outputProb_eq_iSup {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (E : Set (Finset (Fin n))) :
    A.outputProb ν E = ⨆ T : ℕ, A.outputEventProbAt ν T E := by
  rw [BanditAlgorithm.outputProb]

/-- Monotonicity of `outputProb` with respect to set inclusion. -/
theorem BanditAlgorithm.outputProb_mono {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) {E F : Set (Finset (Fin n))} (hEF : E ⊆ F) :
    A.outputProb ν E ≤ A.outputProb ν F := by
  rw [BanditAlgorithm.outputProb, BanditAlgorithm.outputProb]
  refine iSup_mono fun T ↦ measure_mono fun x hx ↦ ?_
  cases x with
  | inl _ => exact hx
  | inr st => exact hEF hx

/-- Algorithm `A` terminates almost surely under bandit `ν`. -/
def BanditAlgorithm.TerminatesAS {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) : Prop :=
  A.outputProb ν Set.univ = 1

/-- `(h, δ)`-correctness of algorithm `A` on a bandit instance `ν` with true distances `d`
(`main.tex:516-520`): `A` terminates almost surely and outputs a size-`(k + h)` set containing a
valid `k`-NN set with probability at least `1 - δ`. -/
def BanditAlgorithm.IsApproxKNNCorrect {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (d : Fin n → ℝ) (k h : ℕ) (δ : ℝ) : Prop :=
  A.TerminatesAS ν ∧
    ENNReal.ofReal (1 - δ) ≤ A.outputProb ν
      {S : Finset (Fin n) | S.card = k + h ∧ ∃ Sstar, IsKNearestNeighbors d k Sstar ∧ Sstar ⊆ S}

/-- Characterization of `IsApproxKNNCorrect`. -/
theorem BanditAlgorithm.isApproxKNNCorrect_iff {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) (d : Fin n → ℝ) (k h : ℕ) (δ : ℝ) :
    A.IsApproxKNNCorrect ν d k h δ ↔
      A.TerminatesAS ν ∧
        ENNReal.ofReal (1 - δ) ≤ A.outputProb ν
          {S : Finset (Fin n) |
            S.card = k + h ∧ ∃ Sstar, IsKNearestNeighbors d k Sstar ∧ Sstar ⊆ S} := by
  rw [BanditAlgorithm.IsApproxKNNCorrect]

/-! ### 2. Monotonicity of Output-Event Probabilities -/

private theorem measurableSet_outputEventAt {n T : ℕ} (E : Set (Finset (Fin n))) :
    MeasurableSet (@outputEventSetAt n T E) := by
  classical
  let ind : HorizonState n T → Bool :=
    Sum.elim (fun _ ↦ false) ((fun b : SubsetMask n ↦ decide (maskToFinset b ∈ E)) ∘ Prod.snd)
  have hind : Measurable ind :=
    measurable_const.sumElim ((measurable_of_countable _).comp measurable_snd)
  have heq : @outputEventSetAt n T E = ind ⁻¹' {true} := by
    ext x; cases x <;> simp [outputEventSetAt, ind]
  rw [heq]
  exact hind (measurableSet_singleton true)

/-- `outputEventProbAt` is nondecreasing in the horizon `T`. -/
theorem BanditAlgorithm.outputEventProbAt_mono {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (E : Set (Finset (Fin n))) :
    Monotone fun T : ℕ ↦ A.outputEventProbAt ν T E := by
  classical
  refine monotone_nat_of_le_succ fun T ↦ ?_
  have := A.isProbabilityMeasure_stateMeasure ν T
  have := A.isProbabilityMeasure_preMeasure ν T
  have := isMarkovKernel_policyStepKernel A T
  have := isMarkovKernel_rewardKernel ν T
  let sPre : Set (PreRewardState n T) :=
    {x | Sum.elim (fun st ↦ maskToFinset st.2 ∈ E) (fun _ ↦ False) x}
  have hsPre : MeasurableSet sPre := by
    let ind : PreRewardState n T → Bool :=
      Sum.elim ((fun b : SubsetMask n ↦ decide (maskToFinset b ∈ E)) ∘ Prod.snd) (fun _ ↦ false)
    have hind : Measurable ind :=
      ((measurable_of_countable _).comp measurable_snd).sumElim measurable_const
    have heq : sPre = ind ⁻¹' {true} := by
      ext x; cases x <;> simp [sPre, ind]
    rw [heq]
    exact hind (measurableSet_singleton true)
  have hpre_eq : mergeReward ⁻¹' (@outputEventSetAt n (T + 1) E) = sPre ×ˢ Set.univ := by
    ext ⟨x, y⟩
    cases x with
    | inl st => simp [outputEventSetAt, sPre, mergeReward]
    | inr hi => simp [outputEventSetAt, sPre, mergeReward]
  rw [BanditAlgorithm.outputEventProbAt, BanditAlgorithm.outputEventProbAt]
  rw [BanditAlgorithm.stateMeasure, Measure.map_apply measurable_mergeReward
    (measurableSet_outputEventAt E), hpre_eq, Measure.compProd_apply_prod hsPre MeasurableSet.univ]
  have hinner : ∀ x, rewardKernel ν T x Set.univ = 1 := fun x ↦ measure_univ
  simp_rw [hinner, lintegral_one, Measure.restrict_apply_univ]
  rw [Measure.bind_apply hsPre (policyStepKernel A T).measurable.aemeasurable]
  calc A.stateMeasure ν T (outputEventSetAt E)
      = ∫⁻ x in outputEventSetAt E, (1 : ℝ≥0∞) ∂(A.stateMeasure ν T) := by
          rw [lintegral_one, Measure.restrict_apply_univ]
    _ = ∫⁻ x in outputEventSetAt E, policyStepKernel A T x sPre ∂(A.stateMeasure ν T) := by
          refine setLIntegral_congr_fun (measurableSet_outputEventAt E) (fun x hx ↦ ?_)
          cases x with
          | inl _ => exact False.elim hx
          | inr st =>
            dsimp only [policyStepKernel]
            rw [sumElimKernel_inr, Kernel.deterministic_apply' _ _ hsPre,
              Set.indicator_of_mem]
            exact hx
    _ ≤ ∫⁻ x, policyStepKernel A T x sPre ∂(A.stateMeasure ν T) :=
          setLIntegral_le_lintegral _ _

/-- `outputProb` is bounded by `1`. -/
theorem BanditAlgorithm.outputProb_le_one {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (E : Set (Finset (Fin n))) :
    A.outputProb ν E ≤ 1 := by
  refine iSup_le fun T ↦ ?_
  have := A.isProbabilityMeasure_stateMeasure ν T
  exact prob_le_one

/-- Disjoint output-set events have termination probabilities summing to at most `1`. -/
theorem BanditAlgorithm.outputProb_add_le_one_of_disjoint {n : ℕ} (A : BanditAlgorithm n)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {E F : Set (Finset (Fin n))} (hdisj : Disjoint E F) :
    A.outputProb ν E + A.outputProb ν F ≤ 1 := by
  have hfin : ∀ T₁ T₂ : ℕ, A.outputEventProbAt ν T₁ E + A.outputEventProbAt ν T₂ F ≤ 1 := by
    intro T₁ T₂
    set T := max T₁ T₂
    have h1 := A.outputEventProbAt_mono ν E (le_max_left T₁ T₂)
    have h2 := A.outputEventProbAt_mono ν F (le_max_right T₁ T₂)
    refine (add_le_add h1 h2).trans ?_
    have := A.isProbabilityMeasure_stateMeasure ν (max T₁ T₂)
    simp only [BanditAlgorithm.outputEventProbAt]
    have hd : Disjoint (@outputEventSetAt n (max T₁ T₂) E) (@outputEventSetAt n (max T₁ T₂) F) := by
      rw [Set.disjoint_left]
      intro x hxE hxF
      cases x with
      | inl _ => exact hxE
      | inr st => exact Set.disjoint_left.mp hdisj hxE hxF
    rw [← measure_union hd (measurableSet_outputEventAt F)]
    exact prob_le_one
  rw [BanditAlgorithm.outputProb, BanditAlgorithm.outputProb, ENNReal.iSup_add, iSup_le_iff]
  intro T₁
  rw [ENNReal.add_iSup, iSup_le_iff]
  intro T₂
  exact hfin T₁ T₂

/-! ### 3. Finite-Horizon KL Decomposition and Bernoulli KL Identity -/

/-- Exact one-step conditional KL identity:
`∫⁻ x, klDiv (rewardKernel ν t x) (rewardKernel ν' t x) ∂(preMeasure) = ∑ i, pullProb * klDiv`. -/
private theorem lintegral_klDiv_rewardKernel {n : ℕ} (A : BanditAlgorithm n)
    (ν ν' : Fin n → Measure ℝ) (t : ℕ) :
    ∫⁻ x, klDiv (rewardKernel ν t x) (rewardKernel ν' t x) ∂(A.preMeasure ν t) =
      ∑ i : Fin n, A.pullProb ν t i * klDiv (ν i) (ν' i) := by
  have hpt : ∀ x : PreRewardState n t,
      klDiv (rewardKernel ν t x) (rewardKernel ν' t x) =
        ∑ i : Fin n, (chosenArm ⁻¹' {i.castSucc}).indicator (fun _ ↦ klDiv (ν i) (ν' i)) x := by
    intro x
    cases x with
    | inl st =>
      have h0 : klDiv (rewardKernel ν t (Sum.inl st)) (rewardKernel ν' t (Sum.inl st)) = 0 := by
        dsimp only [rewardKernel]
        rw [sumElimKernel_inl, sumElimKernel_inl, Kernel.const_apply, klDiv_self]
      rw [h0, eq_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, chosenArm]
      exact (Fin.castSucc_ne_last i).symm
    | inr hi =>
      rcases hi with ⟨h, j⟩
      have hkl : klDiv (rewardKernel ν t (Sum.inr (h, j))) (rewardKernel ν' t (Sum.inr (h, j))) =
          klDiv (ν j) (ν' j) := by
        dsimp only [rewardKernel]
        rw [sumElimKernel_inr, sumElimKernel_inr, Kernel.comap_apply, Kernel.comap_apply]
        rfl
      rw [hkl, eq_comm, Finset.sum_eq_single j]
      · rw [Set.indicator_of_mem]
        simp [chosenArm]
      · intro i _ hij
        rw [Set.indicator_of_notMem]
        simp [chosenArm, hij.symm]
      · intro hj; exact absurd (mem_univ j) hj
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun i _ ↦
    measurable_const.indicator (measurable_chosenArm (measurableSet_singleton _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator_const (measurable_chosenArm (measurableSet_singleton _)),
    mul_comm, BanditAlgorithm.pullProb]

/-- Finite-horizon KL upper bound (`T` steps):
`klDiv (stateMeasure ν T) (stateMeasure ν' T) ≤ ∑ i, expectedPulls ν i * klDiv (ν i) (ν' i)`. -/
theorem BanditAlgorithm.klDiv_stateMeasure_le {n : ℕ} (A : BanditAlgorithm n)
    (ν ν' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (T : ℕ) :
    klDiv (A.stateMeasure ν T) (A.stateMeasure ν' T) ≤
      ∑ i : Fin n, A.expectedPulls ν i * klDiv (ν i) (ν' i) := by
  have hfin : ∀ t : ℕ,
      klDiv (A.stateMeasure ν t) (A.stateMeasure ν' t) ≤
        ∑ i : Fin n, (∑ s ∈ Finset.range t, A.pullProb ν s i) * klDiv (ν i) (ν' i) := by
    intro t
    induction t with
    | zero =>
      simp [BanditAlgorithm.stateMeasure, klDiv_self]
    | succ t ih =>
      have := A.isProbabilityMeasure_stateMeasure ν t
      have := A.isProbabilityMeasure_stateMeasure ν' t
      have := A.isProbabilityMeasure_preMeasure ν t
      have := A.isProbabilityMeasure_preMeasure ν' t
      have := isMarkovKernel_policyStepKernel A t
      have := isMarkovKernel_rewardKernel ν t
      have := isMarkovKernel_rewardKernel ν' t
      have h1 : klDiv (A.stateMeasure ν (t + 1)) (A.stateMeasure ν' (t + 1)) ≤
          klDiv (A.preMeasure ν t ⊗ₘ rewardKernel ν t)
            (A.preMeasure ν' t ⊗ₘ rewardKernel ν' t) :=
        klDiv_map_le _ _ measurable_mergeReward
      have h2 : klDiv (A.preMeasure ν t ⊗ₘ rewardKernel ν t)
            (A.preMeasure ν' t ⊗ₘ rewardKernel ν' t) =
          klDiv (A.preMeasure ν t) (A.preMeasure ν' t) +
            ∑ i : Fin n, A.pullProb ν t i * klDiv (ν i) (ν' i) := by
        rw [TauCeti.klDiv_compProd_eq_add_lintegral, lintegral_klDiv_rewardKernel]
      have h3 : klDiv (A.preMeasure ν t) (A.preMeasure ν' t) ≤
          klDiv (A.stateMeasure ν t) (A.stateMeasure ν' t) :=
        klDiv_comp_right_le _ _ (policyStepKernel A t)
      calc klDiv (A.stateMeasure ν (t + 1)) (A.stateMeasure ν' (t + 1))
          ≤ klDiv (A.preMeasure ν t) (A.preMeasure ν' t) +
              ∑ i : Fin n, A.pullProb ν t i * klDiv (ν i) (ν' i) := h1.trans_eq h2
        _ ≤ klDiv (A.stateMeasure ν t) (A.stateMeasure ν' t) +
              ∑ i : Fin n, A.pullProb ν t i * klDiv (ν i) (ν' i) := add_le_add h3 le_rfl
        _ ≤ (∑ i : Fin n, (∑ s ∈ Finset.range t, A.pullProb ν s i) * klDiv (ν i) (ν' i)) +
              ∑ i : Fin n, A.pullProb ν t i * klDiv (ν i) (ν' i) := add_le_add ih le_rfl
        _ = ∑ i : Fin n, (∑ s ∈ Finset.range (t + 1), A.pullProb ν s i) * klDiv (ν i) (ν' i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_range_succ, add_mul]
  refine (hfin T).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [BanditAlgorithm.expectedPulls]
  exact sum_le_tsum (Finset.range T)

/-- **Lemma 7 (`lem:changemeasure`, Kaufmann–Cappé–Garivier 2016 Lemma 1, `main.tex:736-746`)**:
for any two `n`-arm stochastic bandit instances `ν, ν'`, any randomized adaptive algorithm `A`,
and any output-set event `E` with `0 < P_{ν'}(E) < 1`,
`kl(P_ν(E), P_{ν'}(E)) ≤ ∑ i, 𝔼_ν[N_i] * KL(ν_i, ν'_i)`. -/
theorem lemma_changemeasure {n : ℕ} (A : BanditAlgorithm n)
    (ν ν' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (E : Set (Finset (Fin n)))
    (hq0 : 0 < (A.outputProb ν' E).toReal) (hq1 : (A.outputProb ν' E).toReal < 1) :
    ENNReal.ofReal (binaryKL (A.outputProb ν E).toReal (A.outputProb ν' E).toReal) ≤
      ∑ i : Fin n, A.expectedPulls ν i * klDiv (ν i) (ν' i) := by
  set rhs := ∑ i : Fin n, A.expectedPulls ν i * klDiv (ν i) (ν' i)
  by_cases htop : rhs = ⊤
  · rw [htop]; exact le_top
  have hp_ne : A.outputProb ν E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (A.outputProb_le_one ν E)
  have hq_ne : A.outputProb ν' E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (A.outputProb_le_one ν' E)
  set p := (A.outputProb ν E).toReal
  set q := (A.outputProb ν' E).toReal
  let pSeq : ℕ → ℝ := fun T ↦ (A.outputEventProbAt ν T E).toReal
  let qSeq : ℕ → ℝ := fun T ↦ (A.outputEventProbAt ν' T E).toReal
  have hp_tend : Filter.Tendsto pSeq Filter.atTop (nhds p) := by
    have ht1 : Filter.Tendsto (fun T ↦ A.outputEventProbAt ν T E) Filter.atTop
        (nhds (A.outputProb ν E)) :=
      tendsto_atTop_iSup (A.outputEventProbAt_mono ν E)
    exact (ENNReal.continuousAt_toReal hp_ne).tendsto.comp ht1
  have hq_tend : Filter.Tendsto qSeq Filter.atTop (nhds q) := by
    have ht1 : Filter.Tendsto (fun T ↦ A.outputEventProbAt ν' T E) Filter.atTop
        (nhds (A.outputProb ν' E)) :=
      tendsto_atTop_iSup (A.outputEventProbAt_mono ν' E)
    exact (ENNReal.continuousAt_toReal hq_ne).tendsto.comp ht1
  have hq_le : ∀ T, qSeq T ≤ q := fun T ↦
    ENNReal.toReal_mono hq_ne (le_iSup (fun t ↦ A.outputEventProbAt ν' t E) T)
  have hq_pos_ev : ∀ᶠ T in Filter.atTop, 0 < qSeq T :=
    hq_tend.eventually (Ioi_mem_nhds hq0)
  have hkl_ev : ∀ᶠ T in Filter.atTop, binaryKL (pSeq T) (qSeq T) ≤ rhs.toReal := by
    filter_upwards [hq_pos_ev] with T hqT_pos
    have hqT_lt1 : qSeq T < 1 := lt_of_le_of_lt (hq_le T) hq1
    have := A.isProbabilityMeasure_stateMeasure ν T
    have := A.isProbabilityMeasure_stateMeasure ν' T
    have h1 := binaryKL_le_klDiv_of_event (μ := A.stateMeasure ν T) (ν := A.stateMeasure ν' T)
      (measurableSet_outputEventAt E) hqT_pos hqT_lt1
    have h2 : ENNReal.ofReal (binaryKL (pSeq T) (qSeq T)) ≤ rhs :=
      h1.trans (A.klDiv_stateMeasure_le ν ν' T)
    have hnn : 0 ≤ binaryKL (pSeq T) (qSeq T) := by
      refine binaryKL_nonneg ⟨ENNReal.toReal_nonneg, ?_⟩ ⟨hqT_pos.le, hqT_lt1.le⟩
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one, BanditAlgorithm.outputEventProbAt]
      exact prob_le_one
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h2
  have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ binaryKL z.1 z.2) (p, q) := by
    have hdef : (fun z : ℝ × ℝ ↦ binaryKL z.1 z.2) = fun z ↦
        z.2 * klFun (z.1 / z.2) + (1 - z.2) * klFun ((1 - z.1) / (1 - z.2)) := by
      funext z; exact binaryKL_def z.1 z.2
    rw [hdef]
    have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    have hc1 : ContinuousAt (fun z : ℝ × ℝ ↦ z.2 * klFun (z.1 / z.2)) (p, q) :=
      continuous_snd.continuousAt.mul
        (continuous_klFun.continuousAt.comp (continuous_fst.continuousAt.div
          continuous_snd.continuousAt hq0.ne'))
    have hc2 : ContinuousAt (fun z : ℝ × ℝ ↦ (1 - z.2) * klFun ((1 - z.1) / (1 - z.2))) (p, q) :=
      (continuous_const.sub continuous_snd).continuousAt.mul
        (continuous_klFun.continuousAt.comp ((continuous_const.sub continuous_fst).continuousAt.div
          (continuous_const.sub continuous_snd).continuousAt h1q))
    exact hc1.add hc2
  have hlim : Filter.Tendsto (fun T ↦ binaryKL (pSeq T) (qSeq T)) Filter.atTop
      (nhds (binaryKL p q)) :=
    hcont.tendsto.comp (hp_tend.prodMk_nhds hq_tend)
  have hreal_le : binaryKL p q ≤ rhs.toReal :=
    le_of_tendsto hlim hkl_ev
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr hreal_le

/-- General version of Lemma 7 (`lem:changemeasure`) handling also boundary `P_{ν'}(E) = 0`:
if `P_ν(E) > 0` and `P_{ν'}(E) = 0`, the right-hand side is `⊤`. -/
theorem lemma_changemeasure_general {n : ℕ} (A : BanditAlgorithm n)
    (ν ν' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (E : Set (Finset (Fin n)))
    (hp_lt_or : (A.outputProb ν' E).toReal < 1) :
    ENNReal.ofReal (binaryKL (A.outputProb ν E).toReal (A.outputProb ν' E).toReal) ≤
      ∑ i : Fin n, A.expectedPulls ν i * klDiv (ν i) (ν' i) := by
  by_cases hq0 : 0 < (A.outputProb ν' E).toReal
  · exact lemma_changemeasure A ν ν' E hq0 hp_lt_or
  · have hq_zero : (A.outputProb ν' E).toReal = 0 :=
      le_antisymm (not_lt.mp hq0) ENNReal.toReal_nonneg
    have hq_ne : A.outputProb ν' E ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (A.outputProb_le_one ν' E)
    have hq_eq0 : A.outputProb ν' E = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hq_zero).resolve_right hq_ne
    by_cases hp0 : (A.outputProb ν E).toReal = 0
    · rw [hp0, hq_zero, binaryKL_self, ENNReal.ofReal_zero]
      exact zero_le
    · have hp_ne : A.outputProb ν E ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (A.outputProb_le_one ν E)
      have hp_pos : 0 < A.outputProb ν E := by
        refine pos_iff_ne_zero.mpr fun h ↦ hp0 ?_
        simp [h]
      obtain ⟨T, hT_pos⟩ : ∃ T : ℕ, 0 < A.outputEventProbAt ν T E := by
        by_contra hall
        push Not at hall
        have hsup : A.outputProb ν E = 0 := by
          rw [BanditAlgorithm.outputProb]
          exact le_antisymm (iSup_le fun T ↦ le_of_eq (le_antisymm (hall T) zero_le)) zero_le
        exact hp_pos.ne' hsup
      have hT_zero : A.outputEventProbAt ν' T E = 0 := by
        have hle : A.outputEventProbAt ν' T E ≤ A.outputProb ν' E :=
          le_iSup (fun t ↦ A.outputEventProbAt ν' t E) T
        rw [hq_eq0] at hle
        exact le_antisymm hle zero_le
      have hnot_ac : ¬ A.stateMeasure ν T ≪ A.stateMeasure ν' T := fun hac ↦
        hT_pos.ne' (hac hT_zero)
      have hkl_top : klDiv (A.stateMeasure ν T) (A.stateMeasure ν' T) = ⊤ :=
        klDiv_of_not_ac hnot_ac
      have hrhs_top : ∑ i : Fin n, A.expectedPulls ν i * klDiv (ν i) (ν' i) = ⊤ :=
        top_unique (hkl_top ▸ A.klDiv_stateMeasure_le ν ν' T)
      rw [hrhs_top]
      exact le_top

/-- If an output event `E` has positive probability under `ν` and zero probability under `ν'`,
then the total expected KL divergence is `⊤`. -/
theorem BanditAlgorithm.sum_expectedPulls_mul_klDiv_eq_top_of_pos_zero {n : ℕ}
    (A : BanditAlgorithm n) (ν ν' : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ν' i)]
    (E : Set (Finset (Fin n))) (hp : 0 < A.outputProb ν E) (hq : A.outputProb ν' E = 0) :
    ∑ i : Fin n, A.expectedPulls ν i * klDiv (ν i) (ν' i) = ⊤ := by
  obtain ⟨T, hT_pos⟩ : ∃ T : ℕ, 0 < A.outputEventProbAt ν T E := by
    by_contra hall
    push Not at hall
    have hsup : A.outputProb ν E = 0 := by
      rw [BanditAlgorithm.outputProb]
      exact le_antisymm (iSup_le fun T ↦ le_of_eq (le_antisymm (hall T) zero_le)) zero_le
    exact hp.ne' hsup
  have hT_zero : A.outputEventProbAt ν' T E = 0 := by
    have hle : A.outputEventProbAt ν' T E ≤ A.outputProb ν' E :=
      le_iSup (fun t ↦ A.outputEventProbAt ν' t E) T
    rw [hq] at hle
    exact le_antisymm hle zero_le
  have hnot_ac : ¬ A.stateMeasure ν T ≪ A.stateMeasure ν' T := fun hac ↦
    hT_pos.ne' (hac hT_zero)
  exact top_unique (klDiv_of_not_ac hnot_ac ▸ A.klDiv_stateMeasure_le ν ν' T)

/-! ### 4. Deterministic Fixed-Schedule Stopping-Time Algorithms -/

private def detAction {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (t : ℕ) (h : BanditHist n t) : SubsetMask n ⊕ Fin n :=
  if shouldStop t (fun j ↦ (h j).2) then Sum.inl (stopMask t (fun j ↦ (h j).2))
  else Sum.inr (sched t)

private theorem measurable_detAction {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t)) (t : ℕ) :
    Measurable (detAction sched shouldStop stopMask t) := by
  have hr : Measurable (fun h : BanditHist n t ↦ (fun j : Fin t ↦ (h j).2)) :=
    Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  exact Measurable.ite
    (((hshould t).comp hr) (measurableSet_singleton true))
    (measurable_inl.comp ((hmask t).comp hr))
    measurable_const

/-- A deterministic bandit algorithm that follows a fixed arm schedule `sched : ℕ → Fin n` while
running, deciding whether to stop via `shouldStop` and outputting `stopMask` based solely on the
observed reward sequence so far. -/
noncomputable def detBanditAlg {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t)) : BanditAlgorithm n where
  policy t := Kernel.deterministic (detAction sched shouldStop stopMask t)
    (measurable_detAction sched shouldStop stopMask hshould hmask t)
  isMarkov _ := inferInstance

/-- Deterministic one-step policy map matching `policyStepKernel (detBanditAlg ...) t`. -/
private def detPolicyStep {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (t : ℕ) : HorizonState n t → PreRewardState n t :=
  Sum.elim
    (fun h ↦
      let r : Fin t → ℝ := fun j ↦ (h j).2
      if shouldStop t r then
        Sum.inl (⟨⟨t, Nat.lt_succ_self t⟩, h⟩, stopMask t r)
      else
        Sum.inr (h, sched t))
    (fun st ↦ Sum.inl (liftStopped st))

private theorem detPolicyStep_inl {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n) (t : ℕ) (h : BanditHist n t) :
    detPolicyStep sched shouldStop stopMask t (Sum.inl h) =
      if shouldStop t (fun j ↦ (h j).2) then
        Sum.inl (⟨⟨t, Nat.lt_succ_self t⟩, h⟩, stopMask t (fun j ↦ (h j).2))
      else Sum.inr (h, sched t) := rfl

private theorem detPolicyStep_inr {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n) (t : ℕ) (st : StoppedTranscript n t) :
    detPolicyStep sched shouldStop stopMask t (Sum.inr st) = Sum.inl (liftStopped st) := rfl

private theorem measurable_detPolicyStep {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t)) (t : ℕ) :
    Measurable (detPolicyStep sched shouldStop stopMask t) := by
  have hr : Measurable (fun h : BanditHist n t ↦ (fun j : Fin t ↦ (h j).2)) :=
    Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have hmk : Measurable (fun h : BanditHist n t ↦
      (⟨⟨t, Nat.lt_succ_self t⟩, h⟩ : Σ s : Fin (t + 1), BanditHist n s.1)) :=
    fun A hA ↦ MeasurableSpace.measurableSet_iInf.mp hA ⟨t, Nat.lt_succ_self t⟩
  refine Measurable.sumElim ?_ (measurable_inl.comp measurable_liftStopped)
  exact Measurable.ite
    (((hshould t).comp hr) (measurableSet_singleton true))
    (measurable_inl.comp (hmk.prodMk ((hmask t).comp hr)))
    (measurable_inr.comp (measurable_id.prodMk measurable_const))

private theorem comp_deterministic_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : Measure α) :
    Kernel.deterministic f hf ∘ₘ μ = μ.map f := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, Measure.map_apply hf hs]
  have hpt : ∀ a : α, Kernel.deterministic f hf a s = (f ⁻¹' s).indicator 1 a := fun a ↦ by
    rw [Kernel.deterministic_apply' _ _ hs]
    by_cases h : f a ∈ s
    · simp [Set.indicator_of_mem h, Set.indicator_of_mem (show a ∈ f ⁻¹' s from h)]
    · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (show a ∉ f ⁻¹' s from h)]
  simp_rw [hpt]
  exact lintegral_indicator_one (hf hs)

private theorem policyStepKernel_detBanditAlg {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t)) (t : ℕ) :
    policyStepKernel (detBanditAlg sched shouldStop stopMask hshould hmask) t =
      Kernel.deterministic (detPolicyStep sched shouldStop stopMask t)
        (measurable_detPolicyStep sched shouldStop stopMask hshould hmask t) := by
  ext x s hs
  rw [Kernel.deterministic_apply' _ _ hs]
  cases x with
  | inl h =>
    dsimp only [policyStepKernel, detBanditAlg]
    rw [sumElimKernel_inl, Kernel.map_apply' _ measurable_applyAction _ hs,
      Kernel.prod_apply' _ _ _ (measurable_applyAction hs),
      Kernel.deterministic_apply]
    have hact : ∀ y : BanditHist n t,
        (Kernel.deterministic (detAction sched shouldStop stopMask t)
          (measurable_detAction sched shouldStop stopMask hshould hmask t) h)
          (Prod.mk y ⁻¹' (applyAction ⁻¹' s)) =
        s.indicator 1 (applyAction (y, detAction sched shouldStop stopMask t h)) := fun y ↦ by
      rw [Kernel.deterministic_apply' _ _
        ((measurable_applyAction hs).preimage measurable_prodMk_left)]
      rfl
    simp_rw [hact, lintegral_dirac]
    rw [detPolicyStep_inl]
    dsimp only [detAction, applyAction]
    split_ifs <;> rfl
  | inr st =>
    dsimp only [policyStepKernel]
    rw [sumElimKernel_inr, Kernel.deterministic_apply' _ _ hs, detPolicyStep_inr]

/-- Pure deterministic execution of `(sched, shouldStop, stopMask)` on a finite reward prefix. -/
private def detRunPrefix {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n) :
    (t : ℕ) → (Fin t → ℝ) → HorizonState n t
  | 0, _ => Sum.inl Fin.elim0
  | t + 1, r =>
    mergeReward (detPolicyStep sched shouldStop stopMask t
      (detRunPrefix sched shouldStop stopMask t (fun j : Fin t ↦ r j.castSucc)), r (Fin.last t))

private theorem measurable_detRunPrefix {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t)) :
    ∀ t : ℕ, Measurable (detRunPrefix sched shouldStop stopMask t)
  | 0 => measurable_const
  | t + 1 => by
    have hinit : Measurable (fun r : Fin (t + 1) → ℝ ↦ (fun j : Fin t ↦ r j.castSucc)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
    have hprev := (measurable_detRunPrefix sched shouldStop stopMask hshould hmask t).comp hinit
    have hstep := (measurable_detPolicyStep sched shouldStop stopMask hshould hmask t).comp hprev
    exact measurable_mergeReward.comp (hstep.prodMk (measurable_pi_apply (Fin.last t)))

/-- Deterministic execution on an infinite reward tape `ω : ℕ → ℝ`. -/
private def detRun {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (t : ℕ) (ω : ℕ → ℝ) : HorizonState n t :=
  detRunPrefix sched shouldStop stopMask t (fun j : Fin t ↦ ω j.1)

private theorem measurable_detRun {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t)) (t : ℕ) :
    Measurable (detRun sched shouldStop stopMask t) :=
  (measurable_detRunPrefix sched shouldStop stopMask hshould hmask t).comp
    (Measurable.of_eval fun j : Fin t ↦ measurable_pi_apply j.1)

private theorem detRun_succ {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n) (t : ℕ) (ω : ℕ → ℝ) :
    detRun sched shouldStop stopMask (t + 1) ω =
      mergeReward (detPolicyStep sched shouldStop stopMask t
        (detRun sched shouldStop stopMask t ω), ω t) := rfl

private theorem detPolicyStep_arm_eq {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n) (t : ℕ)
    (x : HorizonState n t) {h : BanditHist n t} {i : Fin n}
    (hx : detPolicyStep sched shouldStop stopMask t x = Sum.inr (h, i)) :
    i = sched t := by
  cases x with
  | inl h' =>
    rw [detPolicyStep_inl] at hx
    by_cases hs : shouldStop t (fun j ↦ (h' j).2) = true
    · rw [ite_eq_left hs] at hx; exact absurd hx (by simp)
    · rw [ite_eq_right hs] at hx; cases hx; rfl
  | inr st => rw [detPolicyStep_inr] at hx; exact absurd hx (by simp)

private theorem stateMeasure_detBanditAlg {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t))
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (T : ℕ) :
    (detBanditAlg sched shouldStop stopMask hshould hmask).stateMeasure ν T =
      (Measure.infinitePi fun t : ℕ ↦ ν (sched t)).map (detRun sched shouldStop stopMask T) := by
  classical
  set A := detBanditAlg sched shouldStop stopMask hshould hmask
  set μ := Measure.infinitePi (fun t : ℕ ↦ ν (sched t))
  have hμprob : IsProbabilityMeasure μ := inferInstance
  induction T with
  | zero =>
    rw [BanditAlgorithm.stateMeasure]
    have hconst : detRun sched shouldStop stopMask 0 = fun _ ↦ Sum.inl Fin.elim0 := rfl
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  | succ t ih =>
    have := isMarkovKernel_rewardKernel ν t
    have hstep_m := measurable_detPolicyStep sched shouldStop stopMask hshould hmask t
    have hrun_m := measurable_detRun sched shouldStop stopMask hshould hmask t
    have hpre_eq : A.preMeasure ν t = μ.map (detPolicyStep sched shouldStop stopMask t ∘
        detRun sched shouldStop stopMask t) := by
      rw [BanditAlgorithm.preMeasure, ih, policyStepKernel_detBanditAlg,
        comp_deterministic_eq_map, Measure.map_map hstep_m hrun_m]
    rw [BanditAlgorithm.stateMeasure]
    change (A.preMeasure ν t ⊗ₘ rewardKernel ν t).map mergeReward =
      μ.map (detRun sched shouldStop stopMask (t + 1))
    rw [hpre_eq]
    refine Measure.ext fun S hS ↦ ?_
    have hpreS : MeasurableSet (mergeReward ⁻¹' S) := measurable_mergeReward hS
    rw [Measure.map_apply measurable_mergeReward hS,
      Measure.compProd_apply hpreS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hpreS) (hstep_m.comp hrun_m),
      Measure.map_apply (measurable_detRun sched shouldStop stopMask hshould hmask (t + 1)) hS]
    have hkern_eq : ∀ ω : ℕ → ℝ,
        rewardKernel ν t (detPolicyStep sched shouldStop stopMask t
          (detRun sched shouldStop stopMask t ω))
          (Prod.mk (detPolicyStep sched shouldStop stopMask t
            (detRun sched shouldStop stopMask t ω)) ⁻¹' (mergeReward ⁻¹' S)) =
        ν (sched t) {y | mergeReward (detPolicyStep sched shouldStop stopMask t
          (detRun sched shouldStop stopMask t ω), y) ∈ S} := by
      intro ω
      set p := detPolicyStep sched shouldStop stopMask t (detRun sched shouldStop stopMask t ω)
      cases hp : p with
      | inl st =>
        dsimp only [rewardKernel]
        rw [sumElimKernel_inl, Kernel.const_apply]
        have hconst_set : Prod.mk (Sum.inl st : PreRewardState n t) ⁻¹' (mergeReward ⁻¹' S) =
            if (Sum.inr st : HorizonState n (t + 1)) ∈ S then Set.univ else ∅ := by
          ext y; simp [mergeReward]
        have hconst_set2 : {y : ℝ | mergeReward (Sum.inl st, y) ∈ S} =
            if (Sum.inr st : HorizonState n (t + 1)) ∈ S then Set.univ else ∅ := by
          ext y; simp [mergeReward]
        rw [hconst_set, hconst_set2]
        split_ifs <;> simp
      | inr hi =>
        obtain ⟨h, i⟩ := hi
        have hi_eq : i = sched t := detPolicyStep_arm_eq sched shouldStop stopMask t _ hp
        subst hi_eq
        dsimp only [rewardKernel]
        rw [sumElimKernel_inr, Kernel.comap_apply]
        rfl
    simp_rw [Function.comp_apply, hkern_eq]
    let e : Fin t → ℕ := fun j ↦ j.1
    let g : Unit → ℕ := fun _ ↦ t
    have hg_inj : Function.Injective g := fun _ _ _ ↦ rfl
    have heg : Disjoint (Set.range e) (Set.range g) := by
      rw [Set.disjoint_left]
      rintro _ ⟨j, rfl⟩ ⟨_, hEq⟩
      exact absurd hEq.symm j.2.ne
    have hpair := TauCeti.Probability.infinitePi_map_pair_comp
      (fun s : ℕ ↦ ν (sched s)) hg_inj heg
    let f₁ : (Fin t → ℝ) → PreRewardState n t :=
      detPolicyStep sched shouldStop stopMask t ∘ detRunPrefix sched shouldStop stopMask t
    have hf₁ : Measurable f₁ :=
      hstep_m.comp (measurable_detRunPrefix sched shouldStop stopMask hshould hmask t)
    let f₂ : (Unit → ℝ) → ℝ := fun u ↦ u ()
    have hf₂ : Measurable f₂ := measurable_pi_apply ()
    have hproj : Measurable (fun ω : ℕ → ℝ ↦ (fun j : Fin t ↦ ω j.1)) :=
      Measurable.of_eval fun j : Fin t ↦ measurable_pi_apply j.1
    have hprod_map : μ.map (fun ω ↦ (f₁ (fun j : Fin t ↦ ω j.1), ω t)) =
        (μ.map fun ω ↦ f₁ (fun j : Fin t ↦ ω j.1)).prod (ν (sched t)) := by
      have hcomp : (fun ω : ℕ → ℝ ↦ (f₁ (fun j : Fin t ↦ ω j.1), ω t)) =
          Prod.map f₁ f₂ ∘ (fun ω ↦ (fun j : Fin t ↦ ω (e j), fun u : Unit ↦ ω (g u))) := rfl
      have hunit : (Measure.infinitePi fun _ : Unit ↦ ν (sched t)).map f₂ = ν (sched t) :=
        Measure.infinitePi_map_eval (μ := fun _ : Unit ↦ ν (sched t)) ()
      rw [hcomp, ← Measure.map_map (hf₁.prodMap hf₂)
        ((Measurable.of_eval fun j : Fin t ↦ measurable_pi_apply (e j)).prodMk
          (Measurable.of_eval fun u : Unit ↦ measurable_pi_apply (g u))),
        hpair, ← Measure.map_prod_map _ _ hf₁ hf₂, hunit, Measure.map_map hf₁ hproj]
      rfl
    have hton := Measure.prod_apply (μ := μ.map fun ω ↦ f₁ (fun j : Fin t ↦ ω j.1))
      (ν := ν (sched t)) hpreS
    have hf₁_proj : Measurable (fun ω : ℕ → ℝ ↦ f₁ (fun j : Fin t ↦ ω j.1)) := hf₁.comp hproj
    have hmeas_pair : Measurable (fun ω : ℕ → ℝ ↦ (f₁ (fun j : Fin t ↦ ω j.1), ω t)) :=
      hf₁_proj.prodMk (measurable_pi_apply t)
    rw [← hprod_map, Measure.map_apply hmeas_pair hpreS] at hton
    rw [lintegral_map (measurable_measure_prodMk_left hpreS) hf₁_proj] at hton
    exact hton.symm

private theorem detRun_spec {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n) (ω : ℕ → ℝ) :
    ∀ T : ℕ,
      (∀ t < T, shouldStop t (fun j ↦ ω j.1) = false) →
        detRun sched shouldStop stopMask T ω =
          Sum.inl (fun j : Fin T ↦ (sched j.1, ω j.1)) := by
  intro T
  induction T with
  | zero =>
    intro _
    dsimp only [detRun, detRunPrefix]
    congr 1; funext j; exact Fin.elim0 j
  | succ t ih =>
    intro hno
    rw [detRun_succ, ih (fun s hs ↦ hno s (Nat.lt_succ_of_lt hs)), detPolicyStep_inl]
    have ht : shouldStop t (fun j : Fin t ↦ ω j.1) = false := hno t (Nat.lt_succ_self t)
    dsimp only
    rw [ht]
    simp only [Bool.false_eq_true, ↓reduceIte, mergeReward]
    congr 1
    funext j
    dsimp only [appendSample]
    split_ifs with hj
    · rfl
    · have hj_eq : j.1 = t := by omega
      rw [hj_eq]

private theorem detRun_stopped_iff {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n) (ω : ℕ → ℝ)
    (E : Set (Finset (Fin n))) :
    ∀ T : ℕ,
      detRun sched shouldStop stopMask T ω ∈ outputEventSetAt E ↔
        ∃ t < T, (∀ s < t, shouldStop s (fun j ↦ ω j.1) = false) ∧
          shouldStop t (fun j ↦ ω j.1) = true ∧
          maskToFinset (stopMask t (fun j ↦ ω j.1)) ∈ E := by
  intro T
  induction T with
  | zero => simp [detRun, detRunPrefix, outputEventSetAt]
  | succ t ih =>
    by_cases hprev : ∃ s < t, shouldStop s (fun j ↦ ω j.1) = true
    · obtain ⟨s₀, hs₀t, hs₀⟩ := hprev
      have hnot_all : ¬ ∀ s < t, shouldStop s (fun j ↦ ω j.1) = false := by
        intro hall; rw [hall s₀ hs₀t] at hs₀; exact Bool.false_ne_true hs₀
      have hrun_inr : ∃ st, detRun sched shouldStop stopMask t ω = Sum.inr st := by
        cases h : detRun sched shouldStop stopMask t ω with
        | inr st => exact ⟨st, rfl⟩
        | inl hist =>
          exfalso
          have hnever : ∀ k ≤ t, ∀ h', detRun sched shouldStop stopMask k ω = Sum.inl h' →
              ∀ s < k, shouldStop s (fun j ↦ ω j.1) = false := by
            intro k
            induction k with
            | zero => intro _ _ _ s hs; omega
            | succ m ihm =>
              intro hm h' hm_eq s hs
              rw [detRun_succ] at hm_eq
              cases hprev_m : detRun sched shouldStop stopMask m ω with
              | inr st =>
                rw [hprev_m, detPolicyStep_inr] at hm_eq
                simp [mergeReward] at hm_eq
              | inl hm_hist =>
                have hbefore := ihm (by omega) hm_hist hprev_m
                have hhist_eq := detRun_spec sched shouldStop stopMask ω m hbefore
                rw [hprev_m] at hhist_eq
                cases hhist_eq
                rw [hprev_m, detPolicyStep_inl] at hm_eq
                dsimp only at hm_eq
                by_cases hsm : shouldStop m (fun j : Fin m ↦ ω j.1) = true
                · rw [hsm] at hm_eq; simp [mergeReward] at hm_eq
                · have hsmf : shouldStop m (fun j : Fin m ↦ ω j.1) = false :=
                    Bool.eq_false_iff.mpr hsm
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
                  · exact hbefore s hlt
                  · exact hsmf
          exact hnot_all (hnever t le_rfl hist h)
      obtain ⟨st, hst⟩ := hrun_inr
      rw [detRun_succ, hst, detPolicyStep_inr]
      have hmem_eq : mergeReward (Sum.inl (liftStopped st), ω t) ∈ outputEventSetAt E ↔
          Sum.inr st ∈ outputEventSetAt E := by
        simp [mergeReward, outputEventSetAt, liftStopped]
      rw [hmem_eq, ← hst, ih]
      constructor
      · rintro ⟨r, hr, h1, h2, h3⟩
        exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2, h3⟩
      · rintro ⟨r, hr, h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact ⟨r, hlt, h1, h2, h3⟩
        · rw [h1 s₀ hs₀t] at hs₀; exact absurd hs₀ Bool.false_ne_true
    · push Not at hprev
      have hno : ∀ s < t, shouldStop s (fun j ↦ ω j.1) = false :=
        fun s hs ↦ Bool.eq_false_iff.mpr (hprev s hs)
      rw [detRun_succ, detRun_spec sched shouldStop stopMask ω t hno, detPolicyStep_inl]
      dsimp only
      by_cases ht : shouldStop t (fun j : Fin t ↦ ω j.1) = true
      · rw [ht]
        simp only [↓reduceIte, mergeReward, outputEventSetAt]
        constructor
        · intro hmem
          exact ⟨t, Nat.lt_succ_self t, hno, ht, hmem⟩
        · rintro ⟨r, hr, h1, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact absurd h2 (hprev r hlt)
          · exact h3
      · have htf : shouldStop t (fun j : Fin t ↦ ω j.1) = false := Bool.eq_false_iff.mpr ht
        rw [htf]
        simp only [Bool.false_eq_true, ↓reduceIte, mergeReward, outputEventSetAt, Set.mem_ofPred_eq,
          Sum.elim_inl, false_iff, not_exists, not_and]
        intro r hr _ hr_true
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact absurd hr_true (hprev r hlt)
        · exact absurd hr_true ht

/-- Exact probability of output event `E` for a deterministic fixed-schedule algorithm, expressed on
the infinite product reward tape `Measure.infinitePi (fun t ↦ ν (sched t))`. -/
theorem detBanditAlg_outputProb {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t))
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (E : Set (Finset (Fin n))) :
    (detBanditAlg sched shouldStop stopMask hshould hmask).outputProb ν E =
      (Measure.infinitePi fun t : ℕ ↦ ν (sched t))
        {ω | ∃ t : ℕ, (∀ s < t, shouldStop s (fun j ↦ ω j.1) = false) ∧
          shouldStop t (fun j ↦ ω j.1) = true ∧
          maskToFinset (stopMask t (fun j ↦ ω j.1)) ∈ E} := by
  set A := detBanditAlg sched shouldStop stopMask hshould hmask
  set μ := Measure.infinitePi (fun t : ℕ ↦ ν (sched t))
  let S : ℕ → Set (ℕ → ℝ) := fun T ↦
    {ω | ∃ t < T, (∀ s < t, shouldStop s (fun j ↦ ω j.1) = false) ∧
      shouldStop t (fun j ↦ ω j.1) = true ∧
      maskToFinset (stopMask t (fun j ↦ ω j.1)) ∈ E}
  have hS_eq : ∀ T, A.outputEventProbAt ν T E = μ (S T) := fun T ↦ by
    rw [BanditAlgorithm.outputEventProbAt, stateMeasure_detBanditAlg,
      Measure.map_apply (measurable_detRun sched shouldStop stopMask hshould hmask T)
        (measurableSet_outputEventAt E)]
    congr 1; ext ω
    exact detRun_stopped_iff sched shouldStop stopMask ω E T
  have hmono : Monotone S := by
    intro T₁ T₂ hT ω ⟨t, ht, h1, h2, h3⟩
    exact ⟨t, lt_of_lt_of_le ht hT, h1, h2, h3⟩
  have hunion : (⋃ T : ℕ, S T) =
      {ω | ∃ t : ℕ, (∀ s < t, shouldStop s (fun j ↦ ω j.1) = false) ∧
        shouldStop t (fun j ↦ ω j.1) = true ∧
        maskToFinset (stopMask t (fun j ↦ ω j.1)) ∈ E} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨T, t, _, h1, h2, h3⟩; exact ⟨t, h1, h2, h3⟩
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨t + 1, t, Nat.lt_succ_self t, h1, h2, h3⟩
  rw [BanditAlgorithm.outputProb_eq_iSup]
  simp_rw [hS_eq]
  rw [← hmono.measure_iUnion, hunion]

/-- Almost-sure termination of a deterministic fixed-schedule algorithm is equivalent to stopping at
some finite step almost surely on the infinite product reward tape. -/
theorem detBanditAlg_terminatesAS_iff {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t))
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (detBanditAlg sched shouldStop stopMask hshould hmask).TerminatesAS ν ↔
      (Measure.infinitePi fun t : ℕ ↦ ν (sched t))
        {ω | ∃ t : ℕ, shouldStop t (fun j ↦ ω j.1) = true} = 1 := by
  classical
  rw [BanditAlgorithm.TerminatesAS, detBanditAlg_outputProb]
  have hset : {ω : ℕ → ℝ | ∃ t : ℕ, (∀ s < t, shouldStop s (fun j ↦ ω j.1) = false) ∧
      shouldStop t (fun j ↦ ω j.1) = true ∧
      maskToFinset (stopMask t (fun j ↦ ω j.1)) ∈ (Set.univ : Set (Finset (Fin n)))} =
      {ω : ℕ → ℝ | ∃ t : ℕ, shouldStop t (fun j ↦ ω j.1) = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true]
    constructor
    · rintro ⟨t, _, ht⟩; exact ⟨t, ht⟩
    · intro hex
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      intro s hs
      exact Bool.eq_false_iff.mpr (Nat.find_min hex hs)
  rw [hset]

/-- Exact expected sample complexity of a deterministic fixed-schedule algorithm: the sum over all
steps `t` of the probability of not having stopped by step `t` (inclusive). -/
theorem detBanditAlg_expectedSamples_eq {n : ℕ} (sched : ℕ → Fin n)
    (shouldStop : (t : ℕ) → (Fin t → ℝ) → Bool)
    (stopMask : (t : ℕ) → (Fin t → ℝ) → SubsetMask n)
    (hshould : ∀ t, Measurable (shouldStop t))
    (hmask : ∀ t, Measurable (stopMask t))
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (detBanditAlg sched shouldStop stopMask hshould hmask).expectedSamples ν =
      ∑' t : ℕ, (Measure.infinitePi fun s : ℕ ↦ ν (sched s))
        {ω | ∀ s ≤ t, shouldStop s (fun j ↦ ω j.1) = false} := by
  set A := detBanditAlg sched shouldStop stopMask hshould hmask
  set μ := Measure.infinitePi (fun s : ℕ ↦ ν (sched s))
  rw [BanditAlgorithm.expectedSamples_eq_sum]
  simp_rw [BanditAlgorithm.expectedPulls]
  have hswap : ∀ (S : Finset (Fin n)), (∑ i ∈ S, ∑' t : ℕ, A.pullProb ν t i) =
      ∑' t : ℕ, ∑ i ∈ S, A.pullProb ν t i := fun S ↦ by
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha, ih, tsum_add]
  rw [hswap]
  refine tsum_congr fun t ↦ ?_
  have hstep_m := measurable_detPolicyStep sched shouldStop stopMask hshould hmask t
  have hrun_m := measurable_detRun sched shouldStop stopMask hshould hmask t
  have hpre_eq : A.preMeasure ν t =
      μ.map (detPolicyStep sched shouldStop stopMask t ∘ detRun sched shouldStop stopMask t) := by
    rw [BanditAlgorithm.preMeasure, stateMeasure_detBanditAlg, policyStepKernel_detBanditAlg,
      comp_deterministic_eq_map, Measure.map_map hstep_m hrun_m]
  have hpull_ne : ∀ i : Fin n, i ≠ sched t → A.pullProb ν t i = 0 := by
    intro i hi
    rw [BanditAlgorithm.pullProb, hpre_eq,
      Measure.map_apply (hstep_m.comp hrun_m) (measurable_chosenArm (measurableSet_singleton _))]
    have hempty : (detPolicyStep sched shouldStop stopMask t ∘
        detRun sched shouldStop stopMask t) ⁻¹' (chosenArm ⁻¹' {i.castSucc}) = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      cases hp : detPolicyStep sched shouldStop stopMask t
          (detRun sched shouldStop stopMask t ω) with
      | inl _ => simp only [chosenArm]; exact (Fin.castSucc_ne_last i).symm
      | inr hj =>
        obtain ⟨h, j⟩ := hj
        have hj_eq := detPolicyStep_arm_eq sched shouldStop stopMask t _ hp
        subst hj_eq
        simp only [chosenArm, Fin.castSucc_inj]
        exact hi.symm
    rw [hempty, measure_empty]
  rw [Finset.sum_eq_single (sched t) (fun i _ hi ↦ hpull_ne i hi)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [BanditAlgorithm.pullProb, hpre_eq,
    Measure.map_apply (hstep_m.comp hrun_m) (measurable_chosenArm (measurableSet_singleton _))]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hchosen
    cases hrun : detRun sched shouldStop stopMask t ω with
    | inr st =>
      rw [hrun, detPolicyStep_inr] at hchosen
      exact absurd hchosen (Fin.castSucc_ne_last _).symm
    | inl hist =>
      have hbefore : ∀ s < t, shouldStop s (fun j ↦ ω j.1) = false := by
        by_contra hex
        push Not at hex
        obtain ⟨s₀, hs₀t, hs₀⟩ := hex
        have hst : detRun sched shouldStop stopMask t ω ∈ outputEventSetAt Set.univ := by
          rw [detRun_stopped_iff]
          classical
          have hP : ∃ s < t, shouldStop s (fun j ↦ ω j.1) = true :=
            ⟨s₀, hs₀t, Bool.eq_true_of_not_eq_false hs₀⟩
          refine ⟨Nat.find hP, (Nat.find_spec hP).1, ?_, (Nat.find_spec hP).2, Set.mem_univ _⟩
          intro r hr
          by_contra hrf
          exact Nat.find_min hP hr
            ⟨hr.trans (Nat.find_spec hP).1, Bool.eq_true_of_not_eq_false hrf⟩
        rw [hrun] at hst; exact hst
      have hhist_eq := detRun_spec sched shouldStop stopMask ω t hbefore
      rw [hrun] at hhist_eq
      cases hhist_eq
      rw [hrun, detPolicyStep_inl] at hchosen
      dsimp only at hchosen
      by_cases ht : shouldStop t (fun j : Fin t ↦ ω j.1) = true
      · rw [ht] at hchosen; exact absurd hchosen (Fin.castSucc_ne_last _).symm
      · intro s hs
        rcases Nat.lt_or_eq_of_le hs with hlt | rfl
        · exact hbefore s hlt
        · exact Bool.eq_false_iff.mpr ht
  · intro hall
    have hbefore : ∀ s < t, shouldStop s (fun j ↦ ω j.1) = false :=
      fun s hs ↦ hall s hs.le
    rw [detRun_spec sched shouldStop stopMask ω t hbefore, detPolicyStep_inl]
    dsimp only
    rw [hall t le_rfl]
    simp [chosenArm]

end Papers.arxiv_1902_09465
