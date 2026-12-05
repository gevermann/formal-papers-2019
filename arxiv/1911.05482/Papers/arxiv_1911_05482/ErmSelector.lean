module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_05482.SampleError

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Borel-Measurable Empirical Risk Minimizer Selector

This file constructs a Borel-measurable empirical risk minimizer selector `S ↦ f_S ∈ ℱ` for any
nonempty compact family `ℱ ⊆ C(ℰ, V)` over a compact metric experience space `ℰ`, via a
multiscale dense-ball minimizing sequence.

## Main declarations

* `Papers.arxiv_1911_05482.exists_measurable_ermSelector`,
  `Papers.arxiv_1911_05482.ermSelector`: Borel-measurable empirical risk minimizer selector
  `S ↦ f_S ∈ ℱ`.
* `Papers.arxiv_1911_05482.measurable_ermSelector`,
  `Papers.arxiv_1911_05482.ermSelector_isEmpiricalTarget`,
  `Papers.arxiv_1911_05482.ermSelector_mem`: Borel measurability, empirical optimality, and
  `ℱ`-valuedness of `ermSelector`.

## Source correspondence

Supports the measurable selection of `f_S` required in `prop:proba` (Section 3.4) and `th:main`
(Section 3.5) of `arXiv:1911.05482v1`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter Set

namespace Papers.arxiv_1911_05482

/-! #### Multiscale dense-ball ERM helpers -/

section ErmMinHelpers

variable {ℰ V : Type*} [TopologicalSpace ℰ] [SeminormedAddCommGroup V]

private noncomputable def ermMinVal {ℱ : Set C(ℰ, V)} (d : ℕ → ℱ) {m : ℕ}
    (S : Fin m → ℰ × V) : ℝ :=
  ⨅ n : ℕ, empiricalError S (d n : C(ℰ, V))

private lemma bddBelow_ermDense {ℱ : Set C(ℰ, V)} (d : ℕ → ℱ) {m : ℕ}
    (S : Fin m → ℰ × V) :
    BddBelow (Set.range fun n : ℕ ↦ empiricalError S (d n : C(ℰ, V))) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact empiricalError_nonneg S _⟩

private lemma ermMinVal_le_of_mem {ℱ : Set C(ℰ, V)} {d : ℕ → ℱ} (hd : DenseRange d) {m : ℕ}
    (S : Fin m → ℰ × V) {f : C(ℰ, V)} (hf : f ∈ ℱ) :
    ermMinVal d S ≤ empiricalError S f := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hcont : Continuous (fun x : ℱ ↦ empiricalError S (x : C(ℰ, V))) :=
    (continuous_empiricalError S).comp continuous_subtype_val
  have hopen : IsOpen {x : ℱ | empiricalError S (x : C(ℰ, V)) < empiricalError S f + ε} :=
    isOpen_lt hcont continuous_const
  obtain ⟨n, hn⟩ := hd.exists_mem_open hopen ⟨⟨f, hf⟩, lt_add_of_pos_right _ hε⟩
  exact (ciInf_le (bddBelow_ermDense d S) n).trans_lt hn

private lemma isEmpiricalTarget_iff_eq_ermMinVal {ℱ : Set C(ℰ, V)} {d : ℕ → ℱ}
    (hd : DenseRange d) {m : ℕ} (S : Fin m → ℰ × V) {f : C(ℰ, V)} (hf : f ∈ ℱ) :
    IsEmpiricalTarget S ℱ f ↔ empiricalError S f = ermMinVal d S := by
  refine ⟨fun h ↦ le_antisymm ?_ (ermMinVal_le_of_mem hd S hf), fun h ↦ ⟨hf, fun g hg ↦ ?_⟩⟩
  · exact le_ciInf fun n ↦ h.2 _ (d n).2
  · rw [h]
    exact ermMinVal_le_of_mem hd S hg

end ErmMinHelpers

section ErmHelpers

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [NormedAddCommGroup V]

private noncomputable def ermBallSeq {ℱ : Set C(ℰ, V)} (d : ℕ → ℱ) (n k j : ℕ) : ℱ :=
  @ite _ (dist (d j : C(ℰ, V)) (d n) < (2⁻¹ : ℝ) ^ k) (Classical.propDecidable _) (d j) (d n)

private lemma ermBallSeq_dist_lt {ℱ : Set C(ℰ, V)} (d : ℕ → ℱ) (n k j : ℕ) :
    dist (ermBallSeq d n k j : C(ℰ, V)) (d n) < (2⁻¹ : ℝ) ^ k := by
  unfold ermBallSeq
  split_ifs with h
  · exact h
  · rw [dist_self]; positivity

private noncomputable def ermBallVal {ℱ : Set C(ℰ, V)} (d : ℕ → ℱ) (n k : ℕ) {m : ℕ}
    (S : Fin m → ℰ × V) : ℝ :=
  ⨅ j : ℕ, empiricalError S (ermBallSeq d n k j : C(ℰ, V))

private lemma ermMinVal_le_ermBallVal {ℱ : Set C(ℰ, V)} (d : ℕ → ℱ) (n k : ℕ) {m : ℕ}
    (S : Fin m → ℰ × V) :
    ermMinVal d S ≤ ermBallVal d n k S := by
  refine le_ciInf fun j ↦ ?_
  unfold ermBallSeq
  split_ifs
  · exact ciInf_le (bddBelow_ermDense d S) j
  · exact ciInf_le (bddBelow_ermDense d S) n

private lemma ermBallVal_eq_of_mem_ball {ℱ : Set C(ℰ, V)} {d : ℕ → ℱ} (hd : DenseRange d)
    (n k : ℕ) {m : ℕ} (S : Fin m → ℰ × V) {x : ℱ}
    (hx_dist : dist (x : C(ℰ, V)) (d n) < (2⁻¹ : ℝ) ^ k)
    (hx_min : empiricalError S (x : C(ℰ, V)) = ermMinVal d S) :
    ermBallVal d n k S = ermMinVal d S := by
  refine le_antisymm ?_ (ermMinVal_le_ermBallVal d n k S)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hcont : Continuous (fun y : ℱ ↦ empiricalError S (y : C(ℰ, V))) :=
    (continuous_empiricalError S).comp continuous_subtype_val
  let U : Set ℱ :=
    {y : ℱ | dist (y : C(ℰ, V)) (d n) < (2⁻¹ : ℝ) ^ k ∧
      empiricalError S (y : C(ℰ, V)) < ermMinVal d S + ε}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).inter
      (isOpen_lt hcont continuous_const)
  have hxU : x ∈ U := ⟨hx_dist, by rw [hx_min]; exact lt_add_of_pos_right _ hε⟩
  obtain ⟨j, hj⟩ := hd.exists_mem_open hU_open ⟨x, hxU⟩
  have hseq_eq : ermBallSeq d n k j = d j := by
    unfold ermBallSeq
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hj.1 hnot
  calc
    ermBallVal d n k S ≤ empiricalError S (ermBallSeq d n k j : C(ℰ, V)) :=
      ciInf_le (bddBelow_ermDense (ermBallSeq d n k) S) j
    _ = empiricalError S (d j : C(ℰ, V)) := by rw [hseq_eq]
    _ < ermMinVal d S + ε := hj.2

private lemma exists_mem_closedBall_of_ermBallVal_eq {ℱ : Set C(ℰ, V)} {d : ℕ → ℱ}
    (hd : DenseRange d) (hℱ_comp : IsCompact ℱ) (n k : ℕ) {m : ℕ} (S : Fin m → ℰ × V)
    (heq : ermBallVal d n k S = ermMinVal d S) :
    ∃ x : ℱ, dist (x : C(ℰ, V)) (d n) ≤ (2⁻¹ : ℝ) ^ k ∧
      empiricalError S (x : C(ℰ, V)) = ermMinVal d S := by
  have hchoice : ∀ r : ℕ, ∃ j : ℕ,
      empiricalError S (ermBallSeq d n k j : C(ℰ, V)) < ermMinVal d S + ((r : ℝ) + 1)⁻¹ := by
    intro r
    have hlt : ermBallVal d n k S < ermMinVal d S + ((r : ℝ) + 1)⁻¹ := by
      rw [heq]
      exact lt_add_of_pos_right _ (by positivity)
    exact exists_lt_of_ciInf_lt hlt
  choose idx hidx using hchoice
  obtain ⟨f, hf_mem, φ, hφ_mono, hφ_lim⟩ :=
    hℱ_comp.tendsto_subseq fun r : ℕ ↦ (ermBallSeq d n k (idx r)).2
  refine ⟨⟨f, hf_mem⟩, ?_, ?_⟩
  · exact Metric.isClosed_closedBall.mem_of_tendsto hφ_lim
      (Eventually.of_forall fun r ↦
        Metric.mem_closedBall.mpr (ermBallSeq_dist_lt d n k (idx (φ r))).le)
  · refine le_antisymm ?_ (ermMinVal_le_of_mem hd S hf_mem)
    have hlim_err :
        Tendsto (fun r ↦ empiricalError S (ermBallSeq d n k (idx (φ r)) : C(ℰ, V)))
          atTop (𝓝 (empiricalError S f)) :=
      ((continuous_empiricalError S).tendsto f).comp hφ_lim
    have hlim_rhs : Tendsto (fun r : ℕ ↦ ermMinVal d S + (((φ r : ℕ) : ℝ) + 1)⁻¹)
        atTop (𝓝 (ermMinVal d S + 0)) := by
      refine tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ?_)
      exact tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    rw [add_zero] at hlim_rhs
    exact le_of_tendsto_of_tendsto hlim_err hlim_rhs
      (Eventually.of_forall fun r ↦ (hidx (φ r)).le)

private lemma exists_ermIdxZero {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) {d : ℕ → ℱ}
    (hd : DenseRange d) (hℱ_comp : IsCompact ℱ) {m : ℕ} (S : Fin m → ℰ × V) :
    ∃ n : ℕ, ermBallVal d n 0 S = ermMinVal d S := by
  obtain ⟨f_S, hf_S⟩ := exists_isEmpiricalTarget hℱ_ne hℱ_comp S
  have hf_min : empiricalError S f_S = ermMinVal d S :=
    (isEmpiricalTarget_iff_eq_ermMinVal hd S hf_S.1).mp hf_S
  let U : Set ℱ := {y : ℱ | dist (y : C(ℰ, V)) f_S < 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  obtain ⟨n, hn⟩ := hd.exists_mem_open hU_open ⟨⟨f_S, hf_S.1⟩, by simp [U]⟩
  refine ⟨n, ermBallVal_eq_of_mem_ball hd n 0 S (x := ⟨f_S, hf_S.1⟩) ?_ hf_min⟩
  simpa [U, dist_comm] using hn

private def ermStepPred {ℱ : Set C(ℰ, V)} (d : ℕ → ℱ) (k prev : ℕ) {m : ℕ}
    (S : Fin m → ℰ × V) (n : ℕ) : Prop :=
  ermBallVal d prev k S = ermMinVal d S →
    dist (d n : C(ℰ, V)) (d prev) < (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ (k + 1) ∧
      ermBallVal d n (k + 1) S = ermMinVal d S

private lemma exists_ermStep {ℱ : Set C(ℰ, V)} {d : ℕ → ℱ} (hd : DenseRange d)
    (hℱ_comp : IsCompact ℱ) (k prev : ℕ) {m : ℕ} (S : Fin m → ℰ × V) :
    ∃ n : ℕ, ermStepPred d k prev S n := by
  by_cases hprev : ermBallVal d prev k S = ermMinVal d S
  · obtain ⟨x, hx_dist, hx_min⟩ :=
      exists_mem_closedBall_of_ermBallVal_eq hd hℱ_comp prev k S hprev
    let U : Set ℱ := {y : ℱ | dist (y : C(ℰ, V)) x < (2⁻¹ : ℝ) ^ (k + 1)}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    have hxU : x ∈ U := by
      change dist (x : C(ℰ, V)) x < (2⁻¹ : ℝ) ^ (k + 1)
      rw [dist_self]
      positivity
    obtain ⟨n, hn⟩ := hd.exists_mem_open hU_open ⟨x, hxU⟩
    have hn' : dist (d n : C(ℰ, V)) x < (2⁻¹ : ℝ) ^ (k + 1) := hn
    refine ⟨n, fun _ ↦ ⟨?_, ?_⟩⟩
    · calc
        dist (d n : C(ℰ, V)) (d prev)
          ≤ dist (d n : C(ℰ, V)) x + dist (x : C(ℰ, V)) (d prev) := dist_triangle _ _ _
        _ < (2⁻¹ : ℝ) ^ (k + 1) + (2⁻¹ : ℝ) ^ k := add_lt_add_of_lt_of_le hn' hx_dist
        _ = (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ (k + 1) := add_comm _ _
    · exact ermBallVal_eq_of_mem_ball hd n (k + 1) S (by rwa [dist_comm]) hx_min
  · exact ⟨0, fun h ↦ absurd h hprev⟩

private noncomputable def ermIdx {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) {d : ℕ → ℱ}
    (hd : DenseRange d) (hℱ_comp : IsCompact ℱ) (m : ℕ) : ℕ → (Fin m → ℰ × V) → ℕ
  | 0, S => @Nat.find _ (Classical.decPred _) (exists_ermIdxZero hℱ_ne hd hℱ_comp S)
  | k + 1, S =>
      @Nat.find _ (Classical.decPred _)
        (exists_ermStep hd hℱ_comp k (ermIdx hℱ_ne hd hℱ_comp m k S) S)

private lemma ermIdx_ballVal_eq {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) {d : ℕ → ℱ}
    (hd : DenseRange d) (hℱ_comp : IsCompact ℱ) {m : ℕ} (S : Fin m → ℰ × V) :
    ∀ k : ℕ, ermBallVal d (ermIdx hℱ_ne hd hℱ_comp m k S) k S = ermMinVal d S
  | 0 => @Nat.find_spec _ (Classical.decPred _) (exists_ermIdxZero hℱ_ne hd hℱ_comp S)
  | k + 1 =>
      ((@Nat.find_spec _ (Classical.decPred _)
        (exists_ermStep hd hℱ_comp k (ermIdx hℱ_ne hd hℱ_comp m k S) S))
        (ermIdx_ballVal_eq hℱ_ne hd hℱ_comp S k)).2

private lemma ermIdx_dist_succ {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) {d : ℕ → ℱ}
    (hd : DenseRange d) (hℱ_comp : IsCompact ℱ) {m : ℕ} (S : Fin m → ℰ × V) (k : ℕ) :
    dist (d (ermIdx hℱ_ne hd hℱ_comp m k S) : C(ℰ, V))
        (d (ermIdx hℱ_ne hd hℱ_comp m (k + 1) S)) ≤
      (3 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k := by
  have hstep := ((@Nat.find_spec _ (Classical.decPred _)
    (exists_ermStep hd hℱ_comp k (ermIdx hℱ_ne hd hℱ_comp m k S) S))
    (ermIdx_ballVal_eq hℱ_ne hd hℱ_comp S k)).1
  rw [dist_comm]
  refine hstep.le.trans ?_
  rw [pow_succ]
  linarith

private lemma tendsto_ermIdx {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) {d : ℕ → ℱ}
    (hd : DenseRange d) (hℱ_comp : IsCompact ℱ) {m : ℕ} (S : Fin m → ℰ × V) :
    ∃ f ∈ ℱ, IsEmpiricalTarget S ℱ f ∧
      Tendsto (fun k : ℕ ↦ (d (ermIdx hℱ_ne hd hℱ_comp m k S) : C(ℰ, V))) atTop (𝓝 f) := by
  have hcauchy : CauchySeq
      (fun k : ℕ ↦ (d (ermIdx hℱ_ne hd hℱ_comp m k S) : C(ℰ, V))) :=
    cauchySeq_of_le_geometric (2⁻¹ : ℝ) (3 / 2 : ℝ) (by norm_num)
      (ermIdx_dist_succ hℱ_ne hd hℱ_comp S)
  obtain ⟨f, hf_mem, hf_tendsto⟩ := cauchySeq_tendsto_of_isComplete hℱ_comp.isComplete
    (fun k ↦ (d (ermIdx hℱ_ne hd hℱ_comp m k S)).2) hcauchy
  refine ⟨f, hf_mem, (isEmpiricalTarget_iff_eq_ermMinVal hd S hf_mem).mpr ?_, hf_tendsto⟩
  have hex_x : ∀ k : ℕ, ∃ x : ℱ,
      dist (x : C(ℰ, V)) (d (ermIdx hℱ_ne hd hℱ_comp m k S)) ≤ (2⁻¹ : ℝ) ^ k ∧
        empiricalError S (x : C(ℰ, V)) = ermMinVal d S :=
    fun k ↦ exists_mem_closedBall_of_ermBallVal_eq hd hℱ_comp _ k S
      (ermIdx_ballVal_eq hℱ_ne hd hℱ_comp S k)
  choose x hx_dist hx_err using hex_x
  have hx_tendsto : Tendsto (fun k : ℕ ↦ (x k : C(ℰ, V))) atTop (𝓝 f) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd1 : ∀ᶠ k : ℕ in atTop,
        dist (d (ermIdx hℱ_ne hd hℱ_comp m k S) : C(ℰ, V)) f < ε / 2 :=
      Metric.tendsto_nhds.mp hf_tendsto (ε / 2) (half_pos hε)
    have hd2 : ∀ᶠ k : ℕ in atTop, (2⁻¹ : ℝ) ^ k < ε / 2 :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).eventually
        (gt_mem_nhds (half_pos hε))
    filter_upwards [hd1, hd2] with k hk1 hk2
    calc
      dist (x k : C(ℰ, V)) f
        ≤ dist (x k : C(ℰ, V)) (d (ermIdx hℱ_ne hd hℱ_comp m k S)) +
            dist (d (ermIdx hℱ_ne hd hℱ_comp m k S) : C(ℰ, V)) f :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt (hx_dist k) hk2) hk1
      _ = ε := add_halves ε
  have herr_tendsto : Tendsto (fun k : ℕ ↦ empiricalError S (x k : C(ℰ, V))) atTop
      (𝓝 (empiricalError S f)) :=
    ((continuous_empiricalError S).tendsto f).comp hx_tendsto
  have hconst_tendsto : Tendsto (fun k : ℕ ↦ empiricalError S (x k : C(ℰ, V))) atTop
      (𝓝 (ermMinVal d S)) := by
    simp_rw [hx_err]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique herr_tendsto hconst_tendsto

end ErmHelpers

section CompactSetting

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]


/-! #### Borel-measurable ERM selector -/

private lemma measurable_ermIdx {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) {d : ℕ → ℱ}
    (hd : DenseRange d) (hℱ_comp : IsCompact ℱ) (m : ℕ) :
    ∀ k : ℕ, Measurable (ermIdx hℱ_ne hd hℱ_comp m k) := by
  have h_iInf : ∀ seq : ℕ → ℱ,
      Measurable (fun S : Fin m → ℰ × V ↦ ⨅ j : ℕ, empiricalError S (seq j : C(ℰ, V))) := by
    intro seq
    refine measurable_of_Iio fun r ↦ ?_
    have heq : (fun S : Fin m → ℰ × V ↦ ⨅ j : ℕ, empiricalError S (seq j : C(ℰ, V))) ⁻¹'
        Set.Iio r = ⋃ j : ℕ, {S | empiricalError S (seq j : C(ℰ, V)) < r} := by
      ext S
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq,
        ciInf_lt_iff (bddBelow_ermDense seq S)]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦
      measurableSet_lt (measurable_empiricalError m (seq j : C(ℰ, V))) measurable_const
  have hmin_meas : Measurable (ermMinVal d (m := m)) := h_iInf d
  have hball_meas : ∀ n k : ℕ, Measurable (ermBallVal d n k (m := m)) :=
    fun n k ↦ h_iInf (ermBallSeq d n k)
  intro k
  induction k with
  | zero =>
    classical
    exact measurable_find (exists_ermIdxZero hℱ_ne hd hℱ_comp) fun n ↦
      measurableSet_eq_fun (hball_meas n 0) hmin_meas
  | succ k ih =>
    classical
    let stepFn : ℕ → (Fin m → ℰ × V) → ℕ := fun prev S ↦
      @Nat.find _ (Classical.decPred _) (exists_ermStep hd hℱ_comp k prev S)
    have hstepFn_meas : ∀ prev : ℕ, Measurable (stepFn prev) := fun prev ↦ by
      refine measurable_find (exists_ermStep hd hℱ_comp k prev) fun n ↦ ?_
      have hA := measurableSet_eq_fun (hball_meas prev k) hmin_meas
      have hB := (MeasurableSet.const
        (dist (d n : C(ℰ, V)) (d prev) < (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ (k + 1))).inter
        (measurableSet_eq_fun (hball_meas n (k + 1)) hmin_meas)
      have heq_set : {S : Fin m → ℰ × V | ermStepPred d k prev S n} =
          {S | ermBallVal d prev k S = ermMinVal d S}ᶜ ∪
            {S | dist (d n : C(ℰ, V)) (d prev) < (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ (k + 1) ∧
              ermBallVal d n (k + 1) S = ermMinVal d S} := by
        ext S; simp [ermStepPred, imp_iff_not_or]
      rw [heq_set]; exact hA.compl.union hB
    intro A hA
    have heq : ermIdx hℱ_ne hd hℱ_comp m (k + 1) ⁻¹' A =
        ⋃ prev : ℕ, (ermIdx hℱ_ne hd hℱ_comp m k ⁻¹' {prev}) ∩ (stepFn prev ⁻¹' A) := by
      ext S; simp [ermIdx, stepFn]
    rw [heq]
    exact MeasurableSet.iUnion fun prev ↦
      (ih (measurableSet_singleton prev)).inter (hstepFn_meas prev hA)

/-- Existence of a Borel-measurable empirical risk minimizer selector `S ↦ f_S ∈ ℱ` on any
nonempty compact family `ℱ ⊆ C(ℰ, V)`. -/
theorem exists_measurable_ermSelector {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_comp : IsCompact ℱ) (m : ℕ) :
    ∃ sel : (Fin m → ℰ × V) → C(ℰ, V),
      Measurable sel ∧ ∀ S, IsEmpiricalTarget S ℱ (sel S) := by
  have _ : Nonempty ℱ := hℱ_ne.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℱ
  let sel : (Fin m → ℰ × V) → C(ℰ, V) := fun S ↦
    limUnder atTop fun k : ℕ ↦ (d (ermIdx hℱ_ne hd hℱ_comp m k S) : C(ℰ, V))
  have hseq_meas : ∀ k : ℕ,
      Measurable (fun S : Fin m → ℰ × V ↦ (d (ermIdx hℱ_ne hd hℱ_comp m k S) : C(ℰ, V))) :=
    fun k ↦ (measurable_of_countable fun n : ℕ ↦ (d n : C(ℰ, V))).comp
      (measurable_ermIdx hℱ_ne hd hℱ_comp m k)
  refine ⟨sel, ?_, fun S ↦ ?_⟩
  · refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr fun S ↦ ?_)
    obtain ⟨f, _, _, hf_tendsto⟩ := tendsto_ermIdx hℱ_ne hd hℱ_comp S
    rwa [show sel S = f from hf_tendsto.limUnder_eq]
  · obtain ⟨f, _, hf_emp, hf_tendsto⟩ := tendsto_ermIdx hℱ_ne hd hℱ_comp S
    rwa [show sel S = f from hf_tendsto.limUnder_eq]

/-- Borel-measurable empirical risk minimizer selector `S ↦ f_S ∈ ℱ` on a nonempty compact family
`ℱ ⊆ C(ℰ, V)`. -/
noncomputable def ermSelector {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ)
    (m : ℕ) : (Fin m → ℰ × V) → C(ℰ, V) :=
  (exists_measurable_ermSelector hℱ_ne hℱ_comp m).choose

/-- The empirical risk minimizer selector `ermSelector` is Borel-measurable from `(Fin m → ℰ × V)`
into `C(ℰ, V)`. -/
theorem measurable_ermSelector {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ)
    (m : ℕ) :
    Measurable (ermSelector hℱ_ne hℱ_comp m) :=
  (exists_measurable_ermSelector hℱ_ne hℱ_comp m).choose_spec.1

/-- For every sample `S`, `ermSelector hℱ_ne hℱ_comp m S` is an empirical target minimizer of
`empiricalError S` over `ℱ`. -/
theorem ermSelector_isEmpiricalTarget {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_comp : IsCompact ℱ) (m : ℕ) (S : Fin m → ℰ × V) :
    IsEmpiricalTarget S ℱ (ermSelector hℱ_ne hℱ_comp m S) :=
  (exists_measurable_ermSelector hℱ_ne hℱ_comp m).choose_spec.2 S

/-- The measurable selector `ermSelector` always takes values in `ℱ`. -/
theorem ermSelector_mem {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ)
    (m : ℕ) (S : Fin m → ℰ × V) :
    ermSelector hℱ_ne hℱ_comp m S ∈ ℱ :=
  (ermSelector_isEmpiricalTarget hℱ_ne hℱ_comp m S).1


end CompactSetting

end Papers.arxiv_1911_05482
