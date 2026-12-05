module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Sebastián A. Pérez, "A
   formula for the local metric pressure", arXiv:1901.07198, https://arxiv.org/abs/1901.07198v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_07198.WeakGibbs
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.MetricSpace.PiNat

import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Intended-Domain Joint Witnesses and Infinite-Entropy Erratum Counterexample (`arXiv:1901.07198v1`)

This module provides two genuine compact-metric dynamical constructions for `arXiv:1901.07198v1`:

1. **Intended-domain joint witness for Theorem A and Corollary I**: on the Cantor space `ℕ →
Bool` equipped with
   `PiNat.metricSpaceOfDiscreteUniformity` and the continuous one-sided shift `shift Bool`, we
   construct the biased `(2/3, 1/3)` Bernoulli product measure `cantorGibbsMeasure` and the
   non-constant, non-coboundary continuous cylinder potential
   `cantorPotential (x) = if x 0 then 0 else log 2`. We prove that `cantorGibbsMeasure` is Borel,
   non-atomic (`NullSingletonClass`), shift-invariant, ergodic, Gibbs (`IsGibbs`), weak-Gibbs
   (`IsWeakGibbs`), and an equilibrium state (`IsEquilibriumState`) with positive finite metric and
   topological entropies and `topologicalPressure = log 3`, while the invariant Dirac mass at
   `const false` is neither weak-Gibbs nor an equilibrium state.
2. **Compiling counterexample to the literal un-repaired statement of Theorem A
   (`README.md#formalization-notes`)**:
   on the countable Cantor-cube product `ℕ → (ℕ → Bool)` equipped with `PiCountable.metricSpace`,
   the continuous shift `shift (ℕ → Bool)`, and the infinite product of uniform Cantor Bernoulli
   measures, all standing and local hypotheses of Theorem A hold (compact metric space, continuous
   `f`, arbitrary continuous `φ`, Borel non-atomic `f`-invariant ergodic probability measure `μ`),
   yet `HasLocalPressure f φ μ z ⊤` holds at **every** point `z`, `kolmogorovSinaiEntropy f μ = ⊤`,
   `freeEnergy f φ μ = ⊤`, and no real-valued map `P : Z → ℝ` can match the local pressure `μ`-a.e.
   or integrate to `freeEnergy f φ μ`.

## Main declarations

- `Papers.arxiv_1901_07198.biasedBoolMeasure`,
  `Papers.arxiv_1901_07198.cantorGibbsMeasure`,
  `Papers.arxiv_1901_07198.cantorPotential`.
- `Papers.arxiv_1901_07198.cantorGibbs_joint_witness`,
  `Papers.arxiv_1901_07198.not_isEquilibriumState_cantor_dirac_false`.
- `Papers.arxiv_1901_07198.uniformCantorMeasure`,
  `Papers.arxiv_1901_07198.infiniteEntropyShiftMeasure`,
  `Papers.arxiv_1901_07198.infiniteEntropy_counterexample_theoremA`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1901.07198v1`):
- Joint non-vacuity and separation for , , and :
  `cantorGibbs_joint_witness`, `not_isEquilibriumState_cantor_dirac_false`.
- Counterexample for `README.md#formalization-notes` on  (lines 135–139 vs. line
  199):
  `infiniteEntropy_counterexample_theoremA`.

## Formalization Notes

Documents and proves the infinite-entropy counterexample to Theorem A (, lines
135–139) when the finiteness hypothesis assumed on line 199 is omitted; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1901_07198

open Dynamics Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal EReal Topology

/-- Scoped `PiNat` metric on the Cantor space `ℕ → Bool` compatible with the product uniformity. -/
noncomputable scoped instance instMetricSpaceCantor : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpaceOfDiscreteUniformity fun _ ↦ DiscreteUniformity.eq_principal_setRelId Bool

/-- Scoped `PiCountable` metric on the countable Cantor cube `ℕ → (ℕ → Bool)` compatible with the
product uniformity. -/
noncomputable scoped instance instMetricSpaceCantorCube : MetricSpace (ℕ → (ℕ → Bool)) :=
  PiCountable.metricSpace

/-! ### Section 1: Non-Degenerate Biased Ruelle–Gibbs Cantor Shift Witness -/

section CantorGibbsWitness

/-- Biased `(2/3, 1/3)` probability measure on `Bool` assigning mass `2/3` to `false` and `1/3`
to `true`. -/
noncomputable def biasedBoolMeasure : Measure Bool :=
  ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac false +
    ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac true

/-- Definitional unfolding of `biasedBoolMeasure`. -/
lemma biasedBoolMeasure_def :
    biasedBoolMeasure =
      ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac false +
        ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac true := by rfl

/-- `biasedBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBiasedBoolMeasure : IsProbabilityMeasure biasedBoolMeasure where
  measure_univ := by
    rw [biasedBoolMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 2 / 3) (by positivity : (0 : ℝ) ≤ 1 / 3)]
    norm_num

/-- Biased Bernoulli `(2/3, 1/3)` product measure on the Cantor space `ℕ → Bool`. -/
noncomputable def cantorGibbsMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ biasedBoolMeasure

/-- Definitional unfolding of `cantorGibbsMeasure`. -/
lemma cantorGibbsMeasure_def :
    cantorGibbsMeasure = Measure.infinitePi fun _ : ℕ ↦ biasedBoolMeasure := by rfl

/-- `cantorGibbsMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureCantorGibbsMeasure :
    IsProbabilityMeasure cantorGibbsMeasure := by
  rw [cantorGibbsMeasure_def]
  infer_instance

/-- Continuous cylinder potential `φ(x) = if x 0 then 0 else log 2` on `ℕ → Bool`. -/
noncomputable def cantorPotential (x : ℕ → Bool) : ℝ :=
  if x 0 then 0 else Real.log 2

/-- Definitional unfolding of `cantorPotential`. -/
lemma cantorPotential_def (x : ℕ → Bool) :
    cantorPotential x = if x 0 then 0 else Real.log 2 := by rfl

private lemma biasedBoolMeasure_singleton (b : Bool) :
    biasedBoolMeasure {b} =
      ENNReal.ofReal (Real.exp (-Real.log 3 + if b then 0 else Real.log 2)) := by
  rw [biasedBoolMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton b),
    Measure.dirac_apply' _ (MeasurableSet.singleton b), smul_eq_mul, smul_eq_mul]
  cases b
  · have h1 : ({false} : Set Bool).indicator 1 false = (1 : ℝ≥0∞) :=
      Set.indicator_of_mem (Set.mem_singleton false) 1
    have h2 : ({false} : Set Bool).indicator 1 true = (0 : ℝ≥0∞) :=
      Set.indicator_of_notMem (by decide) 1
    rw [h1, h2, mul_one, mul_zero, add_zero]
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  · have h1 : ({true} : Set Bool).indicator 1 false = (0 : ℝ≥0∞) :=
      Set.indicator_of_notMem (by decide) 1
    have h2 : ({true} : Set Bool).indicator 1 true = (1 : ℝ≥0∞) :=
      Set.indicator_of_mem (Set.mem_singleton true) 1
    rw [h1, h2, mul_zero, mul_one, zero_add]
    congr 1
    simp only [↓reduceIte, add_zero]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    ring

private lemma biasedBoolMeasure_singleton_le (b : Bool) :
    biasedBoolMeasure {b} ≤ ENNReal.ofReal (2 / 3 : ℝ) := by
  rw [biasedBoolMeasure_singleton]
  refine ENNReal.ofReal_le_ofReal ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  · simp only [↓reduceIte, add_zero]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    linarith

private lemma biasedBoolMeasure_real_singleton (b : Bool) :
    biasedBoolMeasure.real {b} = Real.exp (-Real.log 3 + if b then 0 else Real.log 2) := by
  rw [Measure.real_def, biasedBoolMeasure_singleton, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma cantorGibbsMeasure_cylinder (m : ℕ) (x : ℕ → Bool) :
    cantorGibbsMeasure ((Finset.range m : Set ℕ).pi fun i ↦ {x i}) =
      ∏ i ∈ Finset.range m, biasedBoolMeasure {x i} := by
  rw [cantorGibbsMeasure_def, Measure.infinitePi_pi (fun _ : ℕ ↦ biasedBoolMeasure)
    (fun _ _ ↦ MeasurableSet.singleton _)]

/-- `cantorGibbsMeasure` is non-atomic (`NullSingletonClass`). -/
instance instNullSingletonClassCantorGibbsMeasure : NullSingletonClass cantorGibbsMeasure where
  measure_singleton x := by
    refine le_antisymm ?_ bot_le
    have hle : ∀ m : ℕ, cantorGibbsMeasure {x} ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ m) := fun m ↦ by
      have hsub : ({x} : Set (ℕ → Bool)) ⊆ (Finset.range m : Set ℕ).pi fun i ↦ {x i} :=
        fun y hy i _ ↦ by rw [Set.mem_singleton_iff.mp hy]; exact Set.mem_singleton _
      refine (measure_mono hsub).trans ?_
      rw [cantorGibbsMeasure_cylinder]
      refine (Finset.prod_le_prod
        fun i _ ↦ biasedBoolMeasure_singleton_le (x i)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_range, ENNReal.ofReal_pow (by positivity)]
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    exact ge_of_tendsto htend (Eventually.of_forall hle)

private lemma exists_dyadic_interval_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < ε ∧ ε ≤ (1 / 2 : ℝ) ^ m := by
  classical
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε :=
    exists_pow_lt_of_lt_one hε.1 (by norm_num : (1 / 2 : ℝ) < 1)
  set k := Nat.find hex
  have hk_spec : (1 / 2 : ℝ) ^ k < ε := Nat.find_spec hex
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero] at hk_spec
    exact absurd hk_spec (not_lt.mpr hε.2.le)
  refine ⟨k - 1, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
  · exact not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one))

private lemma shift_bool_iterate_apply (j : ℕ) (x : ℕ → Bool) (i : ℕ) :
    ((shift Bool)^[j] x) i = x (j + i) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply, add_right_comm, add_assoc]

private lemma bowenBall_shift_bool_eq_cylinder {n m : ℕ} (hn : 1 ≤ n) (x : ℕ → Bool) {ε : ℝ}
    (hε_low : (1 / 2 : ℝ) ^ (m + 1) < ε) (hε_high : ε ≤ (1 / 2 : ℝ) ^ m) :
    bowenBall (shift Bool) n x ε = (Finset.range (n + m) : Set ℕ).pi fun t ↦ {x t} := by
  ext y
  simp only [mem_bowenBall_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
    Set.mem_singleton_iff]
  constructor
  · intro hy t ht
    by_cases htn : t < n
    · have hd := (hy t htn).trans_le hε_high
      have heq := PiNat.apply_eq_of_dist_lt hd (Nat.zero_le m)
      simpa [shift_bool_iterate_apply] using heq
    · have hn1 : n - 1 < n := Nat.sub_lt hn zero_lt_one
      have hi : t - (n - 1) ≤ m := by omega
      have hd := (hy (n - 1) hn1).trans_le hε_high
      have heq := PiNat.apply_eq_of_dist_lt hd hi
      rw [shift_bool_iterate_apply, shift_bool_iterate_apply] at heq
      have hidx : n - 1 + (t - (n - 1)) = t := by omega
      rwa [hidx] at heq
  · intro hy j hj
    set u := (shift Bool)^[j] y
    set v := (shift Bool)^[j] x
    by_cases huv : u = v
    · rw [huv, dist_self]
      exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1)).trans hε_low
    · rw [PiNat.dist_eq_of_ne huv]
      have hfd : m + 1 ≤ PiNat.firstDiff u v := by
        by_contra hlt
        have hne := PiNat.apply_firstDiff_ne huv
        have heq : u (PiNat.firstDiff u v) = v (PiNat.firstDiff u v) := by
          simp only [u, v, shift_bool_iterate_apply]
          exact hy (j + PiNat.firstDiff u v) (by omega)
        exact hne heq
      have hpow : (1 / 2 : ℝ) ^ PiNat.firstDiff u v ≤ (1 / 2 : ℝ) ^ (m + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hfd
      exact hpow.trans_lt hε_low

private lemma cantorGibbs_bowenBall_bounds :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : ℕ → Bool) {n : ℕ}, 1 ≤ n →
        δ⁻¹ ≤
            cantorGibbsMeasure.real (bowenBall (shift Bool) n x ε) /
              Real.exp (-Real.log 3 * (n : ℝ) + birkhoffSum (shift Bool) cantorPotential n x) ∧
          cantorGibbsMeasure.real (bowenBall (shift Bool) n x ε) /
            Real.exp (-Real.log 3 * (n : ℝ) + birkhoffSum (shift Bool) cantorPotential n x) ≤
              δ := by
  intro ε hε
  obtain ⟨m, hlow, hhigh⟩ := exists_dyadic_interval_of_mem_Ioo hε
  refine ⟨(3 : ℝ) ^ m, by positivity, fun x {n} hn ↦ ?_⟩
  have hball := bowenBall_shift_bool_eq_cylinder hn x hlow hhigh
  have hmeas : cantorGibbsMeasure.real (bowenBall (shift Bool) n x ε) =
      ∏ t ∈ Finset.range (n + m), biasedBoolMeasure.real {x t} := by
    rw [hball, Measure.real_def, cantorGibbsMeasure_cylinder, ENNReal.toReal_prod]
    rfl
  have hsplit : (∏ t ∈ Finset.range (n + m), biasedBoolMeasure.real {x t}) =
      (∏ t ∈ Finset.range n, biasedBoolMeasure.real {x t}) *
        (∏ k ∈ Finset.range m, biasedBoolMeasure.real {x (n + k)}) :=
    Finset.prod_range_add _ n m
  have hfirst : (∏ t ∈ Finset.range n, biasedBoolMeasure.real {x t}) =
      Real.exp (-Real.log 3 * (n : ℝ) + birkhoffSum (shift Bool) cantorPotential n x) := by
    have hterm : ∀ t : ℕ, biasedBoolMeasure.real {x t} =
        Real.exp (-Real.log 3 + cantorPotential ((shift Bool)^[t] x)) := fun t ↦ by
      rw [biasedBoolMeasure_real_singleton, cantorPotential_def, shift_bool_iterate_apply, add_zero]
    simp_rw [hterm, ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_comm (n : ℝ) (-Real.log 3), birkhoffSum]
  rw [hmeas, hsplit, hfirst, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  refine ⟨?_, ?_⟩
  · rw [← inv_pow]
    have hge : ∀ k ∈ Finset.range m, (3 : ℝ)⁻¹ ≤ biasedBoolMeasure.real {x (n + k)} := fun k _ ↦ by
      rw [biasedBoolMeasure_real_singleton]
      cases x (n + k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3),
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        linarith
      · simp only [↓reduceIte, add_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        exact le_rfl
    calc ((3 : ℝ)⁻¹) ^ m = ∏ _k ∈ Finset.range m, (3 : ℝ)⁻¹ := by simp
      _ ≤ ∏ k ∈ Finset.range m, biasedBoolMeasure.real {x (n + k)} := by
          gcongr with k hk; exact hge k hk
  · have hle1 : (∏ k ∈ Finset.range m, biasedBoolMeasure.real {x (n + k)}) ≤ 1 := by
      calc (∏ k ∈ Finset.range m, biasedBoolMeasure.real {x (n + k)})
          ≤ ∏ _k ∈ Finset.range m, (1 : ℝ) := by
            gcongr with k
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        _ = 1 := by simp
    exact hle1.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))

/-- **Intended-domain joint non-vacuity theorem**: on the Cantor space `ℕ → Bool` (`PiNat` metric),
`(shift Bool, cantorPotential, cantorGibbsMeasure)` simultaneously satisfies all standing and local
hypotheses of Theorem A, Lemma 2.1, and Corollary I, with non-cohomologous-to-constant
potential, non-atomic ergodic Gibbs measure,
positive finite entropies, and `topologicalPressure = log 3`. -/
theorem cantorGibbs_joint_witness :
    CompactSpace (ℕ → Bool) ∧
      Infinite (ℕ → Bool) ∧
      Continuous (shift Bool) ∧
      Continuous cantorPotential ∧
      (¬ ∃ (c : ℝ) (u : (ℕ → Bool) → ℝ), ∀ x, cantorPotential x = c + u (shift Bool x) - u x) ∧
      IsProbabilityMeasure cantorGibbsMeasure ∧
      NullSingletonClass cantorGibbsMeasure ∧
      Ergodic (shift Bool) cantorGibbsMeasure ∧
      0 < kolmogorovSinaiEntropy (shift Bool) cantorGibbsMeasure ∧
      kolmogorovSinaiEntropy (shift Bool) cantorGibbsMeasure < ⊤ ∧
      coverEntropy (shift Bool) (Set.univ : Set (ℕ → Bool)) < ⊤ ∧
      topologicalPressure (shift Bool) cantorPotential Set.univ = (Real.log 3 : EReal) ∧
      IsGibbs (shift Bool) cantorPotential cantorGibbsMeasure ∧
      IsWeakGibbs (shift Bool) cantorPotential cantorGibbsMeasure ∧
      IsEquilibriumState (shift Bool) cantorPotential cantorGibbsMeasure := by
  have hcont_f : Continuous (shift Bool) := continuous_pi fun i ↦ continuous_apply (i + 1)
  have hcont_φ : Continuous cantorPotential := by
    have h0 : Continuous fun b : Bool ↦ if b then (0 : ℝ) else Real.log 2 :=
      continuous_of_discreteTopology
    exact h0.comp (continuous_apply 0)
  have hnot_cob :
      ¬ ∃ (c : ℝ) (u : (ℕ → Bool) → ℝ), ∀ x, cantorPotential x = c + u (shift Bool x) - u x := by
    rintro ⟨c, u, hu⟩
    have ht := hu (fun _ ↦ true)
    have hf := hu (fun _ ↦ false)
    have hst : shift Bool (fun _ ↦ true) = (fun _ ↦ true) := funext fun _ ↦ rfl
    have hsf : shift Bool (fun _ ↦ false) = (fun _ ↦ false) := funext fun _ ↦ rfl
    rw [hst, cantorPotential_def] at ht
    rw [hsf, cantorPotential_def] at hf
    simp only [↓reduceIte, Bool.false_eq_true] at ht hf
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    linarith
  have hErg : Ergodic (shift Bool) cantorGibbsMeasure := by
    rw [cantorGibbsMeasure_def]
    exact Measure.ergodic_shift_infinitePi_const biasedBoolMeasure
  have hmp : MeasurePreserving (shift Bool) cantorGibbsMeasure cantorGibbsMeasure :=
    hErg.toMeasurePreserving
  obtain ⟨hP_eq, hg, hwg, heq⟩ := isGibbs_and_pressure_eq_of_bowenBall_bounds hcont_f hcont_φ hmp
    zero_lt_one cantorGibbs_bowenBall_bounds
  have hent_lt : coverEntropy (shift Bool) (Set.univ : Set (ℕ → Bool)) < ⊤ :=
    (topologicalPressure_lt_top_iff_coverEntropy_lt_top (shift Bool) hcont_φ).mp
      (hP_eq ▸ EReal.coe_lt_top _)
  have hks_eq : kolmogorovSinaiEntropy (shift Bool) cantorGibbsMeasure =
      ENNReal.ofReal (∑ b : Bool, Real.negMulLog (biasedBoolMeasure.real {b})) := by
    rw [cantorGibbsMeasure_def]
    exact kolmogorovSinaiEntropy_shift_infinitePi biasedBoolMeasure
  have hks_pos : 0 < kolmogorovSinaiEntropy (shift Bool) cantorGibbsMeasure := by
    rw [hks_eq, ENNReal.ofReal_pos, Fintype.sum_bool]
    have ht : biasedBoolMeasure.real {true} = 1 / 3 := by
      rw [biasedBoolMeasure_real_singleton]
      simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hf : biasedBoolMeasure.real {false} = 2 / 3 := by
      rw [biasedBoolMeasure_real_singleton]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3),
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [ht, hf]
    have h1 : 0 < Real.negMulLog (1 / 3 : ℝ) := by
      rw [Real.negMulLog, neg_mul, neg_pos]
      exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    have h2 : 0 < Real.negMulLog (2 / 3 : ℝ) := by
      rw [Real.negMulLog, neg_mul, neg_pos]
      exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    linarith
  have hks_lt : kolmogorovSinaiEntropy (shift Bool) cantorGibbsMeasure < ⊤ := by
    rw [hks_eq]; exact ENNReal.ofReal_lt_top
  have hinf : Infinite (ℕ → Bool) := Infinite.of_injective
    (fun k : ℕ ↦ fun i : ℕ ↦ decide (i = k)) fun a b hab ↦ by
      by_contra hne
      have h := congrFun hab a
      simp [hne] at h
  exact ⟨inferInstance, hinf, hcont_f, hcont_φ, hnot_cob, inferInstance, inferInstance, hErg,
    hks_pos, hks_lt, hent_lt, hP_eq, hg, hwg, heq⟩

/-- Separation witness: on `(ℕ → Bool, shift Bool, cantorPotential)`, the shift-invariant Dirac
measure at `fun _ ↦ false` has free energy `log 2 < log 3` and is neither an equilibrium state nor
weak-Gibbs. -/
theorem not_isEquilibriumState_cantor_dirac_false :
    MeasurePreserving (shift Bool) (Measure.dirac (fun _ : ℕ ↦ false))
      (Measure.dirac (fun _ : ℕ ↦ false)) ∧
      ¬ IsEquilibriumState (shift Bool) cantorPotential (Measure.dirac (fun _ : ℕ ↦ false)) ∧
      ¬ IsWeakGibbs (shift Bool) cantorPotential (Measure.dirac (fun _ : ℕ ↦ false)) := by
  let x₀ : ℕ → Bool := fun _ ↦ false
  have hx₀ : shift Bool x₀ = x₀ := funext fun _ ↦ rfl
  have hcont_f : Continuous (shift Bool) := continuous_pi fun i ↦ continuous_apply (i + 1)
  have hcont_φ : Continuous cantorPotential :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (0 : ℝ) else Real.log 2)).comp
      (continuous_apply 0)
  have hmp : MeasurePreserving (shift Bool) (Measure.dirac x₀) (Measure.dirac x₀) :=
    ⟨hcont_f.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hcont_f.measurable hs,
        Measure.dirac_apply' _ (hcont_f.measurable hs), Measure.dirac_apply' _ hs]
      have hmem : x₀ ∈ shift Bool ⁻¹' s ↔ x₀ ∈ s := by rw [Set.mem_preimage, hx₀]
      by_cases hx : x₀ ∈ s
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem ( mt hmem.mp hx ), Set.indicator_of_notMem hx]⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hP_eq, _, _, _⟩ := cantorGibbs_joint_witness
  have hnot_eq : ¬ IsEquilibriumState (shift Bool) cantorPotential (Measure.dirac x₀) := by
    intro heq
    have hfe := heq.freeEnergy_eq_pressure
    have hae_id : ∀ᵐ x ∂(Measure.dirac x₀), shift Bool x = x := by
      rw [ae_iff]
      refine measure_mono_null (t := {x₀}ᶜ) (fun x hx hmem ↦
        hx (Set.mem_singleton_iff.mp hmem ▸ hx₀)) ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton x₀).compl]
      exact Set.indicator_of_notMem (by simp) 1
    rw [hP_eq, EReal.coe_eq_coe_iff, measureFreeEnergy_eq_integral_of_ae_eq_id hae_id,
      integral_dirac, cantorPotential_def] at hfe
    simp only [x₀, Bool.false_eq_true, ↓reduceIte] at hfe
    have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hnot_wg : ¬ IsWeakGibbs (shift Bool) cantorPotential (Measure.dirac x₀) :=
    fun hwg ↦ hnot_eq (isWeakGibbs_isEquilibriumState hcont_f hcont_φ hmp hwg)
  exact ⟨hmp, hnot_eq, hnot_wg⟩

end CantorGibbsWitness

/-! ### Section 2: Infinite-Entropy Non-Atomic Ergodic Counterexample to Un-repaired Theorem A -/

section InfiniteEntropyCounterexample

/-- Uniform coin-flip Bernoulli measure on `ℕ → Bool`. -/
noncomputable def uniformCantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)

/-- Definitional unfolding of `uniformCantorMeasure`. -/
lemma uniformCantorMeasure_def :
    uniformCantorMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool) := by
  rfl

/-- `uniformCantorMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureUniformCantor :
    IsProbabilityMeasure uniformCantorMeasure := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [uniformCantorMeasure_def]
  infer_instance

/-- Infinite product of uniform Cantor measures on `ℕ → (ℕ → Bool)`. -/
noncomputable def infiniteEntropyShiftMeasure : Measure (ℕ → (ℕ → Bool)) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformCantorMeasure

/-- Definitional unfolding of `infiniteEntropyShiftMeasure`. -/
lemma infiniteEntropyShiftMeasure_def :
    infiniteEntropyShiftMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformCantorMeasure := by rfl

/-- `infiniteEntropyShiftMeasure` is a probability measure. -/
instance instIsProbabilityMeasureInfiniteEntropyShift :
    IsProbabilityMeasure infiniteEntropyShiftMeasure := by
  rw [infiniteEntropyShiftMeasure_def]
  infer_instance

private lemma uniformCantorMeasure_cylinder (k : ℕ) (y : ℕ → Bool) :
    uniformCantorMeasure ((Finset.range k : Set ℕ).pi fun i ↦ {y i}) = (2 : ℝ≥0∞)⁻¹ ^ k := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsing : ∀ b : Bool, uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    simp only [uniformOn_univ, Measure.count_singleton]; norm_num
  rw [uniformCantorMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _)]
  simp_rw [hsing, Finset.prod_const, Finset.card_range]

/-- `infiniteEntropyShiftMeasure` is non-atomic (`NullSingletonClass`). -/
instance instNullSingletonClassInfiniteEntropyShift :
    NullSingletonClass infiniteEntropyShiftMeasure where
  measure_singleton z := by
    have hsing_y : uniformCantorMeasure {z 0} = 0 := by
      refine le_antisymm ?_ bot_le
      have hle : ∀ k : ℕ, uniformCantorMeasure {z 0} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := fun k ↦ by
        rw [← uniformCantorMeasure_cylinder k (z 0)]
        exact measure_mono fun y hy i _ ↦ by
          rw [Set.mem_singleton_iff.mp hy]; exact Set.mem_singleton _
      have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      exact ge_of_tendsto htend (Eventually.of_forall hle)
    refine le_antisymm ?_ bot_le
    have hsub : ({z} : Set (ℕ → (ℕ → Bool))) ⊆
        (Finset.range 1 : Set ℕ).pi fun j ↦ {z j} :=
      fun w hw j _ ↦ by rw [Set.mem_singleton_iff.mp hw]; exact Set.mem_singleton _
    refine (measure_mono hsub).trans ?_
    rw [infiniteEntropyShiftMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _),
      Finset.prod_range_one, hsing_y]

private lemma ereal_eq_top_of_forall_coe_le {x : EReal}
    (h : ∀ c : ℝ, (c : EReal) ≤ x) : x = ⊤ := by
  cases x with
  | top => rfl
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r =>
    have h1 := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith

/-- **Counterexample to un-repaired Theorem A (, `README.md#formalization-notes`)**:
on the compact
metric space `Z = ℕ → (ℕ → Bool)` (`PiCountable` over `PiNat`), the continuous shift
`f = shift (ℕ → Bool)` and `μ = infiniteEntropyShiftMeasure` satisfy **all** standing and local
hypotheses of Theorem A (compact metric space, Borel probability measure, non-atomic, `f`-invariant,
and ergodic), yet for **every** continuous potential `φ : Z → ℝ`:
1. `HasLocalPressure f φ μ z ⊤` holds at **every** point `z ∈ Z`;
2. `kolmogorovSinaiEntropy f μ = ⊤`, `freeEnergy f φ μ = ⊤`, and
   `topologicalPressure f φ Set.univ = ⊤`;
3. there exists **no** real-valued map `P : Z → ℝ` matching the local pressure `μ`-a.e., and no
   `μ`-integrable map `P : Z → ℝ` with `(∫ z, P z ∂μ : EReal) = freeEnergy f φ μ`. -/
theorem infiniteEntropy_counterexample_theoremA :
    CompactSpace (ℕ → (ℕ → Bool)) ∧
      BorelSpace (ℕ → (ℕ → Bool)) ∧
      Continuous (shift (ℕ → Bool)) ∧
      IsProbabilityMeasure infiniteEntropyShiftMeasure ∧
      NullSingletonClass infiniteEntropyShiftMeasure ∧
      Ergodic (shift (ℕ → Bool)) infiniteEntropyShiftMeasure ∧
      kolmogorovSinaiEntropy (shift (ℕ → Bool)) infiniteEntropyShiftMeasure = ⊤ ∧
      ∀ {φ : (ℕ → (ℕ → Bool)) → ℝ}, Continuous φ →
        (∀ z : ℕ → (ℕ → Bool), HasLocalPressure (shift (ℕ → Bool)) φ
          infiniteEntropyShiftMeasure z ⊤) ∧
        freeEnergy (shift (ℕ → Bool)) φ infiniteEntropyShiftMeasure = ⊤ ∧
        topologicalPressure (shift (ℕ → Bool)) φ Set.univ = ⊤ ∧
        (¬ ∃ P : (ℕ → (ℕ → Bool)) → ℝ, ∀ᵐ z ∂infiniteEntropyShiftMeasure,
          HasLocalPressure (shift (ℕ → Bool)) φ infiniteEntropyShiftMeasure z (P z : EReal)) ∧
        (¬ ∃ P : (ℕ → (ℕ → Bool)) → ℝ, Integrable P infiniteEntropyShiftMeasure ∧
          ((∫ z, P z ∂infiniteEntropyShiftMeasure : ℝ) : EReal) =
            freeEnergy (shift (ℕ → Bool)) φ infiniteEntropyShiftMeasure) := by
  let f : (ℕ → (ℕ → Bool)) → (ℕ → (ℕ → Bool)) := shift (ℕ → Bool)
  let μ : Measure (ℕ → (ℕ → Bool)) := infiniteEntropyShiftMeasure
  have hcont_f : Continuous f := continuous_pi fun j ↦ continuous_apply (j + 1)
  have hErg : Ergodic f μ := by
    rw [show μ = Measure.infinitePi fun _ : ℕ ↦ uniformCantorMeasure by
      exact infiniteEntropyShiftMeasure_def]
    exact Measure.ergodic_shift_infinitePi_const uniformCantorMeasure
  have hloc_top : ∀ {φ : (ℕ → (ℕ → Bool)) → ℝ}, Continuous φ →
      ∀ z : ℕ → (ℕ → Bool), HasLocalPressure f φ μ z ⊤ := by
    intro φ hφ z
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hφ).isBounded
    have hφ_ge : ∀ w : ℕ → (ℕ → Bool), -M ≤ φ w := fun w ↦ by
      have habs : |φ w| ≤ M := by
        simpa [Real.norm_eq_abs] using hM (φ w) (mem_image_of_mem φ (Set.mem_univ w))
      linarith [neg_abs_le (φ w)]
    have hscale_ge : ∀ k : ℕ, 1 ≤ k →
        (((k : ℝ) * Real.log 2 - M : ℝ) : EReal) ≤
          localLowerScalePressure f φ μ z ((1 / 2 : ℝ) ^ k) := by
      intro k hk
      have hε_lt_one : (1 / 2 : ℝ) ^ k < 2⁻¹ ^ Encodable.encode (0 : ℕ) := by
        have henc : Encodable.encode (0 : ℕ) = 0 := by decide
        rw [henc, pow_zero]
        exact pow_lt_one₀ (by positivity) (by norm_num) (by omega)
      have hmeas_le : ∀ n : ℕ,
          μ (bowenBall f n z ((1 / 2 : ℝ) ^ k)) ≤ ((2 : ℝ≥0∞)⁻¹ ^ k) ^ n := fun n ↦ by
        let cyl : ℕ → Set (ℕ → Bool) := fun j ↦
          (Finset.range k : Set ℕ).pi fun i ↦ {z j i}
        have hsub : bowenBall f n z ((1 / 2 : ℝ) ^ k) ⊆
            (Finset.range n : Set ℕ).pi fun j ↦ cyl j := by
          intro w hw j hj i hi
          rw [Finset.mem_coe, Finset.mem_range] at hj hi
          have hd_z : dist (f^[j] w) (f^[j] z) < (1 / 2 : ℝ) ^ k :=
            mem_bowenBall_iff.mp hw j hj
          have hd_0 : dist ((f^[j] w) 0) ((f^[j] z) 0) < (1 / 2 : ℝ) ^ k :=
            (PiCountable.dist_le_dist_pi_of_dist_lt (hd_z.trans hε_lt_one)).trans_lt hd_z
          have heq_i := PiNat.apply_eq_of_dist_lt hd_0 hi.le
          have hiter : ∀ (m : ℕ) (u : ℕ → (ℕ → Bool)), (f^[m] u) 0 = u m := fun m u ↦ by
            induction m generalizing u with
            | zero => rfl
            | succ m ih => rw [Function.iterate_succ_apply, ih]; exact shift_apply u m
          rw [hiter j w, hiter j z] at heq_i
          exact Set.mem_singleton_iff.mpr heq_i
        have hcyl_meas : ∀ j : ℕ, MeasurableSet (cyl j) := fun j ↦
          MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.singleton _
        refine (measure_mono hsub).trans ?_
        rw [show μ = Measure.infinitePi fun _ : ℕ ↦ uniformCantorMeasure by
            exact infiniteEntropyShiftMeasure_def,
          Measure.infinitePi_pi _ (fun j _ ↦ hcyl_meas j)]
        simp_rw [cyl, uniformCantorMeasure_cylinder, Finset.prod_const, Finset.card_range]
        exact le_rfl
      rw [localLowerScalePressure_def]
      rw [← liminf_const (f := atTop (α := ℕ)) (((k : ℝ) * Real.log 2 - M : ℝ) : EReal)]
      refine liminf_le_liminf ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hinv_ge : ((2 : ℝ≥0∞) ^ (k * n)) ≤ (μ (bowenBall f n z ((1 / 2 : ℝ) ^ k)))⁻¹ := by
        have h1 := ENNReal.inv_le_inv' (hmeas_le n)
        rwa [← pow_mul, ENNReal.inv_pow, inv_inv] at h1
      have hlog_ge : (((k : ℝ) * (n : ℝ) * Real.log 2 : ℝ) : EReal) ≤
          ENNReal.log (μ (bowenBall f n z ((1 / 2 : ℝ) ^ k)))⁻¹ := by
        refine le_trans ?_ (ENNReal.log_le_log hinv_ge)
        have hpow_eq : ((2 : ℝ≥0∞) ^ (k * n)) = ENNReal.ofReal ((2 : ℝ) ^ (k * n)) := by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        rw [hpow_eq, ENNReal.log_ofReal_of_pos (by positivity), Real.log_pow, Nat.cast_mul,
          mul_assoc]
      have hbirk_ge : -(n : ℝ) * M ≤ birkhoffSum f φ n z := by
        calc -(n : ℝ) * M = ∑ _i ∈ Finset.range n, (-M) := by simp [mul_comm]
          _ ≤ ∑ i ∈ Finset.range n, φ (f^[i] z) := Finset.sum_le_sum fun i _ ↦ hφ_ge _
          _ = birkhoffSum f φ n z := rfl
      have hsum_ge : ((((k : ℝ) * Real.log 2 - M) * (n : ℝ) : ℝ) : EReal) ≤
          ENNReal.log (μ (bowenBall f n z ((1 / 2 : ℝ) ^ k)))⁻¹ +
            ((birkhoffSum f φ n z : ℝ) : EReal) := by
        have hcoe : ((((k : ℝ) * Real.log 2 - M) * (n : ℝ) : ℝ) : EReal) =
            (((k : ℝ) * (n : ℝ) * Real.log 2 : ℝ) : EReal) + ((-(n : ℝ) * M : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        rw [hcoe]
        exact add_le_add hlog_ge (EReal.coe_le_coe_iff.mpr hbirk_ge)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_lhs : ((((k : ℝ) * Real.log 2 - M) * (n : ℝ) : ℝ) : EReal) / (n : EReal) =
          (((k : ℝ) * Real.log 2 - M : ℝ) : EReal) := by
        rw [← EReal.coe_natCast, ← EReal.coe_div, mul_div_cancel_right₀ _ hn0]
      rw [← hdiv_lhs]
      exact EReal.monotone_div_right_of_nonneg n.cast_nonneg' hsum_ge
    have hlow_top : localLowerPressure f φ μ z = ⊤ := by
      refine ereal_eq_top_of_forall_coe_le fun c ↦ ?_
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      obtain ⟨k, hk⟩ := exists_nat_gt ((c + M) / Real.log 2)
      have hk1 : 1 ≤ max k 1 := le_max_right k 1
      have hkc : c ≤ ((max k 1 : ℕ) : ℝ) * Real.log 2 - M := by
        have hk_le : (k : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left k 1)
        have hmul : c + M < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hk
        nlinarith
      exact (EReal.coe_le_coe_iff.mpr hkc).trans
        ((hscale_ge (max k 1) hk1).trans
          (localLowerScalePressure_le_localLowerPressure f φ μ z (by positivity)))
    have hup_top : localUpperPressure f φ μ z = ⊤ :=
      top_le_iff.mp (hlow_top ▸ localLowerPressure_le_upper f φ μ z)
    rw [hasLocalPressure_iff]
    exact ⟨hlow_top, hup_top⟩
  have hfe_top : ∀ {φ : (ℕ → (ℕ → Bool)) → ℝ}, Continuous φ → freeEnergy f φ μ = ⊤ := by
    intro φ hφ
    have hφ_int : Integrable φ μ := by
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hφ).isBounded
      exact Integrable.of_bound hφ.measurable.aestronglyMeasurable M
        (Eventually.of_forall fun z ↦ hM (φ z) (mem_image_of_mem φ (Set.mem_univ z)))
    have hae := ergodic_ae_hasLocalPressure_freeEnergy hcont_f hErg hφ_int
    obtain ⟨z₀, hz₀⟩ := hae.exists
    have htop := hloc_top hφ z₀
    rw [hasLocalPressure_iff] at hz₀ htop
    exact hz₀.2.symm.trans htop.2
  have hks_top : kolmogorovSinaiEntropy f μ = ⊤ := by
    have h0 := hfe_top (continuous_zero : Continuous (0 : (ℕ → (ℕ → Bool)) → ℝ))
    rw [freeEnergy_zero, EReal.coe_ennreal_eq_top_iff] at h0
    exact h0
  refine ⟨inferInstance, inferInstance, hcont_f, inferInstance, inferInstance, hErg, hks_top,
    fun {φ} hφ ↦ ⟨hloc_top hφ, hfe_top hφ, ?_, ?_, ?_⟩⟩
  · exact top_le_iff.mp ((hfe_top hφ) ▸
      freeEnergy_le_topologicalPressure hcont_f hφ hErg.toMeasurePreserving)
  · rintro ⟨P, hP_ae⟩
    obtain ⟨z₀, hz₀⟩ := hP_ae.exists
    have htop := hloc_top hφ z₀
    rw [hasLocalPressure_iff] at hz₀ htop
    exact EReal.coe_ne_top (P z₀) (hz₀.2.symm.trans htop.2)
  · rintro ⟨P, _, hP_int⟩
    rw [hfe_top hφ] at hP_int
    exact EReal.coe_ne_top _ hP_int

end InfiniteEntropyCounterexample

end Papers.arxiv_1901_07198
