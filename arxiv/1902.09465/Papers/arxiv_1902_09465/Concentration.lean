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

public import Cslib.Probability.PMF
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_1902_09465.Defs

import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anytime Non-Asymptotic Law of the Iterated Logarithm (Lemma 3)

This module proves Lemma 3 (`lem:probound`, `main.tex:569-582`) of LeJeune, Baraniuk, and Heckel
(`arXiv:1902.09465`), establishing the anytime concentration bound for both confidence functions
cited from Kaufmann, Cappé, and Garivier (2016, Lemma 7):

1. `betaGeneral`: `β(t, δ') = 2 log(125 log(1.12 t) / δ')` for all `δ ∈ (0, 1)`.
2. `betaSmall` (Footnote 2): `β(t, δ') = log(1/δ') + 3 log log(1/δ') + 1.5 log(1 + log t)` for all
   `δ ∈ (0, 0.05)`.

All results are proved under standard Lean axioms using Mathlib's `HasSubgaussianMGF` (Hoeffding's
lemma for `[0, 1]`-bounded variables), Optional Stopping
(`Submartingale.expected_stoppedValue_mono`) for Ville's maximal inequality, and dyadic epoch
peeling (`t ∈ [2^k, 2^(k+1)]`).

## Main definitions

* `Papers.arxiv_1902_09465.coordSampleMeasure`: infinite i.i.d. uniform coordinate sampling
  measure on `Fin n × ℕ → Fin m`.
* `Papers.arxiv_1902_09465.sampledSqDiffs`: coordinate squared-difference process
  `Y i r = |[x_i]_{J(i, r)} - [x]_{J(i, r)}|^2`.

## Main results

* `Papers.arxiv_1902_09465.ville_inequality`: Ville's maximal inequality for nonnegative
  supermartingales.
* `Papers.arxiv_1902_09465.lemma_probound_general`: Lemma 3 for all `δ ∈ (0, 1)` with
  `betaGeneral`.
* `Papers.arxiv_1902_09465.lemma_probound_small_delta`: Lemma 3 for all `δ ∈ (0, 0.05)` with
  `betaSmall` (Footnote 2).
-/

public section

namespace Papers.arxiv_1902_09465

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

/-! ### 1. Ville's Maximal Inequality for Nonnegative Supermartingales -/

/-- **Ville's maximal inequality**: for any nonnegative supermartingale `M` under a probability
measure `μ`, horizon `N`, and threshold `c > 0`, the probability that `M` reaches `c` at or before
time `N` is at most `𝔼[M 0] / c`. -/
theorem ville_inequality {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M 𝒢 μ) (hnonneg : ∀ t ω, 0 ≤ M t ω) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    μ {ω | ∃ t ≤ N, c ≤ M t ω} ≤ ENNReal.ofReal ((∫ ω, M 0 ω ∂μ) / c) := by
  let τ : Ω → WithTop ℕ := fun ω ↦ ((hittingBtwn M {y : ℝ | c ≤ y} 0 N ω : ℕ) : WithTop ℕ)
  have hτ : IsStoppingTime 𝒢 τ :=
    hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have h0_le : (fun _ : Ω ↦ ((0 : ℕ) : WithTop ℕ)) ≤ τ := fun ω ↦
    WithTop.coe_le_coe.mpr (Nat.zero_le _)
  have hτ_le : ∀ ω, τ ω ≤ (N : WithTop ℕ) := fun ω ↦ by
    change ((hittingBtwn M {y : ℝ | c ≤ y} 0 N ω : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ)
    exact WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have host := hM.neg.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hτ h0_le hτ_le
  have hstop_neg : ∀ ω, stoppedValue (-M) τ ω = -(stoppedValue M τ ω) := fun ω ↦ by
    simp [stoppedValue, τ]
  have h1 : ∫ x, stoppedValue (-M) (fun _ ↦ (0 : ℕ)) x ∂μ = -∫ x, M 0 x ∂μ := by
    simp [stoppedValue, integral_neg]
  have h2 : ∫ x, stoppedValue (-M) τ x ∂μ = -∫ x, stoppedValue M τ x ∂μ := by
    simp_rw [hstop_neg]
    exact integral_neg _
  have host' : ∫ ω, stoppedValue M τ ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
    change ∫ x, stoppedValue (-M) (fun _ ↦ (0 : ℕ)) x ∂μ ≤ ∫ x, stoppedValue (-M) τ x ∂μ at host
    rw [h1, h2, neg_le_neg_iff] at host
    exact host
  have hint_stop : Integrable (stoppedValue M τ) μ := by
    have h := hM.neg.integrable_stoppedValue hτ hτ_le
    rw [show stoppedValue (-M) τ = -(stoppedValue M τ) from funext hstop_neg] at h
    exact integrable_neg_iff.mp h
  have hnonneg_stop : 0 ≤ᵐ[μ] stoppedValue M τ := ae_of_all _ fun ω ↦ hnonneg _ ω
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg_stop hint_stop c
  have hsub : {ω | ∃ t ≤ N, c ≤ M t ω} ⊆ {ω | c ≤ stoppedValue M τ ω} := by
    intro ω ⟨t, htN, hct⟩
    change c ≤ M (hittingBtwn M {y : ℝ | c ≤ y} 0 N ω) ω
    exact stoppedValue_hittingBtwn_mem (s := {y : ℝ | c ≤ y}) ⟨t, ⟨Nat.zero_le t, htN⟩, hct⟩
  have hle_real : μ.real {ω | ∃ t ≤ N, c ≤ M t ω} ≤ (∫ ω, M 0 ω ∂μ) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    calc c * μ.real {ω | ∃ t ≤ N, c ≤ M t ω}
        ≤ c * μ.real {ω | c ≤ stoppedValue M τ ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc.le
      _ ≤ ∫ ω, stoppedValue M τ ω ∂μ := hmarkov
      _ ≤ ∫ ω, M 0 ω ∂μ := host'
  rw [measureReal_def] at hle_real
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (integral_nonneg (hnonneg 0)) hc.le)).mpr hle_real

/-! ### 2. Exponential Supermartingale and Dyadic Epoch Peeling -/

/-- Natural filtration on `Fin N → ℝ` generated by the first `t` coordinates. -/
private def finPrefixFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → ℝ)) where
  seq t := MeasurableSpace.comap (fun ω : Fin N → ℝ ↦ fun r : Fin N ↦ if r.1 < t then ω r else 0)
    inferInstance
  mono' s _t hle := by
    intro A_set hs
    rcases hs with ⟨A, hA, rfl⟩
    let proj : (Fin N → ℝ) → (Fin N → ℝ) := fun v r ↦ if r.1 < s then v r else 0
    have hproj : Measurable proj := by
      refine Measurable.of_eval fun r ↦ ?_
      by_cases hr : r.1 < s <;> simp only [proj, hr, ↓reduceIte]
      · exact measurable_pi_apply r
      · exact measurable_const
    refine ⟨proj ⁻¹' A, hproj hA, ?_⟩
    ext ω
    simp only [Set.mem_preimage, proj]
    have heq : (fun r : Fin N ↦ if r.1 < s then (if r.1 < _t then ω r else 0) else 0) =
        fun r : Fin N ↦ if r.1 < s then ω r else 0 := by
      funext r
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
    rw [heq]
  le' t := by
    refine Measurable.comap_le (Measurable.of_eval fun r ↦ ?_)
    by_cases hr : r.1 < t <;> simp only [hr, ↓reduceIte]
    · exact measurable_pi_apply r
    · exact measurable_const

private theorem mem_finPrefixFiltration_update {N t : ℕ} (ht : t < N)
    {s : Set (Fin N → ℝ)} (hs : MeasurableSet[finPrefixFiltration N t] s)
    (ω : Fin N → ℝ) (z : ℝ) :
    Function.update ω ⟨t, ht⟩ z ∈ s ↔ ω ∈ s := by
  rcases hs with ⟨A, _, rfl⟩
  simp only [Set.mem_preimage]
  have heq : (fun r : Fin N ↦ if r.1 < t then Function.update ω ⟨t, ht⟩ z r else 0) =
      (fun r : Fin N ↦ if r.1 < t then ω r else 0) := by
    funext r
    by_cases hr : r.1 < t
    · have hne : r ≠ ⟨t, ht⟩ := fun h ↦ by rw [h] at hr; exact Nat.lt_irrefl t hr
      simp [hr, Function.update_of_ne hne]
    · simp [hr]
  rw [heq]

/-- Exponential sub-Gaussian process on `Fin N → ℝ` capped at horizon `N`:
`M t ω = exp(lam * ∑_{r < min t N} (ω r - μ₀) - lam^2 * (min t N) / 8)`. -/
private noncomputable def expProcess (N : ℕ) (μ₀ lam : ℝ) (t : ℕ) (ω : Fin N → ℝ) : ℝ :=
  Real.exp (lam * (∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0) -
    lam ^ 2 * ((min t N : ℕ) : ℝ) / 8)

private theorem expProcess_zero (N : ℕ) (μ₀ lam : ℝ) (ω : Fin N → ℝ) :
    expProcess N μ₀ lam 0 ω = 1 := by
  simp [expProcess]

private theorem expProcess_nonneg (N : ℕ) (μ₀ lam : ℝ) (t : ℕ) (ω : Fin N → ℝ) :
    0 ≤ expProcess N μ₀ lam t ω :=
  (Real.exp_pos _).le

private theorem expProcess_succ_of_lt {N t : ℕ} (ht : t < N) (μ₀ lam : ℝ) (ω : Fin N → ℝ) :
    expProcess N μ₀ lam (t + 1) ω =
      expProcess N μ₀ lam t ω * Real.exp (lam * (ω ⟨t, ht⟩ - μ₀) - lam ^ 2 / 8) := by
  unfold expProcess
  rw [← Real.exp_add]
  congr 1
  have hsum : (∑ r : Fin N, if r.1 < t + 1 then ω r - μ₀ else 0) =
      (∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0) + (ω ⟨t, ht⟩ - μ₀) := by
    have hpt : ∀ r : Fin N, (if r.1 < t + 1 then ω r - μ₀ else 0) =
        (if r.1 < t then ω r - μ₀ else 0) + if r = ⟨t, ht⟩ then ω ⟨t, ht⟩ - μ₀ else 0 := by
      intro r
      rcases lt_trichotomy r.1 t with h1 | h2 | h3
      · have hne : r ≠ ⟨t, ht⟩ := fun h ↦ by rw [h] at h1; exact Nat.lt_irrefl t h1
        simp [h1, Nat.lt_succ_of_lt h1, hne]
      · obtain rfl : r = ⟨t, ht⟩ := Fin.ext h2
        simp
      · have h1 : ¬ r.1 < t := by omega
        have h2 : ¬ r.1 < t + 1 := by omega
        have hne : r ≠ ⟨t, ht⟩ := fun h ↦ by rw [h] at h3; exact Nat.lt_irrefl t h3
        simp [h1, h2, hne]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have hmin1 : min (t + 1) N = t + 1 := min_eq_left (Nat.succ_le_of_lt ht)
  have hmin0 : min t N = t := min_eq_left ht.le
  rw [hsum, hmin1, hmin0]
  push_cast
  ring

private theorem expProcess_succ_of_ge {N t : ℕ} (ht : N ≤ t) (μ₀ lam : ℝ) (ω : Fin N → ℝ) :
    expProcess N μ₀ lam (t + 1) ω = expProcess N μ₀ lam t ω := by
  unfold expProcess
  have h1 : min (t + 1) N = N := min_eq_right (by omega)
  have h0 : min t N = N := min_eq_right ht
  rw [h1, h0]
  congr 3
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr1 : r.1 < t + 1 := lt_of_lt_of_le r.2 (by omega)
  have hr0 : r.1 < t := lt_of_lt_of_le r.2 ht
  simp [hr1, hr0]

private theorem expProcess_update_eq {N t : ℕ} (ht : t < N) (μ₀ lam : ℝ) (ω : Fin N → ℝ) (z : ℝ) :
    expProcess N μ₀ lam t (Function.update ω ⟨t, ht⟩ z) = expProcess N μ₀ lam t ω := by
  unfold expProcess
  congr 3
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r.1 < t
  · have hne : r ≠ ⟨t, ht⟩ := fun h ↦ by rw [h] at hr; exact Nat.lt_irrefl t hr
    simp [hr, Function.update_of_ne hne]
  · simp [hr]

private theorem expProcess_stronglyAdapted (N : ℕ) (μ₀ lam : ℝ) :
    StronglyAdapted (finPrefixFiltration N) (expProcess N μ₀ lam) := by
  intro t
  have hmeas : Measurable[finPrefixFiltration N t] (expProcess N μ₀ lam t) := by
    let g : (Fin N → ℝ) → ℝ := fun v ↦
      Real.exp (lam * (∑ r : Fin N, if r.1 < t then v r - μ₀ else 0) -
        lam ^ 2 * ((min t N : ℕ) : ℝ) / 8)
    have hg : Measurable g := by
      refine Real.measurable_exp.comp (((Finset.measurable_sum univ fun r _ ↦ ?_).const_mul lam).sub
        measurable_const)
      by_cases hr : r.1 < t <;> simp only [hr, ↓reduceIte]
      · exact (measurable_pi_apply r).sub measurable_const
      · exact measurable_const
    have hcomp : expProcess N μ₀ lam t =
        g ∘ (fun ω : Fin N → ℝ ↦ fun r : Fin N ↦ if r.1 < t then ω r else 0) := by
      funext ω
      simp only [Function.comp_apply, expProcess, g]
      congr 3
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r.1 < t <;> simp [hr]
    rw [hcomp]
    exact hg.comp (comap_measurable _)
  exact hmeas.stronglyMeasurable

/-- Under `[0, 1]`-bounded i.i.d. draws from `ν`, `expProcess` is a supermartingale for any
`lam : ℝ`. -/
private theorem supermartingale_expProcess {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) (lam : ℝ) :
    Supermartingale (expProcess N (∫ x, x ∂ν) lam) (finPrefixFiltration N)
      (Measure.pi fun _ : Fin N ↦ ν) := by
  set μ₀ := ∫ x, x ∂ν
  set μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ν
  have hsubg : HasSubgaussianMGF (fun x : ℝ ↦ x - μ₀) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) ν :=
    hasSubgaussianMGF_of_mem_Icc measurable_id.aemeasurable h01
  have hmgf : ∫ x, Real.exp (lam * (x - μ₀) - lam ^ 2 / 8) ∂ν ≤ 1 := by
    have hle := hsubg.mgf_le lam
    simp only [mgf, sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at hle
    have hrew : (fun x : ℝ ↦ Real.exp (lam * (x - μ₀) - lam ^ 2 / 8)) =
        fun x ↦ Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam * (x - μ₀)) := by
      funext x; rw [← Real.exp_add]; ring_nf
    rw [hrew, integral_const_mul]
    calc Real.exp (-(lam ^ 2 / 8)) * ∫ x, Real.exp (lam * (x - μ₀)) ∂ν
        ≤ Real.exp (-(lam ^ 2 / 8)) * Real.exp ((1 / 2 : ℝ) ^ 2 * lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (-(lam ^ 2 / 8) + (1 / 2 : ℝ) ^ 2 * lam ^ 2 / 2) := (Real.exp_add _ _).symm
      _ = 1 := by
          have : -(lam ^ 2 / 8) + (1 / 2 : ℝ) ^ 2 * lam ^ 2 / 2 = 0 := by ring
          rw [this, Real.exp_zero]
  have hint_all : ∀ t : ℕ, Integrable (expProcess N μ₀ lam t) μN := by
    intro t
    have hμ₀_mem : μ₀ ∈ Set.Icc (0 : ℝ) 1 := by
      have hid : Integrable id ν :=
        Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable h01
      have h0 : 0 ≤ μ₀ := by
        simpa [μ₀] using integral_mono_ae (integrable_const (0 : ℝ)) hid
          (h01.mono fun _ hx ↦ hx.1)
      have h1 : μ₀ ≤ 1 := by
        simpa [μ₀] using integral_mono_ae hid (integrable_const (1 : ℝ))
          (h01.mono fun _ hx ↦ hx.2)
      exact ⟨h0, h1⟩
    have hae_all : ∀ᵐ ω ∂μN, ∀ r : Fin N, ω r ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro r
      exact (measurePreserving_eval (fun _ : Fin N ↦ ν) r).quasiMeasurePreserving.ae h01
    refine Integrable.of_mem_Icc 0 (Real.exp (|lam| * (N : ℝ)))
      ((expProcess_stronglyAdapted N μ₀ lam t).measurable.mono
        (finPrefixFiltration N |>.le t) le_rfl).aemeasurable ?_
    filter_upwards [hae_all] with ω hω
    refine ⟨expProcess_nonneg N μ₀ lam t ω, ?_⟩
    unfold expProcess
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : |∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0| ≤ (N : ℝ) := by
      calc |∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0|
          ≤ ∑ r : Fin N, |if r.1 < t then ω r - μ₀ else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin N, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
            split_ifs
            · rw [abs_le]; constructor <;> linarith [(hω r).1, (hω r).2, hμ₀_mem.1, hμ₀_mem.2]
            · norm_num
        _ = (N : ℝ) := by simp
    have hmul : lam * (∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0) ≤ |lam| * (N : ℝ) := by
      calc lam * (∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0)
          ≤ |lam * (∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0)| := le_abs_self _
        _ = |lam| * |∑ r : Fin N, if r.1 < t then ω r - μ₀ else 0| := abs_mul _ _
        _ ≤ |lam| * (N : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    have hsub_nonneg : 0 ≤ lam ^ 2 * ((min t N : ℕ) : ℝ) / 8 := by positivity
    linarith
  refine supermartingale_of_setIntegral_succ_le (expProcess_stronglyAdapted N μ₀ lam) hint_all ?_
  intro t s hs
  by_cases ht : t < N
  · have hs_m : MeasurableSet s := (finPrefixFiltration N).le t s hs
    rw [← integral_indicator hs_m, ← integral_indicator hs_m]
    let Φ : (Fin N → ℝ) → ℝ → ℝ := fun ω z ↦
      s.indicator (expProcess N μ₀ lam t) ω * Real.exp (lam * (z - μ₀) - lam ^ 2 / 8)
    have hΦ_eq : s.indicator (expProcess N μ₀ lam (t + 1)) = fun ω ↦ Φ ω (ω ⟨t, ht⟩) := by
      funext ω
      by_cases hω : ω ∈ s
      · simp [Φ, Set.indicator_of_mem hω, expProcess_succ_of_lt ht]
      · simp [Φ, Set.indicator_of_notMem hω]
    have hΦ_upd : ∀ ω z, Φ (Function.update ω ⟨t, ht⟩ z) = Φ ω := by
      intro ω z
      funext w
      dsimp only [Φ]
      congr 1
      by_cases hω : ω ∈ s
      · have hω' : Function.update ω ⟨t, ht⟩ z ∈ s :=
          (mem_finPrefixFiltration_update ht hs ω z).mpr hω
        rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω, expProcess_update_eq ht]
      · have hω' : Function.update ω ⟨t, ht⟩ z ∉ s := fun h ↦
          hω ((mem_finPrefixFiltration_update ht hs ω z).mp h)
        rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω]
    have hΦ_int : Integrable (fun ω ↦ Φ ω (ω ⟨t, ht⟩)) μN := by
      rw [← hΦ_eq]
      exact (hint_all (t + 1)).indicator hs_m
    rw [hΦ_eq, integral_apply_eval_eq_integral_integral (μ := fun _ : Fin N ↦ ν)
      (i := ⟨t, ht⟩) hΦ_upd hΦ_int]
    have hinner : ∀ ω, (∫ z, Φ ω z ∂ν) =
        s.indicator (expProcess N μ₀ lam t) ω * ∫ z, Real.exp (lam * (z - μ₀) - lam ^ 2 / 8) ∂ν :=
      fun ω ↦ integral_const_mul _ _
    simp_rw [hinner, integral_mul_const]
    have hint_nonneg : 0 ≤ ∫ ω, s.indicator (expProcess N μ₀ lam t) ω ∂μN :=
      integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ expProcess_nonneg N μ₀ lam t _) _
    calc (∫ ω, s.indicator (expProcess N μ₀ lam t) ω ∂μN) *
            (∫ z, Real.exp (lam * (z - μ₀) - lam ^ 2 / 8) ∂ν)
        ≤ (∫ ω, s.indicator (expProcess N μ₀ lam t) ω ∂μN) * 1 :=
          mul_le_mul_of_nonneg_left hmgf hint_nonneg
      _ = ∫ ω, s.indicator (expProcess N μ₀ lam t) ω ∂μN := mul_one _
  · have heq : expProcess N μ₀ lam (t + 1) = expProcess N μ₀ lam t :=
      funext fun ω ↦ expProcess_succ_of_ge (not_lt.mp ht) μ₀ lam ω
    rw [heq]

/-- One-sided dyadic epoch maximal inequality for i.i.d. `[0, 1]`-bounded draws on `ℕ → ℝ`:
for any `k : ℕ` and `b > 0`,
`P(∃ t ∈ [2^k, 2^(k+1)], empiricalMean ω t - μ₀ ≥ √(b / t)) ≤ exp(-b)`. -/
private theorem dyadic_epoch_upper {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Measure.infinitePi (fun _ : ℕ ↦ ν)
      {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - ∫ x, x ∂ν} ≤
      ENNReal.ofReal (Real.exp (-b)) := by
  set N := 2 ^ (k + 1)
  set μ₀ := ∫ x, x ∂ν
  set lam := 2 * Real.sqrt (b / ((2 ^ k : ℕ) : ℝ))
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hlam_pos : 0 < lam := by positivity
  have hM := supermartingale_expProcess h01 N lam
  have hville := ville_inequality hM (expProcess_nonneg N μ₀ lam) N (Real.exp_pos b)
  have hM0 : (∫ ω, expProcess N μ₀ lam 0 ω ∂(Measure.pi fun _ : Fin N ↦ ν)) / Real.exp b =
      Real.exp (-b) := by
    simp only [expProcess_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Real.exp_neg, one_div]
  rw [hM0] at hville
  let proj : (ℕ → ℝ) → (Fin N → ℝ) := fun ω r ↦ ω r.1
  have hproj_mp : MeasurePreserving proj (Measure.infinitePi fun _ : ℕ ↦ ν)
      (Measure.pi fun _ : Fin N ↦ ν) := by
    let e : (Finset.range N : Set ℕ) ≃ Fin N :=
      { toFun := fun r ↦ ⟨r.1, Finset.mem_range.mp r.2⟩
        invFun := fun r ↦ ⟨r.1, Finset.mem_range.mpr r.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcomp : proj = MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e ∘ (Finset.range N).restrict := by
      funext ω r; rfl
    rw [hcomp]
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).measurable.comp
      (Finset.measurable_restrict _), ?_⟩
    rw [← Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).measurable
      (Finset.measurable_restrict _), Measure.infinitePi_map_restrict]
    exact Measure.pi_map_piCongrLeft e (fun _ ↦ ν)
  have hsub : {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ N ∧
      Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - μ₀} ⊆
      proj ⁻¹' {v : Fin N → ℝ | ∃ t ≤ N, Real.exp b ≤ expProcess N μ₀ lam t v} := by
    intro ω ⟨t, htk, htN, hdev⟩
    refine ⟨t, htN, ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      exact Nat.cast_pos.mpr (by omega)
    have hsum_eq : (∑ r : Fin N, if r.1 < t then proj ω r - μ₀ else 0) =
        (t : ℝ) * (empiricalMean ω t - μ₀) := by
      rw [empiricalMean_eq, mul_sub, mul_div_cancel₀ _ ht_pos.ne']
      have hfin : (∑ r : Fin N, if r.1 < t then ω r.1 - μ₀ else 0) =
          ∑ r ∈ Finset.range t, (ω r - μ₀) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ ↦ r.1) (fun r hr ↦ Finset.mem_range.mpr (mem_filter.mp hr).2)
          (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
        intro r hr
        have hrt : r < t := Finset.mem_range.mp hr
        exact ⟨⟨r, hrt.trans_le htN⟩, mem_filter.mpr ⟨mem_univ _, hrt⟩, rfl⟩
      rw [hfin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmin_eq : min t N = t := min_eq_left htN
    unfold expProcess
    rw [hsum_eq, hmin_eq]
    refine Real.exp_le_exp.mpr ?_
    set u := Real.sqrt ((t : ℝ) / ((2 ^ k : ℕ) : ℝ))
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = (t : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
      Real.sq_sqrt (div_nonneg ht_pos.le h2k_pos.le)
    have hu_ge : 1 ≤ u := by
      have h1 : 1 ≤ (t : ℝ) / ((2 ^ k : ℕ) : ℝ) := (one_le_div h2k_pos).mpr (by exact_mod_cast htk)
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ u := Real.sqrt_le_sqrt h1
    have hu_le : u ≤ 2 := by
      have h2 : (t : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ 4 := by
        rw [div_le_iff₀ h2k_pos]
        have ht2 : t ≤ 2 * 2 ^ k := by simpa [N, pow_succ'] using htN
        have : (t : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast ht2
        linarith
      calc u ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h2
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hquad : 1 ≤ 2 * u - u ^ 2 / 2 := by nlinarith
    have hlam_sq : lam ^ 2 = 4 * b / ((2 ^ k : ℕ) : ℝ) := by
      dsimp only [lam]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hb.le h2k_pos.le)]
      ring
    have hlam_t_sqrt : lam * ((t : ℝ) * Real.sqrt (b / (t : ℝ))) = 2 * b * u := by
      have h1 : (t : ℝ) * Real.sqrt (b / (t : ℝ)) = Real.sqrt (b * (t : ℝ)) := by
        have hst : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        calc (t : ℝ) * Real.sqrt (b / (t : ℝ))
            = (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) * (Real.sqrt b / Real.sqrt (t : ℝ)) := by
              rw [Real.mul_self_sqrt ht_pos.le, Real.sqrt_div hb.le]
          _ = Real.sqrt b * Real.sqrt (t : ℝ) := by field_simp [hst]
          _ = Real.sqrt (b * (t : ℝ)) := (Real.sqrt_mul hb.le (t : ℝ)).symm
      dsimp only [lam, u]
      rw [h1, mul_assoc, ← Real.sqrt_mul (div_nonneg hb.le h2k_pos.le)]
      have harg : b / ((2 ^ k : ℕ) : ℝ) * (b * (t : ℝ)) =
          b ^ 2 * ((t : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by ring
      rw [harg, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
      ring
    have hterm2 : lam ^ 2 * (t : ℝ) / 8 = b * (u ^ 2 / 2) := by
      rw [hlam_sq, hu_sq]; ring
    have hdev_mul : lam * ((t : ℝ) * Real.sqrt (b / (t : ℝ))) ≤
        lam * ((t : ℝ) * (empiricalMean ω t - μ₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdev ht_pos.le) hlam_pos.le
    nlinarith [hquad, hlam_t_sqrt, hterm2, hdev_mul]
  calc Measure.infinitePi (fun _ : ℕ ↦ ν)
        {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ N ∧
          Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - μ₀}
      ≤ Measure.infinitePi (fun _ : ℕ ↦ ν)
          (proj ⁻¹' {v : Fin N → ℝ | ∃ t ≤ N, Real.exp b ≤ expProcess N μ₀ lam t v}) :=
        measure_mono hsub
    _ = (Measure.pi fun _ : Fin N ↦ ν)
          {v : Fin N → ℝ | ∃ t ≤ N, Real.exp b ≤ expProcess N μ₀ lam t v} := by
        rw [← hproj_mp.map_eq, Measure.map_apply hproj_mp.measurable]
        rw [show {v : Fin N → ℝ | ∃ t ≤ N, Real.exp b ≤ expProcess N μ₀ lam t v} =
            ⋃ t : ℕ, ⋃ _ : t ≤ N, {v : Fin N → ℝ | Real.exp b ≤ expProcess N μ₀ lam t v} by
          ext v; simp]
        refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ ?_
        exact measurableSet_le measurable_const
          (((expProcess_stronglyAdapted N μ₀ lam t).measurable.mono
            ((finPrefixFiltration N).le t) le_rfl))
    _ ≤ ENNReal.ofReal (Real.exp (-b)) := hville

/-- Two-sided dyadic epoch bound: replacing `x` by `1 - x` yields the lower tail as well. -/
private theorem dyadic_epoch_two_sided {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Measure.infinitePi (fun _ : ℕ ↦ ν)
      {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (b / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|} ≤
      ENNReal.ofReal (2 * Real.exp (-b)) := by
  set P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  set μ₀ := ∫ x, x ∂ν
  let ν' : Measure ℝ := ν.map (fun x : ℝ ↦ 1 - x)
  have hmeas_flip : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hmeas_flip.aemeasurable).mpr inferInstance
  have h01' : ∀ᵐ x ∂ν', x ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hmeas_flip.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [h01] with x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmean' : ∫ x, x ∂ν' = 1 - μ₀ := by
    change ∫ x, id x ∂(ν.map (fun x : ℝ ↦ 1 - x)) = 1 - μ₀
    rw [integral_map hmeas_flip.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    have hid : Integrable (fun x : ℝ ↦ x) ν :=
      Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable h01
    rw [integral_sub (integrable_const (1 : ℝ)) hid]
    simp [μ₀]
  have hupper := dyadic_epoch_upper h01 k hb
  have hlower_map := dyadic_epoch_upper h01' k hb
  have hmap_pi : P.map (fun (ω : ℕ → ℝ) r ↦ 1 - ω r) = Measure.infinitePi (fun _ : ℕ ↦ ν') :=
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ ν) (fun _ ↦ hmeas_flip)
  have hlower : P {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
      Real.sqrt (b / (t : ℝ)) ≤ μ₀ - empiricalMean ω t} ≤ ENNReal.ofReal (Real.exp (-b)) := by
    have hpre : {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (b / (t : ℝ)) ≤ μ₀ - empiricalMean ω t} =
        (fun (ω : ℕ → ℝ) r ↦ 1 - ω r) ⁻¹'
          {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
            Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - ∫ x, x ∂ν'} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean']
      refine exists_congr fun t ↦ and_congr_right fun htk ↦ and_congr_right fun _ ↦ ?_
      have ht_pos : (0 : ℝ) < (t : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.one_le_pow k 2 (by norm_num)) htk)
      have hflip_mean : empiricalMean (fun r ↦ 1 - ω r) t = 1 - empiricalMean ω t := by
        rw [empiricalMean_eq, empiricalMean_eq, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, sub_div, div_self ht_pos.ne']
      rw [hflip_mean]
      constructor <;> intro h <;> linarith
    have hmeas_set : MeasurableSet {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - ∫ x, x ∂ν'} := by
      rw [show {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
          Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - ∫ x, x ∂ν'} =
          ⋃ t : ℕ, ⋃ _ : 2 ^ k ≤ t, ⋃ _ : t ≤ 2 ^ (k + 1),
            {ω : ℕ → ℝ | Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - ∫ x, x ∂ν'} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]]
      refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ ?_
      refine measurableSet_le measurable_const ((?_: Measurable fun ω : ℕ → ℝ ↦
        empiricalMean ω t).sub measurable_const)
      have heq : (fun ω : ℕ → ℝ ↦ empiricalMean ω t) =
          fun ω ↦ (∑ r ∈ Finset.range t, ω r) / (t : ℝ) := funext fun _ ↦ empiricalMean_eq _ _
      rw [heq]
      exact (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r).div_const _
    have hmeas_flip_pi : Measurable (fun (ω : ℕ → ℝ) r ↦ 1 - ω r) :=
      Measurable.of_eval fun r ↦ hmeas_flip.comp (measurable_pi_apply r)
    rw [hpre, ← Measure.map_apply hmeas_flip_pi hmeas_set, hmap_pi]
    exact hlower_map
  have hunion : {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
      Real.sqrt (b / (t : ℝ)) < |empiricalMean ω t - μ₀|} ⊆
      {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - μ₀} ∪
      {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (b / (t : ℝ)) ≤ μ₀ - empiricalMean ω t} := by
    intro ω ⟨t, h1, h2, hlt⟩
    rcases le_or_gt 0 (empiricalMean ω t - μ₀) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hlt
      exact Or.inl ⟨t, h1, h2, hlt.le⟩
    · rw [abs_of_neg hneg, neg_sub] at hlt
      exact Or.inr ⟨t, h1, h2, hlt.le⟩
  calc P {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (b / (t : ℝ)) < |empiricalMean ω t - μ₀|}
      ≤ P ({ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
          Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - μ₀} ∪
        {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
          Real.sqrt (b / (t : ℝ)) ≤ μ₀ - empiricalMean ω t}) := measure_mono hunion
    _ ≤ P {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
          Real.sqrt (b / (t : ℝ)) ≤ empiricalMean ω t - μ₀} +
        P {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
          Real.sqrt (b / (t : ℝ)) ≤ μ₀ - empiricalMean ω t} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-b)) + ENNReal.ofReal (Real.exp (-b)) :=
        add_le_add hupper hlower
    _ = ENNReal.ofReal (2 * Real.exp (-b)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- General single-arm anytime peeling bound for any nondecreasing positive `β`. -/
private theorem single_arm_anytime_peeling {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) {β : ℕ → ℝ}
    (hmono : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v → β u ≤ β v)
    (hpos : ∀ k : ℕ, 0 < β (2 ^ k)) :
    Measure.infinitePi (fun _ : ℕ ↦ ν)
      {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
        Real.sqrt (2 * β t / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|} ≤
      ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-(2 * β (2 ^ k)))) := by
  have hsub : {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
      Real.sqrt (2 * β t / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|} ⊆
      ⋃ k : ℕ, {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
        Real.sqrt (2 * β (2 ^ k) / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|} := by
    intro ω ⟨t, ht1, hlt⟩
    rw [Set.mem_iUnion]
    refine ⟨Nat.log 2 t, t, Nat.pow_log_le_self 2 (by omega),
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t).le, ?_⟩
    have h2k_le : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
    have h1_le : 1 ≤ 2 ^ Nat.log 2 t := Nat.one_le_pow _ 2 (by norm_num)
    have hβle : β (2 ^ Nat.log 2 t) ≤ β t := hmono h1_le h2k_le
    have hsq : Real.sqrt (2 * β (2 ^ Nat.log 2 t) / (t : ℝ)) ≤
        Real.sqrt (2 * β t / (t : ℝ)) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg t))
      linarith
    exact lt_of_le_of_lt hsq hlt
  calc Measure.infinitePi (fun _ : ℕ ↦ ν)
        {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
          Real.sqrt (2 * β t / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|}
      ≤ Measure.infinitePi (fun _ : ℕ ↦ ν)
          (⋃ k : ℕ, {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
            Real.sqrt (2 * β (2 ^ k) / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|}) :=
        measure_mono hsub
    _ ≤ ∑' k : ℕ, Measure.infinitePi (fun _ : ℕ ↦ ν)
          {ω : ℕ → ℝ | ∃ t : ℕ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧
            Real.sqrt (2 * β (2 ^ k) / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|} :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-(2 * β (2 ^ k)))) :=
        tsum_le_tsum fun k ↦ dyadic_epoch_two_sided h01 k (by linarith [hpos k])

/-! ### 3. Elementary Series and Logarithm Bounds for Both Formulas of Lemma 3 -/

/-- Elementary telescoping bound: `∑' k : ℕ, ENNReal.ofReal (1 / (k + 1 : ℝ) ^ 2) ≤ 2`. -/
private theorem tsum_inv_sq_succ_le_two :
    ∑' k : ℕ, ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ ENNReal.ofReal 2 := by
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 1), (1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => norm_num
    | succ m ihm =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hdiff : 1 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm1.ne' hm2.ne', one_mul, mul_one,
          div_le_div_iff₀ (sq_pos_of_pos hm2) (mul_pos hm1 hm2)]
        push_cast
        nlinarith
      linarith
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.range (N + 1) := by
    by_cases hs : s.Nonempty
    · exact ⟨s.max' hs,
        fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s x hx))⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; exact ⟨0, Finset.empty_subset _⟩
  refine (Finset.sum_le_sum_of_subset hN).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  linarith [hpartial N]

/-- Lower bound `1 / 10 ≤ log(1.12)`. -/
private theorem one_tenth_le_log_112 : (1 : ℝ) / 10 ≤ Real.log ((28 : ℝ) / 25) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (28 : ℝ) / 25)
  linarith

/-- Lower bound `1 / 2 ≤ log 2`. -/
private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- Lower bound `2 ≤ log 20` (used for `δ' ≤ 0.05` in Footnote 2). -/
private theorem two_le_log_twenty : (2 : ℝ) ≤ Real.log 20 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [he2]
  nlinarith [Real.exp_pos 1]

/-- Single-arm anytime bound for `betaGeneral` (`δ' ∈ (0, 1]`). -/
theorem single_arm_probound_general {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    Measure.infinitePi (fun _ : ℕ ↦ ν)
      {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaGeneral δ' t < |empiricalMean ω t - ∫ x, x ∂ν|} ≤
      ENNReal.ofReal δ' := by
  have hlog_ge : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / 10 ≤
      Real.log (((28 : ℝ) / 25) * ((2 ^ k : ℕ) : ℝ)) := by
    intro k
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith [one_tenth_le_log_112, half_le_log_two]
  have hmono : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v → betaGeneral u δ' ≤ betaGeneral v δ' := by
    intro u v hu huv
    rw [betaGeneral_eq, betaGeneral_eq]
    have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    have hlog_u : 0 < Real.log (((28 : ℝ) / 25) * (u : ℝ)) :=
      Real.log_pos (by nlinarith)
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by nlinarith)) (by norm_num)) hδ0.le)) (by norm_num)
  have hpos : ∀ k : ℕ, 0 < betaGeneral (2 ^ k) δ' := by
    intro k
    rw [betaGeneral_eq]
    have h1 : (1 : ℝ) < 125 * Real.log (((28 : ℝ) / 25) * ((2 ^ k : ℕ) : ℝ)) / δ' := by
      rw [one_lt_div hδ0]
      have hk : ((k + 1 : ℕ) : ℝ) ≥ 1 := by exact_mod_cast Nat.succ_pos k
      linarith [hlog_ge k]
    linarith [Real.log_pos h1]
  have hpeel := single_arm_anytime_peeling h01 hmono hpos
  have hrew : {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
      alphaRadius betaGeneral δ' t < |empiricalMean ω t - ∫ x, x ∂ν|} =
      {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
        Real.sqrt (2 * betaGeneral t δ' / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|} := by
    ext ω; simp [alphaRadius_eq]
  rw [hrew]
  refine hpeel.trans ?_
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (2 * Real.exp (-(2 * betaGeneral (2 ^ k) δ'))) ≤
        ENNReal.ofReal (δ' / 2) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set A := 125 * Real.log (((28 : ℝ) / 25) * ((2 ^ k : ℕ) : ℝ)) / δ'
    have hlog_k := hlog_ge k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hA_ge : 10 * ((k + 1 : ℕ) : ℝ) / δ' ≤ A := by
      dsimp only [A]
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_ge
    have hexp : Real.exp (-(2 * betaGeneral (2 ^ k) δ')) = (A ^ 4)⁻¹ := by
      rw [betaGeneral_eq]
      have harg : -(2 * (2 * Real.log A)) = -(((4 : ℕ) : ℝ) * Real.log A) := by push_cast; ring
      rw [harg, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hA_pos 4)]
    rw [hexp]
    have hA_ge2 : 10 * ((k + 1 : ℕ) : ℝ) ≤ A := by
      have : 10 * ((k + 1 : ℕ) : ℝ) ≤ 10 * ((k + 1 : ℕ) : ℝ) / δ' :=
        le_div_iff₀ hδ0 |>.mpr (by nlinarith)
      exact this.trans hA_ge
    have hpow4 : (10 * ((k + 1 : ℕ) : ℝ)) ^ 3 * (10 * ((k + 1 : ℕ) : ℝ) / δ') ≤ A ^ 4 := by
      calc (10 * ((k + 1 : ℕ) : ℝ)) ^ 3 * (10 * ((k + 1 : ℕ) : ℝ) / δ')
          ≤ A ^ 3 * A := mul_le_mul (pow_le_pow_left₀ (by positivity) hA_ge2 3) hA_ge
            (by positivity) (by positivity)
        _ = A ^ 4 := by ring
    have hinv_le : 2 * (A ^ 4)⁻¹ ≤ δ' / 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [mul_inv_le_iff₀ (pow_pos hA_pos 4)]
      have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 4 :=
        pow_le_pow_right₀ hk1 (by norm_num)
      have hdenom : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          δ' * ((10 * ((k + 1 : ℕ) : ℝ)) ^ 3 * (10 * ((k + 1 : ℕ) : ℝ) / δ')) := by
        have hsimp : δ' * ((10 * ((k + 1 : ℕ) : ℝ)) ^ 3 * (10 * ((k + 1 : ℕ) : ℝ) / δ')) =
            10000 * ((k + 1 : ℕ) : ℝ) ^ 4 := by field_simp; ring
        rw [hsimp]
        nlinarith
      have hmul : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ δ' * A ^ 4 :=
        hdenom.trans (mul_le_mul_of_nonneg_left hpow4 hδ0.le)
      have hdiv : 2 ≤ δ' / 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * A ^ 4 := by
        have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
        rw [show δ' / 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * A ^ 4 =
          (δ' * A ^ 4) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) by ring, le_div_iff₀ (by positivity)]
        linarith
      exact hdiv
    exact hinv_le
  calc ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-(2 * betaGeneral (2 ^ k) δ')))
      ≤ ∑' k : ℕ, ENNReal.ofReal (δ' / 2) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (δ' / 2) * ∑' k : ℕ, ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (δ' / 2) * ENNReal.ofReal 2 :=
        mul_le_mul_of_nonneg_left tsum_inv_sq_succ_le_two zero_le
    _ = ENNReal.ofReal δ' := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Single-arm anytime bound for Footnote 2's `betaSmall` (`δ' ∈ (0, 0.05]`). -/
theorem single_arm_probound_small_delta {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h01 : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ (1 : ℝ) / 20) :
    Measure.infinitePi (fun _ : ℕ ↦ ν)
      {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaSmall δ' t < |empiricalMean ω t - ∫ x, x ∂ν|} ≤
      ENNReal.ofReal δ' := by
  have hinv_ge : (20 : ℝ) ≤ 1 / δ' := (le_div_iff₀ hδ0).mpr (by linarith)
  have hL_ge : (2 : ℝ) ≤ Real.log (1 / δ') :=
    two_le_log_twenty.trans (Real.log_le_log (by norm_num) hinv_ge)
  have hmono : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v → betaSmall u δ' ≤ betaSmall v δ' := by
    intro u v hu huv
    rw [betaSmall_eq, betaSmall_eq]
    have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    have hlog_u : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg huR
    have hle : Real.log (1 + Real.log (u : ℝ)) ≤ Real.log (1 + Real.log (v : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith [Real.log_le_log (by linarith) huvR])
    linarith
  have hpos : ∀ k : ℕ, 0 < betaSmall (2 ^ k) δ' := by
    intro k
    rw [betaSmall_eq]
    have hlogL : 0 ≤ Real.log (Real.log (1 / δ')) := Real.log_nonneg (by linarith)
    have h2k : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hlog2k : 0 ≤ Real.log (1 + Real.log ((2 ^ k : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith [Real.log_nonneg h2k])
    linarith
  have hpeel := single_arm_anytime_peeling h01 hmono hpos
  have hrew : {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
      alphaRadius betaSmall δ' t < |empiricalMean ω t - ∫ x, x ∂ν|} =
      {ω : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
        Real.sqrt (2 * betaSmall t δ' / (t : ℝ)) < |empiricalMean ω t - ∫ x, x ∂ν|} := by
    ext ω; simp [alphaRadius_eq]
  rw [hrew]
  refine hpeel.trans ?_
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (2 * Real.exp (-(2 * betaSmall (2 ^ k) δ'))) ≤
        ENNReal.ofReal (δ' / 2) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set L := Real.log (1 / δ')
    set U := 1 + Real.log ((2 ^ k : ℕ) : ℝ)
    have hL_pos : 0 < L := by linarith
    have hU_ge : ((k + 1 : ℕ) : ℝ) / 2 ≤ U := by
      dsimp only [U]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast
      nlinarith [half_le_log_two]
    have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU_ge
    have hexp : Real.exp (-(2 * betaSmall (2 ^ k) δ')) = δ' ^ 2 / (L ^ 6 * U ^ 3) := by
      rw [betaSmall_eq]
      have harg : -(2 * (L + 3 * Real.log L + 3 / 2 * Real.log U)) =
          -(2 * L) + -(6 * Real.log L) + -(3 * Real.log U) := by ring
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_neg]
      have h1 : Real.exp (2 * L) = (1 / δ') ^ 2 := by
        rw [show (2 : ℝ) * L = ((2 : ℕ) : ℝ) * Real.log (1 / δ') by simp [L],
          ← Real.log_pow, Real.exp_log (pow_pos (one_div_pos.mpr hδ0) 2)]
      have h2 : Real.exp (6 * Real.log L) = L ^ 6 := by
        rw [show (6 : ℝ) * Real.log L = ((6 : ℕ) : ℝ) * Real.log L by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos hL_pos 6)]
      have h3 : Real.exp (3 * Real.log U) = U ^ 3 := by
        rw [show (3 : ℝ) * Real.log U = ((3 : ℕ) : ℝ) * Real.log U by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos hU_pos 3)]
      rw [h1, h2, h3]
      field_simp
    rw [hexp]
    have hL6 : (64 : ℝ) ≤ L ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL_ge 6
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hU3 : ((k + 1 : ℕ) : ℝ) ^ 2 / 8 ≤ U ^ 3 := by
      have h1 : (((k + 1 : ℕ) : ℝ) / 2) ^ 3 ≤ U ^ 3 :=
        pow_le_pow_left₀ (by positivity) hU_ge 3
      have h2 : ((k + 1 : ℕ) : ℝ) ^ 2 / 8 ≤ (((k + 1 : ℕ) : ℝ) / 2) ^ 3 := by
        rw [div_pow]; nlinarith
      exact h2.trans h1
    have hdenom : 8 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ L ^ 6 * U ^ 3 := by
      calc 8 * ((k + 1 : ℕ) : ℝ) ^ 2 = 64 * (((k + 1 : ℕ) : ℝ) ^ 2 / 8) := by ring
        _ ≤ L ^ 6 * U ^ 3 := mul_le_mul hL6 hU3 (by positivity) (by positivity)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hrhs : δ' / 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (L ^ 6 * U ^ 3) =
        δ' * (L ^ 6 * U ^ 3) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
    rw [hrhs, le_div_iff₀ (by positivity)]
    have h4 : 4 * δ' ^ 2 ≤ 8 * δ' := by nlinarith
    have h5 : 4 * δ' ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * δ' * ((k + 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have h6 : 8 * δ' * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ δ' * (L ^ 6 * U ^ 3) := by
      have := mul_le_mul_of_nonneg_left hdenom hδ0.le
      linarith
    linarith
  calc ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-(2 * betaSmall (2 ^ k) δ')))
      ≤ ∑' k : ℕ, ENNReal.ofReal (δ' / 2) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (δ' / 2) * ∑' k : ℕ, ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (δ' / 2) * ENNReal.ofReal 2 :=
        mul_le_mul_of_nonneg_left tsum_inv_sq_succ_le_two zero_le
    _ = ENNReal.ofReal δ' := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### 4. Coordinate Sampling Space and Lemma 3 (`lem:probound`) -/

/-- Uniform probability measure on `Fin m` (`m ≥ 1`). -/
noncomputable def uniformFinMeasure {m : ℕ} (hm : 0 < m) : Measure (Fin m) :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin m)).toMeasure

/-- `uniformFinMeasure` is a probability measure. -/
instance isProbabilityMeasure_uniformFinMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (uniformFinMeasure hm) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold uniformFinMeasure
  infer_instance

/-- Measure of a finite subset under `uniformFinMeasure`. -/
theorem uniformFinMeasure_apply_finset {m : ℕ} (hm : 0 < m) (t : Finset (Fin m)) :
    uniformFinMeasure hm (t : Set (Fin m)) = ENNReal.ofReal ((t.card : ℝ) / (m : ℝ)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [uniformFinMeasure, PMF.toMeasure_apply_finset]
  have hsum : ∑ j ∈ t, Cslib.Probability.PMF.uniformOfFintype (Fin m) j =
      (t.card : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹) := by
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [hsum, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos hmR, ENNReal.ofReal_natCast]

/-- Infinite i.i.d. uniform coordinate sampling measure on `Fin n × ℕ → Fin m`: entry `(i, r)`
is the `(r + 1)`-th uniformly sampled coordinate index for arm `i` (`main.tex:313-317`). -/
noncomputable def coordSampleMeasure (n : ℕ) {m : ℕ} (hm : 0 < m) :
    Measure (Fin n × ℕ → Fin m) :=
  Measure.infinitePi fun _ : Fin n × ℕ ↦ uniformFinMeasure hm

/-- `coordSampleMeasure` is a probability measure. -/
instance isProbabilityMeasure_coordSampleMeasure (n : ℕ) {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (coordSampleMeasure n hm) := by
  unfold coordSampleMeasure
  infer_instance

/-- Coordinate squared-difference stream `Y i r = |[x_i]_{ω(i, r)} - [x]_{ω(i, r)}|^2` induced by
a coordinate-index sample `ω : Fin n × ℕ → Fin m` (`main.tex:315-316`). -/
def sampledSqDiffs {n m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (ω : Fin n × ℕ → Fin m) (i : Fin n) (r : ℕ) : ℝ :=
  coordSqDiff x (X i) (ω (i, r))

/-- Formula for `sampledSqDiffs`. -/
theorem sampledSqDiffs_apply {n m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (ω : Fin n × ℕ → Fin m) (i : Fin n) (r : ℕ) :
    sampledSqDiffs x X ω i r = coordSqDiff x (X i) (ω (i, r)) := by
  rw [sampledSqDiffs]

/-- Expectation of `coordSqDiff x y j` under uniform `j : Fin m` equals `normalizedSqDist x y`. -/
private theorem integral_coordSqDiff_uniform {m : ℕ} (hm : 0 < m)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ∫ j, coordSqDiff x y j ∂(uniformFinMeasure hm) = normalizedSqDist x y := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold uniformFinMeasure
  rw [PMF.integral_eq_sum, normalizedSqDist_eq_avg, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]

/-- Single-arm pushforward identity from `coordSampleMeasure` to `Measure.infinitePi` of arm `i`'s
squared-difference law. -/
private theorem map_sampledSqDiffs_arm {n m : ℕ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin m)) (X : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (coordSampleMeasure n hm).map (fun (ω : Fin n × ℕ → Fin m) r ↦ sampledSqDiffs x X ω i r) =
      Measure.infinitePi fun _ : ℕ ↦ (uniformFinMeasure hm).map (coordSqDiff x (X i)) := by
  let restrictArm : (Fin n × ℕ → Fin m) → (ℕ → Fin m) := fun ω r ↦ ω (i, r)
  have hrestrict : (coordSampleMeasure n hm).map restrictArm =
      Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure hm := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval fun r ↦ measurable_pi_apply (i, r))
      (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)]
    have hpre : restrictArm ⁻¹' (s : Set ℕ).pi t =
        ((s.image (Prod.mk i)) : Set (Fin n × ℕ)).pi
          (fun p ↦ if p.1 = i then t p.2 else Set.univ) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
        restrictArm]
      constructor
      · rintro h p ⟨r, hr, rfl⟩
        simpa using h r hr
      · intro h r hr
        simpa using h (i, r) ⟨r, hr, rfl⟩
    rw [hpre, coordSampleMeasure, Measure.infinitePi_pi]
    · rw [Finset.prod_image (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)]
      simp
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, _hr, rfl⟩
      simp only [ite_true]
      exact ht r
  have hcomp : (fun (ω : Fin n × ℕ → Fin m) r ↦ sampledSqDiffs x X ω i r) =
      (fun (v : ℕ → Fin m) r ↦ coordSqDiff x (X i) (v r)) ∘ restrictArm := by
    funext ω r; exact sampledSqDiffs_apply x X ω i r
  have hmeas_v : Measurable (fun (v : ℕ → Fin m) r ↦ coordSqDiff x (X i) (v r)) :=
    Measurable.of_eval fun r ↦ (measurable_of_countable _).comp (measurable_pi_apply r)
  have hmeas_r : Measurable restrictArm := Measurable.of_eval fun r ↦ measurable_pi_apply (i, r)
  rw [hcomp, ← Measure.map_map hmeas_v hmeas_r, hrestrict]
  exact Measure.infinitePi_map_pi (fun _ : ℕ ↦ uniformFinMeasure hm)
    (fun _ ↦ measurable_of_countable _)

/-- **Lemma 3 (`lem:probound`, general `δ ∈ (0, 1)`, `main.tex:569-582`)**:
under `‖x‖_∞ ≤ 1/2` and `‖x_i‖_∞ ≤ 1/2`, with probability at least `1 - δ` under uniform
coordinate sampling, the anytime confidence event `EventAlpha` holds simultaneously for all arms
`i ∈ Fin n` and all sample sizes `t ≥ 1` with `betaGeneral` (`δ' = δ / n`). -/
theorem lemma_probound_general {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hX : ∀ i, IsHalfBounded (X i))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    coordSampleMeasure n hm
      {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω)
        (alphaRadius betaGeneral (δ / (n : ℝ)))} ≤ ENNReal.ofReal δ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ'0 : 0 < δ / (n : ℝ) := div_pos hδ0 hnR
  have hδ'1 : δ / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnR]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsub : {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω)
      (alphaRadius betaGeneral (δ / (n : ℝ)))} ⊆
      ⋃ i : Fin n, {ω | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaGeneral (δ / (n : ℝ)) t <
          |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} := by
    intro ω hnot
    rw [Set.mem_ofPred_eq, eventAlpha_iff] at hnot
    push Not at hnot
    obtain ⟨i, t, ht1, hlt⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨i, t, ht1, hlt⟩
  have harm : ∀ i : Fin n, coordSampleMeasure n hm
      {ω | ∃ t : ℕ, 1 ≤ t ∧ alphaRadius betaGeneral (δ / (n : ℝ)) t <
        |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} ≤
      ENNReal.ofReal (δ / (n : ℝ)) := by
    intro i
    let νi : Measure ℝ := (uniformFinMeasure hm).map (coordSqDiff x (X i))
    have hmeas_c : Measurable (coordSqDiff x (X i)) := measurable_of_countable _
    have : IsProbabilityMeasure νi :=
      (Measure.isProbabilityMeasure_map_iff hmeas_c.aemeasurable).mpr inferInstance
    have h01 : ∀ᵐ y ∂νi, y ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hmeas_c.aemeasurable measurableSet_Icc).mpr ?_
      exact ae_of_all _ fun j ↦ ⟨coordSqDiff_nonneg x (X i) j, coordSqDiff_le_one hx (hX i) j⟩
    have hmean : ∫ y, y ∂νi = datasetDist x X i := by
      change ∫ y, id y ∂((uniformFinMeasure hm).map (coordSqDiff x (X i))) = datasetDist x X i
      rw [integral_map hmeas_c.aemeasurable aestronglyMeasurable_id, datasetDist_apply]
      exact integral_coordSqDiff_uniform hm x (X i)
    have hsingle := single_arm_probound_general h01 hδ'0 hδ'1
    rw [hmean] at hsingle
    have hmeas_bad : MeasurableSet {v : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaGeneral (δ / (n : ℝ)) t < |empiricalMean v t - datasetDist x X i|} := by
      rw [show {v : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaGeneral (δ / (n : ℝ)) t < |empiricalMean v t - datasetDist x X i|} =
          ⋃ t : ℕ, ⋃ _ : 1 ≤ t,
            {v : ℕ → ℝ | alphaRadius betaGeneral (δ / (n : ℝ)) t <
              |empiricalMean v t - datasetDist x X i|} by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]]
      refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ ?_
      have hm_emp : Measurable fun v : ℕ → ℝ ↦ empiricalMean v t := by
        have heq : (fun v : ℕ → ℝ ↦ empiricalMean v t) =
            fun v ↦ (∑ r ∈ Finset.range t, v r) / (t : ℝ) := funext fun _ ↦ empiricalMean_eq _ _
        rw [heq]
        exact (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r).div_const _
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (hm_emp.sub measurable_const))
    have hmeas_map : Measurable (fun (ω : Fin n × ℕ → Fin m) r ↦ sampledSqDiffs x X ω i r) :=
      Measurable.of_eval fun r ↦ hmeas_c.comp (measurable_pi_apply (i, r))
    have hpre : {ω : Fin n × ℕ → Fin m | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaGeneral (δ / (n : ℝ)) t <
          |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} =
        (fun ω r ↦ sampledSqDiffs x X ω i r) ⁻¹'
          {v : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧ alphaRadius betaGeneral (δ / (n : ℝ)) t <
            |empiricalMean v t - datasetDist x X i|} := rfl
    rw [hpre, ← Measure.map_apply hmeas_map hmeas_bad, map_sampledSqDiffs_arm hm x X i]
    exact hsingle
  calc coordSampleMeasure n hm
        {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω)
          (alphaRadius betaGeneral (δ / (n : ℝ)))}
      ≤ coordSampleMeasure n hm (⋃ i : Fin n, {ω | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaGeneral (δ / (n : ℝ)) t <
            |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|}) := measure_mono hsub
    _ ≤ ∑' i : Fin n, coordSampleMeasure n hm {ω | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaGeneral (δ / (n : ℝ)) t <
            |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} := measure_iUnion_le _
    _ = ∑ i : Fin n, coordSampleMeasure n hm {ω | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaGeneral (δ / (n : ℝ)) t <
            |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} := tsum_fintype _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (δ / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ harm i
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          mul_div_cancel₀ _ hnR.ne']

/-- **Lemma 3 (`lem:probound`, small `δ ∈ (0, 0.05)`, Footnote 2, `main.tex:325-331, 569-578`)**:
under `‖x‖_∞ ≤ 1/2` and `‖x_i‖_∞ ≤ 1/2`, with probability at least `1 - δ`, the anytime
confidence event `EventAlpha` holds with Footnote 2's `betaSmall` (`δ' = δ / n`). -/
theorem lemma_probound_small_delta {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hX : ∀ i, IsHalfBounded (X i))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 20) :
    coordSampleMeasure n hm
      {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω)
        (alphaRadius betaSmall (δ / (n : ℝ)))} ≤ ENNReal.ofReal δ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ'0 : 0 < δ / (n : ℝ) := div_pos hδ0 hnR
  have hδ'1 : δ / (n : ℝ) ≤ (1 : ℝ) / 20 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hnR]
    nlinarith
  have hsub : {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω)
      (alphaRadius betaSmall (δ / (n : ℝ)))} ⊆
      ⋃ i : Fin n, {ω | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaSmall (δ / (n : ℝ)) t <
          |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} := by
    intro ω hnot
    rw [Set.mem_ofPred_eq, eventAlpha_iff] at hnot
    push Not at hnot
    obtain ⟨i, t, ht1, hlt⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨i, t, ht1, hlt⟩
  have harm : ∀ i : Fin n, coordSampleMeasure n hm
      {ω | ∃ t : ℕ, 1 ≤ t ∧ alphaRadius betaSmall (δ / (n : ℝ)) t <
        |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} ≤
      ENNReal.ofReal (δ / (n : ℝ)) := by
    intro i
    let νi : Measure ℝ := (uniformFinMeasure hm).map (coordSqDiff x (X i))
    have hmeas_c : Measurable (coordSqDiff x (X i)) := measurable_of_countable _
    have : IsProbabilityMeasure νi :=
      (Measure.isProbabilityMeasure_map_iff hmeas_c.aemeasurable).mpr inferInstance
    have h01 : ∀ᵐ y ∂νi, y ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hmeas_c.aemeasurable measurableSet_Icc).mpr ?_
      exact ae_of_all _ fun j ↦ ⟨coordSqDiff_nonneg x (X i) j, coordSqDiff_le_one hx (hX i) j⟩
    have hmean : ∫ y, y ∂νi = datasetDist x X i := by
      change ∫ y, id y ∂((uniformFinMeasure hm).map (coordSqDiff x (X i))) = datasetDist x X i
      rw [integral_map hmeas_c.aemeasurable aestronglyMeasurable_id, datasetDist_apply]
      exact integral_coordSqDiff_uniform hm x (X i)
    have hsingle := single_arm_probound_small_delta h01 hδ'0 hδ'1
    rw [hmean] at hsingle
    have hmeas_bad : MeasurableSet {v : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaSmall (δ / (n : ℝ)) t < |empiricalMean v t - datasetDist x X i|} := by
      rw [show {v : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaSmall (δ / (n : ℝ)) t < |empiricalMean v t - datasetDist x X i|} =
          ⋃ t : ℕ, ⋃ _ : 1 ≤ t,
            {v : ℕ → ℝ | alphaRadius betaSmall (δ / (n : ℝ)) t <
              |empiricalMean v t - datasetDist x X i|} by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]]
      refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ ?_
      have hm_emp : Measurable fun v : ℕ → ℝ ↦ empiricalMean v t := by
        have heq : (fun v : ℕ → ℝ ↦ empiricalMean v t) =
            fun v ↦ (∑ r ∈ Finset.range t, v r) / (t : ℝ) := funext fun _ ↦ empiricalMean_eq _ _
        rw [heq]
        exact (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r).div_const _
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (hm_emp.sub measurable_const))
    have hmeas_map : Measurable (fun (ω : Fin n × ℕ → Fin m) r ↦ sampledSqDiffs x X ω i r) :=
      Measurable.of_eval fun r ↦ hmeas_c.comp (measurable_pi_apply (i, r))
    have hpre : {ω : Fin n × ℕ → Fin m | ∃ t : ℕ, 1 ≤ t ∧
        alphaRadius betaSmall (δ / (n : ℝ)) t <
          |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} =
        (fun ω r ↦ sampledSqDiffs x X ω i r) ⁻¹'
          {v : ℕ → ℝ | ∃ t : ℕ, 1 ≤ t ∧ alphaRadius betaSmall (δ / (n : ℝ)) t <
            |empiricalMean v t - datasetDist x X i|} := rfl
    rw [hpre, ← Measure.map_apply hmeas_map hmeas_bad, map_sampledSqDiffs_arm hm x X i]
    exact hsingle
  calc coordSampleMeasure n hm
        {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω)
          (alphaRadius betaSmall (δ / (n : ℝ)))}
      ≤ coordSampleMeasure n hm (⋃ i : Fin n, {ω | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaSmall (δ / (n : ℝ)) t <
            |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|}) := measure_mono hsub
    _ ≤ ∑' i : Fin n, coordSampleMeasure n hm {ω | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaSmall (δ / (n : ℝ)) t <
            |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} := measure_iUnion_le _
    _ = ∑ i : Fin n, coordSampleMeasure n hm {ω | ∃ t : ℕ, 1 ≤ t ∧
          alphaRadius betaSmall (δ / (n : ℝ)) t <
            |empiricalMean (sampledSqDiffs x X ω i) t - datasetDist x X i|} := tsum_fintype _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (δ / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ harm i
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          mul_div_cancel₀ _ hnR.ne']

end Papers.arxiv_1902_09465
