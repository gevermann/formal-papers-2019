module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Independence.Integration

/-!
# Fourier-Analytic Bounds for Good Complex Laws

Good complex laws, Fourier energy `fourierEnergy`, the Esseen/Tao–Vu Fourier anti-concentration
inequalities, and the doubling lemma (`arXiv:1908.11255v3`, Section 2).

## Main declarations

* `IsGoodComplexLaw`, `HasFiniteNonzeroVarComplexLaw`,
  `IsCenteredUnitVarComplexLaw`,
  `exists_closedBall_le_of_hasFiniteNonzeroVar`,
  `exists_isGoodComplexLaw_of_hasFiniteNonzeroVar`,
  `IsCenteredUnitVarComplexLaw.exists_isGoodComplexLaw`:
  `C`-good complex laws (`Definition 2.6` and `Lemma 2.7`).
* `xiNormSq`, `symmBernoulliLaw`,
  `fourierEnergy`, `lawLevyConc_le_exp_mul_fourierEnergy`,
  `fourierEnergy_le_integral_xiNormSq`:
  `‖w‖_ξ^2`, symmetrized Bernoulli difference law, `P_ξ(v)`, and `Lemma 2.10`.
* `fourierEnergy_mul_le_append`,
  `fourierEnergy_mul_le_two_mul_append`:
  the doubling lemma `P_ξ(v) P_ξ(w) ≤ P_ξ(vw) ≤ 2 P_ξ(vw)` (`Lemma 2.11`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Definition 2.6: `IsGoodComplexLaw`.
- Lemma 2.7:
  `exists_isGoodComplexLaw_of_hasFiniteNonzeroVar`,
  `IsCenteredUnitVarComplexLaw.exists_isGoodComplexLaw`.
- Lemma 2.10: `xiNormSq`,
  `symmBernoulliLaw`, `fourierEnergy`,
  `lawLevyConc_le_exp_mul_fourierEnergy`,
  `fourierEnergy_le_integral_xiNormSq`.
- Lemma 2.11: `fourierEnergy_mul_le_append`,
  `fourierEnergy_mul_le_two_mul_append`.

-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Good complex laws and finite nonzero variance -/

section GoodLaws

/-- A complex probability law `μ` is `C`-good (`C ≥ 1`) if for independent copies `ξ₁, ξ₂ ~ μ`,
`P(C⁻¹ ≤ ‖ξ₁ - ξ₂‖ ≤ C) ≥ C⁻¹`. -/
def IsGoodComplexLaw (μ : Measure ℂ) (C : ℝ) : Prop :=
  1 ≤ C ∧
    C⁻¹ ≤ (μ.prod μ).real {p : ℂ × ℂ | C⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C}

/-- Definitional expansion of `IsGoodComplexLaw`. -/
theorem isGoodComplexLaw_def (μ : Measure ℂ) (C : ℝ) :
    IsGoodComplexLaw μ C ↔
      1 ≤ C ∧
        C⁻¹ ≤ (μ.prod μ).real {p : ℂ × ℂ | C⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C} :=
  Iff.rfl

@[simp, grind =]
theorem isGoodComplexLaw_iff {μ : Measure ℂ} {C : ℝ} :
    IsGoodComplexLaw μ C ↔
      1 ≤ C ∧
        C⁻¹ ≤ (μ.prod μ).real {p : ℂ × ℂ | C⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C} :=
  Iff.rfl

/-- Lower bound `1 ≤ C` for a `C`-good complex law. -/
theorem IsGoodComplexLaw.one_le {μ : Measure ℂ} {C : ℝ} (h : IsGoodComplexLaw μ C) :
    1 ≤ C := h.1

/-- Positivity `0 < C` for a `C`-good complex law. -/
theorem IsGoodComplexLaw.pos {μ : Measure ℂ} {C : ℝ} (h : IsGoodComplexLaw μ C) :
    0 < C := zero_lt_one.trans_le h.1

/-- Monotonicity of `IsGoodComplexLaw` in the parameter `C`: if `μ` is `C`-good and `C ≤ C'`,
then `μ` is `C'`-good. -/
theorem IsGoodComplexLaw.mono {μ : Measure ℂ} {C C' : ℝ} (h : IsGoodComplexLaw μ C)
    [IsProbabilityMeasure μ] (hCC' : C ≤ C') : IsGoodComplexLaw μ C' := by
  have hC : 0 < C := h.pos
  have hC' : 0 < C' := hC.trans_le hCC'
  refine ⟨h.1.trans hCC', ?_⟩
  have hinv : C'⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCC'
  have hsub : {p : ℂ × ℂ | C⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C} ⊆
      {p : ℂ × ℂ | C'⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C'} := fun p hp ↦
    ⟨hinv.trans hp.1, hp.2.trans hCC'⟩
  exact hinv.trans (h.2.trans (measureReal_mono hsub))

/-- A complex probability law `μ` has finite nonzero variance if `μ` is a probability measure,
`∫ ‖z‖² ∂μ < ∞`, and `0 < ∫ ‖z - ∫ w ∂μ‖² ∂μ`. -/
def HasFiniteNonzeroVarComplexLaw (μ : Measure ℂ) : Prop :=
  IsProbabilityMeasure μ ∧
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ ∧
    0 < ∫ z : ℂ, ‖z - ∫ w : ℂ, w ∂μ‖ ^ 2 ∂μ

/-- Definitional expansion of `HasFiniteNonzeroVarComplexLaw`. -/
theorem hasFiniteNonzeroVarComplexLaw_def (μ : Measure ℂ) :
    HasFiniteNonzeroVarComplexLaw μ ↔
      IsProbabilityMeasure μ ∧
        Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ ∧
        0 < ∫ z : ℂ, ‖z - ∫ w : ℂ, w ∂μ‖ ^ 2 ∂μ :=
  Iff.rfl

/-- A complex probability law `μ` is centered with unit variance if `∫ z ∂μ = 0` and
`∫ ‖z‖² ∂μ = 1` (with `‖·‖²` integrable). -/
def IsCenteredUnitVarComplexLaw (μ : Measure ℂ) : Prop :=
  IsProbabilityMeasure μ ∧
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ ∧
    (∫ z : ℂ, z ∂μ = 0) ∧
    (∫ z : ℂ, ‖z‖ ^ 2 ∂μ = 1)

/-- Definitional expansion of `IsCenteredUnitVarComplexLaw`. -/
theorem isCenteredUnitVarComplexLaw_def (μ : Measure ℂ) :
    IsCenteredUnitVarComplexLaw μ ↔
      IsProbabilityMeasure μ ∧
        Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ ∧
        (∫ z : ℂ, z ∂μ = 0) ∧
        (∫ z : ℂ, ‖z‖ ^ 2 ∂μ = 1) :=
  Iff.rfl

/-- Every centered unit-variance complex law has finite nonzero variance. -/
theorem IsCenteredUnitVarComplexLaw.hasFiniteNonzeroVar {μ : Measure ℂ}
    (hμ : IsCenteredUnitVarComplexLaw μ) :
    HasFiniteNonzeroVarComplexLaw μ := by
  refine ⟨hμ.1, hμ.2.1, ?_⟩
  simp [hμ.2.2.1, hμ.2.2.2]

/-- Any complex probability law with finite nonzero variance satisfies a uniform non-degeneracy
small-ball bound: there exist `v > 0` and `u ∈ (0, 1)` with `μ(B(x, v)) ≤ u` for all `x ∈ ℂ`. -/
theorem exists_closedBall_le_of_hasFiniteNonzeroVar {μ : Measure ℂ}
    (hμ : HasFiniteNonzeroVarComplexLaw μ) :
    ∃ v u : ℝ, 0 < v ∧ 0 < u ∧ u < 1 ∧ ∀ x : ℂ, μ.real {z : ℂ | ‖z - x‖ ≤ v} ≤ u := by
  have : IsProbabilityMeasure μ := hμ.1
  by_contra hnone
  push Not at hnone
  have h1 : ∀ k : ℕ, ∃ x : ℂ,
      1 - 1 / ((k : ℝ) + 2) < μ.real {z : ℂ | ‖z - x‖ ≤ 1 / ((k : ℝ) + 1)} := by
    intro k
    have hv : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hu1 : (0 : ℝ) < 1 - 1 / ((k : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hu2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      rw [sub_lt_self_iff]; positivity
    exact hnone (1 / ((k : ℝ) + 1)) (1 - 1 / ((k : ℝ) + 2)) hv hu1 hu2
  choose x hx using h1
  have hdist : ∀ j k : ℕ, j ≤ k → ‖x j - x k‖ ≤ 1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
    intro j k _
    let A : Set ℂ := {z | ‖z - x j‖ ≤ 1 / ((j : ℝ) + 1)}
    let B : Set ℂ := {z | ‖z - x k‖ ≤ 1 / ((k : ℝ) + 1)}
    have hB_meas : MeasurableSet B :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hsum : 1 < μ.real A + μ.real B := by
      have hj_le : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ zero_lt_two (by linarith)
      have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ zero_lt_two (by linarith)
      have hj0 : 0 < 1 / ((j : ℝ) + 2) := by positivity
      linarith [hx j, hx k]
    have hne : (A ∩ B).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hunion : μ.real (A ∪ B) = μ.real A + μ.real B :=
        measureReal_union (Set.disjoint_iff_inter_eq_empty.mpr hempty) hB_meas
      have hle1 : μ.real (A ∪ B) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith
    rcases hne with ⟨z, hzA, hzB⟩
    calc ‖x j - x k‖
        = ‖(z - x k) - (z - x j)‖ := by ring_nf
      _ ≤ ‖z - x k‖ + ‖z - x j‖ := norm_sub_le _ _
      _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((j : ℝ) + 1) := add_le_add hzB hzA
      _ = 1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_comm _ _
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := hdist (min j k) (max j k) (min_le_max)
    have hnorm_symm : ‖x j - x k‖ = ‖x (min j k) - x (max j k)‖ := by
      rcases le_total j k with hjk | hkj
      · simp [min_eq_left hjk, max_eq_right hjk]
      · simp [min_eq_right hkj, max_eq_left hkj, norm_sub_rev]
    rw [hnorm_symm]
    have hj_pos : (0 : ℝ) < ((min j k : ℕ) : ℝ) + 1 := by positivity
    have hk_pos : (0 : ℝ) < ((max j k : ℕ) : ℝ) + 1 := by positivity
    have hmin_ge : N ≤ min j k := le_min hj hk
    have hmax_ge : N ≤ max j k := hk.trans (le_max_right _ _)
    have hj_inv : 1 / (((min j k : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hk_inv : 1 / (((max j k : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hN_lt : 2 / ((N : ℝ) + 1) < ε := by
      have hN1 : 4 / ε < (N : ℝ) + 1 := hN.trans (by linarith)
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN1
      nlinarith
    have hsum_le : 1 / (((min j k : ℕ) : ℝ) + 1) + 1 / (((max j k : ℕ) : ℝ) + 1) ≤
        2 / ((N : ℝ) + 1) := by
      have h2 : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
      linarith [hj_inv, hk_inv, h2]
    exact hle.trans_lt (hsum_le.trans_lt hN_lt)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hball_one : ∀ r : ℝ, 0 < r → μ.real {z : ℂ | ‖z - x₀‖ ≤ r} = 1 := by
    intro r hr
    refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 / r)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / ε)
    rw [Metric.tendsto_atTop] at hx₀
    obtain ⟨K₃, hK₃⟩ := hx₀ (r / 2) (half_pos hr)
    let k := max K₁ (max K₂ K₃)
    have hsub : {z : ℂ | ‖z - x k‖ ≤ 1 / ((k : ℝ) + 1)} ⊆ {z : ℂ | ‖z - x₀‖ ≤ r} := by
      intro z hz
      have hxk : ‖x k - x₀‖ < r / 2 := by
        rw [← dist_eq_norm]; exact hK₃ k (le_trans (le_max_right _ _) (le_max_right _ _))
      have hk1 : 1 / ((k : ℝ) + 1) < r / 2 := by
        have hkK1 : 2 / r < (k : ℝ) + 1 :=
          hK₁.trans_le (by
            have h1 : (K₁ : ℝ) ≤ k := by exact_mod_cast le_max_left K₁ _
            linarith)
        rw [div_lt_iff₀ hr] at hkK1
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        linarith
      calc ‖z - x₀‖
          = ‖(z - x k) + (x k - x₀)‖ := by ring_nf
        _ ≤ ‖z - x k‖ + ‖x k - x₀‖ := norm_add_le _ _
        _ ≤ 1 / ((k : ℝ) + 1) + r / 2 := add_le_add hz hxk.le
        _ ≤ r := by linarith
    have hk_eps : 1 / ((k : ℝ) + 2) < ε := by
      have hkK2 : 1 / ε < (k : ℝ) + 2 := by
        have hk2 : (K₂ : ℝ) ≤ k := by
          exact_mod_cast (le_max_left K₂ K₃).trans (le_max_right _ _)
        linarith
      rw [div_lt_iff₀ hε] at hkK2
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h1 := (hx k).trans_le (measureReal_mono hsub)
    linarith
  have hsingle : μ {x₀} = 1 := by
    have heq : ({x₀} : Set ℂ) = ⋂ m : ℕ, {z : ℂ | ‖z - x₀‖ ≤ 1 / ((m : ℝ) + 1)} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl m; simp only [sub_self, norm_zero, one_div, inv_nonneg]; positivity
      · intro hm
        rw [← sub_eq_zero, ← norm_eq_zero]
        refine le_antisymm ?_ (norm_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / ε)
        have h1 : 1 / ((m : ℝ) + 1) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hε] at hm_gt
          linarith
        exact (hm m).trans (by linarith)
    have hanti : Antitone fun m : ℕ ↦ {z : ℂ | ‖z - x₀‖ ≤ 1 / ((m : ℝ) + 1)} := by
      intro m n hmn z hz
      have hmn' : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        gcongr
      exact hz.trans hmn'
    have hmeas_seq : ∀ m : ℕ, NullMeasurableSet {z : ℂ | ‖z - x₀‖ ≤ 1 / ((m : ℝ) + 1)} μ :=
      fun m ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet.nullMeasurableSet
    have htend := tendsto_measure_iInter_atTop hmeas_seq hanti ⟨0, measure_ne_top μ _⟩
    have hconst : ∀ m : ℕ, μ {z : ℂ | ‖z - x₀‖ ≤ 1 / ((m : ℝ) + 1)} = 1 := by
      intro m
      have hr := hball_one (1 / ((m : ℝ) + 1)) (by positivity)
      rw [measureReal_def] at hr
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hr, ENNReal.ofReal_one]
    have htend1 : Tendsto (fun m : ℕ ↦ μ {z : ℂ | ‖z - x₀‖ ≤ 1 / ((m : ℝ) + 1)})
        atTop (𝓝 1) := by
      have hfun : (fun m : ℕ ↦ μ {z : ℂ | ‖z - x₀‖ ≤ 1 / ((m : ℝ) + 1)}) = fun _ ↦ (1 : ℝ≥0∞) :=
        funext hconst
      rw [hfun]
      exact tendsto_const_nhds
    rw [heq]
    exact tendsto_nhds_unique htend htend1
  have hdirac : μ = Measure.dirac x₀ := by
    ext s hs
    by_cases hx0s : x₀ ∈ s
    · rw [Measure.dirac_apply' x₀ hs, Set.indicator_of_mem hx0s, Pi.one_apply]
      exact le_antisymm ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)
        (hsingle ▸ measure_mono (Set.singleton_subset_iff.mpr hx0s))
    · rw [Measure.dirac_apply' x₀ hs, Set.indicator_of_notMem hx0s]
      have hsub : s ⊆ ({x₀} : Set ℂ)ᶜ := Set.subset_compl_singleton_iff.mpr hx0s
      have hcompl : μ ({x₀} : Set ℂ)ᶜ = 0 := by
        rw [measure_compl (measurableSet_singleton x₀) (measure_ne_top μ _), measure_univ,
          hsingle, tsub_self]
      exact le_antisymm ((measure_mono hsub).trans_eq hcompl) bot_le
  have hvar0 : ∫ z : ℂ, ‖z - ∫ w : ℂ, w ∂μ‖ ^ 2 ∂μ = 0 := by
    rw [hdirac]
    simp
  linarith [hμ.2.2]

/-- Any complex probability law with finite nonzero variance is `C`-good for some
`C ≥ 1`. -/
theorem exists_isGoodComplexLaw_of_hasFiniteNonzeroVar {μ : Measure ℂ}
    (hμ : HasFiniteNonzeroVarComplexLaw μ) :
    ∃ C : ℝ, IsGoodComplexLaw μ C := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨v, u, hv_pos, hu_pos, hu_lt, hconc⟩ := exists_closedBall_le_of_hasFiniteNonzeroVar hμ
  have hprod_le_u : (μ.prod μ).real {p : ℂ × ℂ | ‖p.1 - p.2‖ ≤ v} ≤ u := by
    let S : Set (ℂ × ℂ) := {p : ℂ × ℂ | ‖p.1 - p.2‖ ≤ v}
    have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hprod_eq : (μ.prod μ) S = ∫⁻ y, μ {x : ℂ | ‖x - y‖ ≤ v} ∂μ :=
      Measure.prod_apply_symm hS
    have hle : (μ.prod μ) S ≤ ENNReal.ofReal u := by
      rw [hprod_eq]
      calc ∫⁻ y, μ {x : ℂ | ‖x - y‖ ≤ v} ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal u ∂μ := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
            exact ENNReal.ofReal_le_ofReal (hconc y)
        _ = ENNReal.ofReal u := by simp
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hu_pos.le)
  have hsq_prod : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) (μ.prod μ) := by
    have h1 : Integrable (fun p : ℂ × ℂ ↦ ‖p.1‖ ^ 2) (μ.prod μ) :=
      hμ.2.1.comp_fst μ
    have h2 : Integrable (fun p : ℂ × ℂ ↦ ‖p.2‖ ^ 2) (μ.prod μ) :=
      hμ.2.1.comp_snd μ
    refine Integrable.mono' ((h1.add h2).const_mul 2) (by fun_prop)
      (Eventually.of_forall fun p ↦ ?_)
    have htri : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
    have hsq : ‖p.1 - p.2‖ ^ 2 ≤ (‖p.1‖ + ‖p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : (‖p.1‖ + ‖p.2‖) ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq.trans hquad
  let M2 : ℝ := ∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ)
  let R : ℝ := Real.sqrt (2 * (M2 + 1) / (1 - u))
  have hR_pos : 0 < R := by
    have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
    exact Real.sqrt_pos.mpr (by positivity)
  have hmarkov : (μ.prod μ).real {p : ℂ × ℂ | R < ‖p.1 - p.2‖} ≤ (1 - u) / 2 := by
    let A : Set (ℂ × ℂ) := {p : ℂ × ℂ | R < ‖p.1 - p.2‖}
    have hA_meas : MeasurableSet A :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hpt : ∀ p : ℂ × ℂ, A.indicator (fun _ ↦ R ^ 2) p ≤ ‖p.1 - p.2‖ ^ 2 := by
      intro p
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp]
        exact pow_le_pow_left₀ hR_pos.le (le_of_lt hp) 2
      · rw [Set.indicator_of_notMem hp]; exact sq_nonneg _
    have hint_ind : Integrable (A.indicator (fun _ ↦ R ^ 2)) (μ.prod μ) :=
      (integrable_const _).indicator hA_meas
    have hle_int : R ^ 2 * (μ.prod μ).real A ≤ M2 := by
      have hi := integral_mono hint_ind hsq_prod hpt
      simpa [integral_indicator hA_meas, measureReal_def, mul_comm] using hi
    have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hR_sq : R ^ 2 = 2 * (M2 + 1) / (1 - u) := Real.sq_sqrt (by positivity)
    rw [hR_sq] at hle_int
    have hpos_den : 0 < 2 * (M2 + 1) / (1 - u) := by positivity
    calc (μ.prod μ).real A
        ≤ M2 / (2 * (M2 + 1) / (1 - u)) := (le_div_iff₀' hpos_den).mpr hle_int
      _ = (M2 / (M2 + 1)) * ((1 - u) / 2) := by field_simp
      _ ≤ 1 * ((1 - u) / 2) := by
          gcongr
          exact (div_le_one (by linarith)).mpr (by linarith)
      _ = (1 - u) / 2 := one_mul _
  let C : ℝ := max (max (max 1 v⁻¹) R) (2 / (1 - u))
  have hC1 : 1 ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCv : C⁻¹ ≤ v := by
    have hvC : v⁻¹ ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc C⁻¹ ≤ (v⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hv_pos) hvC
      _ = v := inv_inv v
  have hCR : R ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCu : C⁻¹ ≤ (1 - u) / 2 := by
    have huC : 2 / (1 - u) ≤ C := le_max_right _ _
    calc C⁻¹ ≤ (2 / (1 - u))⁻¹ := inv_anti₀ (by positivity) huC
      _ = (1 - u) / 2 := by rw [inv_div]
  refine ⟨C, hC1, ?_⟩
  let E1 : Set (ℂ × ℂ) := {p | ‖p.1 - p.2‖ ≤ v}
  let E2 : Set (ℂ × ℂ) := {p | R < ‖p.1 - p.2‖}
  let G : Set (ℂ × ℂ) := {p | C⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C}
  have hcov : Set.univ ⊆ G ∪ (E1 ∪ E2) := by
    intro p _
    by_cases h1 : ‖p.1 - p.2‖ ≤ v
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : R < ‖p.1 - p.2‖
      · exact Or.inr (Or.inr h2)
      · push Not at h1 h2
        exact Or.inl ⟨hCv.trans h1.le, h2.trans hCR⟩
  have hG_le : 1 ≤ (μ.prod μ).real G + ((μ.prod μ).real E1 + (μ.prod μ).real E2) := by
    calc (1 : ℝ) = (μ.prod μ).real Set.univ := probReal_univ.symm
      _ ≤ (μ.prod μ).real (G ∪ (E1 ∪ E2)) := measureReal_mono hcov
      _ ≤ (μ.prod μ).real G + (μ.prod μ).real (E1 ∪ E2) := measureReal_union_le _ _
      _ ≤ (μ.prod μ).real G + ((μ.prod μ).real E1 + (μ.prod μ).real E2) := by
          gcongr; exact measureReal_union_le _ _
  have hG_ge : (1 - u) / 2 ≤ (μ.prod μ).real G := by linarith
  exact hCu.trans hG_ge

/-- Every centered unit-variance complex probability law is `C`-good for some `C ≥ 1`. -/
theorem IsCenteredUnitVarComplexLaw.exists_isGoodComplexLaw {μ : Measure ℂ}
    (hμ : IsCenteredUnitVarComplexLaw μ) :
    ∃ C : ℝ, IsGoodComplexLaw μ C :=
  exists_isGoodComplexLaw_of_hasFiniteNonzeroVar hμ.hasFiniteNonzeroVar

end GoodLaws

/-! ### 2. Symmetrized Bernoulli law, `‖w‖_ξ^2`, and Fourier energy `P_ξ(v)` -/

section FourierEnergy

/-- The `ξ`-norm squared `‖w‖_ξ^2 = 𝔼[‖Re(w (ξ₁ - ξ₂))‖_{ℝ/ℤ}^2]`. -/
def xiNormSq (μ : Measure ℂ) (w : ℂ) : ℝ :=
  ∫ p : ℂ × ℂ, torusDist (w * (p.1 - p.2)).re ^ 2 ∂(μ.prod μ)

/-- Definitional expansion of `xiNormSq`. -/
theorem xiNormSq_def (μ : Measure ℂ) (w : ℂ) :
    xiNormSq μ w = ∫ p : ℂ × ℂ, torusDist (w * (p.1 - p.2)).re ^ 2 ∂(μ.prod μ) := by rfl

/-- `xiNormSq μ w` is always nonnegative. -/
theorem xiNormSq_nonneg (μ : Measure ℂ) (w : ℂ) : 0 ≤ xiNormSq μ w :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `xiNormSq μ w` is at most `1 / 4` for any probability measure `μ`. -/
theorem xiNormSq_le_quarter (μ : Measure ℂ) [IsProbabilityMeasure μ] (w : ℂ) :
    xiNormSq μ w ≤ 1 / 4 := by
  have hle : ∀ p : ℂ × ℂ, torusDist (w * (p.1 - p.2)).re ^ 2 ≤ (1 / 4 : ℝ) := fun p ↦ by
    have := pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_le_half (w * (p.1 - p.2)).re) 2
    linarith
  calc xiNormSq μ w
      ≤ ∫ _p : ℂ × ℂ, (1 / 4 : ℝ) ∂(μ.prod μ) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) (Eventually.of_forall hle)
    _ = 1 / 4 := by simp

/-- `xiNormSq μ (-w) = xiNormSq μ w`. -/
@[simp, grind =]
theorem xiNormSq_neg (μ : Measure ℂ) (w : ℂ) : xiNormSq μ (-w) = xiNormSq μ w := by
  simp only [xiNormSq_def, neg_mul, Complex.neg_re, torusDist_neg]

/-- Law of `(ξ₁ - ξ₂) * Ber(1/2)` where `ξ₁, ξ₂ ~ μ` and `Ber(1/2) ∈ {0, 1}` are
independent. -/
def symmBernoulliLaw (μ : Measure ℂ) : Measure ℂ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℂ) +
    (1 / 2 : ℝ≥0∞) • (μ.prod μ).map (fun p : ℂ × ℂ ↦ p.1 - p.2)

/-- Definitional expansion of `symmBernoulliLaw`. -/
theorem symmBernoulliLaw_def (μ : Measure ℂ) :
    symmBernoulliLaw μ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℂ) +
        (1 / 2 : ℝ≥0∞) • (μ.prod μ).map (fun p : ℂ × ℂ ↦ p.1 - p.2) := by rfl

/-- The symmetrized Bernoulli difference law of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureSymmBernoulliLaw (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmBernoulliLaw μ) := by
  refine ⟨?_⟩
  rw [symmBernoulliLaw_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ,
    mul_one]
  simpa using ENNReal.add_halves 1

/-- `symmBernoulliLaw μ` is symmetric under negation. -/
theorem map_neg_symmBernoulliLaw (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    (symmBernoulliLaw μ).map Neg.neg = symmBernoulliLaw μ := by
  have hneg_prod : (μ.prod μ).map (Neg.neg ∘ fun p : ℂ × ℂ ↦ p.1 - p.2) =
      (μ.prod μ).map (fun p : ℂ × ℂ ↦ p.1 - p.2) := by
    have hswap : (μ.prod μ).map Prod.swap = μ.prod μ := Measure.prod_swap
    calc (μ.prod μ).map (Neg.neg ∘ fun p : ℂ × ℂ ↦ p.1 - p.2)
        = (μ.prod μ).map ((fun p : ℂ × ℂ ↦ p.1 - p.2) ∘ Prod.swap) := by
          congr 1; ext p; simp [Function.comp_apply]
      _ = ((μ.prod μ).map Prod.swap).map (fun p : ℂ × ℂ ↦ p.1 - p.2) := by
          rw [← Measure.map_map (by fun_prop) measurable_swap]
      _ = (μ.prod μ).map (fun p : ℂ × ℂ ↦ p.1 - p.2) := by rw [hswap]
  rw [symmBernoulliLaw_def, Measure.map_add _ _ measurable_neg,
    Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (by fun_prop), neg_zero,
    Measure.map_map (by fun_prop) (by fun_prop), hneg_prod]
  all_goals exact measurable_neg.aemeasurable

/-- Integral of a bounded measurable function against `symmBernoulliLaw μ`. -/
theorem integral_symmBernoulliLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] {f : ℂ → E}
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C) :
    ∫ x : ℂ, f x ∂(symmBernoulliLaw μ) =
      (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • ∫ p : ℂ × ℂ, f (p.1 - p.2) ∂(μ.prod μ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hint_dirac : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℂ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint_diff :
      Integrable f ((1 / 2 : ℝ≥0∞) • (μ.prod μ).map (fun p : ℂ × ℂ ↦ p.1 - p.2)) :=
    (Integrable.of_bound hf_meas.aestronglyMeasurable C (Eventually.of_forall hC)).smul_measure
      (by norm_num)
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [symmBernoulliLaw_def, integral_add_measure hint_dirac hint_diff, integral_smul_measure,
    integral_smul_measure, integral_dirac,
    integral_map (by fun_prop) hf_meas.aestronglyMeasurable, hhalf]

/-- The Fourier energy `P_ξ(v) = 𝔼_{x₁,...,xₙ}[exp(-π ‖∑ᵢ vᵢ xᵢ‖²)]`. -/
def fourierEnergy {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) : ℝ :=
  ∫ x : Fin n → ℂ, Real.exp (-Real.pi * ‖∑ i, v i * x i‖ ^ 2)
    ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ)

/-- Definitional expansion of `fourierEnergy`. -/
theorem fourierEnergy_def {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) :
    fourierEnergy v μ =
      ∫ x : Fin n → ℂ, Real.exp (-Real.pi * ‖∑ i, v i * x i‖ ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ) := by rfl

/-- `fourierEnergy v μ` is nonnegative. -/
theorem fourierEnergy_nonneg {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) :
    0 ≤ fourierEnergy v μ :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- `fourierEnergy v μ ≤ 1` for any probability measure `μ`. -/
theorem fourierEnergy_le_one {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    fourierEnergy v μ ≤ 1 := by
  calc fourierEnergy v μ
      ≤ ∫ _x : Fin n → ℂ, (1 : ℝ) ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖∑ i, v i * x i‖])
    _ = 1 := by simp

private lemma complex_inner_eq_re_mul_star (w z : ℂ) :
    @inner ℝ ℂ _ w z = (w * star z).re := by
  simp [Complex.inner, mul_comm]

private lemma norm_exp_two_pi_I_re (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_pi_norm_sq_eq_integral (w : ℂ) :
    Real.exp (-Real.pi * ‖w‖ ^ 2) =
      ∫ z : ℂ, (Complex.exp (2 * Real.pi * Complex.I * ((w * star z).re : ℂ)) *
        (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re := by
  have hb : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  have hint :=
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) hb (2 * Real.pi * Complex.I) w
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hfin] at hint
  simp only [Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℂ) ≠ 0), Complex.cpow_one] at hint
  have hpi_div : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 :=
    div_self (by exact_mod_cast Real.pi_ne_zero)
  have hexp_val :
      (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (Real.pi : ℂ)) =
        ((-Real.pi * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 by
      ring_nf; rw [Complex.I_sq]; ring]
    field_simp [hpi_ne]
    push_cast
    ring
  rw [hpi_div, one_mul, hexp_val, ← Complex.ofReal_exp] at hint
  have hintegrand :
      (fun v : ℂ ↦ Complex.exp
        (-Real.pi * ‖v‖ ^ 2 + 2 * Real.pi * Complex.I * (@inner ℝ ℂ _ w v : ℂ))) =
        fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * ((w * star z).re : ℂ)) *
          (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ) := by
    ext z
    rw [complex_inner_eq_re_mul_star, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hintegrand] at hint
  have hint_int : Integrable (fun z : ℂ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((w * star z).re : ℂ)) *
        (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)) := by
    rw [← hintegrand]
    exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb (2 * Real.pi * Complex.I) w
  have hre_int :
      (∫ z : ℂ, Complex.exp (2 * Real.pi * Complex.I * ((w * star z).re : ℂ)) *
        (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re =
      ∫ z : ℂ, (Complex.exp (2 * Real.pi * Complex.I * ((w * star z).re : ℂ)) *
        (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re :=
    (Complex.reCLM.integral_comp_comm hint_int).symm
  rw [← hre_int, hint, Complex.ofReal_re]

private lemma integrable_exp_neg_pi_complex :
    Integrable (fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2)) := by
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ)
    (show 0 < (Real.pi : ℂ).re by simpa using Real.pi_pos) 0 0
  have hint_norm :
      Integrable (fun z : ℂ ↦
        ‖Complex.exp (-(Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (@inner ℝ ℂ _ 0 z : ℂ))‖) :=
    hint.norm
  convert hint_norm using 1
  ext z
  rw [zero_mul, add_zero, show -(Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-Real.pi * ‖z‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_ofReal]

private lemma charSymmBernoulli_im_zero (μ : Measure ℂ) [IsProbabilityMeasure μ] (w z : ℂ) :
    (∫ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((w * x) * star z).re : ℂ))
      ∂(symmBernoulliLaw μ)).im = 0 := by
  have hint_c : Integrable (fun x : ℂ ↦
      Complex.exp (2 * Real.pi * Complex.I * (((w * x) * star z).re : ℂ)))
      (symmBernoulliLaw μ) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by
      rw [norm_exp_two_pi_I_re])
  have heq_neg :
      ∫ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((w * x) * star z).re : ℂ))
        ∂(symmBernoulliLaw μ) =
      ∫ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((w * (-x)) * star z).re : ℂ))
        ∂(symmBernoulliLaw μ) := by
    have hmap := map_neg_symmBernoulliLaw μ
    have him := integral_map (μ := symmBernoulliLaw μ) (φ := Neg.neg)
      (f := fun y : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (((w * y) * star z).re : ℂ)))
      measurable_neg.aemeasurable (by rw [hmap]; exact hint_c.1)
    rw [hmap] at him
    exact him
  have hstar :
      star (∫ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((w * x) * star z).re : ℂ))
        ∂(symmBernoulliLaw μ)) =
      ∫ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((w * (-x)) * star z).re : ℂ))
        ∂(symmBernoulliLaw μ) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat, mul_neg,
      neg_mul, Complex.neg_re, Complex.ofReal_neg]
  have him := congrArg Complex.im (heq_neg.trans hstar.symm)
  change (∫ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((w * x) * star z).re : ℂ))
    ∂(symmBernoulliLaw μ)).im =
    -(∫ x : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((w * x) * star z).re : ℂ))
    ∂(symmBernoulliLaw μ)).im at him
  linarith

private lemma complex_prod_re_of_im_zero {n : ℕ} (g : Fin n → ℂ) (hg : ∀ i, (g i).im = 0) :
    (∏ i, g i).re = ∏ i, (g i).re := by
  have hg_ofReal : ∀ i, g i = ((g i).re : ℂ) := fun i ↦ Complex.ext rfl (by simp [hg i])
  conv_lhs => arg 1; arg 2; ext i; rw [hg_ofReal i]
  norm_cast

private lemma fourierEnergy_eq_integral_fubini_re {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] :
    fourierEnergy v μ =
      ∫ z : ℂ, Real.exp (-Real.pi * ‖z‖ ^ 2) *
        (∫ x : Fin n → ℂ,
          Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))
          ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ)).re := by
  let Q := Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ
  have : IsProbabilityMeasure Q := inferInstance
  rw [fourierEnergy_def]
  have hconv_eq : (fun x : Fin n → ℂ ↦ Real.exp (-Real.pi * ‖∑ i, v i * x i‖ ^ 2)) =
      fun x ↦ ∫ z : ℂ, (Complex.exp (2 * Real.pi * Complex.I *
        (((∑ i, v i * x i) * star z).re : ℂ)) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re := by
    ext x; exact exp_neg_pi_norm_sq_eq_integral _
  rw [hconv_eq]
  have hintegrable_prod :
      Integrable (Function.uncurry fun (x : Fin n → ℂ) (z : ℂ) ↦
        (Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ)) *
          (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re) (Q.prod (volume : Measure ℂ)) := by
    have hdom : Integrable (fun p : (Fin n → ℂ) × ℂ ↦ Real.exp (-Real.pi * ‖p.2‖ ^ 2))
        (Q.prod (volume : Measure ℂ)) := integrable_exp_neg_pi_complex.comp_snd Q
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun p ↦ ?_)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_exp_two_pi_I_re, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [integral_integral_swap hintegrable_prod]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hint_ω : Integrable (fun x : Fin n → ℂ ↦
      Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))) Q :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun x ↦ by rw [norm_exp_two_pi_I_re])
  have hfact_ω : ∀ x : Fin n → ℂ,
      (Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ)) *
        (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re =
      Real.exp (-Real.pi * ‖z‖ ^ 2) *
        (Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))).re := by
    intro x; rw [mul_comm, Complex.re_ofReal_mul]
  simp_rw [hfact_ω, integral_const_mul]
  congr 1
  change ∫ x, Complex.reCLM (Complex.exp (2 * Real.pi * Complex.I *
    (((∑ i, v i * x i) * star z).re : ℂ))) ∂Q =
    Complex.reCLM (∫ x, Complex.exp (2 * Real.pi * Complex.I *
      (((∑ i, v i * x i) * star z).re : ℂ)) ∂Q)
  exact Complex.reCLM.integral_comp_comm hint_ω

private lemma integral_pi_charSymmBernoulli_re_eq_prod {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (z : ℂ) :
    (∫ x : Fin n → ℂ,
      Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))
      ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ)).re =
      ∏ i : Fin n, ∫ x : ℂ,
        (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
        ∂(symmBernoulliLaw μ) := by
  have hprod_eq : (fun x : Fin n → ℂ ↦
      Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))) =
      fun x ↦ ∏ i, Complex.exp (2 * Real.pi * Complex.I * (((v i * x i) * star z).re : ℂ)) := by
    ext x
    rw [← Complex.exp_sum, Finset.sum_mul]
    congr 1
    simp only [← Finset.mul_sum, Complex.re_sum, Complex.ofReal_sum]
  have hpi := integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n ↦ symmBernoulliLaw μ)
    (fun i x ↦ Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ)))
  rw [hprod_eq, hpi, complex_prod_re_of_im_zero _ (fun i ↦ charSymmBernoulli_im_zero μ (v i) z)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hint_c : Integrable (fun x : ℂ ↦
      Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ)))
      (symmBernoulliLaw μ) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by
      rw [norm_exp_two_pi_I_re])
  exact (Complex.reCLM.integral_comp_comm hint_c).symm

/-- Esseen-type Gaussian Fourier upper bound:
`lawLevyConc v μ r ≤ exp(π * r^2) * fourierEnergy v μ`. -/
theorem lawLevyConc_le_exp_mul_fourierEnergy {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (r : ℝ) :
    lawLevyConc v μ r ≤ Real.exp (Real.pi * r ^ 2) * fourierEnergy v μ := by
  by_cases hr : r < 0
  · rw [lawLevyConc_def, complexLevyConc_eq_zero_of_neg _ _ hr]
    exact mul_nonneg (Real.exp_pos _).le (fourierEnergy_nonneg v μ)
  · let P := Measure.pi fun _ : Fin n ↦ μ
    have : IsProbabilityMeasure P := inferInstance
    rw [lawLevyConc_def]
    refine complexLevyConc_le_of_forall fun (x : ℂ) ↦ ?_
    let E : Set (Fin n → ℂ) := {ω | ‖∑ i, v i * ω i - x‖ ≤ r}
    have hE_meas : MeasurableSet E := by
      have hcont : Continuous fun ω : Fin n → ℂ ↦ ‖∑ i, v i * ω i - x‖ := by fun_prop
      exact (isClosed_le hcont continuous_const).measurableSet
    have hE_le : P.real E ≤
        Real.exp (Real.pi * r ^ 2) *
          ∫ ω : Fin n → ℂ, Real.exp (-Real.pi * ‖∑ i, v i * ω i - x‖ ^ 2) ∂P := by
      have hpt : ∀ ω : Fin n → ℂ,
          E.indicator (fun _ ↦ (1 : ℝ)) ω ≤
            Real.exp (Real.pi * r ^ 2) * Real.exp (-Real.pi * ‖∑ i, v i * ω i - x‖ ^ 2) := by
        intro ω
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have hsq : ‖∑ i, v i * ω i - x‖ ^ 2 ≤ r ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hω 2
          nlinarith [Real.pi_pos]
        · rw [Set.indicator_of_notMem hω]
          exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hint1 : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const _).indicator hE_meas
      have hint2 : Integrable (fun ω : Fin n → ℂ ↦
          Real.exp (Real.pi * r ^ 2) * Real.exp (-Real.pi * ‖∑ i, v i * ω i - x‖ ^ 2)) P :=
        (Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
          (Real.exp (Real.pi * r ^ 2))
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
            refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
            exact Real.exp_le_one_iff.mpr
              (by nlinarith [Real.pi_pos, sq_nonneg ‖∑ i, v i * ω i - x‖])))
      have hmono := integral_mono hint1 hint2 hpt
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one,
        integral_const_mul] at hmono
      exact hmono
    have hint_exp :
        ∫ ω : Fin n → ℂ, Real.exp (-Real.pi * ‖∑ i, v i * ω i - x‖ ^ 2) ∂P ≤
          fourierEnergy v μ := by
      let Φ : Fin n → ℂ → ℂ := fun i z ↦
        ∫ w : ℂ, Complex.exp (2 * Real.pi * Complex.I * (((v i * w) * star z).re : ℂ)) ∂μ
      have hΦ_bdd : ∀ i z, ‖Φ i z‖ ≤ 1 := fun i z ↦ by
        calc ‖Φ i z‖
            ≤ ∫ w : ℂ, ‖Complex.exp (2 * Real.pi * Complex.I *
                (((v i * w) * star z).re : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ _w : ℂ, (1 : ℝ) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
              exact norm_exp_two_pi_I_re _
          _ = 1 := by simp
      have hΦ_norm_sq : ∀ i z,
          ‖Φ i z‖ ^ 2 =
            ∫ p : ℂ × ℂ, (Complex.exp (2 * Real.pi * Complex.I *
              (((v i * (p.1 - p.2)) * star z).re : ℂ))).re ∂(μ.prod μ) := by
        intro i z
        have hconj : star (Φ i z) =
            ∫ w : ℂ, Complex.exp
              (-2 * Real.pi * Complex.I * (((v i * w) * star z).re : ℂ)) ∂μ := by
          rw [Complex.star_def, ← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          change (starRingEnd ℂ) (Complex.exp _) = _
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat, mul_neg,
            neg_mul, ← Complex.star_def]
        have hprod_int : ‖Φ i z‖ ^ 2 = ((Φ i z) * star (Φ i z)).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hprod_eq : Φ i z * star (Φ i z) =
            ∫ p : ℂ × ℂ, Complex.exp (2 * Real.pi * Complex.I *
              (((v i * (p.1 - p.2)) * star z).re : ℂ)) ∂(μ.prod μ) := by
          rw [hconj, ← integral_prod_mul (μ := μ) (ν := μ)
            (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (((v i * w) * star z).re : ℂ)))
            (fun w : ℂ ↦ Complex.exp (-2 * Real.pi * Complex.I * (((v i * w) * star z).re : ℂ)))]
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [← Complex.exp_add]
          congr 1
          have hre_sub : (v i * p.1 * star z).re - (v i * p.2 * star z).re =
              (v i * (p.1 - p.2) * star z).re := by
            rw [← Complex.sub_re]
            congr 1
            ring
          calc 2 * (Real.pi : ℂ) * Complex.I * ((v i * p.1 * star z).re : ℂ) +
                -2 * (Real.pi : ℂ) * Complex.I * ((v i * p.2 * star z).re : ℂ)
              = 2 * (Real.pi : ℂ) * Complex.I *
                  (((v i * p.1 * star z).re - (v i * p.2 * star z).re : ℝ) : ℂ) := by
                push_cast; ring
            _ = 2 * (Real.pi : ℂ) * Complex.I * ((v i * (p.1 - p.2) * star z).re : ℂ) := by
                rw [hre_sub]
        rw [hprod_int, hprod_eq]
        have hint_p : Integrable (fun p : ℂ × ℂ ↦ Complex.exp (2 * Real.pi * Complex.I *
            (((v i * (p.1 - p.2)) * star z).re : ℂ))) (μ.prod μ) :=
          Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
            rw [norm_exp_two_pi_I_re])
        exact (Complex.reCLM.integral_comp_comm hint_p).symm
      have hΦ_amgm : ∀ z : ℂ, ‖∏ i, Φ i z‖ ≤
          ∏ i, (1 / 2 + 1 / 2 * ‖Φ i z‖ ^ 2) := by
        intro z
        rw [norm_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        have hsq : (‖Φ i z‖ - 1) ^ 2 ≥ 0 := sq_nonneg _
        linarith
      have hsym_single : ∀ i (z : ℂ),
          1 / 2 + 1 / 2 * ‖Φ i z‖ ^ 2 =
            ∫ x : ℂ, (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
              ∂(symmBernoulliLaw μ) := by
        intro i z
        rw [integral_symmBernoulliLaw μ (by fun_prop) ⟨1, fun x ↦ by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_exp_two_pi_I_re]⟩]
        simp [hΦ_norm_sq]
      have hprod_symm : ∀ z : ℂ,
          ∏ i : Fin n, (1 / 2 + 1 / 2 * ‖Φ i z‖ ^ 2) =
            (∫ x : Fin n → ℂ,
              Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))
              ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ)).re := by
        intro z
        rw [integral_pi_charSymmBernoulli_re_eq_prod]
        refine Finset.prod_congr rfl fun i _ ↦ hsym_single i z
      have hP_fubini :
          ∫ ω : Fin n → ℂ, Real.exp (-Real.pi * ‖∑ i, v i * ω i - x‖ ^ 2) ∂P =
            ∫ z : ℂ, Real.exp (-Real.pi * ‖z‖ ^ 2) *
              (Complex.exp (2 * Real.pi * Complex.I * ((-x * star z).re : ℂ)) *
                ∏ i, Φ i z).re := by
        have hconv_eq : (fun ω : Fin n → ℂ ↦ Real.exp (-Real.pi * ‖∑ i, v i * ω i - x‖ ^ 2)) =
            fun ω ↦ ∫ z : ℂ, (Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, v i * ω i - x) * star z).re : ℂ)) *
              (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re := by
          ext ω; exact exp_neg_pi_norm_sq_eq_integral _
        rw [hconv_eq]
        have hintegrable_prod :
            Integrable (Function.uncurry fun (ω : Fin n → ℂ) (z : ℂ) ↦
              (Complex.exp (2 * Real.pi * Complex.I *
                (((∑ i, v i * ω i - x) * star z).re : ℂ)) *
                (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re) (P.prod (volume : Measure ℂ)) := by
          have hdom : Integrable (fun p : (Fin n → ℂ) × ℂ ↦ Real.exp (-Real.pi * ‖p.2‖ ^ 2))
              (P.prod (volume : Measure ℂ)) := integrable_exp_neg_pi_complex.comp_snd P
          refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
            (Eventually.of_forall fun p ↦ ?_)
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_exp_two_pi_I_re, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [integral_integral_swap hintegrable_prod]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        have hint_ω : Integrable (fun ω : Fin n → ℂ ↦
            Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, v i * ω i - x) * star z).re : ℂ))) P :=
          Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
            (Eventually.of_forall fun ω ↦ by rw [norm_exp_two_pi_I_re])
        have hfact_ω : ∀ ω : Fin n → ℂ,
            (Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, v i * ω i - x) * star z).re : ℂ)) *
              (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ)).re =
            Real.exp (-Real.pi * ‖z‖ ^ 2) *
              (Complex.exp (2 * Real.pi * Complex.I *
                (((∑ i, v i * ω i - x) * star z).re : ℂ))).re := by
          intro ω
          rw [mul_comm, Complex.re_ofReal_mul]
        simp_rw [hfact_ω, integral_const_mul]
        congr 1
        have hre_comm :
            ∫ ω : Fin n → ℂ, (Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, v i * ω i - x) * star z).re : ℂ))).re ∂P =
            (∫ ω : Fin n → ℂ, Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i, v i * ω i - x) * star z).re : ℂ)) ∂P).re :=
          Complex.reCLM.integral_comp_comm hint_ω
        rw [hre_comm]
        congr 1
        have hsplit : (fun ω : Fin n → ℂ ↦
            Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * ω i - x) * star z).re : ℂ))) =
            fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * ((-x * star z).re : ℂ)) *
              ∏ i, Complex.exp (2 * Real.pi * Complex.I * (((v i * ω i) * star z).re : ℂ)) := by
          ext ω
          rw [← Complex.exp_sum, ← Complex.exp_add]
          congr 1
          have hre_split : ((∑ i, v i * ω i - x) * star z).re =
              (-x * star z).re + ∑ i, (v i * ω i * star z).re := by
            rw [← Complex.re_sum, ← Complex.add_re]
            congr 1
            rw [sub_mul, Finset.sum_mul]
            ring
          rw [hre_split]
          push_cast
          rw [mul_add, Finset.mul_sum]
        rw [hsplit, integral_const_mul]
        congr 1
        exact integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n ↦ μ)
          (fun i w ↦ Complex.exp (2 * Real.pi * Complex.I * (((v i * w) * star z).re : ℂ)))
      rw [hP_fubini, fourierEnergy_eq_integral_fubini_re v μ]
      have hint_lhs : Integrable (fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2) *
          (Complex.exp (2 * Real.pi * Complex.I * ((-x * star z).re : ℂ)) *
            ∏ i, Φ i z).re) := by
        have hΦ_meas : ∀ i, Measurable (Φ i) := fun i ↦ by
          refine StronglyMeasurable.measurable ?_
          change StronglyMeasurable fun z : ℂ ↦ ∫ w : ℂ,
            Complex.exp (2 * Real.pi * Complex.I * (((v i * w) * star z).re : ℂ)) ∂μ
          exact StronglyMeasurable.integral_prod_left
            (f := fun w z : ℂ ↦
              Complex.exp (2 * Real.pi * Complex.I * (((v i * w) * star z).re : ℂ)))
            (Continuous.stronglyMeasurable (by fun_prop))
        refine integrable_exp_neg_pi_complex.mono' ?_ ?_
        · exact (((by fun_prop : Measurable fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2)).mul
            (Complex.continuous_re.measurable.comp
              (Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun i _ ↦ hΦ_meas i))))
            |>.aestronglyMeasurable)
        · refine Eventually.of_forall fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_exp_two_pi_I_re, one_mul, norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hΦ_bdd i z
      have hint_rhs : Integrable (fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2) *
          (∫ x : Fin n → ℂ,
            Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))
            ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ)).re) := by
        let Q := Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ
        have hmeas_q : Measurable (fun z : ℂ ↦
            (∫ x : Fin n → ℂ,
              Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))
              ∂Q).re) := by
          refine Complex.continuous_re.measurable.comp (StronglyMeasurable.measurable ?_)
          exact StronglyMeasurable.integral_prod_left (Continuous.stronglyMeasurable (by fun_prop))
        refine integrable_exp_neg_pi_complex.mono'
          ((by fun_prop : Measurable fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2)).mul hmeas_q
            |>.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
        refine (Complex.abs_re_le_norm _).trans ?_
        calc ‖∫ x : Fin n → ℂ,
              Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ)) ∂Q‖
            ≤ ∫ x : Fin n → ℂ, ‖Complex.exp (2 * Real.pi * Complex.I *
                (((∑ i, v i * x i) * star z).re : ℂ))‖ ∂Q := norm_integral_le_integral_norm _
          _ = ∫ _x : Fin n → ℂ, (1 : ℝ) ∂Q := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              exact norm_exp_two_pi_I_re _
          _ = 1 := by simp
      refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc (Complex.exp (2 * Real.pi * Complex.I * ((-x * star z).re : ℂ)) * ∏ i, Φ i z).re
          ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((-x * star z).re : ℂ)) * ∏ i, Φ i z‖ :=
            Complex.re_le_norm _
        _ = ‖∏ i, Φ i z‖ := by rw [norm_mul, norm_exp_two_pi_I_re, one_mul]
        _ ≤ ∏ i, (1 / 2 + 1 / 2 * ‖Φ i z‖ ^ 2) := hΦ_amgm z
        _ = (∫ x : Fin n → ℂ,
              Complex.exp (2 * Real.pi * Complex.I * (((∑ i, v i * x i) * star z).re : ℂ))
              ∂(Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ)).re := hprod_symm z
    exact hE_le.trans (mul_le_mul_of_nonneg_left hint_exp (Real.exp_pos _).le)

private lemma real_cos_two_pi_le_one_sub (t : ℝ) :
    Real.cos (2 * Real.pi * t) ≤ 1 - 8 * torusDist t ^ 2 := by
  have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring]
    exact Real.cos_two_mul_eq_one_sub _
  rw [hcos]
  suffices hsin : 2 * torusDist t ≤ |Real.sin (Real.pi * t)| by
    have hsq : (2 * torusDist t) ^ 2 ≤ |Real.sin (Real.pi * t)| ^ 2 :=
      pow_le_pow_left₀ (by linarith [torusDist_nonneg t]) hsin 2
    rw [sq_abs] at hsq
    nlinarith
  let k : ℤ := round t
  let u : ℝ := t - k
  have hu_abs : |u| = torusDist t := by simp [torusDist_def, u, k]
  have hu_le : |u| ≤ 1 / 2 := by rw [hu_abs]; exact torusDist_le_half t
  have hsin_eq : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * u)| := by
    have ht_eq : Real.pi * t = Real.pi * u + k * Real.pi := by simp only [u]; ring
    rw [ht_eq, Real.sin_add_int_mul_pi, abs_mul, show |(-1 : ℝ) ^ k| = 1 by
      rw [abs_zpow, abs_neg, abs_one, one_zpow], one_mul]
  rw [hsin_eq, ← hu_abs]
  have hsin_abs : 2 / Real.pi * |Real.pi * u| ≤ |Real.sin (Real.pi * u)| := by
    rcases le_total 0 u with hu0 | hu0
    · have h0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
      have hpi2 : Real.pi * u ≤ Real.pi / 2 := by
        rw [abs_of_nonneg hu0] at hu_le; nlinarith [Real.pi_pos]
      have hmul := Real.mul_le_sin h0 hpi2
      rw [abs_of_nonneg h0,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
      exact hmul
    · have h0 : 0 ≤ -(Real.pi * u) := by nlinarith [Real.pi_pos]
      have hpi2 : -(Real.pi * u) ≤ Real.pi / 2 := by
        rw [abs_of_nonpos hu0] at hu_le; nlinarith [Real.pi_pos]
      have hmul := Real.mul_le_sin h0 hpi2
      rw [← abs_neg (Real.pi * u), ← abs_neg (Real.sin (Real.pi * u)), ← Real.sin_neg,
        abs_of_nonneg h0,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
      exact hmul
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin_abs
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
  rwa [hsimp] at hsin_abs

/-- Integral torus-distance upper bound on `fourierEnergy`:
`fourierEnergy v μ ≤ ∫ z : ℂ, exp (-∑ i, xiNormSq μ (v i * star z) / 2 - π * ‖z‖²)`. -/
theorem fourierEnergy_le_integral_xiNormSq {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] :
    fourierEnergy v μ ≤
      ∫ z : ℂ, Real.exp (-(∑ i, xiNormSq μ (v i * star z)) / 2 - Real.pi * ‖z‖ ^ 2) := by
  have hE_fubini : fourierEnergy v μ =
      ∫ z : ℂ, Real.exp (-Real.pi * ‖z‖ ^ 2) *
        ∏ i : Fin n, ∫ x : ℂ,
          (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
          ∂(symmBernoulliLaw μ) := by
    rw [fourierEnergy_eq_integral_fubini_re v μ]
    simp_rw [integral_pi_charSymmBernoulli_re_eq_prod]
  have hfactor_bound : ∀ i : Fin n, ∀ z : ℂ,
      0 ≤ ∫ x : ℂ, (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
        ∂(symmBernoulliLaw μ) ∧
      ∫ x : ℂ, (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
        ∂(symmBernoulliLaw μ) ≤ Real.exp (-xiNormSq μ (v i * star z) / 2) := by
    intro i z
    have hsym : ∫ x : ℂ, (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
        ∂(symmBernoulliLaw μ) =
        1 / 2 + 1 / 2 * ∫ p : ℂ × ℂ,
          Real.cos (2 * Real.pi * (v i * star z * (p.1 - p.2)).re) ∂(μ.prod μ) := by
      rw [integral_symmBernoulliLaw μ (by fun_prop) ⟨1, fun x ↦ by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_exp_two_pi_I_re]⟩]
      simp only [mul_zero, zero_mul, Complex.zero_re, Complex.ofReal_zero, Complex.exp_zero,
        Complex.one_re, smul_eq_mul, mul_one]
      have hint_eq :
          ∫ p : ℂ × ℂ,
            (Complex.exp (2 * Real.pi * Complex.I * (((v i * (p.1 - p.2)) * star z).re : ℂ))).re
            ∂(μ.prod μ) =
          ∫ p : ℂ × ℂ, Real.cos (2 * Real.pi * (v i * star z * (p.1 - p.2)).re) ∂(μ.prod μ) := by
        refine integral_congr_ae (Eventually.of_forall fun (p : ℂ × ℂ) ↦ ?_)
        dsimp only
        have hre : ((v i * (p.1 - p.2)) * star z).re = (v i * star z * (p.1 - p.2)).re := by
          ring_nf
        rw [hre, show (2 : ℂ) * Real.pi * Complex.I * ((v i * star z * (p.1 - p.2)).re : ℂ) =
          ((2 * Real.pi * (v i * star z * (p.1 - p.2)).re : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      rw [hint_eq]
    rw [hsym]
    have hcos_ge : -1 ≤ ∫ p : ℂ × ℂ, Real.cos (2 * Real.pi * (v i * star z * (p.1 - p.2)).re)
        ∂(μ.prod μ) := by
      calc (-1 : ℝ) = ∫ _p : ℂ × ℂ, (-1 : ℝ) ∂(μ.prod μ) := by simp
        _ ≤ _ := by
          refine integral_mono (integrable_const _) (Integrable.of_bound (by fun_prop) 1
            (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
            fun p ↦ Real.neg_one_le_cos _
    constructor
    · linarith
    · have hcos_le : ∫ p : ℂ × ℂ, Real.cos (2 * Real.pi * (v i * star z * (p.1 - p.2)).re)
          ∂(μ.prod μ) ≤ 1 - 8 * xiNormSq μ (v i * star z) := by
        rw [xiNormSq_def]
        have hint_torus : Integrable (fun p : ℂ × ℂ ↦
            torusDist ((v i * star z) * (p.1 - p.2)).re ^ 2) (μ.prod μ) := by
          refine Integrable.of_bound (by
            have : Continuous (torusDist : ℝ → ℝ) := continuous_torusDist
            exact Continuous.aestronglyMeasurable (by fun_prop)) (1 / 4)
            (Eventually.of_forall fun p ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have := pow_le_pow_left₀ (torusDist_nonneg _)
                (torusDist_le_half ((v i * star z) * (p.1 - p.2)).re) 2
              linarith)
        have hint_rhs : Integrable (fun p : ℂ × ℂ ↦
            1 - 8 * torusDist ((v i * star z) * (p.1 - p.2)).re ^ 2) (μ.prod μ) :=
          (integrable_const _).sub (hint_torus.const_mul 8)
        have hint_lhs : Integrable (fun p : ℂ × ℂ ↦
            Real.cos (2 * Real.pi * ((v i * star z) * (p.1 - p.2)).re)) (μ.prod μ) :=
          Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        have hm := integral_mono hint_lhs hint_rhs fun p ↦
          real_cos_two_pi_le_one_sub ((v i * star z) * (p.1 - p.2)).re
        rw [integral_sub (integrable_const _) (hint_torus.const_mul 8), integral_const,
          integral_const_mul, probReal_univ, smul_eq_mul, mul_one] at hm
        exact hm
      have hexp : 1 - 4 * xiNormSq μ (v i * star z) ≤
          Real.exp (-xiNormSq μ (v i * star z) / 2) := by
        have h1 : (-xiNormSq μ (v i * star z) / 2) + 1 ≤
            Real.exp (-xiNormSq μ (v i * star z) / 2) :=
          Real.add_one_le_exp _
        have hnn : 0 ≤ xiNormSq μ (v i * star z) := xiNormSq_nonneg μ _
        linarith
      linarith
  rw [hE_fubini]
  have hint_lhs : Integrable (fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2) *
      ∏ i : Fin n, ∫ x : ℂ,
        (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
        ∂(symmBernoulliLaw μ)) := by
    have hmeas_fac : ∀ i : Fin n, Measurable fun z : ℂ ↦ ∫ x : ℂ,
        (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
        ∂(symmBernoulliLaw μ) := fun i ↦ by
      refine StronglyMeasurable.measurable ?_
      exact StronglyMeasurable.integral_prod_left (Continuous.stronglyMeasurable (by fun_prop))
    refine integrable_exp_neg_pi_complex.mono'
      ((by fun_prop : Measurable fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2)).mul
        (Finset.measurable_prod _ fun i _ ↦ hmeas_fac i) |>.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hfactor_bound i z).1)]
    refine Finset.prod_le_one₀ (fun i _ ↦ (hfactor_bound i z).1) fun i _ ↦ ?_
    exact (hfactor_bound i z).2.trans (Real.exp_le_one_iff.mpr (by
      linarith [xiNormSq_nonneg μ (v i * star z)]))
  have hint_rhs : Integrable (fun z : ℂ ↦
      Real.exp (-(∑ i, xiNormSq μ (v i * star z)) / 2 - Real.pi * ‖z‖ ^ 2)) := by
    have hmeas_xi : ∀ i : Fin n, Measurable fun z : ℂ ↦ xiNormSq μ (v i * star z) := fun i ↦ by
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_left (Continuous.stronglyMeasurable ?_)
      have : Continuous (torusDist : ℝ → ℝ) := continuous_torusDist
      fun_prop
    have hmeas_sum : Measurable fun z : ℂ ↦
        -(∑ i : Fin n, xiNormSq μ (v i * star z)) / 2 - Real.pi * ‖z‖ ^ 2 := by
      have h1 : Measurable fun z : ℂ ↦ ∑ i : Fin n, xiNormSq μ (v i * star z) :=
        Finset.measurable_sum _ fun i _ ↦ hmeas_xi i
      exact ((h1.neg.div_const 2).sub (by fun_prop))
    refine integrable_exp_neg_pi_complex.mono'
      ((Real.continuous_exp.measurable.comp hmeas_sum).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by
      have hsum_nn : 0 ≤ ∑ i : Fin n, xiNormSq μ (v i * star z) :=
        Finset.sum_nonneg fun i _ ↦ xiNormSq_nonneg μ _
      linarith)
  refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
  have hprod_exp : ∏ i : Fin n, ∫ x : ℂ,
      (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
      ∂(symmBernoulliLaw μ) ≤
      Real.exp (-(∑ i, xiNormSq μ (v i * star z)) / 2) := by
    calc ∏ i : Fin n, ∫ x : ℂ,
          (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
          ∂(symmBernoulliLaw μ)
        ≤ ∏ i : Fin n, Real.exp (-xiNormSq μ (v i * star z) / 2) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hfactor_bound i z).1) fun i _ ↦ (hfactor_bound i z).2
      _ = Real.exp (∑ i : Fin n, -xiNormSq μ (v i * star z) / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ i, xiNormSq μ (v i * star z)) / 2) := by
          congr 1; simp [← Finset.sum_div, Finset.sum_neg_distrib]
  calc Real.exp (-Real.pi * ‖z‖ ^ 2) *
        ∏ i : Fin n, ∫ x : ℂ,
          (Complex.exp (2 * Real.pi * Complex.I * (((v i * x) * star z).re : ℂ))).re
          ∂(symmBernoulliLaw μ)
      ≤ Real.exp (-Real.pi * ‖z‖ ^ 2) * Real.exp (-(∑ i, xiNormSq μ (v i * star z)) / 2) :=
        mul_le_mul_of_nonneg_left hprod_exp (Real.exp_pos _).le
    _ = Real.exp (-(∑ i, xiNormSq μ (v i * star z)) / 2 - Real.pi * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Tight doubling inequality for Fourier energy:
`fourierEnergy v μ * fourierEnergy w μ ≤ fourierEnergy (Fin.append v w) μ`. -/
theorem fourierEnergy_mul_le_append {m n : ℕ} (v : Fin m → ℂ) (w : Fin n → ℂ)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    fourierEnergy v μ * fourierEnergy w μ ≤ fourierEnergy (Fin.append v w) μ := by
  let Qm := Measure.pi fun _ : Fin m ↦ symmBernoulliLaw μ
  let Qn := Measure.pi fun _ : Fin n ↦ symmBernoulliLaw μ
  have : IsProbabilityMeasure Qm := inferInstance
  have : IsProbabilityMeasure Qn := inferInstance
  let negVec : (Fin n → ℂ) → (Fin n → ℂ) := fun y i ↦ -y i
  have hnegVec_meas : Measurable negVec :=
    measurable_pi_iff.mpr fun i ↦ measurable_neg.comp (measurable_pi_apply i)
  have hQneg : Qn.map negVec = Qn := by
    have hmap : Qn.map negVec =
        Measure.pi fun _ : Fin n ↦ (symmBernoulliLaw μ).map Neg.neg := by
      refine (Measure.pi_eq fun t ht ↦ ?_).symm
      rw [Measure.map_apply hnegVec_meas (MeasurableSet.univ_pi ht)]
      have hpre : negVec ⁻¹' Set.univ.pi t = Set.univ.pi fun i ↦ Neg.neg ⁻¹' t i := by
        ext y; simp [negVec]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply measurable_neg (ht i)]
    rw [hmap]
    exact congrArg Measure.pi (funext fun _ ↦ map_neg_symmBernoulliLaw μ)
  let f : (Fin m → ℂ) → ℝ := fun x ↦ Real.exp (-Real.pi * ‖∑ i, v i * x i‖ ^ 2)
  let g : (Fin n → ℂ) → ℝ := fun y ↦ Real.exp (-Real.pi * ‖∑ j, w j * y j‖ ^ 2)
  have hprod : fourierEnergy v μ * fourierEnergy w μ =
      ∫ p : (Fin m → ℂ) × (Fin n → ℂ),
        Real.exp (-Real.pi * (‖∑ i, v i * p.1 i‖ ^ 2 + ‖∑ j, w j * p.2 j‖ ^ 2))
        ∂(Qm.prod Qn) := by
    rw [fourierEnergy_def, fourierEnergy_def,
      ← integral_prod_mul (μ := Qm) (ν := Qn) f g]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [f, g, ← Real.exp_add]
    congr 1; ring
  have hparallelogram : ∀ (a b : ℂ),
      (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) / 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro a b
    have := parallelogram_law_with_norm ℝ a b
    linarith
  have hconv : ∀ (a b : ℂ),
      Real.exp (-Real.pi * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ≤
        (1 / 2) * Real.exp (-Real.pi * ‖a + b‖ ^ 2) +
          (1 / 2) * Real.exp (-Real.pi * ‖a - b‖ ^ 2) := by
    intro a b
    rw [← hparallelogram a b,
      show -Real.pi * ((‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) / 2) =
        (1 / 2 : ℝ) * (-Real.pi * ‖a + b‖ ^ 2) + (1 / 2 : ℝ) * (-Real.pi * ‖a - b‖ ^ 2) by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) (by norm_num)
  let Φplus : (Fin m → ℂ) × (Fin n → ℂ) → ℝ := fun p ↦
    Real.exp (-Real.pi * ‖∑ i, v i * p.1 i + ∑ j, w j * p.2 j‖ ^ 2)
  let Φminus : (Fin m → ℂ) × (Fin n → ℂ) → ℝ := fun p ↦
    Real.exp (-Real.pi * ‖∑ i, v i * p.1 i - ∑ j, w j * p.2 j‖ ^ 2)
  have hΦplus_int : Integrable Φplus (Qm.prod Qn) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [Real.pi_pos, sq_nonneg ‖∑ i, v i * p.1 i + ∑ j, w j * p.2 j‖]))
  have hΦminus_int : Integrable Φminus (Qm.prod Qn) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [Real.pi_pos, sq_nonneg ‖∑ i, v i * p.1 i - ∑ j, w j * p.2 j‖]))
  have hprod_int : Integrable (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦
      Real.exp (-Real.pi * (‖∑ i, v i * p.1 i‖ ^ 2 + ‖∑ j, w j * p.2 j‖ ^ 2))) (Qm.prod Qn) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [Real.pi_pos, sq_nonneg ‖∑ i, v i * p.1 i‖, sq_nonneg ‖∑ j, w j * p.2 j‖]))
  have hle_avg : fourierEnergy v μ * fourierEnergy w μ ≤
      (1 / 2) * (∫ p, Φplus p ∂(Qm.prod Qn)) + (1 / 2) * (∫ p, Φminus p ∂(Qm.prod Qn)) := by
    rw [hprod]
    calc ∫ p, Real.exp (-Real.pi * (‖∑ i, v i * p.1 i‖ ^ 2 + ‖∑ j, w j * p.2 j‖ ^ 2)) ∂(Qm.prod Qn)
        ≤ ∫ p, ((1 / 2) * Φplus p + (1 / 2) * Φminus p) ∂(Qm.prod Qn) :=
          integral_mono hprod_int ((hΦplus_int.const_mul _).add (hΦminus_int.const_mul _))
            fun p ↦ hconv _ _
      _ = (1 / 2) * (∫ p, Φplus p ∂(Qm.prod Qn)) + (1 / 2) * (∫ p, Φminus p ∂(Qm.prod Qn)) := by
          rw [integral_add (hΦplus_int.const_mul _) (hΦminus_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have heq_sym : ∫ p, Φminus p ∂(Qm.prod Qn) = ∫ p, Φplus p ∂(Qm.prod Qn) := by
    have hswap_map : (Qm.prod Qn).map (Prod.map id negVec) = Qm.prod Qn := by
      rw [← Measure.map_prod_map Qm Qn measurable_id hnegVec_meas, Measure.map_id, hQneg]
    have him := integral_map (μ := Qm.prod Qn) (φ := Prod.map id negVec) (f := Φplus)
      (measurable_id.prodMap hnegVec_meas).aemeasurable (by rw [hswap_map]; exact hΦplus_int.1)
    rw [hswap_map] at him
    rw [him]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have hneg_sum : ∑ j : Fin n, w j * (-p.2 j) = -(∑ j : Fin n, w j * p.2 j) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    simp only [Φplus, Φminus, sub_eq_add_neg]
    congr 3
    simp [negVec, mul_neg, Finset.sum_neg_distrib]
  have happend_eq : ∫ p, Φplus p ∂(Qm.prod Qn) = fourierEnergy (Fin.append v w) μ := by
    let Q := Measure.pi fun _ : Fin (m + n) ↦ symmBernoulliLaw μ
    let eInv : (Fin m → ℂ) × (Fin n → ℂ) → (Fin (m + n) → ℂ) := fun p ↦ Fin.append p.1 p.2
    let eTo : (Fin (m + n) → ℂ) → (Fin m → ℂ) × (Fin n → ℂ) :=
      fun z ↦ (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd m j))
    have heInv_meas : Measurable eInv := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hfn : (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ eInv p (Fin.castAdd n i)) =
            fun p ↦ p.1 i := by
          ext p; simp [eInv, Fin.append]
        rw [hfn]; exact (measurable_pi_apply i).comp measurable_fst
      · have hfn : (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ eInv p (Fin.natAdd m j)) =
            fun p ↦ p.2 j := by
          ext p; simp [eInv, Fin.append]
        rw [hfn]; exact (measurable_pi_apply j).comp measurable_snd
    let e : (Fin (m + n) → ℂ) ≃ᵐ (Fin m → ℂ) × (Fin n → ℂ) :=
      { toFun := eTo
        invFun := eInv
        left_inv := fun z ↦ by
          ext k
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [eTo, eInv, Fin.append]
        right_inv := fun p ↦ by
          ext i <;> simp [eTo, eInv, Fin.append]
        measurable_toFun := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
        measurable_invFun := heInv_meas }
    have he_symm_map : (Qm.prod Qn).map e.symm = Q := by
      refine (Measure.pi_eq fun t ht ↦ ?_).symm
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht)]
      let t₁ : Fin m → Set ℂ := fun i ↦ t (Fin.castAdd n i)
      let t₂ : Fin n → Set ℂ := fun j ↦ t (Fin.natAdd m j)
      have hpre : e.symm ⁻¹' Set.univ.pi t = (Set.univ.pi t₁) ×ˢ (Set.univ.pi t₂) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e, eInv, t₁, t₂]
        constructor
        · intro hp
          exact ⟨fun i ↦ by simpa [Fin.append] using hp (Fin.castAdd n i),
            fun j ↦ by simpa [Fin.append] using hp (Fin.natAdd m j)⟩
        · rintro ⟨hp₁, hp₂⟩ k
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simpa [Fin.append] using hp₁ i
          · simpa [Fin.append] using hp₂ j
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
      exact (Fin.prod_univ_add (fun k : Fin (m + n) ↦ symmBernoulliLaw μ (t k))).symm
    have hsum_append : ∀ p : (Fin m → ℂ) × (Fin n → ℂ),
        ∑ k : Fin (m + n), Fin.append v w k * e.symm p k =
          ∑ i : Fin m, v i * p.1 i + ∑ j : Fin n, w j * p.2 j := by
      intro p
      change ∑ k : Fin (m + n), Fin.append v w k * Fin.append p.1 p.2 k =
        ∑ i : Fin m, v i * p.1 i + ∑ j : Fin n, w j * p.2 j
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append]
    rw [fourierEnergy_def]
    conv_rhs =>
      change ∫ z : Fin (m + n) → ℂ, Real.exp (-Real.pi * ‖∑ k, Fin.append v w k * z k‖ ^ 2) ∂Q
    have hcont : Continuous (fun z : Fin (m + n) → ℂ ↦
        Real.exp (-Real.pi * ‖∑ k, Fin.append v w k * z k‖ ^ 2)) := by
      fun_prop
    rw [← he_symm_map, integral_map e.symm.measurable.aemeasurable
      (hcont.aestronglyMeasurable)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [Φplus, hsum_append p]
  linarith

/-- Doubling inequality for `fourierEnergy` with factor `2`:
`fourierEnergy v μ * fourierEnergy w μ ≤ 2 * fourierEnergy (Fin.append v w) μ`. -/
theorem fourierEnergy_mul_le_two_mul_append {m n : ℕ} (v : Fin m → ℂ) (w : Fin n → ℂ)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    fourierEnergy v μ * fourierEnergy w μ ≤ 2 * fourierEnergy (Fin.append v w) μ :=
  (fourierEnergy_mul_le_append v w μ).trans (by linarith [fourierEnergy_nonneg (Fin.append v w) μ])

end FourierEnergy

end Papers.arxiv_1908_11255

