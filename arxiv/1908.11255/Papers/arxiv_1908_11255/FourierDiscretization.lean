module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.Diophantine

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Fourier Sublevel Extraction and Grid Discretization (Section 5, Steps 1–3)

Implements Steps 1–3 of the proof of Theorem 1.3 in Vishesh
Jain, *Quantitative invertibility of random matrices: a combinatorial perspective*
(`arXiv:1908.11255v3`):
1. Extraction of a large sublevel set `S_{m₀}` of the Fourier energy integrand.
2. Localization to a small complex ball and single-copy elimination of `xiNormSq` using
   `Cξ`-goodness and a measure-scaling complex transformation.
3. Grid discretization at scale `1 / p` via pigeonhole over translates in `[0, 1 / p)^2` and
   single differencing around a reference lattice point.

## Main declarations

* `latticeLevelSet`, `mem_latticeLevelSet`:
  the Gaussian-integer level set `\mathbf{V}_ρ`.
* `exists_gridDiff_of_mem_latticeLevelSet`: combined Steps 1–3 yielding
  `m₀ ∈ [1, M]` and a large bounded grid-difference set `P ⊆ (ℤ × ℤ)` with small torus energy
  on `v`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Section 5
(Steps 1–3 of Theorem 1.3).

## Formalization notes

Steps 2–3 use single differencing rather than double differencing, preserving the exact theorem
statement while strengthening the resulting torus-energy bound from `32 * Cξ * m₀` to
`8 * Cξ * m₀`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology BigOperators

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Gaussian integer level set -/

section LatticeLevelSet

/-- The Gaussian-integer level set `V_ρ = {v ∈ (ℤ + iℤ)^n | lawLevyConc v μ 1 ≥ ρ}`
of Gaussian-integer vectors with unit-ball Lévy concentration at least `ρ`. -/
def latticeLevelSet (n : ℕ) (μ : Measure ℂ) (ρ : ℝ) : Set (Fin n → ℤ × ℤ) :=
  {v : Fin n → ℤ × ℤ | ρ ≤ lawLevyConc (gaussianIntVecToComplex v) μ 1}

/-- Definitional expansion of `latticeLevelSet`. -/
theorem latticeLevelSet_def (n : ℕ) (μ : Measure ℂ) (ρ : ℝ) :
    latticeLevelSet n μ ρ =
      {v : Fin n → ℤ × ℤ | ρ ≤ lawLevyConc (gaussianIntVecToComplex v) μ 1} := by
  rfl

@[simp, grind =]
theorem mem_latticeLevelSet {n : ℕ} {μ : Measure ℂ} {ρ : ℝ} {v : Fin n → ℤ × ℤ} :
    v ∈ latticeLevelSet n μ ρ ↔ ρ ≤ lawLevyConc (gaussianIntVecToComplex v) μ 1 := by
  exact Iff.rfl

end LatticeLevelSet

/-! ### 2. Step 1: Extracting a large sublevel set -/

section Step1

private lemma integral_exp_neg_mul_norm_sq_complex' {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) = Real.pi / b := by
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  have hint := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  rw [Complex.finrank_real_complex] at hint
  simp only [Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℂ) ≠ 0), Complex.cpow_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    norm_zero, Complex.ofReal_zero, zero_div, Complex.exp_zero, mul_one] at hint
  have hint_c : Integrable (fun z : ℂ ↦ Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)) := by
    simpa only [zero_mul, add_zero] using
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  have hre : (∫ z : ℂ, Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re =
      ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) := by
    have hcomm := (Complex.reCLM.integral_comp_comm hint_c).symm
    change (∫ z : ℂ, Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re =
      ∫ z : ℂ, (Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re at hcomm
    rw [hcomm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [← hre, hint]
  rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

private lemma integrable_exp_neg_mul_norm_sq_complex' {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ ↦ Real.exp (-b * ‖z‖ ^ 2)) := by
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  convert hint.norm using 1
  ext z
  rw [zero_mul, add_zero, show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_ofReal]

private lemma measurable_xiNormSq_mul_star {μ : Measure ℂ} [IsProbabilityMeasure μ] (w : ℂ) :
    Measurable fun ξ : ℂ ↦ xiNormSq μ (w * star ξ) := by
  simp_rw [xiNormSq_def]
  refine StronglyMeasurable.measurable ?_
  refine StronglyMeasurable.integral_prod_left (Continuous.stronglyMeasurable ?_)
  have : Continuous torusDist := continuous_torusDist
  fun_prop

private lemma step1_exists_sublevel {μ : Measure ℂ} [IsProbabilityMeasure μ] {n : ℕ}
    (v : Fin n → ℂ) {ρ : ℝ} (hρ_conc : ρ ≤ lawLevyConc v μ 1)
    {M : ℕ} (hM : 1 ≤ M)
    (hρ_exp : 4 * Real.exp (Real.pi + 1 / 2) * Real.exp (-(M : ℝ) / 2) ≤ ρ) :
    ∃ m₀ ∈ Finset.Icc 1 M,
      (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * Real.exp ((m₀ : ℝ) / 4) ≤
        (volume {ξ : ℂ | ∑ i : Fin n, xiNormSq μ (v i * star ξ) + ‖ξ‖ ^ 2 ≤ (m₀ : ℝ)}).toReal := by
  let E : ℂ → ℝ := fun ξ ↦ ∑ i : Fin n, xiNormSq μ (v i * star ξ) + ‖ξ‖ ^ 2
  have hE_meas : Measurable E :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_xiNormSq_mul_star (v i)).add
      (continuous_norm.pow 2).measurable
  have hE_nonneg : ∀ ξ, 0 ≤ E ξ := fun ξ ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ xiNormSq_nonneg μ _) (sq_nonneg _)
  let S : ℕ → Set ℂ := fun m ↦ {ξ : ℂ | E ξ ≤ (m : ℝ)}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦ measurableSet_le hE_meas measurable_const
  have hS_sub : ∀ m, S m ⊆ Metric.closedBall (0 : ℂ) (Real.sqrt (m : ℝ)) := by
    intro m ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖ξ‖ ^ 2 ≤ (m : ℝ) := by
      have : 0 ≤ ∑ i : Fin n, xiNormSq μ (v i * star ξ) :=
        Finset.sum_nonneg fun _ _ ↦ xiNormSq_nonneg μ _
      have hle : ∑ i : Fin n, xiNormSq μ (v i * star ξ) + ‖ξ‖ ^ 2 ≤ (m : ℝ) := hξ
      linarith
    exact Real.le_sqrt_of_sq_le hnorm_sq
  have hS_fin : ∀ m, volume (S m) ≠ ⊤ := fun m ↦
    lt_top_iff_ne_top.mp
      ((measure_mono (hS_sub m)).trans_lt (isCompact_closedBall _ _).measure_lt_top)
  let F : ℂ → ℝ := fun ξ ↦
    Real.exp (-(∑ i : Fin n, xiNormSq μ (v i * star ξ)) / 2 - Real.pi * ‖ξ‖ ^ 2)
  have hF_le : ∀ ξ, F ξ ≤ Real.exp (-E ξ / 2) * Real.exp (-(Real.pi - 1 / 2) * ‖ξ‖ ^ 2) := by
    intro ξ
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    dsimp only [E]
    linarith
  have hF_meas : Measurable F := by
    have hm : Measurable fun ξ ↦
        -(∑ i : Fin n, xiNormSq μ (v i * star ξ)) / 2 - Real.pi * ‖ξ‖ ^ 2 :=
      ((Finset.measurable_sum _ fun i _ ↦ measurable_xiNormSq_mul_star (v i)).neg.div_const 2).sub
        (continuous_const.mul (continuous_norm.pow 2)).measurable
    exact Real.continuous_exp.measurable.comp hm
  have hb_pos : 0 < Real.pi - 1 / 2 := by linarith [Real.pi_gt_three]
  have hF_int : Integrable F := by
    refine (integrable_exp_neg_mul_norm_sq_complex' hb_pos).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (hF_le ξ).trans ?_
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    exact Real.exp_le_one_iff.mpr (by linarith [hE_nonneg ξ])
  have hconc_int : ρ ≤ Real.exp Real.pi * ∫ ξ : ℂ, F ξ := by
    have h1 := lawLevyConc_le_exp_mul_fourierEnergy v μ 1
    have h2 := fourierEnergy_le_integral_xiNormSq v μ
    rw [one_pow, mul_one] at h1
    exact hρ_conc.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
  let A : ℕ → Set ℂ := fun m ↦ if m ≤ 1 then S 1 else S m \ S (m - 1)
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦ by
    dsimp only [A]
    split_ifs
    · exact hS_meas 1
    · exact (hS_meas m).diff (hS_meas (m - 1))
  let S_inf : Set ℂ := {ξ : ℂ | (M : ℝ) < E ξ}
  have hS_inf_meas : MeasurableSet S_inf := measurableSet_lt measurable_const hE_meas
  have hcov : (Set.univ : Set ℂ) = (⋃ m ∈ Finset.Icc 1 M, A m) ∪ S_inf := by
    ext ξ
    simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, S_inf,
      Set.mem_ofPred_eq, true_iff]
    by_cases hM_lt : (M : ℝ) < E ξ
    · exact Or.inr hM_lt
    · push Not at hM_lt
      left
      let m := max 1 (Nat.ceil (E ξ))
      have hm_ge1 : 1 ≤ m := le_max_left _ _
      have hm_leM : m ≤ M := max_le hM (Nat.ceil_le.mpr hM_lt)
      refine ⟨m, ⟨hm_ge1, hm_leM⟩, ?_⟩
      dsimp only [A]
      split_ifs with hm1
      · have hm_eq1 : m = 1 := by omega
        have hceil_le1 : Nat.ceil (E ξ) ≤ 1 := by omega
        exact (Nat.ceil_le.mp hceil_le1 : E ξ ≤ ((1 : ℕ) : ℝ))
      · have hm_eq : m = Nat.ceil (E ξ) := by omega
        have hle : E ξ ≤ (m : ℝ) := by rw [hm_eq]; exact Nat.le_ceil _
        have hlt_prev : ((m - 1 : ℕ) : ℝ) < E ξ := by
          rw [hm_eq]
          have hpos_ceil : 0 < Nat.ceil (E ξ) := by omega
          exact (Nat.lt_ceil.mp (Nat.sub_lt hpos_ceil one_pos))
        exact ⟨hle, fun hmem ↦ hlt_prev.not_ge hmem⟩
  have hdisj_lt : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i < j → Disjoint (A i) (A j) := by
    intro i j hi1 hj1 hlt
    refine Set.disjoint_left.mpr fun ξ hξi hξj ↦ ?_
    have hj_gt1 : 1 < j := lt_of_le_of_lt hi1 hlt
    have hξ_le_i : E ξ ≤ (i : ℝ) := by
      dsimp only [A] at hξi
      split_ifs at hξi with hi1'
      · have : i = 1 := by omega
        subst this; exact hξi
      · exact hξi.1
    have hξ_gt_jm1 : ((j - 1 : ℕ) : ℝ) < E ξ := by
      dsimp only [A] at hξj
      split_ifs at hξj with hj1'
      · omega
      · by_contra hle
        push Not at hle
        exact hξj.2 hle
    have hij1 : (i : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ j - 1)
    linarith
  have hdisj_A : Set.PairwiseDisjoint (↑(Finset.Icc 1 M) : Set ℕ) A := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisj_lt i j hi.1 hj.1 hlt
    · exact (hdisj_lt j i hj.1 hi.1 hgt).symm
  have hdisj_inf : Disjoint (⋃ m ∈ Finset.Icc 1 M, A m) S_inf := by
    refine Set.disjoint_left.mpr fun ξ hξU hξinf ↦ ?_
    rcases Set.mem_iUnion₂.mp hξU with ⟨m, hm, hξm⟩
    rw [Finset.mem_Icc] at hm
    have hξ_le_m : E ξ ≤ (m : ℝ) := by
      dsimp only [A] at hξm
      split_ifs at hξm with hm1
      · have : m = 1 := by omega
        subst this; exact hξm
      · exact hξm.1
    have hm_le_M : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm.2
    have hlt_inf : (M : ℝ) < E ξ := hξinf
    linarith
  have hsplit : ∫ ξ : ℂ, F ξ =
      (∑ m ∈ Finset.Icc 1 M, ∫ ξ in A m, F ξ) + ∫ ξ in S_inf, F ξ := by
    rw [← setIntegral_univ, hcov,
      setIntegral_union hdisj_inf hS_inf_meas hF_int.integrableOn hF_int.integrableOn,
      integral_biUnion_finset (Finset.Icc 1 M) (fun m _ ↦ hA_meas m) hdisj_A
        (fun m _ ↦ hF_int.integrableOn)]
  have hterm_Am : ∀ m ∈ Finset.Icc 1 M,
      ∫ ξ in A m, F ξ ≤ Real.exp (1 / 2) * (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hpt : ∀ ξ ∈ A m, F ξ ≤ Real.exp (1 / 2) * Real.exp (-(m : ℝ) / 2) := by
      intro ξ hξ
      have hF1 : F ξ ≤ Real.exp (-E ξ / 2) := by
        refine (hF_le ξ).trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖])
      have hE_ge : (m : ℝ) - 1 ≤ E ξ := by
        dsimp only [A] at hξ
        split_ifs at hξ with hm1
        · have : m = 1 := by omega
          subst this; push_cast; linarith [hE_nonneg ξ]
        · have hnot : ¬ (E ξ ≤ ((m - 1 : ℕ) : ℝ)) := hξ.2
          have hgt : ((m - 1 : ℕ) : ℝ) < E ξ := lt_of_not_ge hnot
          have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm.1, Nat.cast_one]
          linarith
      calc F ξ ≤ Real.exp (-E ξ / 2) := hF1
        _ ≤ Real.exp (-((m : ℝ) - 1) / 2) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1 / 2) * Real.exp (-(m : ℝ) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
    have hAm_le_Sm : volume (A m) ≤ volume (S m) := by
      refine measure_mono ?_
      dsimp only [A]
      split_ifs with hm1
      · have : m = 1 := by omega
        subst this; exact Subset.rfl
      · exact Set.sdiff_subset
    have hAm_fin : volume (A m) ≠ ⊤ :=
      lt_top_iff_ne_top.mp (hAm_le_Sm.trans_lt (lt_top_iff_ne_top.mpr (hS_fin m)))
    calc ∫ ξ in A m, F ξ
        ≤ ∫ _ξ in A m, (Real.exp (1 / 2) * Real.exp (-(m : ℝ) / 2)) :=
          setIntegral_mono_on hF_int.integrableOn (integrableOn_const (hs := hAm_fin))
            (hA_meas m) hpt
      _ = (volume (A m)).toReal * (Real.exp (1 / 2) * Real.exp (-(m : ℝ) / 2)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (volume (S m)).toReal * (Real.exp (1 / 2) * Real.exp (-(m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (hS_fin m) hAm_le_Sm) (by positivity)
      _ = Real.exp (1 / 2) * (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2) := by ring
  have hterm_inf : ∫ ξ in S_inf, F ξ ≤ 2 * Real.exp (-(M : ℝ) / 2) := by
    have hpt : ∀ ξ ∈ S_inf,
        F ξ ≤ Real.exp (-(M : ℝ) / 2) * Real.exp (-(Real.pi - 1 / 2) * ‖ξ‖ ^ 2) := by
      intro ξ hξ
      have hξ_lt : (M : ℝ) < E ξ := hξ
      refine (hF_le ξ).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact Real.exp_le_exp.mpr (by linarith)
    calc ∫ ξ in S_inf, F ξ
        ≤ ∫ ξ in S_inf, Real.exp (-(M : ℝ) / 2) * Real.exp (-(Real.pi - 1 / 2) * ‖ξ‖ ^ 2) :=
          setIntegral_mono_on hF_int.integrableOn
            ((integrable_exp_neg_mul_norm_sq_complex' hb_pos).const_mul _).integrableOn
            hS_inf_meas hpt
      _ ≤ ∫ ξ : ℂ, Real.exp (-(M : ℝ) / 2) * Real.exp (-(Real.pi - 1 / 2) * ‖ξ‖ ^ 2) :=
          setIntegral_le_integral
            ((integrable_exp_neg_mul_norm_sq_complex' hb_pos).const_mul _)
            (ae_of_all _ fun _ ↦ by positivity)
      _ = Real.exp (-(M : ℝ) / 2) * (Real.pi / (Real.pi - 1 / 2)) := by
          rw [integral_const_mul, integral_exp_neg_mul_norm_sq_complex' hb_pos]
      _ ≤ Real.exp (-(M : ℝ) / 2) * 2 := by
          gcongr
          rw [div_le_iff₀ hb_pos]
          linarith [Real.pi_gt_three]
      _ = 2 * Real.exp (-(M : ℝ) / 2) := mul_comm _ _
  have hsum_ge :
      ρ / 2 ≤ Real.exp (Real.pi + 1 / 2) *
        ∑ m ∈ Finset.Icc 1 M, (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2) := by
    have h_split_le : ∫ ξ : ℂ, F ξ ≤
        Real.exp (1 / 2) * ∑ m ∈ Finset.Icc 1 M, (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2) +
          2 * Real.exp (-(M : ℝ) / 2) := by
      rw [hsplit]
      refine add_le_add ?_ hterm_inf
      calc ∑ m ∈ Finset.Icc 1 M, ∫ ξ in A m, F ξ
          ≤ ∑ m ∈ Finset.Icc 1 M,
              Real.exp (1 / 2) * (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2) :=
            Finset.sum_le_sum hterm_Am
        _ = Real.exp (1 / 2) *
              ∑ m ∈ Finset.Icc 1 M, (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hmul_pi := mul_le_mul_of_nonneg_left h_split_le (Real.exp_pos Real.pi).le
    rw [mul_add, ← mul_assoc, ← Real.exp_add] at hmul_pi
    have hinf_le : Real.exp Real.pi * (2 * Real.exp (-(M : ℝ) / 2)) ≤ ρ / 2 := by
      have hexp1 : Real.exp Real.pi ≤ Real.exp (Real.pi + 1 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      calc Real.exp Real.pi * (2 * Real.exp (-(M : ℝ) / 2))
          ≤ Real.exp (Real.pi + 1 / 2) * (2 * Real.exp (-(M : ℝ) / 2)) := by gcongr
        _ = (4 * Real.exp (Real.pi + 1 / 2) * Real.exp (-(M : ℝ) / 2)) / 2 := by ring
        _ ≤ ρ / 2 := by linarith
    linarith
  have hgeom_sum : ∑ m ∈ Finset.Icc 1 M, Real.exp (-(m : ℝ) / 4) ≤ 4 := by
    have hsub_eq : ∑ m ∈ Finset.Icc 1 M, Real.exp (-(m : ℝ) / 4) =
        ∑ m ∈ Finset.range (M + 1), (Real.exp (-1 / 4 : ℝ)) ^ m - 1 := by
      have hIcc : Finset.Icc 1 M = (Finset.range (M + 1)).erase 0 := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
      have hcongr : ∑ m ∈ Finset.Icc 1 M, Real.exp (-(m : ℝ) / 4) =
          ∑ m ∈ (Finset.range (M + 1)).erase 0, (Real.exp (-1 / 4 : ℝ)) ^ m := by
        rw [hIcc]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hcongr, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos M)), pow_zero]
    have hr_lt : Real.exp (-1 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom : ∑ m ∈ Finset.range (M + 1), (Real.exp (-1 / 4 : ℝ)) ^ m =
        (1 - (Real.exp (-1 / 4 : ℝ)) ^ (M + 1)) / (1 - Real.exp (-1 / 4 : ℝ)) := by
      rw [geom_sum_eq hr_lt.ne (M + 1), ← neg_div_neg_eq, neg_sub, neg_sub]
    have h1r : (1 / 5 : ℝ) ≤ 1 - Real.exp (-1 / 4 : ℝ) := by
      have hinv : Real.exp (-1 / 4 : ℝ) ≤ 4 / 5 := by
        rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg]
        have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        calc (Real.exp (1 / 4))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h14
          _ = 4 / 5 := by norm_num
      linarith
    have hnum_le : 1 - (Real.exp (-1 / 4 : ℝ)) ^ (M + 1) ≤ 1 := by
      have : 0 ≤ (Real.exp (-1 / 4 : ℝ)) ^ (M + 1) := by positivity
      linarith
    have hdiv_le : (1 - (Real.exp (-1 / 4 : ℝ)) ^ (M + 1)) / (1 - Real.exp (-1 / 4 : ℝ)) ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  by_contra hnone
  push Not at hnone
  have hlt_each : ∀ m ∈ Finset.Icc 1 M,
      (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2) <
        (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * Real.exp (-(m : ℝ) / 4) := by
    intro m hm
    have hexp1 : Real.exp ((m : ℝ) / 4) * Real.exp (-(m : ℝ) / 4) = 1 := by
      rw [← Real.exp_add, show (m : ℝ) / 4 + -(m : ℝ) / 4 = 0 by ring, Real.exp_zero]
    have hexp2 : Real.exp (-(m : ℝ) / 4) * Real.exp (-(m : ℝ) / 4) = Real.exp (-(m : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (volume (S m)).toReal * Real.exp (-(m : ℝ) / 4) <
        (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * Real.exp ((m : ℝ) / 4) * Real.exp (-(m : ℝ) / 4) :=
      mul_lt_mul_of_pos_right (hnone m hm) (Real.exp_pos _)
    rw [mul_assoc ((Real.exp (-Real.pi - 1 / 2) / 8) * ρ), hexp1, mul_one] at h2
    calc (volume (S m)).toReal * Real.exp (-(m : ℝ) / 2)
        = (volume (S m)).toReal * Real.exp (-(m : ℝ) / 4) * Real.exp (-(m : ℝ) / 4) := by
          rw [mul_assoc, hexp2]
      _ < (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * Real.exp (-(m : ℝ) / 4) :=
          mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
  have hsum_ne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hsum_ne hlt_each
  have hrhs_eq :
      ∑ m ∈ Finset.Icc 1 M, (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * Real.exp (-(m : ℝ) / 4) =
        (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * ∑ m ∈ Finset.Icc 1 M, Real.exp (-(m : ℝ) / 4) := by
    rw [Finset.mul_sum]
  rw [hrhs_eq] at hsum_lt
  have hρ_nonneg : 0 ≤ ρ :=
    (by positivity : 0 < 4 * Real.exp (Real.pi + 1 / 2) * Real.exp (-(M : ℝ) / 2)).le.trans hρ_exp
  have hbound :
      (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * ∑ m ∈ Finset.Icc 1 M, Real.exp (-(m : ℝ) / 4) ≤
        (Real.exp (-Real.pi - 1 / 2) / 2) * ρ := by
    calc (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * ∑ m ∈ Finset.Icc 1 M, Real.exp (-(m : ℝ) / 4)
        ≤ (Real.exp (-Real.pi - 1 / 2) / 8) * ρ * 4 := by gcongr
      _ = (Real.exp (-Real.pi - 1 / 2) / 2) * ρ := by ring
  have hmul_pi_lt :=
    mul_lt_mul_of_pos_left (hsum_lt.trans_le hbound) (Real.exp_pos (Real.pi + 1 / 2))
  have hexp_cancel : Real.exp (Real.pi + 1 / 2) * Real.exp (-Real.pi - 1 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [show Real.exp (Real.pi + 1 / 2) * ((Real.exp (-Real.pi - 1 / 2) / 2) * ρ) =
      (Real.exp (Real.pi + 1 / 2) * Real.exp (-Real.pi - 1 / 2)) * (ρ / 2) by ring,
    hexp_cancel, one_mul] at hmul_pi_lt
  linarith

end Step1

/-! ### 3. Step 2: Ball localization and `z`-norm elimination -/

section Step2

private lemma step2_exists_ball_subset {Cξ ρ : ℝ} (hCξ : 1 ≤ Cξ) (hρ : 0 < ρ)
    {S : Set ℂ} {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hS_sub : S ⊆ Metric.closedBall (0 : ℂ) (Real.sqrt (m₀ : ℝ)))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hS_vol : c₁ * ρ * Real.exp ((m₀ : ℝ) / 4) ≤ (volume S).toReal) :
    ∃ x₀ : ℂ, (c₁ / (135200 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8) ≤
      (volume (S ∩ Metric.closedBall x₀ (1 / (32 * Cξ)))).toReal := by
  have hCξ_pos : 0 < Cξ := zero_lt_one.trans_le hCξ
  have hsqrt_ge1 : 1 ≤ Real.sqrt (m₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm₀)
  let R : ℝ := Real.sqrt (m₀ : ℝ)
  let w : ℝ := 1 / (64 * Cξ)
  have hw_pos : 0 < w := by positivity
  let K : ℕ := Nat.ceil (2 * R / w) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let center : Fin K × Fin K → ℂ := fun j ↦
    ((-R + ((j.1 : ℝ) + 1 / 2) * w : ℝ) : ℂ) +
      ((-R + ((j.2 : ℝ) + 1 / 2) * w : ℝ) : ℂ) * Complex.I
  have hcov : S ⊆ ⋃ j : Fin K × Fin K, S ∩ Metric.closedBall (center j) (1 / (32 * Cξ)) := by
    intro ξ hξ
    have hball : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hS_sub hξ
    have hre_abs : |ξ.re| ≤ R := (Complex.abs_re_le_norm ξ).trans hball
    have him_abs : |ξ.im| ≤ R := (Complex.abs_im_le_norm ξ).trans hball
    have hidx : ∀ u : ℝ, |u| ≤ R → ∃ j : Fin K, |u - (-R + ((j : ℝ) + 1 / 2) * w)| ≤ w / 2 := by
      intro u hu
      obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
      let t : ℝ := (u + R) / w
      have ht_nn : 0 ≤ t := div_nonneg (by linarith) hw_pos.le
      have ht_le : t ≤ 2 * R / w := div_le_div_of_nonneg_right (by linarith) hw_pos.le
      let j₀ : ℕ := Nat.floor t
      have hj₀_lt : j₀ < K := by
        have h1 : j₀ ≤ Nat.ceil (2 * R / w) :=
          Nat.floor_le_ceil _ |>.trans (Nat.ceil_mono ht_le)
        omega
      refine ⟨⟨j₀, hj₀_lt⟩, ?_⟩
      have hj_lo : (j₀ : ℝ) ≤ t := Nat.floor_le ht_nn
      have hj_hi : t < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one t
      have h1 : (j₀ : ℝ) * w ≤ u + R := by
        have := mul_le_mul_of_nonneg_right hj_lo hw_pos.le
        rwa [div_mul_cancel₀ _ hw_pos.ne'] at this
      have h2 : u + R < ((j₀ : ℝ) + 1) * w := by
        have := mul_lt_mul_of_pos_right hj_hi hw_pos
        rwa [div_mul_cancel₀ _ hw_pos.ne'] at this
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨j₁, hj₁⟩ := hidx ξ.re hre_abs
    obtain ⟨j₂, hj₂⟩ := hidx ξ.im him_abs
    refine Set.mem_iUnion.mpr ⟨(j₁, j₂), hξ, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq_le : ‖ξ - center (j₁, j₂)‖ ^ 2 ≤ (1 / (32 * Cξ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (ξ - center (j₁, j₂)).re = ξ.re - (-R + ((j₁ : ℝ) + 1 / 2) * w) := by
        simp [center]
      have him : (ξ - center (j₁, j₂)).im = ξ.im - (-R + ((j₂ : ℝ) + 1 / 2) * w) := by
        simp [center]
      rw [← sq, ← sq, hre, him]
      have h1 : (ξ.re - (-R + ((j₁ : ℝ) + 1 / 2) * w)) ^ 2 ≤ (w / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hj₁ 2
      have h2 : (ξ.im - (-R + ((j₂ : ℝ) + 1 / 2) * w)) ^ 2 ≤ (w / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hj₂ 2
      have h3 : (w / 2) ^ 2 + (w / 2) ^ 2 ≤ (1 / (32 * Cξ)) ^ 2 := by
        dsimp only [w]
        rw [show (1 / (64 * Cξ) / 2) ^ 2 + (1 / (64 * Cξ) / 2) ^ 2 =
          (1 / (32 * Cξ)) ^ 2 / 8 by ring]
        nlinarith [sq_nonneg (1 / (32 * Cξ))]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_le
  have hsum_ge : (volume S).toReal ≤
      ∑ j : Fin K × Fin K, (volume (S ∩ Metric.closedBall (center j) (1 / (32 * Cξ)))).toReal := by
    have hmeas_le : volume S ≤
        ∑ j : Fin K × Fin K, volume (S ∩ Metric.closedBall (center j) (1 / (32 * Cξ))) :=
      (measure_mono hcov).trans (measure_iUnion_fintype_le volume _)
    have hfin : ∀ j : Fin K × Fin K,
        volume (S ∩ Metric.closedBall (center j) (1 / (32 * Cξ))) ≠ ⊤ := fun _ ↦
      lt_top_iff_ne_top.mp
        ((measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall _ _).measure_lt_top)
    have htoReal : (volume S).toReal ≤
        (∑ j : Fin K × Fin K, volume (S ∩ Metric.closedBall (center j) (1 / (32 * Cξ)))).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦ lt_top_iff_ne_top.mpr (hfin j)).ne
        hmeas_le
    rwa [ENNReal.toReal_sum (fun j _ ↦ hfin j)] at htoReal
  have hK_le : (K : ℝ) ≤ 130 * Cξ * R := by
    have h1 : (Nat.ceil (2 * R / w) : ℝ) < 2 * R / w + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 * R / w = 128 * Cξ * R := by dsimp only [w]; field_simp [hCξ_pos.ne']; ring
    have h3 : (1 : ℝ) ≤ Cξ * R := one_le_mul_of_one_le_of_one_le hCξ hsqrt_ge1
    dsimp only [K]
    push_cast
    linarith
  have hKsq_le : (K : ℝ) ^ 2 ≤ 16900 * Cξ ^ 2 * (m₀ : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
    have hR_sq : R ^ 2 = (m₀ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m₀)
    calc (K : ℝ) ^ 2 ≤ (130 * Cξ * R) ^ 2 := hsq
      _ = 16900 * Cξ ^ 2 * R ^ 2 := by ring
      _ = 16900 * Cξ ^ 2 * (m₀ : ℝ) := by rw [hR_sq]
  have hm₀_exp : (m₀ : ℝ) ≤ 8 * Real.exp ((m₀ : ℝ) / 8) := by
    have h1 : (m₀ : ℝ) / 8 + 1 ≤ Real.exp ((m₀ : ℝ) / 8) := Real.add_one_le_exp _
    linarith
  have hprod_le : (K : ℝ) ^ 2 * ((c₁ / (135200 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8)) ≤
      c₁ * ρ * Real.exp ((m₀ : ℝ) / 4) := by
    have hden : 135200 * Cξ ^ 2 = 8 * (16900 * Cξ ^ 2) := by ring
    have hexp_split :
        Real.exp ((m₀ : ℝ) / 8) * Real.exp ((m₀ : ℝ) / 8) = Real.exp ((m₀ : ℝ) / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnn : 0 ≤ (c₁ / (135200 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8) := by positivity
    calc (K : ℝ) ^ 2 * ((c₁ / (135200 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8))
        ≤ (16900 * Cξ ^ 2 * (m₀ : ℝ)) * ((c₁ / (135200 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right hKsq_le hnn
      _ ≤ (16900 * Cξ ^ 2 * (8 * Real.exp ((m₀ : ℝ) / 8))) *
            ((c₁ / (135200 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8)) := by gcongr
      _ = c₁ * ρ * (Real.exp ((m₀ : ℝ) / 8) * Real.exp ((m₀ : ℝ) / 8)) := by
          rw [hden]; field_simp [hCξ_pos.ne']
      _ = c₁ * ρ * Real.exp ((m₀ : ℝ) / 4) := by rw [hexp_split]
  by_contra hnone
  push Not at hnone
  have hne : (Finset.univ : Finset (Fin K × Fin K)).Nonempty :=
    ⟨(⟨0, hK_pos⟩, ⟨0, hK_pos⟩), Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ hnone (center j))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, ← sq] at hlt
  linarith

private lemma volume_preimage_conj_div {y₀ : ℂ} (hy₀ : y₀ ≠ 0) {A : Set ℂ} (hA : MeasurableSet A) :
    (volume ((fun ζ : ℂ ↦ star (ζ * y₀⁻¹)) ⁻¹' A)).toReal = ‖y₀‖ ^ 2 * (volume A).toReal := by
  have hyn : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let u : ℂ := ((‖y₀‖ : ℂ)) * y₀⁻¹
  have hu : ‖u‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hyn.le, mul_inv_cancel₀ hyn.ne']
  let L₁ : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ u * z
      invFun := fun z ↦ u⁻¹ * z
      map_add' := fun a b ↦ mul_add u a b
      map_smul' := fun r a ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
      left_inv := fun a ↦ by
        dsimp only
        have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
        rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
      right_inv := fun a ↦ by
        dsimp only
        have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
        rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
      norm_map' := fun a ↦ by change ‖u * a‖ = ‖a‖; rw [norm_mul, hu, one_mul] }
  let Φ : ℂ → ℂ := fun ζ ↦ star (ζ * y₀⁻¹)
  have hpre_eq : Φ ⁻¹' A = ((fun ζ : ℂ ↦ ‖y₀‖⁻¹ • ζ) ⁻¹' (L₁ ⁻¹' (Complex.conjLIE ⁻¹' A))) := by
    ext ζ
    have hL₁ : L₁ (‖y₀‖⁻¹ • ζ) = ζ * y₀⁻¹ := by
      change u * (‖y₀‖⁻¹ • ζ) = ζ * y₀⁻¹
      rw [Complex.real_smul, Complex.ofReal_inv]
      have hyn_c : (‖y₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyn.ne'
      dsimp only [u]
      field_simp [hyn_c]
    simp only [Set.mem_preimage, Complex.conjLIE_apply, Complex.star_def, Φ, hL₁]
  rw [hpre_eq]
  have h1 : MeasurableSet (Complex.conjLIE ⁻¹' A) := Complex.conjLIE.continuous.measurable hA
  have hmp1 : MeasurePreserving Complex.conjLIE volume volume := Complex.conjLIE.measurePreserving
  have hmp2 : MeasurePreserving L₁ volume volume := L₁.measurePreserving
  have hvol_smul :
      volume ((fun ζ : ℂ ↦ ‖y₀‖⁻¹ • ζ) ⁻¹' (L₁ ⁻¹' (Complex.conjLIE ⁻¹' A))) =
        ENNReal.ofReal (‖y₀‖ ^ 2) * volume (L₁ ⁻¹' (Complex.conjLIE ⁻¹' A)) := by
    have hpre_im :
        (fun ζ : ℂ ↦ ‖y₀‖⁻¹ • ζ) ⁻¹' (L₁ ⁻¹' (Complex.conjLIE ⁻¹' A)) =
          (‖y₀‖ : ℝ) • (L₁ ⁻¹' (Complex.conjLIE ⁻¹' A)) := by
      ext ζ
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hyn.ne']
    rw [hpre_im, Measure.addHaar_smul_of_nonneg volume hyn.le, Complex.finrank_real_complex]
  rw [hvol_smul, hmp2.measure_preimage h1.nullMeasurableSet,
    hmp1.measure_preimage hA.nullMeasurableSet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma setIntegral_lt_of_forall_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (hs_pos : 0 < μ s)
    {f g : X → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hlt : ∀ x ∈ s, f x < g x) :
    ∫ x in s, f x ∂μ < ∫ x in s, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf, setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le hs_pos (measure_mono fun x hx ↦ ⟨?_, hx⟩)
    exact sub_ne_zero.mpr (hlt x hx).ne'
  · exact ae_restrict_of_forall_mem hs fun x hx ↦ sub_nonneg.mpr (hlt x hx).le
  · exact hg.sub hf

private lemma step2_exists_good_image {Cξ ρ : ℝ} (hCξ : 1 ≤ Cξ) (_hρ : 0 < ρ)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμ : IsGoodComplexLaw μ Cξ)
    {n m₀ : ℕ} (_hm₀ : 1 ≤ m₀) (v : Fin n → ℂ)
    {x₀ : ℂ} {A : Set ℂ} (hA_meas : MeasurableSet A)
    (hA_ball : A ⊆ Metric.closedBall x₀ (1 / (32 * Cξ)))
    (hA_sum : ∀ ξ ∈ A, ∑ i : Fin n, xiNormSq μ (v i * star ξ) ≤ (m₀ : ℝ))
    {c₂ : ℝ} (hA_vol : c₂ * ρ * Real.exp ((m₀ : ℝ) / 8) ≤ (volume A).toReal) :
    ∃ (z₀ : ℂ) (U : Set ℂ), MeasurableSet U ∧ U ⊆ Metric.closedBall z₀ (1 / 32) ∧
      (c₂ / (2 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8) ≤ (volume U).toReal ∧
      ∀ ζ ∈ U, ∑ i : Fin n, torusDist (v i * ζ).re ^ 2 ≤ 2 * Cξ * (m₀ : ℝ) := by
  have hCξ_pos : 0 < Cξ := zero_lt_one.trans_le hCξ
  have hA_fin : volume A ≠ ⊤ := lt_top_iff_ne_top.mp
    ((measure_mono hA_ball).trans_lt (isCompact_closedBall _ _).measure_lt_top)
  let W : Set (ℂ × ℂ) := {p : ℂ × ℂ | Cξ⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ Cξ}
  have hW_meas : MeasurableSet W :=
    (measurableSet_le measurable_const (continuous_norm.measurable.comp
      (measurable_fst.sub measurable_snd))).inter
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.sub measurable_snd)) measurable_const)
  have hW_ge : Cξ⁻¹ ≤ (μ.prod μ).real W := (isGoodComplexLaw_iff.mp hμ).2
  let g : (ℂ × ℂ) × ℂ → ℝ := fun q ↦
    ∑ i : Fin n, torusDist (v i * star q.2 * (q.1.1 - q.1.2)).re ^ 2
  have hg_cont : Continuous g := by
    have : Continuous torusDist := continuous_torusDist
    dsimp only [g]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact (this.comp (Complex.continuous_re.comp (((continuous_const.mul
      (Complex.continuous_conj.comp continuous_snd)).mul
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))))).pow 2
  have hg_nonneg : ∀ q, 0 ≤ g q := fun q ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_le : ∀ q, g q ≤ (n : ℝ) / 4 := fun q ↦ by
    calc g q ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_le_half _) 2
      _ = (n : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let νA : Measure ℂ := volume.restrict A
  have hνA_fin : IsFiniteMeasure νA :=
    ⟨by dsimp only [νA]; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hA_fin⟩
  have hg_int : Integrable g ((μ.prod μ).prod νA) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable ((n : ℝ) / 4)
      (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (hg_nonneg q)]; exact hg_le q)
  have hfub :
      (∫ p : ℂ × ℂ, ∫ ξ in A, g (p, ξ) ∂volume ∂(μ.prod μ)) =
        ∫ ξ in A, (∫ p : ℂ × ℂ, g (p, ξ) ∂(μ.prod μ)) ∂volume := by
    change (∫ p : ℂ × ℂ, ∫ ξ : ℂ, g (p, ξ) ∂νA ∂(μ.prod μ)) =
      ∫ ξ : ℂ, ∫ p : ℂ × ℂ, g (p, ξ) ∂(μ.prod μ) ∂νA
    exact integral_integral_swap hg_int
  have hinner_p : ∀ ξ : ℂ, ∫ p : ℂ × ℂ, g (p, ξ) ∂(μ.prod μ) =
      ∑ i : Fin n, xiNormSq μ (v i * star ξ) := fun ξ ↦ by
    have hterm_int : ∀ i : Fin n,
        Integrable (fun p : ℂ × ℂ ↦ torusDist (v i * star ξ * (p.1 - p.2)).re ^ 2) (μ.prod μ) :=
      fun i ↦ Integrable.of_bound
        ((continuous_torusDist.comp (Complex.continuous_re.comp
          (continuous_const.mul (continuous_fst.sub continuous_snd)))).pow 2).aestronglyMeasurable
        (1 / 4) (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hhalf := pow_le_pow_left₀ (torusDist_nonneg _)
            (torusDist_le_half (v i * star ξ * (p.1 - p.2)).re) 2
          linarith)
    rw [show (fun p : ℂ × ℂ ↦ g (p, ξ)) = fun p ↦
        ∑ i : Fin n, torusDist (v i * star ξ * (p.1 - p.2)).re ^ 2 from rfl,
      integral_finsetSum _ fun i _ ↦ hterm_int i]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [xiNormSq_def]
  have htot_le : ∫ p : ℂ × ℂ, (∫ ξ in A, g (p, ξ) ∂volume) ∂(μ.prod μ) ≤
      (m₀ : ℝ) * (volume A).toReal := by
    rw [hfub]
    simp_rw [hinner_p]
    have hrhs_int : Integrable (fun _ξ : ℂ ↦ (m₀ : ℝ)) νA := integrable_const _
    have hlhs_int : Integrable (fun ξ : ℂ ↦ ∑ i : Fin n, xiNormSq μ (v i * star ξ)) νA := by
      have hmeas_sum : Measurable fun ξ : ℂ ↦ ∑ i : Fin n, xiNormSq μ (v i * star ξ) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_xiNormSq_mul_star (v i)
      exact Integrable.of_bound hmeas_sum.aestronglyMeasurable ((n : ℝ) / 4)
        (ae_of_all _ fun ξ ↦ by
          have hnn : 0 ≤ ∑ i : Fin n, xiNormSq μ (v i * star ξ) :=
            Finset.sum_nonneg fun _ _ ↦ xiNormSq_nonneg μ _
          rw [Real.norm_of_nonneg hnn]
          calc ∑ i : Fin n, xiNormSq μ (v i * star ξ)
              ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                rw [xiNormSq_def]
                calc ∫ p : ℂ × ℂ, torusDist (v i * star ξ * (p.1 - p.2)).re ^ 2 ∂(μ.prod μ)
                    ≤ ∫ _p : ℂ × ℂ, (1 / 4 : ℝ) ∂(μ.prod μ) := by
                      refine integral_mono ?_ (integrable_const _) fun p ↦ ?_
                      · exact Integrable.of_bound
                          ((continuous_torusDist.comp (Complex.continuous_re.comp
                            (continuous_const.mul
                              (continuous_fst.sub continuous_snd)))).pow 2).aestronglyMeasurable
                          (1 / 4) (ae_of_all _ fun q ↦ by
                            rw [Real.norm_of_nonneg (sq_nonneg _)]
                            have := pow_le_pow_left₀ (torusDist_nonneg _)
                              (torusDist_le_half (v i * star ξ * (q.1 - q.2)).re) 2
                            linarith)
                      · have := pow_le_pow_left₀ (torusDist_nonneg _)
                          (torusDist_le_half (v i * star ξ * (p.1 - p.2)).re) 2
                        linarith
                  _ = 1 / 4 := by simp
            _ = (n : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    calc ∫ ξ in A, ∑ i : Fin n, xiNormSq μ (v i * star ξ) ∂volume
        ≤ ∫ _ξ in A, (m₀ : ℝ) ∂volume := setIntegral_mono_on hlhs_int hrhs_int hA_meas hA_sum
      _ = (m₀ : ℝ) * (volume A).toReal := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
  have hW_int : ∫ p in W, (∫ ξ in A, g (p, ξ) ∂volume) ∂(μ.prod μ) ≤
      (m₀ : ℝ) * (volume A).toReal := by
    have houter_int : Integrable (fun p : ℂ × ℂ ↦ ∫ ξ in A, g (p, ξ) ∂volume) (μ.prod μ) :=
      hg_int.integral_prod_left
    exact (setIntegral_le_integral houter_int (ae_of_all _ fun p ↦
      setIntegral_nonneg hA_meas fun ξ _ ↦ hg_nonneg (p, ξ))).trans htot_le
  have hexists_p₀ : ∃ p₀ ∈ W,
      ∫ ξ in A, g (p₀, ξ) ∂volume ≤ Cξ * (m₀ : ℝ) * (volume A).toReal := by
    by_contra hnone
    push Not at hnone
    have hW_pos : 0 < (μ.prod μ) W := by
      by_contra hle0
      have h0 : (μ.prod μ) W = 0 := le_antisymm (not_lt.mp hle0) zero_le
      have h0r : (μ.prod μ).real W = 0 := by simp [measureReal_def, h0]
      linarith [inv_pos.mpr hCξ_pos]
    have hW_ne_top : (μ.prod μ) W ≠ ⊤ := measure_ne_top _ _
    have houter_int : Integrable (fun p : ℂ × ℂ ↦ ∫ ξ in A, g (p, ξ) ∂volume) (μ.prod μ) :=
      hg_int.integral_prod_left
    have hstrict :
        ∫ _p in W, (Cξ * (m₀ : ℝ) * (volume A).toReal) ∂(μ.prod μ) <
          ∫ p in W, (∫ ξ in A, g (p, ξ) ∂volume) ∂(μ.prod μ) :=
      setIntegral_lt_of_forall_lt hW_meas hW_pos
        (integrableOn_const (hs := hW_ne_top)) houter_int.integrableOn hnone
    rw [setIntegral_const, smul_eq_mul] at hstrict
    have h1 : (m₀ : ℝ) * (volume A).toReal ≤
        ((μ.prod μ).real W) * (Cξ * (m₀ : ℝ) * (volume A).toReal) := by
      have hle1 : 1 ≤ ((μ.prod μ).real W) * Cξ := by
        calc (1 : ℝ) = Cξ⁻¹ * Cξ := (inv_mul_cancel₀ hCξ_pos.ne').symm
          _ ≤ (μ.prod μ).real W * Cξ := mul_le_mul_of_nonneg_right hW_ge hCξ_pos.le
      calc (m₀ : ℝ) * (volume A).toReal
          = 1 * ((m₀ : ℝ) * (volume A).toReal) := (one_mul _).symm
        _ ≤ ((μ.prod μ).real W * Cξ) * ((m₀ : ℝ) * (volume A).toReal) :=
            mul_le_mul_of_nonneg_right hle1 (mul_nonneg (Nat.cast_nonneg m₀) ENNReal.toReal_nonneg)
        _ = (μ.prod μ).real W * (Cξ * (m₀ : ℝ) * (volume A).toReal) := by ring
    change (μ.prod μ).real W * (Cξ * (m₀ : ℝ) * (volume A).toReal) < _ at hstrict
    linarith
  rcases hexists_p₀ with ⟨p₀, hp₀W, hp₀_int⟩
  let y₀ : ℂ := p₀.1 - p₀.2
  have hy₀_lo : Cξ⁻¹ ≤ ‖y₀‖ := hp₀W.1
  have hy₀_hi : ‖y₀‖ ≤ Cξ := hp₀W.2
  have hy₀_pos : 0 < ‖y₀‖ := (inv_pos.mpr hCξ_pos).trans_le hy₀_lo
  have hy₀_ne : y₀ ≠ 0 := norm_pos_iff.mp hy₀_pos
  let A' : Set ℂ := {ξ ∈ A | g (p₀, ξ) ≤ 2 * Cξ * (m₀ : ℝ)}
  have hA'_meas : MeasurableSet A' :=
    hA_meas.inter (measurableSet_le
      (hg_cont.measurable.comp (measurable_const.prodMk measurable_id)) measurable_const)
  have hA'_vol : (volume A).toReal / 2 ≤ (volume A').toReal := by
    let B : Set ℂ := A \ A'
    have hB_meas : MeasurableSet B := hA_meas.diff hA'_meas
    have hB_fin : volume B ≠ ⊤ := lt_top_iff_ne_top.mp
      ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hA_fin))
    have hg_p₀_int : Integrable (fun ξ : ℂ ↦ g (p₀, ξ)) νA :=
      Integrable.of_bound
        (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ((n : ℝ) / 4)
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (hg_nonneg (p₀, ξ))]; exact hg_le (p₀, ξ))
    have hg_B_int : IntegrableOn (fun ξ : ℂ ↦ g (p₀, ξ)) B volume :=
      hg_p₀_int.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)
    have hB_int : 2 * Cξ * (m₀ : ℝ) * (volume B).toReal ≤ ∫ ξ in B, g (p₀, ξ) ∂volume := by
      calc 2 * Cξ * (m₀ : ℝ) * (volume B).toReal
          = ∫ _ξ in B, (2 * Cξ * (m₀ : ℝ)) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
        _ ≤ ∫ ξ in B, g (p₀, ξ) ∂volume := by
            refine setIntegral_mono_on (integrableOn_const (hs := hB_fin)) hg_B_int hB_meas
              fun ξ hξ ↦ ?_
            have hnot : ¬ (g (p₀, ξ) ≤ 2 * Cξ * (m₀ : ℝ)) := fun hle ↦ hξ.2 ⟨hξ.1, hle⟩
            exact (lt_of_not_ge hnot).le
    have hB_le_A : ∫ ξ in B, g (p₀, ξ) ∂volume ≤ ∫ ξ in A, g (p₀, ξ) ∂volume :=
      setIntegral_mono_set hg_p₀_int (ae_of_all _ fun ξ ↦ hg_nonneg (p₀, ξ))
        (Eventually.of_forall Set.sdiff_subset)
    have hB_vol : (volume B).toReal ≤ (volume A).toReal / 2 := by
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr _hm₀
      have hmul_le : 2 * Cξ * (m₀ : ℝ) * (volume B).toReal ≤
          2 * Cξ * (m₀ : ℝ) * ((volume A).toReal / 2) := by
        calc 2 * Cξ * (m₀ : ℝ) * (volume B).toReal
            ≤ ∫ ξ in B, g (p₀, ξ) ∂volume := hB_int
          _ ≤ ∫ ξ in A, g (p₀, ξ) ∂volume := hB_le_A
          _ ≤ Cξ * (m₀ : ℝ) * (volume A).toReal := hp₀_int
          _ = 2 * Cξ * (m₀ : ℝ) * ((volume A).toReal / 2) := by ring
      exact le_of_mul_le_mul_left hmul_le (by positivity)
    have hsum_vol : (volume A').toReal + (volume B).toReal = (volume A).toReal := by
      have hA'_sub : A' ⊆ A := fun _ h ↦ h.1
      have hA'_fin : volume A' ≠ ⊤ := lt_top_iff_ne_top.mp
        ((measure_mono hA'_sub).trans_lt (lt_top_iff_ne_top.mpr hA_fin))
      have hunion : A' ∪ B = A := Set.union_sdiff_cancel hA'_sub
      have hdisj : Disjoint A' B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
      rw [← hunion, measure_union hdisj hB_meas, ENNReal.toReal_add hA'_fin hB_fin]
    linarith
  let U : Set ℂ := (fun ζ : ℂ ↦ star (ζ * y₀⁻¹)) ⁻¹' A'
  have hU_meas : MeasurableSet U :=
    (Complex.continuous_conj.comp (continuous_id.mul continuous_const)).measurable hA'_meas
  have hU_ball : U ⊆ Metric.closedBall (star x₀ * y₀) (1 / 32) := by
    intro ζ hζ
    have hmem : star (ζ * y₀⁻¹) ∈ A' := hζ
    have hball : ‖star (ζ * y₀⁻¹) - x₀‖ ≤ 1 / (32 * Cξ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hA_ball hmem.1
    have hmul : ζ - star x₀ * y₀ = star (star (ζ * y₀⁻¹) - x₀) * y₀ := by
      rw [star_sub, star_star, sub_mul, mul_assoc, inv_mul_cancel₀ hy₀_ne, mul_one]
    rw [Metric.mem_closedBall, dist_eq_norm, hmul, norm_mul, norm_star]
    calc ‖star (ζ * y₀⁻¹) - x₀‖ * ‖y₀‖
        ≤ (1 / (32 * Cξ)) * Cξ := mul_le_mul hball hy₀_hi (norm_nonneg _) (by positivity)
      _ = 1 / 32 := by field_simp [hCξ_pos.ne']
  have hU_vol : (c₂ / (2 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8) ≤ (volume U).toReal := by
    rw [volume_preimage_conj_div hy₀_ne hA'_meas]
    have hy₀_sq : (Cξ⁻¹) ^ 2 ≤ ‖y₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hy₀_lo 2
    have h1 : (Cξ ^ 2)⁻¹ * ((volume A).toReal / 2) ≤ ‖y₀‖ ^ 2 * (volume A').toReal := by
      refine mul_le_mul ?_ hA'_vol (by positivity) (sq_nonneg _)
      rwa [← inv_pow]
    calc (c₂ / (2 * Cξ ^ 2)) * ρ * Real.exp ((m₀ : ℝ) / 8)
        = (Cξ ^ 2)⁻¹ * ((c₂ * ρ * Real.exp ((m₀ : ℝ) / 8)) / 2) := by ring
      _ ≤ (Cξ ^ 2)⁻¹ * ((volume A).toReal / 2) := by gcongr
      _ ≤ ‖y₀‖ ^ 2 * (volume A').toReal := h1
  have hU_sum : ∀ ζ ∈ U, ∑ i : Fin n, torusDist (v i * ζ).re ^ 2 ≤ 2 * Cξ * (m₀ : ℝ) := by
    intro ζ hζ
    have hmem : star (ζ * y₀⁻¹) ∈ A' := hζ
    have hle := hmem.2
    dsimp only [g] at hle
    have hrew : ∀ i : Fin n, v i * star (star (ζ * y₀⁻¹)) * (p₀.1 - p₀.2) = v i * ζ := fun i ↦ by
      dsimp only [y₀]
      rw [star_star, mul_assoc, mul_assoc, inv_mul_cancel₀ hy₀_ne, mul_one]
    simpa only [hrew] using hle
  exact ⟨star x₀ * y₀, U, hU_meas, hU_ball, hU_vol, hU_sum⟩

end Step2

/-! ### 4. Step 3: Discretization onto a `(1 / p)` grid -/

section Step3

private lemma step3_exists_gridDiff_subset {Cξ ρ : ℝ} (_hCξ : 1 ≤ Cξ) (hρ : 0 < ρ)
    {n m₀ p : ℕ} (hp : 64 ≤ p) (v : Fin n → ℂ) {z₀ : ℂ} {U : Set ℂ}
    (hU_meas : MeasurableSet U) (hU_ball : U ⊆ Metric.closedBall z₀ (1 / 32))
    {c₃ : ℝ} (hc₃ : 0 < c₃)
    (hU_vol : c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) ≤ (volume U).toReal)
    (hU_sum : ∀ ζ ∈ U, ∑ i : Fin n, torusDist (v i * ζ).re ^ 2 ≤ 2 * Cξ * (m₀ : ℝ))
    (hp_large : 1 ≤ c₃ * ρ * (p : ℝ) ^ 2) :
    ∃ P : Finset (ℤ × ℤ),
      c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 ≤ (P.card : ℝ) ∧
      (∀ d ∈ P, (-(p : ℤ) / 4 - 2 ≤ d.1 ∧ d.1 ≤ (p : ℤ) / 4 + 2) ∧
        (-(p : ℤ) / 4 - 2 ≤ d.2 ∧ d.2 ≤ (p : ℤ) / 4 + 2)) ∧
      ∀ d ∈ P, ∑ i : Fin n,
        torusDist
          (v i * (((d.1 : ℝ) / (p : ℝ) : ℝ) + ((d.2 : ℝ) / (p : ℝ) : ℝ) * Complex.I)).re ^ 2 ≤
            8 * Cξ * (m₀ : ℝ) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let q₀ : ℂ := ((Int.floor (z₀.re * (p : ℝ)) : ℝ) / (p : ℝ) : ℝ) +
    (((Int.floor (z₀.im * (p : ℝ)) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I
  have hzq : ‖z₀ - q₀‖ ≤ 1 / 32 := by
    have hre : 0 ≤ (z₀ - q₀).re ∧ (z₀ - q₀).re < 1 / (p : ℝ) := by
      have h1 : (Int.floor (z₀.re * (p : ℝ)) : ℝ) ≤ z₀.re * (p : ℝ) := Int.floor_le _
      have h2 : z₀.re * (p : ℝ) < (Int.floor (z₀.re * (p : ℝ)) : ℝ) + 1 := Int.lt_floor_add_one _
      have hqre : (z₀ - q₀).re = z₀.re - (Int.floor (z₀.re * (p : ℝ)) : ℝ) / (p : ℝ) := by
        simp [q₀]
      rw [hqre]
      constructor
      · rw [sub_nonneg, div_le_iff₀ hp_pos]; exact h1
      · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp_pos]; linarith
    have him : 0 ≤ (z₀ - q₀).im ∧ (z₀ - q₀).im < 1 / (p : ℝ) := by
      have h1 : (Int.floor (z₀.im * (p : ℝ)) : ℝ) ≤ z₀.im * (p : ℝ) := Int.floor_le _
      have h2 : z₀.im * (p : ℝ) < (Int.floor (z₀.im * (p : ℝ)) : ℝ) + 1 := Int.lt_floor_add_one _
      have hqim : (z₀ - q₀).im = z₀.im - (Int.floor (z₀.im * (p : ℝ)) : ℝ) / (p : ℝ) := by
        simp [q₀]
      rw [hqim]
      constructor
      · rw [sub_nonneg, div_le_iff₀ hp_pos]; exact h1
      · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp_pos]; linarith
    have hsq : ‖z₀ - q₀‖ ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      have h1 : (z₀ - q₀).re ^ 2 ≤ (1 / (p : ℝ)) ^ 2 := by
        rw [← sq_abs, abs_of_nonneg hre.1]; exact pow_le_pow_left₀ hre.1 hre.2.le 2
      have h2 : (z₀ - q₀).im ^ 2 ≤ (1 / (p : ℝ)) ^ 2 := by
        rw [← sq_abs, abs_of_nonneg him.1]; exact pow_le_pow_left₀ him.1 him.2.le 2
      have hp64 : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp_inv : 1 / (p : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hp64
      have h3 : (1 / (p : ℝ)) ^ 2 + (1 / (p : ℝ)) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
        have h4 : (1 / (p : ℝ)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp_inv 2
        nlinarith
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
  have hUq : U ⊆ Metric.closedBall q₀ (1 / 16) := by
    intro ζ hζ
    have h1 := hU_ball hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at h1 ⊢
    calc ‖ζ - q₀‖ = ‖(ζ - z₀) + (z₀ - q₀)‖ := by ring_nf
      _ ≤ ‖ζ - z₀‖ + ‖z₀ - q₀‖ := norm_add_le _ _
      _ ≤ 1 / 32 + 1 / 32 := add_le_add h1 hzq
      _ = 1 / 16 := by norm_num
  let bound : ℤ := (p : ℤ) / 8 + 1
  let B₀ : Finset (ℤ × ℤ) := Finset.Icc (-bound) bound ×ˢ Finset.Icc (-bound) bound
  let shift : ℤ × ℤ → ℂ := fun r ↦
    q₀ + ((r.1 : ℝ) / (p : ℝ) : ℝ) + (((r.2 : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I
  let Q : Set ℂ := {x : ℂ | x.re ∈ Set.Ico 0 (1 / (p : ℝ)) ∧ x.im ∈ Set.Ico 0 (1 / (p : ℝ))}
  have hQ_meas : MeasurableSet Q :=
    ((measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
      (measurableSet_Ico.preimage Complex.continuous_im.measurable))
  have hQ_vol_ennreal : volume Q = ENNReal.ofReal (1 / (p : ℝ) ^ 2) := by
    rw [show Q = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico 0 (1 / (p : ℝ)) ×ˢ Set.Ico 0 (1 / (p : ℝ))) from rfl,
      Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hQ_vol : (volume Q).toReal = 1 / (p : ℝ) ^ 2 := by
    rw [hQ_vol_ennreal, ENNReal.toReal_ofReal (by positivity)]
  have hQ_fin : volume Q ≠ ⊤ := by
    rw [hQ_vol_ennreal]; exact ENNReal.ofReal_ne_top
  have hU_cov : U ⊆ ⋃ r ∈ B₀, (fun x : ℂ ↦ shift r + x) '' Q := by
    intro ζ hζ
    have hball := hUq hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have hre_abs : |(ζ - q₀).re| ≤ 1 / 16 := (Complex.abs_re_le_norm _).trans hball
    have him_abs : |(ζ - q₀).im| ≤ 1 / 16 := (Complex.abs_im_le_norm _).trans hball
    have hcoord : ∀ u : ℝ, |u| ≤ 1 / 16 →
        ∃ k ∈ Finset.Icc (-bound) bound, u - (k : ℝ) / (p : ℝ) ∈ Set.Ico 0 (1 / (p : ℝ)) := by
      intro u hu
      obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
      let k : ℤ := Int.floor (u * (p : ℝ))
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have h1 : -(p : ℝ) / 16 - 1 < (k : ℝ) := by
          have := Int.sub_one_lt_floor (u * (p : ℝ))
          linarith [mul_le_mul_of_nonneg_right hu_lo hp_pos.le]
        have h2 : ((-bound : ℤ) : ℝ) ≤ -(p : ℝ) / 16 - 1 := by
          have hp_div : (p : ℝ) / 16 ≤ (((p : ℤ) / 8 : ℤ) : ℝ) := by
            have h1' : ((p : ℤ) : ℝ) < (((p : ℤ) / 8 : ℤ) : ℝ) * 8 + 8 := by
              exact_mod_cast (by omega : (p : ℤ) < ((p : ℤ) / 8) * 8 + 8)
            rw [Int.cast_natCast] at h1'
            have hp64r : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
            linarith
          simp only [bound, Int.cast_neg, Int.cast_add, Int.cast_one]
          linarith
        exact_mod_cast (by linarith : ((-bound : ℤ) : ℝ) ≤ (k : ℝ))
      · have h1 : (k : ℝ) ≤ u * (p : ℝ) := Int.floor_le _
        have h2 : u * (p : ℝ) ≤ (p : ℝ) / 16 := by nlinarith
        have h3 : (p : ℝ) / 16 ≤ (bound : ℝ) := by
          have h1' : ((p : ℤ) : ℝ) - 8 < (((p : ℤ) / 8 : ℤ) : ℝ) * 8 := by
            exact_mod_cast (by omega : (p : ℤ) - 8 < ((p : ℤ) / 8) * 8)
          rw [Int.cast_natCast] at h1'
          simp only [bound, Int.cast_add, Int.cast_one]
          linarith
        exact_mod_cast (h1.trans (h2.trans h3))
      · refine ⟨?_, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ hp_pos]; exact Int.floor_le _
        · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp_pos]
          linarith [Int.lt_floor_add_one (u * (p : ℝ))]
    obtain ⟨r₁, hr₁, hδ₁⟩ := hcoord (ζ - q₀).re hre_abs
    obtain ⟨r₂, hr₂, hδ₂⟩ := hcoord (ζ - q₀).im him_abs
    refine Set.mem_iUnion₂.mpr ⟨(r₁, r₂), Finset.mem_product.mpr ⟨hr₁, hr₂⟩, ?_⟩
    refine ⟨ζ - shift (r₁, r₂), ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · convert hδ₁ using 1
      simp only [shift, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      ring
    · convert hδ₂ using 1
      simp only [shift, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero]
      ring
  let Ur : ℤ × ℤ → Set ℂ := fun r ↦ {x ∈ Q | shift r + x ∈ U}
  have hUr_meas : ∀ r, MeasurableSet (Ur r) := fun r ↦
    hQ_meas.inter ((continuous_const.add continuous_id).measurable hU_meas)
  have hUr_vol : ∀ r, volume ((fun x : ℂ ↦ shift r + x) '' Q ∩ U) = volume (Ur r) := by
    intro r
    have heq : (fun x : ℂ ↦ shift r + x) '' Q ∩ U = (fun ζ ↦ (-shift r) + ζ) ⁻¹' Ur r := by
      ext ζ
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Ur, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hU⟩
        refine ⟨?_, ?_⟩
        · convert hx using 1; ring
        · convert hU using 1; ring
      · rintro ⟨hx, hU⟩
        refine ⟨⟨(-shift r) + ζ, hx, by ring⟩, ?_⟩
        convert hU using 1; ring
    rw [heq]
    exact (measurePreserving_add_left volume (-shift r)).measure_preimage
      (hUr_meas r).nullMeasurableSet
  have hvol_sum : (volume U).toReal ≤ ∑ r ∈ B₀, (volume (Ur r)).toReal := by
    have hU_sub : U ⊆ ⋃ r ∈ B₀, ((fun x : ℂ ↦ shift r + x) '' Q ∩ U) := by
      intro ζ hζ
      rcases Set.mem_iUnion₂.mp (hU_cov hζ) with ⟨r, hr, hmem⟩
      exact Set.mem_iUnion₂.mpr ⟨r, hr, hmem, hζ⟩
    have hmeas_le : volume U ≤ ∑ r ∈ B₀, volume ((fun x : ℂ ↦ shift r + x) '' Q ∩ U) :=
      (measure_mono hU_sub).trans (measure_biUnion_finset_le _ _)
    simp_rw [hUr_vol] at hmeas_le
    have hfin : ∀ r ∈ B₀, volume (Ur r) ≠ ⊤ := fun r _ ↦
      lt_top_iff_ne_top.mp
        ((measure_mono fun _ (h : _ ∈ Ur r) ↦ h.1).trans_lt (lt_top_iff_ne_top.mpr hQ_fin))
    have htoReal : (volume U).toReal ≤ (∑ r ∈ B₀, volume (Ur r)).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun r hr ↦ lt_top_iff_ne_top.mpr (hfin r hr)).ne
        hmeas_le
    rwa [ENNReal.toReal_sum (fun r hr ↦ hfin r hr)] at htoReal
  have hvol_int : ∑ r ∈ B₀, (volume (Ur r)).toReal =
      ∫ x in Q, ∑ r ∈ B₀, (Ur r).indicator (fun _ ↦ (1 : ℝ)) x ∂volume := by
    have hint_r : ∀ r ∈ B₀, IntegrableOn ((Ur r).indicator (fun _ ↦ (1 : ℝ))) Q volume :=
      fun r _ ↦ (integrableOn_const (hs := hQ_fin)).indicator (hUr_meas r)
    rw [integral_finsetSum _ hint_r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [setIntegral_indicator (hUr_meas r),
      Set.inter_eq_self_of_subset_right (fun _ (h : _ ∈ Ur r) ↦ h.1),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hexists_x₀ : ∃ x₀ ∈ Q,
      c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 ≤
        ((B₀.filter fun r ↦ shift r + x₀ ∈ U).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt_pt : ∀ x ∈ Q, ∑ r ∈ B₀, (Ur r).indicator (fun _ ↦ (1 : ℝ)) x <
        c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 := by
      intro x hx
      have heq_card : ∑ r ∈ B₀, (Ur r).indicator (fun _ ↦ (1 : ℝ)) x =
          ((B₀.filter fun r ↦ shift r + x ∈ U).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hrx : shift r + x ∈ U
        · have hxUr : x ∈ Ur r := ⟨hx, hrx⟩
          simp [Set.indicator_of_mem hxUr, hrx]
        · have hxUr : x ∉ Ur r := fun h ↦ hrx h.2
          simp [Set.indicator_of_notMem hxUr, hrx]
      rw [heq_card]
      exact hnone x hx
    have hQ_pos : 0 < volume Q := by
      rw [hQ_vol_ennreal]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hsum_int :
        IntegrableOn (fun x ↦ ∑ r ∈ B₀, (Ur r).indicator (fun _ ↦ (1 : ℝ)) x) Q volume :=
      integrable_finsetSum B₀ fun r _ ↦ (integrableOn_const (hs := hQ_fin)).indicator (hUr_meas r)
    have hstrict := setIntegral_lt_of_forall_lt hQ_meas hQ_pos hsum_int
      (integrableOn_const (hs := hQ_fin)) hlt_pt
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hQ_vol] at hstrict
    have hrhs : (1 / (p : ℝ) ^ 2) * (c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2) =
        c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) := by
      field_simp [hp_pos.ne']
    linarith
  rcases hexists_x₀ with ⟨x₀, _hx₀, hx₀_card⟩
  let goodR : Finset (ℤ × ℤ) := B₀.filter fun r ↦ shift r + x₀ ∈ U
  have hgoodR_ne : goodR.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hcard0 : goodR.card = 0 := by omega
    have hle0 : c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 ≤ 0 := by
      simpa [goodR, hcard0] using hx₀_card
    have hge1 : 1 ≤ c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 := by
      have hexp1 : 1 ≤ Real.exp ((m₀ : ℝ) / 8) := Real.one_le_exp (by positivity)
      calc (1 : ℝ) ≤ c₃ * ρ * (p : ℝ) ^ 2 := hp_large
        _ = c₃ * ρ * 1 * (p : ℝ) ^ 2 := by ring
        _ ≤ c₃ * ρ * Real.exp ((m₀ : ℝ) / 8) * (p : ℝ) ^ 2 := by gcongr
    linarith
  obtain ⟨r₀, hr₀⟩ := hgoodR_ne
  let P : Finset (ℤ × ℤ) := goodR.image fun r ↦ (r.1 - r₀.1, r.2 - r₀.2)
  refine ⟨P, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun r : ℤ × ℤ ↦ (r.1 - r₀.1, r.2 - r₀.2)) := by
      intro a b hab
      have h1 : a.1 - r₀.1 = b.1 - r₀.1 := congrArg Prod.fst hab
      have h2 : a.2 - r₀.2 = b.2 - r₀.2 := congrArg Prod.snd hab
      exact Prod.ext (by omega) (by omega)
    rw [Finset.card_image_of_injective _ hinj]
    exact hx₀_card
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
    have hr' : r ∈ B₀.filter fun r ↦ shift r + x₀ ∈ U := hr
    have hr₀' : r₀ ∈ B₀.filter fun r ↦ shift r + x₀ ∈ U := hr₀
    have hrB : r ∈ B₀ := (Finset.mem_filter.mp hr').1
    have hr₀B : r₀ ∈ B₀ := (Finset.mem_filter.mp hr₀').1
    rcases Finset.mem_product.mp hrB with ⟨hr1, hr2⟩
    rcases Finset.mem_product.mp hr₀B with ⟨hr₀1, hr₀2⟩
    rw [Finset.mem_Icc] at hr1 hr2 hr₀1 hr₀2
    have h2b : 2 * bound ≤ (p : ℤ) / 4 + 2 := by
      dsimp only [bound]
      omega
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
    have hr' : r ∈ B₀.filter fun r ↦ shift r + x₀ ∈ U := hr
    have hr₀' : r₀ ∈ B₀.filter fun r ↦ shift r + x₀ ∈ U := hr₀
    have hrU : shift r + x₀ ∈ U := (Finset.mem_filter.mp hr').2
    have hr₀U : shift r₀ + x₀ ∈ U := (Finset.mem_filter.mp hr₀').2
    have hdiff :
        (((r.1 - r₀.1 : ℤ) : ℝ) / (p : ℝ) : ℝ) +
          ((((r.2 - r₀.2 : ℤ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I =
          (shift r + x₀) - (shift r₀ + x₀) := by
      simp only [shift]
      push_cast
      ring
    rw [hdiff]
    have hsum1 := hU_sum _ hrU
    have hsum2 := hU_sum _ hr₀U
    calc ∑ i : Fin n, torusDist (v i * ((shift r + x₀) - (shift r₀ + x₀))).re ^ 2
        = ∑ i : Fin n, torusDist ((v i * (shift r + x₀)).re - (v i * (shift r₀ + x₀)).re) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_sub, Complex.sub_re]
      _ ≤ ∑ i : Fin n, (torusDist (v i * (shift r + x₀)).re +
            torusDist (v i * (shift r₀ + x₀)).re) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (torusDist_nonneg _)
            (torusDist_sub_le _ _) 2
      _ ≤ ∑ i : Fin n, 2 * (torusDist (v i * (shift r + x₀)).re ^ 2 +
            torusDist (v i * (shift r₀ + x₀)).re ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          nlinarith [sq_nonneg (torusDist (v i * (shift r + x₀)).re -
            torusDist (v i * (shift r₀ + x₀)).re)]
      _ = 2 * (∑ i : Fin n, torusDist (v i * (shift r + x₀)).re ^ 2 +
            ∑ i : Fin n, torusDist (v i * (shift r₀ + x₀)).re ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (2 * Cξ * (m₀ : ℝ) + 2 * Cξ * (m₀ : ℝ)) := by gcongr
      _ = 8 * Cξ * (m₀ : ℝ) := by ring

end Step3

/-! ### 5. Combined Steps 1–3 bridge -/

section Combined

/-- Fourier sublevel extraction and mod-`p` grid discretization for `latticeLevelSet`:
for any `Cξ`-good law `μ`, `v ∈ latticeLevelSet n μ ρ`, integer `M ≥ 1`, and odd prime `p ≥ 64`
above explicit thresholds in `ρ` and `M`, there exist `m₀ ∈ [1, M]` and a bounded grid-difference
set `P ⊆ ℤ × ℤ` of size at least `(exp (-π - 1/2) / (2163200 * Cξ^4)) * ρ * exp (m₀/8) * p^2`
whose torus energy on `v` is at most `8 * Cξ * m₀`. -/
theorem exists_gridDiff_of_mem_latticeLevelSet {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) {n : ℕ} {v : Fin n → ℤ × ℤ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hv : v ∈ latticeLevelSet n μ ρ) {M p : ℕ} (hM : 1 ≤ M) (hp : 64 ≤ p)
    (hρ_exp : 4 * Real.exp (Real.pi + 1 / 2) * Real.exp (-(M : ℝ) / 2) ≤ ρ)
    (hp_large : 1 ≤ (Real.exp (-Real.pi - 1 / 2) / (2163200 * Cξ ^ 4)) * ρ * (p : ℝ) ^ 2) :
    ∃ m₀ ∈ Finset.Icc 1 M, ∃ P : Finset (ℤ × ℤ),
      (Real.exp (-Real.pi - 1 / 2) / (2163200 * Cξ ^ 4)) * ρ * Real.exp ((m₀ : ℝ) / 8) *
          (p : ℝ) ^ 2 ≤ (P.card : ℝ) ∧
      (∀ d ∈ P, (-(p : ℤ) / 4 - 2 ≤ d.1 ∧ d.1 ≤ (p : ℤ) / 4 + 2) ∧
        (-(p : ℤ) / 4 - 2 ≤ d.2 ∧ d.2 ≤ (p : ℤ) / 4 + 2)) ∧
      ∀ d ∈ P, ∑ i : Fin n,
        torusDist (gaussianIntVecToComplex v i *
          (((d.1 : ℝ) / (p : ℝ) : ℝ) + ((d.2 : ℝ) / (p : ℝ) : ℝ) * Complex.I)).re ^ 2 ≤
          8 * Cξ * (m₀ : ℝ) := by
  have hCξ : 1 ≤ Cξ := hμ.one_le
  have hCξ_pos : 0 < Cξ := hμ.pos
  let vc := gaussianIntVecToComplex v
  obtain ⟨m₀, hm₀, hm₀_vol⟩ := step1_exists_sublevel vc (mem_latticeLevelSet.mp hv) hM hρ_exp
  have hm₀_ge1 : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀).1
  let S : Set ℂ := {ξ : ℂ | ∑ i : Fin n, xiNormSq μ (vc i * star ξ) + ‖ξ‖ ^ 2 ≤ (m₀ : ℝ)}
  have hS_meas : MeasurableSet S := by
    have hE_meas : Measurable fun ξ : ℂ ↦ ∑ i : Fin n, xiNormSq μ (vc i * star ξ) + ‖ξ‖ ^ 2 :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_xiNormSq_mul_star (vc i)).add
        (continuous_norm.pow 2).measurable
    exact measurableSet_le hE_meas measurable_const
  have hS_sub : S ⊆ Metric.closedBall (0 : ℂ) (Real.sqrt (m₀ : ℝ)) := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have : 0 ≤ ∑ i : Fin n, xiNormSq μ (vc i * star ξ) :=
      Finset.sum_nonneg fun _ _ ↦ xiNormSq_nonneg μ _
    have hnorm_sq : ‖ξ‖ ^ 2 ≤ (m₀ : ℝ) := by
      have hle : ∑ i : Fin n, xiNormSq μ (vc i * star ξ) + ‖ξ‖ ^ 2 ≤ (m₀ : ℝ) := hξ
      linarith
    exact Real.le_sqrt_of_sq_le hnorm_sq
  let c₁ : ℝ := Real.exp (-Real.pi - 1 / 2) / 8
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨x₀, hx₀_vol⟩ := step2_exists_ball_subset hCξ hρ_pos hm₀_ge1 hS_sub hc₁ hm₀_vol
  let A : Set ℂ := S ∩ Metric.closedBall x₀ (1 / (32 * Cξ))
  have hA_meas : MeasurableSet A := hS_meas.inter measurableSet_closedBall
  have hA_sum : ∀ ξ ∈ A, ∑ i : Fin n, xiNormSq μ (vc i * star ξ) ≤ (m₀ : ℝ) := by
    intro ξ hξ
    have hle : ∑ i : Fin n, xiNormSq μ (vc i * star ξ) + ‖ξ‖ ^ 2 ≤ (m₀ : ℝ) := hξ.1
    linarith [sq_nonneg ‖ξ‖]
  let c₂ : ℝ := c₁ / (135200 * Cξ ^ 2)
  obtain ⟨z₀, U, hU_meas, hU_ball, hU_vol, hU_sum⟩ :=
    step2_exists_good_image hCξ hρ_pos hμ hm₀_ge1 vc hA_meas Set.inter_subset_right hA_sum
      hx₀_vol
  let c₃ : ℝ := c₂ / (2 * Cξ ^ 2)
  have hc₃_eq : c₃ = Real.exp (-Real.pi - 1 / 2) / (2163200 * Cξ ^ 4) := by
    dsimp only [c₃, c₂, c₁]
    ring
  have hc₃ : 0 < c₃ := by positivity
  rw [← hc₃_eq] at hp_large ⊢
  obtain ⟨P, hP_card, hP_bd, hP_sum⟩ :=
    step3_exists_gridDiff_subset hCξ hρ_pos hp vc hU_meas hU_ball hc₃ hU_vol hU_sum hp_large
  exact ⟨m₀, hm₀, P, hP_card, hP_bd, hP_sum⟩

end Combined

end Papers.arxiv_1908_11255

end
