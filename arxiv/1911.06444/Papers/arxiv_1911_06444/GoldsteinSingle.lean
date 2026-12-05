module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "Bounds to the Normal
   Approximation for Linear Recursions with Two Effects", arXiv:1911.06444v1,
   https://arxiv.org/abs/1911.06444. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_06444.Defs

import Papers.arxiv_1911_06444.SteinZeroBiasBridge
import Papers.arxiv_1911_06444.AuxiliaryBounds
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Single-Effect Normal Approximation for Hierarchical Linear Recursions (Goldstein 2004)

Unconditional formalization of Theorem 1.3 (`arXiv:1911.06444v1`, originally due to Goldstein 2004)
under standard Lean axioms. Under Conditions 1.1 and 1.2, the standardized iterates
`\widetilde{X}_n` of a single approximately linear hierarchical recursion converge geometrically to
the standard normal distribution in `1`-Wasserstein zero-bias distance, `1`-Wasserstein Gaussian
distance, and `L¹(ℝ)` CDF distance.

## Main declarations

* `Papers.arxiv_1911_06444.goldstein_single_effect_zeroBias`: geometric decay of
  `W₁(ℒ(\widetilde{X}_n), ℒ(\widetilde{X}_n*))`.
* `Papers.arxiv_1911_06444.goldstein_single_effect_wasserstein`: geometric decay of
  `W₁(ℒ(\widetilde{X}_n), N(0, 1))`.
* `Papers.arxiv_1911_06444.goldstein_single_effect_cdf`: geometric decay of
  `∫ |F_{\widetilde{X}_n}(t) - Φ(t)| dt`.

## Source correspondence

* Section 1 (`arXiv:1911.06444v1`): Condition 1.1, Condition 1.2, and Theorem 1.3.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_06444

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

section SingleEffectHelpers

private def singleUTerm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (a : ℕ → Fin k → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin k, (a n i / lambda (a n)) * stdize P (Xcopy n i) ω

private def singleRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X : ℕ → Ω → ℝ) (a : ℕ → Fin k → ℝ) (n : ℕ) : ℝ :=
  lambda (a n) * √(variance (X n) P) / √(variance (X (n + 1)) P)

private def singleGamma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Δ n ω - ∫ ω', Δ n ω' ∂P) / √(variance (X (n + 1)) P)

private def zeroBiasDist {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  (TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
    (zeroBiasMeasure (P.map (stdize P (X n))))).toReal

private lemma exists_single_threshold {k : ℕ} {a : ℕ → Fin k → ℝ} {aLim : Fin k → ℝ}
    (hlim : HasLinearLimit a aLim) :
    ∃ (N₀ : ℕ) (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ n ≥ N₀, 0 < lambda (a n) ∧ phiCoeff (a n) ≤ ρ := by
  have hlam : 0 < lambda aLim := by
    rw [lambda_def]; exact sqrt_pos.mpr (lambdaSq_pos_of_hasLinearLimit hlim)
  have htend_lam : Tendsto (fun n ↦ lambda (a n)) atTop (𝓝 (lambda aLim)) := by
    have hsum : Tendsto (fun n ↦ lambdaSq (a n)) atTop (𝓝 (lambdaSq aLim)) := by
      simp only [lambdaSq_def]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (((hasLinearLimit_iff.mp hlim).1 i).pow 2).add ih
    simp only [lambda_def]
    exact (continuous_sqrt.tendsto _).comp hsum
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (htend_lam (Ioi_mem_nhds (by linarith : (0 : ℝ) < lambda aLim)))
  have hphi_lt : phiCoeff aLim < 1 := phiCoeff_lt_one_of_hasLinearLimit hlim
  have hphi_nonneg : 0 ≤ phiCoeff aLim := by
    rw [phiCoeff_def]
    exact Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg (abs_nonneg _) 3) (by positivity)
  let ρ : ℝ := (phiCoeff aLim + 1) / 2
  have hρ_nonneg : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρ_lt_one : ρ < 1 := by dsimp only [ρ]; linarith
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (tendsto_phiCoeff_of_hasLinearLimit hlim
      (Iio_mem_nhds (by dsimp only [ρ]; linarith : phiCoeff aLim < ρ)))
  refine ⟨max N₁ N₂, ρ, hρ_nonneg, hρ_lt_one, fun n hn ↦ ⟨?_, ?_⟩⟩
  · exact hN₁ n (le_trans (le_max_left _ _) hn)
  · exact (hN₂ n (le_trans (le_max_right _ _) hn)).le

private lemma stdize_single_succ_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hXm : ∀ n, MemLp (X n) 2 P) (hΔm : ∀ n, MemLp (Δ n) 2 P)
    {n : ℕ} (hlam : lambda (a n) ≠ 0) (hσX : 0 < variance (X n) P) (ω : Ω) :
    stdize P (X (n + 1)) ω =
      singleRatio P X a n * singleUTerm P Xcopy a n ω + singleGamma P X Δ n ω := by
  have hXeq := (isApproxLinearRecursion_iff.mp hX).2.2.2.2.1 n
  have hid := (isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n
  have hXi : ∀ i, Integrable (Xcopy n i) P := fun i ↦
    ((hid i).memLp_iff (p := 2)).2 (hXm n) |>.integrable one_le_two
  have hXmean : ∀ i, ∫ ω', Xcopy n i ω' ∂P = ∫ ω', X n ω' ∂P := fun i ↦ (hid i).integral_eq
  have hXvar : ∀ i, variance (Xcopy n i) P = variance (X n) P := fun i ↦ (hid i).variance_eq
  have hXsucc_int : ∫ ω', X (n + 1) ω' ∂P =
      (∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P) + ∫ ω', Δ n ω' ∂P := by
    simp_rw [hXeq]
    rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ (hXi i).const_mul _)
      ((hΔm n).integrable one_le_two),
      integral_finsetSum Finset.univ fun i _ ↦ (hXi i).const_mul _]
    simp_rw [integral_const_mul, hXmean]
  have hσXne : √(variance (X n) P) ≠ 0 := (sqrt_pos.mpr hσX).ne'
  rw [stdize_def, hXeq ω]
  simp only [singleRatio, singleUTerm, singleGamma, stdize_def, hXsucc_int]
  simp_rw [hXmean, hXvar]
  simp only [div_eq_mul_inv]
  have hS : (∑ i : Fin k, a n i * (lambda (a n))⁻¹ *
      ((Xcopy n i ω - ∫ ω', X n ω' ∂P) * (√(variance (X n) P))⁻¹)) =
      (lambda (a n) * √(variance (X n) P))⁻¹ *
        ∑ i : Fin k, a n i * (Xcopy n i ω - ∫ ω', X n ω' ∂P) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hCX : ∑ i : Fin k, a n i * (Xcopy n i ω - ∫ ω', X n ω' ∂P) =
      (∑ i : Fin k, a n i * Xcopy n i ω) - ∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hS, hCX]
  set σn1 : ℝ := √(variance (X (n + 1)) P)
  have hcancel : lambda (a n) * √(variance (X n) P) * σn1⁻¹ *
      ((lambda (a n) * √(variance (X n) P))⁻¹ *
        ((∑ i : Fin k, a n i * Xcopy n i ω) - ∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P)) =
      ((∑ i : Fin k, a n i * Xcopy n i ω) - ∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P) * σn1⁻¹ := by
    have hprod : lambda (a n) * √(variance (X n) P) ≠ 0 := mul_ne_zero hlam hσXne
    field_simp [hprod]; simp only [mul_comm]
  rw [hcancel]; ring

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num⟩

private lemma integrable_pow_four_of_memLp4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ f ω ^ 4) P := by
  have := holderTriple_four_four_two
  have h2 : MemLp (fun ω ↦ f ω * f ω) 2 P := hf.fun_mul hf
  have hrew : (fun ω ↦ f ω ^ 4) = fun ω ↦ (f ω * f ω) * (f ω * f ω) := by ext ω; ring
  rw [hrew]; exact (h2.fun_mul h2).integrable le_rfl

private lemma integrable_abs_cube_of_memLp4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ |f ω| ^ 3) P := by
  have hf3 : MemLp f 3 P := hf.mono_exponent (by norm_num)
  simpa [Real.norm_eq_abs] using hf3.integrable_norm_rpow (by simp) (by simp)

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hf.norm
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul,
    Real.norm_eq_abs, sq_abs] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private lemma integrable_sq_mul_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω ^ 2 * |g ω|) P := by
  have := holderTriple_four_four_two
  have hf2 : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
    have heq : (fun ω ↦ f ω ^ 2) = fun ω ↦ f ω * f ω := by ext ω; ring
    rw [heq]; exact hf.fun_mul hf
  exact (hf2.fun_mul hg.norm).integrable le_rfl

private lemma integral_sq_mul_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω ^ 2 * |g ω| ∂P ≤ √(∫ ω, f ω ^ 4 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have := holderTriple_four_four_two
  have hf2 : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
    have heq : (fun ω ↦ f ω ^ 2) = fun ω ↦ f ω * f ω := by ext ω; ring
    rw [heq]; exact hf.fun_mul hf
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf2 hg.norm
  simp only [Real.norm_eq_abs] at hcs
  have h4 : (∫ ω, (f ω ^ 2) ^ 2 ∂P) = ∫ ω, f ω ^ 4 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  have h2 : (∫ ω, |g ω| ^ 2 ∂P) = ∫ ω, g ω ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ sq_abs _)
  rw [h4, h2] at hcs
  rw [← sqrt_mul (integral_nonneg fun _ ↦ by positivity)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma integral_abs_cube_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    ∫ ω, |f ω| ^ 3 ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, f ω ^ 4 ∂P) := by
  have heq : (fun ω ↦ |f ω| ^ 3) = fun ω ↦ f ω ^ 2 * |f ω| := by ext ω; rw [← sq_abs]; ring
  rw [heq, mul_comm]
  exact integral_sq_mul_abs_le hf (hf.mono_exponent (by norm_num))

private lemma stdize_fourth_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : ℕ → Ω → ℝ} {a : ℕ → Fin k → ℝ}
    {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) (n : ℕ) :
    ∫ ω, stdize P (X n) ω ^ 4 ∂P ≤
      (CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by
  have hlam_sq : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1
  obtain ⟨_, hδX2, _, _, hCX2, _, hb1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨_, _, _, _, hCX4, _, hb2⟩ := linearRecursionCond2_iff.mp hc2
  have h1mX : 0 < 1 - δX2 := by linarith
  have hint_eq : ∫ ω, stdize P (X n) ω ^ 4 ∂P =
      (∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2 := by
    have hfn : (fun ω ↦ stdize P (X n) ω ^ 4) =
        fun ω ↦ (X n ω - ∫ ω', X n ω' ∂P) ^ 4 / variance (X n) P ^ 2 := by
      ext ω; rw [stdize_def, div_pow,
        show √(variance (X n) P) ^ 4 = (√(variance (X n) P) ^ 2) ^ 2 by ring,
        sq_sqrt (variance_nonneg _ _)]
    rw [hfn, integral_div]
  have hvar_low : CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) ≤
      variance (X n) P ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) (hb1 n).2.2.1 2
    have hrew : (CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n)) ^ 2 =
        CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) := by
      rw [show 2 * n = n + n by ring, show 4 * n = 2 * n + 2 * n by ring, pow_add, pow_add]; ring
    linarith
  have hden_pos : 0 < CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) :=
    mul_pos (mul_pos (pow_pos hCX2 4) (pow_pos hlam_sq (2 * n))) (pow_pos h1mX (4 * n))
  rw [hint_eq]
  calc (∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2
      ≤ (CX4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 + δX4) ^ (4 * n)) /
          (CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n)) :=
        div_le_div₀ (by positivity) (hb2 n).2.2.1 hden_pos hvar_low
    _ = (CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by
        simp only [div_pow]; field_simp [hCX2.ne', hlam_sq.ne', h1mX.ne']

private lemma singleUTerm_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    {n : ℕ} (hlam : 0 < lambda (a n)) :
    MemLp (singleUTerm P Xcopy a n) 4 P ∧
      (∫ ω, singleUTerm P Xcopy a n ω ∂P = 0) ∧
      (∫ ω, singleUTerm P Xcopy a n ω ^ 2 ∂P = 1) ∧
      (∫ ω, singleUTerm P Xcopy a n ω ^ 4 ∂P ≤
        ((k : ℝ) * (CX4 / CX2)) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n)) ∧
      (TauCeti.wassersteinEDist 1 (P.map (singleUTerm P Xcopy a n))
          (zeroBiasMeasure (P.map (singleUTerm P Xcopy a n))) ≤
        ENNReal.ofReal (phiCoeff (a n)) *
          TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
            (zeroBiasMeasure (P.map (stdize P (X n))))) := by
  have hk2 : 2 ≤ k := (isApproxLinearRecursion_iff.mp hX).1
  have hind := (isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.1 n
  have hid := (isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n
  obtain ⟨_, hδX2, _, _, _, _, hb1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨hδX4, _, _, _, _, _, hb2⟩ := linearRecursionCond2_iff.mp hc2
  have h1mX : 0 ≤ 1 - δX2 := by linarith
  have hvarX : 0 < variance (X n) P := variance_pos_of_cond1 hc1 n
  set ξ : Fin k → Ω → ℝ := fun i ↦ stdize P (Xcopy n i)
  have hξ_id : ∀ i, IdentDistrib (ξ i) (stdize P (X n)) P P := fun i ↦
    IdentDistrib.stdize_eq (hid i)
  have hξ_mem4 : ∀ i, MemLp (ξ i) 4 P := fun i ↦
    ((hξ_id i).memLp_iff (p := 4)).2 (memLp_stdize P (hb2 n).1)
  have hξ_mem2 : ∀ i, MemLp (ξ i) 2 P := fun i ↦ (hξ_mem4 i).mono_exponent (by norm_num)
  have hξ_int : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i ↦ by
    rw [(hξ_id i).integral_eq, integral_stdize P (hb1 n).1]
  have hξ_sq : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P = 1 := fun i ↦ by
    simpa using ((hξ_id i).comp (measurable_id.pow_const 2)).integral_eq.trans
      (integral_sq_stdize P (hb1 n).1 hvarX)
  have hξ_var : ∀ i, variance (ξ i) P = 1 := fun i ↦ by
    rw [variance_eq_sub (hξ_mem2 i)]
    change (∫ ω, ξ i ω ^ 2 ∂P) - (∫ ω, ξ i ω ∂P) ^ 2 = 1
    rw [hξ_sq i, hξ_int i]; norm_num
  have hξ_indep : iIndepFun ξ P := by
    have hcomp : ξ = fun i ↦
        (fun x : ℝ ↦ (x - ∫ ω', Xcopy n i ω' ∂P) / √(variance (Xcopy n i) P)) ∘
          (Option.elim · (X n) (Xcopy n)) (some i) := by ext i ω; simp [ξ, stdize_def]
    rw [hcomp]
    exact (hind.precomp (Option.some_injective (Fin k))).comp _ fun _ ↦ by fun_prop
  have hlam_sq_ne : lambdaSq (a n) ≠ 0 := fun h0 ↦ by
    have hlam0 : lambda (a n) = 0 := by rw [lambda_def, h0, sqrt_zero]
    linarith
  set c : Fin k → ℝ := fun i ↦ a n i / lambda (a n)
  have hc_sq : ∑ i : Fin k, c i ^ 2 = 1 := by
    simp only [c, div_pow, ← Finset.sum_div, ← lambdaSq_def, lambda_sq]; exact div_self hlam_sq_ne
  have hu_eq : singleUTerm P Xcopy a n = ∑ i ∈ Finset.univ, fun ω ↦ c i * ξ i ω := by
    ext ω; simp [singleUTerm, c, ξ]
  have hu_mem4 : MemLp (singleUTerm P Xcopy a n) 4 P := by
    rw [hu_eq]
    exact Finset.sum_induction _ (fun g ↦ MemLp g 4 P) (fun _ _ h1 h2 ↦ h1.add h2)
      (by simp) (fun i _ ↦ (hξ_mem4 i).const_mul _)
  have hu_mem2 : MemLp (singleUTerm P Xcopy a n) 2 P := hu_mem4.mono_exponent (by norm_num)
  have hu_int : ∫ ω, singleUTerm P Xcopy a n ω ∂P = 0 := by
    rw [hu_eq]; simp_rw [Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ ((hξ_mem2 i).const_mul _).integrable one_le_two]
    simp [integral_const_mul, hξ_int]
  have hu_sq : ∫ ω, singleUTerm P Xcopy a n ω ^ 2 ∂P = 1 := by
    have hvar_eq :
        ∫ ω, singleUTerm P Xcopy a n ω ^ 2 ∂P = variance (singleUTerm P Xcopy a n) P := by
      rw [variance_eq_sub hu_mem2, hu_int]; simp
    have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin k)))
        fun i j ↦ IndepFun (fun ω ↦ c i * ξ i ω) (fun ω ↦ c j * ξ j ω) P := fun i _ j _ hij ↦
      (hξ_indep.indepFun hij).comp (measurable_const_mul _) (measurable_const_mul _)
    rw [hvar_eq, hu_eq, IndepFun.variance_sum (fun i _ ↦ (hξ_mem2 i).const_mul _) hpair]
    simp_rw [variance_const_mul, hξ_var, mul_one]; exact hc_sq
  have hu_fourth : ∫ ω, singleUTerm P Xcopy a n ω ^ 4 ∂P ≤
      ((k : ℝ) * (CX4 / CX2)) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by
    have hpt : ∀ ω, singleUTerm P Xcopy a n ω ^ 4 ≤
        (k : ℝ) ^ 3 * ∑ i : Fin k, c i ^ 4 * ξ i ω ^ 4 := fun ω ↦ by
      rw [singleUTerm]
      set g : Fin k → ℝ := fun i ↦ c i * ξ i ω
      have h1 : (∑ i : Fin k, g i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, g i ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℝ)) g
      have h2 : (∑ i : Fin k, g i) ^ 4 ≤ (k : ℝ) ^ 2 * (∑ i : Fin k, g i ^ 2) ^ 2 := by
        have hpow := pow_le_pow_left₀ (sq_nonneg _) h1 2
        have hrew : ((∑ i : Fin k, g i) ^ 2) ^ 2 = (∑ i : Fin k, g i) ^ 4 := by ring
        linarith [show ((k : ℝ) * ∑ i : Fin k, g i ^ 2) ^ 2 =
          (k : ℝ) ^ 2 * (∑ i : Fin k, g i ^ 2) ^ 2 by ring]
      have h3 : (∑ i : Fin k, g i ^ 2) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (g i ^ 2) ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℝ)) (fun i ↦ g i ^ 2)
      have h4 : (∑ i : Fin k, g i) ^ 4 ≤ (k : ℝ) ^ 3 * ∑ i : Fin k, g i ^ 4 := by
        have hmul : (k : ℝ) ^ 2 * (∑ i : Fin k, g i ^ 2) ^ 2 ≤
            (k : ℝ) ^ 2 * ((k : ℝ) * ∑ i : Fin k, (g i ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        have hrew : (k : ℝ) ^ 2 * ((k : ℝ) * ∑ i : Fin k, (g i ^ 2) ^ 2) =
            (k : ℝ) ^ 3 * ∑ i : Fin k, g i ^ 4 := by
          rw [show (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * (k : ℝ) by ring, mul_assoc]
          congr 2; refine Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      simpa only [g, mul_pow] using h4
    have hξ4_int : ∀ i, Integrable (fun ω ↦ ξ i ω ^ 4) P := fun i ↦
      integrable_pow_four_of_memLp4 (hξ_mem4 i)
    have hξ4_eq : ∀ i, ∫ ω, ξ i ω ^ 4 ∂P = ∫ ω, stdize P (X n) ω ^ 4 ∂P := fun i ↦
      ((hξ_id i).comp (measurable_id.pow_const 4)).integral_eq
    have hc4_le : ∑ i : Fin k, c i ^ 4 ≤ 1 := by
      have hterm : ∀ i : Fin k, c i ^ 4 ≤ c i ^ 2 := fun i ↦ by
        have hle1 : c i ^ 2 ≤ 1 := by
          rw [← hc_sq]
          exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (c m)) (Finset.mem_univ i)
        calc c i ^ 4 = c i ^ 2 * c i ^ 2 := by ring
          _ ≤ c i ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
          _ = c i ^ 2 := mul_one _
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq hc_sq
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk3_le_k4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hk2)
      calc (k : ℝ) ^ 3 = (k : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ 3 * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (pow_nonneg hk_pos.le 3)
        _ = (k : ℝ) ^ 4 := by ring
    calc ∫ ω, singleUTerm P Xcopy a n ω ^ 4 ∂P
        ≤ ∫ ω, (k : ℝ) ^ 3 * ∑ i : Fin k, c i ^ 4 * ξ i ω ^ 4 ∂P :=
          integral_mono (integrable_pow_four_of_memLp4 hu_mem4)
            ((integrable_finsetSum Finset.univ fun i _ ↦ (hξ4_int i).const_mul _).const_mul _) hpt
      _ = (k : ℝ) ^ 3 * ∑ i : Fin k, c i ^ 4 * ∫ ω, ξ i ω ^ 4 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hξ4_int i).const_mul _]
          simp_rw [integral_const_mul]
      _ = (k : ℝ) ^ 3 * ((∑ i : Fin k, c i ^ 4) * ∫ ω, stdize P (X n) ω ^ 4 ∂P) := by
          simp_rw [hξ4_eq, ← Finset.sum_mul]
      _ ≤ (k : ℝ) ^ 3 * (1 * ((CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n))) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hk_pos.le 3)
          exact mul_le_mul hc4_le (stdize_fourth_moment_bound hc1 hc2 n)
            (integral_nonneg fun _ ↦ by positivity) zero_le_one
      _ ≤ (k : ℝ) ^ 4 * ((CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hk3_le_k4 (by positivity)
      _ = ((k : ℝ) * (CX4 / CX2)) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by ring
  have hw_le : TauCeti.wassersteinEDist 1 (P.map (singleUTerm P Xcopy a n))
      (zeroBiasMeasure (P.map (singleUTerm P Xcopy a n))) ≤
      ENNReal.ofReal (phiCoeff (a n)) *
        TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
          (zeroBiasMeasure (P.map (stdize P (X n)))) := by
    have hcomb := wassersteinEDist_one_linear_comb_zeroBiasMeasure_le
      hξ_indep (fun i ↦ (hξ_mem4 i).mono_exponent (by norm_num)) hξ_int hξ_sq hc_sq
    have hsum_phi : ∑ i : Fin k, |c i| ^ 3 = phiCoeff (a n) := by
      simp only [c, abs_div, abs_of_pos hlam, div_pow, phiCoeff_def]
    have hfun_eq : (fun ω ↦ ∑ i : Fin k, c i * ξ i ω) = singleUTerm P Xcopy a n := by
      ext ω; simp [singleUTerm, c, ξ]
    rw [hfun_eq] at hcomb
    refine hcomb.trans_eq ?_
    simp_rw [fun i ↦ (hξ_id i).map_eq, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ pow_nonneg (abs_nonneg (c i)) 3, hsum_phi]
  exact ⟨hu_mem4, hu_int, hu_sq, hu_fourth, hw_le⟩

private lemma single_ratio_and_gamma_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) :
    ∃ (Cr Cγ2 Cγ4 : ℝ), 0 < Cr ∧ 0 < Cγ2 ∧ 0 < Cγ4 ∧
      (∀ n, |singleRatio P X a n - 1| ≤ Cr * ((1 - δΔ2) / (1 - δX2)) ^ n) ∧
      (∀ n, MemLp (singleGamma P X Δ n) 4 P) ∧
      (∀ n, ∫ ω, singleGamma P X Δ n ω ^ 2 ∂P ≤
        Cγ2 ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n)) ∧
      (∀ n, ∫ ω, singleGamma P X Δ n ω ^ 4 ∂P ≤
        Cγ4 ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n)) := by
  have hlam_sq : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1
  have hlam : 0 < lambda aLim := by rw [lambda_def]; exact sqrt_pos.mpr hlam_sq
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, hCX2, hCΔ2, hb1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨_, _, _, _, _, hCΔ4, hb2⟩ := linearRecursionCond2_iff.mp hc2
  obtain ⟨M, hM_pos, hM⟩ := bound_std_X_div_succ hX hc1
  have h1mX : 0 < 1 - δX2 := by linarith
  have h1mΔ : 0 < 1 - δΔ2 := by linarith
  refine ⟨CΔ2 / (CX2 * lambda aLim * (1 - δX2)), M * (CΔ2 / CX2), M * (CΔ4 / CX2),
    by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro n
    have hσ1_pos : 0 < √(variance (X (n + 1)) P) :=
      sqrt_pos.mpr (variance_pos_of_cond1 hc1 (n + 1))
    have hΔ_le : √(variance (Δ n) P) ≤ CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n := by
      refine Real.sqrt_le_iff.mpr
        ⟨mul_nonneg (mul_nonneg hCΔ2.le (pow_nonneg hlam.le n)) (pow_nonneg h1mΔ.le n), ?_⟩
      have hsq : (CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n) ^ 2 =
          CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n) := by
        rw [← lambda_pow_two_mul]; ring
      rw [hsq]; exact (hb1 n).2.2.2
    have hσ1_ge : CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1) ≤
        √(variance (X (n + 1)) P) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1)) ^ 2 =
          CX2 ^ 2 * lambdaSq aLim ^ (n + 1) * (1 - δX2) ^ (2 * (n + 1)) := by
        rw [← lambda_pow_two_mul]; ring
      rw [hsq]; exact (hb1 (n + 1)).2.2.1
    have hden_pos : 0 < CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1) :=
      mul_pos (mul_pos hCX2 (pow_pos hlam (n + 1))) (pow_pos h1mX (n + 1))
    calc |singleRatio P X a n - 1|
        = |√(variance (X (n + 1)) P) - lambda (a n) * √(variance (X n) P)| /
            √(variance (X (n + 1)) P) := by
          rw [singleRatio, div_sub_one hσ1_pos.ne', abs_div, abs_of_pos hσ1_pos, abs_sub_comm]
      _ ≤ √(variance (Δ n) P) / √(variance (X (n + 1)) P) :=
          div_le_div_of_nonneg_right
            (abs_sqrt_variance_succ_sub_le hX (fun m ↦ (hb1 m).1) (fun m ↦ (hb1 m).2.1) n)
            hσ1_pos.le
      _ ≤ (CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n) /
            (CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1)) :=
          div_le_div₀ (by positivity) hΔ_le hden_pos hσ1_ge
      _ = (CΔ2 / (CX2 * lambda aLim * (1 - δX2))) * ((1 - δΔ2) / (1 - δX2)) ^ n := by
          simp only [pow_succ, div_pow]; field_simp [hCX2.ne', hlam.ne', h1mX.ne']
  · intro n
    have heq : singleGamma P X Δ n =
        fun ω ↦ (√(variance (X (n + 1)) P))⁻¹ * (Δ n ω - ∫ ω', Δ n ω' ∂P) := by
      ext ω; rw [singleGamma, div_eq_mul_inv, mul_comm]
    rw [heq]; exact ((hb2 n).2.1.sub (memLp_const _)).const_mul _
  · intro n
    have hint_eq : ∫ ω, singleGamma P X Δ n ω ^ 2 ∂P =
        variance (Δ n) P / variance (X (n + 1)) P := by
      have hfn : (fun ω ↦ singleGamma P X Δ n ω ^ 2) =
          fun ω ↦ (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 2 / variance (X (n + 1)) P := by
        ext ω; rw [singleGamma, div_pow, sq_sqrt (variance_nonneg _ _)]
      rw [hfn, integral_div, ← variance_eq_integral (hb1 n).2.1.aemeasurable]
    have hratio_sq : variance (X n) P / variance (X (n + 1)) P ≤ M ^ 2 := by
      have hsq : (√(variance (X n) P) / √(variance (X (n + 1)) P)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (hM n) 2
      rwa [div_pow, sq_sqrt (variance_nonneg _ _), sq_sqrt (variance_nonneg _ _)] at hsq
    have hΔ_div_X : variance (Δ n) P / variance (X n) P ≤
        (CΔ2 / CX2) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n) := by
      have hden_pos : 0 < CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n) :=
        mul_pos (mul_pos (sq_pos_of_pos hCX2) (pow_pos hlam_sq n)) (pow_pos h1mX (2 * n))
      calc variance (Δ n) P / variance (X n) P
          ≤ (CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n)) /
              (CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n)) :=
            div_le_div₀ (by positivity) (hb1 n).2.2.2 hden_pos (hb1 n).2.2.1
        _ = (CΔ2 / CX2) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n) := by
            simp only [div_pow]; field_simp [hCX2.ne', hlam_sq.ne', h1mX.ne']
    calc ∫ ω, singleGamma P X Δ n ω ^ 2 ∂P
        = (variance (X n) P / variance (X (n + 1)) P) * (variance (Δ n) P / variance (X n) P) := by
          rw [hint_eq]; field_simp [(variance_pos_of_cond1 hc1 n).ne']
      _ ≤ M ^ 2 * ((CΔ2 / CX2) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n)) :=
          mul_le_mul hratio_sq hΔ_div_X (div_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
            (sq_nonneg M)
      _ = (M * (CΔ2 / CX2)) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n) := by ring
  · intro n
    have hint_eq : ∫ ω, singleGamma P X Δ n ω ^ 4 ∂P =
        (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X (n + 1)) P ^ 2 := by
      have hfn : (fun ω ↦ singleGamma P X Δ n ω ^ 4) =
          fun ω ↦ (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 / variance (X (n + 1)) P ^ 2 := by
        ext ω; rw [singleGamma, div_pow,
          show √(variance (X (n + 1)) P) ^ 4 =
              (√(variance (X (n + 1)) P) ^ 2) ^ 2 by ring,
          sq_sqrt (variance_nonneg _ _)]
      rw [hfn, integral_div]
    have hnum_nonneg : 0 ≤ ∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P :=
      integral_nonneg fun _ ↦ by positivity
    have hratio_4 : variance (X n) P ^ 2 / variance (X (n + 1)) P ^ 2 ≤ M ^ 4 := by
      have h4 : (√(variance (X n) P) / √(variance (X (n + 1)) P)) ^ 4 ≤ M ^ 4 :=
        pow_le_pow_left₀ (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (hM n) 4
      have hrew : (√(variance (X n) P) / √(variance (X (n + 1)) P)) ^ 4 =
          variance (X n) P ^ 2 / variance (X (n + 1)) P ^ 2 := by
        rw [div_pow,
          show √(variance (X n) P) ^ 4 = (√(variance (X n) P) ^ 2) ^ 2 by ring,
          show √(variance (X (n + 1)) P) ^ 4 = (√(variance (X (n + 1)) P) ^ 2) ^ 2 by ring,
          sq_sqrt (variance_nonneg _ _), sq_sqrt (variance_nonneg _ _)]
      rwa [hrew] at h4
    have hvarX_sq_low : CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) ≤
        variance (X n) P ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) (hb1 n).2.2.1 2
      have hrew : (CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n)) ^ 2 =
          CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) := by
        rw [show 2 * n = n + n by ring, show 4 * n = 2 * n + 2 * n by ring, pow_add, pow_add]; ring
      linarith
    have hΔ4_div : (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2 ≤
        (CΔ4 / CX2) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) := by
      have hden_pos : 0 < CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) :=
        mul_pos (mul_pos (pow_pos hCX2 4) (pow_pos hlam_sq (2 * n))) (pow_pos h1mX (4 * n))
      have hnum_rhs_nonneg : 0 ≤ CΔ4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δΔ4) ^ (4 * n) :=
        mul_nonneg (mul_nonneg (pow_nonneg hCΔ4.le 4) (pow_nonneg hlam_sq.le (2 * n)))
          (by rw [show 4 * n = 2 * (2 * n) by ring]; exact (even_two_mul (2 * n)).pow_nonneg _)
      calc (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2
          ≤ (CΔ4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δΔ4) ^ (4 * n)) /
              (CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n)) :=
            div_le_div₀ hnum_rhs_nonneg (hb2 n).2.2.2 hden_pos hvarX_sq_low
        _ = (CΔ4 / CX2) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) := by
            simp only [div_pow]; field_simp [hCX2.ne', hlam_sq.ne', h1mX.ne']
    calc ∫ ω, singleGamma P X Δ n ω ^ 4 ∂P
        = (variance (X n) P ^ 2 / variance (X (n + 1)) P ^ 2) *
            ((∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2) := by
          rw [hint_eq, mul_comm,
            div_mul_div_cancel₀ (sq_pos_of_pos (variance_pos_of_cond1 hc1 n)).ne']
      _ ≤ M ^ 4 * ((CΔ4 / CX2) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n)) :=
          mul_le_mul hratio_4 hΔ4_div (div_nonneg hnum_nonneg (sq_nonneg _))
            (pow_nonneg hM_pos.le 4)
      _ = (M * (CΔ4 / CX2)) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) := by ring

private lemma single_rhs3_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V Γ : Ω → ℝ} (hV4 : MemLp V 4 P) (hΓ4 : MemLp Γ 4 P) (r : ℝ) :
    Integrable (fun ω ↦
      |r ^ 3 - 1| * |V ω| ^ 3 + 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|) +
        3 * |r| * (|V ω| * Γ ω ^ 2) + |Γ ω| ^ 3) P ∧
      ∫ ω, (|r ^ 3 - 1| * |V ω| ^ 3 + 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|) +
        3 * |r| * (|V ω| * Γ ω ^ 2) + |Γ ω| ^ 3) ∂P =
        |r ^ 3 - 1| * (∫ ω, |V ω| ^ 3 ∂P) +
          3 * |r| ^ 2 * (∫ ω, V ω ^ 2 * |Γ ω| ∂P) +
          3 * |r| * (∫ ω, |V ω| * Γ ω ^ 2 ∂P) +
          ∫ ω, |Γ ω| ^ 3 ∂P := by
  have hi1 : Integrable (fun ω ↦ |r ^ 3 - 1| * |V ω| ^ 3) P :=
    (integrable_abs_cube_of_memLp4 hV4).const_mul |r ^ 3 - 1|
  have hi2 : Integrable (fun ω ↦ 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|)) P :=
    (integrable_sq_mul_abs hV4 (hΓ4.mono_exponent (by norm_num))).const_mul (3 * |r| ^ 2)
  have hi3 : Integrable (fun ω ↦ 3 * |r| * (|V ω| * Γ ω ^ 2)) P := by
    have hcomm : ∀ ω, |V ω| * Γ ω ^ 2 = Γ ω ^ 2 * |V ω| := fun ω ↦ by ring
    simp_rw [hcomm]
    exact (integrable_sq_mul_abs hΓ4 (hV4.mono_exponent (by norm_num))).const_mul (3 * |r|)
  have hi4 : Integrable (fun ω ↦ |Γ ω| ^ 3) P := integrable_abs_cube_of_memLp4 hΓ4
  refine ⟨((hi1.add hi2).add hi3).add hi4, ?_⟩
  rw [integral_add (f := fun ω ↦ |r ^ 3 - 1| * |V ω| ^ 3 + 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|) +
        3 * |r| * (|V ω| * Γ ω ^ 2)) (g := fun ω ↦ |Γ ω| ^ 3) ((hi1.add hi2).add hi3) hi4,
    integral_add (f := fun ω ↦ |r ^ 3 - 1| * |V ω| ^ 3 + 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|))
        (g := fun ω ↦ 3 * |r| * (|V ω| * Γ ω ^ 2)) (hi1.add hi2) hi3,
    integral_add (f := fun ω ↦ |r ^ 3 - 1| * |V ω| ^ 3)
        (g := fun ω ↦ 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|)) hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma single_cubic_err_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) :
    ∃ (C₀ α : ℝ), 0 ≤ C₀ ∧ 0 ≤ α ∧ α < 1 ∧
      ∀ n, 0 < lambda (a n) →
        (∫ ω, |stdize P (X (n + 1)) ω - singleUTerm P Xcopy a n ω| ∂P) +
          (1 / 2 : ℝ) *
            ∫ ω, |stdize P (X (n + 1)) ω ^ 3 - singleUTerm P Xcopy a n ω ^ 3| ∂P ≤
          C₀ * α ^ n := by
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, _, _, hb1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨hδX4, _, hphi2, hphi4, _, _, hb2⟩ := linearRecursionCond2_iff.mp hc2
  obtain ⟨Cr, Cγ2, Cγ4, hCr, hCγ2, hCγ4, hr_bnd, hΓ_mem4, hΓ2_bnd, hΓ4_bnd⟩ :=
    single_ratio_and_gamma_bounds hX hc1 hc2
  have h1mX : 0 < 1 - δX2 := by linarith
  have h1mΔ : 0 < 1 - δΔ2 := by linarith
  set q₂ : ℝ := (1 - δΔ2) / (1 - δX2)
  set p₂ : ℝ := phi2 δX2 δΔ2 δX4
  set p₄ : ℝ := phi4 δX2 δΔ4
  have hq₂_nonneg : 0 ≤ q₂ := div_nonneg h1mΔ.le h1mX.le
  have hq₂_lt_one : q₂ < 1 := (div_lt_one h1mX).mpr (by linarith)
  have hp₂_nonneg : 0 ≤ p₂ := by
    dsimp only [p₂]; rw [phi2_def]
    exact div_nonneg (mul_nonneg h1mΔ.le (pow_nonneg (by linarith) 3)) (pow_nonneg h1mX.le 4)
  have hp₄_nonneg : 0 ≤ p₄ := by dsimp only [p₄]; rw [phi4_def]; exact sq_nonneg _
  set α : ℝ := max (max q₂ p₂) p₄
  have hα_nonneg : 0 ≤ α := le_trans hp₄_nonneg (le_max_right _ _)
  have hα_lt_one : α < 1 := max_lt (max_lt hq₂_lt_one hphi2) hphi4
  have hbase_le_p₂ : q₂ * ((1 + δX4) / (1 - δX2)) ^ 2 ≤ p₂ := by
    have hge1 : 1 ≤ (1 + δX4) / (1 - δX2) := (one_le_div h1mX).mpr (by linarith)
    have hpow : ((1 + δX4) / (1 - δX2)) ^ 2 ≤ ((1 + δX4) / (1 - δX2)) ^ 3 := by
      calc ((1 + δX4) / (1 - δX2)) ^ 2 = ((1 + δX4) / (1 - δX2)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ ((1 + δX4) / (1 - δX2)) ^ 2 * ((1 + δX4) / (1 - δX2)) :=
            mul_le_mul_of_nonneg_left hge1 (sq_nonneg _)
        _ = ((1 + δX4) / (1 - δX2)) ^ 3 := by ring
    calc q₂ * ((1 + δX4) / (1 - δX2)) ^ 2
        ≤ q₂ * ((1 + δX4) / (1 - δX2)) ^ 3 := mul_le_mul_of_nonneg_left hpow hq₂_nonneg
      _ = p₂ := by
          dsimp only [p₂, q₂]; rw [phi2_def, div_pow]; field_simp [h1mX.ne']
  set CU : ℝ := (k : ℝ) * (CX4 / CX2)
  set Cr₃ : ℝ := Cr * ((1 + Cr) ^ 2 + (1 + Cr) + 1)
  set C₀ : ℝ := (Cr + Cγ2) +
    (1 / 2 : ℝ) * (Cr₃ * CU ^ 2 + 3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2 +
      3 * (1 + Cr) * Cγ4 ^ 2 + Cγ2 * Cγ4 ^ 2)
  refine ⟨C₀, α, by positivity, hα_nonneg, hα_lt_one, fun n hlam ↦ ?_⟩
  obtain ⟨hU_mem4, _, hU_sq, hU_fourth, _⟩ := singleUTerm_properties hX hc1 hc2 hlam
  have hW_mem4 : MemLp (stdize P (X (n + 1))) 4 P := memLp_stdize P (hb2 (n + 1)).1
  have hU_mem2 : MemLp (singleUTerm P Xcopy a n) 2 P := hU_mem4.mono_exponent (by norm_num)
  have hΓ_mem2 : MemLp (singleGamma P X Δ n) 2 P := (hΓ_mem4 n).mono_exponent (by norm_num)
  set W : Ω → ℝ := stdize P (X (n + 1))
  set V : Ω → ℝ := singleUTerm P Xcopy a n
  set Γ : Ω → ℝ := singleGamma P X Δ n
  set r : ℝ := singleRatio P X a n
  have hdecomp : ∀ ω, W ω = r * V ω + Γ ω := fun ω ↦
    stdize_single_succ_eq P hX (fun m ↦ (hb1 m).1) (fun m ↦ (hb1 m).2.1) hlam.ne'
      (variance_pos_of_cond1 hc1 n) ω
  have hr1 : |r - 1| ≤ Cr * q₂ ^ n := hr_bnd n
  have hr_abs : |r| ≤ 1 + Cr := by
    have hq1 : q₂ ^ n ≤ 1 := pow_le_one₀ hq₂_nonneg hq₂_lt_one.le
    have h1 : |r - 1| ≤ Cr := hr1.trans (by simpa using mul_le_mul_of_nonneg_left hq1 hCr.le)
    have htri : |r| ≤ |r - 1| + 1 := by
      simpa [sub_add_cancel] using abs_add_le (r - 1) 1
    linarith
  have hr3 : |r ^ 3 - 1| ≤ Cr₃ * q₂ ^ n := by
    have hid : r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by ring
    have hpoly : |r ^ 2 + r + 1| ≤ (1 + Cr) ^ 2 + (1 + Cr) + 1 := by
      calc |r ^ 2 + r + 1| ≤ |r ^ 2 + r| + 1 := by simpa using abs_add_le (r ^ 2 + r) 1
        _ ≤ |r ^ 2| + |r| + 1 := by linarith [abs_add_le (r ^ 2) r]
        _ = |r| ^ 2 + |r| + 1 := by rw [abs_pow]
        _ ≤ (1 + Cr) ^ 2 + (1 + Cr) + 1 := by nlinarith [abs_nonneg r]
    rw [hid, abs_mul]
    calc |r - 1| * |r ^ 2 + r + 1| ≤ (Cr * q₂ ^ n) * ((1 + Cr) ^ 2 + (1 + Cr) + 1) :=
          mul_le_mul hr1 hpoly (abs_nonneg _) (by positivity)
      _ = Cr₃ * q₂ ^ n := by dsimp only [Cr₃]; ring
  have hΓ2_sqrt : √(∫ ω, Γ ω ^ 2 ∂P) ≤ Cγ2 * q₂ ^ n := by
    calc √(∫ ω, Γ ω ^ 2 ∂P) ≤ √(Cγ2 ^ 2 * q₂ ^ (2 * n)) := Real.sqrt_le_sqrt (hΓ2_bnd n)
      _ = Cγ2 * q₂ ^ n := by
          rw [show Cγ2 ^ 2 * q₂ ^ (2 * n) = (Cγ2 * q₂ ^ n) ^ 2 by rw [mul_pow, ← pow_mul]; ring,
            sqrt_sq (by positivity)]
  have hV4_sqrt : √(∫ ω, V ω ^ 4 ∂P) ≤ CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n) := by
    calc √(∫ ω, V ω ^ 4 ∂P)
        ≤ √(CU ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n)) := Real.sqrt_le_sqrt hU_fourth
      _ = CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n) := by
          have hrew : CU ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) =
              (CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n)) ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ring
          rw [hrew, sqrt_sq (by positivity)]
  have hΓ4_sqrt : √(∫ ω, Γ ω ^ 4 ∂P) ≤ Cγ4 ^ 2 * p₄ ^ n := by
    have h4eq : ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) = p₄ ^ (2 * n) := by
      dsimp only [p₄]; rw [phi4_def, ← pow_mul]; ring
    calc √(∫ ω, Γ ω ^ 4 ∂P)
        ≤ √(Cγ4 ^ 4 * p₄ ^ (2 * n)) := Real.sqrt_le_sqrt (by rw [← h4eq]; exact hΓ4_bnd n)
      _ = Cγ4 ^ 2 * p₄ ^ n := by
          have hrew : Cγ4 ^ 4 * p₄ ^ (2 * n) = (Cγ4 ^ 2 * p₄ ^ n) ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ring
          rw [hrew, sqrt_sq (by positivity)]
  have hq_α : q₂ ^ n ≤ α ^ n :=
    pow_le_pow_left₀ hq₂_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)) n
  have hbase_α : (q₂ * ((1 + δX4) / (1 - δX2)) ^ 2) ^ n ≤ α ^ n :=
    pow_le_pow_left₀ (by positivity)
      (hbase_le_p₂.trans (le_trans (le_max_right _ _) (le_max_left _ _))) n
  have hp₄_α : p₄ ^ n ≤ α ^ n := pow_le_pow_left₀ hp₄_nonneg (le_max_right _ _) n
  have hdiff1_le : ∫ ω, |W ω - V ω| ∂P ≤ (Cr + Cγ2) * α ^ n := by
    have hpt : ∀ ω, |W ω - V ω| ≤ |r - 1| * |V ω| + |Γ ω| := fun ω ↦ by
      have heq : W ω - V ω = (r - 1) * V ω + Γ ω := by rw [hdecomp ω]; ring
      rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_mul])
    have hV1 : ∫ ω, |V ω| ∂P ≤ 1 := by
      calc ∫ ω, |V ω| ∂P ≤ √(∫ ω, V ω ^ 2 ∂P) := integral_abs_le_sqrt_integral_sq hU_mem2
        _ = 1 := by rw [hU_sq, sqrt_one]
    have hΓ1 : ∫ ω, |Γ ω| ∂P ≤ Cγ2 * q₂ ^ n :=
      (integral_abs_le_sqrt_integral_sq hΓ_mem2).trans hΓ2_sqrt
    have hiV : Integrable (fun ω ↦ |r - 1| * |V ω|) P := by
      simpa [Real.norm_eq_abs] using (hU_mem2.integrable one_le_two).norm.const_mul |r - 1|
    have hiΓ : Integrable (fun ω ↦ |Γ ω|) P := by
      simpa [Real.norm_eq_abs] using (hΓ_mem2.integrable one_le_two).norm
    calc ∫ ω, |W ω - V ω| ∂P
        ≤ ∫ ω, (|r - 1| * |V ω| + |Γ ω|) ∂P :=
          integral_mono (((hW_mem4.mono_exponent (by norm_num)).integrable one_le_two).sub
            (hU_mem2.integrable one_le_two)).norm (hiV.add hiΓ) hpt
      _ = |r - 1| * (∫ ω, |V ω| ∂P) + ∫ ω, |Γ ω| ∂P := by
          rw [integral_add hiV hiΓ, integral_const_mul]
      _ ≤ (Cr * q₂ ^ n) * 1 + Cγ2 * q₂ ^ n :=
          add_le_add (mul_le_mul hr1 hV1 (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)) hΓ1
      _ = (Cr + Cγ2) * q₂ ^ n := by ring
      _ ≤ (Cr + Cγ2) * α ^ n := mul_le_mul_of_nonneg_left hq_α (by positivity)
  have hpt3 : ∀ ω, |W ω ^ 3 - V ω ^ 3| ≤
      |r ^ 3 - 1| * |V ω| ^ 3 + 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|) +
        3 * |r| * (|V ω| * Γ ω ^ 2) + |Γ ω| ^ 3 := fun ω ↦ by
    have hid : W ω ^ 3 - V ω ^ 3 =
        (r ^ 3 - 1) * V ω ^ 3 + 3 * r ^ 2 * V ω ^ 2 * Γ ω + 3 * r * V ω * Γ ω ^ 2 + Γ ω ^ 3 := by
      rw [hdecomp ω]; ring
    rw [hid]
    have h1 := abs_add_le ((r ^ 3 - 1) * V ω ^ 3 + 3 * r ^ 2 * V ω ^ 2 * Γ ω +
      3 * r * V ω * Γ ω ^ 2) (Γ ω ^ 3)
    have h2 := abs_add_le ((r ^ 3 - 1) * V ω ^ 3 + 3 * r ^ 2 * V ω ^ 2 * Γ ω)
      (3 * r * V ω * Γ ω ^ 2)
    have h3 := abs_add_le ((r ^ 3 - 1) * V ω ^ 3) (3 * r ^ 2 * V ω ^ 2 * Γ ω)
    have ha1 : |(r ^ 3 - 1) * V ω ^ 3| = |r ^ 3 - 1| * |V ω| ^ 3 := by rw [abs_mul, abs_pow]
    have ha2 : |3 * r ^ 2 * V ω ^ 2 * Γ ω| = 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|) := by
      simp only [abs_mul, abs_pow, sq_abs, abs_of_pos (by positivity : (0 : ℝ) < 3)]; ring
    have ha3 : |3 * r * V ω * Γ ω ^ 2| = 3 * |r| * (|V ω| * Γ ω ^ 2) := by
      simp only [abs_mul, abs_pow, sq_abs, abs_of_pos (by positivity : (0 : ℝ) < 3)]; ring
    have ha4 : |Γ ω ^ 3| = |Γ ω| ^ 3 := abs_pow _ 3
    linarith
  obtain ⟨hrhs3_int, hsplit⟩ := single_rhs3_integral hU_mem4 (hΓ_mem4 n) r
  have hlhs3_int : Integrable (fun ω ↦ |W ω ^ 3 - V ω ^ 3|) P := by
    have hW_cube : Integrable (fun ω ↦ W ω ^ 3) P :=
      (integrable_abs_cube_of_memLp4 hW_mem4).mono'
        (hW_mem4.aestronglyMeasurable.pow 3) (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
    have hV_cube : Integrable (fun ω ↦ V ω ^ 3) P :=
      (integrable_abs_cube_of_memLp4 hU_mem4).mono'
        (hU_mem4.aestronglyMeasurable.pow 3) (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
    exact (hW_cube.sub hV_cube).norm
  have hV3_le : ∫ ω, |V ω| ^ 3 ∂P ≤ CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n) := by
    calc ∫ ω, |V ω| ^ 3 ∂P
        ≤ √(∫ ω, V ω ^ 2 ∂P) * √(∫ ω, V ω ^ 4 ∂P) := integral_abs_cube_le hU_mem4
      _ ≤ 1 * (CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n)) := by rw [hU_sq, sqrt_one]; gcongr
      _ = CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n) := one_mul _
  have hV2Γ_le : ∫ ω, V ω ^ 2 * |Γ ω| ∂P ≤
      (CU ^ 2 * Cγ2) * (q₂ * ((1 + δX4) / (1 - δX2)) ^ 2) ^ n := by
    calc ∫ ω, V ω ^ 2 * |Γ ω| ∂P
        ≤ √(∫ ω, V ω ^ 4 ∂P) * √(∫ ω, Γ ω ^ 2 ∂P) := integral_sq_mul_abs_le hU_mem4 hΓ_mem2
      _ ≤ (CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n)) * (Cγ2 * q₂ ^ n) :=
          mul_le_mul hV4_sqrt hΓ2_sqrt (sqrt_nonneg _) (by positivity)
      _ = (CU ^ 2 * Cγ2) * (q₂ * ((1 + δX4) / (1 - δX2)) ^ 2) ^ n := by
          simp only [mul_pow, ← pow_mul]; ring
  have hVΓ2_le : ∫ ω, |V ω| * Γ ω ^ 2 ∂P ≤ Cγ4 ^ 2 * p₄ ^ n := by
    have hcomm : ∀ ω, |V ω| * Γ ω ^ 2 = Γ ω ^ 2 * |V ω| := fun ω ↦ by ring
    simp_rw [hcomm]
    calc ∫ ω, Γ ω ^ 2 * |V ω| ∂P
        ≤ √(∫ ω, Γ ω ^ 4 ∂P) * √(∫ ω, V ω ^ 2 ∂P) := integral_sq_mul_abs_le (hΓ_mem4 n) hU_mem2
      _ ≤ (Cγ4 ^ 2 * p₄ ^ n) * 1 := by rw [hU_sq, sqrt_one]; gcongr
      _ = Cγ4 ^ 2 * p₄ ^ n := mul_one _
  have hΓ3_le : ∫ ω, |Γ ω| ^ 3 ∂P ≤ (Cγ2 * Cγ4 ^ 2) * p₄ ^ n := by
    have hq1 : q₂ ^ n ≤ 1 := pow_le_one₀ hq₂_nonneg hq₂_lt_one.le
    calc ∫ ω, |Γ ω| ^ 3 ∂P
        ≤ √(∫ ω, Γ ω ^ 2 ∂P) * √(∫ ω, Γ ω ^ 4 ∂P) := integral_abs_cube_le (hΓ_mem4 n)
      _ ≤ (Cγ2 * q₂ ^ n) * (Cγ4 ^ 2 * p₄ ^ n) :=
          mul_le_mul hΓ2_sqrt hΓ4_sqrt (sqrt_nonneg _) (by positivity)
      _ ≤ (Cγ2 * 1) * (Cγ4 ^ 2 * p₄ ^ n) := by gcongr
      _ = (Cγ2 * Cγ4 ^ 2) * p₄ ^ n := by ring
  have hdiff3_le : ∫ ω, |W ω ^ 3 - V ω ^ 3| ∂P ≤
      (Cr₃ * CU ^ 2 + 3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2 +
        3 * (1 + Cr) * Cγ4 ^ 2 + Cγ2 * Cγ4 ^ 2) * α ^ n := by
    have ht1 : |r ^ 3 - 1| * (∫ ω, |V ω| ^ 3 ∂P) ≤ (Cr₃ * CU ^ 2) * α ^ n := by
      calc |r ^ 3 - 1| * (∫ ω, |V ω| ^ 3 ∂P)
          ≤ (Cr₃ * q₂ ^ n) * (CU ^ 2 * ((1 + δX4) / (1 - δX2)) ^ (2 * n)) :=
            mul_le_mul hr3 hV3_le (integral_nonneg fun _ ↦ by positivity) (by positivity)
        _ = (Cr₃ * CU ^ 2) * (q₂ * ((1 + δX4) / (1 - δX2)) ^ 2) ^ n := by
            simp only [mul_pow, ← pow_mul]; ring
        _ ≤ (Cr₃ * CU ^ 2) * α ^ n := mul_le_mul_of_nonneg_left hbase_α (by positivity)
    have ht2 : 3 * |r| ^ 2 * (∫ ω, V ω ^ 2 * |Γ ω| ∂P) ≤
        (3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2) * α ^ n := by
      calc 3 * |r| ^ 2 * (∫ ω, V ω ^ 2 * |Γ ω| ∂P)
          ≤ (3 * (1 + Cr) ^ 2) * ((CU ^ 2 * Cγ2) * (q₂ * ((1 + δX4) / (1 - δX2)) ^ 2) ^ n) :=
            mul_le_mul (by gcongr) hV2Γ_le
              (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by positivity)
        _ = (3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2) * (q₂ * ((1 + δX4) / (1 - δX2)) ^ 2) ^ n := by ring
        _ ≤ (3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2) * α ^ n :=
            mul_le_mul_of_nonneg_left hbase_α (by positivity)
    have ht3 : 3 * |r| * (∫ ω, |V ω| * Γ ω ^ 2 ∂P) ≤ (3 * (1 + Cr) * Cγ4 ^ 2) * α ^ n := by
      calc 3 * |r| * (∫ ω, |V ω| * Γ ω ^ 2 ∂P)
          ≤ (3 * (1 + Cr)) * (Cγ4 ^ 2 * p₄ ^ n) :=
            mul_le_mul (by gcongr) hVΓ2_le
              (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by positivity)
        _ = (3 * (1 + Cr) * Cγ4 ^ 2) * p₄ ^ n := by ring
        _ ≤ (3 * (1 + Cr) * Cγ4 ^ 2) * α ^ n := mul_le_mul_of_nonneg_left hp₄_α (by positivity)
    have ht4 : ∫ ω, |Γ ω| ^ 3 ∂P ≤ (Cγ2 * Cγ4 ^ 2) * α ^ n :=
      hΓ3_le.trans (mul_le_mul_of_nonneg_left hp₄_α (by positivity))
    calc ∫ ω, |W ω ^ 3 - V ω ^ 3| ∂P
        ≤ ∫ ω, (|r ^ 3 - 1| * |V ω| ^ 3 + 3 * |r| ^ 2 * (V ω ^ 2 * |Γ ω|) +
            3 * |r| * (|V ω| * Γ ω ^ 2) + |Γ ω| ^ 3) ∂P :=
          integral_mono hlhs3_int hrhs3_int hpt3
      _ = |r ^ 3 - 1| * (∫ ω, |V ω| ^ 3 ∂P) + 3 * |r| ^ 2 * (∫ ω, V ω ^ 2 * |Γ ω| ∂P) +
            3 * |r| * (∫ ω, |V ω| * Γ ω ^ 2 ∂P) + ∫ ω, |Γ ω| ^ 3 ∂P := hsplit
      _ ≤ (Cr₃ * CU ^ 2) * α ^ n + (3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2) * α ^ n +
            (3 * (1 + Cr) * Cγ4 ^ 2) * α ^ n + (Cγ2 * Cγ4 ^ 2) * α ^ n := by linarith
      _ = (Cr₃ * CU ^ 2 + 3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2 +
            3 * (1 + Cr) * Cγ4 ^ 2 + Cγ2 * Cγ4 ^ 2) * α ^ n := by ring
  dsimp only [C₀]
  calc (∫ ω, |W ω - V ω| ∂P) + (1 / 2 : ℝ) * ∫ ω, |W ω ^ 3 - V ω ^ 3| ∂P
      ≤ (Cr + Cγ2) * α ^ n + (1 / 2 : ℝ) *
          ((Cr₃ * CU ^ 2 + 3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2 +
            3 * (1 + Cr) * Cγ4 ^ 2 + Cγ2 * Cγ4 ^ 2) * α ^ n) := by gcongr
    _ = ((Cr + Cγ2) + (1 / 2 : ℝ) *
          (Cr₃ * CU ^ 2 + 3 * (1 + Cr) ^ 2 * CU ^ 2 * Cγ2 +
            3 * (1 + Cr) * Cγ4 ^ 2 + Cγ2 * Cγ4 ^ 2)) * α ^ n := by ring

private lemma wassersteinEDist_stdize_zeroBias_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {X : ℕ → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) (n : ℕ) :
    TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
      (zeroBiasMeasure (P.map (stdize P (X n)))) ≠ ⊤ := by
  have hXm2 : MemLp (X n) 2 P := (linearRecursionCond1_iff.mp hc1).2.2.2.2.2.2 n |>.1
  have hXm4 : MemLp (X n) 4 P := (linearRecursionCond2_iff.mp hc2).2.2.2.2.2.2 n |>.1
  have hstd3 : MemLp (stdize P (X n)) 3 P :=
    (memLp_stdize P hXm4).mono_exponent (by norm_num)
  let μ : Measure ℝ := P.map (stdize P (X n))
  have _ : IsProbabilityMeasure μ :=
    ⟨by
      dsimp only [μ]
      rw [Measure.map_apply_of_aemeasurable hstd3.aemeasurable MeasurableSet.univ]
      simp⟩
  have hμ3 : MemLp id 3 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hstd3.aemeasurable).mpr hstd3
  have hμ2 : MemLp id 2 μ := hμ3.mono_exponent (by norm_num)
  have hμm : ∫ x, x ∂μ = 0 := by
    dsimp only [μ]; rw [integral_map hstd3.aemeasurable (by fun_prop)]; exact integral_stdize P hXm2
  have hμv : ∫ x, x ^ 2 ∂μ = 1 := by
    dsimp only [μ]; rw [integral_map hstd3.aemeasurable (by fun_prop)]
    exact integral_sq_stdize P hXm2 (variance_pos_of_cond1 hc1 n)
  have _ : IsProbabilityMeasure (zeroBiasMeasure μ) :=
    isProbabilityMeasure_zeroBiasMeasure hμ2 hμm (by rw [hμv]; positivity)
  have hfin1 : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ ↦ |x|) ν → TauCeti.HasFiniteMoment 1 ν := fun {ν} _ hint ↦ by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm (by fun_prop) measurable_edist_right.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [eDist_eq_eNorm_sub])).mp (memLp_one_iff_integrable.mpr hint)
  have h3abs : Integrable (fun x : ℝ ↦ |x| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using hμ3.integrable_norm_rpow (by simp) (by simp)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hfin1 (hμ2.integrable one_le_two).norm)).mp
      (hfin1 (by simpa using integrable_abs_pow_zeroBiasMeasure (m := 1) h3abs))

end SingleEffectHelpers

section MainTheorems

/-- **Goldstein's Single-Effect Zero-Bias Bound (`arXiv:1911.06444v1`, Theorem 1.3)**:
under Conditions 1.1 and 1.2, the `1`-Wasserstein distance between `ℒ(\widetilde{X}_n)` and its
zero-bias transform `ℒ(\widetilde{X}_n*)` decays geometrically. -/
theorem goldstein_single_effect_zeroBias
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) :
    ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
          (zeroBiasMeasure (P.map (stdize P (X n)))) ≤
        ENNReal.ofReal (C * γ ^ n) := by
  obtain ⟨hlim, _, _, _, _, _, hb1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨_, _, _, _, _, _, hb2⟩ := linearRecursionCond2_iff.mp hc2
  obtain ⟨N₀, ρ, hρ0, hρ1, hN₀⟩ := exists_single_threshold hlim
  obtain ⟨C₀, α, hC₀, hα0, hα1, herr⟩ := single_cubic_err_bound hX hc1 hc2
  have hstep : ∀ n ≥ N₀,
      zeroBiasDist P X (n + 1) ≤ ρ * zeroBiasDist P X n + C₀ * α ^ n := by
    intro n hn
    obtain ⟨hlam, hphi_le⟩ := hN₀ n hn
    obtain ⟨hU_mem4, hU_int, hU_sq, _, hU_zb⟩ := singleUTerm_properties hX hc1 hc2 hlam
    have hcub := wassersteinEDist_one_zeroBiasMeasure_cubic_perturbation
      ((memLp_stdize P (hb2 (n + 1)).1).mono_exponent (by norm_num))
      (hU_mem4.mono_exponent (by norm_num))
      (integral_stdize P (hb1 (n + 1)).1)
      (integral_sq_stdize P (hb1 (n + 1)).1 (variance_pos_of_cond1 hc1 (n + 1)))
      hU_int hU_sq
    have hfin_n := wassersteinEDist_stdize_zeroBias_ne_top hc1 hc2 n
    have hfin_n1 := wassersteinEDist_stdize_zeroBias_ne_top hc1 hc2 (n + 1)
    have hrhs_nn : 0 ≤ ρ * zeroBiasDist P X n + C₀ * α ^ n :=
      add_nonneg (mul_nonneg hρ0 ENNReal.toReal_nonneg) (mul_nonneg hC₀ (pow_nonneg hα0 n))
    have hcomb : ENNReal.ofReal (zeroBiasDist P X (n + 1)) ≤
        ENNReal.ofReal (ρ * zeroBiasDist P X n + C₀ * α ^ n) := by
      rw [zeroBiasDist, ENNReal.ofReal_toReal hfin_n1]
      calc TauCeti.wassersteinEDist 1 (P.map (stdize P (X (n + 1))))
              (zeroBiasMeasure (P.map (stdize P (X (n + 1)))))
          ≤ TauCeti.wassersteinEDist 1 (P.map (singleUTerm P Xcopy a n))
                (zeroBiasMeasure (P.map (singleUTerm P Xcopy a n))) +
              ENNReal.ofReal ((∫ ω, |stdize P (X (n + 1)) ω - singleUTerm P Xcopy a n ω| ∂P) +
                (1 / 2 : ℝ) *
                  ∫ ω, |stdize P (X (n + 1)) ω ^ 3 - singleUTerm P Xcopy a n ω ^ 3| ∂P) := hcub
        _ ≤ ENNReal.ofReal (phiCoeff (a n)) *
                TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
                  (zeroBiasMeasure (P.map (stdize P (X n)))) +
              ENNReal.ofReal (C₀ * α ^ n) :=
            add_le_add hU_zb (ENNReal.ofReal_le_ofReal (herr n hlam))
        _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (zeroBiasDist P X n) +
              ENNReal.ofReal (C₀ * α ^ n) := by
            gcongr; rw [zeroBiasDist, ENNReal.ofReal_toReal hfin_n]
        _ = ENNReal.ofReal (ρ * zeroBiasDist P X n + C₀ * α ^ n) := by
            have hzb_nn : 0 ≤ zeroBiasDist P X n := ENNReal.toReal_nonneg
            rw [← ENNReal.ofReal_mul hρ0,
              ← ENNReal.ofReal_add (mul_nonneg hρ0 hzb_nn)
                (mul_nonneg hC₀ (pow_nonneg hα0 n))]
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hcomb
  obtain ⟨C, hC_pos, γ, hγ, hbnd⟩ := geometric_recurrence_bound (d := zeroBiasDist P X)
    (fun _ ↦ ENNReal.toReal_nonneg) hρ0 hρ1 hα0 hα1 hC₀ hstep
  refine ⟨C, hC_pos, γ, hγ, fun n ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (wassersteinEDist_stdize_zeroBias_ne_top hc1 hc2 n)]
  exact ENNReal.ofReal_le_ofReal (hbnd n)

/-- **Goldstein's Single-Effect `1`-Wasserstein Normal Approximation (`arXiv:1911.06444v1`,
Theorem 1.3)**: under Conditions 1.1 and 1.2, `W₁(ℒ(\widetilde{X}_n), N(0, 1)) ≤ C γ^n`. -/
theorem goldstein_single_effect_wasserstein
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) :
    ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      TauCeti.wassersteinEDist 1 (P.map (stdize P (X n))) (gaussianReal 0 1) ≤
        ENNReal.ofReal (C * γ ^ n) := by
  obtain ⟨_, _, _, _, _, _, hb1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨C₀, hC₀_pos, γ, hγ, hzb⟩ := goldstein_single_effect_zeroBias hX hc1 hc2
  refine ⟨2 * C₀, by positivity, γ, hγ, fun n ↦ ?_⟩
  have hXm2 : MemLp (X n) 2 P := (hb1 n).1
  have hstd2 : MemLp (stdize P (X n)) 2 P := memLp_stdize P hXm2
  let μ : Measure ℝ := P.map (stdize P (X n))
  have _ : IsProbabilityMeasure μ :=
    ⟨by
      dsimp only [μ]
      rw [Measure.map_apply_of_aemeasurable hstd2.aemeasurable MeasurableSet.univ]
      simp⟩
  have hμ2 : MemLp id 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hstd2.aemeasurable).mpr hstd2
  have hμm : ∫ x, x ∂μ = 0 := by
    dsimp only [μ]; rw [integral_map hstd2.aemeasurable (by fun_prop)]; exact integral_stdize P hXm2
  have hμv : ∫ x, x ^ 2 ∂μ = 1 := by
    dsimp only [μ]; rw [integral_map hstd2.aemeasurable (by fun_prop)]
    exact integral_sq_stdize P hXm2 (variance_pos_of_cond1 hc1 n)
  calc TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)
      ≤ 2 * TauCeti.wassersteinEDist 1 μ (zeroBiasMeasure μ) :=
        wassersteinEDist_one_gaussianReal_zero_one_le_two_mul_zeroBiasMeasure hμ2 hμm hμv
    _ ≤ 2 * ENNReal.ofReal (C₀ * γ ^ n) := by gcongr; exact hzb n
    _ = ENNReal.ofReal ((2 * C₀) * γ ^ n) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring

/-- **Goldstein's Single-Effect `L¹` CDF Bound (`arXiv:1911.06444v1`, Theorem 1.3)**:
under Conditions 1.1 and 1.2, `∫ t, |F_{\widetilde{X}_n}(t) - Φ(t)| dt ≤ C γ^n`. -/
theorem goldstein_single_effect_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) :
    ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ∫ t, |cdf (P.map (stdize P (X n))) t - cdf (gaussianReal 0 1) t| ≤ C * γ ^ n := by
  obtain ⟨_, _, _, _, _, _, hb1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨C, hC_pos, γ, hγ, hw⟩ := goldstein_single_effect_wasserstein hX hc1 hc2
  refine ⟨C, hC_pos, γ, hγ, fun n ↦ ?_⟩
  have hmeas : AEMeasurable (stdize P (X n)) P :=
    (aestronglyMeasurable_stdize P (hb1 n).1.aemeasurable).aemeasurable
  have _ : IsProbabilityMeasure (P.map (stdize P (X n))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ]; simp⟩
  exact integral_abs_cdf_sub_le_of_wassersteinEDist_one_le
    (mul_nonneg hC_pos.le (pow_nonneg hγ.1.le n)) (hw n)

end MainTheorems

end Papers.arxiv_1911_06444
