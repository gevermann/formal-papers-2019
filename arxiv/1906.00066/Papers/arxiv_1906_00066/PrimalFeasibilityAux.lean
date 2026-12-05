module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.Theorem6DualConsistency

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Auxiliary Lemmas for Theorem 4 (Lemmas 13–15, KKT Feasibility, and Feature Identities)

This module proves the supporting deterministic and finite-sample results for Theorem 4
(`thm:primalFeas`, `20-1143.tex:619-634`, Section 5.4.2, and Appendix B.5):

- **Empirical primal KKT feasibility (`20-1143.tex:794-799`)**: any local/unconstrained minimizer
  of `empiricalDualObj` satisfies `|empiricalExpectation (fun i ↦ i) (fun i ↦ fMat i l *
  rStar (∑ j, lam j * fMat i j) (rVec i))| ≤ ε`.
- **Population equivalence (`eqn:fairnessf`, `20-1143.tex:801-804`)** and **MSP/GEO probability
  error decomposition**.
- **Lemma 13 (`lem:fairConsistency0`, `20-1143.tex:822-828, 1959-1985`)**: Rademacher uniform
  convergence over `l1ClosedBall R` (and `(Fin m → Ω) × (Fin n → Ω)` product lift).
- **Lemma 14 (`lem:fairConsistency1`, `20-1143.tex:841-847, 1988-2007`)**: $L^1$ score-error
  contribution `(1 / η - 1) * E_{L_1}(m, δ)` in the GEO case.
- **Lemma 15 (`lem:fairConsistency2`, `20-1143.tex:848-854, 2009-2042`)**: relative Chernoff
  probability-estimation error in the GEO case (`L + 2` deviations).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### Empirical Primal KKT Feasibility (`20-1143.tex:794-799`) -/
section EmpiricalPrimalKKT

private lemma abs_add_sub_abs_le (a t : ℝ) : |a + t| - |a| ≤ |t| := by
  linarith [abs_add_le a t]

private lemma sum_abs_update_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (l : ι) (t : ℝ) :
    ∑ j : ι, |if j = l then lam l + t else lam j| - ∑ j : ι, |lam j| =
      |lam l + t| - |lam l| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single l (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ l) h)).trans
    ?_
  · simp [hj]
  · simp

/-- **Empirical KKT fairness feasibility (`20-1143.tex:794-799`)**: if `lam` is a local
minimizer of `empiricalDualObj rVec fMat ε` (`0 ≤ ε`) along every coordinate perturbation
`Function.update lam l (lam l + t)`, then the plug-in score `r*(λᵀ f_i; r_i)` satisfies
`|empiricalExpectation (fun i ↦ i) (fun i ↦ fMat i l * rStar (∑ j, lam j * fMat i j)
(rVec i))| ≤ ε` for every coordinate `l`. -/
theorem abs_empiricalExpectation_mul_rStar_le_of_local_min {n : ℕ} (_hn : 0 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (rVec : Fin n → ℝ) (hr : ∀ i, rVec i ∈ Icc 0 1)
    (fMat : Fin n → ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {S : Set (ι → ℝ)} {lam : ι → ℝ}
    (hmin : IsMinOn (empiricalDualObj rVec fMat ε) S lam)
    (hloc : ∀ l : ι, ∀ᶠ t in 𝓝 (0 : ℝ), Function.update lam l (lam l + t) ∈ S) (l : ι) :
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i)
        (fun i ↦ fMat i l * rStar (∑ j : ι, lam j * fMat i j) (rVec i))| ≤ ε := by
  let pert : ℝ → ι → ℝ := fun t ↦ Function.update lam l (lam l + t)
  let Φ : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
    dualSurrogate (∑ j : ι, pert t j * fMat i j) (rVec i)
  have hlin_deriv : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ ∑ j : ι, pert t j * fMat i j) (fMat i l) 0 := fun i ↦ by
    have heq : (fun t : ℝ ↦ ∑ j : ι, pert t j * fMat i j) =
        fun t ↦ (∑ j : ι, lam j * fMat i j) + fMat i l * t := by
      ext t
      have hterm : ∀ j : ι, pert t j * fMat i j =
          lam j * fMat i j + (if j = l then t * fMat i l else 0) := fun j ↦ by
        dsimp only [pert]
        by_cases hj : j = l
        · subst hj; simp [Function.update_self]; ring
        · simp [hj]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', mul_comm]
    rw [heq]
    exact (((hasDerivAt_id' (0 : ℝ)).const_mul (fMat i l)).const_add
      (∑ j : ι, lam j * fMat i j)).congr_deriv (by ring)
  let E := ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i)
    (fun i ↦ fMat i l * rStar (∑ j : ι, lam j * fMat i j) (rVec i))
  have hΦ_deriv : HasDerivAt Φ (-E) 0 := by
    have hpt : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ ↦
            dualSurrogate (∑ j : ι, pert t j * fMat i j) (rVec i))
          (-(fMat i l * rStar (∑ j : ι, lam j * fMat i j) (rVec i))) 0 := fun i ↦ by
      have h0 : ∑ j : ι, pert (0 : ℝ) j * fMat i j = ∑ j : ι, lam j * fMat i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [pert]
        by_cases hj : j = l
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      have hd := (hasDerivAt_dualSurrogate _ (hr i)).comp (0 : ℝ) (hlin_deriv i)
      rw [h0] at hd
      exact hd.congr_deriv (by ring)
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, dualSurrogate
        (∑ j : ι, pert t j * fMat i j) (rVec i))
        (∑ i : Fin n, -(fMat i l * rStar (∑ j : ι, lam j * fMat i j) (rVec i))) 0 :=
      HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hpt i
    refine (hsum.const_mul (n : ℝ)⁻¹).congr_deriv ?_
    simp only [E, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
      Finset.sum_neg_distrib]
    ring
  have hΦ0 : Φ 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i) := by
    dsimp only [Φ, pert]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = l
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ Φ t - Φ 0 + ε * (|lam l + t| - |lam l|) := by
    filter_upwards [hloc l] with t ht
    have hle : empiricalDualObj rVec fMat ε lam ≤ empiricalDualObj rVec fMat ε (pert t) := hmin ht
    rw [empiricalDualObj_eq_sum, empiricalDualObj_eq_sum] at hle
    have hpen := sum_abs_update_sub_eq lam l t
    have hpert_sum : ∑ j : ι, |pert t j| =
        ∑ j : ι, |if j = l then lam l + t else lam j| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [pert]
      by_cases hj : j = l
      · subst hj; simp
      · simp [hj]
    have hΦt : Φ t = (n : ℝ)⁻¹ * ∑ i : Fin n,
        dualSurrogate (∑ j : ι, pert t j * fMat i j) (rVec i) := rfl
    linarith [hΦ0, hΦt, hpert_sum,
      show ε * ∑ j : ι, |pert t j| - ε * ∑ j : ι, |lam j| =
        ε * (|lam l + t| - |lam l|) by rw [← mul_sub, hpert_sum, hpen]]
  have hslope_lim : Tendsto (slope Φ 0) (𝓝[≠] (0 : ℝ)) (𝓝 (-E)) :=
    hasDerivAt_iff_tendsto_slope.mp hΦ_deriv
  have hupper : E ≤ ε := by
    have hlim : Tendsto (slope Φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (-E)) :=
      hslope_lim.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), -ε ≤ slope Φ 0 t := by
      filter_upwards [hdiff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      have ht_pos : (0 : ℝ) < t := ht0
      have hbd : |lam l + t| - |lam l| ≤ t := (abs_add_sub_abs_le _ _).trans_eq (abs_of_pos ht_pos)
      have h0_le : 0 ≤ Φ t - Φ 0 + ε * t :=
        ht.trans (by linarith [mul_le_mul_of_nonneg_left hbd hε])
      rw [slope_def_field, sub_zero, le_div_iff₀ ht_pos]
      linarith
    linarith [ge_of_tendsto hlim hle_ev]
  have hlower : -ε ≤ E := by
    have hlim : Tendsto (slope Φ 0) (𝓝[<] (0 : ℝ)) (𝓝 (-E)) :=
      hslope_lim.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
    have hle_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope Φ 0 t ≤ ε := by
      filter_upwards [hdiff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      have ht_neg : t < (0 : ℝ) := ht0
      have hbd : |lam l + t| - |lam l| ≤ -t :=
        (abs_add_sub_abs_le _ _).trans_eq (abs_of_neg ht_neg)
      have h0_le : 0 ≤ Φ t - Φ 0 - ε * t :=
        ht.trans (by linarith [mul_le_mul_of_nonneg_left hbd hε])
      rw [slope_def_field, sub_zero, div_le_iff_of_neg ht_neg]
      linarith
    linarith [le_of_tendsto hlim hle_ev]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Global unconstrained empirical dual minimizers satisfy the empirical fairness constraints. -/
theorem abs_empiricalExpectation_mul_rStar_le_of_isMinOn {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (rVec : Fin n → ℝ) (hr : ∀ i, rVec i ∈ Icc 0 1)
    (fMat : Fin n → ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {lam : ι → ℝ}
    (hmin : IsMinOn (empiricalDualObj rVec fMat ε) Set.univ lam) (l : ι) :
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i)
        (fun i ↦ fMat i l * rStar (∑ j : ι, lam j * fMat i j) (rVec i))| ≤ ε := by
  classical
  exact abs_empiricalExpectation_mul_rStar_le_of_local_min hn rVec hr fMat hε hmin
    (fun _ ↦ Eventually.of_forall fun _ ↦ trivial) l

end EmpiricalPrimalKKT

/-! ### Population Fairness Equivalence & Probability-Error Terms (`20-1143.tex:801-838`) -/
section PopulationFairnessFeatureIds

lemma measurable_rStar_prod : Measurable (fun p : ℝ × ℝ ↦ rStar p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ rStar p.1 p.2) =
      fun p : ℝ × ℝ ↦ if p.1 = 0 then p.2 else
        (1 + p.1 - √((1 + p.1) ^ 2 - 4 * p.2 * p.1)) / (2 * p.1) := by
    ext p; exact rStar_def p.1 p.2
  rw [heq]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd ?_
  have h1 : Measurable (fun p : ℝ × ℝ ↦ 1 + p.1) := measurable_const.add measurable_fst
  have hdiscr : Measurable (fun p : ℝ × ℝ ↦ (1 + p.1) ^ 2 - 4 * p.2 * p.1) :=
    (h1.pow_const 2).sub ((measurable_const.mul measurable_snd).mul measurable_fst)
  exact ((h1.sub hdiscr.sqrt).div (measurable_const.mul measurable_fst))

private lemma abs_condMean_le_one {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE_pos : 0 < P.real E) {X : Ω → 𝒳} {r' : 𝒳 → ℝ}
    (hr' : ∀ x, |r' x| ≤ 1) :
    |condMean P E (fun ω ↦ r' (X ω))| ≤ 1 := by
  rw [condMean_def, abs_div, abs_of_pos hE_pos, div_le_one hE_pos]
  have h := norm_setIntegral_le_of_norm_le_const (μ := P) (s := E) (f := fun ω ↦ r' (X ω))
    (C := 1) (measure_lt_top P E) fun ω _ ↦ by rw [Real.norm_eq_abs]; exact hr' (X ω)
  simpa [Real.norm_eq_abs, measureReal_def] using h

private lemma integral_mspKnownA_mul_general {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [Finite 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} {A : Ω → 𝒜} (hA : Measurable A)
    {q : 𝒜 → ℝ} (hq : ∀ a, q a ≠ 0) (a : 𝒜) {r' : 𝒳 → ℝ}
    (hr'_int : Integrable (fun ω ↦ r' (X ω)) P) :
    ∫ ω, mspEmpiricalFeatureKnownA q (A ω) a * r' (X ω) ∂P =
      (P.real {ω | A ω = a} / q a) * condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) -
        condMean P Set.univ (fun ω ↦ r' (X ω)) := by
  let _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have hfeat : ∀ a' : 𝒜, mspEmpiricalFeatureKnownA q a' a =
      (if a' = a then (1 : ℝ) else 0) / q a - 1 := fun a' ↦ by
    have h := sum_mul_mspEmpiricalFeatureKnownA q hq (fun b ↦ if b = a then (1 : ℝ) else 0) a'
    have hlhs : ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) * mspEmpiricalFeatureKnownA q a' b =
        mspEmpiricalFeatureKnownA q a' a := by simp
    have hrhs : (if a' = a then (1 : ℝ) else 0) / q a' - ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) =
        (if a' = a then (1 : ℝ) else 0) / q a - 1 := by
      by_cases heq : a' = a <;> simp [heq]
    rw [hlhs, hrhs] at h; exact h
  have hAa : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have hsplit : (fun ω ↦ mspEmpiricalFeatureKnownA q (A ω) a * r' (X ω)) =
      fun ω ↦ ({ω' | A ω' = a}.indicator (fun ω' ↦ r' (X ω')) ω) / q a - r' (X ω) := by
    ext ω; rw [hfeat (A ω)]
    by_cases hω : A ω = a
    · simp [hω]; ring
    · simp [hω]
  have hint1 : Integrable (fun ω ↦ ({ω' | A ω' = a}.indicator (fun ω' ↦ r' (X ω')) ω) / q a) P :=
    (hr'_int.indicator hAa).div_const (q a)
  rw [hsplit, integral_sub hint1 hr'_int, integral_div, integral_indicator hAa, condMean_def,
    condMean_univ]
  by_cases hPa : P.real {ω | A ω = a} = 0
  · have hP0 : P {ω | A ω = a} = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hPa
    have hsi : (∫ ω in {ω | A ω = a}, r' (X ω) ∂P) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hP0]; simp
    rw [hsi, hPa]; simp
  · field_simp [hq a, hPa]

/-- Exact population equivalence for MSP (`eqn:fairnessf`, `20-1143.tex:801-804`) together with
`(eqn:fairConsistency2_0)` (`20-1143.tex:831-835`): for any `q : 𝒜 → ℝ` with `0 < q a`,
`|∫ f_a^{q}(A) r'(X) dP - (E[r'(X)|A=a] - E[r'(X)])| ≤ |P(A=a)/q(a) - 1|` whenever `|r'| ≤ 1`. -/
theorem abs_integral_mspKnownA_pHat_sub_condMean_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [Finite 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} {A : Ω → 𝒜} (hA : Measurable A)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {q : 𝒜 → ℝ} (hq_pos : ∀ a, 0 < q a)
    {r' : 𝒳 → ℝ} (hr'_meas : Measurable (fun ω ↦ r' (X ω))) (hr'_bdd : ∀ x, |r' x| ≤ 1) (a : 𝒜) :
    |(∫ ω, mspEmpiricalFeatureKnownA q (A ω) a * r' (X ω) ∂P) -
        (condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) -
          condMean P Set.univ (fun ω ↦ r' (X ω)))| ≤
      |P.real {ω | A ω = a} / q a - 1| := by
  have hr'_int : Integrable (fun ω ↦ r' (X ω)) P :=
    Integrable.of_bound hr'_meas.aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hr'_bdd (X ω))
  rw [integral_mspKnownA_mul_general P hA (fun b ↦ (hq_pos b).ne') a hr'_int]
  have hdiff : ((P.real {ω | A ω = a} / q a) * condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) -
        condMean P Set.univ (fun ω ↦ r' (X ω))) -
      (condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - condMean P Set.univ (fun ω ↦ r' (X ω))) =
      (P.real {ω | A ω = a} / q a - 1) * condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) := by
    ring
  rw [hdiff, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_condMean_le_one P (hA_pos a) hr'_bdd)

private lemma integral_geoKnownA_mul_general {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Finite 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {qY : Fin 2 → ℝ} (hqY : ∀ y, qY y ≠ 0) {qAY : 𝒜 → Fin 2 → ℝ} (hqAY : ∀ a y, qAY a y ≠ 0)
    (a : 𝒜) (y : Fin 2) {r' : 𝒳 → ℝ} (hr' : Measurable r') (hr'_bdd : ∀ x, |r' x| ≤ 1) :
    ∫ ω, geoEmpiricalFeatureKnownA qY (fun a' y' ↦ qAY a' y' / qY y')
        (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P =
      (P.real {ω | A ω = a ∧ Y ω = y} / qAY a y) *
          condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
        (P.real {ω | Y ω = y} / qY y) * condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)) := by
  let _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have hfeat : ∀ a' : 𝒜, ∀ s : ℝ,
      geoEmpiricalFeatureKnownA qY (fun a'' y'' ↦ qAY a'' y'' / qY y'') a' s (a, y) =
      (if y = 1 then s else 1 - s) * ((if a' = a then (1 : ℝ) else 0) / qAY a y - 1 / qY y) := by
    intro a' s
    have h := sum_mul_geoEmpiricalFeatureKnownA qY (fun a'' y'' ↦ qAY a'' y'' / qY y'') hqY
      (fun a'' y'' ↦ div_ne_zero (hqAY a'' y'') (hqY y''))
      (fun p : 𝒜 × Fin 2 ↦ if p = (a, y) then (1 : ℝ) else 0) a' s
    have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y) then (1 : ℝ) else 0) *
        geoEmpiricalFeatureKnownA qY (fun a'' y'' ↦ qAY a'' y'' / qY y'') a' s p =
        geoEmpiricalFeatureKnownA qY (fun a'' y'' ↦ qAY a'' y'' / qY y'') a' s (a, y) := by simp
    rw [hlhs, Fin.sum_univ_two] at h
    fin_cases y <;> by_cases ha : a' = a <;>
      simp only [ha, ↓reduceIte, Prod.ext_iff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        zero_ne_one, one_ne_zero, and_false, and_true, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero, zero_div] at h ⊢
    all_goals
      have := hqAY a 0; have := hqY 0; have := hqAY a 1; have := hqY 1
      rw [h]; field_simp; ring
  have hcY_bdd : ∀ x, |condProbY (origScore P X Y) y x| ≤ 1 := fun x ↦ by
    have hr := origScore_mem_Icc P X Y x
    fin_cases y
    · change |condProbY (origScore P X Y) 0 x| ≤ 1
      rw [condProbY_zero, abs_of_nonneg (sub_nonneg.mpr hr.2)]; linarith [hr.1]
    · change |condProbY (origScore P X Y) 1 x| ≤ 1
      rw [condProbY_one, abs_of_nonneg hr.1]; exact hr.2
  have hcY_meas : Measurable (condProbY (origScore P X Y) y) := by
    fin_cases y
    · have hc0 : condProbY (origScore P X Y) 0 = fun x ↦ 1 - origScore P X Y x :=
        funext (condProbY_zero _)
      change Measurable (condProbY (origScore P X Y) 0)
      rw [hc0]; exact measurable_const.sub (origScore_measurable P X Y)
    · have hc1 : condProbY (origScore P X Y) 1 = origScore P X Y := funext (condProbY_one _)
      change Measurable (condProbY (origScore P X Y) 1)
      rw [hc1]; exact origScore_measurable P X Y
  have hint1 : Integrable (fun ω ↦
      ((if A ω = a then (1 : ℝ) else 0) * r' (X ω) *
        condProbY (origScore P X Y) y (X ω)) / qAY a y) P := by
    refine Integrable.of_bound ?_ (1 / |qAY a y|) (ae_of_all P fun ω ↦ ?_)
    · have hm1 : Measurable (fun ω ↦ if A ω = a then (1 : ℝ) else 0) :=
        Measurable.ite (hA (measurableSet_singleton a)) measurable_const measurable_const
      exact (((hm1.mul (hr'.comp hX)).mul (hcY_meas.comp hX)).div_const _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      have h1 : |(if A ω = a then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      calc |(if A ω = a then (1 : ℝ) else 0)| * |r' (X ω)| * |condProbY (origScore P X Y) y (X ω)|
          ≤ 1 * 1 * 1 := by
            gcongr
            · exact hr'_bdd (X ω)
            · exact hcY_bdd (X ω)
        _ = 1 := by norm_num
  have hint2 : Integrable (fun ω ↦
      (r' (X ω) * condProbY (origScore P X Y) y (X ω)) / qY y) P := by
    refine Integrable.of_bound ?_ (1 / |qY y|) (ae_of_all P fun ω ↦ ?_)
    · exact (((hr'.comp hX).mul (hcY_meas.comp hX)).div_const _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_div, abs_mul]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      calc |r' (X ω)| * |condProbY (origScore P X Y) y (X ω)| ≤ 1 * 1 := by
            gcongr
            · exact hr'_bdd (X ω)
            · exact hcY_bdd (X ω)
        _ = 1 := by norm_num
  have hsplit : (fun ω ↦ geoEmpiricalFeatureKnownA qY (fun a' y' ↦ qAY a' y' / qY y')
        (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω)) =
      fun ω ↦ ((if A ω = a then (1 : ℝ) else 0) * r' (X ω) *
          condProbY (origScore P X Y) y (X ω)) / qAY a y -
        (r' (X ω) * condProbY (origScore P X Y) y (X ω)) / qY y := by
    ext ω
    rw [hfeat (A ω) (origScore P X Y (X ω))]
    fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte,
      condProbY_zero, condProbY_one] <;> ring
  have hI1 : ∫ ω, ((if A ω = a then (1 : ℝ) else 0) * r' (X ω) *
        condProbY (origScore P X Y) y (X ω)) ∂P =
      ∫ ω in {ω | A ω = a ∧ Y ω = y}, r' (X ω) ∂P := by
    have hae : (fun ω ↦ (if A ω = a then (1 : ℝ) else 0) * r' (X ω) *
          condProbY (origScore P X Y) y (X ω)) =ᵐ[P]
        fun ω ↦ ((if attr (X ω) = a then (1 : ℝ) else 0) * r' (X ω)) *
          condProbEventFun P X {ω' | Y ω' = y} (X ω) := by
      filter_upwards [hA_eq, condProbY_origScore_comp_ae_eq P hX hY y] with ω hωA hωY
      rw [show attr (X ω) = A ω from hωA, hωY]
    rw [integral_congr_ae hae]
    let g : 𝒳 → ℝ := fun x ↦ (if attr x = a then (1 : ℝ) else 0) * r' x
    have hg_meas : Measurable g :=
      (Measurable.ite (hattr (measurableSet_singleton a)) measurable_const measurable_const).mul
        hr'
    have hg_bdd : ∃ C, ∀ x, |g x| ≤ C := ⟨1, fun x ↦ by
      dsimp [g]; rw [abs_mul]; by_cases h : attr x = a <;> simp [h, hr'_bdd x]⟩
    have hY_meas : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
    rw [integral_mul_condProbEventFun_eq_setIntegral P hX hY_meas hg_meas hg_bdd]
    have heq_set : (∫ ω in {ω | Y ω = y}, g (X ω) ∂P) =
        ∫ ω in {ω | Y ω = y}, ({ω' | A ω' = a}.indicator (fun ω' ↦ r' (X ω')) ω) ∂P := by
      refine setIntegral_congr_ae hY_meas ?_
      filter_upwards [hA_eq] with ω hω _
      change (if attr (X ω) = a then (1 : ℝ) else 0) * r' (X ω) = _
      have h' : attr (X ω) = A ω := hω
      by_cases hAa : A ω = a <;> simp [h', hAa]
    have hAY_meas : MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
      (hA (measurableSet_singleton a)).inter hY_meas
    rw [heq_set, ← integral_indicator hY_meas, ← integral_indicator hAY_meas]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    by_cases h1 : Y ω = y <;> by_cases h2 : A ω = a <;> simp [h1, h2]
  have hI2 : ∫ ω, r' (X ω) * condProbY (origScore P X Y) y (X ω) ∂P =
      ∫ ω in {ω | Y ω = y}, r' (X ω) ∂P := by
    have hae : (fun ω ↦ r' (X ω) * condProbY (origScore P X Y) y (X ω)) =ᵐ[P]
        fun ω ↦ r' (X ω) * condProbEventFun P X {ω' | Y ω' = y} (X ω) := by
      filter_upwards [condProbY_origScore_comp_ae_eq P hX hY y] with ω hωY
      rw [hωY]
    rw [integral_congr_ae hae]
    exact integral_mul_condProbEventFun_eq_setIntegral P hX (hY (measurableSet_singleton y))
      hr' ⟨1, hr'_bdd⟩
  rw [hsplit, integral_sub hint1 hint2, integral_div, integral_div, hI1, hI2, condMean_def,
    condMean_def]
  by_cases hPAY : P.real {ω | A ω = a ∧ Y ω = y} = 0 <;> by_cases hPY : P.real {ω | Y ω = y} = 0
  · have h1 : P {ω | A ω = a ∧ Y ω = y} = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hPAY
    have h2 : P {ω | Y ω = y} = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hPY
    have hsi1 : (∫ ω in {ω | A ω = a ∧ Y ω = y}, r' (X ω) ∂P) = 0 := by
      rw [Measure.restrict_eq_zero.mpr h1]; simp
    have hsi2 : (∫ ω in {ω | Y ω = y}, r' (X ω) ∂P) = 0 := by
      rw [Measure.restrict_eq_zero.mpr h2]; simp
    rw [hsi1, hsi2, hPAY, hPY]; simp
  · have h1 : P {ω | A ω = a ∧ Y ω = y} = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hPAY
    have hsi1 : (∫ ω in {ω | A ω = a ∧ Y ω = y}, r' (X ω) ∂P) = 0 := by
      rw [Measure.restrict_eq_zero.mpr h1]; simp
    rw [hsi1, hPAY]; field_simp [hqY y, hPY]
  · have h2 : P {ω | Y ω = y} = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hPY
    have hsi2 : (∫ ω in {ω | Y ω = y}, r' (X ω) ∂P) = 0 := by
      rw [Measure.restrict_eq_zero.mpr h2]; simp
    rw [hsi2, hPY]; field_simp [hqAY a y, hPAY]
  · field_simp [hqAY a y, hqY y, hPAY, hPY]

/-- Deterministic probability-estimation bound (`lem:fairConsistency2`, `20-1143.tex:2014-2039`):
for any bounded measurable score `r' : 𝒳 → [-1, 1]` and positive `(qY, qAY)`,
`|∫ fHat_{a,y}(A, r(X)) r'(X) dP - (E[r'(X)|A=a,Y=y] - E[r'(X)|Y=y])| ≤
|p_{A,Y}(a,y)/q_{A,Y}(a,y) - 1| + |p_Y(y)/q_Y(y) - 1|`. -/
theorem abs_integral_geoKnownA_pHat_sub_condMean_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Finite 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {qY : Fin 2 → ℝ} (hqY_pos : ∀ y, 0 < qY y)
    {qAY : 𝒜 → Fin 2 → ℝ} (hqAY_pos : ∀ a y, 0 < qAY a y)
    (a : 𝒜) (y : Fin 2) {r' : 𝒳 → ℝ} (hr' : Measurable r') (hr'_bdd : ∀ x, |r' x| ≤ 1) :
    |(∫ ω, geoEmpiricalFeatureKnownA qY (fun a' y' ↦ qAY a' y' / qY y')
          (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P) -
        (condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
          condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)))| ≤
      |P.real {ω | A ω = a ∧ Y ω = y} / qAY a y - 1| + |P.real {ω | Y ω = y} / qY y - 1| := by
  have hY_pos : 0 < P.real {ω | Y ω = y} :=
    (hAY_pos a y).trans_le (measureReal_mono fun _ h ↦ h.2)
  rw [integral_geoKnownA_mul_general P hX hY hA hattr hA_eq (fun y' ↦ (hqY_pos y').ne')
    (fun a' y' ↦ (hqAY_pos a' y').ne') a y hr' hr'_bdd]
  have hsplit : ((P.real {ω | A ω = a ∧ Y ω = y} / qAY a y) *
        condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
      (P.real {ω | Y ω = y} / qY y) * condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω))) -
      (condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
        condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω))) =
      (P.real {ω | A ω = a ∧ Y ω = y} / qAY a y - 1) *
          condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
        (P.real {ω | Y ω = y} / qY y - 1) * condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)) := by
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_condMean_le_one P (hAY_pos a y) hr'_bdd)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_condMean_le_one P hY_pos hr'_bdd)

end PopulationFairnessFeatureIds

/-! ### Lemmas 13–15 (`lem:fairConsistency0`, `lem:fairConsistency1`, `lem:fairConsistency2`) -/
section Lemmas13To15

/-- General **Lemma 13 (`lem:fairConsistency0`, `20-1143.tex:822-828, 1959-1985`)**: uniform PAC
discrepancy bound over `l1ClosedBall R` for `{f_l(X) r*(λᵀ f(X); rEst(X)) : λ ∈ B_R}` across all
coordinates `l : ι` simultaneously (`0 < δ ≤ 1`, `|fEst x j| ≤ 1 / η - 1`). -/
theorem lem_fairConsistency0_general {Ω 𝒳 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {n : ℕ} (hn : 0 < n) {R η δ : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hη_le : (1 : ℝ) ≤ 1 / η - 1 ∨ η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {fEst : 𝒳 → ι → ℝ} (hf_meas : ∀ j, Measurable (fun x ↦ fEst x j))
    (hf_bdd : ∀ x j, |fEst x j| ≤ 1 / η - 1)
    {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst) (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    MeasurableSet {x : Fin n → Ω | ∀ l : ι,
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation x (fun ω ↦ fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))) -
          ∫ ω, fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤
        (1 / η - 1) * (4 * R * (1 / η - 1) * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card ι : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} ∧
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → Ω | ∀ l : ι,
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation x (fun ω ↦ fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))) -
          ∫ ω, fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤
        (1 / η - 1) * (4 * R * (1 / η - 1) * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card ι : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  classical
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  have hF : 0 ≤ 1 / η - 1 := by
    rcases hη_le with h | h
    · linarith
    · exact sub_nonneg.mpr (one_le_one_div hη h)
  have hL_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hL_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hδ'_pos : 0 < δ / (Fintype.card ι : ℝ) := div_pos hδ hL_pos
  have hδ'_le1 : δ / (Fintype.card ι : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (hδ1.trans hL_ge1)
  have hlog_eq : 1 / (δ / (Fintype.card ι : ℝ)) = (Fintype.card ι : ℝ) / δ := by
    field_simp [hδ.ne', hL_pos.ne']
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_mono : √(2 * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ)) ≤
      √(2 * Real.log (2 * (Fintype.card ι : ℝ) / δ) / (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hL_pos hδ) (div_le_div_of_nonneg_right (by linarith) hδ.le))
      zero_le_two) hn_pos.le)
  let B : ℝ := (1 / η - 1) * (4 * R * (1 / η - 1) *
    √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
    √(2 * Real.log (2 * (Fintype.card ι : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))
  let E : ι → Set (Fin n → Ω) := fun l ↦
    {x : Fin n → Ω |
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation x (fun ω ↦ fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))) -
          ∫ ω, fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤ B}
  have hE_meas : ∀ l : ι, MeasurableSet (E l) := fun l ↦ by
    let G : Unit → (ι → ℝ) → Ω → ℝ := fun _ lam ω ↦
      fEst (X ω) l * rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))
    have hm := measurable_sSup_empirical_sub_integral_ball (Ω_m := Unit) P (n := n) (R := R)
      (C := 1 / η - 1) G
      (fun lam ↦ by
        have hm_f : Measurable (fun p : Unit × Ω ↦ fEst (X p.2) l) :=
          ((hf_meas l).comp hX).comp measurable_snd
        have hm_lin : Measurable (fun p : Unit × Ω ↦ ∑ j : ι, lam j * fEst (X p.2) j) :=
          Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul (((hf_meas j).comp hX).comp measurable_snd)
        have hm_r : Measurable (fun p : Unit × Ω ↦ rEst (X p.2)) :=
          (hr_meas.comp hX).comp measurable_snd
        exact hm_f.mul (measurable_rStar_prod.comp (hm_lin.prodMk hm_r)))
      (fun _ ω ↦ by
        have hlip : Continuous (fun t : ℝ ↦ rStar t (rEst (X ω))) :=
          (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
            rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
            exact abs_rStar_sub_le a b (hr_mem (X ω))).continuous
        exact continuous_const.mul (hlip.comp (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply j).mul continuous_const)))
      (fun _ lam _ ω ↦ by
        dsimp only [G]
        have hq := rStar_mem_Icc (∑ j : ι, lam j * fEst (X ω) j) (hr_mem (X ω))
        have hq_abs : |rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))| ≤ 1 := by
          rw [abs_of_nonneg hq.1]; exact hq.2
        calc |fEst (X ω) l * rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))|
            = |fEst (X ω) l| * |rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))| := abs_mul _ _
          _ ≤ (1 / η - 1) * 1 := mul_le_mul (hf_bdd (X ω) l) hq_abs (abs_nonneg _) hF
          _ = 1 / η - 1 := mul_one _)
    have hm' : MeasurableSet {q : Unit × (Fin n → Ω) |
        sSup ((fun lam : ι → ℝ ↦
          |empiricalExpectation q.2 (G q.1 lam) - ∫ ω, G q.1 lam ω ∂P|) '' l1ClosedBall R) ≤ B} :=
      measurableSet_le hm measurable_const
    have hpre : E l = Prod.mk () ⁻¹' {q : Unit × (Fin n → Ω) |
        sSup ((fun lam : ι → ℝ ↦
          |empiricalExpectation q.2 (G q.1 lam) - ∫ ω, G q.1 lam ω ∂P|) '' l1ClosedBall R) ≤ B} :=
      rfl
    rw [hpre]
    exact hm'.preimage (measurable_const.prodMk measurable_id)
  have hE_prob : ∀ l : ι, 1 - δ / (Fintype.card ι : ℝ) ≤ Pn.real (E l) := fun l ↦ by
    have hpac := measureReal_empiricalSupDiscrepancy_comp_l1Ball_le_ge P hn hR hF hF hF hF
      hδ'_pos hδ'_le1 (fun ω j ↦ fEst (X ω) j) (fun ω j ↦ hf_bdd (X ω) j)
      (fun ω μ ↦ fEst (X ω) l * rStar μ (rEst (X ω)))
      (fun lam _ ↦ ((hf_meas l).comp hX).mul (measurable_rStar_prod.comp
        ((Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((hf_meas j).comp hX)).prodMk (hr_meas.comp hX))))
      (fun ω a b ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hf_bdd (X ω) l) (abs_rStar_sub_le a b (hr_mem (X ω)))
          (abs_nonneg _) hF)
      (fun ω ↦ by
        rw [abs_mul]
        have hq := rStar_mem_Icc 0 (hr_mem (X ω))
        have hq1 : |rStar 0 (rEst (X ω))| ≤ 1 := by rw [abs_of_nonneg hq.1]; exact hq.2
        exact (mul_le_mul_of_nonneg_right (hf_bdd (X ω) l) (abs_nonneg _)).trans
          (mul_le_of_le_one_right hF hq1))
      (fun lam _ ω ↦ by
        rw [abs_mul]
        have hq := rStar_mem_Icc (∑ j : ι, lam j * fEst (X ω) j) (hr_mem (X ω))
        have hq1 : |rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))| ≤ 1 := by
          rw [abs_of_nonneg hq.1]; exact hq.2
        exact (mul_le_mul_of_nonneg_right (hf_bdd (X ω) l) (abs_nonneg _)).trans
          (mul_le_of_le_one_right hF hq1))
    refine hpac.trans (measureReal_mono fun x hx ↦ ?_)
    dsimp only [E, Set.mem_ofPred_eq] at hx ⊢
    simp only [empiricalSupDiscrepancy_def, Set.image_image] at hx
    refine hx.trans ?_
    calc 4 * (1 / η - 1) * R * (1 / η - 1) *
            √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
          2 * (1 / η - 1) / √(n : ℝ) +
          (1 / η - 1) * √(2 * Real.log (1 / (δ / (Fintype.card ι : ℝ))) / (n : ℝ))
        = (1 / η - 1) * (4 * R * (1 / η - 1) *
              √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
            √(2 * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ)) := by
          rw [hlog_eq]; ring
      _ ≤ B := mul_le_mul_of_nonneg_left (by linarith [hlog_mono]) hF
  have hinter := measureReal_iInter_ge_one_sub_sum Pn E (fun _ ↦ δ / (Fintype.card ι : ℝ))
    hE_meas hE_prob
  have hsum_δ : ∑ _l : ι, δ / (Fintype.card ι : ℝ) = δ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ δ hL_pos.ne'
  have hset : {x : Fin n → Ω | ∀ l : ι,
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation x (fun ω ↦ fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))) -
          ∫ ω, fEst (X ω) l *
            rStar (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤ B} =
      ⋂ l : ι, E l := by ext x; simp [E]
  rw [hset]
  exact ⟨MeasurableSet.iInter hE_meas, by simpa only [hsum_δ] using hinter⟩

/-- **Lemma 13 (`lem:fairConsistency0`, `20-1143.tex:822-828, 1959-1985`)** for MSP over `B_R`. -/
theorem lem_fairConsistency0_msp_ball {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) {n : ℕ} (hn : 0 < n) {R η δ : ℝ} (hR : 0 ≤ R)
    (hη : 0 < η) (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatA : 𝒜 → ℝ} (hpHatA : ∀ a, pHatA a ∈ Icc η 1) {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst)
    (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    MeasurableSet {x : Fin n → Ω | ∀ l : 𝒜,
      sSup ((fun lam : 𝒜 → ℝ ↦
        |empiricalExpectation x (fun ω ↦ mspEmpiricalFeatureKnownA pHatA (attr (X ω)) l *
            rStar (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) j) (rEst (X ω))) -
          ∫ ω, mspEmpiricalFeatureKnownA pHatA (attr (X ω)) l *
            rStar (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) j)
              (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤
        (1 / η - 1) * (4 * R * (1 / η - 1) * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} ∧
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → Ω | ∀ l : 𝒜,
      sSup ((fun lam : 𝒜 → ℝ ↦
        |empiricalExpectation x (fun ω ↦ mspEmpiricalFeatureKnownA pHatA (attr (X ω)) l *
            rStar (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) j) (rEst (X ω))) -
          ∫ ω, mspEmpiricalFeatureKnownA pHatA (attr (X ω)) l *
            rStar (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) j)
              (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤
        (1 / η - 1) * (4 * R * (1 / η - 1) * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  exact lem_fairConsistency0_general P hX hn hR hη (Or.inr hη1) hδ hδ1
    (fEst := fun x a ↦ mspEmpiricalFeatureKnownA pHatA (attr x) a)
    (fun a ↦ (measurable_of_countable
      (fun a₀ : 𝒜 ↦ mspEmpiricalFeatureKnownA pHatA a₀ a)).comp hattr)
    (fun x a ↦ abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card hpHatA (attr x) a)
    hr_meas hr_mem

/-- **Lemma 13 (`lem:fairConsistency0`, `20-1143.tex:822-828`)** for MSP over `Λ₀`. -/
theorem lem_fairConsistency0_msp {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) {n : ℕ} (hn : 0 < n) {ε η δ : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatA : 𝒜 → ℝ} (hpHatA : ∀ a, pHatA a ∈ Icc η 1) {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst)
    (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → Ω | ∀ l : 𝒜,
      sSup ((fun lam : 𝒜 → ℝ ↦
        |empiricalExpectation x (fun ω ↦ mspEmpiricalFeatureKnownA pHatA (attr (X ω)) l *
            rStar (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) j) (rEst (X ω))) -
          ∫ ω, mspEmpiricalFeatureKnownA pHatA (attr (X ω)) l *
            rStar (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) j)
              (rEst (X ω)) ∂P|) '' l1ClosedBall (Real.log 2 / ε)) ≤
        (1 / η - 1) * ((4 * Real.log 2 / ε) * (1 / η - 1) *
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  have h := (lem_fairConsistency0_msp_ball P hX hattr hn
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) hη hη_card hδ hδ1 hpHatA hr_meas hr_mem).2
  simpa only [show 4 * (Real.log 2 / ε) = 4 * Real.log 2 / ε by ring] using h

private lemma measurable_geoEmpiricalFeatureKnownA_comp {𝒳 𝒜 : Type*} [MeasurableSpace 𝒳]
    [Finite 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst)
    {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpY_pos : ∀ y, 0 < pHatY y) (hpAY_pos : ∀ a y, 0 < pHatAY a y) (ay : 𝒜 × Fin 2) :
    Measurable (fun x ↦ geoEmpiricalFeatureKnownA pHatY
      (fun a y ↦ pHatAY a y / pHatY y) (attr x) (rEst x) ay) := by
  let _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  rcases ay with ⟨a, y⟩
  have heq : (fun x ↦ geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
      (attr x) (rEst x) (a, y)) =
      fun x ↦ ∑ a₀ : 𝒜, (if attr x = a₀ then (1 : ℝ) else 0) *
        ((if y = 1 then rEst x else 1 - rEst x) *
          ((if a₀ = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y)) := by
    ext x
    rw [Finset.sum_eq_single (attr x)]
    · simp only [↓reduceIte, one_mul]
      have h1 := sum_mul_geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
        (fun y' ↦ (hpY_pos y').ne')
        (fun a' y' ↦ div_ne_zero (hpAY_pos a' y').ne' (hpY_pos y').ne')
        (fun p : 𝒜 × Fin 2 ↦ if p = (a, y) then (1 : ℝ) else 0) (attr x) (rEst x)
      have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y) then (1 : ℝ) else 0) *
          geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
            (attr x) (rEst x) p =
          geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
            (attr x) (rEst x) (a, y) := by simp
      rw [hlhs, Fin.sum_univ_two] at h1
      fin_cases y <;> by_cases ha : attr x = a <;>
        simp only [ha, ↓reduceIte, Prod.ext_iff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          zero_ne_one, one_ne_zero, and_false, and_true, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_const_zero, zero_div] at h1 ⊢
      all_goals
        have := (hpAY_pos a 0).ne'; have := (hpY_pos 0).ne'
        have := (hpAY_pos a 1).ne'; have := (hpY_pos 1).ne'
        rw [h1]; field_simp; ring
    · intro a₀ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
  · exact Measurable.ite (hattr (measurableSet_singleton a₀)) measurable_const measurable_const
  · refine Measurable.mul ?_ measurable_const
    split_ifs
    · exact hr_meas
    · exact measurable_const.sub hr_meas

/-- **Lemma 13 (`lem:fairConsistency0`, `20-1143.tex:822-828`)** for GEO over `l1ClosedBall R`. -/
theorem lem_fairConsistency0_geo_ball {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) {n : ℕ} (hn : 0 < n) {R η δ : ℝ} (hR : 0 ≤ R)
    (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpAY_ge : ∀ a y, η ≤ pHatAY a y) (hpAY_le : ∀ a y, pHatAY a y ≤ pHatY y)
    (hpY_ge : ∀ y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY y) (hpY_le : ∀ y, pHatY y ≤ 1)
    {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst) (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    MeasurableSet {x : Fin n → Ω | ∀ l : 𝒜 × Fin 2,
      sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |empiricalExpectation x (fun ω ↦
            geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (attr (X ω)) (rEst (X ω)) l *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                (attr (X ω)) (rEst (X ω)) j) (rEst (X ω))) -
          ∫ ω, geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (attr (X ω)) (rEst (X ω)) l *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                (attr (X ω)) (rEst (X ω)) j) (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤
        (1 / η - 1) * (4 * R * (1 / η - 1) *
            √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} ∧
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → Ω | ∀ l : 𝒜 × Fin 2,
      sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |empiricalExpectation x (fun ω ↦
            geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (attr (X ω)) (rEst (X ω)) l *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                (attr (X ω)) (rEst (X ω)) j) (rEst (X ω))) -
          ∫ ω, geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (attr (X ω)) (rEst (X ω)) l *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                (attr (X ω)) (rEst (X ω)) j) (rEst (X ω)) ∂P|) '' l1ClosedBall R) ≤
        (1 / η - 1) * (4 * R * (1 / η - 1) *
            √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  have hpAY_pos : ∀ a y, 0 < pHatAY a y := fun a y ↦ hη.trans_le (hpAY_ge a y)
  have hpY_pos : ∀ y, 0 < pHatY y := fun y ↦ (hpAY_pos (Classical.arbitrary 𝒜) y).trans_le
    (hpAY_le _ y)
  have hη1 : η ≤ 1 := (hpAY_ge (Classical.arbitrary 𝒜) 0).trans ((hpAY_le _ 0).trans (hpY_le 0))
  exact lem_fairConsistency0_general P hX hn hR hη (Or.inr hη1) hδ hδ1
    (fEst := fun x ay ↦ geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
      (attr x) (rEst x) ay)
    (measurable_geoEmpiricalFeatureKnownA_comp hattr hr_meas hpY_pos hpAY_pos)
    (fun x ay ↦ abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη hpAY_ge hpAY_le hpY_ge hpY_le
      (attr x) (hr_mem x) ay)
    hr_meas hr_mem

/-- **Lemma 13 (`lem:fairConsistency0`, `20-1143.tex:822-828`)** for GEO over `Λ₀`. -/
theorem lem_fairConsistency0_geo {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) {n : ℕ} (hn : 0 < n) {ε η δ : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpAY_ge : ∀ a y, η ≤ pHatAY a y) (hpAY_le : ∀ a y, pHatAY a y ≤ pHatY y)
    (hpY_ge : ∀ y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY y) (hpY_le : ∀ y, pHatY y ≤ 1)
    {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst) (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → Ω | ∀ l : 𝒜 × Fin 2,
      sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |empiricalExpectation x (fun ω ↦
            geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (attr (X ω)) (rEst (X ω)) l *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                (attr (X ω)) (rEst (X ω)) j) (rEst (X ω))) -
          ∫ ω, geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (attr (X ω)) (rEst (X ω)) l *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                (attr (X ω)) (rEst (X ω)) j) (rEst (X ω)) ∂P|) ''
          l1ClosedBall (Real.log 2 / ε)) ≤
        (1 / η - 1) * ((4 * Real.log 2 / ε) * (1 / η - 1) *
            √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  have h := (lem_fairConsistency0_geo_ball P hX hattr hn
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) hη hδ hδ1 hpAY_ge hpAY_le hpY_ge hpY_le
    hr_meas hr_mem).2
  simpa only [show 4 * (Real.log 2 / ε) = 4 * Real.log 2 / ε by ring] using h

/-- Deterministic helper for **Lemma 14 (`lem:fairConsistency1`)**. -/
lemma abs_integral_geoKnownA_rHat_sub_r_mul_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A) {rHat r r' : 𝒳 → ℝ}
    (hrHat_meas : Measurable rHat) (hrHat_mem : ∀ x, rHat x ∈ Icc 0 1) (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (hr' : ∀ x, |r' x| ≤ 1) (hr'_meas : Measurable r')
    {η : ℝ} (hη : 0 < η) {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpAY_ge : ∀ a y, η ≤ pHatAY a y) (hpAY_le : ∀ a y, pHatAY a y ≤ pHatY y)
    (hpY_ge : ∀ y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY y) (hpY_le : ∀ y, pHatY y ≤ 1)
    (a : 𝒜) (y : Fin 2) :
    |(∫ ω, geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
          (A ω) (rHat (X ω)) (a, y) * r' (X ω) ∂P) -
        (∫ ω, geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
          (A ω) (r (X ω)) (a, y) * r' (X ω) ∂P)| ≤
      (1 / η - 1) * ∫ ω, |rHat (X ω) - r (X ω)| ∂P := by
  have hpAY_pos : ∀ a' y', 0 < pHatAY a' y' := fun a' y' ↦ hη.trans_le (hpAY_ge a' y')
  have hpY_pos : ∀ y', 0 < pHatY y' := fun y' ↦ (hpAY_pos a y').trans_le (hpAY_le a y')
  have hfeat_gen : ∀ y' : Fin 2, ∀ a' : 𝒜, ∀ s : ℝ,
      geoEmpiricalFeatureKnownA pHatY (fun a'' y'' ↦ pHatAY a'' y'' / pHatY y'') a' s (a, y') =
      (if y' = 1 then s else 1 - s) *
        ((if a' = a then (1 : ℝ) else 0) / pHatAY a y' - 1 / pHatY y') := by
    intro y' a' s
    have h := sum_mul_geoEmpiricalFeatureKnownA pHatY (fun a'' y'' ↦ pHatAY a'' y'' / pHatY y'')
      (fun y'' ↦ (hpY_pos y'').ne')
      (fun a'' y'' ↦ div_ne_zero (hpAY_pos a'' y'').ne' (hpY_pos y'').ne')
      (fun p : 𝒜 × Fin 2 ↦ if p = (a, y') then (1 : ℝ) else 0) a' s
    have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y') then (1 : ℝ) else 0) *
        geoEmpiricalFeatureKnownA pHatY (fun a'' y'' ↦ pHatAY a'' y'' / pHatY y'') a' s p =
        geoEmpiricalFeatureKnownA pHatY (fun a'' y'' ↦ pHatAY a'' y'' / pHatY y'')
          a' s (a, y') := by simp
    rw [hlhs, Fin.sum_univ_two] at h
    fin_cases y' <;> by_cases ha : a' = a <;>
      simp only [ha, ↓reduceIte, Prod.ext_iff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        zero_ne_one, one_ne_zero, and_false, and_true, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero, zero_div] at h ⊢
    all_goals
      have := (hpAY_pos a 0).ne'; have := (hpY_pos 0).ne'
      have := (hpAY_pos a 1).ne'; have := (hpY_pos 1).ne'
      rw [h]; field_simp; ring
  have hfeat := hfeat_gen y
  have hη1 : η ≤ 1 := (hpAY_ge a 0).trans ((hpAY_le a 0).trans (hpY_le 0))
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hc_bdd : ∀ a' : 𝒜,
      |(if a' = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y| ≤ 1 / η - 1 := by
    intro a'
    fin_cases y
    · have h' := abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη hpAY_ge hpAY_le hpY_ge hpY_le a'
        ⟨le_rfl, zero_le_one⟩ (a, 0)
      rw [hfeat_gen 0 a' 0] at h'
      simpa using h'
    · have h' := abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη hpAY_ge hpAY_le hpY_ge hpY_le a'
        ⟨zero_le_one, le_rfl⟩ (a, 1)
      rw [hfeat_gen 1 a' 1] at h'
      simpa using h'
  have hint_of : ∀ s : 𝒳 → ℝ, Measurable s → (∀ x, s x ∈ Icc 0 1) →
      Integrable (fun ω ↦ geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
        (A ω) (s (X ω)) (a, y) * r' (X ω)) P := fun s hs hs_mem ↦ by
    have heq : (fun ω ↦ geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
          (A ω) (s (X ω)) (a, y) * r' (X ω)) =
        fun ω ↦ ((if y = 1 then s (X ω) else 1 - s (X ω)) *
          ((if A ω = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y)) * r' (X ω) := by
      ext ω; rw [hfeat (A ω) (s (X ω))]
    rw [heq]
    have hm1 : Measurable (fun ω ↦ if y = 1 then s (X ω) else 1 - s (X ω)) := by
      split_ifs
      · exact hs.comp hX
      · exact measurable_const.sub (hs.comp hX)
    have hm2 : Measurable (fun ω ↦ (if A ω = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y) :=
      ((Measurable.ite (hA (measurableSet_singleton a)) measurable_const
        measurable_const).div_const _).sub_const _
    refine Integrable.of_bound ((hm1.mul hm2).mul (hr'_meas.comp hX)).aestronglyMeasurable
      (1 / η - 1) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hs1 : |if y = 1 then s (X ω) else 1 - s (X ω)| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (hs_mem (X ω)).1]; exact (hs_mem (X ω)).2
      · rw [abs_of_nonneg (sub_nonneg.mpr (hs_mem (X ω)).2)]; linarith [(hs_mem (X ω)).1]
    calc |if y = 1 then s (X ω) else 1 - s (X ω)| *
          |(if A ω = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y| * |r' (X ω)|
        ≤ 1 * (1 / η - 1) * 1 := by
          gcongr
          · exact hc_bdd (A ω)
          · exact hr' (X ω)
      _ = 1 / η - 1 := by ring
  have h1 := hint_of rHat hrHat_meas hrHat_mem
  have h2 := hint_of r hr_meas hr_mem
  have hint_l1 : Integrable (fun ω ↦ |rHat (X ω) - r (X ω)|) P :=
    Integrable.of_bound
      (continuous_abs.measurable.comp
        ((hrHat_meas.comp hX).sub (hr_meas.comp hX))).aestronglyMeasurable 2
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub_le (rHat (X ω)) 0 (r (X ω)),
          (abs_le.mpr ⟨by linarith [(hrHat_mem (X ω)).1],
            by linarith [(hrHat_mem (X ω)).2]⟩ : |rHat (X ω) - 0| ≤ 1),
          (abs_le.mpr ⟨by linarith [(hr_mem (X ω)).2],
            by linarith [(hr_mem (X ω)).1]⟩ : |0 - r (X ω)| ≤ 1)])
  have hpt : ∀ ω : Ω,
      |geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
            (A ω) (rHat (X ω)) (a, y) * r' (X ω) -
          geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
            (A ω) (r (X ω)) (a, y) * r' (X ω)| ≤
        (1 / η - 1) * |rHat (X ω) - r (X ω)| := fun ω ↦ by
    rw [hfeat (A ω) (rHat (X ω)), hfeat (A ω) (r (X ω)), ← sub_mul, ← sub_mul, abs_mul, abs_mul]
    have hs_abs : |(if y = 1 then rHat (X ω) else 1 - rHat (X ω)) -
        (if y = 1 then r (X ω) else 1 - r (X ω))| = |rHat (X ω) - r (X ω)| := by
      split_ifs
      · rfl
      · rw [show (1 - rHat (X ω)) - (1 - r (X ω)) = -(rHat (X ω) - r (X ω)) by ring, abs_neg]
    rw [hs_abs]
    calc |rHat (X ω) - r (X ω)| * |(if A ω = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y| *
          |r' (X ω)|
        ≤ |rHat (X ω) - r (X ω)| * (1 / η - 1) * 1 := by
          gcongr
          · exact hc_bdd (A ω)
          · exact hr' (X ω)
      _ = (1 / η - 1) * |rHat (X ω) - r (X ω)| := by ring
  rw [← integral_sub h1 h2]
  calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (1 / η - 1) * |rHat (X ω) - r (X ω)| ∂P :=
        integral_mono (h1.sub h2).abs (hint_l1.const_mul _) hpt
    _ = (1 / η - 1) * ∫ ω, |rHat (X ω) - r (X ω)| ∂P := integral_const_mul _ _

/-- **Lemma 14 (`lem:fairConsistency1`, `20-1143.tex:841-847, 1988-2007`)**: in the GEO case,
under truncated probability estimates bounded below by `η` and the finite-sample $L^1$ score error
bound `E_L1`, replacing `rHat` by `r` in the plug-in GEO feature expectation changes the mean by
at most `(1 / η - 1) * E_L1` with probability at least `1 - δ`. -/
theorem lem_fairConsistency1_geo {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜}
    (hA : Measurable A) {m : ℕ} {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : ∀ ω_m, Measurable (rHat ω_m)) (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {η δ E_L1 : ℝ} (hη : 0 < η) (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1)
    {Y : Ω → Fin 2} (hL1 : 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | ∫ ω, |rHat ω_m (X ω) - r (X ω)| ∂P ≤ E_L1}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω |
      ∀ (r' : 𝒳 → ℝ), Measurable r' → (∀ x, |r' x| ≤ 1) → ∀ a : 𝒜, ∀ y : Fin 2,
        |(∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
              (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
              (A ω) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P) -
            (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
              (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
              (A ω) (r (X ω)) (a, y) * r' (X ω) ∂P)| ≤
          (1 / η - 1) * E_L1} := by
  refine hL1.trans (measureReal_mono fun ω_m hω r' hr'_meas hr' a y ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hdet := abs_integral_geoKnownA_rHat_sub_r_mul_le P hX hA (hrHat_meas ω_m) (hrHat_mem ω_m)
    hr_meas hr_mem hr' hr'_meas hη
    (truncEmpiricalProbAY_ge A Y η ω_m) (fun a' y' ↦ truncEmpiricalProbAY_le_Y A Y hη.le ω_m a' y')
    (truncEmpiricalProbY_ge Y η ω_m) (fun y' ↦ truncEmpiricalProbY_le Y hη_card ω_m y') a y
  exact hdet.trans (mul_le_mul_of_nonneg_left hω hF)

/-- **Lemma 15 (`lem:fairConsistency2`, `20-1143.tex:848-854, 2009-2042`)**: in the GEO case,
with probability at least `1 - δ` for `m > (2 / η) * log(2(L + 2) / δ)`, replacing `pHat` by
true `(pAY, pY)` changes the GEO feature expectation by at most the relative Chernoff sum. -/
theorem lem_fairConsistency2_geo {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m : ℕ} {η δ : ℝ} (hη : 0 < η) (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ) < (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω |
      ∀ (r' : 𝒳 → ℝ), Measurable r' → (∀ x, |r' x| ≤ 1) → ∀ a : 𝒜, ∀ y : Fin 2,
        |(∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
              (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
              (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P) -
            (condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
              condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)))| ≤
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
              (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ))) +
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
              (√((m : ℝ) * P.real {ω | Y ω = y}) -
                √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)))} := by
  have hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y} := fun a y ↦ hη.trans_le (hAY_ge a y)
  refine (lem_chernoffRel_geo_all P hY hA hη hAY_ge hδ hδ1 hm).2.trans
    (measureReal_mono fun ω_m ⟨hAY_ω, hY_ω⟩ r' hr'_meas hr' a y ↦ ?_)
  have hdet := abs_integral_geoKnownA_pHat_sub_condMean_le P hX hY hA hattr hA_eq hAY_pos
    (fun y' ↦ lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := 𝒜))) hη)
      (truncEmpiricalProbY_ge Y η ω_m y'))
    (fun a' y' ↦ hη.trans_le (truncEmpiricalProbAY_ge A Y η ω_m a' y'))
    a y hr'_meas hr'
  exact hdet.trans (add_le_add (hAY_ω a y) (hY_ω y))

/-- Product-space `(Fin m → Ω) × (Fin n → Ω)` measurable lift of Lemma 13 (`lem:fairConsistency0`).
-/
lemma lem_fairConsistency0_prod {Ω 𝒳 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {m n : ℕ} (hn : 0 < n) {R η δ : ℝ} (hR : 0 ≤ R)
    (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {fEst : (Fin m → Ω) → 𝒳 → ι → ℝ}
    (hf_meas : ∀ l : ι, Measurable (fun p : (Fin m → Ω) × 𝒳 ↦ fEst p.1 p.2 l))
    (hf_bdd : ∀ ω_m x j, |fEst ω_m x j| ≤ 1 / η - 1)
    {rHat : (Fin m → Ω) → 𝒳 → ℝ} (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1) :
    MeasurableSet {p : (Fin m → Ω) × (Fin n → Ω) | ∀ l : ι,
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation p.2 (fun ω ↦ fEst p.1 (X ω) l *
            rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω))) -
          ∫ ω, fEst p.1 (X ω) l *
            rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω)) ∂P|) '' l1ClosedBall R) ≤
        (1 / η - 1) * (4 * R * (1 / η - 1) * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 * (Fintype.card ι : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} ∧
    1 - δ ≤ ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
      {p : (Fin m → Ω) × (Fin n → Ω) | ∀ l : ι,
        sSup ((fun lam : ι → ℝ ↦
          |empiricalExpectation p.2 (fun ω ↦ fEst p.1 (X ω) l *
              rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω))) -
            ∫ ω, fEst p.1 (X ω) l *
              rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω)) ∂P|) '' l1ClosedBall R) ≤
          (1 / η - 1) * (4 * R * (1 / η - 1) *
            √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
            √(2 * Real.log (2 * (Fintype.card ι : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  let B : ℝ := (1 / η - 1) * (4 * R * (1 / η - 1) *
    √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
    √(2 * Real.log (2 * (Fintype.card ι : ℝ) / δ) / (n : ℝ)) + 2 / √(n : ℝ))
  let E : ι → Set ((Fin m → Ω) × (Fin n → Ω)) := fun l ↦
    {p | sSup ((fun lam : ι → ℝ ↦
      |empiricalExpectation p.2 (fun ω ↦ fEst p.1 (X ω) l *
          rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω))) -
        ∫ ω, fEst p.1 (X ω) l *
          rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω)) ∂P|) '' l1ClosedBall R) ≤ B}
  have hE_meas : ∀ l : ι, MeasurableSet (E l) := fun l ↦ by
    let G : (Fin m → Ω) → (ι → ℝ) → Ω → ℝ := fun ω_m lam ω ↦
      fEst ω_m (X ω) l * rStar (∑ j : ι, lam j * fEst ω_m (X ω) j) (rHat ω_m (X ω))
    have hm := measurable_sSup_empirical_sub_integral_ball (Ω_m := Fin m → Ω) P (n := n) (R := R)
      (C := 1 / η - 1) G
      (fun lam ↦ by
        have hm_f : Measurable (fun q : (Fin m → Ω) × Ω ↦ fEst q.1 (X q.2) l) :=
          (hf_meas l).comp (measurable_fst.prodMk (hX.comp measurable_snd))
        have hm_lin : Measurable (fun q : (Fin m → Ω) × Ω ↦ ∑ j : ι, lam j * fEst q.1 (X q.2) j) :=
          Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
            ((hf_meas j).comp (measurable_fst.prodMk (hX.comp measurable_snd)))
        have hm_r : Measurable (fun q : (Fin m → Ω) × Ω ↦ rHat q.1 (X q.2)) :=
          hrHat_meas.comp (measurable_fst.prodMk (hX.comp measurable_snd))
        exact hm_f.mul (measurable_rStar_prod.comp (hm_lin.prodMk hm_r)))
      (fun ω_m ω ↦ by
        have hlip : Continuous (fun t : ℝ ↦ rStar t (rHat ω_m (X ω))) :=
          (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
            rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
            exact abs_rStar_sub_le a b (hrHat_mem ω_m (X ω))).continuous
        exact continuous_const.mul (hlip.comp (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply j).mul continuous_const)))
      (fun ω_m lam _ ω ↦ by
        dsimp only [G]
        have hq := rStar_mem_Icc (∑ j : ι, lam j * fEst ω_m (X ω) j) (hrHat_mem ω_m (X ω))
        have hq_abs : |rStar (∑ j : ι, lam j * fEst ω_m (X ω) j) (rHat ω_m (X ω))| ≤ 1 := by
          rw [abs_of_nonneg hq.1]; exact hq.2
        calc |fEst ω_m (X ω) l * rStar (∑ j : ι, lam j * fEst ω_m (X ω) j) (rHat ω_m (X ω))|
            = |fEst ω_m (X ω) l| *
                |rStar (∑ j : ι, lam j * fEst ω_m (X ω) j) (rHat ω_m (X ω))| := abs_mul _ _
          _ ≤ (1 / η - 1) * 1 := mul_le_mul (hf_bdd ω_m (X ω) l) hq_abs (abs_nonneg _) hF
          _ = 1 / η - 1 := mul_one _)
    exact measurableSet_le hm measurable_const
  have hS_meas : MeasurableSet (⋂ l : ι, E l) := MeasurableSet.iInter hE_meas
  have hS_prob : 1 - δ ≤ (Pm.prod Pn).real (⋂ l : ι, E l) := by
    refine measureReal_prod_ge_of_sections Pm Pn hS_meas (by linarith) fun ω_m ↦ ?_
    have hsec := (lem_fairConsistency0_general P hX hn hR hη (Or.inr hη1) hδ hδ1
      (fEst := fEst ω_m) (fun j ↦ (hf_meas j).comp (measurable_const.prodMk measurable_id))
      (hf_bdd ω_m) (hrHat_meas.comp (measurable_const.prodMk measurable_id))
      (hrHat_mem ω_m)).2
    have hpre : Prod.mk ω_m ⁻¹' (⋂ l : ι, E l) = {x : Fin n → Ω | ∀ l : ι,
        sSup ((fun lam : ι → ℝ ↦
          |empiricalExpectation x (fun ω ↦ fEst ω_m (X ω) l *
              rStar (∑ j : ι, lam j * fEst ω_m (X ω) j) (rHat ω_m (X ω))) -
            ∫ ω, fEst ω_m (X ω) l *
              rStar (∑ j : ι, lam j * fEst ω_m (X ω) j) (rHat ω_m (X ω)) ∂P|) '' l1ClosedBall R) ≤
          B} := by ext x; simp [E]
    rwa [hpre]
  have hset : {p : (Fin m → Ω) × (Fin n → Ω) | ∀ l : ι,
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation p.2 (fun ω ↦ fEst p.1 (X ω) l *
            rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω))) -
          ∫ ω, fEst p.1 (X ω) l *
            rStar (∑ j : ι, lam j * fEst p.1 (X ω) j) (rHat p.1 (X ω)) ∂P|) '' l1ClosedBall R) ≤
        B} = ⋂ l : ι, E l := by ext p; simp [E]
  rw [hset]
  exact ⟨hS_meas, hS_prob⟩

end Lemmas13To15

end Papers.arxiv_1906_00066
