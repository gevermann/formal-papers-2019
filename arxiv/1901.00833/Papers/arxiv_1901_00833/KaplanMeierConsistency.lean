module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_00833.KaplanMeierWeights

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import PaperLib.Statistics.Survival.KaplanMeier.Duhamel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Nelson–Aalen and Kaplan–Meier Consistency under Independent Right Censoring

Density-free population cumulative-hazard and uncensored-subdistribution integral representations,
uniform almost-sure consistency of the Nelson–Aalen cumulative-hazard estimator, and Wang's uniform
almost-sure consistency of the Kaplan–Meier survival estimator on $(-\infty, M]$ for every horizon
$M \in \mathrm{posObsSet}(P, Q)$ in Lean under standard Lean axioms, supporting the censored
two-sample energy-distance and kernel-mean-embedding tests of `arXiv:1901.00833v1`.

## Main declarations

- `Papers.arxiv_1901_00833.nullSingletonClass_map_censoredTime`: atomlessness of the observed-time
  law $\min(T, C)$ under independent atomless failure and censoring laws.
- `Papers.arxiv_1901_00833.integral_Iic_inv_survivalFun_eq_cumHazardFun`: density-free identity
  $\int_{(-\infty, x]} S_P(t)^{-1}\,\mathrm{d}P(t) = \Lambda_P(x)$ whenever $S_P(x) > 0$.
- `Papers.arxiv_1901_00833.uncensoredSubdist_eq_setIntegral_survivalFun`: density-free identity
  $F_1(x) = \int_{(-\infty, x]} S_Q(t)\,\mathrm{d}P(t)$ under independent atomless right censoring.
- `Papers.arxiv_1901_00833.tendsto_sSup_abs_nelsonAalen_sub_cumHazardFun_ae`,
  `Papers.arxiv_1901_00833.tendsto_nelsonAalen_ae`: uniform almost-sure consistency on
  $(-\infty, M]$ and pointwise almost-sure consistency of the Nelson–Aalen estimator for
  $M, x \in \mathrm{posObsSet}(P, Q)$.
- `Papers.arxiv_1901_00833.tendsto_sSup_abs_kaplanMeier_sub_survivalFun_ae`,
  `Papers.arxiv_1901_00833.tendsto_kaplanMeier_ae`: Wang uniform almost-sure consistency on
  $(-\infty, M]$ and pointwise almost-sure consistency of the Kaplan–Meier estimator for
  $M, x \in \mathrm{posObsSet}(P, Q)$.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`):
- Section 5.1, line 860 and Section 5.3.2, lines 1331–1356: atomlessness of the censored
  observation law under continuous distributions and uniform consistency of the Nelson–Aalen and
  Kaplan–Meier estimators below the right endpoint $\tau_{P, Q}$
  (`nullSingletonClass_map_censoredTime`, `integral_Iic_inv_survivalFun_eq_cumHazardFun`,
  `uncensoredSubdist_eq_setIntegral_survivalFun`,
  `tendsto_sSup_abs_nelsonAalen_sub_cumHazardFun_ae`, `tendsto_nelsonAalen_ae`,
  `tendsto_sSup_abs_kaplanMeier_sub_survivalFun_ae`, `tendsto_kaplanMeier_ae`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### Uniform Nelson–Aalen and Kaplan–Meier Consistency -/

section UniformConsistency

/-- Under independent atomless failure and censoring laws, `min(T, C)` has an atomless law. -/
theorem nullSingletonClass_map_censoredTime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hTC : IndepFun T C μ) (hT : HasLaw T P μ) (hC : HasLaw C Q μ) :
    NullSingletonClass (μ.map (censoredTime T C)) := by
  let _ : IsProbabilityMeasure P := hT.isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := hC.isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (μ.map (censoredTime T C)) :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_censoredTime hT.aemeasurable hC.aemeasurable)).mpr inferInstance
  refine ⟨fun x ↦ (continuousAt_survivalFun_iff (μ.map (censoredTime T C)) x).mp ?_⟩
  rw [funext (survivalFun_map_censoredTime_eq_mul hTC hT hC)]
  exact ((continuous_survivalFun_of_noAtoms P).mul
    (continuous_survivalFun_of_noAtoms Q)).continuousAt

private lemma ae_pairwise_censoredTime_ne {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    ∀ᵐ ω ∂μ, Pairwise fun i j : ℕ ↦ censoredTime (T i) (C i) ω ≠ censoredTime (T j) (C j) ω := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
  let mmin : ℝ × ℝ → ℝ := fun p ↦ min p.1 p.2
  have hmmin : Measurable mmin := measurable_fst.min measurable_snd
  let H : Measure ℝ := (P.prod Q).map mmin
  have hZ_eq : ∀ i, censoredTime (T i) (C i) = fun ω ↦ mmin (T i ω, C i ω) := fun i ↦ by
    ext ω; simp [mmin]
  have hZ_law : ∀ i, HasLaw (censoredTime (T i) (C i)) H μ := fun i ↦ by
    rw [hZ_eq i]
    exact (hasLaw_map hmmin.aemeasurable).fun_comp ((hTC i).hasLaw_prod (hT i) (hC i))
  have _ : NullSingletonClass H :=
    (hZ_law 0).map_eq ▸ nullSingletonClass_map_censoredTime (hTC 0) (hT 0) (hC 0)
  unfold Pairwise; rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ hne ↦ False.elim (hne hij)
  · have hind : IndepFun (censoredTime (T i) (C i)) (censoredTime (T j) (C j)) μ := by
      rw [hZ_eq i, hZ_eq j]; exact (hpair hij).comp hmmin hmmin
    have hprod := hind.hasLaw_prod (hZ_law i) (hZ_law j)
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hzero : μ {ω | censoredTime (T i) (C i) ω = censoredTime (T j) (C j) ω} = 0 := by
      rw [hprod.measure_eq (p := fun p : ℝ × ℝ ↦ p.1 = p.2) hdiag, Measure.prod_apply hdiag]
      simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from
        fun x ↦ by ext y; simp [eq_comm]]
      simp [measure_singleton]
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ω hω _ using hω

/-- Cumulative-hazard integral identity without Lebesgue density assumptions: for any atomless
probability measure `P` and threshold `x` with `0 < survivalFun P x`,
$\int_{(-\infty, x]} S_P(t)^{-1}\,\mathrm{d}P(t) = \Lambda_P(x)$. -/
theorem integral_Iic_inv_survivalFun_eq_cumHazardFun (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] {x : ℝ} (hx : 0 < survivalFun P x) :
    (∫ t in Set.Iic x, (survivalFun P t)⁻¹ ∂P) = cumHazardFun P x := by
  let u₀ := cdf P x
  have hu₀_nn : 0 ≤ u₀ := cdf_nonneg P x
  have hu₀_lt : u₀ < 1 := survivalFun_pos_iff_cdf_lt_one.mp hx
  have hsub : Set.Iic x ⊆ cdf P ⁻¹' Set.Iic u₀ := fun t ht ↦ monotone_cdf P ht
  have hIcc : Set.Iic u₀ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 u₀ := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu₀_lt.le⟩⟩
  have hP_pre : P (cdf P ⁻¹' Set.Iic u₀) = ENNReal.ofReal u₀ := by
    rw [← Measure.map_apply (monotone_cdf P).measurable measurableSet_Iic,
      Measure.cdf_map_eq_volume_restrict P, Measure.restrict_apply measurableSet_Iic, hIcc,
      Real.volume_Icc, sub_zero]
  have hdiff : P ((cdf P ⁻¹' Set.Iic u₀) \ Set.Iic x) = 0 := by
    rw [measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top P _), hP_pre,
      ofReal_cdf P x, tsub_self]
  let g : ℝ → ℝ := (Set.Iic u₀).indicator fun u ↦ (1 - u)⁻¹
  have hg_meas : Measurable g :=
    ((measurable_const.sub measurable_id).inv).indicator measurableSet_Iic
  have hae : (Set.Iic x).indicator (fun t ↦ (survivalFun P t)⁻¹) =ᵐ[P] fun t ↦ g (cdf P t) := by
    filter_upwards [compl_mem_ae_iff.mpr hdiff] with t ht
    by_cases htx : t ≤ x
    · dsimp [g]
      rw [Set.indicator_of_mem htx, Set.indicator_of_mem (monotone_cdf P htx), survivalFun_def]
    · have hnot : ¬(cdf P t ≤ u₀) := fun htu ↦ ht ⟨htu, htx⟩
      dsimp [g]; rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem hnot]
  rw [← integral_indicator measurableSet_Iic, integral_congr_ae hae,
    ← integral_map (monotone_cdf P).measurable.aemeasurable hg_meas.aestronglyMeasurable,
    Measure.cdf_map_eq_volume_restrict P, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hIcc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu₀_nn]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u)⁻¹) (Set.uIcc 0 u₀) := by
    rw [Set.uIcc_of_le hu₀_nn]
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun u hu h0 ↦ by
      simp only [Pi.sub_apply, id_eq] at h0; linarith [hu.2, hu₀_lt]
  have hderiv : ∀ u ∈ Set.uIcc 0 u₀,
      HasDerivAt (fun s ↦ -Real.log (1 - s)) ((1 - u)⁻¹) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hu₀_nn] at hu
    have hd := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log
      (by simp only [Pi.sub_apply, id_eq]; linarith [hu.2, hu₀_lt])
    have hdneg : HasDerivAt (fun s ↦ -Real.log (1 - s)) (-((0 - 1) / (1 - u))) u := hd.neg
    convert hdneg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    cumHazardFun_def, survivalFun_def]
  simp [u₀]

/-- Density-free representation of `uncensoredSubdist` under independent atomless censoring:
$F_1(x) = \int_{(-\infty, x]} S_Q(t)\,\mathrm{d}P(t)$. -/
theorem uncensoredSubdist_eq_setIntegral_survivalFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass Q] (hTC : IndepFun T C μ) (hT : HasLaw T P μ) (hC : HasLaw C Q μ)
    (x : ℝ) :
    uncensoredSubdist T C μ x = ∫ t in Set.Iic x, survivalFun Q t ∂P := by
  let _ : IsProbabilityMeasure P := hT.isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := hC.isProbabilityMeasure_iff.mp inferInstance
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ x ∧ p.1 ≤ p.2}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_fst measurable_snd)
  have h1 : uncensoredSubdist T C μ x = (P.prod Q).real A := by
    rw [uncensoredSubdist_eq_measureReal_le]
    exact (hTC.hasLaw_prod hT hC).measureReal_eq hA
  rw [h1, ← integral_indicator_one hA,
    integral_prod (A.indicator (1 : ℝ × ℝ → ℝ)) ((integrable_const (1 : ℝ)).indicator hA),
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases htx : t ≤ x
  · rw [Set.indicator_of_mem htx]; dsimp only
    have hinner : (fun c : ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ) (t, c)) =
        (Set.Ici t).indicator (1 : ℝ → ℝ) := by ext c; by_cases htc : t ≤ c <;> simp [A, htx, htc]
    have hsing := measureReal_singleton_eq_sub_survivalFun Q t
    have hQ0 : Q.real {t} = 0 := by simp [measureReal_def, measure_singleton]
    rw [hinner, integral_indicator_one measurableSet_Ici]; linarith
  · rw [Set.indicator_of_notMem htx]; convert integral_zero ℝ ℝ using 2 with c; simp [A, htx]

private lemma tendsto_sup_atRisk_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hTm : ∀ i, Measurable (T i)) (hCm : ∀ i, Measurable (C i))
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ sSup (Set.range fun u : ℝ ↦
      |(atRiskCount (fun i : Fin (m + 1) ↦ censoredTime (T i) (C i) ω) u : ℝ) /
          ((m + 1 : ℕ) : ℝ) -
        survivalFun P u * survivalFun Q u|)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
  let Y : ℕ → Ω → ℝ := fun i ↦ Neg.neg ∘ censoredTime (T i) (C i)
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ (measurable_censoredTime (hTm i) (hCm i)).neg
  let H : Measure ℝ := μ.map (censoredTime (T 0) (C 0))
  have _ : IsProbabilityMeasure H :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_censoredTime (hTm 0) (hCm 0)).aemeasurable).mpr inferInstance
  have _ : NullSingletonClass H := nullSingletonClass_map_censoredTime (hTC 0) (hT 0) (hC 0)
  let HN : Measure ℝ := H.map Neg.neg
  have _ : IsProbabilityMeasure HN :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hm : Measurable fun p : ℝ × ℝ ↦ min p.1 p.2 := measurable_fst.min measurable_snd
  have hZ_eq : ∀ i, censoredTime (T i) (C i) = fun ω ↦ min (T i ω) (C i ω) := fun i ↦ by ext ω; simp
  have hLaw : ∀ k, HasLaw (censoredTime (T k) (C k))
      ((P.prod Q).map fun p : ℝ × ℝ ↦ min p.1 p.2) μ := fun k ↦ by
    rw [hZ_eq k]; exact (hasLaw_map hm.aemeasurable).fun_comp ((hTC k).hasLaw_prod (hT k) (hC k))
  have hYmap : ∀ i, μ.map (Y i) = HN := fun i ↦ by
    dsimp [HN, Y]; rw [← Measure.map_map measurable_neg (measurable_censoredTime (hTm i) (hCm i)),
      (hLaw i).map_eq.trans (hLaw 0).map_eq.symm]
  have hYind : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ := fun i j hij ↦ by
    dsimp
    have hY_eq : ∀ k, Y k = ((fun p : ℝ × ℝ ↦ -min p.1 p.2) ∘ fun ω ↦ (T k ω, C k ω)) :=
      fun k ↦ by ext ω; simp [Y]
    rw [hY_eq i, hY_eq j]; exact (hpair hij).comp hm.neg hm.neg
  have hcdf_HN : ∀ u : ℝ, cdf HN (-u) = survivalFun P u * survivalFun Q u := fun u ↦ by
    have hsing := measureReal_singleton_eq_sub_survivalFun H u
    have hH0 : H.real {u} = 0 := by simp [measureReal_def, measure_singleton]
    rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic,
      show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-u) = Set.Ici u by ext z; simp,
      show H.real (Set.Ici u) = survivalFun H u by linarith,
      survivalFun_map_censoredTime_eq_mul (hTC 0) (hT 0) (hC 0) u]
  have hemp_eq : ∀ (ω : Ω) (m : ℕ) (u : ℝ),
      empiricalCdf (fun i ↦ Y i ω) m (-u) =
        (atRiskCount (fun i : Fin (m + 1) ↦ censoredTime (T i) (C i) ω) u : ℝ) /
          ((m + 1 : ℕ) : ℝ) := fun ω m u ↦ by
    rw [empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_apply, Fintype.card_fin,
      atRiskCount_def, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [Y]; rw [Set.indicator_apply, censoredTime_apply]
    simp only [Set.mem_Iic, Pi.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases h : u ≤ min (T i ω) (C i ω)
    · rw [ite_eq_left h, ite_eq_left (show -min (T i ω) (C i ω) ≤ -u by linarith)]
    · rw [ite_eq_right h, ite_eq_right (show ¬(-min (T i ω) (C i ω) ≤ -u) by linarith)]
  filter_upwards [tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hYm hYmap hYind] with ω hω
  refine hω.congr fun m ↦ ?_; congr 1; ext v; simp only [Set.mem_range]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨-u, ?_⟩⟩
  · have h1 := hemp_eq ω m (-t); have h2 := hcdf_HN (-t)
    rw [neg_neg] at h1 h2; rw [← h1, ← h2]; exact ht
  · rw [hemp_eq ω m u, hcdf_HN u]; exact hu

private lemma tendsto_sup_cumEvent_Iic_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass Q] (M : ℝ)
    (hTm : ∀ i, Measurable (T i)) (hCm : ∀ i, Measurable (C i))
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ u ≤ M,
      |(cumEventCount (fun i : Fin (m + 1) ↦ censoredTime (T i) (C i) ω)
          (fun i : Fin (m + 1) ↦ eventIndicator (T i) (C i) ω) u : ℝ) / ((m + 1 : ℕ) : ℝ) -
        ∫ t in Set.Iic u, survivalFun Q t ∂P| < ε := by
  let φM : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 ∧ p.1 ≤ M then p.1 else M + 1
  have hφM : Measurable φM :=
    Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_fst measurable_const)) measurable_fst measurable_const
  let U : ℕ → Ω → ℝ := fun i ↦ φM ∘ (fun ω ↦ (T i ω, C i ω))
  have hUm : ∀ i, Measurable (U i) := fun i ↦ hφM.comp ((hTm i).prodMk (hCm i))
  let HU : Measure ℝ := (P.prod Q).map φM
  have hU_law : ∀ i, HasLaw (U i) HU μ := fun i ↦
    (hasLaw_map hφM.aemeasurable).comp ((hTC i).hasLaw_prod (hT i) (hC i))
  have _ : IsProbabilityMeasure HU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hUmap : ∀ i, μ.map (U i) = HU := fun i ↦ (hU_law i).map_eq
  have hU_le_iff : ∀ (i : ℕ) (ω : Ω) {u : ℝ}, u ≤ M →
      (U i ω ≤ u ↔ censoredTime (T i) (C i) ω ≤ u ∧ eventIndicator (T i) (C i) ω = true) :=
    fun i ω {u} huM ↦ by
      dsimp [U, φM]; simp only [censoredTime_apply, eventIndicator_apply, decide_eq_true_eq]
      split_ifs with hc
      · rw [min_eq_left hc.1]; exact ⟨fun h ↦ ⟨h, hc.1⟩, fun h ↦ h.1⟩
      · exact ⟨fun h ↦ by linarith,
          fun ⟨h1, h2⟩ ↦ False.elim (hc ⟨h2, (min_eq_left h2 ▸ h1).trans huM⟩)⟩
  have hcdf_HU : ∀ u ≤ M, cdf HU u = ∫ t in Set.Iic u, survivalFun Q t ∂P := fun u huM ↦ by
    rw [cdf_eq_real, ← hUmap 0, map_measureReal_apply (hUm 0) measurableSet_Iic,
      ← uncensoredSubdist_eq_setIntegral_survivalFun (hTC 0) (hT 0) (hC 0) u, uncensoredSubdist_def]
    congr 1; ext ω; exact hU_le_iff 0 ω huM
  filter_upwards [tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hUm hUmap
    (fun i j hij ↦ (hpair hij).comp hφM hφM)] with ω hω ε hε
  filter_upwards [hω.eventually (gt_mem_nhds hε)] with m hm u huM
  have hemp : empiricalCdf (fun i ↦ U i ω) m u =
      (cumEventCount (fun i : Fin (m + 1) ↦ censoredTime (T i) (C i) ω)
        (fun i : Fin (m + 1) ↦ eventIndicator (T i) (C i) ω) u : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_apply, Fintype.card_fin,
      cumEventCount_def, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Set.indicator_apply]
    simp only [Set.mem_Iic, Pi.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases h : U i ω ≤ u
    · rw [ite_eq_left h, ite_eq_left ((hU_le_iff i ω huM).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h ((hU_le_iff i ω huM).mpr hc))]
  have hbdd : (2 : ℝ) ∈ upperBounds
      (Set.range fun t : ℝ ↦ |empiricalCdf (fun i ↦ U i ω) m t - cdf HU t|) := by
    rintro _ ⟨t, rfl⟩; rw [empiricalCdf_eq_empiricalCdfOfFintype]
    exact abs_sub_le_iff.mpr
      ⟨by linarith [empiricalCdfOfFintype_le_one (fun i : Fin (m + 1) ↦ U i ω) t, cdf_nonneg HU t],
       by linarith [empiricalCdfOfFintype_nonneg (fun i : Fin (m + 1) ↦ U i ω) t, cdf_le_one HU t]⟩
  rw [← hemp, ← hcdf_HU u huM]; exact (le_csSup ⟨2, hbdd⟩ ⟨u, rfl⟩).trans_lt hm

private lemma setOf_survivalFun_mul_lt_eq_Ioi (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [NullSingletonClass P] [NullSingletonClass Q]
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ a : ℝ, {u : ℝ | survivalFun P u * survivalFun Q u < c} = Set.Ioi a := by
  let S : ℝ → ℝ := fun u ↦ survivalFun P u * survivalFun Q u
  have hS_cont : Continuous S :=
    (continuous_survivalFun_of_noAtoms P).mul (continuous_survivalFun_of_noAtoms Q)
  have hS_anti : Antitone S := fun u v huv ↦
    mul_le_mul (antitone_survivalFun P huv) (antitone_survivalFun Q huv)
      (survivalFun_nonneg Q v) (survivalFun_nonneg P u)
  let U : Set ℝ := {u : ℝ | S u < c}
  have hU_ne : U.Nonempty :=
    ((show Tendsto S atTop (𝓝 0) by
      simpa [S] using (tendsto_survivalFun_atTop P).mul (tendsto_survivalFun_atTop Q)).eventually
      (gt_mem_nhds hc0)).exists
  obtain ⟨B, hB⟩ := ((show Tendsto S atBot (𝓝 1) by
    simpa [S] using (tendsto_survivalFun_atBot P).mul (tendsto_survivalFun_atBot Q)).eventually
      (lt_mem_nhds hc1)).exists
  have hU_bdd : BddBelow U := ⟨B, fun u hu ↦ le_of_not_gt fun huB ↦
    (hB.trans_le (hS_anti huB.le)).not_gt hu⟩
  let a := sInf U
  have hSa_ge : c ≤ S a := by_contra fun hlt ↦ by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt hS_cont continuous_const) a (lt_of_not_ge hlt)
    exact (by linarith : ¬(a ≤ a - δ / 2)) (csInf_le hU_bdd (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)))
  refine ⟨a, Set.ext fun u ↦ ⟨fun hu ↦
    lt_of_le_of_ne (csInf_le hU_bdd hu) fun heq ↦ hu.not_ge (heq ▸ hSa_ge), fun hau ↦ ?_⟩⟩
  obtain ⟨v, hvU, hvu⟩ := exists_lt_of_csInf_lt hU_ne hau
  exact (hS_anti hvu.le).trans_lt hvU

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
    show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (a - b)) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    (by linarith [Real.add_one_le_exp (a - b)])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one).trans (one_mul _).le

private lemma integrable_finsetSum_aux {α : Type*} {ν : Measure ℝ} (s : Finset α)
    {f : α → ℝ → ℝ} (hf : ∀ r ∈ s, Integrable (f r) ν) :
    Integrable (fun u ↦ ∑ r ∈ s, f r u) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma bddAbove_image_abs_nelsonAalen_sub_cumHazardFun {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (δ : ι → Bool) (P : Measure ℝ) {M : ℝ} (hM : 0 < survivalFun P M) :
    BddAbove ((fun x : ℝ ↦ |nelsonAalen X δ x - cumHazardFun P x|) '' Set.Iic M) := by
  refine ⟨nelsonAalen X δ M + cumHazardFun P M, ?_⟩; rintro _ ⟨x, hxM, rfl⟩
  have hΛ_le : cumHazardFun P x ≤ cumHazardFun P M := by
    rw [cumHazardFun_def, cumHazardFun_def, neg_le_neg_iff]
    exact Real.log_le_log hM (antitone_survivalFun P hxM)
  exact abs_sub_le_iff.mpr
    ⟨by linarith [monotone_nelsonAalen X δ hxM, cumHazardFun_nonneg P x, cumHazardFun_nonneg P M],
     by linarith [nelsonAalen_nonneg X δ x, nelsonAalen_nonneg X δ M, hΛ_le]⟩

private lemma bddAbove_range_abs_atRisk_sub {m : ℕ} (Zm : Fin (m + 1) → ℝ)
    (P Q : Measure ℝ) :
    BddAbove (Set.range fun u : ℝ ↦
      |(atRiskCount Zm u : ℝ) / ((m + 1 : ℕ) : ℝ) - survivalFun P u * survivalFun Q u|) := by
  refine ⟨2, ?_⟩; rintro _ ⟨v, rfl⟩
  have h1 : (atRiskCount Zm v : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr
      (by exact_mod_cast (atRiskCount_le_card Zm v).trans_eq (Fintype.card_fin _))
  exact abs_sub_le_iff.mpr
    ⟨by linarith [mul_nonneg (survivalFun_nonneg P v) (survivalFun_nonneg Q v)],
     by linarith [show (0 : ℝ) ≤ (atRiskCount Zm v : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity,
        (mul_le_of_le_one_left (survivalFun_nonneg Q v) (survivalFun_le_one P v)).trans
          (survivalFun_le_one Q v)]⟩

private lemma exists_measurable_mod_censored {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    ∃ T' C' : ℕ → Ω → ℝ,
      (∀ i, Measurable (T' i)) ∧ (∀ i, Measurable (C' i)) ∧
      (∀ᵐ ω ∂μ, ∀ i, T' i ω = T i ω ∧ C' i ω = C i ω) ∧
      (Pairwise fun i j ↦ IndepFun (fun ω ↦ (T' i ω, C' i ω)) (fun ω ↦ (T' j ω, C' j ω)) μ) ∧
      (∀ i, IndepFun (T' i) (C' i) μ) ∧
      (∀ i, HasLaw (T' i) P μ) ∧ (∀ i, HasLaw (C' i) Q μ) := by
  let T' : ℕ → Ω → ℝ := fun i ↦ (hT i).aemeasurable.mk
  let C' : ℕ → Ω → ℝ := fun i ↦ (hC i).aemeasurable.mk
  have hT_ae : ∀ i, T' i =ᵐ[μ] T i := fun i ↦ (hT i).aemeasurable.ae_eq_mk.symm
  have hC_ae : ∀ i, C' i =ᵐ[μ] C i := fun i ↦ (hC i).aemeasurable.ae_eq_mk.symm
  exact ⟨T', C', fun i ↦ (hT i).aemeasurable.measurable_mk,
    fun i ↦ (hC i).aemeasurable.measurable_mk, ae_all_iff.mpr fun i ↦ (hT_ae i).and (hC_ae i),
    fun i j hij ↦ (hpair hij).congr ((hT_ae i).symm.prodMk (hC_ae i).symm)
      ((hT_ae j).symm.prodMk (hC_ae j).symm),
    fun i ↦ (hTC i).congr (hT_ae i).symm (hC_ae i).symm,
    fun i ↦ (hT i).congr (hT_ae i), fun i ↦ (hC i).congr (hC_ae i)⟩

private lemma exists_inv_survival_step_approx (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [NullSingletonClass P] [NullSingletonClass Q]
    {M η : ℝ} (hM : M ∈ posObsSet P Q) (hη : 0 < η) :
    ∃ (K : ℕ) (δL : ℝ) (aLvl : Fin K → ℝ),
      0 < δL ∧ δL * (K : ℝ) = (survivalFun P M * survivalFun Q M)⁻¹ ∧
      ∀ u ≤ M, |(survivalFun P u * survivalFun Q u)⁻¹ -
        (1 + δL * ∑ r : Fin K, if aLvl r < u then (1 : ℝ) else 0)| ≤ η := by
  let cH : ℝ := survivalFun P M * survivalFun Q M
  have hcH : 0 < cH := mul_pos (mem_posObsSet_iff.mp hM).1 (mem_posObsSet_iff.mp hM).2
  let g : ℝ → ℝ := fun u ↦ (survivalFun P u * survivalFun Q u)⁻¹
  let B : ℝ := cH⁻¹
  have hB_pos : 0 < B := inv_pos.mpr hcH
  let K : ℕ := max 1 (Nat.floor (B / η) + 1)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let δL : ℝ := B / (K : ℝ)
  have hδL_pos : 0 < δL := div_pos hB_pos hK_pos
  have hB_lt : B < (K : ℝ) * η := (div_lt_iff₀ hη).mp
    ((Nat.lt_floor_add_one (B / η)).trans_le (by exact_mod_cast le_max_right 1 _))
  have hδL_le : δL ≤ η := (div_le_iff₀ hK_pos).mpr (by linarith)
  let yLvl : Fin K → ℝ := fun r ↦ 1 + ((r.1 + 1 : ℕ) : ℝ) * δL
  have hy_gt_one : ∀ r : Fin K, 1 < yLvl r := fun r ↦ by
    dsimp [yLvl]; linarith [mul_pos (show (0 : ℝ) < (r.1 + 1 : ℕ) by positivity) hδL_pos]
  have ha_ex : ∀ r : Fin K,
      ∃ a : ℝ, {u : ℝ | survivalFun P u * survivalFun Q u < (yLvl r)⁻¹} = Set.Ioi a := fun r ↦
    setOf_survivalFun_mul_lt_eq_Ioi P Q
      (inv_pos.mpr (zero_lt_one.trans (hy_gt_one r))) (inv_lt_one_of_one_lt₀ (hy_gt_one r))
  let aLvl : Fin K → ℝ := fun r ↦ Classical.choose (ha_ex r)
  have haLvl_raw : ∀ (r : Fin K) (u : ℝ),
      survivalFun P u * survivalFun Q u < (yLvl r)⁻¹ ↔ aLvl r < u := fun r u ↦ by
    simpa using Set.ext_iff.mp (Classical.choose_spec (ha_ex r)) u
  refine ⟨K, δL, aLvl, hδL_pos, div_mul_cancel₀ B hK_pos.ne', fun u huM ↦ ?_⟩
  have hge : cH ≤ survivalFun P u * survivalFun Q u :=
    mul_le_mul (antitone_survivalFun P huM) (antitone_survivalFun Q huM)
      (survivalFun_nonneg Q M) (survivalFun_nonneg P u)
  have hu_pos : 0 < survivalFun P u * survivalFun Q u := hcH.trans_le hge
  have hg1 : 1 ≤ g u := (one_le_inv₀ hu_pos).mpr
    ((mul_le_of_le_one_left (survivalFun_nonneg Q u) (survivalFun_le_one P u)).trans
      (survivalFun_le_one Q u))
  have hgB : g u ≤ B := inv_anti₀ hcH hge
  let z : ℝ := (g u - 1) / δL
  have hz_nn : 0 ≤ z := div_nonneg (sub_nonneg.mpr hg1) hδL_pos.le
  have hz_le : z ≤ (K : ℝ) := by
    dsimp [z, δL]; rw [div_div_eq_mul_div, div_le_iff₀ hB_pos]
    nlinarith [show g u - 1 ≤ B by linarith]
  have hgu : g u = 1 + z * δL := by dsimp [z]; rw [div_mul_cancel₀ _ hδL_pos.ne']; ring
  have hcard_eq : (∑ r : Fin K, if aLvl r < u then (1 : ℝ) else 0) = ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by
    have hiff : ∀ r : Fin K, aLvl r < u ↔ r.1 < ⌈z⌉₊ - 1 := fun r ↦ by
      rw [← haLvl_raw r u, lt_inv_comm₀ hu_pos (zero_lt_one.trans (hy_gt_one r))]
      change yLvl r < g u ↔ r.1 < ⌈z⌉₊ - 1; dsimp [yLvl]
      rw [hgu, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hδL_pos, ← not_le, ← Nat.ceil_le, not_le]
      omega
    have hceil_le : ⌈z⌉₊ - 1 ≤ K := by have := Nat.ceil_le.mpr hz_le; omega
    simp_rw [hiff]; rw [Finset.sum_boole]; congr 1
    exact (Finset.card_bij (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hceil_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)).trans
      (Finset.card_range _)
  change |g u - (1 + δL * ∑ r : Fin K, if aLvl r < u then (1 : ℝ) else 0)| ≤ η
  rw [hcard_eq, hgu]
  have hdiff_le : |z - ((⌈z⌉₊ - 1 : ℕ) : ℝ)| ≤ 1 := by
    rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
    · rw [← hz0]; simp
    · have hc1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz_pos).ne'
      rw [Nat.cast_sub hc1, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith [Nat.ceil_lt_add_one hz_nn], by linarith [Nat.le_ceil z]⟩
  calc |1 + z * δL - (1 + δL * ((⌈z⌉₊ - 1 : ℕ) : ℝ))|
      = δL * |z - ((⌈z⌉₊ - 1 : ℕ) : ℝ)| := by
        rw [show 1 + z * δL - (1 + δL * ((⌈z⌉₊ - 1 : ℕ) : ℝ)) =
          δL * (z - ((⌈z⌉₊ - 1 : ℕ) : ℝ)) by ring, abs_mul, abs_of_pos hδL_pos]
    _ ≤ δL * 1 := mul_le_mul_of_nonneg_left hdiff_le hδL_pos.le
    _ ≤ η := by linarith

private lemma lt_and_le_iff_min_lt_and_le (a x u : ℝ) :
    a < u ∧ u ≤ x ↔ min a x < u ∧ u ≤ x := by
  rcases le_or_gt a x with hax | hxa
  · rw [min_eq_left hax]
  · rw [min_eq_right hxa.le]
    exact ⟨fun ⟨h1, h2⟩ ↦ False.elim (h1.not_ge (h2.trans hxa.le)),
      fun ⟨h1, h2⟩ ↦ False.elim (h1.not_ge h2)⟩

private lemma eventCountAt_eq_one_of_injective {ι : Type*} [Fintype ι] {Z : ι → ℝ} {δ : ι → Bool}
    (hZ : Function.Injective Z) {u : ℝ} (hu : u ∈ eventTimeFinset Z δ) :
    eventCountAt Z δ u = 1 := by
  obtain ⟨i, hδi, rfl⟩ := mem_eventTimeFinset_iff.mp hu
  rw [eventCountAt_def]
  have hset : (Finset.univ.filter fun j : ι ↦ Z j = Z i ∧ δ j = true) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hZ.eq_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hδi⟩⟩
  simp [hset]

private lemma bddAbove_image_abs_kaplanMeier_sub_survivalFun {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (δ : ι → Bool) (P : Measure ℝ) (M : ℝ) :
    BddAbove ((fun x : ℝ ↦ |kaplanMeier X δ x - survivalFun P x|) '' Set.Iic M) := by
  refine ⟨2, ?_⟩; rintro _ ⟨x, _, rfl⟩
  exact abs_sub_le_iff.mpr
    ⟨by linarith [kaplanMeier_le_one X δ x, survivalFun_nonneg P x],
     by linarith [kaplanMeier_nonneg X δ x, survivalFun_le_one P x]⟩

private lemma abs_pop_step_sub_cumHazardFun_le (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P]
    {M η δL : ℝ} {K : ℕ} {aLvl : Fin K → ℝ} (hM : M ∈ posObsSet P Q) (hδL : 0 ≤ δL)
    (happrox : ∀ u ≤ M, |(survivalFun P u * survivalFun Q u)⁻¹ -
      (1 + δL * ∑ r : Fin K, if aLvl r < u then (1 : ℝ) else 0)| ≤ η)
    {x : ℝ} (hxM : x ≤ M) :
    |((∫ t in Set.Iic x, survivalFun Q t ∂P) +
        δL * ∑ r : Fin K, ((∫ t in Set.Iic x, survivalFun Q t ∂P) -
          ∫ t in Set.Iic (min (aLvl r) x), survivalFun Q t ∂P)) - cumHazardFun P x| ≤ η := by
  let cH : ℝ := survivalFun P M * survivalFun Q M
  have hcH : 0 < cH := mul_pos (mem_posObsSet_iff.mp hM).1 (mem_posObsSet_iff.mp hM).2
  have hη_nn : 0 ≤ η := (abs_nonneg _).trans (happrox M le_rfl)
  let g : ℝ → ℝ := fun u ↦ (survivalFun P u * survivalFun Q u)⁻¹
  let gLayer : ℝ → ℝ := fun u ↦ 1 + δL * ∑ r : Fin K, if aLvl r < u then (1 : ℝ) else 0
  let μ₁ : Measure ℝ := P.withDensity fun t ↦ ENNReal.ofReal (survivalFun Q t)
  have hSQ_int : Integrable (survivalFun Q) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_survivalFun Q).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (survivalFun_nonneg Q t)]; exact survivalFun_le_one Q t)
  have _ : IsFiniteMeasure μ₁ := ⟨by
    dsimp [μ₁]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hSQ_int (ae_of_all _ fun t ↦ survivalFun_nonneg Q t)]
    exact ENNReal.ofReal_lt_top⟩
  have hμ₁_Iic : ∀ v : ℝ, μ₁.real (Set.Iic v) = ∫ t in Set.Iic v, survivalFun Q t ∂P := fun v ↦ by
    rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hSQ_int.integrableOn
        (ae_of_all _ fun t ↦ survivalFun_nonneg Q t),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ survivalFun_nonneg Q t)]
  have hμ₁_le_one : μ₁.real (Set.Iic x) ≤ 1 := by
    rw [hμ₁_Iic]
    exact (setIntegral_mono_on hSQ_int.integrableOn (integrable_const 1) measurableSet_Iic
      fun t _ ↦ survivalFun_le_one Q t).trans (by simp [measureReal_le_one])
  have hx_pos := mem_posObsSet_iff.mp (isLowerSet_posObsSet P Q hxM hM)
  have hΛ_eq : cumHazardFun P x = ∫ u in Set.Iic x, g u ∂μ₁ := by
    rw [← integral_Iic_inv_survivalFun_eq_cumHazardFun P hx_pos.1,
      ← integral_indicator measurableSet_Iic, ← integral_indicator (μ := μ₁) measurableSet_Iic,
      integral_withDensity_eq_integral_toReal_smul (measurable_survivalFun Q).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    by_cases hux : u ≤ x
    · have hu_pos : 0 < survivalFun Q u := hx_pos.2.trans_le (antitone_survivalFun Q hux)
      rw [Set.indicator_of_mem hux, Set.indicator_of_mem hux, ENNReal.toReal_ofReal hu_pos.le,
        smul_eq_mul]; dsimp [g]; field_simp [hu_pos.ne']
    · simp [hux]
  have hg_int : IntegrableOn g (Set.Iic x) μ₁ := by
    refine (integrableOn_const (hs := measure_ne_top μ₁ _) (C := cH⁻¹)).mono'
      ((measurable_survivalFun P).mul (measurable_survivalFun Q)).inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    have hge : cH ≤ survivalFun P u * survivalFun Q u :=
      mul_le_mul (antitone_survivalFun P (hu.trans hxM)) (antitone_survivalFun Q (hu.trans hxM))
        (survivalFun_nonneg Q M) (survivalFun_nonneg P u)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hcH.trans_le hge).le)]; exact inv_anti₀ hcH hge
  have hgL_int : IntegrableOn gLayer (Set.Iic x) μ₁ := by
    have hgL_meas : Measurable gLayer :=
      measurable_const.add (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const))
    refine (integrableOn_const (hs := measure_ne_top μ₁ _) (C := 1 + δL * (K : ℝ))).mono'
      hgL_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u _
    have hnn : 0 ≤ gLayer u := add_nonneg zero_le_one (mul_nonneg hδL
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
    rw [Real.norm_of_nonneg hnn]; dsimp [gLayer]
    have hle_K : (∑ r : Fin K, if aLvl r < u then (1 : ℝ) else 0) ≤ (K : ℝ) :=
      (Finset.sum_le_sum fun r _ ↦
        show (if aLvl r < u then (1 : ℝ) else 0) ≤ (1 : ℝ) by split_ifs <;> norm_num).trans
        (by simp)
    gcongr
  have hpopL_eq : (∫ u in Set.Iic x, gLayer u ∂μ₁) =
      μ₁.real (Set.Iic x) +
        δL * ∑ r : Fin K, (μ₁.real (Set.Iic x) - μ₁.real (Set.Iic (min (aLvl r) x))) := by
    have hgL_ind : ∀ u ≤ x, gLayer u = 1 + δL * ∑ r : Fin K,
        (Set.Ioc (min (aLvl r) x) x).indicator (1 : ℝ → ℝ) u := fun u hux ↦ by
      dsimp [gLayer]; congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases ha : aLvl r < u
      · simp [ha, (lt_and_le_iff_min_lt_and_le (aLvl r) x u).mp ⟨ha, hux⟩]
      · simp [ha, show u ∉ Set.Ioc (min (aLvl r) x) x from
          fun hm ↦ ha ((lt_and_le_iff_min_lt_and_le (aLvl r) x u).mpr hm).1]
    have hint_ind : ∀ r ∈ (Finset.univ : Finset (Fin K)),
        Integrable ((Set.Ioc (min (aLvl r) x) x).indicator (1 : ℝ → ℝ))
          (μ₁.restrict (Set.Iic x)) := fun _ _ ↦
      (integrableOn_const (hs := measure_ne_top μ₁ _)).indicator measurableSet_Ioc
    rw [setIntegral_congr_fun measurableSet_Iic fun u hu ↦ hgL_ind u hu,
      integral_add (integrableOn_const (hs := measure_ne_top μ₁ _))
        ((integrable_finsetSum_aux Finset.univ hint_ind).const_mul δL),
      integral_const_mul, integral_finsetSum Finset.univ hint_ind]
    congr 1; · simp
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdisj : Disjoint (Set.Iic (min (aLvl r) x)) (Set.Ioc (min (aLvl r) x) x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Iic_self]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    rw [← Set.Iic_union_Ioc_eq_Iic (min_le_right (aLvl r) x),
      measureReal_union hdisj measurableSet_Ioc, add_sub_cancel_left]
  simp_rw [← hμ₁_Iic]; rw [← hpopL_eq, hΛ_eq, ← integral_sub hgL_int hg_int]
  calc ‖∫ u in Set.Iic x, (gLayer u - g u) ∂μ₁‖
      ≤ ∫ u in Set.Iic x, ‖gLayer u - g u‖ ∂μ₁ := norm_integral_le_integral_norm _
    _ ≤ ∫ _u in Set.Iic x, η ∂μ₁ :=
        setIntegral_mono_on (hgL_int.sub hg_int).norm
          (integrableOn_const (hs := measure_ne_top μ₁ _)) measurableSet_Iic fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm]; exact happrox u (hu.trans hxM)
    _ = μ₁.real (Set.Iic x) * η := by simp [mul_comm]
    _ ≤ 1 * η := by gcongr
    _ = η := one_mul η

private lemma sum_step_eq_cumEventCount {m K : ℕ} (Zm : Fin (m + 1) → ℝ)
    (δm : Fin (m + 1) → Bool) (δL : ℝ) (aLvl : Fin K → ℝ) (x : ℝ) :
    (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ Zm i ≤ x ∧ δm i = true),
        (1 + δL * ∑ r : Fin K, if aLvl r < Zm i then (1 : ℝ) else 0)) =
      (cumEventCount Zm δm x : ℝ) / ((m + 1 : ℕ) : ℝ) +
        δL * ∑ r : Fin K, ((cumEventCount Zm δm x : ℝ) / ((m + 1 : ℕ) : ℝ) -
          (cumEventCount Zm δm (min (aLvl r) x) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  let nR : ℝ := ((m + 1 : ℕ) : ℝ)
  change (nR⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ Zm i ≤ x ∧ δm i = true),
      (1 + δL * ∑ r : Fin K, if aLvl r < Zm i then (1 : ℝ) else 0)) =
    (cumEventCount Zm δm x : ℝ) / nR + δL * ∑ r : Fin K,
      ((cumEventCount Zm δm x : ℝ) / nR - (cumEventCount Zm δm (min (aLvl r) x) : ℝ) / nR)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    mul_add, ← mul_assoc, mul_comm nR⁻¹ δL, mul_assoc, Finset.mul_sum]
  congr 1
  · rw [cumEventCount_def, Finset.sum_const, nsmul_eq_mul]; ring
  · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sub_div, div_eq_inv_mul, cumEventCount_def, cumEventCount_def, Finset.card_filter,
      Finset.card_filter]
    congr 1; push_cast; rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := lt_and_le_iff_min_lt_and_le (aLvl r) x (Zm i)
    by_cases hδi : δm i = true
    · by_cases h1 : Zm i ≤ x
      · by_cases h2 : aLvl r < Zm i
        · simp [hδi, h1, h2, not_le.mpr (hc.mp ⟨h2, h1⟩).1]
        · simp [hδi, h1, h2, le_min (not_lt.mp h2) h1]
      · simp [hδi, h1, show ¬(Zm i ≤ min (aLvl r) x) from
          fun hm ↦ h1 (hm.trans (min_le_right _ _))]
    · simp [hδi]

private lemma abs_nelsonAalen_sub_cumHazardFun_le_of_good (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q]
    {M η : ℝ} (hM : M ∈ posObsSet P Q) (hη : 0 < η)
    {m : ℕ} {Zm : Fin (m + 1) → ℝ} {δm : Fin (m + 1) → Bool}
    (hZm_inj : Function.Injective Zm)
    (hrisk_pt : ∀ u : ℝ,
      |(atRiskCount Zm u : ℝ) / ((m + 1 : ℕ) : ℝ) - survivalFun P u * survivalFun Q u| <
        min (survivalFun P M * survivalFun Q M / 2)
          (η * (survivalFun P M * survivalFun Q M / 2) * (survivalFun P M * survivalFun Q M)))
    (hev_sub : ∀ v ≤ M,
      |(cumEventCount Zm δm v : ℝ) / ((m + 1 : ℕ) : ℝ) -
          ∫ t in Set.Iic v, survivalFun Q t ∂P| <
        η / (1 + 2 * (survivalFun P M * survivalFun Q M)⁻¹))
    {x : ℝ} (hxM : x ≤ M) :
    |nelsonAalen Zm δm x - cumHazardFun P x| ≤ 4 * η := by
  let cH : ℝ := survivalFun P M * survivalFun Q M
  have hcH : 0 < cH := mul_pos (mem_posObsSet_iff.mp hM).1 (mem_posObsSet_iff.mp hM).2
  let B : ℝ := cH⁻¹
  let nR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hnR_pos : 0 < nR := by dsimp [nR]; positivity
  obtain ⟨K, δL, aLvl, hδL_pos, hδLK, hg_approx⟩ := exists_inv_survival_step_approx P Q hM hη
  let g : ℝ → ℝ := fun u ↦ (survivalFun P u * survivalFun Q u)⁻¹
  let gLayer : ℝ → ℝ := fun u ↦ 1 + δL * ∑ r : Fin K, if aLvl r < u then (1 : ℝ) else 0
  let Evx : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ Zm i ≤ x ∧ δm i = true
  have himg_x : (eventTimeFinset Zm δm).filter (· ≤ x) = Evx.image Zm := by
    ext u; simp only [Evx, Finset.mem_filter, mem_eventTimeFinset_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hδ, hZ⟩, hux⟩ ↦ ⟨i, ⟨hZ ▸ hux, hδ⟩, hZ⟩,
      fun ⟨i, ⟨hZx, hδ⟩, hZ⟩ ↦ ⟨⟨i, hδ, hZ⟩, hZ ▸ hZx⟩⟩
  have hNA_sum : nelsonAalen Zm δm x =
      nR⁻¹ * ∑ i ∈ Evx, ((atRiskCount Zm (Zm i) : ℝ) / nR)⁻¹ := by
    rw [nelsonAalen_def, himg_x, Finset.sum_image (fun _ _ _ _ h ↦ hZm_inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [eventCountAt_eq_one_of_injective hZm_inj
      (mem_eventTimeFinset_iff.mpr ⟨i, (Finset.mem_filter.mp hi).2.2, rfl⟩),
      Nat.cast_one]; field_simp [hnR_pos.ne']
  let empG : ℝ := nR⁻¹ * ∑ i ∈ Evx, g (Zm i)
  let empL : ℝ := nR⁻¹ * ∑ i ∈ Evx, gLayer (Zm i)
  have hcard_le : (Evx.card : ℝ) ≤ nR := by
    dsimp [nR]; exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin _)
  have hdiff1 : |nelsonAalen Zm δm x - empG| ≤ η := by
    rw [hNA_sum]; dsimp [empG]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hnR_pos)]
    calc nR⁻¹ * |∑ i ∈ Evx, (((atRiskCount Zm (Zm i) : ℝ) / nR)⁻¹ - g (Zm i))|
        ≤ nR⁻¹ * ∑ i ∈ Evx, |((atRiskCount Zm (Zm i) : ℝ) / nR)⁻¹ - g (Zm i)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ nR⁻¹ * ∑ _i ∈ Evx, η := by
          gcongr with i hi
          have hZiM : Zm i ≤ M := (Finset.mem_filter.mp hi).2.1.trans hxM
          have hSH_ge : cH ≤ survivalFun P (Zm i) * survivalFun Q (Zm i) :=
            mul_le_mul (antitone_survivalFun P hZiM) (antitone_survivalFun Q hZiM)
              (survivalFun_nonneg Q M) (survivalFun_nonneg P (Zm i))
          have hSH_pos : 0 < survivalFun P (Zm i) * survivalFun Q (Zm i) := hcH.trans_le hSH_ge
          have hr := hrisk_pt (Zm i)
          have hY_ge : cH / 2 ≤ (atRiskCount Zm (Zm i) : ℝ) / nR := by
            linarith [(abs_sub_le_iff.mp (hr.trans_le (min_le_left _ _)).le).2]
          have hY_pos : 0 < (atRiskCount Zm (Zm i) : ℝ) / nR := (half_pos hcH).trans_le hY_ge
          dsimp only [g]
          rw [inv_sub_inv hY_pos.ne' hSH_pos.ne', abs_div, abs_sub_comm,
            abs_of_pos (mul_pos hY_pos hSH_pos)]
          exact (div_le_iff₀ (mul_pos hY_pos hSH_pos)).mpr
            ((hr.le.trans (min_le_right _ _)).trans (by
              nlinarith [mul_le_mul hY_ge hSH_ge hcH.le hY_pos.le, hη]))
      _ = nR⁻¹ * ((Evx.card : ℝ) * η) := by simp
      _ ≤ nR⁻¹ * (nR * η) := by gcongr
      _ = η := inv_mul_cancel_left₀ hnR_pos.ne' η
  have hdiff2 : |empG - empL| ≤ η := by
    dsimp [empG, empL]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hnR_pos)]
    calc nR⁻¹ * |∑ i ∈ Evx, (g (Zm i) - gLayer (Zm i))|
        ≤ nR⁻¹ * ∑ i ∈ Evx, |g (Zm i) - gLayer (Zm i)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ nR⁻¹ * ∑ _i ∈ Evx, η := by
          gcongr with i hi; exact hg_approx (Zm i) ((Finset.mem_filter.mp hi).2.1.trans hxM)
      _ = nR⁻¹ * ((Evx.card : ℝ) * η) := by simp
      _ ≤ nR⁻¹ * (nR * η) := by gcongr
      _ = η := inv_mul_cancel_left₀ hnR_pos.ne' η
  let Fhat : ℝ → ℝ := fun v ↦ (cumEventCount Zm δm v : ℝ) / nR
  let Fpop : ℝ → ℝ := fun v ↦ ∫ t in Set.Iic v, survivalFun Q t ∂P
  let popL : ℝ := Fpop x + δL * ∑ r : Fin K, (Fpop x - Fpop (min (aLvl r) x))
  have hdiff3 : |popL - cumHazardFun P x| ≤ η :=
    abs_pop_step_sub_cumHazardFun_le P Q hM hδL_pos.le hg_approx hxM
  let C_grid : ℝ := 1 + 2 * B
  have hC_grid_pos : 0 < C_grid := by dsimp [C_grid, B]; positivity
  let δ_ev : ℝ := η / C_grid
  have hdiff4 : |empL - popL| ≤ η := by
    have hempL_eq : empL = Fhat x + δL * ∑ r : Fin K, (Fhat x - Fhat (min (aLvl r) x)) :=
      sum_step_eq_cumEventCount Zm δm δL aLvl x
    dsimp only [popL]; rw [hempL_eq, add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    have hsum_le : |δL * ∑ r : Fin K,
          ((Fhat x - Fhat (min (aLvl r) x)) - (Fpop x - Fpop (min (aLvl r) x)))| ≤
        2 * B * δ_ev := by
      rw [abs_mul, abs_of_pos hδL_pos]
      calc δL * |∑ r : Fin K,
            ((Fhat x - Fhat (min (aLvl r) x)) - (Fpop x - Fpop (min (aLvl r) x)))|
          ≤ δL * ∑ r : Fin K,
              |(Fhat x - Fpop x) - (Fhat (min (aLvl r) x) - Fpop (min (aLvl r) x))| := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl
              fun _ _ ↦ by congr 1; ring))
        _ ≤ δL * ∑ _r : Fin K, (2 * δ_ev) := by
            gcongr with r _
            exact (abs_sub _ _).trans (by
              linarith [(hev_sub x hxM).le,
                (hev_sub (min (aLvl r) x) ((min_le_right _ _).trans hxM)).le])
        _ = 2 * (δL * (K : ℝ)) * δ_ev := by simp; ring
        _ = 2 * B * δ_ev := by rw [hδLK]
    have heq_η : C_grid * δ_ev = η := mul_div_cancel₀ η hC_grid_pos.ne'
    dsimp [C_grid] at heq_η; linarith [(hev_sub x hxM).le]
  linarith [abs_sub_le (nelsonAalen Zm δm x) empG (cumHazardFun P x),
    abs_sub_le empG empL (cumHazardFun P x), abs_sub_le empL popL (cumHazardFun P x)]

/-- **Uniform Nelson–Aalen Consistency**: for pairwise independent identically distributed
right-censored observations $(Z_i, \delta_i)$ under independent atomless failure law $P$ and
censoring law $Q$, at every horizon $M \in \mathrm{posObsSet}(P, Q)$ ($S_P(M) S_Q(M) > 0$),
$$\sup_{x \le M} |\widehat{\Lambda}_{\mathrm{NA}, n}(x) - \Lambda_P(x)| \xrightarrow{\text{a.s.}} 0
  \quad (n \to \infty).$$ -/
theorem tendsto_sSup_abs_nelsonAalen_sub_cumHazardFun_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {M : ℝ} (hM : M ∈ posObsSet P Q) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
        |nelsonAalen (fun i : Fin n ↦ censoredTime (T i) (C i) ω)
            (fun i : Fin n ↦ eventIndicator (T i) (C i) ω) x -
          cumHazardFun P x|) '' Set.Iic M))
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
  obtain ⟨T', C', hTm, hCm, hae_eq, hpair', hTC', hT', hC'⟩ :=
    exists_measurable_mod_censored hpair hTC hT hC
  let cH : ℝ := survivalFun P M * survivalFun Q M
  have hcH : 0 < cH := mul_pos (mem_posObsSet_iff.mp hM).1 (mem_posObsSet_iff.mp hM).2
  have hSP_M : 0 < survivalFun P M := (mem_posObsSet_iff.mp hM).1
  filter_upwards [hae_eq, ae_pairwise_censoredTime_ne hpair' hTC' hT' hC',
    tendsto_sup_atRisk_ae hTm hCm hpair' hTC' hT' hC',
    tendsto_sup_cumEvent_Iic_ae M hTm hCm hpair' hTC' hT' hC'] with
    ω hω_eq hω_dist hω_risk hω_ev
  suffices hsucc : Tendsto (fun m : ℕ ↦ sSup ((fun x : ℝ ↦
      |nelsonAalen (fun i : Fin (m + 1) ↦ censoredTime (T' i) (C' i) ω)
        (fun i : Fin (m + 1) ↦ eventIndicator (T' i) (C' i) ω) x - cumHazardFun P x|) ''
      Set.Iic M)) atTop (𝓝 0) by
    refine (tendsto_add_atTop_iff_nat 1).mp (hsucc.congr fun m ↦ ?_)
    simp_rw [censoredTime_def, eventIndicator_def, (hω_eq _).1, (hω_eq _).2]
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / 8; have hη : 0 < η := by positivity
  let δ_risk : ℝ := min (cH / 2) (η * (cH / 2) * cH)
  have hδ_risk_pos : 0 < δ_risk := lt_min (half_pos hcH) (by positivity)
  let C_grid : ℝ := 1 + 2 * cH⁻¹; have hC_grid_pos : 0 < C_grid := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hω_risk.eventually (gt_mem_nhds hδ_risk_pos)).and
    (hω_ev (η / C_grid) (div_pos hη hC_grid_pos)))
  refine ⟨N₀, fun m hm ↦ ?_⟩; obtain ⟨hrisk_m, hev_sub_m⟩ := hN₀ m hm
  let Zm : Fin (m + 1) → ℝ := fun i ↦ censoredTime (T' i) (C' i) ω
  let δm : Fin (m + 1) → Bool := fun i ↦ eventIndicator (T' i) (C' i) ω
  have hZm_inj : Function.Injective Zm := fun i j hij ↦ Fin.ext (by_contra fun h ↦ hω_dist h hij)
  have hrisk_pt : ∀ u : ℝ,
      |(atRiskCount Zm u : ℝ) / ((m + 1 : ℕ) : ℝ) - survivalFun P u * survivalFun Q u| < δ_risk :=
    fun u ↦ (le_csSup (bddAbove_range_abs_atRisk_sub Zm P Q) (Set.mem_range_self u)).trans_lt
      hrisk_m
  have hsSup_le : sSup ((fun x : ℝ ↦ |nelsonAalen Zm δm x - cumHazardFun P x|) '' Set.Iic M) ≤
      4 * η := csSup_le (Set.Nonempty.image _ ⟨M, le_rfl⟩) (by
    rintro _ ⟨x, hxM, rfl⟩
    exact abs_nelsonAalen_sub_cumHazardFun_le_of_good P Q hM hη hZm_inj hrisk_pt hev_sub_m hxM)
  have hsSup_nn : 0 ≤ sSup ((fun x : ℝ ↦ |nelsonAalen Zm δm x - cumHazardFun P x|) '' Set.Iic M) :=
    (abs_nonneg _).trans (le_csSup (bddAbove_image_abs_nelsonAalen_sub_cumHazardFun Zm δm P hSP_M)
      (Set.mem_image_of_mem _ (le_rfl : M ≤ M)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nn]; dsimp [η] at hsSup_le; linarith

/-- Pointwise almost-sure Nelson–Aalen consistency at every $x \in \mathrm{posObsSet}(P, Q)$. -/
theorem tendsto_nelsonAalen_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {x : ℝ} (hx : x ∈ posObsSet P Q) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ nelsonAalen (fun i : Fin n ↦ censoredTime (T i) (C i) ω)
        (fun i : Fin n ↦ eventIndicator (T i) (C i) ω) x)
      atTop (𝓝 (cumHazardFun P x)) := by
  have hSP_x : 0 < survivalFun P x := (mem_posObsSet_iff.mp hx).1
  filter_upwards [tendsto_sSup_abs_nelsonAalen_sub_cumHazardFun_ae hpair hTC hT hC hx] with ω hω
  rw [Metric.tendsto_atTop] at hω ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hω ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  let f : ℝ → ℝ := fun y ↦ |nelsonAalen (fun i : Fin n ↦ censoredTime (T i) (C i) ω)
    (fun i : Fin n ↦ eventIndicator (T i) (C i) ω) y - cumHazardFun P y|
  have hle : f x ≤ sSup (f '' Set.Iic x) :=
    le_csSup (bddAbove_image_abs_nelsonAalen_sub_cumHazardFun _ _ P hSP_x)
      (Set.mem_image_of_mem f (le_rfl : x ≤ x))
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero] at hdist; rw [Real.dist_eq]
  exact hle.trans_lt ((le_abs_self _).trans_lt hdist)

/-- **Wang Uniform Kaplan–Meier Consistency**: for pairwise independent identically distributed
right-censored observations $(Z_i, \delta_i)$ under independent atomless failure law $P$ and
censoring law $Q$, at every horizon $M \in \mathrm{posObsSet}(P, Q)$ ($S_P(M) S_Q(M) > 0$),
$$\sup_{x \le M} |\widehat{S}_{\mathrm{KM}, n}(x) - S_P(x)| \xrightarrow{\text{a.s.}} 0
  \quad (n \to \infty).$$ -/
theorem tendsto_sSup_abs_kaplanMeier_sub_survivalFun_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {M : ℝ} (hM : M ∈ posObsSet P Q) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
        |kaplanMeier (fun i : Fin n ↦ censoredTime (T i) (C i) ω)
            (fun i : Fin n ↦ eventIndicator (T i) (C i) ω) x -
          survivalFun P x|) '' Set.Iic M))
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
  obtain ⟨T', C', hTm, hCm, hae_eq, hpair', hTC', hT', hC'⟩ :=
    exists_measurable_mod_censored hpair hTC hT hC
  let cH : ℝ := survivalFun P M * survivalFun Q M
  have hcH : 0 < cH := mul_pos (mem_posObsSet_iff.mp hM).1 (mem_posObsSet_iff.mp hM).2
  have hSP_M : 0 < survivalFun P M := (mem_posObsSet_iff.mp hM).1
  filter_upwards [hae_eq, ae_pairwise_censoredTime_ne hpair' hTC' hT' hC',
    tendsto_sup_atRisk_ae hTm hCm hpair' hTC' hT' hC',
    tendsto_sSup_abs_nelsonAalen_sub_cumHazardFun_ae hpair' hTC' hT' hC' hM] with
    ω hω_eq hω_dist hω_risk hω_na
  suffices hsucc : Tendsto (fun m : ℕ ↦ sSup ((fun x : ℝ ↦
      |kaplanMeier (fun i : Fin (m + 1) ↦ censoredTime (T' i) (C' i) ω)
        (fun i : Fin (m + 1) ↦ eventIndicator (T' i) (C' i) ω) x - survivalFun P x|) ''
      Set.Iic M)) atTop (𝓝 0) by
    refine (tendsto_add_atTop_iff_nat 1).mp (hsucc.congr fun m ↦ ?_)
    simp_rw [censoredTime_def, eventIndicator_def, (hω_eq _).1, (hω_eq _).2]
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / 8; have hη : 0 < η := by positivity
  have h3_ev : ∀ᶠ m : ℕ in atTop,
      (cumHazardFun P M + 4 * η) / (cH * ((m + 1 : ℕ) : ℝ)) < η := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact (show Tendsto (fun m : ℕ ↦ (cumHazardFun P M + 4 * η) / (cH * ((m + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) by
      simpa [div_mul_eq_div_mul_one_div] using
        hinv.const_mul ((cumHazardFun P M + 4 * η) / cH)).eventually (gt_mem_nhds hη)
  have hna_succ := (tendsto_add_atTop_iff_nat 1).mpr hω_na
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((hω_risk.eventually (gt_mem_nhds (half_pos hcH))).and
    (hna_succ.eventually (gt_mem_nhds (by positivity : 0 < 4 * η)))).and h3_ev)
  refine ⟨N₀, fun m hm ↦ ?_⟩; obtain ⟨⟨hrisk_m, hna_m⟩, hquad_m⟩ := hN₀ m hm
  let Zm : Fin (m + 1) → ℝ := fun i ↦ censoredTime (T' i) (C' i) ω
  let δm : Fin (m + 1) → Bool := fun i ↦ eventIndicator (T' i) (C' i) ω
  let nR : ℝ := ((m + 1 : ℕ) : ℝ); have hnR_pos : 0 < nR := by dsimp [nR]; positivity
  have hZm_inj : Function.Injective Zm := fun i j hij ↦ Fin.ext (by_contra fun h ↦ hω_dist h hij)
  have hNA_bound : ∀ x ≤ M, |nelsonAalen Zm δm x - cumHazardFun P x| ≤ 4 * η := fun x hxM ↦
    (le_csSup (bddAbove_image_abs_nelsonAalen_sub_cumHazardFun Zm δm P hSP_M)
      (Set.mem_image_of_mem _ hxM)).trans hna_m.le
  have hYM_ge : cH / 2 ≤ (atRiskCount Zm M : ℝ) / nR := by
    have hr := (le_csSup (bddAbove_range_abs_atRisk_sub Zm P Q) (Set.mem_range_self M)).trans_lt
      hrisk_m
    linarith [(abs_sub_le_iff.mp hr.le).2]
  have hYM_pos : 0 < (atRiskCount Zm M : ℝ) :=
    (div_pos_iff_of_pos_right hnR_pos).mp ((half_pos hcH).trans_le hYM_ge)
  have hKM_pt : ∀ x ≤ M, |kaplanMeier Zm δm x - survivalFun P x| ≤ 5 * η := fun x hxM ↦ by
    have hx_pos : 0 < survivalFun P x :=
      (mem_posObsSet_iff.mp (isLowerSet_posObsSet P Q hxM hM)).1
    have hexp_diff : |Real.exp (-nelsonAalen Zm δm x) - survivalFun P x| ≤ 4 * η := by
      rw [survivalFun_eq_exp_neg_cumHazardFun hx_pos]
      exact (abs_exp_neg_sub_exp_neg_le (nelsonAalen_nonneg Zm δm x)
        (cumHazardFun_nonneg P x)).trans (hNA_bound x hxM)
    have hbreslow : |kaplanMeier Zm δm x - Real.exp (-nelsonAalen Zm δm x)| ≤ η := by
      rw [abs_sub_comm]
      refine (abs_exp_neg_nelsonAalen_sub_kaplanMeier_le Zm δm x).trans ?_
      have hsum_sq :
          (∑ u ∈ (eventTimeFinset Zm δm).filter (· ≤ x),
              ((eventCountAt Zm δm u : ℝ) / (atRiskCount Zm u : ℝ)) ^ 2) ≤
            (atRiskCount Zm M : ℝ)⁻¹ * nelsonAalen Zm δm M := by
        calc (∑ u ∈ (eventTimeFinset Zm δm).filter (· ≤ x),
                ((eventCountAt Zm δm u : ℝ) / (atRiskCount Zm u : ℝ)) ^ 2)
            ≤ ∑ u ∈ (eventTimeFinset Zm δm).filter (· ≤ x),
                (atRiskCount Zm M : ℝ)⁻¹ *
                  ((eventCountAt Zm δm u : ℝ) / (atRiskCount Zm u : ℝ)) :=
              Finset.sum_le_sum fun u hu ↦ by
                obtain ⟨huD, hux⟩ := Finset.mem_filter.mp hu
                rw [sq, eventCountAt_eq_one_of_injective hZm_inj huD]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [Nat.cast_one, one_div]
                exact inv_anti₀ hYM_pos (Nat.cast_le.mpr (antitone_atRiskCount Zm (hux.trans hxM)))
          _ = (atRiskCount Zm M : ℝ)⁻¹ * nelsonAalen Zm δm x := by
              rw [← Finset.mul_sum, ← nelsonAalen_def]
          _ ≤ (atRiskCount Zm M : ℝ)⁻¹ * nelsonAalen Zm δm M :=
              mul_le_mul_of_nonneg_left (monotone_nelsonAalen Zm δm hxM) (inv_nonneg.mpr hYM_pos.le)
      have hNA_M : nelsonAalen Zm δm M ≤ cumHazardFun P M + 4 * η := by
        linarith [(abs_sub_le_iff.mp (hNA_bound M le_rfl)).1]
      calc (1 / 2 : ℝ) * ∑ u ∈ (eventTimeFinset Zm δm).filter (· ≤ x),
              ((eventCountAt Zm δm u : ℝ) / (atRiskCount Zm u : ℝ)) ^ 2
          ≤ (1 / 2 : ℝ) * ((atRiskCount Zm M : ℝ)⁻¹ * (cumHazardFun P M + 4 * η)) := by
            gcongr
            exact hsum_sq.trans (mul_le_mul_of_nonneg_left hNA_M (inv_nonneg.mpr hYM_pos.le))
        _ = (cumHazardFun P M + 4 * η) / (2 * (atRiskCount Zm M : ℝ)) := by ring
        _ ≤ (cumHazardFun P M + 4 * η) / (cH * nR) :=
            div_le_div_of_nonneg_left (by positivity [cumHazardFun_nonneg P M])
              (mul_pos hcH hnR_pos) (by linarith [(le_div_iff₀ hnR_pos).mp hYM_ge])
        _ ≤ η := hquad_m.le
    exact (abs_sub_le _ _ _).trans (by linarith)
  have hsSup_le : sSup ((fun x : ℝ ↦ |kaplanMeier Zm δm x - survivalFun P x|) '' Set.Iic M) ≤
      5 * η := csSup_le (Set.Nonempty.image _ ⟨M, le_rfl⟩)
    (by rintro _ ⟨x, hxM, rfl⟩; exact hKM_pt x hxM)
  have hsSup_nn : 0 ≤ sSup ((fun x : ℝ ↦ |kaplanMeier Zm δm x - survivalFun P x|) '' Set.Iic M) :=
    (abs_nonneg _).trans
      (le_csSup (bddAbove_image_abs_kaplanMeier_sub_survivalFun Zm δm P M)
        (Set.mem_image_of_mem _ (le_rfl : M ≤ M)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nn]; dsimp [η] at hsSup_le; linarith

/-- Pointwise almost-sure Kaplan–Meier consistency at every $x \in \mathrm{posObsSet}(P, Q)$. -/
theorem tendsto_kaplanMeier_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {x : ℝ} (hx : x ∈ posObsSet P Q) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ kaplanMeier (fun i : Fin n ↦ censoredTime (T i) (C i) ω)
        (fun i : Fin n ↦ eventIndicator (T i) (C i) ω) x)
      atTop (𝓝 (survivalFun P x)) := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  filter_upwards [tendsto_sSup_abs_kaplanMeier_sub_survivalFun_ae hpair hTC hT hC hx] with ω hω
  rw [Metric.tendsto_atTop] at hω ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hω ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  let f : ℝ → ℝ := fun y ↦ |kaplanMeier (fun i : Fin n ↦ censoredTime (T i) (C i) ω)
    (fun i : Fin n ↦ eventIndicator (T i) (C i) ω) y - survivalFun P y|
  have hle : f x ≤ sSup (f '' Set.Iic x) :=
    le_csSup (bddAbove_image_abs_kaplanMeier_sub_survivalFun _ _ P x)
      (Set.mem_image_of_mem f (le_rfl : x ≤ x))
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero] at hdist; rw [Real.dist_eq]
  exact hle.trans_lt ((le_abs_self _).trans_lt hdist)

end UniformConsistency

end Papers.arxiv_1901_00833
