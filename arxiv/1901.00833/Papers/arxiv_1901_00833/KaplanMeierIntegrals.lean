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

public import Papers.arxiv_1901_00833.KaplanMeierUStatistics

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Convergence in Probability of One-Sample Kaplan–Meier Weighted Integrals

Convergence in probability of one-sample Kaplan–Meier weighted integrals
$\sum_{i=1}^n W_{i:n}\,\varphi(X_i)$, supremum and squared Kaplan–Meier weight sums, and total and
off-diagonal weight masses under independent atomless right censoring in Lean under standard Lean
axioms, supporting Section 5.1 and Section 5.3.2 of Marcos Matabuena, *"Energy distance and kernel
mean embedding for two sample survival test"*, `arXiv:1901.00833v1`. Two-sample and degree-two
Kaplan–Meier U-statistics build on this file in `Papers.arxiv_1901_00833.KaplanMeierTwoSample`.

## Main declarations

- `Papers.arxiv_1901_00833.tendstoInMeasure_sum_kmWeight_sq`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_sSup_kmWeight`: convergence in probability to zero of
  $\sum_{i=1}^n W_{i:n}^2$ and $\max_{i} W_{i:n}$.
- `Papers.arxiv_1901_00833.tendstoInMeasure_sum_kmWeight_mul`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_sum_kmWeight`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_offDiag_sum_kmWeight`: convergence in probability of
  $\sum_i W_{i:n}\,\varphi(X_i) \xrightarrow{\mathbb{P}} \int \varphi\,\mathrm{d}P'$ for every
  `Integrable φ (censoredLimitMeasure P Q)`, together with total and off-diagonal weight mass
  convergence to $P'(\mathbb{R})$ and $P'(\mathbb{R})^2$.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`):
- Section 5.1, lines 860–942 (Eqs. 19–22) and Section 5.3.2, lines 1292–1377: consistency in
  probability of one-sample Kaplan–Meier integrals and weight normalizers toward
  `censoredLimitMeasure`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. General Convergence-in-Measure Helpers and Weight Concentration -/

section WeightConcentration

private lemma exists_measurable_mod_seq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    (hT : ∀ i, HasLaw (T i) P μ) (hC : ∀ i, HasLaw (C i) Q μ) :
    ∃ (T' C' : ℕ → Ω → ℝ),
      (∀ i, Measurable (T' i)) ∧ (∀ i, Measurable (C' i)) ∧
      (∀ᵐ ω ∂μ, ∀ i, T' i ω = T i ω ∧ C' i ω = C i ω) ∧
      (∀ i, HasLaw (T' i) P μ) ∧ (∀ i, HasLaw (C' i) Q μ) := by
  let T' : ℕ → Ω → ℝ := fun i ↦ (hT i).aemeasurable.mk
  let C' : ℕ → Ω → ℝ := fun i ↦ (hC i).aemeasurable.mk
  have hT_ae : ∀ i, T' i =ᵐ[μ] T i := fun i ↦ (hT i).aemeasurable.ae_eq_mk.symm
  have hC_ae : ∀ i, C' i =ᵐ[μ] C i := fun i ↦ (hC i).aemeasurable.ae_eq_mk.symm
  exact ⟨T', C', fun i ↦ (hT i).aemeasurable.measurable_mk,
    fun i ↦ (hC i).aemeasurable.measurable_mk,
    ae_all_iff.mpr fun i ↦ (hT_ae i).and (hC_ae i),
    fun i ↦ (hT i).congr (hT_ae i), fun i ↦ (hC i).congr (hC_ae i)⟩

/-- Pointwise absolute-error sandwiching implies convergence in measure to a constant. -/
theorem tendstoInMeasure_const_of_abs_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ} {c : ℝ}
    (habs : ∀ i ω, |f i ω - c| ≤ g i ω)
    (hg_tend : TendstoInMeasure μ g l 0) :
    TendstoInMeasure μ f l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist] at hg_tend ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hg_tend ε hε)) δ hδ] with i hi
  refine (measure_mono fun ω hω ↦ ?_).trans hi
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
  exact hω.trans ((habs i ω).trans (le_abs_self _))

/-- Sum-of-errors domination implies convergence in measure to a constant. -/
theorem tendstoInMeasure_of_add_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {f₁ f₂ f : ι → Ω → ℝ} {c₁ c₂ c : ℝ}
    (hbound : ∀ i ω, |f i ω - c| ≤ |f₁ i ω - c₁| + |f₂ i ω - c₂|)
    (hf₁ : TendstoInMeasure μ f₁ l (fun _ ↦ c₁))
    (hf₂ : TendstoInMeasure μ f₂ l (fun _ ↦ c₂)) :
    TendstoInMeasure μ f l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist] at hf₁ hf₂ ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_top_or_lt_top δ with rfl | hδ_top
  · exact Eventually.of_forall fun _ ↦ le_top
  have h1 := (ENNReal.tendsto_nhds_zero.mp (hf₁ (ε / 2) (half_pos hε))) (δ / 2)
    (ENNReal.half_pos hδ.ne')
  have h2 := (ENNReal.tendsto_nhds_zero.mp (hf₂ (ε / 2) (half_pos hε))) (δ / 2)
    (ENNReal.half_pos hδ.ne')
  filter_upwards [h1, h2] with i hi₁ hi₂
  have hsub : {ω | ε ≤ dist (f i ω) c} ⊆
      {ω | ε / 2 ≤ dist (f₁ i ω) c₁} ∪ {ω | ε / 2 ≤ dist (f₂ i ω) c₂} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    linarith [hbound i ω]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hi₁ hi₂).trans_eq (ENNReal.add_halves δ))

/-- Convergence in measure to constants is closed under subtraction. -/
theorem tendstoInMeasure_sub_const {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure μ f l (fun _ ↦ a)) (hg : TendstoInMeasure μ g l (fun _ ↦ b)) :
    TendstoInMeasure μ (fun i ω ↦ f i ω - g i ω) l (fun _ ↦ a - b) :=
  tendstoInMeasure_of_add_le (fun i ω ↦ by
    have heq : f i ω - g i ω - (a - b) = (f i ω - a) - (g i ω - b) := by ring
    rw [heq]; exact abs_sub _ _) hf hg

/-- Convergence in measure to constants is closed under addition. -/
theorem tendstoInMeasure_add_const {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure μ f l (fun _ ↦ a)) (hg : TendstoInMeasure μ g l (fun _ ↦ b)) :
    TendstoInMeasure μ (fun i ω ↦ f i ω + g i ω) l (fun _ ↦ a + b) :=
  tendstoInMeasure_of_add_le (fun i ω ↦ by
    have heq : f i ω + g i ω - (a + b) = (f i ω - a) + (g i ω - b) := by ring
    rw [heq]; exact abs_add_le _ _) hf hg

/-- Convergence in measure to a constant is closed under scalar multiplication. -/
theorem tendstoInMeasure_const_mul {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {f : ι → Ω → ℝ} {a : ℝ} (r : ℝ)
    (hf : TendstoInMeasure μ f l (fun _ ↦ a)) :
    TendstoInMeasure μ (fun i ω ↦ r * f i ω) l (fun _ ↦ r * a) := by
  by_cases hr : r = 0
  · subst hr
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ _
    refine Eventually.of_forall fun i ↦ ?_
    have hemp : {ω : Ω | ε ≤ dist (0 * f i ω) (0 * a)} = ∅ := by
      ext ω; simp [hε]
    rw [hemp, measure_empty]; exact le_of_lt (by positivity)
  · rw [tendstoInMeasure_iff_dist] at hf ⊢
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have hr_pos : 0 < |r| := abs_pos.mpr hr
    refine ((ENNReal.tendsto_nhds_zero.mp (hf (ε / |r|) (div_pos hε hr_pos))) δ hδ).mono
      fun i hi ↦ ?_
    refine (measure_mono fun ω hω ↦ ?_).trans hi
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    rw [← mul_sub, abs_mul] at hω
    exact (div_le_iff₀' hr_pos).mpr hω

/-- Convergence in measure to constants is closed under multiplication. -/
theorem tendstoInMeasure_mul_const {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure μ f l (fun _ ↦ a)) (hg : TendstoInMeasure μ g l (fun _ ↦ b)) :
    TendstoInMeasure μ (fun i ω ↦ f i ω * g i ω) l (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ₀ hδ₀
  rcases eq_top_or_lt_top δ₀ with rfl | hδ₀_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let M : ℝ := max (|a| + 1) (|b| + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have h1 := (ENNReal.tendsto_nhds_zero.mp (hf δ hδ)) (δ₀ / 2) (ENNReal.half_pos hδ₀.ne')
  have h2 := (ENNReal.tendsto_nhds_zero.mp (hg δ hδ)) (δ₀ / 2) (ENNReal.half_pos hδ₀.ne')
  filter_upwards [h1, h2] with i hfi hgi
  have hsub : {ω | ε ≤ dist (f i ω * g i ω) (a * b)} ⊆
      {ω | δ ≤ dist (f i ω) a} ∪ {ω | δ ≤ dist (g i ω) b} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    have hf_lt : |f i ω - a| < δ := hnot.1
    have hg_lt : |g i ω - b| < δ := hnot.2
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / (2 * M) := min_le_right _ _
    have hf_le : |f i ω| ≤ M := by
      have h1 : |f i ω| ≤ |f i ω - a| + |a| := by simpa using abs_add_le (f i ω - a) a
      exact h1.trans (by linarith [le_max_left (|a| + 1) (|b| + 1)])
    have hb_le : |b| ≤ M := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hmul : |f i ω * g i ω - a * b| ≤ |f i ω| * |g i ω - b| + |b| * |f i ω - a| := by
      have heq : f i ω * g i ω - a * b = f i ω * (g i ω - b) + b * (f i ω - a) := by ring
      rw [heq, ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    have h1 : |f i ω| * |g i ω - b| < M * (ε / (2 * M)) := by
      rcases eq_or_lt_of_le (abs_nonneg (f i ω)) with h0 | hpos
      · rw [← h0, zero_mul]; positivity
      · exact (mul_lt_mul_of_pos_left hg_lt hpos).trans_le
          (mul_le_mul hf_le hδ_le2 (by positivity) hM_pos.le)
    have h2 : |b| * |f i ω - a| < M * (ε / (2 * M)) := by
      rcases eq_or_lt_of_le (abs_nonneg b) with h0 | hpos
      · rw [← h0, zero_mul]; positivity
      · exact (mul_lt_mul_of_pos_left hf_lt hpos).trans_le
          (mul_le_mul hb_le hδ_le2 (by positivity) hM_pos.le)
    have hsum : M * (ε / (2 * M)) + M * (ε / (2 * M)) = ε := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp [hM_ne]; ring
    linarith
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hfi hgi).trans_eq (ENNReal.add_halves δ₀))

/-- Convergence in measure to constants is closed under division when the denominator limit is
nonzero. -/
theorem tendstoInMeasure_div_const {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ} {a b : ℝ}
    (hb : b ≠ 0) (hf : TendstoInMeasure μ f l (fun _ ↦ a))
    (hg : TendstoInMeasure μ g l (fun _ ↦ b)) :
    TendstoInMeasure μ (fun i ω ↦ f i ω / g i ω) l (fun _ ↦ a / b) := by
  have hinv : TendstoInMeasure μ (fun i ω ↦ (g i ω)⁻¹) l (fun _ ↦ b⁻¹) := by
    rw [tendstoInMeasure_iff_dist] at hg ⊢
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ₀ hδ₀
    let δ₁ : ℝ := |b| / 2
    let δ₂ : ℝ := (|b| ^ 2 / 2) * ε
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min (by positivity [abs_pos.mpr hb]) (by positivity [abs_pos.mpr hb])
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hg δ hδ)) δ₀ hδ₀] with i hi
    refine (measure_mono fun ω hω ↦ ?_).trans hi
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    by_contra hlt
    rw [not_le] at hlt
    have hlt1 : |g i ω - b| < |b| / 2 := hlt.trans_le (min_le_left _ _)
    have hlt2 : |g i ω - b| < (|b| ^ 2 / 2) * ε := hlt.trans_le (min_le_right _ _)
    have hg_ge : |b| / 2 ≤ |g i ω| := by
      have hsub : |b| - |g i ω| ≤ |g i ω - b| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub b (g i ω)
      linarith
    have hg_ne : g i ω ≠ 0 := fun h0 ↦ by simp [h0] at hg_ge; linarith [abs_pos.mpr hb]
    have hdiff : |(g i ω)⁻¹ - b⁻¹| = |b - g i ω| / (|g i ω| * |b|) := by
      rw [inv_sub_inv hg_ne hb, abs_div, abs_mul]
    have hden_ge : |b| ^ 2 / 2 ≤ |g i ω| * |b| := by
      calc |b| ^ 2 / 2 = (|b| / 2) * |b| := by ring
        _ ≤ |g i ω| * |b| := mul_le_mul_of_nonneg_right hg_ge (abs_nonneg b)
    have hnum_lt : |b - g i ω| < (|b| ^ 2 / 2) * ε := by simpa [abs_sub_comm] using hlt2
    have hle_eps : |b - g i ω| / (|g i ω| * |b|) < ε := by
      rw [div_lt_iff₀ (mul_pos (by positivity [abs_pos.mpr hb]) (abs_pos.mpr hb))]
      have hmul_eq : ε * (|g i ω| * |b|) = (|g i ω| * |b|) * ε := by ring
      rw [hmul_eq]
      exact hnum_lt.trans_le (mul_le_mul_of_nonneg_right hden_ge hε.le)
    linarith
  simpa [div_eq_mul_inv] using tendstoInMeasure_mul_const hf hinv

private lemma tendstoInMeasure_of_tendstoInMeasure_approx {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι}
    {f : ι → Ω → ℝ} {c : ℝ}
    (happrox : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ (g : ι → Ω → ℝ) (cg : ℝ) (d : ι → Ω → ℝ),
      (TendstoInMeasure μ g l (fun _ ↦ cg)) ∧
      (|cg - c| ≤ ε / 4) ∧
      (∀ i ω, |f i ω - g i ω| ≤ d i ω) ∧
      (∀ i, Integrable (d i) μ) ∧
      (∀ i ω, 0 ≤ d i ω) ∧
      (∀ᶠ i in l, ∫ ω, d i ω ∂μ < (ε / 2) * η)) :
    TendstoInMeasure μ f l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_top_or_lt_top δ with rfl | hδ_top
  · exact Eventually.of_forall fun _ ↦ le_top
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ δ / 2 := by
    by_cases htop : δ / 2 = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · have hpos_toReal : 0 < (δ / 2).toReal :=
        ENNReal.toReal_pos (ENNReal.half_pos hδ.ne').ne' htop
      refine ⟨(δ / 2).toReal, hpos_toReal, ?_⟩
      rw [ENNReal.ofReal_toReal htop]
  obtain ⟨g, cg, d, hg_tend, hcg, hfg_le, hd_int, hd_nn, hd_bound⟩ := happrox ε hε η hη_pos
  rw [tendstoInMeasure_iff_dist] at hg_tend
  have hg_ev : ∀ᶠ i in l, μ {ω | ε / 4 ≤ dist (g i ω) cg} ≤ δ / 2 :=
    (ENNReal.tendsto_nhds_zero.mp (hg_tend (ε / 4) (by positivity))) (δ / 2)
      (ENNReal.half_pos hδ.ne')
  filter_upwards [hg_ev, hd_bound] with i hi_g hi_int
  have hsub : {ω | ε ≤ dist (f i ω) c} ⊆
      {ω | ε / 4 ≤ dist (g i ω) cg} ∪ {ω | ε / 2 ≤ d i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    have htri : |f i ω - c| ≤ |f i ω - g i ω| + (|g i ω - cg| + |cg - c|) := by
      calc |f i ω - c| = |(f i ω - g i ω) + ((g i ω - cg) + (cg - c))| := by ring_nf
        _ ≤ |f i ω - g i ω| + |(g i ω - cg) + (cg - c)| := abs_add_le _ _
        _ ≤ |f i ω - g i ω| + (|g i ω - cg| + |cg - c|) := by
          gcongr; exact abs_add_le _ _
    linarith [hfg_le i ω]
  have hmarkov : μ {ω | ε / 2 ≤ d i ω} ≤ δ / 2 := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hd_nn i)) (hd_int i) (ε / 2)
    have hlt_real : μ.real {ω | ε / 2 ≤ d i ω} ≤ η := by nlinarith
    rw [measureReal_def] at hlt_real
    have h_le : μ {ω | ε / 2 ≤ d i ω} ≤ ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hlt_real
    exact h_le.trans hη_le
  calc μ {ω | ε ≤ dist (f i ω) c}
      ≤ μ ({ω | ε / 4 ≤ dist (g i ω) cg} ∪ {ω | ε / 2 ≤ d i ω}) := measure_mono hsub
    _ ≤ μ {ω | ε / 4 ≤ dist (g i ω) cg} + μ {ω | ε / 2 ≤ d i ω} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hi_g hmarkov
    _ = δ := ENNReal.add_halves δ

private lemma tendsto_atRisk_div_ae_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hTm : ∀ i, Measurable (T i)) (hCm : ∀ i, Measurable (C i))
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) (x : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (atRiskCount (fun i : Fin n ↦ censoredTime (T i) (C i) ω) x : ℝ) / (n : ℝ))
      atTop (𝓝 (survivalFun P x * survivalFun Q x)) := by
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
  have hcdf_HN : cdf HN (-x) = survivalFun P x * survivalFun Q x := by
    have hsing := measureReal_singleton_eq_sub_survivalFun H x
    have hH0 : H.real {x} = 0 := by simp [measureReal_def, measure_singleton]
    rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic,
      show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-x) = Set.Ici x by ext z; simp,
      show H.real (Set.Ici x) = survivalFun H x by linarith,
      survivalFun_map_censoredTime_eq_mul (hTC 0) (hT 0) (hC 0) x]
  have hemp_eq : ∀ (ω : Ω) (m : ℕ),
      empiricalCdf (fun i ↦ Y i ω) m (-x) =
        (atRiskCount (fun i : Fin (m + 1) ↦ censoredTime (T i) (C i) ω) x : ℝ) /
          ((m + 1 : ℕ) : ℝ) := fun ω m ↦ by
    rw [empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_apply, Fintype.card_fin,
      atRiskCount_def, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [Y]; rw [Set.indicator_apply, censoredTime_apply]
    simp only [Set.mem_Iic, Pi.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases h : x ≤ min (T i ω) (C i ω)
    · rw [ite_eq_left h, ite_eq_left (show -min (T i ω) (C i ω) ≤ -x by linarith)]
    · rw [ite_eq_right h, ite_eq_right (show ¬(-min (T i ω) (C i ω) ≤ -x) by linarith)]
  filter_upwards [tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hYm hYmap hYind] with ω hω
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  rw [Metric.tendsto_atTop] at hω ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hω ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hle : |empiricalCdf (fun i ↦ Y i ω) m (-x) - cdf HN (-x)| ≤
      sSup (Set.range fun t : ℝ ↦ |empiricalCdf (fun i ↦ Y i ω) m t - cdf HN t|) := by
    refine le_csSup ?_ (Set.mem_range_self (-x))
    refine ⟨2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := empiricalCdfOfFintype_nonneg (fun i : Fin (m + 1) ↦ Y i ω) t
    have h2 := empiricalCdfOfFintype_le_one (fun i : Fin (m + 1) ↦ Y i ω) t
    have h3 := cdf_nonneg HN t
    have h4 := cdf_le_one HN t
    rw [empiricalCdf_eq_empiricalCdfOfFintype]
    rw [abs_le]; constructor <;> linarith
  have hdist := hN m hm
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq, ← hemp_eq ω m, ← hcdf_HN]
  exact hle.trans_lt ((le_abs_self _).trans_lt hdist)

private lemma exists_mem_posObsSet_censoredLimitMeasure_Ioi_lt (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ posObsSet P Q, (censoredLimitMeasure P Q).real (Set.Ioi x) < ε := by
  by_cases htop : censoredEndpoint P Q = ⊤
  · obtain ⟨x, hx⟩ := ((tendsto_survivalFun_atTop P).eventually (Iio_mem_nhds hε)).exists
    refine ⟨x, (mem_posObsSet_iff_lt_censoredEndpoint P Q x).mpr (htop ▸ EReal.coe_lt_top x), ?_⟩
    rw [censoredLimitMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Ioi]
    have hsub : Set.Ioi x ∩ posObsSet P Q ⊆ Set.Ioi x := Set.inter_subset_left
    have hle : (P (Set.Ioi x ∩ posObsSet P Q)).toReal ≤ P.real (Set.Ioi x) := by
      rw [← measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    rw [← survivalFun_eq_measureReal_Ioi] at hle
    exact hle.trans_lt hx
  · have hbot : (⊥ : EReal) < censoredEndpoint P Q := bot_lt_censoredEndpoint P Q
    let τ : ℝ := (censoredEndpoint P Q).toReal
    have hτ : censoredEndpoint P Q = (τ : EReal) :=
      (EReal.coe_toReal htop hbot.ne').symm
    have hcont : Continuous (cdf P) := Measure.continuous_cdf_of_noAtoms P
    have hleft := (hcont.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Set.Iio τ))
    have hmem : ∀ᶠ x : ℝ in 𝓝[<] τ, cdf P τ - cdf P x < ε :=
      (tendsto_const_nhds.sub hleft).eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨x₀, hx₀⟩ := (eventually_mem_nhdsWithin.and hmem).exists
    have hx₀_lt : x₀ < τ := hx₀.1
    have hx₀_mem : x₀ ∈ posObsSet P Q :=
      (mem_posObsSet_iff_lt_censoredEndpoint P Q x₀).mpr (hτ ▸ EReal.coe_lt_coe_iff.mpr hx₀_lt)
    refine ⟨x₀, hx₀_mem, ?_⟩
    have hinter : Set.Ioi x₀ ∩ posObsSet P Q = Set.Ioo x₀ τ := by
      ext y; simp [mem_posObsSet_iff_lt_censoredEndpoint P Q y, hτ, EReal.coe_lt_coe_iff]
    rw [censoredLimitMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Ioi,
      hinter, ← measureReal_def]
    have hsub : Set.Iic x₀ ⊆ Set.Iic τ := Set.Iic_subset_Iic.mpr hx₀_lt.le
    have hsdiff : Set.Iic τ \ Set.Iic x₀ = Set.Ioc x₀ τ := by
      ext y; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]; exact and_comm
    have hIoo_sub : Set.Ioo x₀ τ ⊆ Set.Ioc x₀ τ := fun y hy ↦ ⟨hy.1, hy.2.le⟩
    have hle : P.real (Set.Ioo x₀ τ) ≤ P.real (Set.Ioc x₀ τ) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hIoo_sub)
    rw [← hsdiff, measureReal_sdiff hsub measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real] at hle
    exact hle.trans_lt hx₀.2

/-- Convergence in probability to zero of $\max_{i} W_{i:n}$ for i.i.d. atomless right-censored
observations. -/
theorem tendstoInMeasure_sSup_kmWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    TendstoInMeasure μ
      (fun n ω ↦ sSup (Set.range fun i : Fin n ↦
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i))
      atTop 0 := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
  let M : ℕ → Ω → ℝ := fun n ω ↦ sSup (Set.range fun i : Fin n ↦
    kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
      (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i)
  have hM_nn : ∀ n ω, 0 ≤ M n ω := fun n ω ↦ by
    cases n with
    | zero => simp [M]
    | succ m =>
      refine (kmWeight_nonneg _ _ (0 : Fin (m + 1))).trans (le_csSup ?_ (Set.mem_range_self 0))
      exact (Set.finite_range _).bddAbove
  obtain ⟨T', C', hTm, hCm, hTC_ae, hT', hC'⟩ := exists_measurable_mod_seq hT hC
  have hIndep' : iIndepFun (fun i ω ↦ (T' i ω, C' i ω)) μ :=
    hIndep.congr fun i ↦ by
      filter_upwards [hTC_ae] with ω hω; ext <;> simp [(hω i).1, (hω i).2]
  have hTC' : ∀ i, IndepFun (T' i) (C' i) μ := fun i ↦
    (hTC i).congr (by filter_upwards [hTC_ae] with ω hω; exact (hω i).1.symm)
      (by filter_upwards [hTC_ae] with ω hω; exact (hω i).2.symm)
  have hpair' : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (T' i ω, C' i ω)) (fun ω ↦ (T' j ω, C' j ω)) μ := fun i j hij ↦
    hIndep'.indepFun hij
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_top_or_lt_top δ with rfl | hδ_top
  · exact Eventually.of_forall fun _ ↦ le_top
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ δ / 2 := by
    by_cases htop : δ / 2 = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · have hpos_toReal : 0 < (δ / 2).toReal :=
        ENNReal.toReal_pos (ENNReal.half_pos hδ.ne').ne' htop
      refine ⟨(δ / 2).toReal, hpos_toReal, ?_⟩
      rw [ENNReal.ofReal_toReal htop]
  obtain ⟨x, hx_mem, hx_tail⟩ :=
    exists_mem_posObsSet_censoredLimitMeasure_Ioi_lt P Q (ε := (ε / 2) * η) (by positivity)
  let cH : ℝ := survivalFun P x * survivalFun Q x
  have hcH : 0 < cH := mul_pos (mem_posObsSet_iff.mp hx_mem).1 (mem_posObsSet_iff.mp hx_mem).2
  let tailSum : ℕ → Ω → ℝ := fun n ω ↦
    ∑ i : Fin n, kmWeight (fun j : Fin n ↦ censoredTime (T' j) (C' j) ω)
      (fun j : Fin n ↦ eventIndicator (T' j) (C' j) ω) i *
      (Set.Ioi x).indicator (1 : ℝ → ℝ) (censoredTime (T' i) (C' i) ω)
  have hM_le_ae : ∀ᵐ ω ∂μ, ∀ n, M n ω ≤
      (if 0 < n ∧
          cH / 2 < (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ)
        then 1 / ((n : ℝ) * (cH / 2)) else 1) + tailSum n ω := by
    filter_upwards [hTC_ae] with ω hω n
    have hMeq : M n ω = sSup (Set.range fun i : Fin n ↦
        kmWeight (fun j : Fin n ↦ censoredTime (T' j) (C' j) ω)
          (fun j : Fin n ↦ eventIndicator (T' j) (C' j) ω) i) := by
      dsimp [M]; congr 1; ext v; simp only [Set.mem_range]; constructor <;>
        rintro ⟨i, rfl⟩ <;> exact ⟨i, by
          simp_rw [censoredTime_def, eventIndicator_def, (hω _).1, (hω _).2]⟩
    rw [hMeq]
    cases n with
    | zero => simp [tailSum]
    | succ m =>
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      let X : Fin (m + 1) → ℝ := fun j ↦ censoredTime (T' j) (C' j) ω
      let δ_ind : Fin (m + 1) → Bool := fun j ↦ eventIndicator (T' j) (C' j) ω
      have htail_nn : 0 ≤ tailSum (m + 1) ω := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (kmWeight_nonneg _ _ _) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
      by_cases hle : X i ≤ x
      · refine le_add_of_le_of_nonneg ?_ htail_nn
        split_ifs with hr
        · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hY_ge : ((m + 1 : ℕ) : ℝ) * (cH / 2) < (atRiskCount X (X i) : ℝ) := by
            have h1 := (lt_div_iff₀ hm_pos).mp hr.2
            exact (by linarith : ((m + 1 : ℕ) : ℝ) * (cH / 2) < (atRiskCount X x : ℝ)).trans_le
              (Nat.cast_le.mpr (antitone_atRiskCount X hle))
          have hinv := inv_anti₀ (mul_pos hm_pos (half_pos hcH)) hY_ge.le
          rw [one_div]
          exact (kmWeight_le_inv_atRiskCount X δ_ind i).trans hinv
        · exact kmWeight_le_one X δ_ind i
      · have hgt : x < X i := not_le.mp hle
        have h_ite_nn : 0 ≤ if 0 < m + 1 ∧ cH / 2 < (atRiskCount X x : ℝ) / ((m + 1 : ℕ) : ℝ)
            then 1 / (((m + 1 : ℕ) : ℝ) * (cH / 2)) else 1 := by
          split_ifs <;> positivity
        refine le_add_of_nonneg_of_le h_ite_nn ?_
        change kmWeight X δ_ind i ≤ tailSum (m + 1) ω
        have hterm : kmWeight X δ_ind i * (Set.Ioi x).indicator (1 : ℝ → ℝ) (X i) =
            kmWeight X δ_ind i := by
          rw [Set.indicator_of_mem hgt, Pi.one_apply, mul_one]
        have hsum_le : kmWeight X δ_ind i * (Set.Ioi x).indicator (1 : ℝ → ℝ) (X i) ≤
            tailSum (m + 1) ω :=
          Finset.single_le_sum
            (f := fun j : Fin (m + 1) ↦
              kmWeight X δ_ind j * (Set.Ioi x).indicator (1 : ℝ → ℝ) (X j))
            (fun (j : Fin (m + 1)) _ ↦
              mul_nonneg (kmWeight_nonneg X δ_ind j)
                (Set.indicator_apply_nonneg fun _ ↦ zero_le_one))
            (Finset.mem_univ i)
        exact hterm.symm.trans_le hsum_le
  have htail_int : ∀ n, Integrable (tailSum n) μ := fun n ↦
    integrable_sum_kmWeight_mul
      (T := fun i : Fin n ↦ T' i.1) (C := fun i : Fin n ↦ C' i.1)
      (φ := (Set.Ioi x).indicator (1 : ℝ → ℝ))
      (hIndep'.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin n → ℕ)))
      (fun i : Fin n ↦ hTC' i.1) (fun i : Fin n ↦ hT' i.1) (fun i : Fin n ↦ hC' i.1)
      (measurable_const.indicator measurableSet_Ioi)
      (fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
  have htail_exp : ∀ n, ∫ ω, tailSum n ω ∂μ < (ε / 2) * η := fun n ↦ by
    have hle := integral_sum_kmWeight_mul_le
      (T := fun i : Fin n ↦ T' i.1) (C := fun i : Fin n ↦ C' i.1)
      (φ := (Set.Ioi x).indicator (1 : ℝ → ℝ))
      (hIndep'.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin n → ℕ)))
      (fun i : Fin n ↦ hTC' i.1) (fun i : Fin n ↦ hT' i.1) (fun i : Fin n ↦ hC' i.1)
      (measurable_const.indicator measurableSet_Ioi)
      (fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
    have heq : (∫ t, (Set.Ioi x).indicator (1 : ℝ → ℝ) t ∂(censoredLimitMeasure P Q)) =
        (censoredLimitMeasure P Q).real (Set.Ioi x) := by
      rw [integral_indicator_one measurableSet_Ioi]
    exact hle.trans_lt (heq ▸ hx_tail)
  have hrisk_prob : ∀ᶠ n : ℕ in atTop,
      μ {ω | ¬(0 < n ∧ cH / 2 <
        (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ))} ≤ δ / 2 := by
    have hae_lim := tendsto_atRisk_div_ae_of_measurable hTm hCm hpair' hTC' hT' hC' x
    have hmeas_fun : ∀ n : ℕ, Measurable fun ω ↦
        (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ) := fun n ↦ by
      have hcard : Measurable fun ω ↦
          (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) := by
        have heq : (fun ω ↦ (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ)) =
            fun ω ↦ ∑ i : Fin n, if x ≤ censoredTime (T' i) (C' i) ω then (1 : ℝ) else 0 := by
          ext ω; rw [atRiskCount_def, Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
          (measurableSet_le measurable_const (measurable_censoredTime (hTm i) (hCm i)))
          measurable_const measurable_const
      exact hcard.div_const (n : ℝ)
    have htim := tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas_fun n).aestronglyMeasurable) hae_lim
    rw [tendstoInMeasure_iff_dist] at htim
    have hev := (ENNReal.tendsto_nhds_zero.mp (htim (cH / 2) (half_pos hcH))) (δ / 2)
      (ENNReal.half_pos hδ.ne')
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    refine (measure_mono fun ω hω ↦ ?_).trans hn
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    rw [not_and_or, not_lt] at hω
    rcases hω with h0 | hle
    · exact False.elim ((Nat.lt_of_lt_of_le Nat.zero_lt_one hn1).not_ge h0)
    · have hle_abs : cH / 2 ≤
          |(atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ) - cH| := by
        have := le_abs_self
          (cH - (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ))
        rw [abs_sub_comm] at this
        linarith
      exact hle_abs
  let N0 : ℕ := Nat.ceil (2 / (cH * (ε / 2)) + 1)
  filter_upwards [hrisk_prob, eventually_ge_atTop (max N0 1)] with n hrisk_n hn_ge
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn_ge)
  have hceil : 2 / (cH * (ε / 2)) + 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hn_ge)
  have hinv_lt : 1 / ((n : ℝ) * (cH / 2)) < ε / 2 := by
    have h1 : 2 / (cH * (ε / 2)) < (n : ℝ) := by linarith
    have h2 : 2 < (n : ℝ) * (cH * (ε / 2)) := (div_lt_iff₀ (mul_pos hcH (half_pos hε))).mp h1
    rw [div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) (half_pos hcH))]
    linarith
  have htail_nn : ∀ ω, 0 ≤ tailSum n ω := fun ω ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (kmWeight_nonneg _ _ _) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
  have hmarkov : μ {ω | ε / 2 ≤ tailSum n ω} ≤ δ / 2 := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ htail_nn) (htail_int n) (ε / 2)
    have hlt_real : μ.real {ω | ε / 2 ≤ tailSum n ω} ≤ η := by
      have h_int := (htail_exp n).le
      nlinarith
    rw [measureReal_def] at hlt_real
    have h_le : μ {ω | ε / 2 ≤ tailSum n ω} ≤ ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hlt_real
    exact h_le.trans hη_le
  have hsub_ae : ∀ᵐ ω ∂μ, ω ∈ {ω | ε ≤ dist (M n ω) 0} →
      ω ∈ {ω | ¬(0 < n ∧ cH / 2 <
        (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ))} ∪
        {ω | ε / 2 ≤ tailSum n ω} := by
    filter_upwards [hM_le_ae] with ω hω hdist
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero] at hdist ⊢
    by_contra hnot
    rw [not_or, not_not, not_le] at hnot
    have hMω := hω n
    rw [abs_of_nonneg (hM_nn n ω)] at hdist
    rw [ite_eq_left hnot.1] at hMω
    linarith
  have hmeas_le : μ {ω | ε ≤ dist (M n ω) 0} ≤
      μ ({ω | ¬(0 < n ∧ cH / 2 <
        (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ))} ∪
        {ω | ε / 2 ≤ tailSum n ω}) := measure_mono_ae hsub_ae
  calc μ {ω | ε ≤ dist (M n ω) 0}
      ≤ μ ({ω | ¬(0 < n ∧ cH / 2 <
        (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ))} ∪
        {ω | ε / 2 ≤ tailSum n ω}) := hmeas_le
    _ ≤ μ {ω | ¬(0 < n ∧ cH / 2 <
        (atRiskCount (fun i : Fin n ↦ censoredTime (T' i) (C' i) ω) x : ℝ) / (n : ℝ))} +
        μ {ω | ε / 2 ≤ tailSum n ω} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hrisk_n hmarkov
    _ = δ := ENNReal.add_halves δ

/-- Convergence in probability to zero of $\sum_{i=1}^n W_{i:n}^2$ for i.i.d. atomless
right-censored observations. -/
theorem tendstoInMeasure_sum_kmWeight_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i ^ 2)
      atTop 0 := by
  refine tendstoInMeasure_const_of_abs_le (g := fun n ω ↦ sSup (Set.range fun i : Fin n ↦
      kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
        (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i)) ?_
    (tendstoInMeasure_sSup_kmWeight hIndep hTC hT hC)
  intro n ω
  let X : Fin n → ℝ := fun j ↦ censoredTime (T j) (C j) ω
  let δ_ind : Fin n → Bool := fun j ↦ eventIndicator (T j) (C j) ω
  have hnn : 0 ≤ ∑ i : Fin n, kmWeight X δ_ind i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  change |∑ i : Fin n, kmWeight X δ_ind i ^ 2 - 0| ≤ _
  rw [sub_zero, abs_of_nonneg hnn]
  have hle : ∑ i : Fin n, kmWeight X δ_ind i ^ 2 ≤
      (sSup (Set.range fun i : Fin n ↦ kmWeight X δ_ind i)) * ∑ i : Fin n, kmWeight X δ_ind i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq, mul_comm (kmWeight X δ_ind i)]
    refine mul_le_mul_of_nonneg_right ?_ (kmWeight_nonneg _ _ _)
    exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)
  have hsup_nn : 0 ≤ sSup (Set.range fun i : Fin n ↦ kmWeight X δ_ind i) := by
    cases n with
    | zero => simp
    | succ m =>
      exact (kmWeight_nonneg _ _ (0 : Fin (m + 1))).trans
        (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self 0))
  exact hle.trans (mul_le_of_le_one_right hsup_nn (sum_kmWeight_le_one X δ_ind))

end WeightConcentration

/-! ### 2. One-Sample Kaplan–Meier Weighted Integral Consistency in Probability -/

section OneSampleIntegrals

private lemma sum_kmWeight_indicator_Ioc_eq {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool)
    {a b : ℝ} (hab : a ≤ b) :
    (∑ i : Fin n, kmWeight X δ i * (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X i)) =
      kaplanMeier X δ a - kaplanMeier X δ b := by
  rw [← sum_kmWeight_Ioc X δ hab]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : a < X i ∧ X i ≤ b
  · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one, ite_eq_left hi]
  · rw [Set.indicator_of_notMem hi, mul_zero, ite_eq_right hi]

private lemma sum_kmWeight_indicator_Iic_eq {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (b : ℝ) :
    (∑ i : Fin n, kmWeight X δ i * (Set.Iic b).indicator (1 : ℝ → ℝ) (X i)) =
      1 - kaplanMeier X δ b := by
  rw [← sum_kmWeight_Iic X δ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : X i ≤ b
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hi), Pi.one_apply, mul_one, ite_eq_left hi]
  · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hi), mul_zero, ite_eq_right hi]

private lemma censoredLimitMeasure_Ioc_eq_sub {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] {a b : ℝ}
    (ha : a ∈ posObsSet P Q) (hb : b ∈ posObsSet P Q) (hab : a ≤ b) :
    (censoredLimitMeasure P Q).real (Set.Ioc a b) = survivalFun P a - survivalFun P b := by
  have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
  have hsdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext y; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]; exact and_comm
  rw [← hsdiff, measureReal_sdiff hsub measurableSet_Iic,
    ← censoredSubdist_def, ← censoredSubdist_def,
    censoredSubdist_eq_cdf_of_lt P Q ((mem_posObsSet_iff_lt_censoredEndpoint P Q a).mp ha),
    censoredSubdist_eq_cdf_of_lt P Q ((mem_posObsSet_iff_lt_censoredEndpoint P Q b).mp hb),
    survivalFun_def, survivalFun_def]
  ring

private lemma tendstoInMeasure_sum_kmWeight_indicator_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hpair : Pairwise fun i j ↦ IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {a b : ℝ} (hb : b ∈ posObsSet P Q) (hab : a ≤ b) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
          (Set.Ioc a b).indicator (1 : ℝ → ℝ) (censoredTime (T i) (C i) ω))
      atTop (fun _ ↦ (censoredLimitMeasure P Q).real (Set.Ioc a b)) := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
  have ha : a ∈ posObsSet P Q := isLowerSet_posObsSet P Q hab hb
  rw [censoredLimitMeasure_Ioc_eq_sub ha hb hab]
  have heq : (fun n ω ↦ ∑ i : Fin n,
      kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
        (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
        (Set.Ioc a b).indicator (1 : ℝ → ℝ) (censoredTime (T i) (C i) ω)) =
      fun n ω ↦
        kaplanMeier (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) a -
        kaplanMeier (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) b := by
    ext n ω; exact sum_kmWeight_indicator_Ioc_eq _ _ hab
  rw [heq]
  obtain ⟨T', C', hTm, hCm, hTC_ae, _, _⟩ := exists_measurable_mod_seq hT hC
  have hKM_meas : ∀ x : ℝ, ∀ n : ℕ, AEStronglyMeasurable
      (fun ω ↦ kaplanMeier (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
        (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) x) μ := fun x n ↦ by
    have hm' : Measurable fun ω ↦ kaplanMeier (fun j : Fin n ↦ censoredTime (T' j.1) (C' j.1) ω)
        (fun j : Fin n ↦ eventIndicator (T' j.1) (C' j.1) ω) x :=
      measurable_kaplanMeier_sample (ι := Fin n)
        (fun j ↦ measurable_censoredTime (hTm j.1) (hCm j.1))
        (fun j ↦ measurable_eventIndicator (hTm j.1) (hCm j.1)) x
    refine hm'.aestronglyMeasurable.congr ?_
    filter_upwards [hTC_ae] with ω hω
    simp_rw [censoredTime_def, eventIndicator_def, (hω _).1, (hω _).2]
  exact tendstoInMeasure_sub_const
    (tendstoInMeasure_of_tendsto_ae (hKM_meas a)
      (tendsto_kaplanMeier_ae hpair hTC hT hC ha))
    (tendstoInMeasure_of_tendsto_ae (hKM_meas b)
      (tendsto_kaplanMeier_ae hpair hTC hT hC hb))

/-- Convergence in measure to constants is closed under finite sums. -/
theorem tendstoInMeasure_finset_sum_const {ι κ Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι}
    (s : Finset κ) (f : κ → ι → Ω → ℝ) (c : κ → ℝ)
    (hf : ∀ k ∈ s, TendstoInMeasure μ (f k) l (fun _ ↦ c k)) :
    TendstoInMeasure μ (fun i ω ↦ ∑ k ∈ s, f k i ω) l (fun _ ↦ ∑ k ∈ s, c k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ _
    refine Eventually.of_forall fun i ↦ ?_
    have hemp : {ω : Ω | ε ≤ dist (∑ k ∈ (∅ : Finset κ), f k i ω) (∑ k ∈ (∅ : Finset κ), c k)} =
        ∅ := by
      ext ω; simp [hε]
    rw [hemp, measure_empty]; exact le_of_lt (by positivity)
  | @insert k₀ s hk₀ ih =>
    have h1 := hf k₀ (Finset.mem_insert_self _ _)
    have h2 := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simpa [Finset.sum_insert hk₀] using tendstoInMeasure_add_const h1 h2

private lemma integrable_sum_kmWeight_mul_signed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {T C : Fin n → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable φ (censoredLimitMeasure P Q)) :
    Integrable
      (fun ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
          φ (censoredTime (T i) (C i) ω)) μ := by
  let φp : ℝ → ℝ := fun x ↦ max (φ x) 0
  let φm : ℝ → ℝ := fun x ↦ max (-φ x) 0
  have hφp_meas : Measurable φp := hφ_meas.max measurable_const
  have hφm_meas : Measurable φm := hφ_meas.neg.max measurable_const
  have hφp_int : Integrable φp (censoredLimitMeasure P Q) := hφ_int.pos_part
  have hφm_int : Integrable φm (censoredLimitMeasure P Q) := hφ_int.neg_part
  have hp := integrable_sum_kmWeight_mul hIndep hTC hT hC hφp_meas
    (fun _ ↦ le_max_right _ _) hφp_int
  have hm := integrable_sum_kmWeight_mul hIndep hTC hT hC hφm_meas
    (fun _ ↦ le_max_right _ _) hφm_int
  refine (hp.sub hm).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [φp, φm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, show max (φ (censoredTime (T i) (C i) ω)) 0 -
    max (-φ (censoredTime (T i) (C i) ω)) 0 = φ (censoredTime (T i) (C i) ω) by
    rcases le_total (φ (censoredTime (T i) (C i) ω)) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]]

/-- **Kaplan–Meier Integral Convergence in Probability**: for mutually independent identically
distributed right-censored observations $(T_i, C_i)$ with atomless failure law $P$ and censoring
law $Q$, and every `φ : ℝ → ℝ` integrable with respect to `censoredLimitMeasure P Q`,
$$\sum_{i=1}^n W_{i:n}\,\varphi(X_i) \xrightarrow{\mathbb{P}} \int \varphi\,\mathrm{d}P'.$$ -/
theorem tendstoInMeasure_sum_kmWeight_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {φ : ℝ → ℝ}
    (hφ_int : Integrable φ (censoredLimitMeasure P Q)) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
          φ (censoredTime (T i) (C i) ω))
      atTop (fun _ ↦ ∫ x, φ x ∂(censoredLimitMeasure P Q)) := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
  let P' : Measure ℝ := censoredLimitMeasure P Q
  have hpair : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (T i ω, C i ω)) (fun ω ↦ (T j ω, C j ω)) μ := fun i j hij ↦
    hIndep.indepFun hij
  let φm : ℝ → ℝ := hφ_int.aestronglyMeasurable.mk φ
  have hφm_meas : Measurable φm := hφ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφ_ae : φ =ᵐ[P'] φm := hφ_int.aestronglyMeasurable.ae_eq_mk
  have hφm_int : Integrable φm P' := hφ_int.congr hφ_ae
  have hφ_eq_int : (∫ x, φ x ∂P') = ∫ x, φm x ∂P' := integral_congr_ae hφ_ae
  rw [hφ_eq_int]
  let f_meas : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : Fin n,
    kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
      (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
      φm (censoredTime (T i) (C i) ω)
  have hnull_P' : P' {x | φ x ≠ φm x} = 0 := ae_iff.mp hφ_ae
  obtain ⟨S₀, hS₀_sub, hS₀_meas, hS₀_null⟩ := exists_measurable_superset_of_null hnull_P'
  have h_ae_diff : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      (∑ i : Fin n, kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
        (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i * φ (censoredTime (T i) (C i) ω)) =
      f_meas n ω := by
    intro n
    let D : ℝ → ℝ := S₀.indicator (1 : ℝ → ℝ)
    have hD_meas : Measurable D := measurable_const.indicator hS₀_meas
    have hD_nn : ∀ x, 0 ≤ D x := fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    have hD_int : Integrable D P' := (integrable_const (1 : ℝ)).indicator hS₀_meas
    have hD_exp0 : ∫ x, D x ∂P' = 0 := by
      rw [integral_indicator_one hS₀_meas, measureReal_def, hS₀_null, ENNReal.toReal_zero]
    have hD_le0 := integral_sum_kmWeight_mul_le
      (T := fun i : Fin n ↦ T i.1) (C := fun i : Fin n ↦ C i.1)
      (φ := D) (hIndep.precomp Fin.val_injective) (fun i : Fin n ↦ hTC i.1)
      (fun i : Fin n ↦ hT i.1) (fun i : Fin n ↦ hC i.1) hD_meas hD_nn hD_int
    have hD_int_sum := integrable_sum_kmWeight_mul
      (T := fun i : Fin n ↦ T i.1) (C := fun i : Fin n ↦ C i.1)
      (φ := D) (hIndep.precomp Fin.val_injective) (fun i : Fin n ↦ hTC i.1)
      (fun i : Fin n ↦ hT i.1) (fun i : Fin n ↦ hC i.1) hD_meas hD_nn hD_int
    have hD_nn_sum : 0 ≤ᵐ[μ] fun ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i * D (censoredTime (T i) (C i) ω) :=
      ae_of_all _ fun ω ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (kmWeight_nonneg _ _ _) (hD_nn _)
    have hD_sum_zero : (∫ ω, (∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
          D (censoredTime (T i) (C i) ω)) ∂μ) = 0 :=
      le_antisymm (hD_le0.trans_eq hD_exp0) (integral_nonneg_of_ae hD_nn_sum)
    have hD_ae0 : (fun ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i * D (censoredTime (T i) (C i) ω)) =ᵐ[μ]
        0 := (integral_eq_zero_iff_of_nonneg_ae hD_nn_sum hD_int_sum).mp hD_sum_zero
    filter_upwards [hD_ae0] with ω hω
    dsimp [f_meas]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_zero : kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
        (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i * D (censoredTime (T i) (C i) ω) = 0 := by
      have hnonneg : ∀ j : Fin n, 0 ≤ kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j * D (censoredTime (T j) (C j) ω) :=
        fun j ↦ mul_nonneg (kmWeight_nonneg _ _ _) (hD_nn _)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hω i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi_zero with hW0 | hD0
    · rw [hW0, zero_mul, zero_mul]
    · have hnot : censoredTime (T i) (C i) ω ∉ S₀ := fun hmem ↦ by
        dsimp [D] at hD0
        rw [Set.indicator_of_mem hmem, Pi.one_apply] at hD0
        exact one_ne_zero hD0
      have heq_pt : φ (censoredTime (T i) (C i) ω) = φm (censoredTime (T i) (C i) ω) :=
        by_contra fun hne ↦ hnot (hS₀_sub hne)
      rw [heq_pt]
  have hf_eq_tend : TendstoInMeasure μ f_meas atTop (fun _ ↦ ∫ x, φm x ∂P') →
      TendstoInMeasure μ (fun n ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
          φ (censoredTime (T i) (C i) ω)) atTop (fun _ ↦ ∫ x, φm x ∂P') := by
    intro htm
    rw [tendstoInMeasure_iff_dist] at htm ⊢
    intro ε hε
    refine (htm ε hε).congr' (Eventually.of_forall fun n ↦ ?_)
    refine measure_congr ?_
    filter_upwards [h_ae_diff n] with ω hω
    simp only [hω]
  refine hf_eq_tend ?_
  refine tendstoInMeasure_of_tendstoInMeasure_approx ?_
  intro ε hε η hη
  let r : ℝ := min (ε / 16) ((ε / 2) * η / 8)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨g, hg_supp, hg_int_sub, hg_cont, hg_int⟩ :=
    hφm_int.exists_hasCompactSupport_integral_sub_le hr_pos
  have hg_meas : Measurable g := hg_cont.measurable
  have hK_bdd : Bornology.IsBounded (tsupport g) := hg_supp.isBounded
  obtain ⟨R, hR_pos, hK_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport g ⊆ Set.Icc (-R) R := by
    obtain ⟨C, hC_sub⟩ := hK_bdd.subset_closedBall (0 : ℝ)
    refine ⟨max C 1, by positivity, fun x hx ↦ ?_⟩
    have hx_ball := hC_sub hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx_ball
    exact ⟨by linarith [le_max_left C 1], by linarith [le_max_left C 1]⟩
  have hg_zero_of : ∀ x, x ∉ Set.Icc (-R) R → g x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hK_sub ht))
  obtain ⟨B, hB_pos, hg_le⟩ : ∃ B : ℝ, 0 < B ∧ ∀ x, |g x| ≤ B := by
    obtain ⟨x_max, _, hx_max⟩ := (isCompact_Icc : IsCompact (Set.Icc (-R) R)).exists_isMaxOn
      ⟨0, by constructor <;> linarith⟩ hg_cont.abs.continuousOn
    refine ⟨max |g x_max| 1, by positivity, fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc (-R) R
    · exact (hx_max hx).trans (le_max_left _ _)
    · rw [hg_zero_of x hx, abs_zero]; exact zero_le_one.trans (le_max_right (|g x_max|) 1)
  obtain ⟨M, hM_mem, hM_tail⟩ :=
    exists_mem_posObsSet_censoredLimitMeasure_Ioi_lt P Q
      (ε := min (ε / (16 * B)) ((ε / 2) * η / (4 * B))) (by positivity)
  obtain ⟨a₀, ha₀_lt, ha₀_mass⟩ : ∃ a₀ ≤ min (-R - 1) (M - 1), P'.real (Set.Iic a₀) <
      min (ε / (16 * B)) ((ε / 2) * η / (4 * B)) := by
    have hbot : Tendsto (fun t : ℝ ↦ P'.real (Set.Iic t)) atBot (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ProbabilityTheory.tendsto_cdf_atBot P) (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_)
      dsimp [P']
      rw [censoredLimitMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Iic,
        cdf_eq_real, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono Set.inter_subset_left)
    obtain ⟨t₀, ht₀⟩ := ((hbot.eventually (gt_mem_nhds (by positivity :
      0 < min (ε / (16 * B)) ((ε / 2) * η / (4 * B))))).and
      (eventually_le_atBot (min (-R - 1) (M - 1)))).exists
    exact ⟨t₀, ht₀.2, ht₀.1⟩
  have ha₀_le_M : a₀ < M := by linarith [ha₀_lt, min_le_right (-R - 1) (M - 1)]
  have ha₀_lt_negR : a₀ < -R := by linarith [ha₀_lt, min_le_left (-R - 1) (M - 1)]
  have huc : UniformContinuousOn g (Set.Icc a₀ M) :=
    (isCompact_Icc : IsCompact (Set.Icc a₀ M)).uniformContinuousOn_of_continuous
      hg_cont.continuousOn
  let δ_step : ℝ := min (ε / 16) ((ε / 2) * η / 8)
  have hδ_step : 0 < δ_step := lt_min (by positivity) (by positivity)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ_pos, hρ⟩ := huc δ_step hδ_step
  let N : ℕ := Nat.ceil ((M - a₀) / ρ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let stepLen : ℝ := (M - a₀) / (N : ℝ)
  have hstep_pos : 0 < stepLen := div_pos (by linarith [ha₀_le_M]) (Nat.cast_pos.mpr hN_pos)
  have hstep_lt : stepLen < ρ := by
    have h1 : (M - a₀) / ρ < (N : ℝ) := by
      have hceil : (M - a₀) / ρ ≤ (Nat.ceil ((M - a₀) / ρ) : ℝ) := Nat.le_ceil _
      dsimp [N]; push_cast; linarith
    have h2 : M - a₀ < ρ * (N : ℝ) := by
      have := (div_lt_iff₀ hρ_pos).mp h1; linarith
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr h2
  let t : ℕ → ℝ := fun k ↦ a₀ + (k : ℝ) * stepLen
  let s : ℝ → ℝ := fun x ↦ ∑ k : Fin N, g (t (k.1 + 1)) *
    (Set.Ioc (t k.1) (t (k.1 + 1))).indicator (1 : ℝ → ℝ) x
  have ht_mono : StrictMono t := fun k₁ k₂ hk ↦ by
    dsimp [t]; have hk' : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk
    nlinarith
  have ht_0 : t 0 = a₀ := by dsimp [t]; simp
  have ht_N : t N = M := by
    dsimp [t, stepLen]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hs_eq_on : ∀ x ∈ Set.Ioc a₀ M, |g x - s x| < δ_step := fun x hx ↦ by
    have hx_sub : ∃ k : Fin N, x ∈ Set.Ioc (t k.1) (t (k.1 + 1)) := by
      let S_fin : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ x ≤ t (k.1 + 1)
      have hS_ne : S_fin.Nonempty := by
        refine ⟨⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change x ≤ t ((N - 1) + 1)
        rw [Nat.sub_add_cancel hN_pos, ht_N]; exact hx.2
      let k₀ : Fin N := S_fin.min' hS_ne
      have hk₀_le : x ≤ t (k₀.1 + 1) := (Finset.mem_filter.mp (S_fin.min'_mem hS_ne)).2
      have hk₀_gt : t k₀.1 < x := by
        rcases Nat.eq_zero_or_pos k₀.1 with h0 | hpos
        · rw [h0, ht_0]; exact hx.1
        · by_contra hle
          rw [not_lt] at hle
          let k_prev : Fin N := ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩
          have hmem : k_prev ∈ S_fin := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [k_prev, Nat.sub_add_cancel hpos] using hle⟩
          have hk_le := S_fin.min'_le k_prev hmem
          have hk_lt : k_prev < k₀ := Nat.sub_lt hpos zero_lt_one
          exact hk_lt.not_ge hk_le
      exact ⟨k₀, hk₀_gt, hk₀_le⟩
    obtain ⟨k₀, hk₀⟩ := hx_sub
    have hs_val : s x = g (t (k₀.1 + 1)) := by
      dsimp [s]
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hk₀, Pi.one_apply, mul_one]
      · intro k _ hk_ne
        have hdisj : x ∉ Set.Ioc (t k.1) (t (k.1 + 1)) := by
          intro hxk
          rcases lt_trichotomy k.1 k₀.1 with hlt | heq | hgt
          · have hle : t (k.1 + 1) ≤ t k₀.1 := ht_mono.monotone (by omega)
            linarith [hxk.2, hk₀.1]
          · exact hk_ne (Fin.ext heq)
          · have hle : t (k₀.1 + 1) ≤ t k.1 := ht_mono.monotone (by omega)
            linarith [hk₀.2, hxk.1]
        rw [Set.indicator_of_notMem hdisj, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
    rw [hs_val]
    have hx_mem_Icc : x ∈ Set.Icc a₀ M := ⟨hx.1.le, hx.2⟩
    have htk_mem_Icc : t (k₀.1 + 1) ∈ Set.Icc a₀ M :=
      ⟨ht_0 ▸ ht_mono.monotone (Nat.zero_le _), ht_N ▸ ht_mono.monotone k₀.2⟩
    have hdist : dist x (t (k₀.1 + 1)) < ρ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have h1 : x ≤ t (k₀.1 + 1) := hk₀.2
      have h2 : t (k₀.1 + 1) - t k₀.1 = stepLen := by dsimp [t]; push_cast; ring
      constructor <;> linarith [hk₀.1]
    exact hρ x hx_mem_Icc (t (k₀.1 + 1)) htk_mem_Icc hdist
  have hs_val_mem : ∀ x, |s x| ≤ B := fun x ↦ by
    by_cases hx : x ∈ Set.Ioc a₀ M
    · obtain ⟨k₀, hk₀⟩ : ∃ k : Fin N, x ∈ Set.Ioc (t k.1) (t (k.1 + 1)) := by
        let S_fin : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ x ≤ t (k.1 + 1)
        have hS_ne : S_fin.Nonempty := by
          refine ⟨⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          change x ≤ t ((N - 1) + 1)
          rw [Nat.sub_add_cancel hN_pos, ht_N]; exact hx.2
        let k₀ : Fin N := S_fin.min' hS_ne
        have hk₀_le : x ≤ t (k₀.1 + 1) := (Finset.mem_filter.mp (S_fin.min'_mem hS_ne)).2
        have hk₀_gt : t k₀.1 < x := by
          rcases Nat.eq_zero_or_pos k₀.1 with h0 | hpos
          · rw [h0, ht_0]; exact hx.1
          · by_contra hle; rw [not_lt] at hle
            let k_prev : Fin N := ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩
            have hmem : k_prev ∈ S_fin := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [k_prev, Nat.sub_add_cancel hpos] using hle⟩
            have hk_le := S_fin.min'_le k_prev hmem
            have hk_lt : k_prev < k₀ := Nat.sub_lt hpos zero_lt_one
            exact hk_lt.not_ge hk_le
        exact ⟨k₀, hk₀_gt, hk₀_le⟩
      have hs_val : s x = g (t (k₀.1 + 1)) := by
        dsimp [s]; rw [Finset.sum_eq_single k₀]
        · rw [Set.indicator_of_mem hk₀, Pi.one_apply, mul_one]
        · intro k _ hk_ne
          have hdisj : x ∉ Set.Ioc (t k.1) (t (k.1 + 1)) := by
            intro hxk
            rcases lt_trichotomy k.1 k₀.1 with hlt | heq | hgt
            · have hle : t (k.1 + 1) ≤ t k₀.1 := ht_mono.monotone (by omega)
              linarith [hxk.2, hk₀.1]
            · exact hk_ne (Fin.ext heq)
            · have hle : t (k₀.1 + 1) ≤ t k.1 := ht_mono.monotone (by omega)
              linarith [hk₀.2, hxk.1]
          rw [Set.indicator_of_notMem hdisj, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
      rw [hs_val]; exact hg_le _
    · have hs0 : s x = 0 := by
        dsimp [s]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : x ∉ Set.Ioc (t k.1) (t (k.1 + 1)) := fun hxk ↦
          hx ⟨(ht_0 ▸ ht_mono.monotone (Nat.zero_le k.1)).trans_lt hxk.1,
            hxk.2.trans (ht_N ▸ ht_mono.monotone k.2)⟩
        rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [hs0, abs_zero]; exact hB_pos.le
  have hs_zero_le : ∀ x ≤ a₀, s x = 0 := fun x hx ↦ by
    dsimp [s]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : x ∉ Set.Ioc (t k.1) (t (k.1 + 1)) := fun hxk ↦
      (ht_0 ▸ ht_mono.monotone (Nat.zero_le k.1)).not_gt (hxk.1.trans_le hx)
    rw [Set.indicator_of_notMem hnot, mul_zero]
  have hs_zero_gt : ∀ x > M, s x = 0 := fun x hx ↦ by
    dsimp [s]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : x ∉ Set.Ioc (t k.1) (t (k.1 + 1)) := fun hxk ↦
      hx.not_ge (hxk.2.trans (ht_N ▸ ht_mono.monotone k.2))
    rw [Set.indicator_of_notMem hnot, mul_zero]
  have hg_zero_le : ∀ x ≤ a₀, g x = 0 := fun x hx ↦
    hg_zero_of x (fun hIcc ↦ by linarith [hIcc.1, ha₀_lt_negR])
  have hg_sub_s_le : ∀ x, |g x - s x| ≤
      δ_step + B * (Set.Ioi M).indicator (1 : ℝ → ℝ) x := fun x ↦ by
    by_cases hx_le : x ≤ a₀
    · rw [hg_zero_le x hx_le, hs_zero_le x hx_le, sub_zero, abs_zero]
      exact add_nonneg hδ_step.le
        (mul_nonneg hB_pos.le (Set.indicator_apply_nonneg fun _ ↦ zero_le_one))
    · by_cases hx_gt : M < x
      · rw [hs_zero_gt x hx_gt, sub_zero, Set.indicator_of_mem hx_gt, Pi.one_apply, mul_one]
        exact (hg_le x).trans (le_add_of_nonneg_left hδ_step.le)
      · have hx_mem : x ∈ Set.Ioc a₀ M := ⟨not_le.mp hx_le, not_lt.mp hx_gt⟩
        exact (hs_eq_on x hx_mem).le.trans
          (le_add_of_nonneg_right (mul_nonneg hB_pos.le
            (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)))
  let g_step : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : Fin n,
    kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
      (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
      s (censoredTime (T i) (C i) ω)
  let cg : ℝ := ∫ x, s x ∂P'
  have hs_meas : Measurable s :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  have hs_int : Integrable s P' :=
    (integrable_const B).mono' hs_meas.aestronglyMeasurable (ae_of_all _ hs_val_mem)
  have hg_step_tend : TendstoInMeasure μ g_step atTop (fun _ ↦ cg) := by
    have hg_step_eq : g_step = fun n ω ↦ ∑ k : Fin N, g (t (k.1 + 1)) *
        ∑ i : Fin n,
          kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
            (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
            (Set.Ioc (t k.1) (t (k.1 + 1))).indicator (1 : ℝ → ℝ)
              (censoredTime (T i) (C i) ω) := by
      ext n ω; dsimp [g_step, s]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hcg_eq : cg = ∑ k : Fin N, g (t (k.1 + 1)) * P'.real (Set.Ioc (t k.1) (t (k.1 + 1))) := by
      dsimp [cg, s]
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_indicator_one measurableSet_Ioc]
      · intro k _
        exact ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _
    rw [hg_step_eq, hcg_eq]
    refine tendstoInMeasure_finset_sum_const Finset.univ _ _ fun k _ ↦ ?_
    have htk1_le_M : t (k.1 + 1) ≤ M := ht_N ▸ ht_mono.monotone k.2
    have htk1_mem : t (k.1 + 1) ∈ posObsSet P Q := isLowerSet_posObsSet P Q htk1_le_M hM_mem
    have htk_le : t k.1 ≤ t (k.1 + 1) := ht_mono.monotone (Nat.le_succ _)
    exact tendstoInMeasure_const_mul _
      (tendstoInMeasure_sum_kmWeight_indicator_Ioc hpair hTC hT hC htk1_mem htk_le)
  let errFun : ℝ → ℝ := fun x ↦ |φm x - g x| + δ_step + B * (Set.Ioi M).indicator (1 : ℝ → ℝ) x
  have herr_meas : Measurable errFun :=
    ((continuous_abs.measurable.comp (hφm_meas.sub hg_meas)).add measurable_const).add
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioi))
  have herr_nn : ∀ x, 0 ≤ errFun x := fun x ↦ by
    dsimp [errFun]; positivity [Set.indicator_apply_nonneg (s := Set.Ioi M) (f := (1 : ℝ → ℝ))
      (a := x) fun _ ↦ zero_le_one]
  have herr_int : Integrable errFun P' :=
    ((hφm_int.sub hg_int).abs.add (integrable_const δ_step)).add
      (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul B)
  have herr_int_bound : ∫ x, errFun x ∂P' < min (ε / 4) ((ε / 2) * η) := by
    have heq : (∫ x, errFun x ∂P') =
        (∫ x, |φm x - g x| ∂P') + (∫ _, δ_step ∂P') +
          B * P'.real (Set.Ioi M) := by
      dsimp [errFun]
      rw [integral_add
        (f := fun x ↦ |φm x - g x| + δ_step)
        (g := fun x ↦ B * (Set.Ioi M).indicator (1 : ℝ → ℝ) x)
        ((hφm_int.sub hg_int).abs.add (integrable_const δ_step))
        (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul B),
        integral_add (f := fun x ↦ |φm x - g x|) (g := fun _ ↦ δ_step)
          (hφm_int.sub hg_int).abs (integrable_const δ_step),
        integral_const_mul, integral_indicator_one measurableSet_Ioi]
    rw [heq]
    have h1 : (∫ x, |φm x - g x| ∂P') ≤ r := by
      simpa only [Real.norm_eq_abs] using hg_int_sub
    have h2 : (∫ _, δ_step ∂P') ≤ δ_step := by
      rw [integral_const, smul_eq_mul]
      have hmass_le : P'.real Set.univ ≤ 1 := by
        dsimp [P']
        rw [censoredLimitMeasure_def, measureReal_def, Measure.restrict_apply_univ,
          ← measureReal_def]
        exact measureReal_le_one
      exact mul_le_of_le_one_left hδ_step.le hmass_le
    have h3 : B * P'.real (Set.Ioi M) < min (ε / 16) ((ε / 2) * η / 4) := by
      have hm_lt := lt_min_iff.mp hM_tail
      rw [lt_min_iff]
      constructor
      · calc B * P'.real (Set.Ioi M) < B * (ε / (16 * B)) :=
            mul_lt_mul_of_pos_left hm_lt.1 hB_pos
          _ = ε / 16 := by field_simp [hB_pos.ne']
      · calc B * P'.real (Set.Ioi M) < B * ((ε / 2) * η / (4 * B)) :=
            mul_lt_mul_of_pos_left hm_lt.2 hB_pos
          _ = (ε / 2) * η / 4 := by field_simp [hB_pos.ne']
    have hr_le : r ≤ ε / 16 ∧ r ≤ (ε / 2) * η / 8 := ⟨min_le_left _ _, min_le_right _ _⟩
    have hδ_le : δ_step ≤ ε / 16 ∧ δ_step ≤ (ε / 2) * η / 8 :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    rw [lt_min_iff]; constructor <;> linarith [lt_min_iff.mp h3]
  have hcg_close : |cg - ∫ x, φm x ∂P'| ≤ ε / 4 := by
    have hsub : |cg - ∫ x, φm x ∂P'| ≤ ∫ x, |s x - φm x| ∂P' := by
      dsimp [cg]
      rw [← integral_sub hs_int hφm_int]
      exact abs_integral_le_integral_abs
    have hle : ∫ x, |s x - φm x| ∂P' ≤ ∫ x, errFun x ∂P' := by
      refine integral_mono ((hs_int.sub hφm_int).abs) herr_int fun x ↦ ?_
      have htri : |s x - φm x| ≤ |φm x - g x| + |g x - s x| := by
        rw [abs_sub_comm (s x) (φm x)]
        have heq : φm x - s x = (φm x - g x) + (g x - s x) := by ring
        rw [heq]; exact abs_add_le _ _
      exact htri.trans (by dsimp [errFun]; linarith [hg_sub_s_le x])
    exact (hsub.trans hle).trans (herr_int_bound.le.trans (min_le_left _ _))
  let d_bound : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : Fin n,
    kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
      (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i *
      errFun (censoredTime (T i) (C i) ω)
  refine ⟨g_step, cg, d_bound, hg_step_tend, hcg_close, ?_, ?_, ?_, ?_⟩
  · intro n ω
    dsimp [f_meas, g_step, d_bound]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (kmWeight_nonneg _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (kmWeight_nonneg _ _ _)
    have htri : |φm (censoredTime (T i) (C i) ω) - s (censoredTime (T i) (C i) ω)| ≤
        |φm (censoredTime (T i) (C i) ω) - g (censoredTime (T i) (C i) ω)| +
          |g (censoredTime (T i) (C i) ω) - s (censoredTime (T i) (C i) ω)| := by
      have heq : φm (censoredTime (T i) (C i) ω) - s (censoredTime (T i) (C i) ω) =
          (φm (censoredTime (T i) (C i) ω) - g (censoredTime (T i) (C i) ω)) +
            (g (censoredTime (T i) (C i) ω) - s (censoredTime (T i) (C i) ω)) := by ring
      rw [heq]; exact abs_add_le _ _
    exact htri.trans (by dsimp [errFun]; linarith [hg_sub_s_le (censoredTime (T i) (C i) ω)])
  · intro n
    exact integrable_sum_kmWeight_mul (T := fun i : Fin n ↦ T i.1) (C := fun i : Fin n ↦ C i.1)
      (hIndep.precomp Fin.val_injective) (fun i ↦ hTC i.1) (fun i ↦ hT i.1)
      (fun i ↦ hC i.1) herr_meas herr_nn herr_int
  · intro n ω
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (kmWeight_nonneg _ _ _) (herr_nn _)
  · refine Eventually.of_forall fun n ↦ ?_
    have hstute := integral_sum_kmWeight_mul_le (T := fun i : Fin n ↦ T i.1)
      (C := fun i : Fin n ↦ C i.1) (hIndep.precomp Fin.val_injective)
      (fun i ↦ hTC i.1) (fun i ↦ hT i.1) (fun i ↦ hC i.1) herr_meas herr_nn herr_int
    exact hstute.trans_lt (herr_int_bound.trans_le (min_le_right _ _))

/-- Convergence in probability of total Kaplan–Meier weight $\sum_{i=1}^n W_{i:n}$ to
$P'(\mathbb{R}) = P(\mathrm{posObsSet}(P, Q))$. -/
theorem tendstoInMeasure_sum_kmWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n,
        kmWeight (fun j : Fin n ↦ censoredTime (T j) (C j) ω)
          (fun j : Fin n ↦ eventIndicator (T j) (C j) ω) i)
      atTop (fun _ ↦ P.real (posObsSet P Q)) := by
  let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
  have hconst := tendstoInMeasure_sum_kmWeight_mul hIndep hTC hT hC
    (φ := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
  have hint_eq : (∫ _ : ℝ, (1 : ℝ) ∂(censoredLimitMeasure P Q)) = P.real (posObsSet P Q) := by
    rw [integral_const, smul_eq_mul, mul_one, censoredLimitMeasure_def, measureReal_def,
      Measure.restrict_apply_univ, ← measureReal_def]
  simpa [hint_eq] using hconst

/-- Convergence in probability of the off-diagonal Kaplan–Meier weight sum
$\sum_{i \ne j} W_{i:n} W_{j:n}$ to $P(\mathrm{posObsSet}(P, Q))^2$. -/
theorem tendstoInMeasure_offDiag_sum_kmWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : ℕ → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
        kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j)
      atTop (fun _ ↦ (P.real (posObsSet P Q)) ^ 2) := by
  have heq : (fun n ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
        (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i *
      kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
        (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) j) =
      fun n ω ↦
        (∑ i : Fin n, kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i) *
        (∑ i : Fin n, kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i) -
        ∑ i : Fin n, kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
          (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i ^ 2 := by
    ext n ω
    let W : Fin n → ℝ := fun i ↦
      kmWeight (fun k : Fin n ↦ censoredTime (T k) (C k) ω)
        (fun k : Fin n ↦ eventIndicator (T k) (C k) ω) i
    calc (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, W i * W j)
        = ∑ i : Fin n, (∑ j : Fin n, W i * W j - W i * W i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W i * W j) (Finset.mem_univ i)]
          ring
      _ = (∑ i : Fin n, ∑ j : Fin n, W i * W j) - ∑ i : Fin n, W i ^ 2 := by
          rw [Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (sq (W i)).symm
      _ = (∑ i : Fin n, W i) * (∑ j : Fin n, W j) - ∑ i : Fin n, W i ^ 2 := by
          rw [Finset.sum_mul_sum]
  rw [heq, sq, show (P.real (posObsSet P Q)) * (P.real (posObsSet P Q)) =
    (P.real (posObsSet P Q)) * (P.real (posObsSet P Q)) - 0 by ring]
  exact tendstoInMeasure_sub_const
    (tendstoInMeasure_mul_const
      (tendstoInMeasure_sum_kmWeight hIndep hTC hT hC)
      (tendstoInMeasure_sum_kmWeight hIndep hTC hT hC))
    (tendstoInMeasure_sum_kmWeight_sq hIndep hTC hT hC)

end OneSampleIntegrals

end Papers.arxiv_1901_00833

