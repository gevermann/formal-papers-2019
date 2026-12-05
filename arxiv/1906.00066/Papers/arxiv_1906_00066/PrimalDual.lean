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

public import Papers.arxiv_1906_00066.ProbSetup

/-!
# General Primal Fairness Problem, Lagrangian Duality, and Optimal Score (`prop:rstar`)

This module formalizes general linear conditional-mean fairness constraints (`eqn:fairnessLinIneq`),
the primal Lagrangian (`eqn:Lagrangian1`), the closed-form optimal score `rStar` (Proposition 1,
`prop:rstar`: global optimality and almost-sure uniqueness in both extended-real and integrable
settings), weak duality, and convexity of the general dual objective (`eqn:dualGeneral`).

## Main declarations

- `Papers.arxiv_1906_00066.LinearFairnessFeasible`: general linear conditional-mean fairness
  constraints (`eqn:fairnessLinIneq`).
- `Papers.arxiv_1906_00066.generalMu`, `Papers.arxiv_1906_00066.primalLagrangianEReal`,
  `Papers.arxiv_1906_00066.primalLagrangian`, `Papers.arxiv_1906_00066.generalDualObj`:
  Lagrangian and general dual objective (`eqn:mu`, `eqn:Lagrangian1`, `eqn:dualGeneral`).
- `Papers.arxiv_1906_00066.primalLagrangianEReal_le_generalDualObj`,
  `Papers.arxiv_1906_00066.primalLagrangianEReal_rStar_eq_generalDualObj`,
  `Papers.arxiv_1906_00066.primalLagrangianEReal_eq_generalDualObj_iff_ae`,
  `Papers.arxiv_1906_00066.primalLagrangian_le_generalDualObj`: Proposition 1 (`prop:rstar`).
- `Papers.arxiv_1906_00066.weak_duality_linearFairness`,
  `Papers.arxiv_1906_00066.convexOn_generalDualObj`: weak duality and dual convexity.

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Sections 2.2–3 up to Eq. `(eqn:dualGeneral)`,
Prop. `prop:rstar`, and Section `sec:proof:rstar`, `20-1143.tex:1491`).

## Formalization notes

None in this module; see `Papers/arxiv-1906.00066/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

section CoreDefs

variable {Ω 𝒳 ιL ιJ : Type*}

/-- General linear conditional-mean fairness constraints (`eqn:fairnessLinIneq`, `20-1143.tex:183`):
$\sum_{j \in \iota_J} b_{lj}\, \mathbb{E}[r'(X) \mid \mathcal{E}_{lj}] \le c_l$ for all $l$. -/
def LinearFairnessFeasible [MeasurableSpace Ω] [Fintype ιJ] (P : Measure Ω) (X : Ω → 𝒳)
    (b : ιL → ιJ → ℝ) (c : ιL → ℝ) (E : ιL → ιJ → Set Ω) (r' : 𝒳 → ℝ) : Prop :=
  ∀ l : ιL, ∑ j : ιJ, b l j * condMean P (E l j) (fun ω ↦ r' (X ω)) ≤ c l

/-- Definitional expansion of `LinearFairnessFeasible`. -/
lemma linearFairnessFeasible_iff [MeasurableSpace Ω] [Fintype ιJ] (P : Measure Ω) (X : Ω → 𝒳)
    (b : ιL → ιJ → ℝ) (c : ιL → ℝ) (E : ιL → ιJ → Set Ω) (r' : 𝒳 → ℝ) :
    LinearFairnessFeasible P X b c E r' ↔
      ∀ l : ιL, ∑ j : ιJ, b l j * condMean P (E l j) (fun ω ↦ r' (X ω)) ≤ c l := by
  unfold LinearFairnessFeasible; rfl

/-- Linear modifier function
$\mu(x) = \sum_{l,j} \lambda_l b_{lj} \Pr(\mathcal{E}_{lj} \mid X = x) / \Pr(\mathcal{E}_{lj})$
(`eqn:mu`, `20-1143.tex:268`). -/
noncomputable def generalMu [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype ιL] [Fintype ιJ]
    (P : Measure Ω) (X : Ω → 𝒳) (b : ιL → ιJ → ℝ) (E : ιL → ιJ → Set Ω)
    (lam : ιL → ℝ) (x : 𝒳) : ℝ :=
  ∑ l : ιL, ∑ j : ιJ, lam l * b l j * (condProbEventFun P X (E l j) x / P.real (E l j))

/-- Definitional expansion of `generalMu`. -/
lemma generalMu_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype ιL] [Fintype ιJ]
    (P : Measure Ω) (X : Ω → 𝒳) (b : ιL → ιJ → ℝ) (E : ιL → ιJ → Set Ω)
    (lam : ιL → ℝ) (x : 𝒳) :
    generalMu P X b E lam x =
      ∑ l : ιL, ∑ j : ιJ, lam l * b l j * (condProbEventFun P X (E l j) x / P.real (E l j)) := by
  unfold generalMu; rfl

/-- Extended-real primal Lagrangian (`eqn:Lagrangian1`, `20-1143.tex:244`) guarding boundary values
$q(x) \in \{0, 1\}$. -/
noncomputable def primalLagrangianEReal [MeasurableSpace Ω] [Fintype ιL] [Fintype ιJ]
    (P : Measure Ω) (X : Ω → 𝒳) (r : 𝒳 → ℝ) (b : ιL → ιJ → ℝ) (c : ιL → ℝ)
    (E : ιL → ιJ → Set Ω) (lam : ιL → ℝ) (q : 𝒳 → ℝ) : EReal :=
  -((∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P : ℝ≥0∞) : EReal) -
    ((∑ l : ιL, ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) -
      ∑ l : ιL, c l * lam l : ℝ) : EReal)

/-- Definitional expansion of `primalLagrangianEReal`. -/
lemma primalLagrangianEReal_def [MeasurableSpace Ω] [Fintype ιL] [Fintype ιJ]
    (P : Measure Ω) (X : Ω → 𝒳) (r : 𝒳 → ℝ) (b : ιL → ιJ → ℝ) (c : ιL → ℝ)
    (E : ιL → ιJ → Set Ω) (lam : ιL → ℝ) (q : 𝒳 → ℝ) :
    primalLagrangianEReal P X r b c E lam q =
      -((∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P : ℝ≥0∞) : EReal) -
        ((∑ l : ιL, ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) -
          ∑ l : ιL, c l * lam l : ℝ) : EReal) := by
  unfold primalLagrangianEReal; rfl

/-- Real-valued primal Lagrangian (`eqn:Lagrangian1`, `20-1143.tex:244`). -/
noncomputable def primalLagrangian [MeasurableSpace Ω] [Fintype ιL] [Fintype ιJ]
    (P : Measure Ω) (X : Ω → 𝒳) (r : 𝒳 → ℝ) (b : ιL → ιJ → ℝ) (c : ιL → ℝ)
    (E : ιL → ιJ → Set Ω) (lam : ιL → ℝ) (q : 𝒳 → ℝ) : ℝ :=
  -(∫ ω, binaryCrossEntropy (r (X ω)) (q (X ω)) ∂P) -
    ∑ l : ιL, ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) +
      ∑ l : ιL, c l * lam l

/-- Definitional expansion of `primalLagrangian`. -/
lemma primalLagrangian_def [MeasurableSpace Ω] [Fintype ιL] [Fintype ιJ]
    (P : Measure Ω) (X : Ω → 𝒳) (r : 𝒳 → ℝ) (b : ιL → ιJ → ℝ) (c : ιL → ℝ)
    (E : ιL → ιJ → Set Ω) (lam : ιL → ℝ) (q : 𝒳 → ℝ) :
    primalLagrangian P X r b c E lam q =
      -(∫ ω, binaryCrossEntropy (r (X ω)) (q (X ω)) ∂P) -
        ∑ l : ιL, ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) +
          ∑ l : ιL, c l * lam l := by
  unfold primalLagrangian; rfl

end CoreDefs

variable {Ω 𝒳 ιL ιJ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype ιL] [Fintype ιJ]

/-- Measurability of `generalMu`. -/
@[fun_prop] theorem generalMu_measurable (P : Measure Ω) (X : Ω → 𝒳)
    (b : ιL → ιJ → ℝ) (E : ιL → ιJ → Set Ω) (lam : ιL → ℝ) :
    Measurable (generalMu P X b E lam) := by
  unfold generalMu
  refine Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact measurable_const.mul ((condProbEventFun_measurable P X (E l j)).div_const _)

/-- Uniform pointwise bound on `|generalMu P X b E lam x|` when `0 < P.real (E l j)`. -/
theorem abs_generalMu_le (P : Measure Ω) (X : Ω → 𝒳) (b : ιL → ιJ → ℝ)
    (E : ιL → ιJ → Set Ω) (hE_pos : ∀ l j, 0 < P.real (E l j)) (lam : ιL → ℝ) (x : 𝒳) :
    |generalMu P X b E lam x| ≤
      ∑ l : ιL, ∑ j : ιJ, |lam l * b l j| / P.real (E l j) := by
  rw [generalMu_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hmem := condProbEventFun_mem_Icc P X (E l j) x
  rw [abs_mul, abs_div, abs_of_nonneg hmem.1, abs_of_pos (hE_pos l j), div_eq_mul_inv,
    div_eq_mul_inv]
  calc |lam l * b l j| * (condProbEventFun P X (E l j) x * (P.real (E l j))⁻¹)
      ≤ |lam l * b l j| * (1 * (P.real (E l j))⁻¹) := by
        gcongr; exact hmem.2
    _ = |lam l * b l j| * (P.real (E l j))⁻¹ := by ring

/-- Linearity of `generalMu` in the dual multiplier vector `lam`. -/
theorem generalMu_add (P : Measure Ω) (X : Ω → 𝒳) (b : ιL → ιJ → ℝ)
    (E : ιL → ιJ → Set Ω) (lam₁ lam₂ : ιL → ℝ) (x : 𝒳) :
    generalMu P X b E (lam₁ + lam₂) x = generalMu P X b E lam₁ x + generalMu P X b E lam₂ x := by
  simp only [generalMu_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem generalMu_smul (P : Measure Ω) (X : Ω → 𝒳) (b : ιL → ιJ → ℝ)
    (E : ιL → ιJ → Set Ω) (a : ℝ) (lam : ιL → ℝ) (x : 𝒳) :
    generalMu P X b E (a • lam) x = a * generalMu P X b E lam x := by
  simp only [generalMu_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- General dual objective (`eqn:dualGeneral`, `20-1143.tex:287`):
$\mathbb{E}[g(\mu(X); r(X))] + \sum_l c_l \lambda_l$. -/
noncomputable def generalDualObj (P : Measure Ω) (X : Ω → 𝒳) (r : 𝒳 → ℝ)
    (b : ιL → ιJ → ℝ) (c : ιL → ℝ) (E : ιL → ιJ → Set Ω) (lam : ιL → ℝ) : ℝ :=
  (∫ ω, dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω)) ∂P) + ∑ l : ιL, c l * lam l

/-- Definitional expansion of `generalDualObj`. -/
lemma generalDualObj_def (P : Measure Ω) (X : Ω → 𝒳) (r : 𝒳 → ℝ)
    (b : ιL → ιJ → ℝ) (c : ιL → ℝ) (E : ιL → ιJ → Set Ω) (lam : ιL → ℝ) :
    generalDualObj P X r b c E lam =
      (∫ ω, dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω)) ∂P) + ∑ l : ιL, c l * lam l := by
  unfold generalDualObj; rfl

/-- Tower collapse of the fairness penalty term (`20-1143.tex:1500` Eq. `(eqn:Lagrangian2)`)
when every conditioning event has positive probability. -/
theorem fairnessPenalty_eq_integral_generalMu (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (b : ιL → ιJ → ℝ) {E : ιL → ιJ → Set Ω}
    (hE : ∀ l j, MeasurableSet (E l j)) (hE_pos : ∀ l j, 0 < P.real (E l j))
    (lam : ιL → ℝ) {q : 𝒳 → ℝ} (hq_meas : Measurable q) (hq_bdd : ∃ C, ∀ x, |q x| ≤ C) :
    ∑ l : ιL, ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) =
      ∫ ω, generalMu P X b E lam (X ω) * q (X ω) ∂P := by
  obtain ⟨C, hC⟩ := hq_bdd
  have hterm : ∀ l j, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) =
      ∫ ω, (lam l * b l j *
        (condProbEventFun P X (E l j) (X ω) / P.real (E l j))) * q (X ω) ∂P := by
    intro l j
    rw [condMean_eq_integral_condProbEventFun P hX (hE l j) (hE_pos l j) hq_meas ⟨C, hC⟩,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    ring
  have hint : ∀ l j, Integrable (fun ω ↦
      (lam l * b l j * (condProbEventFun P X (E l j) (X ω) / P.real (E l j))) * q (X ω)) P := by
    intro l j
    refine Integrable.of_bound
      ((measurable_const.mul ((condProbEventFun_measurable P X (E l j)).comp hX |>.div_const _)
        |>.mul (hq_meas.comp hX)).aestronglyMeasurable)
      (|lam l * b l j| * (1 / P.real (E l j)) * C) (ae_of_all P fun ω ↦ ?_)
    have hmem := condProbEventFun_mem_Icc P X (E l j) (X ω)
    have hdiv : |condProbEventFun P X (E l j) (X ω) / P.real (E l j)| ≤ 1 / P.real (E l j) := by
      rw [abs_div, abs_of_nonneg hmem.1, abs_of_pos (hE_pos l j)]
      exact div_le_div_of_nonneg_right hmem.2 (hE_pos l j).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)) (hC (X ω)) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (div_nonneg zero_le_one (hE_pos l j).le))
  have hrow_int : ∀ l, ∑ j : ιJ, ∫ ω, (lam l * b l j *
        (condProbEventFun P X (E l j) (X ω) / P.real (E l j))) * q (X ω) ∂P =
      ∫ ω, (∑ j : ιJ, (lam l * b l j *
        (condProbEventFun P X (E l j) (X ω) / P.real (E l j))) * q (X ω)) ∂P := fun l ↦ by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint l j]
  have hrow_able : ∀ l, Integrable (fun ω ↦ ∑ j : ιJ, (lam l * b l j *
      (condProbEventFun P X (E l j) (X ω) / P.real (E l j))) * q (X ω)) P := fun l ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint l j
  simp_rw [hterm, hrow_int]
  rw [← integral_finsetSum Finset.univ fun l _ ↦ hrow_able l]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  simp only [← Finset.sum_mul, generalMu_def]

/-- Single-expectation Lagrangian formula (`20-1143.tex:1500` Eq. `(eqn:Lagrangian2)`) for
interior score functions $q : \mathcal{X} \to (0, 1)$ and positive-measure conditioning events. -/
theorem primalLagrangian_eq_expectation (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (r : 𝒳 → ℝ) (b : ιL → ιJ → ℝ) (c : ιL → ℝ)
    {E : ιL → ιJ → Set Ω} (hE : ∀ l j, MeasurableSet (E l j))
    (hE_pos : ∀ l j, 0 < P.real (E l j)) (lam : ιL → ℝ) {q : 𝒳 → ℝ}
    (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Ioo 0 1)
    (hbce_int : Integrable (fun ω ↦ binaryCrossEntropy (r (X ω)) (q (X ω))) P) :
    primalLagrangian P X r b c E lam q =
      ∫ ω, (-binaryCrossEntropy (r (X ω)) (q (X ω)) - generalMu P X b E lam (X ω) * q (X ω)) ∂P +
        ∑ l : ιL, c l * lam l := by
  have hq_bdd : ∃ C, ∀ x, |q x| ≤ C := ⟨1, fun x ↦ by
    rw [abs_of_nonneg (hq_mem x).1.le]; exact (hq_mem x).2.le⟩
  have hμq_int : Integrable (fun ω ↦ generalMu P X b E lam (X ω) * q (X ω)) P := by
    refine Integrable.of_bound
      (((generalMu_measurable P X b E lam).comp hX).mul (hq_meas.comp hX)).aestronglyMeasurable
      ((∑ l : ιL, ∑ j : ιJ, |lam l * b l j| / P.real (E l j)) * 1) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_mem (X ω)).1.le]
    exact mul_le_mul (abs_generalMu_le P X b E hE_pos lam (X ω)) (hq_mem (X ω)).2.le
      (hq_mem (X ω)).1.le (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
        div_nonneg (abs_nonneg _) (hE_pos l j).le)
  have hneg_int : Integrable (fun ω ↦ -binaryCrossEntropy (r (X ω)) (q (X ω))) P :=
    hbce_int.neg
  have hsub_eq : ∫ ω, (-binaryCrossEntropy (r (X ω)) (q (X ω)) -
        generalMu P X b E lam (X ω) * q (X ω)) ∂P =
      -(∫ ω, binaryCrossEntropy (r (X ω)) (q (X ω)) ∂P) -
        ∫ ω, generalMu P X b E lam (X ω) * q (X ω) ∂P := by
    rw [integral_sub hneg_int hμq_int, integral_neg]
  rw [primalLagrangian_def,
    fairnessPenalty_eq_integral_generalMu P hX b hE hE_pos lam hq_meas hq_bdd, hsub_eq]

private lemma integrable_dualSurrogate_generalMu (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (b : ιL → ιJ → ℝ) (E : ιL → ιJ → Set Ω)
    (hE_pos : ∀ l j, 0 < P.real (E l j)) (lam : ιL → ℝ) :
    Integrable (fun ω ↦ dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω))) P := by
  have hm_comp : Measurable (fun ω ↦ (generalMu P X b E lam (X ω), r (X ω))) :=
    ((generalMu_measurable P X b E lam).comp hX).prodMk (hr_meas.comp hX)
  have hsub_meas : Measurable (fun ω ↦ dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω))) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ dualSurrogate p.1 p.2) (Set.univ ×ˢ Icc 0 1) :=
      continuousOn_dualSurrogate
    have hcont_sub : Continuous (fun p : (Set.univ ×ˢ Icc (0 : ℝ) 1) ↦
        dualSurrogate p.1.1 p.1.2) := continuousOn_iff_continuous_domRestrict.mp hcont
    let f_sub : Ω → (Set.univ ×ˢ Icc (0 : ℝ) 1) :=
      fun ω ↦ ⟨(generalMu P X b E lam (X ω), r (X ω)), ⟨trivial, hr_mem (X ω)⟩⟩
    have hf_sub : Measurable f_sub := hm_comp.subtype_mk (h := fun ω ↦ ⟨trivial, hr_mem (X ω)⟩)
    exact (hcont_sub.measurable.comp hf_sub)
  refine Integrable.of_bound hsub_meas.aestronglyMeasurable
    (Real.log 2 + ∑ l : ιL, ∑ j : ιJ, |lam l * b l j| / P.real (E l j)) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_dualSurrogate_le _ (hr_mem _)).trans
    (add_le_add_right (abs_generalMu_le P X b E hE_pos lam (X ω)) _)

private lemma binaryCrossEntropyEReal_rStar_toReal_eq (μ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    binaryCrossEntropyEReal r (rStar μ r) =
      ((-dualSurrogate μ r - μ * rStar μ r : ℝ) : EReal) := by
  have he := dualSurrogate_eq_ereal μ hr
  have hmem := rStar_mem_Icc μ hr
  by_cases h0 : rStar μ r = 0
  · by_cases hr0 : r = 0
    · subst hr0; rw [dualSurrogate_def, h0]; simp
    · exfalso
      have he' := he
      rw [h0, binaryCrossEntropyEReal_zero_right_of_ne hr0] at he'
      simp at he'
  · by_cases h1 : rStar μ r = 1
    · by_cases hr1 : r = 1
      · subst hr1; rw [dualSurrogate_def, h1]; simp
      · exfalso
        have he' := he
        rw [h1, binaryCrossEntropyEReal_one_right_of_ne hr1] at he'
        simp at he'
    · have hIoo : rStar μ r ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0),
        lt_of_le_of_ne hmem.2 h1⟩
      rw [binaryCrossEntropyEReal_of_mem_Ioo r hIoo, dualSurrogate_def]
      norm_cast; ring

private lemma aemeasurable_toENNReal_binaryCrossEntropyEReal {P : Measure Ω} {X : Ω → 𝒳}
    (hX : Measurable X) {r q : 𝒳 → ℝ} (hr_meas : Measurable r) (hq_meas : Measurable q)
    (hq_mem : ∀ x, q x ∈ Icc 0 1) :
    AEMeasurable (fun ω ↦ (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal) P := by
  have hbce_meas : Measurable (fun x ↦ binaryCrossEntropy (r x) (q x)) := by
    simp_rw [binaryCrossEntropy_def]
    exact (hr_meas.neg.mul (Real.measurable_log.comp hq_meas)).sub
      ((measurable_const.sub hr_meas).mul
        (Real.measurable_log.comp (measurable_const.sub hq_meas)))
  have hm1 : Measurable (fun x ↦ if q x = 0 then (if r x = 0 then (0 : ℝ≥0∞) else ⊤)
      else if q x = 1 then (if r x = 1 then 0 else ⊤)
      else ENNReal.ofReal (binaryCrossEntropy (r x) (q x))) :=
    Measurable.ite (hq_meas (measurableSet_singleton 0))
      (Measurable.ite (hr_meas (measurableSet_singleton 0)) measurable_const measurable_const)
      (Measurable.ite (hq_meas (measurableSet_singleton 1))
        (Measurable.ite (hr_meas (measurableSet_singleton 1)) measurable_const measurable_const)
        (ENNReal.measurable_ofReal.comp hbce_meas))
  have heq_m : (fun ω ↦ (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal) =
      fun ω ↦ (if q (X ω) = 0 then (if r (X ω) = 0 then (0 : ℝ≥0∞) else ⊤)
        else if q (X ω) = 1 then (if r (X ω) = 1 then 0 else ⊤)
        else ENNReal.ofReal (binaryCrossEntropy (r (X ω)) (q (X ω)))) := by
    ext ω
    by_cases hq0 : q (X ω) = 0
    · by_cases hr0 : r (X ω) = 0 <;> simp [binaryCrossEntropyEReal_def, hq0, hr0]
    · by_cases hq1 : q (X ω) = 1
      · by_cases hr1 : r (X ω) = 1 <;> simp [binaryCrossEntropyEReal_def, hq1, hr1]
      · have hIoo : q (X ω) ∈ Ioo 0 1 := ⟨lt_of_le_of_ne (hq_mem (X ω)).1 (Ne.symm hq0),
          lt_of_le_of_ne (hq_mem (X ω)).2 hq1⟩
        rw [binaryCrossEntropyEReal_of_mem_Ioo _ hIoo, EReal.real_coe_toENNReal]
        simp [hq0, hq1]
  rw [heq_m]
  exact (hm1.comp hX).aemeasurable

/-- Proposition 1 (`prop:rstar`, `20-1143.tex:253-270`), upper bound:
for every measurable score function $q : \mathcal{X} \to [0, 1]$ and positive-measure conditioning
events, $L(q, \lambda) \le \mathbb{E}[g(\mu(X); r(X))] + \sum_l c_l \lambda_l$. -/
theorem primalLagrangianEReal_le_generalDualObj (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (b : ιL → ιJ → ℝ) (c : ιL → ℝ) {E : ιL → ιJ → Set Ω}
    (hE : ∀ l j, MeasurableSet (E l j)) (hE_pos : ∀ l j, 0 < P.real (E l j))
    (lam : ιL → ℝ) {q : 𝒳 → ℝ} (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Icc 0 1) :
    primalLagrangianEReal P X r b c E lam q ≤ (generalDualObj P X r b c E lam : EReal) := by
  have hq_bdd : ∃ C, ∀ x, |q x| ≤ C := ⟨1, fun x ↦ by
    rw [abs_of_nonneg (hq_mem x).1]; exact (hq_mem x).2⟩
  have hpen := fairnessPenalty_eq_integral_generalMu P hX b hE hE_pos lam hq_meas hq_bdd
  rw [primalLagrangianEReal_def, hpen, generalDualObj_def]
  set I := ∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P
  rcases eq_or_ne I ⊤ with htop | hfin
  · rw [htop]; simp
  · have hμq_int : Integrable (fun ω ↦ generalMu P X b E lam (X ω) * q (X ω)) P := by
      refine Integrable.of_bound
        (((generalMu_measurable P X b E lam).comp hX).mul (hq_meas.comp hX)).aestronglyMeasurable
        (∑ l : ιL, ∑ j : ιJ, |lam l * b l j| / P.real (E l j)) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_mem (X ω)).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hq_mem (X ω)).2).trans
        (abs_generalMu_le P X b E hE_pos lam (X ω))
    have hbce_meas :=
      aemeasurable_toENNReal_binaryCrossEntropyEReal (P := P) hX hr_meas hq_meas hq_mem
    have hne_top_ae : ∀ᵐ ω ∂P, binaryCrossEntropyEReal (r (X ω)) (q (X ω)) ≠ ⊤ := by
      have hae := ae_lt_top' hbce_meas hfin
      filter_upwards [hae] with ω hlt he
      rw [he] at hlt
      simp at hlt
    have hbce_real_int : Integrable (fun ω ↦
        (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal) P := by
      have h_eq : (fun ω ↦ (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal) =
          fun ω ↦ ((binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal).toReal := by
        ext ω
        rw [EReal.toReal_toENNReal (binaryCrossEntropyEReal_nonneg (hr_mem _) (hq_mem _))]
      rw [h_eq]
      exact integrable_toReal_of_lintegral_ne_top hbce_meas hfin
    have hI_real : I = ENNReal.ofReal
        (∫ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hbce_real_int
        (ae_of_all P fun ω ↦ EReal.toReal_nonneg
          (binaryCrossEntropyEReal_nonneg (hr_mem _) (hq_mem _)))]
      refine lintegral_congr_ae ?_
      filter_upwards [hne_top_ae] with ω hω
      exact EReal.toENNReal_of_ne_top hω
    have hI_eq : (I : EReal) =
        ((∫ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal ∂P : ℝ) : EReal) := by
      rw [hI_real, EReal.coe_ennreal_ofReal,
        max_eq_left (integral_nonneg fun ω ↦ EReal.toReal_nonneg
          (binaryCrossEntropyEReal_nonneg (hr_mem _) (hq_mem _)))]
    have hae_le : (fun ω ↦ -(binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal -
          generalMu P X b E lam (X ω) * q (X ω)) ≤ᵐ[P]
        fun ω ↦ dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω)) := by
      filter_upwards [hne_top_ae] with ω hω
      have hbot : binaryCrossEntropyEReal (r (X ω)) (q (X ω)) ≠ ⊥ := by
        intro hbot
        have := binaryCrossEntropyEReal_nonneg (hr_mem (X ω)) (hq_mem (X ω))
        rw [hbot] at this; simp at this
      have hpt := neg_binaryCrossEntropyEReal_sub_le_dualSurrogate
        (μ := generalMu P X b E lam (X ω)) (hr_mem (X ω)) (hq_mem (X ω))
      rw [← EReal.coe_toReal hω hbot, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        at hpt
      exact hpt
    have hint_dual := integrable_dualSurrogate_generalMu P hX hr_meas hr_mem b E hE_pos lam
    have hneg_int : Integrable (fun ω ↦
        -(binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal) P := hbce_real_int.neg
    have hsub_int : Integrable (fun ω ↦
        -(binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal -
          generalMu P X b E lam (X ω) * q (X ω)) P := hneg_int.sub hμq_int
    have hint_le := integral_mono_ae hsub_int hint_dual hae_le
    rw [integral_sub hneg_int hμq_int, integral_neg] at hint_le
    rw [hI_eq, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- Proposition 1 (`prop:rstar`, `20-1143.tex:253-270`), attainment: $q^*(x) = r^*(\mu(x; \lambda);
r(x))$ attains the general dual objective in `primalLagrangianEReal`. -/
theorem primalLagrangianEReal_rStar_eq_generalDualObj (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (b : ιL → ιJ → ℝ) (c : ιL → ℝ) {E : ιL → ιJ → Set Ω}
    (hE : ∀ l j, MeasurableSet (E l j)) (hE_pos : ∀ l j, 0 < P.real (E l j)) (lam : ιL → ℝ) :
    primalLagrangianEReal P X r b c E lam (fun x ↦ rStar (generalMu P X b E lam x) (r x)) =
      (generalDualObj P X r b c E lam : EReal) := by
  let μ := generalMu P X b E lam
  let qstar : 𝒳 → ℝ := fun x ↦ rStar (μ x) (r x)
  have hμ_meas : Measurable μ := generalMu_measurable P X b E lam
  have hq_mem : ∀ x, qstar x ∈ Icc 0 1 := fun x ↦ rStar_mem_Icc (μ x) (hr_mem x)
  have hq_meas : Measurable qstar := by
    have hcont_sub : Continuous (fun p : (Set.univ ×ˢ Icc (0 : ℝ) 1) ↦ rStar p.1.1 p.1.2) :=
      continuousOn_iff_continuous_domRestrict.mp continuousOn_rStar
    exact hcont_sub.measurable.comp
      ((hμ_meas.prodMk hr_meas).subtype_mk (h := fun x ↦ ⟨trivial, hr_mem x⟩))
  have hq_bdd : ∃ C, ∀ x, |qstar x| ≤ C := ⟨1, fun x ↦ by
    rw [abs_of_nonneg (hq_mem x).1]; exact (hq_mem x).2⟩
  have hpen := fairnessPenalty_eq_integral_generalMu P hX b hE hE_pos lam hq_meas hq_bdd
  have hbce_eq : ∀ ω, (binaryCrossEntropyEReal (r (X ω)) (qstar (X ω))).toENNReal =
      ENNReal.ofReal (-dualSurrogate (μ (X ω)) (r (X ω)) - μ (X ω) * qstar (X ω)) := fun ω ↦ by
    have he := binaryCrossEntropyEReal_rStar_toReal_eq (μ (X ω)) (hr_mem (X ω))
    dsimp [qstar]
    rw [he, EReal.real_coe_toENNReal]
  have hint_dual := integrable_dualSurrogate_generalMu P hX hr_meas hr_mem b E hE_pos lam
  have hμq_int : Integrable (fun ω ↦ μ (X ω) * qstar (X ω)) P := by
    refine Integrable.of_bound ((hμ_meas.comp hX).mul (hq_meas.comp hX)).aestronglyMeasurable
      (∑ l : ιL, ∑ j : ιJ, |lam l * b l j| / P.real (E l j)) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_mem (X ω)).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq_mem (X ω)).2).trans
      (abs_generalMu_le P X b E hE_pos lam (X ω))
  have hneg_dual : Integrable (fun ω ↦ -dualSurrogate (μ (X ω)) (r (X ω))) P := hint_dual.neg
  have hdiff_int : Integrable
      (fun ω ↦ -dualSurrogate (μ (X ω)) (r (X ω)) - μ (X ω) * qstar (X ω)) P :=
    hneg_dual.sub hμq_int
  have hdiff_nn : ∀ ω, 0 ≤ -dualSurrogate (μ (X ω)) (r (X ω)) - μ (X ω) * qstar (X ω) := fun ω ↦ by
    have h0 := binaryCrossEntropyEReal_nonneg (hr_mem (X ω)) (hq_mem (X ω))
    rw [binaryCrossEntropyEReal_rStar_toReal_eq (μ (X ω)) (hr_mem (X ω)), EReal.coe_nonneg] at h0
    exact h0
  rw [primalLagrangianEReal_def, hpen, generalDualObj_def]
  have hlint : ∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (qstar (X ω))).toENNReal ∂P =
      ENNReal.ofReal (∫ ω, (-dualSurrogate (μ (X ω)) (r (X ω)) - μ (X ω) * qstar (X ω)) ∂P) := by
    simp_rw [hbce_eq]
    rw [ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all P hdiff_nn)]
  rw [hlint, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hdiff_nn),
    integral_sub hneg_dual hμq_int, integral_neg, ← EReal.coe_neg, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff]
  ring

/-- Proposition 1 (`prop:rstar`, `20-1143.tex:253-270`), almost-sure uniqueness:
equality `primalLagrangianEReal ... q = (generalDualObj ... : EReal)` holds if and only if
`q(X) = rStar (generalMu ... (X)) (r(X))` `P`-almost surely. -/
theorem primalLagrangianEReal_eq_generalDualObj_iff_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (b : ιL → ιJ → ℝ) (c : ιL → ℝ) {E : ιL → ιJ → Set Ω}
    (hE : ∀ l j, MeasurableSet (E l j)) (hE_pos : ∀ l j, 0 < P.real (E l j))
    (lam : ιL → ℝ) {q : 𝒳 → ℝ} (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Icc 0 1) :
    primalLagrangianEReal P X r b c E lam q = (generalDualObj P X r b c E lam : EReal) ↔
      (fun ω ↦ q (X ω)) =ᵐ[P] fun ω ↦ rStar (generalMu P X b E lam (X ω)) (r (X ω)) := by
  constructor
  · intro heq
    have hq_bdd : ∃ C, ∀ x, |q x| ≤ C := ⟨1, fun x ↦ by
      rw [abs_of_nonneg (hq_mem x).1]; exact (hq_mem x).2⟩
    have hpen := fairnessPenalty_eq_integral_generalMu P hX b hE hE_pos lam hq_meas hq_bdd
    rw [primalLagrangianEReal_def, hpen, generalDualObj_def] at heq
    set I := ∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P
    have hfin : I ≠ ⊤ := by
      intro htop
      rw [htop] at heq
      simp only [EReal.coe_ennreal_top, EReal.neg_top, EReal.bot_sub] at heq
      exact absurd heq (EReal.bot_ne_coe _)
    have hμq_int : Integrable (fun ω ↦ generalMu P X b E lam (X ω) * q (X ω)) P := by
      refine Integrable.of_bound
        (((generalMu_measurable P X b E lam).comp hX).mul (hq_meas.comp hX)).aestronglyMeasurable
        (∑ l : ιL, ∑ j : ιJ, |lam l * b l j| / P.real (E l j)) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_mem (X ω)).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hq_mem (X ω)).2).trans
        (abs_generalMu_le P X b E hE_pos lam (X ω))
    have hbce_meas :=
      aemeasurable_toENNReal_binaryCrossEntropyEReal (P := P) hX hr_meas hq_meas hq_mem
    have hne_top_ae : ∀ᵐ ω ∂P, binaryCrossEntropyEReal (r (X ω)) (q (X ω)) ≠ ⊤ := by
      have hae := ae_lt_top' hbce_meas hfin
      filter_upwards [hae] with ω hlt he
      rw [he] at hlt; simp at hlt
    have hbce_real_int : Integrable (fun ω ↦
        (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal) P := by
      have h_eq : (fun ω ↦ (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal) =
          fun ω ↦ ((binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal).toReal := by
        ext ω
        rw [EReal.toReal_toENNReal (binaryCrossEntropyEReal_nonneg (hr_mem _) (hq_mem _))]
      rw [h_eq]
      exact integrable_toReal_of_lintegral_ne_top hbce_meas hfin
    have hI_real : I = ENNReal.ofReal
        (∫ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hbce_real_int
        (ae_of_all P fun ω ↦ EReal.toReal_nonneg
          (binaryCrossEntropyEReal_nonneg (hr_mem _) (hq_mem _)))]
      refine lintegral_congr_ae ?_
      filter_upwards [hne_top_ae] with ω hω
      exact EReal.toENNReal_of_ne_top hω
    have hI_eq : (I : EReal) =
        ((∫ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal ∂P : ℝ) : EReal) := by
      rw [hI_real, EReal.coe_ennreal_ofReal,
        max_eq_left (integral_nonneg fun ω ↦ EReal.toReal_nonneg
          (binaryCrossEntropyEReal_nonneg (hr_mem _) (hq_mem _)))]
    rw [hI_eq, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    have hint_dual := integrable_dualSurrogate_generalMu P hX hr_meas hr_mem b E hE_pos lam
    let gap : Ω → ℝ := fun ω ↦ dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω)) -
      (-(binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal -
        generalMu P X b E lam (X ω) * q (X ω))
    have hgap_nn : 0 ≤ᵐ[P] gap := by
      filter_upwards [hne_top_ae] with ω hω
      have hbot : binaryCrossEntropyEReal (r (X ω)) (q (X ω)) ≠ ⊥ := by
        intro hbot
        have := binaryCrossEntropyEReal_nonneg (hr_mem (X ω)) (hq_mem (X ω))
        rw [hbot] at this; simp at this
      have hpt := neg_binaryCrossEntropyEReal_sub_le_dualSurrogate
        (μ := generalMu P X b E lam (X ω)) (hr_mem (X ω)) (hq_mem (X ω))
      rw [← EReal.coe_toReal hω hbot, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        at hpt
      dsimp [gap]; linarith
    have hneg_int : Integrable (fun ω ↦
        -(binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal) P := hbce_real_int.neg
    have hsub_int : Integrable (fun ω ↦
        -(binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toReal -
          generalMu P X b E lam (X ω) * q (X ω)) P := hneg_int.sub hμq_int
    have hgap_int : Integrable gap P := hint_dual.sub hsub_int
    have hgap_zero : ∫ ω, gap ω ∂P = 0 := by
      dsimp [gap]
      rw [integral_sub hint_dual hsub_int, integral_sub hneg_int hμq_int, integral_neg]
      linarith
    have hgap_ae := (integral_eq_zero_iff_of_nonneg_ae hgap_nn hgap_int).mp hgap_zero
    filter_upwards [hne_top_ae, hgap_ae] with ω hω hgap
    have hbot : binaryCrossEntropyEReal (r (X ω)) (q (X ω)) ≠ ⊥ := by
      intro hbot
      have := binaryCrossEntropyEReal_nonneg (hr_mem (X ω)) (hq_mem (X ω))
      rw [hbot] at this; simp at this
    have he_er : -binaryCrossEntropyEReal (r (X ω)) (q (X ω)) -
        ((generalMu P X b E lam (X ω) * q (X ω) : ℝ) : EReal) =
        (dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω)) : EReal) := by
      rw [← EReal.coe_toReal hω hbot, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      dsimp [gap] at hgap; linarith
    exact (neg_binaryCrossEntropyEReal_sub_eq_dualSurrogate_iff
      (hr_mem (X ω)) (hq_mem (X ω))).1 he_er
  · intro hae
    have hcongr_int : ∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P =
        ∫⁻ ω, (binaryCrossEntropyEReal (r (X ω))
          (rStar (generalMu P X b E lam (X ω)) (r (X ω)))).toENNReal ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [hω]
    have hcongr_mean : ∀ l j, condMean P (E l j) (fun ω ↦ q (X ω)) =
        condMean P (E l j) (fun ω ↦ rStar (generalMu P X b E lam (X ω)) (r (X ω))) := by
      intro l j
      rw [condMean_def, condMean_def]
      congr 1
      refine setIntegral_congr_ae (hE l j) ?_
      filter_upwards [hae] with ω hω _; exact hω
    rw [primalLagrangianEReal_def, hcongr_int]
    simp_rw [hcongr_mean]
    change primalLagrangianEReal P X r b c E lam (fun x ↦ rStar (generalMu P X b E lam x) (r x)) =
      (generalDualObj P X r b c E lam : EReal)
    exact primalLagrangianEReal_rStar_eq_generalDualObj P hX hr_meas hr_mem b c hE hE_pos lam

/-- Real-valued Proposition 1 (`prop:rstar`, `20-1143.tex:253-270`) on integrable interior scores:
$L(q, \lambda) \le L(r^*(\mu; r), \lambda) = \mathbb{E}[g(\mu(X); r(X))] + \sum_l c_l \lambda_l$. -/
theorem primalLagrangian_le_generalDualObj (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (b : ιL → ιJ → ℝ) (c : ιL → ℝ) {E : ιL → ιJ → Set Ω}
    (hE : ∀ l j, MeasurableSet (E l j)) (hE_pos : ∀ l j, 0 < P.real (E l j))
    (lam : ιL → ℝ) {q : 𝒳 → ℝ} (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Ioo 0 1)
    (hbce_int : Integrable (fun ω ↦ binaryCrossEntropy (r (X ω)) (q (X ω))) P) :
    primalLagrangian P X r b c E lam q ≤ generalDualObj P X r b c E lam := by
  rw [primalLagrangian_eq_expectation P hX r b c hE hE_pos lam hq_meas hq_mem hbce_int,
    generalDualObj_def]
  have hμq_int : Integrable (fun ω ↦ generalMu P X b E lam (X ω) * q (X ω)) P := by
    refine Integrable.of_bound
      (((generalMu_measurable P X b E lam).comp hX).mul (hq_meas.comp hX)).aestronglyMeasurable
      (∑ l : ιL, ∑ j : ιJ, |lam l * b l j| / P.real (E l j)) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_mem (X ω)).1.le]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq_mem (X ω)).2.le).trans
      (abs_generalMu_le P X b E hE_pos lam (X ω))
  have hint_dual := integrable_dualSurrogate_generalMu P hX hr_meas hr_mem b E hE_pos lam
  have hmono := integral_mono_ae (hbce_int.neg.sub hμq_int) hint_dual (ae_of_all P fun ω ↦
    neg_binaryCrossEntropy_sub_le_dualSurrogate (hr_mem (X ω)) (hq_mem (X ω)))
  change ∫ ω, (-binaryCrossEntropy (r (X ω)) (q (X ω)) -
      generalMu P X b E lam (X ω) * q (X ω)) ∂P ≤
    ∫ ω, dualSurrogate (generalMu P X b E lam (X ω)) (r (X ω)) ∂P at hmono
  linarith

/-- Weak duality (`20-1143.tex` Section 3): for any feasible $q : \mathcal{X} \to [0, 1]$,
positive-measure conditioning events, and multiplier $\lambda \ge 0$, the negative cross-entropy
objective is at most the dual objective `generalDualObj`. -/
theorem weak_duality_linearFairness (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    (b : ιL → ιJ → ℝ) (c : ιL → ℝ) {E : ιL → ιJ → Set Ω} (hE : ∀ l j, MeasurableSet (E l j))
    (hE_pos : ∀ l j, 0 < P.real (E l j)) {lam : ιL → ℝ} (hlam : ∀ l, 0 ≤ lam l) {q : 𝒳 → ℝ}
    (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Icc 0 1)
    (hfeas : LinearFairnessFeasible P X b c E q) :
    -((∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P : ℝ≥0∞) : EReal) ≤
      (generalDualObj P X r b c E lam : EReal) := by
  have hlag :=
    primalLagrangianEReal_le_generalDualObj P hX hr_meas hr_mem b c hE hE_pos lam hq_meas hq_mem
  have hslack : ∑ l : ιL, ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) -
      ∑ l : ιL, c l * lam l ≤ 0 := by
    have hrow : ∀ l,
        ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) ≤ c l * lam l := by
      intro l
      have hmul : lam l * ∑ j : ιJ, b l j * condMean P (E l j) (fun ω ↦ q (X ω)) ≤ lam l * c l :=
        mul_le_mul_of_nonneg_left (hfeas l) (hlam l)
      rw [Finset.mul_sum] at hmul
      calc ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω))
          = ∑ j : ιJ, lam l * (b l j * condMean P (E l j) (fun ω ↦ q (X ω))) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ lam l * c l := hmul
        _ = c l * lam l := mul_comm _ _
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hrow l]
  rw [primalLagrangianEReal_def] at hlag
  set T := -((∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P : ℝ≥0∞) : EReal)
  set s : ℝ := ∑ l : ιL, ∑ j : ιJ, lam l * b l j * condMean P (E l j) (fun ω ↦ q (X ω)) -
    ∑ l : ιL, c l * lam l
  calc T = T - ((0 : ℝ) : EReal) := by simp
    _ ≤ T - (s : EReal) := EReal.sub_le_sub (le_refl T) (EReal.coe_le_coe_iff.mpr hslack)
    _ ≤ (generalDualObj P X r b c E lam : EReal) := hlag

/-- Convexity of the general dual objective $\lambda \mapsto \mathbb{E}[g(\mu(X, \lambda); r(X))] +
\sum_l c_l \lambda_l$ on $\mathbb{R}^{\iota_L}$ (`20-1143.tex` Section 3) when conditioning events
have positive probability. -/
theorem convexOn_generalDualObj (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    (b : ιL → ιJ → ℝ) (c : ιL → ℝ) (E : ιL → ιJ → Set Ω)
    (hE_pos : ∀ l j, 0 < P.real (E l j)) :
    ConvexOn ℝ Set.univ (generalDualObj P X r b c E) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hcomb : ∀ x, generalMu P X b E (a₁ • lam₁ + a₂ • lam₂) x =
      a₁ * generalMu P X b E lam₁ x + a₂ * generalMu P X b E lam₂ x := fun x ↦ by
    rw [generalMu_add, generalMu_smul, generalMu_smul]
  have hpt : ∀ ω, dualSurrogate (generalMu P X b E (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ≤
      a₁ * dualSurrogate (generalMu P X b E lam₁ (X ω)) (r (X ω)) +
        a₂ * dualSurrogate (generalMu P X b E lam₂ (X ω)) (r (X ω)) := fun ω ↦ by
    rw [hcomb (X ω)]
    simpa [smul_eq_mul] using (convexOn_dualSurrogate (hr_mem (X ω))).2 trivial trivial ha₁ ha₂ hsum
  have hint1 := integrable_dualSurrogate_generalMu P hX hr_meas hr_mem b E hE_pos lam₁
  have hint2 := integrable_dualSurrogate_generalMu P hX hr_meas hr_mem b E hE_pos lam₂
  have hintc :=
    integrable_dualSurrogate_generalMu P hX hr_meas hr_mem b E hE_pos (a₁ • lam₁ + a₂ • lam₂)
  have hint_mono : ∫ ω, dualSurrogate (generalMu P X b E (a₁ • lam₁ + a₂ • lam₂) (X ω))
        (r (X ω)) ∂P ≤
      a₁ * ∫ ω, dualSurrogate (generalMu P X b E lam₁ (X ω)) (r (X ω)) ∂P +
        a₂ * ∫ ω, dualSurrogate (generalMu P X b E lam₂ (X ω)) (r (X ω)) ∂P := by
    calc ∫ ω, dualSurrogate (generalMu P X b E (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ∂P
        ≤ ∫ ω, (a₁ * dualSurrogate (generalMu P X b E lam₁ (X ω)) (r (X ω)) +
            a₂ * dualSurrogate (generalMu P X b E lam₂ (X ω)) (r (X ω))) ∂P :=
          integral_mono hintc ((hint1.const_mul a₁).add (hint2.const_mul a₂)) hpt
      _ = a₁ * ∫ ω, dualSurrogate (generalMu P X b E lam₁ (X ω)) (r (X ω)) ∂P +
          a₂ * ∫ ω, dualSurrogate (generalMu P X b E lam₂ (X ω)) (r (X ω)) ∂P := by
        rw [integral_add (hint1.const_mul a₁) (hint2.const_mul a₂), integral_const_mul,
          integral_const_mul]
  simp only [generalDualObj_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hlin : ∑ l : ιL, c l * (a₁ * lam₁ l + a₂ * lam₂ l) =
      a₁ * ∑ l : ιL, c l * lam₁ l + a₂ * ∑ l : ιL, c l * lam₂ l := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  linarith

end Papers.arxiv_1906_00066
