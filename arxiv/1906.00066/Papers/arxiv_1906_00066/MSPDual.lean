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

public import Papers.arxiv_1906_00066.FairnessConstraints

/-!
# Mean Score Parity Dual (`eqn:dualMSP`) and Test-Time-$A$ Reduction

This module formalizes the specialized mean score parity (MSP) dual problem (`eqn:dualMSP`),
Proposition 3 (`prop:dualspecialize`) for MSP together with complementary slackness, weak duality,
convexity, zero-mean property of `mspMu`, global Lipschitz continuity of `mspDualObj`, and the
test-time-$A$ multiplier simplification (`eqn:muMSPAtrue`).

## Main declarations

- `Papers.arxiv_1906_00066.mspMu`, `Papers.arxiv_1906_00066.mspDualObj`: specialized MSP dual
  modifier and objective (`eqn:dualMSP`).
- `Papers.arxiv_1906_00066.generalMu_msp_eq_ae`,
  `Papers.arxiv_1906_00066.generalDualObj_msp_eq`,
  `Papers.arxiv_1906_00066.mspDualObj_le_generalDualObj_msp`,
  `Papers.arxiv_1906_00066.msp_complementarity_of_isMin`: Proposition 3 (`prop:dualspecialize`)
  for MSP.
- `Papers.arxiv_1906_00066.weak_duality_msp`, `Papers.arxiv_1906_00066.convexOn_mspDualObj`,
  `Papers.arxiv_1906_00066.integral_mspMu_eq_zero`,
  `Papers.arxiv_1906_00066.abs_mspDualObj_sub_le`,
  `Papers.arxiv_1906_00066.continuous_mspDualObj`: analytic properties of the MSP dual.
- `Papers.arxiv_1906_00066.mspMuKnownA`, `Papers.arxiv_1906_00066.mspMu_eq_mspMuKnownA_ae`:
  test-time-$A$ simplification (`eqn:muMSPAtrue`).

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Section 3 Prop. `prop:dualspecialize`, Eqs.
`(eqn:dualMSP)`, `(eqn:muMSPAtrue)`, and Section `sec:proof:dualspecialize`, `20-1143.tex:1532`).

## Formalization notes

None in this module; see `Papers/arxiv-1906.00066/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

section MSPDual

variable {Ω 𝒳 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳]

/-- Specialized MSP dual modifier (`eqn:dualMSP`, `20-1143.tex:301`):
$\mu(x) = \sum_{a \in \mathcal{A}} \lambda_a \bigl(\frac{p_{A \mid X}(a \mid x)}{p_A(a)} - 1\bigr)$.
-/
noncomputable def mspMu [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (A : Ω → 𝒜) (lam : 𝒜 → ℝ) (x : 𝒳) : ℝ :=
  ∑ a : 𝒜, lam a * (condProbEventFun P X {ω | A ω = a} x / P.real {ω | A ω = a} - 1)

/-- Definitional expansion of `mspMu`. -/
lemma mspMu_def [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜)
    (lam : 𝒜 → ℝ) (x : 𝒳) :
    mspMu P X A lam x =
      ∑ a : 𝒜, lam a * (condProbEventFun P X {ω | A ω = a} x / P.real {ω | A ω = a} - 1) := by
  unfold mspMu; rfl

/-- Measurability of `mspMu`. -/
@[fun_prop] theorem mspMu_measurable [Fintype 𝒜] (P : Measure Ω)
    (X : Ω → 𝒳) (A : Ω → 𝒜) (lam : 𝒜 → ℝ) : Measurable (mspMu P X A lam) := by
  unfold mspMu
  refine Finset.measurable_sum _ fun a _ ↦ measurable_const.mul ?_
  exact ((condProbEventFun_measurable P X _).div_const _).sub measurable_const

/-- Uniform pointwise bound on `|mspMu|` when every protected group has positive probability. -/
theorem abs_mspMu_le [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) (lam : 𝒜 → ℝ) (x : 𝒳) :
    |mspMu P X A lam x| ≤ ∑ a : 𝒜, |lam a| * (1 / P.real {ω | A ω = a} + 1) := by
  rw [mspMu_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  have hmem := condProbEventFun_mem_Icc P X {ω | A ω = a} x
  have hdiv : |condProbEventFun P X {ω | A ω = a} x / P.real {ω | A ω = a}| ≤
      1 / P.real {ω | A ω = a} := by
    rw [abs_div, abs_of_nonneg hmem.1, abs_of_pos (hA_pos a)]
    exact div_le_div_of_nonneg_right hmem.2 (hA_pos a).le
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |condProbEventFun P X {ω | A ω = a} x / P.real {ω | A ω = a} - 1|
      ≤ |condProbEventFun P X {ω | A ω = a} x / P.real {ω | A ω = a}| + |(-1 : ℝ)| :=
        abs_add_le _ (-1)
    _ ≤ 1 / P.real {ω | A ω = a} + 1 := by simp only [abs_neg, abs_one]; linarith

/-- Linearity of `mspMu` in the dual vector `lam`. -/
theorem mspMu_add [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜)
    (lam₁ lam₂ : 𝒜 → ℝ) (x : 𝒳) :
    mspMu P X A (lam₁ + lam₂) x = mspMu P X A lam₁ x + mspMu P X A lam₂ x := by
  simp only [mspMu_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem mspMu_smul [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜)
    (c : ℝ) (lam : 𝒜 → ℝ) (x : 𝒳) :
    mspMu P X A (c • lam) x = c * mspMu P X A lam x := by
  simp only [mspMu_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem mspMu_sub [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜)
    (lam₁ lam₂ : 𝒜 → ℝ) (x : 𝒳) :
    mspMu P X A (lam₁ - lam₂) x = mspMu P X A lam₁ x - mspMu P X A lam₂ x := by
  have h := mspMu_add P X A lam₁ (-lam₂) x
  have hn : mspMu P X A (-lam₂) x = -mspMu P X A lam₂ x := by
    simpa using mspMu_smul P X A (-1 : ℝ) lam₂ x
  rw [sub_eq_add_neg, h, hn, sub_eq_add_neg]

/-- Specialized MSP dual objective (`eqn:dualMSP`, `20-1143.tex:300`):
$\mathbb{E}[g(\mu(X); r(X))] + \varepsilon \|\lambda\|_1$. -/
noncomputable def mspDualObj [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (A : Ω → 𝒜) (r : 𝒳 → ℝ) (ε : ℝ) (lam : 𝒜 → ℝ) : ℝ :=
  (∫ ω, dualSurrogate (mspMu P X A lam (X ω)) (r (X ω)) ∂P) + ε * ∑ a : 𝒜, |lam a|

/-- Definitional expansion of `mspDualObj`. -/
lemma mspDualObj_def [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜)
    (r : 𝒳 → ℝ) (ε : ℝ) (lam : 𝒜 → ℝ) :
    mspDualObj P X A r ε lam =
      (∫ ω, dualSurrogate (mspMu P X A lam (X ω)) (r (X ω)) ∂P) + ε * ∑ a : 𝒜, |lam a| := by
  unfold mspDualObj; rfl

private lemma condProbEventFun_univ_comp_ae_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) :
    (fun ω ↦ condProbEventFun P X Set.univ (X ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  have hm : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have h1 := condProbEventFun_comp_ae_eq_condExp P hX MeasurableSet.univ
  have hce : P[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X m𝒳] =
      fun _ ↦ (1 : ℝ) := by
    rw [Set.indicator_univ]
    exact condExp_const hm (1 : ℝ)
  filter_upwards [h1] with ω hω
  exact hω.trans (congrFun hce ω)

/-- Almost-sure equality between `generalMu` for the MSP reduction and `mspMu` when every
protected group has positive probability (`20-1143.tex:1532`, Eqs.
`(eqn:muMSP1)`–`(eqn:muMSP2)`). -/
theorem generalMu_msp_eq_ae [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) (lamPN : 𝒜 × Bool → ℝ) :
    (fun ω ↦ generalMu P X mspCoeffs (mspEvents A) lamPN (X ω)) =ᵐ[P]
      fun ω ↦ mspMu P X A (fun a ↦ lamPN (a, true) - lamPN (a, false)) (X ω) := by
  filter_upwards [condProbEventFun_univ_comp_ae_eq P hX] with ω hω
  rw [generalMu_def, mspMu_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hAp : P.real {ω | A ω = a} ≠ 0 := (hA_pos a).ne'
  simp only [Fin.sum_univ_two, Fin.isValue, mspCoeffs_apply, mspEvents_zero, mspEvents_one,
    signPairCoeffs_true_zero, signPairCoeffs_true_one, signPairCoeffs_false_zero,
    signPairCoeffs_false_one, Fintype.sum_bool, probReal_univ, hω, div_one]
  field_simp [hAp]
  ring

/-- Proposition 3 (`prop:dualspecialize`, `20-1143.tex:380-405`), exact objective match:
evaluating the general MSP dual at `splitPosNeg lam` recovers `mspDualObj`. -/
theorem generalDualObj_msp_eq [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) (r : 𝒳 → ℝ) (ε : ℝ) (lam : 𝒜 → ℝ) :
    generalDualObj P X r mspCoeffs (fun _ ↦ ε) (mspEvents A) (splitPosNeg lam) =
      mspDualObj P X A r ε lam := by
  rw [generalDualObj_def, mspDualObj_def]
  have hint_eq : ∫ ω, dualSurrogate (generalMu P X mspCoeffs (mspEvents A) (splitPosNeg lam)
      (X ω)) (r (X ω)) ∂P =
      ∫ ω, dualSurrogate (mspMu P X A lam (X ω)) (r (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [generalMu_msp_eq_ae P hX A hA_pos (splitPosNeg lam)] with ω hω
    have hlam : (fun a ↦ splitPosNeg lam (a, true) - splitPosNeg lam (a, false)) = lam := by
      ext a; exact splitPosNeg_sub lam a
    rw [hlam] at hω
    rw [hω]
  have hpen : ∑ l : 𝒜 × Bool, ε * splitPosNeg lam l = ε * ∑ a : 𝒜, |lam a| := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Fintype.sum_bool]
    rw [← mul_add, splitPosNeg_add]
  rw [hint_eq, hpen]

/-- Proposition 3 (`prop:dualspecialize`), lower-bound reduction: for any $\lambda^{\pm} \ge 0$
and $\varepsilon \ge 0$, `mspDualObj` at $\lambda = \lambda^+ - \lambda^-$ is at most
`generalDualObj` at $\lambda^{\pm}$. -/
theorem mspDualObj_le_generalDualObj_msp [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) (r : 𝒳 → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {lamPN : 𝒜 × Bool → ℝ} (hlam : ∀ l, 0 ≤ lamPN l) :
    mspDualObj P X A r ε (fun a ↦ lamPN (a, true) - lamPN (a, false)) ≤
      generalDualObj P X r mspCoeffs (fun _ ↦ ε) (mspEvents A) lamPN := by
  rw [mspDualObj_def, generalDualObj_def]
  have hint_eq : ∫ ω, dualSurrogate (mspMu P X A (fun a ↦ lamPN (a, true) - lamPN (a, false))
      (X ω)) (r (X ω)) ∂P =
      ∫ ω, dualSurrogate (generalMu P X mspCoeffs (mspEvents A) lamPN (X ω)) (r (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [generalMu_msp_eq_ae P hX A hA_pos lamPN] with ω hω
    rw [hω]
  have hpen : ε * ∑ a : 𝒜, |lamPN (a, true) - lamPN (a, false)| ≤ ∑ l : 𝒜 × Bool, ε * lamPN l := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simp only [Fintype.sum_bool]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε
    have habs : |lamPN (a, true) - lamPN (a, false)| ≤ |lamPN (a, true)| + |lamPN (a, false)| :=
      abs_sub _ _
    rwa [abs_of_nonneg (hlam (a, true)), abs_of_nonneg (hlam (a, false))] at habs
  linarith

/-- Complementary slackness (`20-1143.tex:1547`): when $\varepsilon > 0$, any nonnegative
minimizer $\lambda^{\pm}$ of the general MSP dual satisfies $\lambda^+_a = 0 \vee \lambda^-_a = 0$
for every $a \in \mathcal{A}$. -/
theorem msp_complementarity_of_isMin [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) (r : 𝒳 → ℝ) {ε : ℝ} (hε : 0 < ε)
    {lamPN : 𝒜 × Bool → ℝ} (hlam : ∀ l, 0 ≤ lamPN l)
    (hmin : ∀ lam' : 𝒜 × Bool → ℝ, (∀ l, 0 ≤ lam' l) →
      generalDualObj P X r mspCoeffs (fun _ ↦ ε) (mspEvents A) lamPN ≤
        generalDualObj P X r mspCoeffs (fun _ ↦ ε) (mspEvents A) lam') (a : 𝒜) :
    lamPN (a, true) = 0 ∨ lamPN (a, false) = 0 := by
  let lam : 𝒜 → ℝ := fun a' ↦ lamPN (a', true) - lamPN (a', false)
  have hopt := hmin (splitPosNeg lam) (splitPosNeg_nonneg lam)
  rw [generalDualObj_msp_eq P hX A hA_pos r ε lam] at hopt
  have hle := mspDualObj_le_generalDualObj_msp P hX A hA_pos r hε.le hlam
  have heq : mspDualObj P X A r ε lam =
      generalDualObj P X r mspCoeffs (fun _ ↦ ε) (mspEvents A) lamPN := le_antisymm hle hopt
  have hint_eq : ∫ ω, dualSurrogate (mspMu P X A lam (X ω)) (r (X ω)) ∂P =
      ∫ ω, dualSurrogate (generalMu P X mspCoeffs (mspEvents A) lamPN (X ω)) (r (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [generalMu_msp_eq_ae P hX A hA_pos lamPN] with ω hω
    rw [hω]
  rw [mspDualObj_def, generalDualObj_def, hint_eq] at heq
  have hpen_eq : ε * ∑ a' : 𝒜, |lam a'| = ∑ l : 𝒜 × Bool, ε * lamPN l := by linarith
  rw [Fintype.sum_prod_type, Finset.mul_sum] at hpen_eq
  have hterm_le : ∀ a' ∈ (Finset.univ : Finset 𝒜),
      ε * |lam a'| ≤ ∑ s : Bool, ε * lamPN (a', s) := fun a' _ ↦ by
    simp only [Fintype.sum_bool, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have habs : |lamPN (a', true) - lamPN (a', false)| ≤
        |lamPN (a', true)| + |lamPN (a', false)| := abs_sub _ _
    rwa [abs_of_nonneg (hlam (a', true)), abs_of_nonneg (hlam (a', false))] at habs
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).1 hpen_eq a (Finset.mem_univ a)
  simp only [Fintype.sum_bool, ← mul_add] at hterm_eq
  have hsum_eq : |lamPN (a, true) - lamPN (a, false)| = lamPN (a, true) + lamPN (a, false) :=
    mul_left_cancel₀ hε.ne' hterm_eq
  rcases le_total (lamPN (a, true)) (lamPN (a, false)) with hle' | hle'
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hle')] at hsum_eq
    linarith
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hle')] at hsum_eq
    linarith

/-- Weak duality for MSP (`eqn:dualMSP`) when every protected group has positive probability:
every MSP-feasible score has negative cross-entropy at most `mspDualObj`. -/
theorem weak_duality_msp [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ}
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} {q : 𝒳 → ℝ}
    (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Icc 0 1)
    (hfeas : MSPFairnessFeasible P X A ε q) (lam : 𝒜 → ℝ) :
    -((∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P : ℝ≥0∞) : EReal) ≤
      (mspDualObj P X A r ε lam : EReal) := by
  have hE : ∀ (l : 𝒜 × Bool) (j : Fin 2), MeasurableSet (mspEvents A l j) := fun l j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, mspEvents_zero]; exact hA (measurableSet_singleton l.1)
    · simp only [Fin.mk_one, mspEvents_one, MeasurableSet.univ]
  have hE_pos : ∀ (l : 𝒜 × Bool) (j : Fin 2), 0 < P.real (mspEvents A l j) := fun l j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, mspEvents_zero]; exact hA_pos l.1
    · simp only [Fin.mk_one, mspEvents_one, probReal_univ]; exact one_pos
  have hlin := (mspFairnessFeasible_iff_linearFairnessFeasible P X A ε q).1 hfeas
  have hw := weak_duality_linearFairness P hX hr_meas hr_mem mspCoeffs (fun _ ↦ ε) hE hE_pos
    (splitPosNeg_nonneg lam) hq_meas hq_mem hlin
  rwa [generalDualObj_msp_eq P hX A hA_pos r ε lam] at hw

private lemma integrable_dualSurrogate_mspMu [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) (lam : 𝒜 → ℝ) :
    Integrable (fun ω ↦ dualSurrogate (mspMu P X A lam (X ω)) (r (X ω))) P := by
  have hm_comp : Measurable (fun ω ↦ (mspMu P X A lam (X ω), r (X ω))) :=
    ((mspMu_measurable P X A lam).comp hX).prodMk (hr_meas.comp hX)
  have hsub_meas : Measurable (fun ω ↦ dualSurrogate (mspMu P X A lam (X ω)) (r (X ω))) := by
    have hcont_sub : Continuous (fun p : (Set.univ ×ˢ Icc (0 : ℝ) 1) ↦
        dualSurrogate p.1.1 p.1.2) :=
      continuousOn_iff_continuous_domRestrict.mp continuousOn_dualSurrogate
    exact hcont_sub.measurable.comp
      (hm_comp.subtype_mk (h := fun ω ↦ ⟨trivial, hr_mem (X ω)⟩))
  refine Integrable.of_bound hsub_meas.aestronglyMeasurable
    (Real.log 2 + ∑ a : 𝒜, |lam a| * (1 / P.real {ω | A ω = a} + 1))
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_dualSurrogate_le _ (hr_mem _)).trans
    (add_le_add_right (abs_mspMu_le P X A hA_pos lam (X ω)) _)

/-- Convexity of `mspDualObj` for $\varepsilon \ge 0$ when every protected group has positive
probability. -/
theorem convexOn_mspDualObj [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (mspDualObj P X A r ε) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hcomb : ∀ x, mspMu P X A (a₁ • lam₁ + a₂ • lam₂) x =
      a₁ * mspMu P X A lam₁ x + a₂ * mspMu P X A lam₂ x := fun x ↦ by
    rw [mspMu_add, mspMu_smul, mspMu_smul]
  have hpt : ∀ ω, dualSurrogate (mspMu P X A (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ≤
      a₁ * dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) +
        a₂ * dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω)) := fun ω ↦ by
    rw [hcomb (X ω)]
    simpa [smul_eq_mul] using (convexOn_dualSurrogate (hr_mem (X ω))).2 trivial trivial ha₁ ha₂ hsum
  have hint1 := integrable_dualSurrogate_mspMu P hX A hA_pos hr_meas hr_mem lam₁
  have hint2 := integrable_dualSurrogate_mspMu P hX A hA_pos hr_meas hr_mem lam₂
  have hintc := integrable_dualSurrogate_mspMu P hX A hA_pos hr_meas hr_mem (a₁ • lam₁ + a₂ • lam₂)
  have hint_mono : ∫ ω, dualSurrogate (mspMu P X A (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ∂P ≤
      a₁ * ∫ ω, dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) ∂P +
        a₂ * ∫ ω, dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω)) ∂P := by
    calc ∫ ω, dualSurrogate (mspMu P X A (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ∂P
        ≤ ∫ ω, (a₁ * dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) +
            a₂ * dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω))) ∂P :=
          integral_mono hintc ((hint1.const_mul a₁).add (hint2.const_mul a₂)) hpt
      _ = a₁ * ∫ ω, dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) ∂P +
          a₂ * ∫ ω, dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω)) ∂P := by
        rw [integral_add (hint1.const_mul a₁) (hint2.const_mul a₂), integral_const_mul,
          integral_const_mul]
  have hnorm : ε * ∑ a : 𝒜, |(a₁ • lam₁ + a₂ • lam₂) a| ≤
      a₁ * (ε * ∑ a : 𝒜, |lam₁ a|) + a₂ * (ε * ∑ a : 𝒜, |lam₂ a|) := by
    have htri : ∑ a : 𝒜, |a₁ * lam₁ a + a₂ * lam₂ a| ≤
        a₁ * ∑ a : 𝒜, |lam₁ a| + a₂ * ∑ a : 𝒜, |lam₂ a| := by
      calc ∑ a : 𝒜, |a₁ * lam₁ a + a₂ * lam₂ a|
          ≤ ∑ a : 𝒜, (|a₁ * lam₁ a| + |a₂ * lam₂ a|) :=
            Finset.sum_le_sum fun a _ ↦ abs_add_le _ _
        _ = ∑ a : 𝒜, (a₁ * |lam₁ a| + a₂ * |lam₂ a|) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
        _ = a₁ * ∑ a : 𝒜, |lam₁ a| + a₂ * ∑ a : 𝒜, |lam₂ a| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (mul_le_mul_of_nonneg_left htri hε).trans_eq (by ring)
  simp only [mspDualObj_def, smul_eq_mul]
  linarith

/-- Zero expectation of the MSP modifier `mspMu` when every protected group has positive
probability (`20-1143.tex:1747` Eq. `(eqn:E[g]LB)`). -/
theorem integral_mspMu_eq_zero [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) (lam : 𝒜 → ℝ) :
    ∫ ω, mspMu P X A lam (X ω) ∂P = 0 := by
  have hE : ∀ (l : 𝒜 × Bool) (j : Fin 2), MeasurableSet (mspEvents A l j) := fun l j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, mspEvents_zero]; exact hA (measurableSet_singleton l.1)
    · simp only [Fin.mk_one, mspEvents_one, MeasurableSet.univ]
  have hE_pos : ∀ (l : 𝒜 × Bool) (j : Fin 2), 0 < P.real (mspEvents A l j) := fun l j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, mspEvents_zero]; exact hA_pos l.1
    · simp only [Fin.mk_one, mspEvents_one, probReal_univ]; exact one_pos
  have hae := generalMu_msp_eq_ae P hX A hA_pos (splitPosNeg lam)
  have hlam : (fun a ↦ splitPosNeg lam (a, true) - splitPosNeg lam (a, false)) = lam := by
    ext a; exact splitPosNeg_sub lam a
  rw [hlam] at hae
  have hpen := fairnessPenalty_eq_integral_generalMu P hX mspCoeffs hE hE_pos (splitPosNeg lam)
    (q := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
  simp only [mul_one] at hpen
  rw [← integral_congr_ae hae, ← hpen]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hcm0 : condMean P (mspEvents A l 0) (fun _ ↦ (1 : ℝ)) = 1 := by
    simp only [mspEvents_zero, condMean_def, setIntegral_const, smul_eq_mul, mul_one,
      div_self (hA_pos l.1).ne']
  have hcm1 : condMean P (mspEvents A l 1) (fun _ ↦ (1 : ℝ)) = 1 := by
    simp only [mspEvents_one, condMean_univ, integral_const,
      probReal_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_two, hcm0, hcm1]
  rcases l with ⟨a, s⟩
  cases s <;> simp

/-- Global $\ell_1$-Lipschitz bound on `mspDualObj` when every protected group has positive
probability. -/
theorem abs_mspDualObj_sub_le [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) (ε : ℝ)
    (lam₁ lam₂ : 𝒜 → ℝ) :
    |mspDualObj P X A r ε lam₁ - mspDualObj P X A r ε lam₂| ≤
      ((∑ a : 𝒜, (1 / P.real {ω | A ω = a} + 1)) + |ε|) * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by
  set C : ℝ := ∑ a : 𝒜, (1 / P.real {ω | A ω = a} + 1)
  have hint1 := integrable_dualSurrogate_mspMu P hX A hA_pos hr_meas hr_mem lam₁
  have hint2 := integrable_dualSurrogate_mspMu P hX A hA_pos hr_meas hr_mem lam₂
  have hdiff_le : ∀ ω, |dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) -
      dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω))| ≤ C * ∑ a : 𝒜, |lam₁ a - lam₂ a| :=
    fun ω ↦ by
      refine (abs_dualSurrogate_sub_le _ _ (hr_mem (X ω))).trans ?_
      rw [← mspMu_sub]
      refine (abs_mspMu_le P X A hA_pos (lam₁ - lam₂) (X ω)).trans ?_
      rw [mul_comm C, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp only [Pi.sub_apply]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact Finset.single_le_sum (f := fun b : 𝒜 ↦ 1 / P.real {ω' | A ω' = b} + 1)
        (fun b _ ↦ add_nonneg (div_nonneg zero_le_one (hA_pos b).le) zero_le_one)
        (Finset.mem_univ a)
  have hint_diff : |∫ ω, dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) ∂P -
      ∫ ω, dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω)) ∂P| ≤
      C * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by
    rw [← integral_sub hint1 hint2]
    calc |∫ ω, (dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) -
            dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω))) ∂P|
        ≤ ∫ ω, |dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) -
            dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω))| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω : Ω, (C * ∑ a : 𝒜, |lam₁ a - lam₂ a|) ∂P :=
          integral_mono (hint1.sub hint2).abs (integrable_const _) hdiff_le
      _ = C * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by simp
  have hpen : |(ε * ∑ a : 𝒜, |lam₁ a|) - (ε * ∑ a : 𝒜, |lam₂ a|)| ≤
      |ε| * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ ↦ abs_abs_sub_abs_le (lam₁ a) (lam₂ a))
  rw [mspDualObj_def, mspDualObj_def]
  calc |(∫ ω, dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) ∂P + ε * ∑ a : 𝒜, |lam₁ a|) -
        (∫ ω, dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω)) ∂P + ε * ∑ a : 𝒜, |lam₂ a|)|
      ≤ |∫ ω, dualSurrogate (mspMu P X A lam₁ (X ω)) (r (X ω)) ∂P -
          ∫ ω, dualSurrogate (mspMu P X A lam₂ (X ω)) (r (X ω)) ∂P| +
          |(ε * ∑ a : 𝒜, |lam₁ a|) - (ε * ∑ a : 𝒜, |lam₂ a|)| := by
        rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring]
        exact abs_add_le _ _
    _ ≤ C * ∑ a : 𝒜, |lam₁ a - lam₂ a| + |ε| * ∑ a : 𝒜, |lam₁ a - lam₂ a| :=
        add_le_add hint_diff hpen
    _ = (C + |ε|) * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by ring

/-- Continuity of `mspDualObj` on `𝒜 → ℝ` when every protected group has positive probability. -/
theorem continuous_mspDualObj [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (A : Ω → 𝒜) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) (ε : ℝ) :
    Continuous (mspDualObj P X A r ε) := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  set K : ℝ := (∑ a : 𝒜, (1 / P.real {ω | A ω = a} + 1)) + |ε|
  have hcont_rhs : Continuous (fun lam : 𝒜 → ℝ ↦ K * ∑ a : 𝒜, |lam a - lam₀ a|) :=
    continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      continuous_abs.comp ((continuous_apply a).sub continuous_const))
  have htend : Tendsto (fun lam : 𝒜 → ℝ ↦ K * ∑ a : 𝒜, |lam a - lam₀ a|) (𝓝 lam₀) (𝓝 0) := by
    simpa using (hcont_rhs.continuousAt (x := lam₀)).tendsto
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ dist_nonneg) fun lam ↦ ?_
  dsimp only [K]
  simpa [Real.dist_eq] using abs_mspDualObj_sub_le P hX A hA_pos hr_meas hr_mem ε lam lam₀

end MSPDual

section KnownATestTime

variable {Ω 𝒳 𝒜 : Type*} [mΩ : MeasurableSpace Ω]

/-- Test-time-$A$ simplified MSP modifier (`eqn:muMSPAtrue`, `20-1143.tex:320`):
$\mu(x) = \frac{\lambda_{A(x)}}{p_A(A(x))} - \sum_{a \in \mathcal{A}} \lambda_a$. -/
noncomputable def mspMuKnownA [Fintype 𝒜] (P : Measure Ω) (A : Ω → 𝒜) (attr : 𝒳 → 𝒜)
    (lam : 𝒜 → ℝ) (x : 𝒳) : ℝ :=
  lam (attr x) / P.real {ω | A ω = attr x} - ∑ a : 𝒜, lam a

/-- Definitional expansion of `mspMuKnownA`. -/
lemma mspMuKnownA_def [Fintype 𝒜] (P : Measure Ω) (A : Ω → 𝒜) (attr : 𝒳 → 𝒜)
    (lam : 𝒜 → ℝ) (x : 𝒳) :
    mspMuKnownA P A attr lam x = lam (attr x) / P.real {ω | A ω = attr x} - ∑ a : 𝒜, lam a := by
  unfold mspMuKnownA; rfl

private lemma condProbEventFun_eq_indicator_ae [m𝒳 : MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] [DecidableEq 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜}
    (hattr : Measurable attr) (h_ae : (fun ω ↦ attr (X ω)) =ᵐ[P] A) (a : 𝒜) :
    (fun ω ↦ condProbEventFun P X {ω' | A ω' = a} (X ω)) =ᵐ[P]
      fun ω ↦ if a = attr (X ω) then (1 : ℝ) else 0 := by
  have hm : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hind_ae : ({ω' : Ω | A ω' = a}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P]
      ({ω' : Ω | attr (X ω') = a}.indicator (fun _ ↦ (1 : ℝ))) := by
    filter_upwards [h_ae] with ω hω
    have hω' : attr (X ω) = A ω := hω
    by_cases ha : A ω = a
    · have hax : attr (X ω) = a := hω'.trans ha
      simp [ha, hax]
    · have hax : attr (X ω) ≠ a := fun h ↦ ha (hω'.symm.trans h)
      simp [ha, hax]
  have hce1 := condExp_congr_ae (m := MeasurableSpace.comap X m𝒳) hind_ae
  have hset_comap : MeasurableSet[MeasurableSpace.comap X m𝒳] {ω' : Ω | attr (X ω') = a} :=
    ⟨attr ⁻¹' {a}, hattr (measurableSet_singleton a), by ext ω; simp⟩
  have hsm : StronglyMeasurable[MeasurableSpace.comap X m𝒳]
      ({ω' : Ω | attr (X ω') = a}.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hset_comap
  have hint : Integrable ({ω' : Ω | attr (X ω') = a}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hX (hattr (measurableSet_singleton a)))
  have hce2 := condExp_of_stronglyMeasurable hm hsm hint
  have hE : MeasurableSet {ω' : Ω | A ω' = a} := hA (measurableSet_singleton a)
  filter_upwards [condProbEventFun_comp_ae_eq_condExp P hX hE, hce1] with ω h1 h2
  rw [h1, h2, hce2]
  by_cases hax : a = attr (X ω) <;> simp [hax, eq_comm]

/-- When $A$ is a measurable function of $X$ (`20-1143.tex:318-321`) and every protected group has
positive probability, `mspMu` simplifies `P`-a.e. to `mspMuKnownA` (`eqn:muMSPAtrue`). -/
theorem mspMu_eq_mspMuKnownA_ae [m𝒳 : MeasurableSpace 𝒳] [Fintype 𝒜] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (h_ae : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    (lam : 𝒜 → ℝ) :
    (fun ω ↦ mspMu P X A lam (X ω)) =ᵐ[P] fun ω ↦ mspMuKnownA P A attr lam (X ω) := by
  classical
  have hae_all : ∀ᵐ ω ∂P, ∀ a : 𝒜,
      condProbEventFun P X {ω' | A ω' = a} (X ω) = if a = attr (X ω) then (1 : ℝ) else 0 := by
    rw [ae_all_iff]
    exact condProbEventFun_eq_indicator_ae P hX hA hattr h_ae
  filter_upwards [hae_all] with ω hω
  rw [mspMu_def, mspMuKnownA_def]
  have hsplit : ∀ a : 𝒜, lam a * (condProbEventFun P X {ω' | A ω' = a} (X ω) /
      P.real {ω' | A ω' = a} - 1) =
      (if a = attr (X ω) then lam a / P.real {ω' | A ω' = a} else 0) - lam a := fun a ↦ by
    rw [hω a]
    by_cases h : a = attr (X ω)
    · have hAp : P.real {ω' | A ω' = a} ≠ 0 := (hA_pos a).ne'
      simp only [← h, ↓reduceIte]
      field_simp [hAp]
    · simp [h]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

end KnownATestTime

end Papers.arxiv_1906_00066
