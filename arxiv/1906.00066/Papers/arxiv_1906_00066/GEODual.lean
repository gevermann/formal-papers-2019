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

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Generalized Equalized Odds Dual (`eqn:dualMEO`) and Test-Time-$A$ Reduction

This module formalizes the specialized generalized equalized odds (GEO) dual problem
(`eqn:dualMEO`), Proposition 3 (`prop:dualspecialize`) for GEO together with complementary
slackness, weak duality, convexity, zero-mean property of `geoMu`, global Lipschitz continuity of
`geoDualObj`, and the test-time-$A$ multiplier simplification (`eqn:muMEOAtrue`).

## Main declarations

- `Papers.arxiv_1906_00066.condProbAGivenY`, `Papers.arxiv_1906_00066.geoMu`,
  `Papers.arxiv_1906_00066.geoDualObj`: specialized GEO conditional probabilities, dual modifier,
  and objective (`eqn:dualMEO`).
- `Papers.arxiv_1906_00066.generalMu_geo_eq_ae`,
  `Papers.arxiv_1906_00066.generalDualObj_geo_eq`,
  `Papers.arxiv_1906_00066.geoDualObj_le_generalDualObj_geo`,
  `Papers.arxiv_1906_00066.geo_complementarity_of_isMin`: Proposition 3 (`prop:dualspecialize`)
  for GEO.
- `Papers.arxiv_1906_00066.weak_duality_geo`, `Papers.arxiv_1906_00066.convexOn_geoDualObj`,
  `Papers.arxiv_1906_00066.integral_geoMu_eq_zero`,
  `Papers.arxiv_1906_00066.abs_geoDualObj_sub_le`,
  `Papers.arxiv_1906_00066.continuous_geoDualObj`: analytic properties of the GEO dual.
- `Papers.arxiv_1906_00066.geoMuKnownA`, `Papers.arxiv_1906_00066.geoMu_eq_geoMuKnownA_ae`:
  test-time-$A$ simplification (`eqn:muMEOAtrue`).

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Section 3 Prop. `prop:dualspecialize`, Eqs.
`(eqn:dualMEO)`, `(eqn:muMEOAtrue)`, and Section `sec:proof:dualspecialize`, `20-1143.tex:1532`).

## Formalization notes

None in this module; see `Papers/arxiv-1906.00066/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

section GEODual

variable {Ω 𝒳 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳]

/-- Conditional group probability $p_{A \mid Y}(a \mid y) = \Pr(A = a, Y = y) / \Pr(Y = y)$
(totalized to $0$ when $\Pr(Y = y) = 0$). -/
noncomputable def condProbAGivenY (P : Measure Ω) (Y : Ω → Fin 2) (A : Ω → 𝒜)
    (a : 𝒜) (y : Fin 2) : ℝ :=
  P.real {ω | A ω = a ∧ Y ω = y} / P.real {ω | Y ω = y}

/-- Definitional expansion of `condProbAGivenY`. -/
lemma condProbAGivenY_def (P : Measure Ω) (Y : Ω → Fin 2) (A : Ω → 𝒜) (a : 𝒜) (y : Fin 2) :
    condProbAGivenY P Y A a y = P.real {ω | A ω = a ∧ Y ω = y} / P.real {ω | Y ω = y} := by
  unfold condProbAGivenY; rfl

/-- Specialized GEO dual modifier (`eqn:dualMEO`, `20-1143.tex:308`):
$\mu(x) = \sum_{y \in \{0,1\}} \frac{p_{Y \mid X}(y \mid x)}{p_Y(y)} \sum_{a \in \mathcal{A}}
\lambda_{a,y} \bigl(\frac{p_{A \mid X, Y}(a \mid x, y)}{p_{A \mid Y}(a \mid y)} - 1\bigr)$. -/
noncomputable def geoMu [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (lam : 𝒜 × Fin 2 → ℝ) (x : 𝒳) : ℝ :=
  ∑ y : Fin 2, (condProbY (origScore P X Y) y x / P.real {ω | Y ω = y}) *
    ∑ a : 𝒜, lam (a, y) * (condProbAGivenXY P X Y A a y x / condProbAGivenY P Y A a y - 1)

/-- Definitional expansion of `geoMu`. -/
lemma geoMu_def [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (A : Ω → 𝒜) (lam : 𝒜 × Fin 2 → ℝ) (x : 𝒳) :
    geoMu P X Y A lam x =
      ∑ y : Fin 2, (condProbY (origScore P X Y) y x / P.real {ω | Y ω = y}) *
        ∑ a : 𝒜, lam (a, y) *
          (condProbAGivenXY P X Y A a y x / condProbAGivenY P Y A a y - 1) := by
  unfold geoMu; rfl

/-- Measurability of `geoMu`. -/
@[fun_prop] theorem geoMu_measurable [Fintype 𝒜] (P : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (A : Ω → 𝒜) (lam : 𝒜 × Fin 2 → ℝ) :
    Measurable (geoMu P X Y A lam) := by
  unfold geoMu
  refine Finset.measurable_sum _ fun y _ ↦ Measurable.mul ?_ ?_
  · have hmY : Measurable (condProbY (origScore P X Y) y) := by
      fin_cases y
      · change Measurable (condProbY (origScore P X Y) 0)
        have heq : condProbY (origScore P X Y) 0 = fun x ↦ 1 - origScore P X Y x := by
          ext x; exact condProbY_zero _ x
        rw [heq]; exact measurable_const.sub (origScore_measurable P X Y)
      · change Measurable (condProbY (origScore P X Y) 1)
        have heq : condProbY (origScore P X Y) 1 = origScore P X Y := by
          ext x; exact condProbY_one _ x
        rw [heq]; exact origScore_measurable P X Y
    exact hmY.div_const _
  · refine Finset.measurable_sum _ fun a _ ↦ measurable_const.mul ?_
    exact ((condProbAGivenXY_measurable P X Y A a y).div_const _).sub measurable_const

private lemma prob_Y_pos_of_prob_AY_pos (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → 𝒜) (Y : Ω → Fin 2) (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    (y : Fin 2) : 0 < P.real {ω | Y ω = y} := by
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hu : P Set.univ = 0 := by rw [h, measure_empty]
    simp at hu
  obtain ⟨ω₀, _⟩ := hne
  have hsub : {ω | A ω = A ω₀ ∧ Y ω = y} ⊆ {ω | Y ω = y} := fun _ h ↦ h.2
  exact lt_of_lt_of_le (hAY_pos (A ω₀) y) (measureReal_mono hsub)

/-- Uniform pointwise bound on `|geoMu|` when every joint stratum `(a, y)` has positive
probability. -/
theorem abs_geoMu_le [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    (lam : 𝒜 × Fin 2 → ℝ) (x : 𝒳) :
    |geoMu P X Y A lam x| ≤
      ∑ y : Fin 2, (1 / P.real {ω | Y ω = y}) *
        ∑ a : 𝒜, |lam (a, y)| * (1 / condProbAGivenY P Y A a y + 1) := by
  have hY_pos : ∀ y, 0 < P.real {ω | Y ω = y} := prob_Y_pos_of_prob_AY_pos P A Y hAY_pos
  rw [geoMu_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  have hr := origScore_mem_Icc P X Y x
  have hcy : condProbY (origScore P X Y) y x ∈ Icc 0 1 := by
    fin_cases y
    · simp only [Fin.zero_eta, condProbY_zero]
      exact ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
    · simp only [Fin.mk_one, condProbY_one]
      exact hr
  have hy_bound : |condProbY (origScore P X Y) y x / P.real {ω | Y ω = y}| ≤
      1 / P.real {ω | Y ω = y} := by
    rw [abs_div, abs_of_nonneg hcy.1, abs_of_pos (hY_pos y)]
    exact div_le_div_of_nonneg_right hcy.2 (hY_pos y).le
  have hsum_bound : |∑ a : 𝒜, lam (a, y) *
      (condProbAGivenXY P X Y A a y x / condProbAGivenY P Y A a y - 1)| ≤
      ∑ a : 𝒜, |lam (a, y)| * (1 / condProbAGivenY P Y A a y + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    have hmem := condProbAGivenXY_mem_Icc P X Y A a y x
    have hca : 0 < condProbAGivenY P Y A a y := div_pos (hAY_pos a y) (hY_pos y)
    have hdiv : |condProbAGivenXY P X Y A a y x / condProbAGivenY P Y A a y| ≤
        1 / condProbAGivenY P Y A a y := by
      rw [abs_div, abs_of_nonneg hmem.1, abs_of_pos hca]
      exact div_le_div_of_nonneg_right hmem.2 hca.le
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |condProbAGivenXY P X Y A a y x / condProbAGivenY P Y A a y - 1|
        ≤ |condProbAGivenXY P X Y A a y x / condProbAGivenY P Y A a y| + |(-1 : ℝ)| :=
          abs_add_le _ (-1)
      _ ≤ 1 / condProbAGivenY P Y A a y + 1 := by simp only [abs_neg, abs_one]; linarith
  rw [abs_mul]
  exact mul_le_mul hy_bound hsum_bound (abs_nonneg _)
    (div_nonneg zero_le_one (hY_pos y).le)

/-- Linearity of `geoMu` in the dual vector `lam`. -/
theorem geoMu_add [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (A : Ω → 𝒜) (lam₁ lam₂ : 𝒜 × Fin 2 → ℝ) (x : 𝒳) :
    geoMu P X Y A (lam₁ + lam₂) x = geoMu P X Y A lam₁ x + geoMu P X Y A lam₂ x := by
  simp only [geoMu_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem geoMu_smul [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (A : Ω → 𝒜) (c : ℝ) (lam : 𝒜 × Fin 2 → ℝ) (x : 𝒳) :
    geoMu P X Y A (c • lam) x = c * geoMu P X Y A lam x := by
  simp only [geoMu_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem geoMu_sub [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (A : Ω → 𝒜) (lam₁ lam₂ : 𝒜 × Fin 2 → ℝ) (x : 𝒳) :
    geoMu P X Y A (lam₁ - lam₂) x = geoMu P X Y A lam₁ x - geoMu P X Y A lam₂ x := by
  have h := geoMu_add P X Y A lam₁ (-lam₂) x
  have hn : geoMu P X Y A (-lam₂) x = -geoMu P X Y A lam₂ x := by
    simpa using geoMu_smul P X Y A (-1 : ℝ) lam₂ x
  rw [sub_eq_add_neg, h, hn, sub_eq_add_neg]

/-- Specialized GEO dual objective (`eqn:dualMEO`, `20-1143.tex:307`):
$\mathbb{E}[g(\mu(X); r(X))] + \varepsilon \|\lambda\|_1$. -/
noncomputable def geoDualObj [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (r : 𝒳 → ℝ) (ε : ℝ) (lam : 𝒜 × Fin 2 → ℝ) : ℝ :=
  (∫ ω, dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω)) ∂P) + ε * ∑ ay : 𝒜 × Fin 2, |lam ay|

/-- Definitional expansion of `geoDualObj`. -/
lemma geoDualObj_def [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (r : 𝒳 → ℝ) (ε : ℝ) (lam : 𝒜 × Fin 2 → ℝ) :
    geoDualObj P X Y A r ε lam =
      (∫ ω, dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω)) ∂P) +
        ε * ∑ ay : 𝒜 × Fin 2, |lam ay| := by
  unfold geoDualObj; rfl

/-- Almost-sure equality between `generalMu` for the GEO reduction and `geoMu`
(`20-1143.tex:1575` Eq. `(eqn:muMEO)`), assuming positive joint probabilities
$\Pr(A = a, Y = y) > 0$. -/
theorem generalMu_geo_eq_ae [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    (lamPN : 𝒜 × Fin 2 × Bool → ℝ) :
    (fun ω ↦ generalMu P X geoCoeffs (geoEvents Y A) lamPN (X ω)) =ᵐ[P]
      fun ω ↦ geoMu P X Y A (fun (a, y) ↦ lamPN (a, y, true) - lamPN (a, y, false)) (X ω) := by
  have hae_y : ∀ᵐ ω ∂P, ∀ y : Fin 2,
      condProbEventFun P X {ω' | Y ω' = y} (X ω) = condProbY (origScore P X Y) y (X ω) := by
    rw [ae_all_iff]
    intro y
    exact (condProbY_origScore_comp_ae_eq P hX hY y).symm
  have hae_ay : ∀ᵐ ω ∂P, ∀ (a : 𝒜) (y : Fin 2),
      condProbEventFun P X {ω' | A ω' = a ∧ Y ω' = y} (X ω) =
        condProbY (origScore P X Y) y (X ω) * condProbAGivenXY P X Y A a y (X ω) := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro y
    exact condProbAY_ae_eq_condProbY_mul_condProbAGivenXY P hX hY hA a y
  filter_upwards [hae_y, hae_ay] with ω hωy hωay
  rw [generalMu_def, geoMu_def, Fintype.sum_prod_type]
  have hrow : ∀ a : 𝒜, ∑ p : Fin 2 × Bool, ∑ j : Fin 2,
      lamPN (a, p) * geoCoeffs (a, p) j *
        (condProbEventFun P X (geoEvents Y A (a, p) j) (X ω) / P.real (geoEvents Y A (a, p) j)) =
      ∑ y : Fin 2, (lamPN (a, y, true) - lamPN (a, y, false)) *
        ((condProbY (origScore P X Y) y (X ω) / P.real {ω' | Y ω' = y}) *
          (condProbAGivenXY P X Y A a y (X ω) / condProbAGivenY P Y A a y - 1)) := by
    intro a
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hAYp : P.real {ω' | A ω' = a ∧ Y ω' = y} ≠ 0 := (hAY_pos a y).ne'
    have hYp : P.real {ω' | Y ω' = y} ≠ 0 := by
      have hsub : {ω' | A ω' = a ∧ Y ω' = y} ⊆ {ω' | Y ω' = y} := fun _ h ↦ h.2
      have hle : P.real {ω' | A ω' = a ∧ Y ω' = y} ≤ P.real {ω' | Y ω' = y} :=
        measureReal_mono hsub
      exact (lt_of_lt_of_le (hAY_pos a y) hle).ne'
    simp only [Fin.sum_univ_two, Fin.isValue, geoCoeffs_apply, geoEvents_zero, geoEvents_one,
      signPairCoeffs_true_zero, signPairCoeffs_true_one, signPairCoeffs_false_zero,
      signPairCoeffs_false_one, Fintype.sum_bool, hωay a y, hωy y, condProbAGivenY_def]
    field_simp [hAYp, hYp]
    ring
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private def geoSplitPosNeg (lam : 𝒜 × Fin 2 → ℝ) (l : 𝒜 × Fin 2 × Bool) : ℝ :=
  splitPosNeg lam ((l.1, l.2.1), l.2.2)

private lemma geoSplitPosNeg_nonneg (lam : 𝒜 × Fin 2 → ℝ) (l : 𝒜 × Fin 2 × Bool) :
    0 ≤ geoSplitPosNeg lam l :=
  splitPosNeg_nonneg lam ((l.1, l.2.1), l.2.2)

private lemma geoSplitPosNeg_sub (lam : 𝒜 × Fin 2 → ℝ) (a : 𝒜) (y : Fin 2) :
    geoSplitPosNeg lam (a, y, true) - geoSplitPosNeg lam (a, y, false) = lam (a, y) :=
  splitPosNeg_sub lam (a, y)

private lemma geoSplitPosNeg_add (lam : 𝒜 × Fin 2 → ℝ) (a : 𝒜) (y : Fin 2) :
    geoSplitPosNeg lam (a, y, true) + geoSplitPosNeg lam (a, y, false) = |lam (a, y)| :=
  splitPosNeg_add lam (a, y)

/-- Proposition 3 (`prop:dualspecialize`, `20-1143.tex:380-405`), exact objective match for GEO. -/
theorem generalDualObj_geo_eq [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    (r : 𝒳 → ℝ) (ε : ℝ) (lam : 𝒜 × Fin 2 → ℝ) :
    generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A)
        (fun l ↦ splitPosNeg lam ((l.1, l.2.1), l.2.2)) =
      geoDualObj P X Y A r ε lam := by
  change generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A) (geoSplitPosNeg lam) =
    geoDualObj P X Y A r ε lam
  rw [generalDualObj_def, geoDualObj_def]
  have hint_eq : ∫ ω, dualSurrogate (generalMu P X geoCoeffs (geoEvents Y A) (geoSplitPosNeg lam)
      (X ω)) (r (X ω)) ∂P =
      ∫ ω, dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [generalMu_geo_eq_ae P hX hY hA hAY_pos (geoSplitPosNeg lam)] with ω hω
    have hlam : (fun p : 𝒜 × Fin 2 ↦
        geoSplitPosNeg lam (p.1, p.2, true) - geoSplitPosNeg lam (p.1, p.2, false)) = lam := by
      ext ⟨a, y⟩; exact geoSplitPosNeg_sub lam a y
    rw [hlam] at hω
    rw [hω]
  have hpen : ∑ l : 𝒜 × Fin 2 × Bool, ε * geoSplitPosNeg lam l =
      ε * ∑ ay : 𝒜 × Fin 2, |lam ay| := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Fintype.sum_bool, ← mul_add]
    exact congrArg (ε * ·) (geoSplitPosNeg_add lam a y)
  rw [hint_eq, hpen]

/-- Proposition 3 (`prop:dualspecialize`), lower-bound reduction for GEO. -/
theorem geoDualObj_le_generalDualObj_geo [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    (r : 𝒳 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {lamPN : 𝒜 × Fin 2 × Bool → ℝ}
    (hlam : ∀ l, 0 ≤ lamPN l) :
    geoDualObj P X Y A r ε (fun (a, y) ↦ lamPN (a, y, true) - lamPN (a, y, false)) ≤
      generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A) lamPN := by
  rw [geoDualObj_def, generalDualObj_def]
  have hint_eq : ∫ ω, dualSurrogate (geoMu P X Y A
      (fun (a, y) ↦ lamPN (a, y, true) - lamPN (a, y, false)) (X ω)) (r (X ω)) ∂P =
      ∫ ω, dualSurrogate (generalMu P X geoCoeffs (geoEvents Y A) lamPN (X ω)) (r (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [generalMu_geo_eq_ae P hX hY hA hAY_pos lamPN] with ω hω
    rw [hω]
  have hpen : ε * ∑ ay : 𝒜 × Fin 2, |lamPN (ay.1, ay.2, true) - lamPN (ay.1, ay.2, false)| ≤
      ∑ l : 𝒜 × Fin 2 × Bool, ε * lamPN l := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    simp only [Fintype.sum_bool, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε
    have habs : |lamPN (a, y, true) - lamPN (a, y, false)| ≤
        |lamPN (a, y, true)| + |lamPN (a, y, false)| := abs_sub _ _
    rwa [abs_of_nonneg (hlam (a, y, true)), abs_of_nonneg (hlam (a, y, false))] at habs
  linarith

/-- Complementary slackness for GEO (`20-1143.tex:1575`): when $\varepsilon > 0$, any
nonnegative minimizer $\lambda^{\pm}$ of the general GEO dual satisfies
$\lambda^+_{a,y} = 0 \vee \lambda^-_{a,y} = 0$ for all $(a, y)$. -/
theorem geo_complementarity_of_isMin [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    (r : 𝒳 → ℝ) {ε : ℝ} (hε : 0 < ε) {lamPN : 𝒜 × Fin 2 × Bool → ℝ}
    (hlam : ∀ l, 0 ≤ lamPN l)
    (hmin : ∀ lam' : 𝒜 × Fin 2 × Bool → ℝ, (∀ l, 0 ≤ lam' l) →
      generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A) lamPN ≤
        generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A) lam')
    (ay : 𝒜 × Fin 2) :
    lamPN (ay.1, ay.2, true) = 0 ∨ lamPN (ay.1, ay.2, false) = 0 := by
  let lam : 𝒜 × Fin 2 → ℝ := fun (a, y) ↦ lamPN (a, y, true) - lamPN (a, y, false)
  have hopt : generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A) lamPN ≤
      generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A)
        (fun l ↦ splitPosNeg lam ((l.1, l.2.1), l.2.2)) :=
    hmin (geoSplitPosNeg lam) (geoSplitPosNeg_nonneg lam)
  rw [generalDualObj_geo_eq P hX hY hA hAY_pos r ε lam] at hopt
  have hle := geoDualObj_le_generalDualObj_geo P hX hY hA hAY_pos r hε.le hlam
  have heq : geoDualObj P X Y A r ε lam =
      generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A) lamPN := le_antisymm hle hopt
  have hint_eq : ∫ ω, dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω)) ∂P =
      ∫ ω, dualSurrogate (generalMu P X geoCoeffs (geoEvents Y A) lamPN (X ω)) (r (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [generalMu_geo_eq_ae P hX hY hA hAY_pos lamPN] with ω hω
    rw [hω]
  rw [geoDualObj_def, generalDualObj_def, hint_eq] at heq
  have hpen_eq : ε * ∑ p : 𝒜 × Fin 2, |lam p| = ∑ l : 𝒜 × Fin 2 × Bool, ε * lamPN l := by linarith
  have hsum_pair : ∑ l : 𝒜 × Fin 2 × Bool, ε * lamPN l =
      ∑ p : 𝒜 × Fin 2, ∑ s : Bool, ε * lamPN (p.1, p.2, s) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
  rw [hsum_pair, Finset.mul_sum] at hpen_eq
  have hterm_le : ∀ p ∈ (Finset.univ : Finset (𝒜 × Fin 2)),
      ε * |lam p| ≤ ∑ s : Bool, ε * lamPN (p.1, p.2, s) := fun ⟨a, y⟩ _ ↦ by
    simp only [Fintype.sum_bool, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have habs : |lamPN (a, y, true) - lamPN (a, y, false)| ≤
        |lamPN (a, y, true)| + |lamPN (a, y, false)| := abs_sub _ _
    rwa [abs_of_nonneg (hlam (a, y, true)), abs_of_nonneg (hlam (a, y, false))] at habs
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).1 hpen_eq ay (Finset.mem_univ ay)
  simp only [Fintype.sum_bool, ← mul_add] at hterm_eq
  have hsum_eq : |lamPN (ay.1, ay.2, true) - lamPN (ay.1, ay.2, false)| =
      lamPN (ay.1, ay.2, true) + lamPN (ay.1, ay.2, false) := mul_left_cancel₀ hε.ne' hterm_eq
  rcases le_total (lamPN (ay.1, ay.2, true)) (lamPN (ay.1, ay.2, false)) with hle' | hle'
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hle')] at hsum_eq
    linarith
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hle')] at hsum_eq
    linarith

/-- Weak duality for GEO (`eqn:dualMEO`) when every joint stratum `(a, y)` has positive
probability: every GEO-feasible score has negative cross-entropy at most `geoDualObj`. -/
theorem weak_duality_geo [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} {q : 𝒳 → ℝ}
    (hq_meas : Measurable q) (hq_mem : ∀ x, q x ∈ Icc 0 1)
    (hfeas : GEOFairnessFeasible P X Y A ε q) (lam : 𝒜 × Fin 2 → ℝ) :
    -((∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P : ℝ≥0∞) : EReal) ≤
      (geoDualObj P X Y A r ε lam : EReal) := by
  have hY_pos : ∀ y, 0 < P.real {ω | Y ω = y} := prob_Y_pos_of_prob_AY_pos P A Y hAY_pos
  have hE : ∀ (l : 𝒜 × Fin 2 × Bool) (j : Fin 2), MeasurableSet (geoEvents Y A l j) := fun l j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, geoEvents_zero]
      exact (hA (measurableSet_singleton l.1)).inter (hY (measurableSet_singleton l.2.1))
    · simp only [Fin.mk_one, geoEvents_one]; exact hY (measurableSet_singleton l.2.1)
  have hE_pos : ∀ (l : 𝒜 × Fin 2 × Bool) (j : Fin 2), 0 < P.real (geoEvents Y A l j) :=
    fun l j ↦ by
      fin_cases j
      · simp only [Fin.zero_eta, geoEvents_zero]; exact hAY_pos l.1 l.2.1
      · simp only [Fin.mk_one, geoEvents_one]; exact hY_pos l.2.1
  have hlin := (geoFairnessFeasible_iff_linearFairnessFeasible P X Y A ε q).1 hfeas
  have hw : -((∫⁻ ω, (binaryCrossEntropyEReal (r (X ω)) (q (X ω))).toENNReal ∂P : ℝ≥0∞) : EReal) ≤
      (generalDualObj P X r geoCoeffs (fun _ ↦ ε) (geoEvents Y A)
        (fun l ↦ splitPosNeg lam ((l.1, l.2.1), l.2.2)) : EReal) :=
    weak_duality_linearFairness P hX hr_meas hr_mem geoCoeffs (fun _ ↦ ε) hE hE_pos
      (geoSplitPosNeg_nonneg lam) hq_meas hq_mem hlin
  rwa [generalDualObj_geo_eq P hX hY hA hAY_pos r ε lam] at hw

private lemma integrable_dualSurrogate_geoMu [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → Fin 2) (A : Ω → 𝒜)
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) (lam : 𝒜 × Fin 2 → ℝ) :
    Integrable (fun ω ↦ dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω))) P := by
  have hm_comp : Measurable (fun ω ↦ (geoMu P X Y A lam (X ω), r (X ω))) :=
    ((geoMu_measurable P X Y A lam).comp hX).prodMk (hr_meas.comp hX)
  have hsub_meas : Measurable (fun ω ↦ dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω))) := by
    have hcont_sub : Continuous (fun p : (Set.univ ×ˢ Icc (0 : ℝ) 1) ↦
        dualSurrogate p.1.1 p.1.2) :=
      continuousOn_iff_continuous_domRestrict.mp continuousOn_dualSurrogate
    exact hcont_sub.measurable.comp
      (hm_comp.subtype_mk (h := fun ω ↦ ⟨trivial, hr_mem (X ω)⟩))
  refine Integrable.of_bound hsub_meas.aestronglyMeasurable
    (Real.log 2 + ∑ y : Fin 2, (1 / P.real {ω | Y ω = y}) *
      ∑ a : 𝒜, |lam (a, y)| * (1 / condProbAGivenY P Y A a y + 1))
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_dualSurrogate_le _ (hr_mem _)).trans
    (add_le_add_right (abs_geoMu_le P X Y A hAY_pos lam (X ω)) _)

/-- Convexity of `geoDualObj` for $\varepsilon \ge 0$ when every joint stratum `(a, y)` has
positive probability. -/
theorem convexOn_geoDualObj [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → Fin 2) (A : Ω → 𝒜)
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (geoDualObj P X Y A r ε) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hcomb : ∀ x, geoMu P X Y A (a₁ • lam₁ + a₂ • lam₂) x =
      a₁ * geoMu P X Y A lam₁ x + a₂ * geoMu P X Y A lam₂ x := fun x ↦ by
    rw [geoMu_add, geoMu_smul, geoMu_smul]
  have hpt : ∀ ω, dualSurrogate (geoMu P X Y A (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ≤
      a₁ * dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) +
        a₂ * dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω)) := fun ω ↦ by
    rw [hcomb (X ω)]
    simpa [smul_eq_mul] using (convexOn_dualSurrogate (hr_mem (X ω))).2 trivial trivial ha₁ ha₂ hsum
  have hint1 := integrable_dualSurrogate_geoMu P hX Y A hAY_pos hr_meas hr_mem lam₁
  have hint2 := integrable_dualSurrogate_geoMu P hX Y A hAY_pos hr_meas hr_mem lam₂
  have hintc :=
    integrable_dualSurrogate_geoMu P hX Y A hAY_pos hr_meas hr_mem (a₁ • lam₁ + a₂ • lam₂)
  have hint_mono : ∫ ω, dualSurrogate (geoMu P X Y A (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ∂P ≤
      a₁ * ∫ ω, dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) ∂P +
        a₂ * ∫ ω, dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω)) ∂P := by
    calc ∫ ω, dualSurrogate (geoMu P X Y A (a₁ • lam₁ + a₂ • lam₂) (X ω)) (r (X ω)) ∂P
        ≤ ∫ ω, (a₁ * dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) +
            a₂ * dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω))) ∂P :=
          integral_mono hintc ((hint1.const_mul a₁).add (hint2.const_mul a₂)) hpt
      _ = a₁ * ∫ ω, dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) ∂P +
          a₂ * ∫ ω, dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω)) ∂P := by
        rw [integral_add (hint1.const_mul a₁) (hint2.const_mul a₂), integral_const_mul,
          integral_const_mul]
  have hnorm : ε * ∑ ay : 𝒜 × Fin 2, |(a₁ • lam₁ + a₂ • lam₂) ay| ≤
      a₁ * (ε * ∑ ay : 𝒜 × Fin 2, |lam₁ ay|) + a₂ * (ε * ∑ ay : 𝒜 × Fin 2, |lam₂ ay|) := by
    have htri : ∑ ay : 𝒜 × Fin 2, |a₁ * lam₁ ay + a₂ * lam₂ ay| ≤
        a₁ * ∑ ay : 𝒜 × Fin 2, |lam₁ ay| + a₂ * ∑ ay : 𝒜 × Fin 2, |lam₂ ay| := by
      calc ∑ ay : 𝒜 × Fin 2, |a₁ * lam₁ ay + a₂ * lam₂ ay|
          ≤ ∑ ay : 𝒜 × Fin 2, (|a₁ * lam₁ ay| + |a₂ * lam₂ ay|) :=
            Finset.sum_le_sum fun ay _ ↦ abs_add_le _ _
        _ = ∑ ay : 𝒜 × Fin 2, (a₁ * |lam₁ ay| + a₂ * |lam₂ ay|) := by
            refine Finset.sum_congr rfl fun ay _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
        _ = a₁ * ∑ ay : 𝒜 × Fin 2, |lam₁ ay| + a₂ * ∑ ay : 𝒜 × Fin 2, |lam₂ ay| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (mul_le_mul_of_nonneg_left htri hε).trans_eq (by ring)
  simp only [geoDualObj_def, smul_eq_mul]
  linarith

/-- Zero expectation of the GEO modifier `geoMu` when every joint stratum `(a, y)` has positive
probability (`20-1143.tex:1747` Eq. `(eqn:E[g]LB)`). -/
theorem integral_geoMu_eq_zero [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y}) (lam : 𝒜 × Fin 2 → ℝ) :
    ∫ ω, geoMu P X Y A lam (X ω) ∂P = 0 := by
  have hY_pos : ∀ y, 0 < P.real {ω | Y ω = y} := prob_Y_pos_of_prob_AY_pos P A Y hAY_pos
  have hE : ∀ (l : 𝒜 × Fin 2 × Bool) (j : Fin 2), MeasurableSet (geoEvents Y A l j) := fun l j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, geoEvents_zero]
      exact (hA (measurableSet_singleton l.1)).inter (hY (measurableSet_singleton l.2.1))
    · simp only [Fin.mk_one, geoEvents_one]; exact hY (measurableSet_singleton l.2.1)
  have hE_pos : ∀ (l : 𝒜 × Fin 2 × Bool) (j : Fin 2), 0 < P.real (geoEvents Y A l j) :=
    fun l j ↦ by
      fin_cases j
      · simp only [Fin.zero_eta, geoEvents_zero]; exact hAY_pos l.1 l.2.1
      · simp only [Fin.mk_one, geoEvents_one]; exact hY_pos l.2.1
  have hae := generalMu_geo_eq_ae P hX hY hA hAY_pos (geoSplitPosNeg lam)
  have hlam : (fun p : 𝒜 × Fin 2 ↦
      geoSplitPosNeg lam (p.1, p.2, true) - geoSplitPosNeg lam (p.1, p.2, false)) = lam := by
    ext ⟨a, y⟩; exact geoSplitPosNeg_sub lam a y
  rw [hlam] at hae
  have hpen := fairnessPenalty_eq_integral_generalMu P hX geoCoeffs hE hE_pos (geoSplitPosNeg lam)
    (q := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
  simp only [mul_one] at hpen
  rw [← integral_congr_ae hae, ← hpen]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hcm0 : condMean P (geoEvents Y A l 0) (fun _ ↦ (1 : ℝ)) = 1 := by
    simp only [geoEvents_zero, condMean_def, setIntegral_const, smul_eq_mul, mul_one,
      div_self (hAY_pos l.1 l.2.1).ne']
  have hcm1 : condMean P (geoEvents Y A l 1) (fun _ ↦ (1 : ℝ)) = 1 := by
    simp only [geoEvents_one, condMean_def, setIntegral_const,
      smul_eq_mul, mul_one, div_self (hY_pos l.2.1).ne']
  rw [Fin.sum_univ_two, hcm0, hcm1]
  rcases l with ⟨a, y, s⟩
  cases s <;> simp

/-- Global $\ell_1$-Lipschitz bound on `geoDualObj` when every joint stratum `(a, y)` has
positive probability. -/
theorem abs_geoDualObj_sub_le [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → Fin 2) (A : Ω → 𝒜)
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    (ε : ℝ) (lam₁ lam₂ : 𝒜 × Fin 2 → ℝ) :
    |geoDualObj P X Y A r ε lam₁ - geoDualObj P X Y A r ε lam₂| ≤
      ((∑ y : Fin 2, ∑ a : 𝒜,
          (1 / P.real {ω | Y ω = y}) * (1 / condProbAGivenY P Y A a y + 1)) + |ε|) *
        ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by
  have hY_pos : ∀ y, 0 < P.real {ω | Y ω = y} := prob_Y_pos_of_prob_AY_pos P A Y hAY_pos
  set C : ℝ := ∑ y : Fin 2, ∑ a : 𝒜,
    (1 / P.real {ω | Y ω = y}) * (1 / condProbAGivenY P Y A a y + 1)
  have hterm_nn : ∀ (y : Fin 2) (a : 𝒜),
      0 ≤ (1 / P.real {ω | Y ω = y}) * (1 / condProbAGivenY P Y A a y + 1) := fun y a ↦
    mul_nonneg (div_nonneg zero_le_one (hY_pos y).le)
      (add_nonneg (div_nonneg zero_le_one (div_pos (hAY_pos a y) (hY_pos y)).le)
        zero_le_one)
  have hsingle : ∀ (a : 𝒜) (y : Fin 2),
      (1 / P.real {ω | Y ω = y}) * (1 / condProbAGivenY P Y A a y + 1) ≤ C := fun a y ↦ by
    have h1 := Finset.single_le_sum (f := fun a' : 𝒜 ↦
        (1 / P.real {ω | Y ω = y}) * (1 / condProbAGivenY P Y A a' y + 1))
      (fun a' _ ↦ hterm_nn y a') (Finset.mem_univ a)
    have h2 := Finset.single_le_sum (f := fun y' : Fin 2 ↦ ∑ a' : 𝒜,
        (1 / P.real {ω | Y ω = y'}) * (1 / condProbAGivenY P Y A a' y' + 1))
      (fun y' _ ↦ Finset.sum_nonneg fun a' _ ↦ hterm_nn y' a') (Finset.mem_univ y)
    exact h1.trans h2
  have hint1 := integrable_dualSurrogate_geoMu P hX Y A hAY_pos hr_meas hr_mem lam₁
  have hint2 := integrable_dualSurrogate_geoMu P hX Y A hAY_pos hr_meas hr_mem lam₂
  have hdiff_le : ∀ ω, |dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) -
      dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω))| ≤
      C * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := fun ω ↦ by
    refine (abs_dualSurrogate_sub_le _ _ (hr_mem (X ω))).trans ?_
    rw [← geoMu_sub]
    refine (abs_geoMu_le P X Y A hAY_pos (lam₁ - lam₂) (X ω)).trans ?_
    simp_rw [Finset.mul_sum]
    have hrhs : ∑ ay : 𝒜 × Fin 2, C * |lam₁ ay - lam₂ ay| =
        ∑ y : Fin 2, ∑ a : 𝒜, C * |lam₁ (a, y) - lam₂ (a, y)| := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hrhs]
    refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
    simp only [Pi.sub_apply]
    calc (1 / P.real {ω' | Y ω' = y}) * (|lam₁ (a, y) - lam₂ (a, y)| *
          (1 / condProbAGivenY P Y A a y + 1))
        = |lam₁ (a, y) - lam₂ (a, y)| *
            ((1 / P.real {ω' | Y ω' = y}) * (1 / condProbAGivenY P Y A a y + 1)) := by ring
      _ ≤ |lam₁ (a, y) - lam₂ (a, y)| * C := mul_le_mul_of_nonneg_left (hsingle a y) (abs_nonneg _)
      _ = C * |lam₁ (a, y) - lam₂ (a, y)| := mul_comm _ _
  have hint_diff : |∫ ω, dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) ∂P -
      ∫ ω, dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω)) ∂P| ≤
      C * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by
    rw [← integral_sub hint1 hint2]
    calc |∫ ω, (dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) -
            dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω))) ∂P|
        ≤ ∫ ω, |dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) -
            dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω))| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω : Ω, (C * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay|) ∂P :=
          integral_mono (hint1.sub hint2).abs (integrable_const _) hdiff_le
      _ = C * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by simp
  have hpen : |(ε * ∑ ay : 𝒜 × Fin 2, |lam₁ ay|) - (ε * ∑ ay : 𝒜 × Fin 2, |lam₂ ay|)| ≤
      |ε| * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ay _ ↦ abs_abs_sub_abs_le (lam₁ ay) (lam₂ ay))
  rw [geoDualObj_def, geoDualObj_def]
  calc |(∫ ω, dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) ∂P +
          ε * ∑ ay : 𝒜 × Fin 2, |lam₁ ay|) -
        (∫ ω, dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω)) ∂P +
          ε * ∑ ay : 𝒜 × Fin 2, |lam₂ ay|)|
      ≤ |∫ ω, dualSurrogate (geoMu P X Y A lam₁ (X ω)) (r (X ω)) ∂P -
          ∫ ω, dualSurrogate (geoMu P X Y A lam₂ (X ω)) (r (X ω)) ∂P| +
          |(ε * ∑ ay : 𝒜 × Fin 2, |lam₁ ay|) - (ε * ∑ ay : 𝒜 × Fin 2, |lam₂ ay|)| := by
        rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring]
        exact abs_add_le _ _
    _ ≤ C * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| +
          |ε| * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := add_le_add hint_diff hpen
    _ = (C + |ε|) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by ring

/-- Continuity of `geoDualObj` on `𝒜 × Fin 2 → ℝ` when every joint stratum `(a, y)` has positive
probability. -/
theorem continuous_geoDualObj [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → Fin 2) (A : Ω → 𝒜)
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) (ε : ℝ) :
    Continuous (geoDualObj P X Y A r ε) := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  set K : ℝ := (∑ y : Fin 2, ∑ a : 𝒜,
    (1 / P.real {ω | Y ω = y}) * (1 / condProbAGivenY P Y A a y + 1)) + |ε|
  have hcont_rhs : Continuous
      (fun lam : 𝒜 × Fin 2 → ℝ ↦ K * ∑ ay : 𝒜 × Fin 2, |lam ay - lam₀ ay|) :=
    continuous_const.mul (continuous_finsetSum _ fun ay _ ↦
      continuous_abs.comp ((continuous_apply ay).sub continuous_const))
  have htend : Tendsto (fun lam : 𝒜 × Fin 2 → ℝ ↦ K * ∑ ay : 𝒜 × Fin 2, |lam ay - lam₀ ay|)
      (𝓝 lam₀) (𝓝 0) := by
    simpa using (hcont_rhs.continuousAt (x := lam₀)).tendsto
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ dist_nonneg) fun lam ↦ ?_
  dsimp only [K]
  simpa [Real.dist_eq] using abs_geoDualObj_sub_le P hX Y A hAY_pos hr_meas hr_mem ε lam lam₀

end GEODual

section KnownATestTime

variable {Ω 𝒳 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳]

/-- Test-time-$A$ simplified GEO modifier (`eqn:muMEOAtrue`, `20-1143.tex:323`):
$\mu(x) = \sum_{y \in \{0,1\}} \frac{p_{Y \mid X}(y \mid x)}{p_Y(y)}
\Bigl(\frac{\lambda_{A(x), y}}{p_{A \mid Y}(A(x) \mid y)} - \sum_{a \in \mathcal{A}}
\lambda_{a, y}\Bigr)$. -/
noncomputable def geoMuKnownA [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (attr : 𝒳 → 𝒜) (lam : 𝒜 × Fin 2 → ℝ) (x : 𝒳) : ℝ :=
  ∑ y : Fin 2, (condProbY (origScore P X Y) y x / P.real {ω | Y ω = y}) *
    (lam (attr x, y) / condProbAGivenY P Y A (attr x) y - ∑ a : 𝒜, lam (a, y))

/-- Definitional expansion of `geoMuKnownA`. -/
lemma geoMuKnownA_def [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (A : Ω → 𝒜) (attr : 𝒳 → 𝒜) (lam : 𝒜 × Fin 2 → ℝ) (x : 𝒳) :
    geoMuKnownA P X Y A attr lam x =
      ∑ y : Fin 2, (condProbY (origScore P X Y) y x / P.real {ω | Y ω = y}) *
        (lam (attr x, y) / condProbAGivenY P Y A (attr x) y - ∑ a : 𝒜, lam (a, y)) := by
  unfold geoMuKnownA; rfl

/-- When $A$ is a measurable function of $X$ (`20-1143.tex:318-324`) and every joint stratum
`(a, y)` has positive probability, `geoMu` simplifies `P`-a.e. to `geoMuKnownA`
(`eqn:muMEOAtrue`). -/
theorem geoMu_eq_geoMuKnownA_ae [Fintype 𝒜] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (h_ae : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    (lam : 𝒜 × Fin 2 → ℝ) :
    (fun ω ↦ geoMu P X Y A lam (X ω)) =ᵐ[P]
      fun ω ↦ geoMuKnownA P X Y A attr lam (X ω) := by
  classical
  have hY_pos : ∀ y, 0 < P.real {ω | Y ω = y} := prob_Y_pos_of_prob_AY_pos P A Y hAY_pos
  have hm : MeasurableSpace.comap X m𝒳 ≤ mΩ := hX.comap_le
  have hae_ay : ∀ᵐ ω ∂P, ∀ (a : 𝒜) (y : Fin 2),
      condProbEventFun P X {ω' | A ω' = a ∧ Y ω' = y} (X ω) =
        condProbY (origScore P X Y) y (X ω) * condProbAGivenXY P X Y A a y (X ω) := by
    rw [ae_all_iff]
    intro a; rw [ae_all_iff]; intro y
    exact condProbAY_ae_eq_condProbY_mul_condProbAGivenXY P hX hY hA a y
  have hae_ind : ∀ᵐ ω ∂P, ∀ (a : 𝒜) (y : Fin 2),
      condProbEventFun P X {ω' | A ω' = a ∧ Y ω' = y} (X ω) =
        (if attr (X ω) = a then (1 : ℝ) else 0) * condProbY (origScore P X Y) y (X ω) := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro y
    have hEAY : MeasurableSet {ω' : Ω | A ω' = a ∧ Y ω' = y} :=
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
    have hEY : MeasurableSet {ω' : Ω | Y ω' = y} := hY (measurableSet_singleton y)
    have hind_ae : ({ω' : Ω | A ω' = a ∧ Y ω' = y}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P]
        fun ω' ↦ ({ω'' : Ω | attr (X ω'') = a}.indicator (fun _ ↦ (1 : ℝ)) ω') *
          ({ω'' : Ω | Y ω'' = y}.indicator (fun _ ↦ (1 : ℝ)) ω') := by
      filter_upwards [h_ae] with ω hω
      by_cases ha : A ω = a <;> by_cases hy : Y ω = y <;> simp [ha, hy, hω]
    have hce1 := condExp_congr_ae (m := MeasurableSpace.comap X m𝒳) hind_ae
    have hset_comap : MeasurableSet[MeasurableSpace.comap X m𝒳] {ω' : Ω | attr (X ω') = a} :=
      ⟨attr ⁻¹' {a}, hattr (measurableSet_singleton a), by ext ω; simp⟩
    have hsm : StronglyMeasurable[MeasurableSpace.comap X m𝒳]
        ({ω' : Ω | attr (X ω') = a}.indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hset_comap
    have hprod_int : Integrable (fun ω' ↦
        ({ω'' : Ω | attr (X ω'') = a}.indicator (fun _ ↦ (1 : ℝ)) ω') *
          ({ω'' : Ω | Y ω'' = y}.indicator (fun _ ↦ (1 : ℝ)) ω')) P := by
      refine Integrable.of_bound
        ((hsm.mono hm).mul (stronglyMeasurable_const.indicator hEY)).aestronglyMeasurable 1
        (ae_of_all P fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |{ω'' : Ω | attr (X ω'') = a}.indicator (fun _ ↦ (1 : ℝ)) ω'| ≤ 1 := by
            by_cases h : attr (X ω') = a <;> simp [h]
          have h2 : |{ω'' : Ω | Y ω'' = y}.indicator (fun _ ↦ (1 : ℝ)) ω'| ≤ 1 := by
            by_cases h : Y ω' = y <;> simp [h]
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P)
      (m := MeasurableSpace.comap X m𝒳) hsm hprod_int ((integrable_const (1 : ℝ)).indicator hEY)
    filter_upwards [condProbEventFun_comp_ae_eq_condExp P hX hEAY, hce1, hpull,
      condProbEventFun_comp_ae_eq_condExp P hX hEY,
      condProbY_origScore_comp_ae_eq P hX hY y] with ω h1 h2 h3 hEY_ce h4
    have h3' : P[fun ω' ↦ ({ω'' : Ω | attr (X ω'') = a}.indicator (fun _ ↦ (1 : ℝ)) ω') *
        ({ω'' : Ω | Y ω'' = y}.indicator (fun _ ↦ (1 : ℝ)) ω') |
        MeasurableSpace.comap X m𝒳] ω =
        ({ω' : Ω | attr (X ω') = a}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          P[{ω'' : Ω | Y ω'' = y}.indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap X m𝒳] ω := h3
    rw [h1, h2, h3', ← hEY_ce, ← h4]
    by_cases hax : attr (X ω) = a <;> simp [hax]
  filter_upwards [hae_ay, hae_ind] with ω hωay hωind
  rw [geoMu_def, geoMuKnownA_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy0 : condProbY (origScore P X Y) y (X ω) = 0
  · simp [hy0]
  · have hsum_a : ∑ a : 𝒜, lam (a, y) *
        (condProbAGivenXY P X Y A a y (X ω) / condProbAGivenY P Y A a y - 1) =
        lam (attr (X ω), y) / condProbAGivenY P Y A (attr (X ω)) y - ∑ a : 𝒜, lam (a, y) := by
      have hterm : ∀ a : 𝒜, condProbAGivenXY P X Y A a y (X ω) =
          if attr (X ω) = a then (1 : ℝ) else 0 := fun a ↦ by
        have h1 := hωay a y
        have h2 := hωind a y
        exact mul_left_cancel₀ hy0 (h1.symm.trans (h2.trans (mul_comm _ _)))
      have hrewrite : ∀ a : 𝒜, lam (a, y) *
          (condProbAGivenXY P X Y A a y (X ω) / condProbAGivenY P Y A a y - 1) =
          (if a = attr (X ω) then lam (a, y) / condProbAGivenY P Y A a y else 0) -
            lam (a, y) := fun a ↦ by
        rw [hterm a]
        by_cases h : a = attr (X ω)
        · have hcne : condProbAGivenY P Y A a y ≠ 0 := (div_pos (hAY_pos a y) (hY_pos y)).ne'
          simp only [← h, ↓reduceIte]
          field_simp [hcne]
        · simp [h, ne_comm.mp h]
      simp_rw [hrewrite, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']
    rw [hsum_a]

end KnownATestTime

end Papers.arxiv_1906_00066
