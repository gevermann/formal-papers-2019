module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. A. Ayupov, A. A. Zaitov, "On a metric
   on the space of monetary risk measures", arXiv:1906.11205v1, https://arxiv.org/abs/1906.11205.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11205.Defs
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Real.Cardinality

/-!
# Two-Point Risk Measure Examples, Counterexamples, and Uncountability

This module formalizes the two-point example on `X = {0, 1}` (modeled via `Bool`, with `false`
representing `0` and `true` representing `1`) from Section 1 (Example 1.1) of Sh. A. Ayupov and
A. A. Zaitov, "On a metric on the space of monetary risk measures" (`arXiv:1906.11205v1`),
together with counterexamples to the literal piecewise formula, a repaired two-point family, and a
proof that `NormedMonetaryRiskMeasure Bool` (`O(Bool)`) is uncountable under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_11205.exampleAlpha`: the literal piecewise coefficient `α(φ)` from
  Example 1.1 (Equation (2)).
* `Papers.arxiv_1906_11205.exampleFunctional`: the literal two-point functional `μ(φ)` from
  Example 1.1 (Equation (1)).
* `Papers.arxiv_1906_11205.exampleAlpha_fourth_fifth_overlap`,
  `Papers.arxiv_1906_11205.exampleAlpha_zero_lags_lt`: witness that the fourth and fifth
  piecewise branch conditions of `exampleAlpha` overlap and omit the `<` / `<` case.
* `Papers.arxiv_1906_11205.not_isNormedMonetaryRiskMeasure_exampleFunctional`: counterexample
  showing `exampleFunctional` fails monotonicity for general admissible lag parameters `l₁, …, l₄`.
* `Papers.arxiv_1906_11205.repairedExampleFunctional`,
  `Papers.arxiv_1906_11205.isNormedMonetaryRiskMeasure_repairedExampleFunctional`,
  `Papers.arxiv_1906_11205.repairedExampleMeasure`: the repaired two-point family with zero
  lags and corrected branch inequality, verified to be a normed monetary risk measure on `Bool`.
* `Papers.arxiv_1906_11205.not_countable_normedMonetaryRiskMeasure_bool`: proof that
  `NormedMonetaryRiskMeasure Bool` is uncountable via an explicit injection from `unitInterval`.

## Source correspondence

* Section 1 (Example 1.1, Equations (1)–(2) in `arXiv:1906.11205v1`):
  `exampleAlpha`, `exampleFunctional`, `exampleAlpha_fourth_fifth_overlap`,
  `exampleAlpha_zero_lags_lt`, `not_isNormedMonetaryRiskMeasure_exampleFunctional`,
  `repairedExampleFunctional`, `isNormedMonetaryRiskMeasure_repairedExampleFunctional`,
  `repairedExampleMeasure`, and `not_countable_normedMonetaryRiskMeasure_bool`.

## Formalization notes

Two discrepancies occur in Section 1 Example 1.1 (Equations (1)–(2) in `arXiv:1906.11205v1`):

1. **Overlapping and omitted piecewise branch conditions (Equation (2))**: the fourth case
   (`φ(0) + λ₁ < φ(1) + λ₂` and `φ(0) + λ₃ ≥ φ(1) + λ₄`) and fifth case
   (`φ(0) + λ₁ < φ(1) + λ₂` and `φ(0) + λ₃ > φ(1) + λ₄`) overlap whenever
   `φ(0) + λ₁ < φ(1) + λ₂` and `φ(0) + λ₃ > φ(1) + λ₄` (for instance `λ₁ = -2, λ₂ = 0,
   λ₃ = 2, λ₄ = 0` and `φ = (0, 1)`, formalized in `exampleAlpha_fourth_fifth_overlap`), while
   the case `φ(0) + λ₁ < φ(1) + λ₂` and `φ(0) + λ₃ < φ(1) + λ₄` is omitted from the explicit
   branches (formalized in `exampleAlpha_zero_lags_lt`).
2. **Failure of monotonicity for nonzero lag shifts (Equation (1))**: even after correcting the
   fourth branch inequality from `≥` to `≤`, `exampleFunctional` need not be monotone whenever at
   least one lag shift is nonzero (`λ₁ - λ₂ ≠ 0` or `λ₃ - λ₄ ≠ 0`, including cases where
   `λ₁ - λ₂ = λ₃ - λ₄ ≠ 0`). For `α₁ = 0, α₂ = 1/2, α₃ = 1/2, α₄ = 0`, `λ₁ = -1`,
   `λ₂ = λ₃ = λ₄ = 0`, and `f = id`, we have `φ₁ = (19/10, 1) ≤ (2, 1) = φ₂` yet
   `μ(φ₁) = 1 > 1/2 = μ(φ₂)` (`not_isNormedMonetaryRiskMeasure_exampleFunctional`). Setting
   `λ₁ = λ₂ = λ₃ = λ₄ = 0` and correcting the fourth branch condition produces a valid normed
   monetary risk measure (`isNormedMonetaryRiskMeasure_repairedExampleFunctional`).
-/

@[expose] public section

namespace Papers.arxiv_1906_11205

private def boolMap (x₀ x₁ : ℝ) : C(Bool, ℝ) where
  toFun b := cond b x₁ x₀
  continuous_toFun := continuous_of_discreteTopology

@[simp]
private lemma boolMap_false (x₀ x₁ : ℝ) : boolMap x₀ x₁ false = x₀ :=
  rfl

@[simp]
private lemma boolMap_true (x₀ x₁ : ℝ) : boolMap x₀ x₁ true = x₁ :=
  rfl

/-! ### Literal two-point example and counterexamples -/

section LiteralExample

/-- Coefficient `α(φ)` from the literal two-point example on `{0, 1}` (modeled as `Bool`, with
`false` for `0` and `true` for `1`). -/
noncomputable def exampleAlpha (α₁ α₂ α₃ α₄ : ℝ) (l₁ l₂ l₃ l₄ : EReal) (φ : C(Bool, ℝ)) : ℝ :=
  if α₃ = 0 ∧ α₄ = 0 then min α₁ α₂
  else if (φ false : EReal) + l₁ ≥ (φ true : EReal) + l₂ ∧
      (φ false : EReal) + l₃ ≤ (φ true : EReal) + l₄ then min (α₁ + α₃ + α₄) α₂
  else if (φ false : EReal) + l₁ ≥ (φ true : EReal) + l₂ ∧
      (φ false : EReal) + l₃ > (φ true : EReal) + l₄ then min (α₁ + α₃) (α₂ + α₄)
  else if (φ false : EReal) + l₁ < (φ true : EReal) + l₂ ∧
      (φ false : EReal) + l₃ ≥ (φ true : EReal) + l₄ then min (α₁ + α₄) (α₂ + α₃)
  else min α₁ (α₂ + α₃ + α₄)

/-- Definitional equality for `exampleAlpha`. -/
lemma exampleAlpha_def (α₁ α₂ α₃ α₄ : ℝ) (l₁ l₂ l₃ l₄ : EReal) (φ : C(Bool, ℝ)) :
    exampleAlpha α₁ α₂ α₃ α₄ l₁ l₂ l₃ l₄ φ =
      if α₃ = 0 ∧ α₄ = 0 then min α₁ α₂
      else if (φ false : EReal) + l₁ ≥ (φ true : EReal) + l₂ ∧
          (φ false : EReal) + l₃ ≤ (φ true : EReal) + l₄ then min (α₁ + α₃ + α₄) α₂
      else if (φ false : EReal) + l₁ ≥ (φ true : EReal) + l₂ ∧
          (φ false : EReal) + l₃ > (φ true : EReal) + l₄ then min (α₁ + α₃) (α₂ + α₄)
      else if (φ false : EReal) + l₁ < (φ true : EReal) + l₂ ∧
          (φ false : EReal) + l₃ ≥ (φ true : EReal) + l₄ then min (α₁ + α₄) (α₂ + α₃)
      else min α₁ (α₂ + α₃ + α₄) :=
  rfl

/-- Functional `μ(φ)` from the literal two-point example on `{0, 1}` (modeled as `Bool`, with
`false` for `0` and `true` for `1`). -/
noncomputable def exampleFunctional (α₁ α₂ α₃ α₄ : ℝ) (l₁ l₂ l₃ l₄ : EReal) (f : ℝ → ℝ)
    (φ : C(Bool, ℝ)) : ℝ :=
  α₁ * φ false + α₂ * φ true +
    α₃ * (((φ false : EReal) + l₁) ⊔ ((φ true : EReal) + l₂)).toReal +
    α₄ * (((φ false : EReal) + l₃) ⊓ ((φ true : EReal) + l₄)).toReal +
    exampleAlpha α₁ α₂ α₃ α₄ l₁ l₂ l₃ l₄ φ * f (φ true - φ false)

/-- Definitional equality for `exampleFunctional`. -/
lemma exampleFunctional_def (α₁ α₂ α₃ α₄ : ℝ) (l₁ l₂ l₃ l₄ : EReal) (f : ℝ → ℝ)
    (φ : C(Bool, ℝ)) :
    exampleFunctional α₁ α₂ α₃ α₄ l₁ l₂ l₃ l₄ f φ =
      α₁ * φ false + α₂ * φ true +
        α₃ * (((φ false : EReal) + l₁) ⊔ ((φ true : EReal) + l₂)).toReal +
        α₄ * (((φ false : EReal) + l₃) ⊓ ((φ true : EReal) + l₄)).toReal +
        exampleAlpha α₁ α₂ α₃ α₄ l₁ l₂ l₃ l₄ φ * f (φ true - φ false) :=
  rfl

/-- In the literal piecewise definition of `exampleAlpha`, the fourth branch condition (`<` and
`≥`) and the fifth branch condition (`<` and `>`) hold simultaneously for admissible parameters
`l₁ = -2, l₂ = 0, l₃ = 2, l₄ = 0` at `φ = (0, 1)`. -/
theorem exampleAlpha_fourth_fifth_overlap :
    ∃ (l₁ l₂ l₃ l₄ : EReal) (φ : C(Bool, ℝ)),
      l₁ ≤ 0 ∧ l₂ ≤ 0 ∧ l₁ ⊔ l₂ = 0 ∧ 0 ≤ l₃ ∧ 0 ≤ l₄ ∧ l₃ ⊓ l₄ = 0 ∧
      ((φ false : EReal) + l₁ < (φ true : EReal) + l₂ ∧
        (φ false : EReal) + l₃ ≥ (φ true : EReal) + l₄) ∧
      ((φ false : EReal) + l₁ < (φ true : EReal) + l₂ ∧
        (φ false : EReal) + l₃ > (φ true : EReal) + l₄) := by
  refine ⟨((-2 : ℝ) : EReal), 0, ((2 : ℝ) : EReal), 0, boolMap 0 1, ?_⟩
  have hl1 : ((-2 : ℝ) : EReal) ≤ 0 := EReal.coe_le_coe_iff.mpr (by norm_num)
  have hsup : ((-2 : ℝ) : EReal) ⊔ 0 = 0 := sup_eq_right.mpr hl1
  have hl3 : (0 : EReal) ≤ ((2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by norm_num)
  have hinf : ((2 : ℝ) : EReal) ⊓ 0 = 0 := inf_eq_right.mpr hl3
  have hlt1 : ((boolMap 0 1 false : EReal) + ((-2 : ℝ) : EReal)) <
      (boolMap 0 1 true : EReal) + 0 := by
    simp only [boolMap_false, boolMap_true, add_zero]
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    norm_num
  have hgt2 : ((boolMap 0 1 true : EReal) + 0) <
      (boolMap 0 1 false : EReal) + ((2 : ℝ) : EReal) := by
    simp only [boolMap_false, boolMap_true, add_zero]
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    norm_num
  exact ⟨hl1, le_rfl, hsup, hl3, le_rfl, hinf, ⟨hlt1, hgt2.le⟩, ⟨hlt1, hgt2⟩⟩

/-- When `l₁ = l₂ = l₃ = l₄ = 0` and `φ false < φ true` with `¬ (α₃ = 0 ∧ α₄ = 0)`, the literal
piecewise definition `exampleAlpha` misses the intended `min (α₁ + α₄) (α₂ + α₃)` branch and
falls through to `min α₁ (α₂ + α₃ + α₄)`. -/
theorem exampleAlpha_zero_lags_lt {α₁ α₂ α₃ α₄ : ℝ} (hα : ¬ (α₃ = 0 ∧ α₄ = 0))
    {φ : C(Bool, ℝ)} (hφ : φ false < φ true) :
    exampleAlpha α₁ α₂ α₃ α₄ 0 0 0 0 φ = min α₁ (α₂ + α₃ + α₄) := by
  have hle : ¬ (φ true ≤ φ false) := not_le.mpr hφ
  simp [exampleAlpha_def, hα, hle, hφ]

/-- The literal functional `exampleFunctional` is not always a normed monetary risk measure under
the stated parameter hypotheses: taking `α₁ = 0, α₂ = 1/2, α₃ = 1/2, α₄ = 0`, `l₁ = -1`,
`l₂ = l₃ = l₄ = 0`, and `f = id`, we have `(19/10, 1) ≤ (2, 1)` while the functional evaluates to
`1 > 1/2`, violating monotonicity. -/
theorem not_isNormedMonetaryRiskMeasure_exampleFunctional :
    ¬ ∀ (α₁ α₂ α₃ α₄ : ℝ), 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → 0 ≤ α₄ →
      α₁ + α₂ + α₃ + α₄ = 1 →
      ∀ (l₁ l₂ l₃ l₄ : EReal), l₁ ≤ 0 → l₂ ≤ 0 → l₁ ⊔ l₂ = 0 →
      0 ≤ l₃ → 0 ≤ l₄ → l₃ ⊓ l₄ = 0 →
      ∀ f : ℝ → ℝ, Continuous f → Monotone f → f 0 = 0 →
      (∀ t ≤ 0, t ≤ f t ∧ f t ≤ 0) → ConcaveOn ℝ (Set.Iic 0) f →
      (∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ t) → ConvexOn ℝ (Set.Ici 0) f →
      IsNormedMonetaryRiskMeasure Bool (exampleFunctional α₁ α₂ α₃ α₄ l₁ l₂ l₃ l₄ f) := by
  intro hall
  have hl1 : ((-1 : ℝ) : EReal) ≤ 0 := EReal.coe_le_coe_iff.mpr (by norm_num)
  have hsup : ((-1 : ℝ) : EReal) ⊔ 0 = 0 := sup_eq_right.mpr hl1
  have hnorm := hall 0 (1 / 2) (1 / 2) 0 le_rfl (by norm_num) (by norm_num) le_rfl
    (by norm_num) ((-1 : ℝ) : EReal) 0 0 0 hl1 le_rfl hsup le_rfl le_rfl (inf_idem 0)
    id continuous_id monotone_id rfl (fun t ht ↦ ⟨le_rfl, ht⟩) (concaveOn_id (convex_Iic 0))
    (fun t ht ↦ ⟨ht, le_rfl⟩) (convexOn_id (convex_Ici 0))
  have hmono : Monotone
      (exampleFunctional 0 (1 / 2) (1 / 2) 0 ((-1 : ℝ) : EReal) 0 0 0 id) :=
    (isMonetaryRiskMeasure_iff.mp (isNormedMonetaryRiskMeasure_iff.mp hnorm).1).1
  set φ₁ : C(Bool, ℝ) := boolMap (19 / 10) 1
  set φ₂ : C(Bool, ℝ) := boolMap 2 1
  have hφ : φ₁ ≤ φ₂ := by
    intro b
    cases b <;> simp [φ₁, φ₂]
    norm_num
  have hle := hmono hφ
  have h1_lt : (φ₁ false : EReal) + ((-1 : ℝ) : EReal) < (φ₁ true : EReal) + 0 := by
    simp only [φ₁, boolMap_false, boolMap_true, add_zero]
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    norm_num
  have h1_ge : (φ₁ true : EReal) + 0 ≤ (φ₁ false : EReal) + 0 := by
    simp only [φ₁, boolMap_false, boolMap_true, add_zero, EReal.coe_le_coe_iff]
    norm_num
  have ha1 : exampleAlpha 0 (1 / 2) (1 / 2) 0 ((-1 : ℝ) : EReal) 0 0 0 φ₁ = 0 := by
    rw [exampleAlpha_def]
    split_ifs with h1 h2 h3 h4
    · norm_num at h1
    · exact False.elim (h1_lt.not_ge h2.1)
    · exact False.elim (h1_lt.not_ge h3.1)
    · norm_num
    · exact False.elim (h4 ⟨h1_lt, h1_ge⟩)
  have hv1 : exampleFunctional 0 (1 / 2) (1 / 2) 0 ((-1 : ℝ) : EReal) 0 0 0 id φ₁ = 1 := by
    have hsup1 : (((φ₁ false : EReal) + ((-1 : ℝ) : EReal)) ⊔ ((φ₁ true : EReal) + 0)).toReal =
        1 := by
      rw [sup_eq_right.mpr h1_lt.le]
      simp [φ₁]
    rw [exampleFunctional_def, ha1, hsup1]
    simp only [φ₁, boolMap_true]
    norm_num
  have h2_ge : (φ₂ true : EReal) + 0 ≤ (φ₂ false : EReal) + ((-1 : ℝ) : EReal) := by
    simp only [φ₂, boolMap_false, boolMap_true, add_zero]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num
  have h2_gt : (φ₂ true : EReal) + 0 < (φ₂ false : EReal) + 0 := by
    simp only [φ₂, boolMap_false, boolMap_true, add_zero, EReal.coe_lt_coe_iff]
    norm_num
  have ha2 : exampleAlpha 0 (1 / 2) (1 / 2) 0 ((-1 : ℝ) : EReal) 0 0 0 φ₂ = 1 / 2 := by
    rw [exampleAlpha_def]
    split_ifs with h1 h2 h3 h4
    · norm_num at h1
    · exact False.elim (h2_gt.not_ge h2.2)
    · norm_num
    · exact False.elim (h3 ⟨h2_ge, h2_gt⟩)
    · exact False.elim (h3 ⟨h2_ge, h2_gt⟩)
  have hv2 :
      exampleFunctional 0 (1 / 2) (1 / 2) 0 ((-1 : ℝ) : EReal) 0 0 0 id φ₂ = 1 / 2 := by
    have hsup2 : (((φ₂ false : EReal) + ((-1 : ℝ) : EReal)) ⊔ ((φ₂ true : EReal) + 0)).toReal =
        1 := by
      rw [sup_eq_left.mpr h2_ge]
      simp only [φ₂, boolMap_false]
      rw [← EReal.coe_add, EReal.toReal_coe]
      norm_num
    rw [exampleFunctional_def, ha2, hsup2]
    simp only [φ₂, boolMap_false, boolMap_true, id_eq]
    norm_num
  rw [hv1, hv2] at hle
  norm_num at hle

end LiteralExample

/-! ### Repaired two-point family and uncountability of `O(Bool)` -/

section RepairedExample

/-- Repaired two-point functional `μ(φ)` on `Bool` (`false` for `0`, `true` for `1`), with all
four lag shifts equal to `0` and the corrected branch inequality at the diagonal. -/
noncomputable def repairedExampleFunctional (α₁ α₂ α₃ α₄ : ℝ) (f : ℝ → ℝ) (φ : C(Bool, ℝ)) :
    ℝ :=
  α₁ * φ false + α₂ * φ true + α₃ * max (φ false) (φ true) + α₄ * min (φ false) (φ true) +
    (if φ false ≥ φ true then min (α₁ + α₃) (α₂ + α₄) else min (α₁ + α₄) (α₂ + α₃)) *
      f (φ true - φ false)

/-- Definitional equality for `repairedExampleFunctional`. -/
lemma repairedExampleFunctional_def (α₁ α₂ α₃ α₄ : ℝ) (f : ℝ → ℝ) (φ : C(Bool, ℝ)) :
    repairedExampleFunctional α₁ α₂ α₃ α₄ f φ =
      α₁ * φ false + α₂ * φ true + α₃ * max (φ false) (φ true) + α₄ * min (φ false) (φ true) +
        (if φ false ≥ φ true then min (α₁ + α₃) (α₂ + α₄) else min (α₁ + α₄) (α₂ + α₃)) *
          f (φ true - φ false) :=
  rfl

private lemma repairedExampleFunctional_eq_of_ge {α₁ α₂ α₃ α₄ : ℝ} {f : ℝ → ℝ}
    {φ : C(Bool, ℝ)} (hφ : φ true ≤ φ false) :
    repairedExampleFunctional α₁ α₂ α₃ α₄ f φ =
      (α₁ + α₃) * φ false + (α₂ + α₄) * φ true +
        min (α₁ + α₃) (α₂ + α₄) * f (φ true - φ false) := by
  simp only [repairedExampleFunctional_def, hφ, ↓reduceIte, max_eq_left hφ, min_eq_right hφ]
  ring

private lemma repairedExampleFunctional_eq_of_le {α₁ α₂ α₃ α₄ : ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) {φ : C(Bool, ℝ)} (hφ : φ false ≤ φ true) :
    repairedExampleFunctional α₁ α₂ α₃ α₄ f φ =
      (α₁ + α₄) * φ false + (α₂ + α₃) * φ true +
        min (α₁ + α₄) (α₂ + α₃) * f (φ true - φ false) := by
  rcases eq_or_lt_of_le hφ with heq | hlt
  · simp only [repairedExampleFunctional_def, heq, le_rfl, ↓reduceIte, max_self, min_self,
      sub_self, hf0, mul_zero, add_zero]
    ring
  · have hnot : ¬ (φ false ≥ φ true) := not_le.mpr hlt
    simp only [repairedExampleFunctional_def, hnot, ↓reduceIte, max_eq_right hφ, min_eq_left hφ]
    ring

private lemma sub_le_sub_of_convexOn_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ t) (hf_convex : ConvexOn ℝ (Set.Ici 0) f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    f b - f a ≤ b - a := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  · by_contra! hgt
    set d : ℝ := (f b - f a) - (b - a)
    have hd : 0 < d := sub_pos.mpr hgt
    set M : ℝ := max (b + 1) ((|b * (f b - f a)| + 1) / d + 1)
    have hbM : b < M := lt_of_lt_of_le (lt_add_one b) (le_max_left _ _)
    have hM0 : 0 ≤ M := ha.trans (hab.le.trans hbM.le)
    have hslope := hf_convex.slope_mono_adjacent ha hM0 hab hbM
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hMb_pos : 0 < M - b := sub_pos.mpr hbM
    have hcross : (f b - f a) * (M - b) ≤ (f M - f b) * (b - a) := by
      rw [div_le_div_iff₀ hba_pos hMb_pos] at hslope
      exact hslope
    have hfM : f M ≤ M := (hf_nonneg M hM0).2
    have hfb : 0 ≤ f b := (hf_nonneg b (ha.trans hab.le)).1
    have hbound : f M - f b ≤ M := by linarith
    have hmul : (f b - f a) * (M - b) ≤ M * (b - a) :=
      hcross.trans (mul_le_mul_of_nonneg_right hbound hba_pos.le)
    have hMd : M * d ≤ b * (f b - f a) := by
      dsimp [d]
      linarith
    have hM_ge : (|b * (f b - f a)| + 1) / d + 1 ≤ M := le_max_right _ _
    have hMd_gt : |b * (f b - f a)| + 1 < M * d := by
      rw [← div_lt_iff₀ hd]
      linarith
    have habs : b * (f b - f a) ≤ |b * (f b - f a)| := le_abs_self _
    linarith

private lemma sub_le_sub_of_concaveOn_nonpos {f : ℝ → ℝ}
    (hf_nonpos : ∀ t ≤ 0, t ≤ f t ∧ f t ≤ 0) (hf_concave : ConcaveOn ℝ (Set.Iic 0) f)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    f b - f a ≤ b - a := by
  let g : ℝ → ℝ := fun t ↦ -f (-t)
  have hg_nonneg : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ t := by
    intro t ht
    have hnt := hf_nonpos (-t) (neg_nonpos.mpr ht)
    exact ⟨neg_nonneg.mpr hnt.2, neg_le.mp hnt.1⟩
  have hg_convex : ConvexOn ℝ (Set.Ici 0) g := by
    refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hnx : -x ∈ Set.Iic (0 : ℝ) := neg_nonpos.mpr hx
    have hny : -y ∈ Set.Iic (0 : ℝ) := neg_nonpos.mpr hy
    have hconv := hf_concave.2 hnx hny hu hv huv
    simp only [g, smul_eq_mul] at hconv ⊢
    have harg : u * -x + v * -y = -(u * x + v * y) := by ring
    rw [harg] at hconv
    linarith
  have hres := sub_le_sub_of_convexOn_nonneg hg_nonneg hg_convex
    (neg_nonneg.mpr hb) (neg_le_neg hab)
  simp only [g, neg_neg] at hres
  linarith

private lemma repairedExampleFunctional_mono_of_ge {α₁ α₂ α₃ α₄ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα₄ : 0 ≤ α₄)
    {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hf_nonpos : ∀ t ≤ 0, t ≤ f t ∧ f t ≤ 0) (hf_concave : ConcaveOn ℝ (Set.Iic 0) f)
    {φ ψ : C(Bool, ℝ)} (hφψ : φ ≤ ψ) (hφ : φ true ≤ φ false) (hψ : ψ true ≤ ψ false) :
    repairedExampleFunctional α₁ α₂ α₃ α₄ f φ ≤
      repairedExampleFunctional α₁ α₂ α₃ α₄ f ψ := by
  rw [repairedExampleFunctional_eq_of_ge hφ, repairedExampleFunctional_eq_of_ge hψ]
  set A : ℝ := min (α₁ + α₃) (α₂ + α₄)
  have hA0 : 0 ≤ A := le_min (add_nonneg hα₁ hα₃) (add_nonneg hα₂ hα₄)
  have hA1 : A ≤ α₁ + α₃ := min_le_left _ _
  have hx : φ false ≤ ψ false := hφψ false
  have hy : φ true ≤ ψ true := hφψ true
  rcases le_total (φ true - φ false) (ψ true - ψ false) with hdiff | hdiff
  · have hfx : (α₁ + α₃) * φ false ≤ (α₁ + α₃) * ψ false :=
      mul_le_mul_of_nonneg_left hx (add_nonneg hα₁ hα₃)
    have hfy : (α₂ + α₄) * φ true ≤ (α₂ + α₄) * ψ true :=
      mul_le_mul_of_nonneg_left hy (add_nonneg hα₂ hα₄)
    have hff : A * f (φ true - φ false) ≤ A * f (ψ true - ψ false) :=
      mul_le_mul_of_nonneg_left (hf_mono hdiff) hA0
    linarith
  · have hsub := sub_le_sub_of_concaveOn_nonpos hf_nonpos hf_concave hdiff (sub_nonpos.mpr hφ)
    have hmul : A * (f (φ true - φ false) - f (ψ true - ψ false)) ≤
        A * ((φ true - φ false) - (ψ true - ψ false)) :=
      mul_le_mul_of_nonneg_left hsub hA0
    have hterm1 : 0 ≤ (α₁ + α₃ - A) * (ψ false - φ false) :=
      mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hx)
    have hterm2 : 0 ≤ (α₂ + α₄ + A) * (ψ true - φ true) :=
      mul_nonneg (add_nonneg (add_nonneg hα₂ hα₄) hA0) (sub_nonneg.mpr hy)
    ring_nf at hmul hterm1 hterm2 ⊢
    linarith

private lemma repairedExampleFunctional_mono_of_le {α₁ α₂ α₃ α₄ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα₄ : 0 ≤ α₄)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ t) (hf_convex : ConvexOn ℝ (Set.Ici 0) f)
    {φ ψ : C(Bool, ℝ)} (hφψ : φ ≤ ψ) (hφ : φ false ≤ φ true) (hψ : ψ false ≤ ψ true) :
    repairedExampleFunctional α₁ α₂ α₃ α₄ f φ ≤
      repairedExampleFunctional α₁ α₂ α₃ α₄ f ψ := by
  rw [repairedExampleFunctional_eq_of_le hf0 hφ, repairedExampleFunctional_eq_of_le hf0 hψ]
  set B : ℝ := min (α₁ + α₄) (α₂ + α₃)
  have hB0 : 0 ≤ B := le_min (add_nonneg hα₁ hα₄) (add_nonneg hα₂ hα₃)
  have hB1 : B ≤ α₁ + α₄ := min_le_left _ _
  have hx : φ false ≤ ψ false := hφψ false
  have hy : φ true ≤ ψ true := hφψ true
  rcases le_total (φ true - φ false) (ψ true - ψ false) with hdiff | hdiff
  · have hfx : (α₁ + α₄) * φ false ≤ (α₁ + α₄) * ψ false :=
      mul_le_mul_of_nonneg_left hx (add_nonneg hα₁ hα₄)
    have hfy : (α₂ + α₃) * φ true ≤ (α₂ + α₃) * ψ true :=
      mul_le_mul_of_nonneg_left hy (add_nonneg hα₂ hα₃)
    have hff : B * f (φ true - φ false) ≤ B * f (ψ true - ψ false) :=
      mul_le_mul_of_nonneg_left (hf_mono hdiff) hB0
    linarith
  · have hsub := sub_le_sub_of_convexOn_nonneg hf_nonneg hf_convex (sub_nonneg.mpr hψ) hdiff
    have hmul : B * (f (φ true - φ false) - f (ψ true - ψ false)) ≤
        B * ((φ true - φ false) - (ψ true - ψ false)) :=
      mul_le_mul_of_nonneg_left hsub hB0
    have hterm1 : 0 ≤ (α₁ + α₄ - B) * (ψ false - φ false) :=
      mul_nonneg (sub_nonneg.mpr hB1) (sub_nonneg.mpr hx)
    have hterm2 : 0 ≤ (α₂ + α₃ + B) * (ψ true - φ true) :=
      mul_nonneg (add_nonneg (add_nonneg hα₂ hα₃) hB0) (sub_nonneg.mpr hy)
    ring_nf at hmul hterm1 hterm2 ⊢
    linarith

/-- Under the stated parameter hypotheses, `repairedExampleFunctional` is a normed monetary risk
measure on `Bool`. -/
theorem isNormedMonetaryRiskMeasure_repairedExampleFunctional
    {α₁ α₂ α₃ α₄ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα₄ : 0 ≤ α₄)
    (hsum : α₁ + α₂ + α₃ + α₄ = 1) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf0 : f 0 = 0)
    (hf_nonpos : ∀ t ≤ 0, t ≤ f t ∧ f t ≤ 0) (hf_concave : ConcaveOn ℝ (Set.Iic 0) f)
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ t) (hf_convex : ConvexOn ℝ (Set.Ici 0) f) :
    IsNormedMonetaryRiskMeasure Bool (repairedExampleFunctional α₁ α₂ α₃ α₄ f) := by
  rw [isNormedMonetaryRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun φ ψ hφψ ↦ ?_, fun φ c ↦ ?_⟩, ?_⟩
  · rcases le_total (φ true) (φ false) with hφ | hφ <;>
      rcases le_total (ψ true) (ψ false) with hψ | hψ
    · exact repairedExampleFunctional_mono_of_ge hα₁ hα₂ hα₃ hα₄ hf_mono hf_nonpos hf_concave
        hφψ hφ hψ
    · set χ : C(Bool, ℝ) := boolMap (ψ false) (ψ false)
      have hφχ : φ ≤ χ := by
        intro b
        cases b
        · exact hφψ false
        · exact hφ.trans (hφψ false)
      have hχψ : χ ≤ ψ := by
        intro b
        cases b
        · exact le_rfl
        · exact hψ
      exact (repairedExampleFunctional_mono_of_ge hα₁ hα₂ hα₃ hα₄ hf_mono hf_nonpos hf_concave
        hφχ hφ le_rfl).trans
        (repairedExampleFunctional_mono_of_le hα₁ hα₂ hα₃ hα₄ hf_mono hf0 hf_nonneg hf_convex
          hχψ le_rfl hψ)
    · set χ : C(Bool, ℝ) := boolMap (φ true) (φ true)
      have hφχ : φ ≤ χ := by
        intro b
        cases b
        · exact hφ
        · exact le_rfl
      have hχψ : χ ≤ ψ := by
        intro b
        cases b
        · exact (hφψ true).trans hψ
        · exact hφψ true
      exact (repairedExampleFunctional_mono_of_le hα₁ hα₂ hα₃ hα₄ hf_mono hf0 hf_nonneg hf_convex
        hφχ hφ le_rfl).trans
        (repairedExampleFunctional_mono_of_ge hα₁ hα₂ hα₃ hα₄ hf_mono hf_nonpos hf_concave
          hχψ le_rfl hψ)
    · exact repairedExampleFunctional_mono_of_le hα₁ hα₂ hα₃ hα₄ hf_mono hf0 hf_nonneg hf_convex
        hφψ hφ hψ
  · simp only [repairedExampleFunctional_def, ContinuousMap.add_apply, ContinuousMap.const_apply,
      max_add_add_right, min_add_add_right, add_le_add_iff_right, add_sub_add_right_eq_sub]
    linear_combination c * hsum
  · simp only [repairedExampleFunctional_def, ContinuousMap.one_apply, max_self, min_self,
      sub_self, hf0, mul_zero, add_zero]
    linear_combination hsum

/-- Bundled normed monetary risk measure on `Bool` given by `repairedExampleFunctional`. -/
noncomputable def repairedExampleMeasure (α₁ α₂ α₃ α₄ : ℝ)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα₄ : 0 ≤ α₄)
    (hsum : α₁ + α₂ + α₃ + α₄ = 1) (f : ℝ → ℝ)
    (hf_mono : Monotone f) (hf0 : f 0 = 0)
    (hf_nonpos : ∀ t ≤ 0, t ≤ f t ∧ f t ≤ 0) (hf_concave : ConcaveOn ℝ (Set.Iic 0) f)
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ t) (hf_convex : ConvexOn ℝ (Set.Ici 0) f) :
    NormedMonetaryRiskMeasure Bool :=
  have hnorm := isNormedMonetaryRiskMeasure_repairedExampleFunctional
    hα₁ hα₂ hα₃ hα₄ hsum hf_mono hf0 hf_nonpos hf_concave hf_nonneg hf_convex
  { toFun := repairedExampleFunctional α₁ α₂ α₃ α₄ f
    monotone' := (isMonetaryRiskMeasure_iff.mp (isNormedMonetaryRiskMeasure_iff.mp hnorm).1).1
    map_add_const' := (isMonetaryRiskMeasure_iff.mp (isNormedMonetaryRiskMeasure_iff.mp hnorm).1).2
    map_one' := (isNormedMonetaryRiskMeasure_iff.mp hnorm).2 }

/-- Pointwise evaluation of `repairedExampleMeasure` at `φ : C(Bool, ℝ)`. -/
@[simp, grind =]
lemma repairedExampleMeasure_apply (α₁ α₂ α₃ α₄ : ℝ)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα₄ : 0 ≤ α₄)
    (hsum : α₁ + α₂ + α₃ + α₄ = 1) (f : ℝ → ℝ)
    (hf_mono : Monotone f) (hf0 : f 0 = 0)
    (hf_nonpos : ∀ t ≤ 0, t ≤ f t ∧ f t ≤ 0) (hf_concave : ConcaveOn ℝ (Set.Iic 0) f)
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ t) (hf_convex : ConvexOn ℝ (Set.Ici 0) f)
    (φ : C(Bool, ℝ)) :
    repairedExampleMeasure α₁ α₂ α₃ α₄ hα₁ hα₂ hα₃ hα₄ hsum f
      hf_mono hf0 hf_nonpos hf_concave hf_nonneg hf_convex φ =
      repairedExampleFunctional α₁ α₂ α₃ α₄ f φ :=
  rfl

/-- The space `NormedMonetaryRiskMeasure Bool` (`O(Bool)`) is uncountable, as shown by embedding
`unitInterval` via `t ↦ repairedExampleMeasure (1/2) (1/2) 0 0 (fun s ↦ (t : ℝ) * s)`. -/
theorem not_countable_normedMonetaryRiskMeasure_bool :
    ¬ Countable (NormedMonetaryRiskMeasure Bool) := by
  let embed : unitInterval → NormedMonetaryRiskMeasure Bool := fun t ↦
    repairedExampleMeasure (1 / 2) (1 / 2) 0 0 (by norm_num) (by norm_num) le_rfl le_rfl
      (by norm_num) (fun s ↦ (t : ℝ) * s)
      (monotone_id.const_mul (unitInterval.nonneg t))
      (mul_zero (t : ℝ))
      (fun s hs ↦
        ⟨by nlinarith [unitInterval.le_one t],
          mul_nonpos_of_nonneg_of_nonpos (unitInterval.nonneg t) hs⟩)
      ((concaveOn_id (convex_Iic 0)).smul (unitInterval.nonneg t))
      (fun s hs ↦
        ⟨mul_nonneg (unitInterval.nonneg t) hs, by nlinarith [unitInterval.le_one t]⟩)
      ((convexOn_id (convex_Ici 0)).smul (unitInterval.nonneg t))
  have hinj : Function.Injective embed := by
    intro t₁ t₂ ht
    have hev : (embed t₁ : C(Bool, ℝ) → ℝ) (boolMap 0 1) =
        (embed t₂ : C(Bool, ℝ) → ℝ) (boolMap 0 1) :=
      DFunLike.congr_fun ht (boolMap 0 1)
    change repairedExampleFunctional (1 / 2) (1 / 2) 0 0 (fun s ↦ (t₁ : ℝ) * s) (boolMap 0 1) =
      repairedExampleFunctional (1 / 2) (1 / 2) 0 0 (fun s ↦ (t₂ : ℝ) * s) (boolMap 0 1) at hev
    simp only [repairedExampleFunctional_def, boolMap_false, boolMap_true] at hev
    have hnot : ¬ ((0 : ℝ) ≥ 1) := not_le.mpr zero_lt_one
    simp only [hnot, ↓reduceIte] at hev
    norm_num at hev
    exact Subtype.ext hev
  intro hcount
  have hc : (unitInterval : Set ℝ).Countable := Set.countable_coe_iff.mp hinj.countable
  rw [unitInterval, Cardinal.Real.Icc_countable_iff] at hc
  linarith

end RepairedExample

end Papers.arxiv_1906_11205
