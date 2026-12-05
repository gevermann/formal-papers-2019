module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus E. Contreras-Ocaña, Yize Chen, Uzma
   Siddiqi, Baosen Zhang, "Non-Wire Alternatives: an Additional Value Stream for Distributed
   Energy Resources", arXiv:1906.01867v1, https://arxiv.org/abs/1906.01867. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Basic
public import Papers.arxiv_1906_01867.Planning

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epigraph Reformulation, Subproblem Convexity, and Sequential Algorithm

This module formalizes the mathematical core of the capacity-expansion reformulation and
sequential solution technique for deterministic NWA planning (`arXiv:1906.01867`):

1. **Epigraph reformulation of present capacity-expansion cost (Lemma 1)**: discrete (`δ : ℕ`) and
   continuous real (`δ : ℝ`) optimization formulations `IsCapExOptFeasible` and
   `IsCapExRealOptFeasible`, proving that `capExYear lbar lp` minimizes the discounted expansion
   cost `I / (1 + ρ) ^ δ`, attains `presentCapEx I ρ lbar lp`, and is the unique minimizer when
   `0 < I` and `0 < ρ`.
2. **Planning problem equivalence and non-convexity (Theorem 1)**: `epigraphObjSet`,
   `epigraphRealObjSet`, `epigraphFeasibleSet`, optimality predicates `IsOrigOptimal`,
   `IsEpigraphOptimal`, and `IsEpigraphRealOptimal`, exact equality of optimal values and
   minimizers between the original formulation and both epigraph formulations, plus a 2-year,
   1-interval `fourTech` witness `exists_not_convex_epigraphFeasibleSet` showing non-convexity of
   `epigraphFeasibleSet`.
3. **Convexity of fixed-year subproblems `P(j)` and Algorithm 1**:
   `convexOn_epigraphObj_fixedCapEx`, downward closure of feasible years
   `fixedCapEx_feasible_prefix`, exact decomposition
   `sInf_epigraphObjSet_eq_sInf_fixedCapExProblemValue`, the prefix-scanning algorithm
   `seqScanMinValue` (unconditionally exact on feasible bounded-below problems), the discrete
   unimodality predicate `IsDiscreteUnimodalOn` bridged from `Optimization.IsUnimodalMinOn`,
   exactness of Algorithm 1's early-stopping rule `alg1EarlyStopValue_eq_sInf` under
   `IsDiscreteUnimodalOn`, and a 2-year `fourTech` counterexample
   `exists_alg1EarlyStopValue_ne_sInf` showing early stopping can fail without unimodality.

## Main declarations

- `IsCapExOptFeasible`, `le_capExYear_of_isCapExOptFeasible`,
  `isLeast_capExPresentCost_eq_presentCapEx`, `sInf_capExPresentCost_eq_presentCapEx`,
  `eq_capExYear_of_isMinOn_capExPresentCost`.
- `IsCapExRealOptFeasible`, `le_capExYear_of_isCapExRealOptFeasible`,
  `isLeast_capExPresentCostReal_eq_presentCapEx`, `sInf_capExPresentCostReal_eq_presentCapEx`,
  `eq_capExYear_of_isMinOn_capExPresentCostReal`.
- `epigraphObjSet`, `epigraphRealObjSet`, `epigraphFeasibleSet`, `IsOrigOptimal`,
  `IsEpigraphOptimal`, `IsEpigraphRealOptimal`, `epigraphObj_ge_origObj_of_feasible`,
  `epigraphRealObj_ge_origObj_of_feasible`, `origObjSet_eq_epigraphObjSet_lowerBounds`,
  `sInf_origObjSet_eq_sInf_epigraphObjSet`, `sInf_origObjSet_eq_sInf_epigraphRealObjSet`,
  `isOrigOptimal_iff_exists_isEpigraphOptimal`, `isOrigOptimal_iff_exists_isEpigraphRealOptimal`,
  `exists_not_convex_epigraphFeasibleSet`.
- `convexOn_epigraphObj_fixedCapEx`, `fixedCapExFeasibleYears`, `fixedCapEx_feasible_prefix`,
  `sInf_epigraphObjSet_eq_sInf_fixedCapExProblemValue`, `seqScanMinValue`,
  `seqScanMinValue_eq_sInf`, `IsDiscreteUnimodalOn`,
  `isDiscreteUnimodalOn_natCast_of_isUnimodalMinOn`, `alg1EarlyStopValue`,
  `alg1EarlyStopValue_eq_sInf`, `exists_alg1EarlyStopValue_ne_sInf`.

## Source correspondence

- `Cap_Ex_Problem.tex`, Section II (Lemma 1, Eq. (3)) and `Appendices.tex`, Appendix A: Lemma 1
  and uniqueness.
- `NWAs_planning.tex`, Section IV.A (Theorem 1, Eq. (6)–(7)) and `Appendices.tex`, Appendix B:
  Theorem 1 equivalence and non-convexity of the epigraph feasible set.
- `Solution_technique.tex`, Section V.B (Algorithm 1) and `Appendices.tex`, Appendix D:
  fixed-year convex subproblems `P(j)` and Algorithm 1.

## Formalization Notes

Theorem 1's epigraph equivalence (`sInf_origObjSet_eq_sInf_epigraphObjSet`, etc.) explicitly
assumes `Monotone P.peakCost` in addition to convexity of `C^D`. In `Solution_technique.tex`
Section V.B, the paper states that convexity of the objective of Eq. (7) justifies terminating
Algorithm 1 as soon as `P(j) > P(j - 1)`. Because adding the peak-limit constraint
`lp (j - 1) ≤ lbar` discretely restricts the feasible set, `P(j)` need not be unimodal even when
all technologies satisfy `IsConvexNwaTech` and all cost terms are convex and strictly monotone
(`exists_alg1EarlyStopValue_ne_sInf`). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1906_01867

open scoped BigOperators
open PaperLib

/-! ### 1. Lemma 1: Optimization Reformulation of Present Capacity-Expansion Cost -/

section CapExOptReformulation

/-- Discrete feasibility predicate for the capacity-expansion optimization reformulation (`δ : ℕ`):
`δ ≤ A` and `lp a ≤ lbar` for every year `a.1 < δ`. -/
def IsCapExOptFeasible {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) : Prop :=
  δ ≤ A ∧ ∀ a : Fin A, a.1 < δ → lp a ≤ lbar

lemma isCapExOptFeasible_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsCapExOptFeasible lbar lp δ ↔ δ ≤ A ∧ ∀ a : Fin A, a.1 < δ → lp a ≤ lbar :=
  Iff.rfl

@[simp, grind =]
lemma isCapExOptFeasible_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsCapExOptFeasible lbar lp δ ↔ δ ≤ A ∧ ∀ a : Fin A, a.1 < δ → lp a ≤ lbar :=
  Iff.rfl

/-- The canonical expansion step `capExYear lbar lp` is feasible for `IsCapExOptFeasible`. -/
theorem isCapExOptFeasible_capExYear {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    IsCapExOptFeasible lbar lp (capExYear lbar lp) :=
  ⟨capExYear_le lbar lp, (isCapExRule_capExYear lbar lp).2.1⟩

/-- Every feasible discrete expansion step `δ` satisfies `δ ≤ capExYear lbar lp`. -/
theorem le_capExYear_of_isCapExOptFeasible {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ} {δ : ℕ}
    (h : IsCapExOptFeasible lbar lp δ) : δ ≤ capExYear lbar lp := by
  by_contra! hlt
  have hltA : capExYear lbar lp < A := lt_of_lt_of_le hlt h.1
  linarith [h.2 ⟨capExYear lbar lp, hltA⟩ hlt, (isCapExRule_capExYear lbar lp).2.2 hltA]

/-- When `0 ≤ I` and `0 ≤ ρ`, `capExYear lbar lp` minimizes `capExPresentCost I ρ` over the
discrete feasible set. -/
theorem isMinOn_capExPresentCost_capExYear {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ)
    (lbar : ℝ) (lp : Fin A → ℝ) :
    IsMinOn (capExPresentCost I ρ) {δ | IsCapExOptFeasible lbar lp δ} (capExYear lbar lp) :=
  fun _ hδ ↦ antitone_capExPresentCost hI hρ (le_capExYear_of_isCapExOptFeasible hδ)

/-- When `0 ≤ I` and `0 ≤ ρ`, `presentCapEx I ρ lbar lp` is the least achievable value of
`capExPresentCost I ρ` over discrete feasible expansion years. -/
theorem isLeast_capExPresentCost_eq_presentCapEx {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ)
    (lbar : ℝ) (lp : Fin A → ℝ) :
    IsLeast ((capExPresentCost I ρ) '' {δ | IsCapExOptFeasible lbar lp δ})
      (presentCapEx I ρ lbar lp) := by
  refine ⟨⟨capExYear lbar lp, isCapExOptFeasible_capExYear lbar lp, rfl⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  exact isMinOn_capExPresentCost_capExYear hI hρ lbar lp hδ

/-- Infimum characterization of `presentCapEx I ρ lbar lp` over discrete expansion years. -/
theorem sInf_capExPresentCost_eq_presentCapEx {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ)
    (lbar : ℝ) (lp : Fin A → ℝ) :
    sInf ((capExPresentCost I ρ) '' {δ | IsCapExOptFeasible lbar lp δ}) =
      presentCapEx I ρ lbar lp :=
  (isLeast_capExPresentCost_eq_presentCapEx hI hρ lbar lp).csInf_eq

/-- Uniqueness of the discrete optimal expansion year when `0 < I` and `0 < ρ`. -/
theorem eq_capExYear_of_isMinOn_capExPresentCost {A : ℕ} {I ρ : ℝ} (hI : 0 < I) (hρ : 0 < ρ)
    {lbar : ℝ} {lp : Fin A → ℝ} {δ : ℕ} (hfeas : IsCapExOptFeasible lbar lp δ)
    (hmin : IsMinOn (capExPresentCost I ρ) {d | IsCapExOptFeasible lbar lp d} δ) :
    δ = capExYear lbar lp := by
  refine le_antisymm (le_capExYear_of_isCapExOptFeasible hfeas) ?_
  by_contra! hlt
  have hltCost : capExPresentCost I ρ (capExYear lbar lp) < capExPresentCost I ρ δ :=
    strictAnti_capExPresentCost hI hρ hlt
  exact not_lt_of_ge (hmin (isCapExOptFeasible_capExYear lbar lp)) hltCost

/-- Continuous real-exponent feasibility predicate (`δ : ℝ`): `0 ≤ δ ≤ A` and `lp a ≤ lbar`
whenever `(a.1 : ℝ) < δ`. -/
def IsCapExRealOptFeasible {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ lbar

lemma isCapExRealOptFeasible_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℝ) :
    IsCapExRealOptFeasible lbar lp δ ↔
      0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ lbar :=
  Iff.rfl

@[simp, grind =]
lemma isCapExRealOptFeasible_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℝ) :
    IsCapExRealOptFeasible lbar lp δ ↔
      0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ lbar :=
  Iff.rfl

/-- On natural numbers, `IsCapExRealOptFeasible` coincides with `IsCapExOptFeasible`. -/
theorem isCapExRealOptFeasible_natCast_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsCapExRealOptFeasible lbar lp (δ : ℝ) ↔ IsCapExOptFeasible lbar lp δ := by
  simp [Nat.cast_lt, Nat.cast_le, Nat.cast_nonneg]

/-- The cast canonical expansion step `(capExYear lbar lp : ℝ)` satisfies
`IsCapExRealOptFeasible`. -/
theorem isCapExRealOptFeasible_capExYear {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    IsCapExRealOptFeasible lbar lp (capExYear lbar lp : ℝ) :=
  (isCapExRealOptFeasible_natCast_iff lbar lp (capExYear lbar lp)).mpr
    (isCapExOptFeasible_capExYear lbar lp)

/-- Every feasible real expansion time `δ : ℝ` satisfies `δ ≤ (capExYear lbar lp : ℝ)`. -/
theorem le_capExYear_of_isCapExRealOptFeasible {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ} {δ : ℝ}
    (h : IsCapExRealOptFeasible lbar lp δ) : δ ≤ (capExYear lbar lp : ℝ) := by
  by_contra! hlt
  have hltA : capExYear lbar lp < A := by
    by_contra! hge
    have heq : capExYear lbar lp = A := le_antisymm (capExYear_le lbar lp) hge
    have hA : (capExYear lbar lp : ℝ) = (A : ℝ) := by exact_mod_cast heq
    linarith [h.2.1]
  linarith [h.2.2 ⟨capExYear lbar lp, hltA⟩ hlt, (isCapExRule_capExYear lbar lp).2.2 hltA]

/-- The real feasible set `{δ : ℝ | IsCapExRealOptFeasible lbar lp δ}` equals the compact interval
`Set.Icc 0 (capExYear lbar lp : ℝ)`. -/
theorem setOf_isCapExRealOptFeasible_eq_Icc {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    {δ : ℝ | IsCapExRealOptFeasible lbar lp δ} = Set.Icc 0 (capExYear lbar lp : ℝ) := by
  ext δ
  refine ⟨fun h ↦ ⟨h.1, le_capExYear_of_isCapExRealOptFeasible h⟩, fun h ↦ ?_⟩
  have hleA : δ ≤ (A : ℝ) := h.2.trans (by exact_mod_cast capExYear_le lbar lp)
  refine ⟨h.1, hleA, fun a ha ↦ ?_⟩
  have haNat : a.1 < capExYear lbar lp := by exact_mod_cast lt_of_lt_of_le ha h.2
  exact (isCapExRule_capExYear lbar lp).2.1 a haNat

/-- For fixed `lbar` and `lp`, the real feasible set is convex. -/
theorem convex_setOf_isCapExRealOptFeasible {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    Convex ℝ {δ : ℝ | IsCapExRealOptFeasible lbar lp δ} := by
  rw [setOf_isCapExRealOptFeasible_eq_Icc]
  exact convex_Icc 0 (capExYear lbar lp : ℝ)

/-- For fixed `lbar` and `lp`, the real-exponent present-cost optimization problem is convex. -/
theorem convexOn_capExPresentCostReal_on_feasible {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : -1 < ρ)
    (lbar : ℝ) (lp : Fin A → ℝ) :
    ConvexOn ℝ {δ : ℝ | IsCapExRealOptFeasible lbar lp δ} (capExPresentCostReal I ρ) :=
  (convexOn_capExPresentCostReal hI hρ).subset (Set.subset_univ _)
    (convex_setOf_isCapExRealOptFeasible lbar lp)

/-- When `0 ≤ I` and `0 ≤ ρ`, `(capExYear lbar lp : ℝ)` minimizes `capExPresentCostReal I ρ`
over the real feasible set. -/
theorem isMinOn_capExPresentCostReal_capExYear {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ)
    (lbar : ℝ) (lp : Fin A → ℝ) :
    IsMinOn (capExPresentCostReal I ρ) {δ | IsCapExRealOptFeasible lbar lp δ}
      (capExYear lbar lp : ℝ) :=
  fun _ hδ ↦ antitone_capExPresentCostReal hI hρ (le_capExYear_of_isCapExRealOptFeasible hδ)

/-- When `0 ≤ I` and `0 ≤ ρ`, `presentCapEx I ρ lbar lp` is the least achievable value of
`capExPresentCostReal I ρ` over real feasible expansion times. -/
theorem isLeast_capExPresentCostReal_eq_presentCapEx {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ)
    (lbar : ℝ) (lp : Fin A → ℝ) :
    IsLeast ((capExPresentCostReal I ρ) '' {δ | IsCapExRealOptFeasible lbar lp δ})
      (presentCapEx I ρ lbar lp) := by
  refine ⟨⟨capExYear lbar lp, isCapExRealOptFeasible_capExYear lbar lp, ?_⟩, ?_⟩
  · rw [presentCapEx_def, capExPresentCostReal_natCast]
  · rintro _ ⟨δ, hδ, rfl⟩
    rw [presentCapEx_def, ← capExPresentCostReal_natCast]
    exact isMinOn_capExPresentCostReal_capExYear hI hρ lbar lp hδ

/-- Infimum characterization of `presentCapEx I ρ lbar lp` over real expansion times `δ : ℝ`. -/
theorem sInf_capExPresentCostReal_eq_presentCapEx {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ)
    (lbar : ℝ) (lp : Fin A → ℝ) :
    sInf ((capExPresentCostReal I ρ) '' {δ | IsCapExRealOptFeasible lbar lp δ}) =
      presentCapEx I ρ lbar lp :=
  (isLeast_capExPresentCostReal_eq_presentCapEx hI hρ lbar lp).csInf_eq

/-- Uniqueness of the real optimal expansion time `δ = capExYear lbar lp` when `0 < I` and
`0 < ρ`. -/
theorem eq_capExYear_of_isMinOn_capExPresentCostReal {A : ℕ} {I ρ : ℝ} (hI : 0 < I) (hρ : 0 < ρ)
    {lbar : ℝ} {lp : Fin A → ℝ} {δ : ℝ} (hfeas : IsCapExRealOptFeasible lbar lp δ)
    (hmin : IsMinOn (capExPresentCostReal I ρ) {d | IsCapExRealOptFeasible lbar lp d} δ) :
    δ = (capExYear lbar lp : ℝ) := by
  refine le_antisymm (le_capExYear_of_isCapExRealOptFeasible hfeas) ?_
  by_contra! hlt
  have hltCost :
      capExPresentCostReal I ρ (capExYear lbar lp : ℝ) < capExPresentCostReal I ρ δ :=
    strictAnti_capExPresentCostReal hI hρ hlt
  exact not_lt_of_ge (hmin (isCapExRealOptFeasible_capExYear lbar lp)) hltCost

end CapExOptReformulation

/-! ### 2. Theorem 1: Equivalence of Original and Epigraph NWA Formulations -/

section PlanningEquivalence

section WithFintype

variable {A T : ℕ} {ι : Type*} {Inv Op : ι → Type*} [Fintype ι]

/-- Set of achievable objective values of the discrete-expansion epigraph problem (`δ : ℕ`). -/
def epigraphObjSet (P : NwaPlanningProblem A T ι Inv Op) : Set ℝ :=
  {v | ∃ φ x lp δ, IsEpigraphFeasible P φ x lp δ ∧ epigraphObj P φ x lp δ = v}

lemma epigraphObjSet_def (P : NwaPlanningProblem A T ι Inv Op) :
    epigraphObjSet P =
      {v | ∃ φ x lp δ, IsEpigraphFeasible P φ x lp δ ∧ epigraphObj P φ x lp δ = v} :=
  rfl

@[simp, grind =]
lemma mem_epigraphObjSet_iff {P : NwaPlanningProblem A T ι Inv Op} {v : ℝ} :
    v ∈ epigraphObjSet P ↔
      ∃ φ x lp δ, IsEpigraphFeasible P φ x lp δ ∧ epigraphObj P φ x lp δ = v :=
  Iff.rfl

/-- Set of achievable objective values of the real-exponent epigraph problem (`δ : ℝ`). -/
def epigraphRealObjSet (P : NwaPlanningProblem A T ι Inv Op) : Set ℝ :=
  {v | ∃ φ x lp δ, IsEpigraphRealFeasible P φ x lp δ ∧ epigraphRealObj P φ x lp δ = v}

lemma epigraphRealObjSet_def (P : NwaPlanningProblem A T ι Inv Op) :
    epigraphRealObjSet P =
      {v | ∃ φ x lp δ, IsEpigraphRealFeasible P φ x lp δ ∧ epigraphRealObj P φ x lp δ = v} :=
  rfl

@[simp, grind =]
lemma mem_epigraphRealObjSet_iff {P : NwaPlanningProblem A T ι Inv Op} {v : ℝ} :
    v ∈ epigraphRealObjSet P ↔
      ∃ φ x lp δ, IsEpigraphRealFeasible P φ x lp δ ∧ epigraphRealObj P φ x lp δ = v :=
  Iff.rfl

/-- Joint feasible set of `(φ, x, lp, δ)` for the real-exponent epigraph formulation. -/
def epigraphFeasibleSet (P : NwaPlanningProblem A T ι Inv Op) :
    Set ((∀ i, Inv i) × (∀ i, Op i) × (Fin A → ℝ) × ℝ) :=
  {q | IsEpigraphRealFeasible P q.1 q.2.1 q.2.2.1 q.2.2.2}

lemma epigraphFeasibleSet_def (P : NwaPlanningProblem A T ι Inv Op) :
    epigraphFeasibleSet P = {q | IsEpigraphRealFeasible P q.1 q.2.1 q.2.2.1 q.2.2.2} :=
  rfl

@[simp, grind =]
lemma mem_epigraphFeasibleSet_iff {P : NwaPlanningProblem A T ι Inv Op}
    {q : (∀ i, Inv i) × (∀ i, Op i) × (Fin A → ℝ) × ℝ} :
    q ∈ epigraphFeasibleSet P ↔ IsEpigraphRealFeasible P q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  Iff.rfl

/-- Global optimality predicate for the original deterministic NWA planning problem. -/
def IsOrigOptimal (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) : Prop :=
  IsOrigFeasible P φ x ∧
    ∀ φ' x', IsOrigFeasible P φ' x' → origObj P hT φ x ≤ origObj P hT φ' x'

lemma isOrigOptimal_def (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) :
    IsOrigOptimal P hT φ x ↔
      IsOrigFeasible P φ x ∧
        ∀ φ' x', IsOrigFeasible P φ' x' → origObj P hT φ x ≤ origObj P hT φ' x' :=
  Iff.rfl

@[simp, grind =]
lemma isOrigOptimal_iff (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) :
    IsOrigOptimal P hT φ x ↔
      IsOrigFeasible P φ x ∧
        ∀ φ' x', IsOrigFeasible P φ' x' → origObj P hT φ x ≤ origObj P hT φ' x' :=
  Iff.rfl

/-- Global optimality predicate for the discrete-expansion epigraph formulation (`δ : ℕ`). -/
def IsEpigraphOptimal (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) : Prop :=
  IsEpigraphFeasible P φ x lp δ ∧
    ∀ φ' x' lp' δ', IsEpigraphFeasible P φ' x' lp' δ' →
      epigraphObj P φ x lp δ ≤ epigraphObj P φ' x' lp' δ'

lemma isEpigraphOptimal_def (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) :
    IsEpigraphOptimal P φ x lp δ ↔
      IsEpigraphFeasible P φ x lp δ ∧
        ∀ φ' x' lp' δ', IsEpigraphFeasible P φ' x' lp' δ' →
          epigraphObj P φ x lp δ ≤ epigraphObj P φ' x' lp' δ' :=
  Iff.rfl

@[simp, grind =]
lemma isEpigraphOptimal_iff (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) :
    IsEpigraphOptimal P φ x lp δ ↔
      IsEpigraphFeasible P φ x lp δ ∧
        ∀ φ' x' lp' δ', IsEpigraphFeasible P φ' x' lp' δ' →
          epigraphObj P φ x lp δ ≤ epigraphObj P φ' x' lp' δ' :=
  Iff.rfl

/-- Global optimality predicate for the real-exponent epigraph formulation (`δ : ℝ`). -/
def IsEpigraphRealOptimal (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) : Prop :=
  IsEpigraphRealFeasible P φ x lp δ ∧
    ∀ φ' x' lp' δ', IsEpigraphRealFeasible P φ' x' lp' δ' →
      epigraphRealObj P φ x lp δ ≤ epigraphRealObj P φ' x' lp' δ'

lemma isEpigraphRealOptimal_def (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) :
    IsEpigraphRealOptimal P φ x lp δ ↔
      IsEpigraphRealFeasible P φ x lp δ ∧
        ∀ φ' x' lp' δ', IsEpigraphRealFeasible P φ' x' lp' δ' →
          epigraphRealObj P φ x lp δ ≤ epigraphRealObj P φ' x' lp' δ' :=
  Iff.rfl

@[simp, grind =]
lemma isEpigraphRealOptimal_iff (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) :
    IsEpigraphRealOptimal P φ x lp δ ↔
      IsEpigraphRealFeasible P φ x lp δ ∧
        ∀ φ' x' lp' δ', IsEpigraphRealFeasible P φ' x' lp' δ' →
          epigraphRealObj P φ x lp δ ≤ epigraphRealObj P φ' x' lp' δ' :=
  Iff.rfl

/-- Every discrete epigraph-feasible tuple dominates the original objective at `(φ, x)`. -/
theorem epigraphObj_ge_origObj_of_feasible {P : NwaPlanningProblem A T ι Inv Op} (hT : 0 < T)
    (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℕ}
    (hfeas : IsEpigraphFeasible P φ x lp δ) :
    origObj P hT φ x ≤ epigraphObj P φ x lp δ := by
  have hlp : P.yearlyPeakLoad hT x ≤ lp := fun a ↦
    (P.yearlyPeakLoad_le_iff hT x a).mpr (hfeas.2.1 a)
  have hpeakLe : P.peakCost (P.yearlyPeakLoad hT x) ≤ P.peakCost lp := hPeak hlp
  have hcapLe1 := presentCapEx_mono_lp hI hρ P.peakLimit hlp
  have hcapLe2 : presentCapEx P.capExCost P.discountRate P.peakLimit lp ≤
      capExPresentCost P.capExCost P.discountRate δ :=
    isMinOn_capExPresentCost_capExYear hI hρ P.peakLimit lp ⟨hfeas.2.2.2, hfeas.2.2.1⟩
  rw [origObj_def, epigraphObj_def]
  linarith

/-- Every real-exponent epigraph-feasible tuple dominates the original objective at `(φ, x)`. -/
theorem epigraphRealObj_ge_origObj_of_feasible {P : NwaPlanningProblem A T ι Inv Op} (hT : 0 < T)
    (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℝ}
    (hfeas : IsEpigraphRealFeasible P φ x lp δ) :
    origObj P hT φ x ≤ epigraphRealObj P φ x lp δ := by
  have hlp : P.yearlyPeakLoad hT x ≤ lp := fun a ↦
    (P.yearlyPeakLoad_le_iff hT x a).mpr (hfeas.2.1 a)
  have hpeakLe : P.peakCost (P.yearlyPeakLoad hT x) ≤ P.peakCost lp := hPeak hlp
  have hcapLe1 := presentCapEx_mono_lp hI hρ P.peakLimit hlp
  have hcapLe2 : presentCapEx P.capExCost P.discountRate P.peakLimit lp ≤
      capExPresentCostReal P.capExCost P.discountRate δ := by
    simpa [presentCapEx_def, capExPresentCostReal_natCast] using
      isMinOn_capExPresentCostReal_capExYear hI hρ P.peakLimit lp
        ⟨hfeas.2.2.2.1, hfeas.2.2.2.2, hfeas.2.2.1⟩
  rw [origObj_def, epigraphRealObj_def]
  linarith

/-- Every achievable original objective value belongs to `epigraphObjSet P`. -/
theorem origObjSet_subset_epigraphObjSet (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T) :
    origObjSet P hT ⊆ epigraphObjSet P := by
  rintro _ ⟨φ, x, hfeas, rfl⟩
  exact ⟨φ, x, P.yearlyPeakLoad hT x, capExYear P.peakLimit (P.yearlyPeakLoad hT x),
    isEpigraphFeasible_yearlyPeakLoad P hT hfeas, epigraphObj_yearlyPeakLoad P hT φ x⟩

/-- Every achievable original objective value belongs to `epigraphRealObjSet P`. -/
theorem origObjSet_subset_epigraphRealObjSet (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T) :
    origObjSet P hT ⊆ epigraphRealObjSet P := by
  rintro _ ⟨φ, x, hfeas, rfl⟩
  refine ⟨φ, x, P.yearlyPeakLoad hT x, (capExYear P.peakLimit (P.yearlyPeakLoad hT x) : ℝ),
    (isEpigraphFeasible_iff_real P _ _ _ _).mp (isEpigraphFeasible_yearlyPeakLoad P hT hfeas), ?_⟩
  rw [← epigraphObj_eq_real, epigraphObj_yearlyPeakLoad P hT φ x]

private lemma nonempty_origObjSet_iff_epigraphObjSet (P : NwaPlanningProblem A T ι Inv Op)
    (hT : 0 < T) : (origObjSet P hT).Nonempty ↔ (epigraphObjSet P).Nonempty :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, origObjSet_subset_epigraphObjSet P hT hv⟩,
    fun ⟨_, φ, x, _, _, hfeas, _⟩ ↦ ⟨origObj P hT φ x, φ, x, hfeas.1, rfl⟩⟩

private lemma nonempty_origObjSet_iff_epigraphRealObjSet (P : NwaPlanningProblem A T ι Inv Op)
    (hT : 0 < T) : (origObjSet P hT).Nonempty ↔ (epigraphRealObjSet P).Nonempty :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, origObjSet_subset_epigraphRealObjSet P hT hv⟩,
    fun ⟨_, φ, x, _, _, hfeas, _⟩ ↦ ⟨origObj P hT φ x, φ, x, hfeas.1, rfl⟩⟩

/-- Equality of lower bounds between the original and discrete epigraph objective sets. -/
theorem origObjSet_eq_epigraphObjSet_lowerBounds {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost) :
    lowerBounds (origObjSet P hT) = lowerBounds (epigraphObjSet P) := by
  ext c
  constructor
  · rintro hc _ ⟨φ, x, lp, δ, hfeas, rfl⟩
    exact (hc ⟨φ, x, hfeas.1, rfl⟩).trans
      (epigraphObj_ge_origObj_of_feasible hT hI hρ hPeak hfeas)
  · intro hc v hv
    exact hc (origObjSet_subset_epigraphObjSet P hT hv)

/-- Equality of lower bounds between the original and real-exponent epigraph objective sets. -/
theorem origObjSet_eq_epigraphRealObjSet_lowerBounds {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost) :
    lowerBounds (origObjSet P hT) = lowerBounds (epigraphRealObjSet P) := by
  ext c
  constructor
  · rintro hc _ ⟨φ, x, lp, δ, hfeas, rfl⟩
    exact (hc ⟨φ, x, hfeas.1, rfl⟩).trans
      (epigraphRealObj_ge_origObj_of_feasible hT hI hρ hPeak hfeas)
  · intro hc v hv
    exact hc (origObjSet_subset_epigraphRealObjSet P hT hv)

theorem bddBelow_origObjSet_iff_bddBelow_epigraphObjSet {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost) :
    BddBelow (origObjSet P hT) ↔ BddBelow (epigraphObjSet P) := by
  simp [BddBelow, origObjSet_eq_epigraphObjSet_lowerBounds hT hI hρ hPeak]

theorem bddBelow_origObjSet_iff_bddBelow_epigraphRealObjSet {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost) :
    BddBelow (origObjSet P hT) ↔ BddBelow (epigraphRealObjSet P) := by
  simp [BddBelow, origObjSet_eq_epigraphRealObjSet_lowerBounds hT hI hρ hPeak]

private lemma sInf_eq_sInf_of_nonempty_iff_of_lowerBounds_eq {s₁ s₂ : Set ℝ}
    (hne : s₁.Nonempty ↔ s₂.Nonempty) (hlb : lowerBounds s₁ = lowerBounds s₂) :
    sInf s₁ = sInf s₂ := by
  by_cases h1 : s₁.Nonempty
  · have h2 : s₂.Nonempty := hne.mp h1
    by_cases hb1 : BddBelow s₁
    · have hb2 : BddBelow s₂ := by rwa [BddBelow, ← hlb]
      refine le_antisymm ?_ ?_
      · exact le_csInf h2 fun b hb ↦ csInf_le_of_eq h1 hb1 hlb hb
      · exact le_csInf h1 fun b hb ↦ csInf_le_of_eq h2 hb2 hlb.symm hb
    · have hb2 : ¬ BddBelow s₂ := by rwa [BddBelow, ← hlb]
      rw [Real.sInf_of_not_bddBelow hb1, Real.sInf_of_not_bddBelow hb2]
  · have h2 : ¬ s₂.Nonempty := by rwa [← hne]
    rw [Set.not_nonempty_iff_eq_empty.mp h1, Set.not_nonempty_iff_eq_empty.mp h2]
where
  csInf_le_of_eq {u v : Set ℝ} (_ : u.Nonempty) (hbu : BddBelow u)
      (h : lowerBounds u = lowerBounds v) {b : ℝ} (hb : b ∈ v) : sInf u ≤ b := by
    have hmem : sInf u ∈ lowerBounds u := fun _ ha ↦ csInf_le hbu ha
    rw [h] at hmem
    exact hmem hb

/-- Optimal value equivalence for the discrete epigraph formulation (`δ : ℕ`):
`sInf (origObjSet P hT)` equals `sInf (epigraphObjSet P)`. -/
theorem sInf_origObjSet_eq_sInf_epigraphObjSet {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost) :
    sInf (origObjSet P hT) = sInf (epigraphObjSet P) :=
  sInf_eq_sInf_of_nonempty_iff_of_lowerBounds_eq
    (nonempty_origObjSet_iff_epigraphObjSet P hT)
    (origObjSet_eq_epigraphObjSet_lowerBounds hT hI hρ hPeak)

/-- Optimal value equivalence for the continuous real epigraph formulation (`δ : ℝ`):
`sInf (origObjSet P hT)` equals `sInf (epigraphRealObjSet P)`. -/
theorem sInf_origObjSet_eq_sInf_epigraphRealObjSet {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost) :
    sInf (origObjSet P hT) = sInf (epigraphRealObjSet P) :=
  sInf_eq_sInf_of_nonempty_iff_of_lowerBounds_eq
    (nonempty_origObjSet_iff_epigraphRealObjSet P hT)
    (origObjSet_eq_epigraphRealObjSet_lowerBounds hT hI hρ hPeak)

theorem IsOrigOptimal.isLeast {P : NwaPlanningProblem A T ι Inv Op} {hT : 0 < T}
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} (h : IsOrigOptimal P hT φ x) :
    IsLeast (origObjSet P hT) (origObj P hT φ x) :=
  ⟨⟨φ, x, h.1, rfl⟩, by rintro _ ⟨φ', x', hfeas', rfl⟩; exact h.2 φ' x' hfeas'⟩

theorem IsOrigOptimal.origObj_eq_sInf {P : NwaPlanningProblem A T ι Inv Op} {hT : 0 < T}
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} (h : IsOrigOptimal P hT φ x) :
    origObj P hT φ x = sInf (origObjSet P hT) :=
  h.isLeast.csInf_eq.symm

theorem IsEpigraphOptimal.isLeast {P : NwaPlanningProblem A T ι Inv Op}
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℕ}
    (h : IsEpigraphOptimal P φ x lp δ) :
    IsLeast (epigraphObjSet P) (epigraphObj P φ x lp δ) :=
  ⟨⟨φ, x, lp, δ, h.1, rfl⟩,
    by rintro _ ⟨φ', x', lp', δ', hfeas', rfl⟩; exact h.2 φ' x' lp' δ' hfeas'⟩

theorem IsEpigraphOptimal.epigraphObj_eq_sInf {P : NwaPlanningProblem A T ι Inv Op}
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℕ}
    (h : IsEpigraphOptimal P φ x lp δ) :
    epigraphObj P φ x lp δ = sInf (epigraphObjSet P) :=
  h.isLeast.csInf_eq.symm

theorem IsEpigraphRealOptimal.isLeast {P : NwaPlanningProblem A T ι Inv Op}
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℝ}
    (h : IsEpigraphRealOptimal P φ x lp δ) :
    IsLeast (epigraphRealObjSet P) (epigraphRealObj P φ x lp δ) :=
  ⟨⟨φ, x, lp, δ, h.1, rfl⟩,
    by rintro _ ⟨φ', x', lp', δ', hfeas', rfl⟩; exact h.2 φ' x' lp' δ' hfeas'⟩

theorem IsEpigraphRealOptimal.epigraphRealObj_eq_sInf {P : NwaPlanningProblem A T ι Inv Op}
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℝ}
    (h : IsEpigraphRealOptimal P φ x lp δ) :
    epigraphRealObj P φ x lp δ = sInf (epigraphRealObjSet P) :=
  h.isLeast.csInf_eq.symm

/-- Solution equivalence for the discrete epigraph formulation (`δ : ℕ`): `(φ, x)` is optimal for
the original planning problem iff there exist `lp` and `δ : ℕ` making `(φ, x, lp, δ)` optimal for
the discrete epigraph problem. -/
theorem isOrigOptimal_iff_exists_isEpigraphOptimal {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} :
    IsOrigOptimal P hT φ x ↔ ∃ lp δ, IsEpigraphOptimal P φ x lp δ := by
  constructor
  · intro hopt
    refine ⟨P.yearlyPeakLoad hT x, capExYear P.peakLimit (P.yearlyPeakLoad hT x),
      isEpigraphFeasible_yearlyPeakLoad P hT hopt.1, fun φ' x' lp' δ' hfeas' ↦ ?_⟩
    rw [epigraphObj_yearlyPeakLoad P hT φ x]
    exact (hopt.2 φ' x' hfeas'.1).trans
      (epigraphObj_ge_origObj_of_feasible hT hI hρ hPeak hfeas')
  · rintro ⟨lp, δ, hopt⟩
    refine ⟨hopt.1.1, fun φ' x' hfeas' ↦ ?_⟩
    calc origObj P hT φ x
        ≤ epigraphObj P φ x lp δ :=
          epigraphObj_ge_origObj_of_feasible hT hI hρ hPeak hopt.1
      _ ≤ epigraphObj P φ' x' (P.yearlyPeakLoad hT x')
            (capExYear P.peakLimit (P.yearlyPeakLoad hT x')) :=
          hopt.2 φ' x' _ _ (isEpigraphFeasible_yearlyPeakLoad P hT hfeas')
      _ = origObj P hT φ' x' := epigraphObj_yearlyPeakLoad P hT φ' x'

/-- Solution equivalence for the real-exponent epigraph formulation (`δ : ℝ`): `(φ, x)` is optimal
for the original planning problem iff there exist `lp` and `δ : ℝ` making `(φ, x, lp, δ)` optimal
for the real-exponent epigraph problem. -/
theorem isOrigOptimal_iff_exists_isEpigraphRealOptimal {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} :
    IsOrigOptimal P hT φ x ↔ ∃ lp δ, IsEpigraphRealOptimal P φ x lp δ := by
  constructor
  · intro hopt
    refine ⟨P.yearlyPeakLoad hT x, (capExYear P.peakLimit (P.yearlyPeakLoad hT x) : ℝ),
      (isEpigraphFeasible_iff_real P _ _ _ _).mp
        (isEpigraphFeasible_yearlyPeakLoad P hT hopt.1), fun φ' x' lp' δ' hfeas' ↦ ?_⟩
    rw [← epigraphObj_eq_real, epigraphObj_yearlyPeakLoad P hT φ x]
    exact (hopt.2 φ' x' hfeas'.1).trans
      (epigraphRealObj_ge_origObj_of_feasible hT hI hρ hPeak hfeas')
  · rintro ⟨lp, δ, hopt⟩
    refine ⟨hopt.1.1, fun φ' x' hfeas' ↦ ?_⟩
    calc origObj P hT φ x
        ≤ epigraphRealObj P φ x lp δ :=
          epigraphRealObj_ge_origObj_of_feasible hT hI hρ hPeak hopt.1
      _ ≤ epigraphRealObj P φ' x' (P.yearlyPeakLoad hT x')
            (capExYear P.peakLimit (P.yearlyPeakLoad hT x') : ℝ) :=
          hopt.2 φ' x' _ _ ((isEpigraphFeasible_iff_real P _ _ _ _).mp
            (isEpigraphFeasible_yearlyPeakLoad P hT hfeas'))
      _ = origObj P hT φ' x' := by
          rw [← epigraphObj_eq_real, epigraphObj_yearlyPeakLoad P hT φ' x']

/-- When `0 < P.capExCost` and `0 < P.discountRate`, any discrete epigraph optimal solution
attains `δ = capExYear P.peakLimit lp`. -/
theorem IsEpigraphOptimal.eq_capExYear {P : NwaPlanningProblem A T ι Inv Op}
    (hI : 0 < P.capExCost) (hρ : 0 < P.discountRate)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℕ}
    (hopt : IsEpigraphOptimal P φ x lp δ) :
    δ = capExYear P.peakLimit lp := by
  refine eq_capExYear_of_isMinOn_capExPresentCost hI hρ ⟨hopt.1.2.2.2, hopt.1.2.2.1⟩ ?_
  intro d hd
  have hle := hopt.2 φ x lp d ⟨hopt.1.1, hopt.1.2.1, hd.2, hd.1⟩
  simp only [epigraphObj_apply] at hle
  exact le_of_add_le_add_left hle

/-- When `0 < P.capExCost` and `0 < P.discountRate`, any real epigraph optimal solution attains
`δ = (capExYear P.peakLimit lp : ℝ)`. -/
theorem IsEpigraphRealOptimal.eq_capExYear {P : NwaPlanningProblem A T ι Inv Op}
    (hI : 0 < P.capExCost) (hρ : 0 < P.discountRate)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℝ}
    (hopt : IsEpigraphRealOptimal P φ x lp δ) :
    δ = (capExYear P.peakLimit lp : ℝ) := by
  refine eq_capExYear_of_isMinOn_capExPresentCostReal hI hρ
    ⟨hopt.1.2.2.2.1, hopt.1.2.2.2.2, hopt.1.2.2.1⟩ ?_
  intro d hd
  have hle := hopt.2 φ x lp d ⟨hopt.1.1, hopt.1.2.1, hd.2.2, hd.1, hd.2.1⟩
  simp only [epigraphRealObj_apply] at hle
  exact le_of_add_le_add_left hle

/-- When `P.peakCost` is strictly monotone, any discrete epigraph optimal solution satisfies
`lp = P.yearlyPeakLoad hT x`. -/
theorem IsEpigraphOptimal.eq_yearlyPeakLoad_of_strictMono {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate)
    (hPeak : StrictMono P.peakCost) {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℕ}
    (hopt : IsEpigraphOptimal P φ x lp δ) :
    lp = P.yearlyPeakLoad hT x := by
  have hle : P.yearlyPeakLoad hT x ≤ lp := fun a ↦
    (P.yearlyPeakLoad_le_iff hT x a).mpr (hopt.1.2.1 a)
  by_contra hne
  have hlt : P.yearlyPeakLoad hT x < lp := lt_of_le_of_ne hle (Ne.symm hne)
  have hpeak : P.peakCost (P.yearlyPeakLoad hT x) < P.peakCost lp := hPeak hlt
  have hcap1 := presentCapEx_mono_lp hI hρ P.peakLimit hle
  have hcap2 : presentCapEx P.capExCost P.discountRate P.peakLimit lp ≤
      capExPresentCost P.capExCost P.discountRate δ :=
    isMinOn_capExPresentCost_capExYear hI hρ P.peakLimit lp ⟨hopt.1.2.2.2, hopt.1.2.2.1⟩
  have hltObj :
      epigraphObj P φ x (P.yearlyPeakLoad hT x) (capExYear P.peakLimit (P.yearlyPeakLoad hT x)) <
        epigraphObj P φ x lp δ := by
    rw [epigraphObj_yearlyPeakLoad P hT φ x, origObj_def, epigraphObj_def]
    linarith
  exact not_lt_of_ge (hopt.2 φ x (P.yearlyPeakLoad hT x)
    (capExYear P.peakLimit (P.yearlyPeakLoad hT x))
    (isEpigraphFeasible_yearlyPeakLoad P hT hopt.1.1)) hltObj

/-- Explicit optimal `(lp, δ)` characterization for discrete epigraph solutions. -/
theorem isEpigraphOptimal_yearlyPeakLoad_iff {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} :
    IsEpigraphOptimal P φ x (P.yearlyPeakLoad hT x)
      (capExYear P.peakLimit (P.yearlyPeakLoad hT x)) ↔ IsOrigOptimal P hT φ x := by
  constructor
  · intro hopt
    exact (isOrigOptimal_iff_exists_isEpigraphOptimal hT hI hρ hPeak).mpr ⟨_, _, hopt⟩
  · intro hopt
    refine ⟨isEpigraphFeasible_yearlyPeakLoad P hT hopt.1, fun φ' x' lp' δ' hfeas' ↦ ?_⟩
    rw [epigraphObj_yearlyPeakLoad P hT φ x]
    exact (hopt.2 φ' x' hfeas'.1).trans
      (epigraphObj_ge_origObj_of_feasible hT hI hρ hPeak hfeas')

/-- Explicit optimal `(lp, δ)` characterization for real-exponent epigraph solutions. -/
theorem isEpigraphRealOptimal_yearlyPeakLoad_iff {P : NwaPlanningProblem A T ι Inv Op}
    (hT : 0 < T) (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate) (hPeak : Monotone P.peakCost)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} :
    IsEpigraphRealOptimal P φ x (P.yearlyPeakLoad hT x)
      (capExYear P.peakLimit (P.yearlyPeakLoad hT x) : ℝ) ↔ IsOrigOptimal P hT φ x := by
  constructor
  · intro hopt
    exact (isOrigOptimal_iff_exists_isEpigraphRealOptimal hT hI hρ hPeak).mpr ⟨_, _, hopt⟩
  · intro hopt
    refine ⟨(isEpigraphFeasible_iff_real P _ _ _ _).mp
      (isEpigraphFeasible_yearlyPeakLoad P hT hopt.1), fun φ' x' lp' δ' hfeas' ↦ ?_⟩
    rw [← epigraphObj_eq_real, epigraphObj_yearlyPeakLoad P hT φ x]
    exact (hopt.2 φ' x' hfeas'.1).trans
      (epigraphRealObj_ge_origObj_of_feasible hT hI hρ hPeak hfeas')

end WithFintype

private def twoYearTech (pvUnitCost : ℝ) :
    ∀ k : NwaKind, NwaTech 2 1 (FourTechInv 1 k) (FourTechOp 2 1 k)
  | .ee => eeNwaTech ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0⟩
  | .pv => pvNwaTech ⟨10, fun _ _ ↦ 1, pvUnitCost⟩
  | .dr => drNwaTech 2 1 ⟨0, 0, 0⟩
  | .es => esNwaTech ⟨0, 1, 1, 1, 0, 1, 0⟩

private noncomputable def twoYearFourTechProblem (pvUnitCost : ℝ) :
    NwaPlanningProblem 2 1 NwaKind (FourTechInv 1) (FourTechOp 2 1) where
  tech := twoYearTech pvUnitCost
  baseLoad := fun a _ ↦ if a = 0 then 65 else 55
  opCost := fun _ _ ↦ 0
  peakCost := fun lp ↦ ∑ a : Fin 2, lp a
  capExCost := 100
  discountRate := 1
  peakLimit := 60

private lemma isConvexNwaTech_twoYearFourTechProblem (c : ℝ) :
    ∀ k : NwaKind, IsConvexNwaTech ((twoYearFourTechProblem c).tech k) := by
  intro k
  cases k
  · exact isConvexNwaTech_eeNwaTech _
  · exact isConvexNwaTech_pvNwaTech _
  · exact isConvexNwaTech_drNwaTech 2 1 _
  · exact isConvexNwaTech_esNwaTech _

private lemma sum_nwaKind_local (f : NwaKind → ℝ) :
    (∑ k : NwaKind, f k) = f .ee + f .pv + f .dr + f .es := by
  have huniv : (Finset.univ : Finset NwaKind) = {.ee, .pv, .dr, .es} := by
    ext k; cases k <;> simp
  rw [huniv]; simp [Finset.sum_insert, add_assoc]

private def twoYearFourTechPhi (cap : ℝ) : ∀ k, FourTechInv 1 k
  | .ee => (0 : Fin 1 → ℝ)
  | .pv => cap
  | .dr => (0 : ℝ)
  | .es => (0 : ℝ)

private def twoYearFourTechX (cap : ℝ) : ∀ k, FourTechOp 2 1 k
  | .ee => (0 : Fin 2 → Fin 1 → ℝ)
  | .pv => fun _ _ ↦ cap
  | .dr => (0 : Fin 2 → Fin 1 → ℝ)
  | .es => (0 : EsOp 2 1)

private abbrev pvCapVal (φ : ∀ k, FourTechInv 1 k) : ℝ := φ .pv

private lemma twoYearFourTech_origFeasible_pvCap (c cap : ℝ) (h0 : 0 ≤ cap) (h10 : cap ≤ 10) :
    IsOrigFeasible (twoYearFourTechProblem c) (twoYearFourTechPhi cap) (twoYearFourTechX cap) := by
  intro k
  cases k
  · exact ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ ↦ by simp [twoYearFourTechPhi, twoYearFourTechX]⟩
  · exact ⟨⟨h0, h10⟩, fun _ _ ↦ by simp [twoYearFourTechPhi, twoYearFourTechX]⟩
  · exact ⟨⟨le_rfl, le_rfl⟩, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  · refine ⟨⟨le_rfl, le_rfl⟩, ⟨⟨by norm_num [twoYearFourTechProblem, twoYearTech],
        by norm_num [twoYearFourTechProblem, twoYearTech]⟩, fun _ t ht ↦ ?_, fun _ ↦ ?_,
        fun _ _ ↦ ?_⟩⟩
    · fin_cases t; dsimp at ht; omega
    · simp [twoYearFourTechPhi, twoYearFourTechX]
    · simp [twoYearFourTechX]

private lemma twoYearFourTech_totalLoad_pvCap (c cap : ℝ) (a : Fin 2) (t : Fin 1) :
    (twoYearFourTechProblem c).totalLoad (twoYearFourTechX cap) a t =
      if a = 0 then 65 - cap else 55 - cap := by
  fin_cases a <;> fin_cases t <;>
    simp [twoYearFourTechProblem, twoYearTech, sum_nwaKind_local, twoYearFourTechX,
      eeLoad_apply, pvLoad_apply, drLoad_apply, esLoad_apply] <;> ring

private lemma twoYearFourTech_peakCost_strictMono :
    StrictMono (twoYearFourTechProblem 14).peakCost := by
  intro u v huv
  rw [Pi.lt_def] at huv
  rcases huv.2 with ⟨a, ha⟩
  exact Finset.sum_lt_sum (fun i _ ↦ huv.1 i) ⟨a, Finset.mem_univ a, ha⟩

/-- Concrete 2-year, 1-interval `fourTech` witness showing that Eq. (7e) makes
`epigraphFeasibleSet P` non-convex even when all technologies satisfy `IsConvexNwaTech` and all
objective parameters are convex and strictly positive. -/
theorem exists_not_convex_epigraphFeasibleSet :
    ∃ (P : NwaPlanningProblem 2 1 NwaKind (FourTechInv 1) (FourTechOp 2 1)),
      (∀ k, IsConvexNwaTech (P.tech k)) ∧
      0 < P.capExCost ∧ 0 < P.discountRate ∧ StrictMono P.peakCost ∧
      ¬ Convex ℝ (epigraphFeasibleSet P) := by
  let P := twoYearFourTechProblem 14
  refine ⟨P, isConvexNwaTech_twoYearFourTechProblem 14, by norm_num [P, twoYearFourTechProblem],
    by norm_num [P, twoYearFourTechProblem], twoYearFourTech_peakCost_strictMono, fun hconv ↦ ?_⟩
  have h1 : (twoYearFourTechPhi 0, twoYearFourTechX 0, (fun _ ↦ (70 : ℝ)), (0 : ℝ)) ∈
      epigraphFeasibleSet P := by
    refine ⟨twoYearFourTech_origFeasible_pvCap 14 0 le_rfl (by norm_num),
      fun a t ↦ ?_, fun _ ha ↦ by linarith, le_rfl, by norm_num⟩
    rw [show P = twoYearFourTechProblem 14 from rfl, twoYearFourTech_totalLoad_pvCap]
    split_ifs <;> norm_num
  have h2 : (twoYearFourTechPhi 10, twoYearFourTechX 10, (fun _ ↦ (55 : ℝ)), (2 : ℝ)) ∈
      epigraphFeasibleSet P := by
    refine ⟨twoYearFourTech_origFeasible_pvCap 14 10 (by norm_num) (by norm_num),
      fun a t ↦ ?_, fun _ _ ↦ by norm_num [P, twoYearFourTechProblem], by norm_num, by norm_num⟩
    rw [show P = twoYearFourTechProblem 14 from rfl, twoYearFourTech_totalLoad_pvCap]
    split_ifs <;> norm_num
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hlim := hmid.2.2.1 0 (by simp [smul_eq_mul])
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, P, twoYearFourTechProblem] at hlim
  norm_num at hlim

end PlanningEquivalence

/-! ### 3. Subproblem Convexity and Sequential Algorithm 1 -/

section SubproblemConvexityAndAlg1

section Convexity

variable {A T : ℕ} {ι : Type*} {Inv Op : ι → Type*} [Fintype ι]
  [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
  [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]

/-- For every fixed expansion year `j`, the objective `(φ, x, lp) ↦ epigraphObj P φ x lp j` is
convex on `fixedCapExFeasibleSet P j` whenever every technology satisfies `IsConvexNwaTech`, each
operating cost is convex on `Set.univ`, and `P.peakCost` is convex on `Set.univ`. -/
theorem convexOn_epigraphObj_fixedCapEx {P : NwaPlanningProblem A T ι Inv Op}
    (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hop : ∀ i, ConvexOn ℝ Set.univ (P.opCost i))
    (hpeak : ConvexOn ℝ Set.univ P.peakCost) (j : ℕ) :
    ConvexOn ℝ (fixedCapExFeasibleSet P j) (fun q ↦ epigraphObj P q.1 q.2.1 q.2.2 j) := by
  refine ⟨convex_fixedCapExFeasibleSet hconv j, fun q₁ h₁ q₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [epigraphObj_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hopSum :
      ∑ i : ι, P.opCost i (a • q₁.2.1 i + b • q₂.2.1 i) ≤
        a * ∑ i : ι, P.opCost i (q₁.2.1 i) + b * ∑ i : ι, P.opCost i (q₂.2.1 i) := by
    calc ∑ i : ι, P.opCost i (a • q₁.2.1 i + b • q₂.2.1 i)
        ≤ ∑ i : ι, (a * P.opCost i (q₁.2.1 i) + b * P.opCost i (q₂.2.1 i)) :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa [smul_eq_mul] using (hop i).2 trivial trivial ha hb hab
      _ = a * ∑ i : ι, P.opCost i (q₁.2.1 i) + b * ∑ i : ι, P.opCost i (q₂.2.1 i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hinvSum :
      ∑ i : ι, (P.tech i).invCost (a • q₁.1 i + b • q₂.1 i) ≤
        a * ∑ i : ι, (P.tech i).invCost (q₁.1 i) + b * ∑ i : ι, (P.tech i).invCost (q₂.1 i) := by
    calc ∑ i : ι, (P.tech i).invCost (a • q₁.1 i + b • q₂.1 i)
        ≤ ∑ i : ι, (a * (P.tech i).invCost (q₁.1 i) + b * (P.tech i).invCost (q₂.1 i)) :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa [smul_eq_mul] using (hconv i).2.2.1.2 (h₁.1 i).1 (h₂.1 i).1 ha hb hab
      _ = a * ∑ i : ι, (P.tech i).invCost (q₁.1 i) +
            b * ∑ i : ι, (P.tech i).invCost (q₂.1 i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpk : P.peakCost (a • q₁.2.2 + b • q₂.2.2) ≤
      a * P.peakCost q₁.2.2 + b * P.peakCost q₂.2.2 := by
    simpa [smul_eq_mul] using hpeak.2 trivial trivial ha hb hab
  have hcap : capExPresentCost P.capExCost P.discountRate j =
      a * capExPresentCost P.capExCost P.discountRate j +
        b * capExPresentCost P.capExCost P.discountRate j := by
    rw [← add_mul, hab, one_mul]
  simp only [Finset.sum_add_distrib] at *
  linarith

end Convexity

section DecompositionAndAlg1

variable {A T : ℕ} {ι : Type*} {Inv Op : ι → Type*} [Fintype ι]

/-- Set of expansion years `j ≤ A` for which the fixed-year subproblem `P(j)` is feasible. -/
def fixedCapExFeasibleYears (P : NwaPlanningProblem A T ι Inv Op) : Set ℕ :=
  {j : ℕ | j ≤ A ∧ (fixedCapExObjSet P j).Nonempty}

lemma fixedCapExFeasibleYears_def (P : NwaPlanningProblem A T ι Inv Op) :
    fixedCapExFeasibleYears P = {j : ℕ | j ≤ A ∧ (fixedCapExObjSet P j).Nonempty} :=
  rfl

@[simp, grind =]
lemma mem_fixedCapExFeasibleYears_iff {P : NwaPlanningProblem A T ι Inv Op} {j : ℕ} :
    j ∈ fixedCapExFeasibleYears P ↔ j ≤ A ∧ (fixedCapExObjSet P j).Nonempty :=
  Iff.rfl

/-- Downward closure of feasible expansion years: if `P(j₂)` is feasible and `j₁ ≤ j₂`, then
`P(j₁)` is feasible. -/
theorem fixedCapEx_feasible_prefix {P : NwaPlanningProblem A T ι Inv Op} {j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) (hj₂ : j₂ ∈ fixedCapExFeasibleYears P) :
    j₁ ∈ fixedCapExFeasibleYears P := by
  rcases hj₂ with ⟨hj₂le, _, φ, x, lp, hfeas, rfl⟩
  exact ⟨hle.trans hj₂le, ⟨epigraphObj P φ x lp j₁, φ, x, lp,
    isFixedCapExFeasible_anti P hle hfeas, rfl⟩⟩

/-- Year `0` is feasible for `P(0)` if and only if the original planning problem is feasible. -/
theorem zero_mem_fixedCapExFeasibleYears_iff (P : NwaPlanningProblem A T ι Inv Op) :
    0 ∈ fixedCapExFeasibleYears P ↔ ∃ φ x, IsOrigFeasible P φ x := by
  constructor
  · rintro ⟨_, _, φ, x, _, hfeas, rfl⟩
    exact ⟨φ, x, hfeas.1⟩
  · rintro ⟨φ, x, hfeas⟩
    let lp : Fin A → ℝ := fun a ↦ if hT : 0 < T then P.yearlyPeakLoad hT x a else 0
    refine ⟨Nat.zero_le A, ⟨epigraphObj P φ x lp 0, φ, x, lp, ⟨hfeas, fun a t ↦ ?_,
      fun _ ha ↦ by omega, Nat.zero_le A⟩, rfl⟩⟩
    have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) t.2
    simp only [lp]
    split_ifs
    exact P.le_yearlyPeakLoad hT x a t

/-- `fixedCapExFeasibleYears P` is finite (contained in `0..A`). -/
theorem finite_fixedCapExFeasibleYears (P : NwaPlanningProblem A T ι Inv Op) :
    (fixedCapExFeasibleYears P).Finite :=
  ((Finset.range (A + 1)).finite_toSet).subset fun _ hj ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hj.1))

/-- `epigraphObjSet P` is bounded below iff every nonempty fixed-year subproblem `P(j)` is bounded
below. -/
theorem bddBelow_epigraphObjSet_iff_forall (P : NwaPlanningProblem A T ι Inv Op) :
    BddBelow (epigraphObjSet P) ↔
      ∀ j ∈ fixedCapExFeasibleYears P, BddBelow (fixedCapExObjSet P j) := by
  constructor
  · rintro ⟨c, hc⟩ j _
    exact ⟨c, fun _ ⟨φ, x, lp, hfeas, hv⟩ ↦ hc ⟨φ, x, lp, j, hfeas, hv⟩⟩
  · intro h
    have hunion : epigraphObjSet P = ⋃ j ∈ fixedCapExFeasibleYears P, fixedCapExObjSet P j := by
      ext v
      simp only [mem_epigraphObjSet_iff, Set.mem_iUnion, mem_fixedCapExFeasibleYears_iff]
      constructor
      · rintro ⟨φ, x, lp, δ, hfeas, rfl⟩
        exact ⟨δ, ⟨hfeas.2.2.2, ⟨_, φ, x, lp, hfeas, rfl⟩⟩, ⟨φ, x, lp, hfeas, rfl⟩⟩
      · rintro ⟨δ, ⟨_, _⟩, ⟨φ, x, lp, hfeas, rfl⟩⟩
        exact ⟨φ, x, lp, δ, hfeas, rfl⟩
    rw [hunion]
    exact ((finite_fixedCapExFeasibleYears P).bddBelow_biUnion).mpr h

/-- Exact decomposition of `sInf (epigraphObjSet P)` over the feasible fixed-year subproblems
`P(j)`. -/
theorem sInf_epigraphObjSet_eq_sInf_fixedCapExProblemValue
    {P : NwaPlanningProblem A T ι Inv Op} (hbdd : BddBelow (epigraphObjSet P)) :
    sInf (epigraphObjSet P) =
      sInf ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) := by
  by_cases hne : (epigraphObjSet P).Nonempty
  · have hneYears : (fixedCapExFeasibleYears P).Nonempty := by
      rcases hne with ⟨_, φ, x, lp, δ, hfeas, rfl⟩
      exact ⟨δ, hfeas.2.2.2, ⟨_, φ, x, lp, hfeas, rfl⟩⟩
    have hbddSub := (bddBelow_epigraphObjSet_iff_forall P).mp hbdd
    have hle1 : sInf (epigraphObjSet P) ≤
        sInf ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) := by
      refine le_csInf (hneYears.image _) ?_
      rintro _ ⟨j, hj, rfl⟩
      exact csInf_le_csInf hbdd hj.2 fun _ ⟨φ, x, lp, hfeas, hv⟩ ↦ ⟨φ, x, lp, j, hfeas, hv⟩
    have hle2 : sInf ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) ≤
        sInf (epigraphObjSet P) := by
      refine le_csInf hne ?_
      rintro _ ⟨φ, x, lp, j, hfeas, rfl⟩
      have hj : j ∈ fixedCapExFeasibleYears P :=
        ⟨hfeas.2.2.2, ⟨_, φ, x, lp, hfeas, rfl⟩⟩
      have hbddImg : BddBelow ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) :=
        ((finite_fixedCapExFeasibleYears P).image _).bddBelow
      exact (csInf_le hbddImg ⟨j, hj, rfl⟩).trans
        (fixedCapExProblemValue_le_of_feasible (hbddSub j hj) hfeas)
    exact le_antisymm hle1 hle2
  · have hEmptyEpi : epigraphObjSet P = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hEmptyYears : fixedCapExFeasibleYears P = ∅ := by
      ext j
      simp only [mem_fixedCapExFeasibleYears_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro _ ⟨_, φ, x, lp, hfeas, rfl⟩
      exact hne ⟨_, φ, x, lp, j, hfeas, rfl⟩
    rw [hEmptyEpi, hEmptyYears, Set.image_empty]

/-- Existence of a minimizer year `j* ∈ fixedCapExFeasibleYears P` whenever the problem is
feasible. -/
theorem exists_isMinOn_fixedCapExFeasibleYears {P : NwaPlanningProblem A T ι Inv Op}
    (hne : (fixedCapExFeasibleYears P).Nonempty) :
    ∃ j ∈ fixedCapExFeasibleYears P,
      IsMinOn (fixedCapExProblemValue P) (fixedCapExFeasibleYears P) j := by
  classical
  let S : Finset ℕ := (Finset.range (A + 1)).filter (· ∈ fixedCapExFeasibleYears P)
  have hS : S.Nonempty := by
    rcases hne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj.1), hj⟩⟩
  obtain ⟨j₀, hj₀S, hj₀min⟩ := Finset.exists_min_image S (fixedCapExProblemValue P) hS
  refine ⟨j₀, (Finset.mem_filter.mp hj₀S).2, fun j hj ↦ ?_⟩
  exact hj₀min j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj.1), hj⟩)

/-- Sequential prefix scan over `j, ..., A`, updating the running minimum while `P(j)` is feasible
and stopping at the first infeasible `j`. -/
noncomputable def seqScanLoop (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ)
    (acc : Option ℝ) : ℝ :=
  let _ := Classical.propDecidable (j ∈ fixedCapExFeasibleYears P)
  if j ≤ A then
    if j ∈ fixedCapExFeasibleYears P then
      let v := fixedCapExProblemValue P j
      let acc' := match acc with
        | none => some v
        | some b => some (min b v)
      seqScanLoop P (j + 1) acc'
    else
      acc.getD 0
  else
    acc.getD 0
termination_by A + 1 - j

/-- Value returned by sequentially solving `P(j)` for `j = 0, ..., A`, stopping at the first
infeasible expansion year. -/
noncomputable def seqScanMinValue (P : NwaPlanningProblem A T ι Inv Op) : ℝ :=
  seqScanLoop P 0 none

lemma seqScanMinValue_def (P : NwaPlanningProblem A T ι Inv Op) :
    seqScanMinValue P = seqScanLoop P 0 none :=
  rfl

private lemma sInf_fixedCapEx_eq_of_prefix_min (P : NwaPlanningProblem A T ι Inv Op) {j : ℕ}
    {b : ℝ} (hprev : ∀ m < j, m ∈ fixedCapExFeasibleYears P)
    (hle : ∀ m < j, b ≤ fixedCapExProblemValue P m)
    (hatt : ∃ m < j, fixedCapExProblemValue P m = b)
    (hupper : ∀ m ∈ fixedCapExFeasibleYears P, m < j) :
    b = sInf ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) := by
  rcases hatt with ⟨m0, hm0lt, hm0eq⟩
  have hm0feas : m0 ∈ fixedCapExFeasibleYears P := hprev m0 hm0lt
  have h1 : sInf ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) ≤ b := by
    have hbdd : BddBelow ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) :=
      ((finite_fixedCapExFeasibleYears P).image _).bddBelow
    simpa [hm0eq] using csInf_le hbdd ⟨m0, hm0feas, rfl⟩
  have h2 : b ≤ sInf ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) := by
    refine le_csInf ⟨b, m0, hm0feas, hm0eq⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    exact hle m (hupper m hm)
  exact le_antisymm h2 h1

private lemma seqScanLoop_invariant (P : NwaPlanningProblem A T ι Inv Op) :
    ∀ k j (b : ℝ), A + 1 - j = k → 0 < j →
      (∀ m < j, m ∈ fixedCapExFeasibleYears P) →
      (∀ m < j, b ≤ fixedCapExProblemValue P m) →
      (∃ m < j, fixedCapExProblemValue P m = b) →
        seqScanLoop P j (some b) =
          sInf ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) := by
  intro k
  induction k with
  | zero =>
    intro j b hk _ hprev hmin hatt
    have hAj : A < j := by omega
    rw [seqScanLoop]
    split_ifs with hjA
    · exfalso; omega
    · exfalso; omega
    · dsimp [Option.getD]
      exact sInf_fixedCapEx_eq_of_prefix_min P hprev hmin hatt fun m hm ↦ lt_of_le_of_lt hm.1 hAj
  | succ k ih =>
    intro j b hk _ hprev hle hatt
    rw [seqScanLoop]
    split_ifs with hjA hjfeas
    · dsimp only
      have hprev' : ∀ m < j + 1, m ∈ fixedCapExFeasibleYears P := fun m hm ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hprev m hlt
        · exact hjfeas
      have hle' : ∀ m < j + 1,
          min b (fixedCapExProblemValue P j) ≤ fixedCapExProblemValue P m := fun m hm ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact (min_le_left _ _).trans (hle m hlt)
        · exact min_le_right _ _
      have hatt' : ∃ m < j + 1,
          fixedCapExProblemValue P m = min b (fixedCapExProblemValue P j) := by
        rcases le_total b (fixedCapExProblemValue P j) with hbj | hjb
        · rw [min_eq_left hbj]
          rcases hatt with ⟨m0, hm0, hm0eq⟩
          exact ⟨m0, hm0.trans (Nat.lt_succ_self j), hm0eq⟩
        · rw [min_eq_right hjb]
          exact ⟨j, Nat.lt_succ_self j, rfl⟩
      exact ih (j + 1) (min b (fixedCapExProblemValue P j)) (by omega) (Nat.succ_pos j)
        hprev' hle' hatt'
    · dsimp [Option.getD]
      refine sInf_fixedCapEx_eq_of_prefix_min P hprev hle hatt fun m hm ↦ ?_
      by_contra! hjm
      exact hjfeas (fixedCapEx_feasible_prefix hjm hm)
    · dsimp [Option.getD]
      have hAj : A < j := lt_of_not_ge hjA
      exact sInf_fixedCapEx_eq_of_prefix_min P hprev hle hatt fun m hm ↦ lt_of_le_of_lt hm.1 hAj

/-- Unconditional exactness of `seqScanMinValue`: whenever the planning problem is feasible and
bounded below, `seqScanMinValue P = sInf (epigraphObjSet P)`. -/
theorem seqScanMinValue_eq_sInf {P : NwaPlanningProblem A T ι Inv Op}
    (hfeas : ∃ φ x, IsOrigFeasible P φ x) (hbdd : BddBelow (epigraphObjSet P)) :
    seqScanMinValue P = sInf (epigraphObjSet P) := by
  have h0 : 0 ∈ fixedCapExFeasibleYears P := (zero_mem_fixedCapExFeasibleYears_iff P).mpr hfeas
  rw [sInf_epigraphObjSet_eq_sInf_fixedCapExProblemValue hbdd, seqScanMinValue_def, seqScanLoop]
  split_ifs
  · dsimp only
    exact seqScanLoop_invariant P A 1 (fixedCapExProblemValue P 0) rfl Nat.one_pos
      (fun m hm ↦ by have hm0 : m = 0 := (by omega); subst hm0; exact h0)
      (fun m hm ↦ by have hm0 : m = 0 := (by omega); subst hm0; exact le_rfl)
      ⟨0, Nat.one_pos, rfl⟩
  · exfalso; omega

/-- Discrete unimodality predicate on `f : ℕ → ℝ` over `{0, ..., J}`: there exists a minimizer
`j₀ ≤ J` such that `f` is antitone on `{0, ..., j₀}` and monotone on `{j₀, ..., J}`. -/
def IsDiscreteUnimodalOn (f : ℕ → ℝ) (J : ℕ) : Prop :=
  ∃ j₀ ≤ J, (∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ j₀ → f j₂ ≤ f j₁) ∧
    (∀ j₁ j₂, j₀ ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ J → f j₁ ≤ f j₂)

lemma isDiscreteUnimodalOn_def (f : ℕ → ℝ) (J : ℕ) :
    IsDiscreteUnimodalOn f J ↔
      ∃ j₀ ≤ J, (∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ j₀ → f j₂ ≤ f j₁) ∧
        (∀ j₁ j₂, j₀ ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ J → f j₁ ≤ f j₂) :=
  Iff.rfl

@[simp, grind =]
lemma isDiscreteUnimodalOn_iff {f : ℕ → ℝ} {J : ℕ} :
    IsDiscreteUnimodalOn f J ↔
      ∃ j₀ ≤ J, (∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ j₀ → f j₂ ≤ f j₁) ∧
        (∀ j₁ j₂, j₀ ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ J → f j₁ ≤ f j₂) :=
  Iff.rfl

/-- Congruence of `IsDiscreteUnimodalOn` on `{0, ..., J}`. -/
theorem IsDiscreteUnimodalOn.congr {f₁ f₂ : ℕ → ℝ} {J : ℕ} (h : IsDiscreteUnimodalOn f₁ J)
    (heq : ∀ j ≤ J, f₁ j = f₂ j) : IsDiscreteUnimodalOn f₂ J := by
  rcases h with ⟨j₀, hj₀, hanti, hmono⟩
  refine ⟨j₀, hj₀, fun j₁ j₂ h₁₂ h₂₀ ↦ ?_, fun j₁ j₂ h₀₁ h₁₂ h₂J ↦ ?_⟩
  · rw [← heq j₂ (h₂₀.trans hj₀), ← heq j₁ ((h₁₂.trans h₂₀).trans hj₀)]
    exact hanti j₁ j₂ h₁₂ h₂₀
  · rw [← heq j₁ (h₁₂.trans h₂J), ← heq j₂ h₂J]
    exact hmono j₁ j₂ h₀₁ h₁₂ h₂J

/-- Every discrete unimodal function on `{0, ..., J}` attains its global minimum at its unimodal
turning point `j₀ ≤ J`. -/
theorem IsDiscreteUnimodalOn.exists_isMinOn {f : ℕ → ℝ} {J : ℕ} (h : IsDiscreteUnimodalOn f J) :
    ∃ j₀ ≤ J, ∀ j ≤ J, f j₀ ≤ f j := by
  rcases h with ⟨j₀, hj₀, hanti, hmono⟩
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  rcases le_total j j₀ with hle | hle
  · exact hanti j j₀ hle le_rfl
  · exact hmono j₀ j le_rfl hle hj

/-- Bridge from continuous real unimodality `Optimization.IsUnimodalMinOn` on `[0, J]` to
discrete unimodality `IsDiscreteUnimodalOn` over `{0, ..., J}`. -/
theorem isDiscreteUnimodalOn_natCast_of_isUnimodalMinOn {g : ℝ → ℝ} {J : ℕ} {x₀ : ℝ}
    (h : Optimization.IsUnimodalMinOn g 0 (J : ℝ) x₀) :
    IsDiscreteUnimodalOn (fun j : ℕ ↦ g (j : ℝ)) J := by
  let k : ℕ := ⌊x₀⌋₊
  have hk_le_x₀ : (k : ℝ) ≤ x₀ := Nat.floor_le h.le_left
  have hx₀_lt_k1 : x₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one x₀
  have hk_le_J : k ≤ J := Nat.floor_le_of_le h.le_right
  have hanti_floor : ∀ a b, a ≤ b → b ≤ k → g (b : ℝ) ≤ g (a : ℝ) := fun a b hab hbk ↦
    h.antitoneOn ⟨Nat.cast_nonneg a, (Nat.cast_le.mpr (hab.trans hbk)).trans hk_le_x₀⟩
      ⟨Nat.cast_nonneg b, (Nat.cast_le.mpr hbk).trans hk_le_x₀⟩ (Nat.cast_le.mpr hab)
  have hmono_ceil : ∀ a b, k + 1 ≤ a → a ≤ b → b ≤ J → g (a : ℝ) ≤ g (b : ℝ) := by
    intro a b hka hab hbJ
    have hx₀a : x₀ ≤ (a : ℝ) := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      exact hx₀_lt_k1.le.trans (hcast ▸ Nat.cast_le.mpr hka)
    exact h.monotoneOn ⟨hx₀a, Nat.cast_le.mpr (hab.trans hbJ)⟩
      ⟨hx₀a.trans (Nat.cast_le.mpr hab), Nat.cast_le.mpr hbJ⟩ (Nat.cast_le.mpr hab)
  rcases eq_or_lt_of_le hk_le_J with rfl | hk_lt
  · exact ⟨k, le_rfl, hanti_floor, fun j₁ j₂ h₁ h₂ h₃ ↦ by
      have heq : j₁ = j₂ := by omega
      subst heq; exact le_rfl⟩
  · have hk1_le_J : k + 1 ≤ J := hk_lt
    rcases le_total (g ((k + 1 : ℕ) : ℝ)) (g (k : ℝ)) with hk1_le | hk_le
    · refine ⟨k + 1, hk1_le_J, fun j₁ j₂ h₁₂ h₂k1 ↦ ?_, hmono_ceil⟩
      rcases eq_or_lt_of_le h₂k1 with rfl | hj₂_lt
      · rcases eq_or_lt_of_le h₁₂ with rfl | hj₁_lt
        · exact le_rfl
        · exact hk1_le.trans (hanti_floor j₁ k (Nat.lt_succ_iff.mp hj₁_lt) le_rfl)
      · exact hanti_floor j₁ j₂ h₁₂ (Nat.lt_succ_iff.mp hj₂_lt)
    · refine ⟨k, hk_le_J, hanti_floor, fun j₁ j₂ hk₁ h₁₂ h₂J ↦ ?_⟩
      rcases eq_or_lt_of_le hk₁ with rfl | hk_lt₁
      · rcases eq_or_lt_of_le h₁₂ with rfl | hk_lt₂
        · exact le_rfl
        · exact hk_le.trans (hmono_ceil (k + 1) j₂ le_rfl (Nat.succ_le_of_lt hk_lt₂) h₂J)
      · exact hmono_ceil j₁ j₂ hk_lt₁ h₁₂ h₂J

/-- Auxiliary loop for the sequential early-stopping procedure scanning `j = 0, ..., A`: stops
immediately if `P(j)` is infeasible or if `0 < j ∧ P(j - 1) < P(j)`, returning `P(j - 1)` in
both cases, or `P(A)` if `j = A` is reached without stopping. -/
noncomputable def alg1EarlyStopAux (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) : ℝ :=
  let _ := Classical.propDecidable (j ∈ fixedCapExFeasibleYears P)
  let _ := Classical.propDecidable
    (0 < j ∧ fixedCapExProblemValue P (j - 1) < fixedCapExProblemValue P j)
  if j ≤ A then
    if j ∈ fixedCapExFeasibleYears P then
      if 0 < j ∧ fixedCapExProblemValue P (j - 1) < fixedCapExProblemValue P j then
        fixedCapExProblemValue P (j - 1)
      else if j = A then
        fixedCapExProblemValue P j
      else
        alg1EarlyStopAux P (j + 1)
    else
      if 0 < j then fixedCapExProblemValue P (j - 1) else 0
  else
    0
termination_by A + 1 - j

/-- Objective value computed by the sequential early-stopping procedure. -/
noncomputable def alg1EarlyStopValue (P : NwaPlanningProblem A T ι Inv Op) : ℝ :=
  alg1EarlyStopAux P 0

lemma alg1EarlyStopValue_def (P : NwaPlanningProblem A T ι Inv Op) :
    alg1EarlyStopValue P = alg1EarlyStopAux P 0 :=
  rfl

private lemma alg1_flat_eq {f : ℕ → ℝ} {J j₀ j : ℕ} (hj₀j : j₀ ≤ j) (hjJ : j ≤ J)
    (hmono : ∀ j₁ j₂, j₀ ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ J → f j₁ ≤ f j₂)
    (hdisj : j = j₀ ∨ f (j - 1) = f j₀)
    (hnostop : ¬ (0 < j ∧ f (j - 1) < f j)) : f j = f j₀ := by
  rcases hdisj with rfl | heq
  · rfl
  · by_cases hjj₀ : j = j₀
    · subst hjj₀; rfl
    · have hjpos : 0 < j := by omega
      have hle1 : f (j - 1) ≤ f j := hmono (j - 1) j (by omega) (Nat.sub_le j 1) hjJ
      have hle2 : f j ≤ f (j - 1) := by by_contra! hlt; exact hnostop ⟨hjpos, hlt⟩
      linarith

private lemma alg1EarlyStopAux_right (P : NwaPlanningProblem A T ι Inv Op) {J j₀ : ℕ}
    (hJ : ∀ j, j ∈ fixedCapExFeasibleYears P ↔ j ≤ J) (hj₀ : j₀ ≤ J)
    (hanti : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ j₀ →
      fixedCapExProblemValue P j₂ ≤ fixedCapExProblemValue P j₁)
    (hmono : ∀ j₁ j₂, j₀ ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ J →
      fixedCapExProblemValue P j₁ ≤ fixedCapExProblemValue P j₂) :
    ∀ k j, J - j = k → j₀ ≤ j → j ≤ J →
      (j = j₀ ∨ fixedCapExProblemValue P (j - 1) = fixedCapExProblemValue P j₀) →
        alg1EarlyStopAux P j = fixedCapExProblemValue P j₀ := by
  have hJA : J ≤ A := ((hJ J).mpr le_rfl).1
  intro k
  induction k with
  | zero =>
    intro j hk hj₀j hjJ hdisj
    have hj_eq_J : j = J := by omega
    subst j
    have hjfeas : J ∈ fixedCapExFeasibleYears P := (hJ J).mpr le_rfl
    rw [alg1EarlyStopAux]
    split_ifs with hstop hJAeq
    · rcases hdisj with rfl | heq
      · exfalso; linarith [hanti (J - 1) J (Nat.sub_le J 1) le_rfl, hstop.2]
      · exact heq
    · exact alg1_flat_eq hj₀j le_rfl hmono hdisj hstop
    · rw [alg1EarlyStopAux]
      have hJ1A : J + 1 ≤ A := by omega
      have hJ1nfeas : J + 1 ∉ fixedCapExFeasibleYears P := by rw [hJ]; omega
      have hvalJ := alg1_flat_eq hj₀j le_rfl hmono hdisj hstop
      split_ifs <;> first | (exfalso; omega) | simpa using hvalJ
  | succ k ih =>
    intro j hk hj₀j hjJ hdisj
    have hj_lt_J : j < J := by omega
    have hjA : j ≤ A := hjJ.trans hJA
    have hj_ne_A : j ≠ A := by omega
    have hjfeas : j ∈ fixedCapExFeasibleYears P := (hJ j).mpr hjJ
    rw [alg1EarlyStopAux]
    split_ifs with hstop
    · rcases hdisj with rfl | heq
      · exfalso; linarith [hanti (j - 1) j (Nat.sub_le j 1) le_rfl, hstop.2]
      · exact heq
    · have hvalj := alg1_flat_eq hj₀j hjJ hmono hdisj hstop
      exact ih (j + 1) (by omega) (by omega) (by omega) (Or.inr (by simpa using hvalj))

private lemma alg1EarlyStopAux_left (P : NwaPlanningProblem A T ι Inv Op) {J j₀ : ℕ}
    (hJ : ∀ j, j ∈ fixedCapExFeasibleYears P ↔ j ≤ J) (hj₀ : j₀ ≤ J)
    (hanti : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ j₀ →
      fixedCapExProblemValue P j₂ ≤ fixedCapExProblemValue P j₁)
    (hmono : ∀ j₁ j₂, j₀ ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ J →
      fixedCapExProblemValue P j₁ ≤ fixedCapExProblemValue P j₂) :
    ∀ k j, j₀ - j = k → j ≤ j₀ → alg1EarlyStopAux P j = fixedCapExProblemValue P j₀ := by
  have hJA : J ≤ A := ((hJ J).mpr le_rfl).1
  intro k
  induction k with
  | zero =>
    intro j hk hjj₀
    have hj_eq : j = j₀ := by omega
    subst j
    exact alg1EarlyStopAux_right P hJ hj₀ hanti hmono (J - j₀) j₀ rfl le_rfl hj₀ (Or.inl rfl)
  | succ k ih =>
    intro j hk hjj₀
    have hj_lt_j₀ : j < j₀ := by omega
    have hjJ : j ≤ J := hj_lt_j₀.le.trans hj₀
    have hjA : j ≤ A := hjJ.trans hJA
    have hj_ne_A : j ≠ A := by omega
    have hjfeas : j ∈ fixedCapExFeasibleYears P := (hJ j).mpr hjJ
    have hnostop : ¬ (0 < j ∧ fixedCapExProblemValue P (j - 1) < fixedCapExProblemValue P j) := by
      rintro ⟨_, hlt⟩
      linarith [hanti (j - 1) j (Nat.sub_le j 1) hj_lt_j₀.le]
    rw [alg1EarlyStopAux]
    split_ifs
    exact ih (j + 1) (by omega) hj_lt_j₀

/-- Exactness of the sequential early-stopping procedure under discrete unimodality: whenever
`fixedCapExFeasibleYears P = {0, ..., J}` and `fixedCapExProblemValue P` is unimodal on `{0, ...,
J}`, `alg1EarlyStopValue P = sInf (epigraphObjSet P)`. -/
theorem alg1EarlyStopValue_eq_sInf {P : NwaPlanningProblem A T ι Inv Op}
    (hbdd : BddBelow (epigraphObjSet P)) {J : ℕ}
    (hJ : ∀ j, j ∈ fixedCapExFeasibleYears P ↔ j ≤ J)
    (hunim : IsDiscreteUnimodalOn (fixedCapExProblemValue P) J) :
    alg1EarlyStopValue P = sInf (epigraphObjSet P) := by
  rcases hunim with ⟨j₀, hj₀, hanti, hmono⟩
  have hAlg : alg1EarlyStopValue P = fixedCapExProblemValue P j₀ := by
    rw [alg1EarlyStopValue_def]
    exact alg1EarlyStopAux_left P hJ hj₀ hanti hmono j₀ 0 (Nat.sub_zero j₀) (Nat.zero_le j₀)
  have hLeast :
      IsLeast ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P)
        (fixedCapExProblemValue P j₀) := by
    refine ⟨⟨j₀, (hJ j₀).mpr hj₀, rfl⟩, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    rcases le_total j j₀ with hle | hle
    · exact hanti j j₀ hle le_rfl
    · exact hmono j₀ j le_rfl hle ((hJ j).mp hj)
  rw [hAlg, sInf_epigraphObjSet_eq_sInf_fixedCapExProblemValue hbdd, hLeast.csInf_eq]

private lemma twoYearFourTech_totalLoad_eq (x : ∀ k, FourTechOp 2 1 k) (a : Fin 2) :
    (twoYearFourTechProblem 14).totalLoad x a 0 =
      (if a = 0 then 65 else 55) + (- (x .ee : Fin 2 → Fin 1 → ℝ) a 0 +
        - (x .pv : Fin 2 → Fin 1 → ℝ) a 0 +
        (0 * (x .dr : Fin 2 → Fin 1 → ℝ) a 0 - (x .dr : Fin 2 → Fin 1 → ℝ) a 0) +
        ((x .es : EsOp 2 1).charge a 0 - (x .es : EsOp 2 1).discharge a 0)) := by
  let xEe : Fin 2 → Fin 1 → ℝ := x .ee; let xPv : Fin 2 → Fin 1 → ℝ := x .pv
  let xDr : Fin 2 → Fin 1 → ℝ := x .dr; let xEs : EsOp 2 1 := x .es
  rw [NwaPlanningProblem.totalLoad_apply, sum_nwaKind_local]
  change (if a = 0 then 65 else 55) + (eeLoad xEe a 0 + pvLoad xPv a 0 +
    drLoad ⟨0, 0, 0⟩ xDr a 0 + esLoad xEs a 0) = _
  rw [eeLoad_apply, pvLoad_apply, drLoad_apply, esLoad_apply]
  dsimp only [xEe, xPv, xDr, xEs]; simp

private lemma twoYearFourTech_epigraphObj_eq (φ : ∀ k, FourTechInv 1 k)
    (x : ∀ k, FourTechOp 2 1 k) (lp : Fin 2 → ℝ) (j : ℕ) :
    epigraphObj (twoYearFourTechProblem 14) φ x lp j =
      14 * pvCapVal φ + (lp 0 + lp 1) + 100 / (2 : ℝ) ^ j := by
  let phiEe : Fin 1 → ℝ := φ .ee; let phiPv : ℝ := φ .pv
  let phiDr : ℝ := φ .dr; let phiEs : ℝ := φ .es
  rw [epigraphObj_apply, sum_nwaKind_local]
  change ((0 + eeInvCost ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0⟩ phiEe) +
    (0 + pvInvCost ⟨10, fun _ _ ↦ 1, 14⟩ phiPv) + (0 + drInvCost ⟨0, 0, 0⟩ phiDr) +
    (0 + esInvCost ⟨0, 1, 1, 1, 0, 1, 0⟩ phiEs)) +
    ∑ a : Fin 2, lp a + capExPresentCost 100 1 j = _
  rw [eeInvCost_apply, pvInvCost_apply, drInvCost_apply, esInvCost_apply]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_two,
    Fin.isValue, capExPresentCost_apply]
  change 14 * phiPv + (lp 0 + lp 1) + 100 / (1 + 1 : ℝ) ^ j = _; norm_num; rfl

private lemma twoYearFourTech_feasible_reduce (j : ℕ) {φ : ∀ k, FourTechInv 1 k}
    {x : ∀ k, FourTechOp 2 1 k} {lp : Fin 2 → ℝ}
    (hfeas : IsFixedCapExFeasible (twoYearFourTechProblem 14) j φ x lp) :
    0 ≤ pvCapVal φ ∧ pvCapVal φ ≤ 10 ∧ 65 - pvCapVal φ ≤ lp 0 ∧ 55 - pvCapVal φ ≤ lp 1 ∧
      (0 < j → 5 ≤ pvCapVal φ) ∧
      12 * pvCapVal φ + 120 + 100 / (2 : ℝ) ^ j ≤
        epigraphObj (twoYearFourTechProblem 14) φ x lp j := by
  let cap : ℝ := pvCapVal φ; let phiEe : Fin 1 → ℝ := φ .ee
  let phiDr : ℝ := φ .dr; let phiEs : ℝ := φ .es
  let xEe : Fin 2 → Fin 1 → ℝ := x .ee; let xPv : Fin 2 → Fin 1 → ℝ := x .pv
  let xDr : Fin 2 → Fin 1 → ℝ := x .dr; let xEs : EsOp 2 1 := x .es
  have hEE := hfeas.1 .ee; have hPV := hfeas.1 .pv
  have hDR := hfeas.1 .dr; have hES := hfeas.1 .es
  have hEps : ∀ b : Fin 1, phiEe b = 0 := fun b ↦ le_antisymm (hEE.1 b).2 (hEE.1 b).1
  have hxEE : ∀ a : Fin 2, xEe a 0 = 0 := fun a ↦ by
    simpa [twoYearFourTechProblem, twoYearTech, hEps] using hEE.2 a 0
  have hPVcap : 0 ≤ cap ∧ cap ≤ 10 := hPV.1
  have hxPV : ∀ a : Fin 2, xPv a 0 = cap := fun a ↦ by
    have hg := hPV.2 a 0; change xPv a 0 = 1 * cap at hg; linarith
  have hDR0 : phiDr = 0 := le_antisymm hDR.1.2 hDR.1.1
  have hxDR : ∀ a : Fin 2, xDr a 0 = 0 := fun a ↦ by
    have hr := hDR.2 a 0; change 0 ≤ xDr a 0 ∧ xDr a 0 ≤ phiDr at hr; linarith
  have hES0 : phiEs = 0 := le_antisymm hES.1.2 hES.1.1
  have hxEScap : ∀ a : Fin 2, xEs.capYear a = 0 := fun a ↦ by
    have hc := hES.2.2.2.1 a
    change xEs.capYear a = phiEs - 0 * ∑ k : Fin 2 with k.1 < a.1,
      ∑ t : Fin 1, (xEs.charge k t + xEs.discharge k t) at hc
    simp only [zero_mul, sub_zero, hES0] at hc; exact hc
  have hxES : ∀ a : Fin 2, xEs.charge a 0 = 0 ∧ xEs.discharge a 0 = 0 := fun a ↦ by
    have hb := (hES.2.2.2.2 a 0).2
    change (0 ≤ xEs.charge a 0 ∧ xEs.charge a 0 ≤ xEs.capYear a / 1) ∧
      (0 ≤ xEs.discharge a 0 ∧ xEs.discharge a 0 ≤ xEs.capYear a / 1) at hb
    rw [hxEScap a, zero_div] at hb
    exact ⟨le_antisymm hb.1.2 hb.1.1, le_antisymm hb.2.2 hb.2.1⟩
  have hl0 : 65 - cap ≤ lp 0 := by
    have h := hfeas.2.1 0 0; rw [twoYearFourTech_totalLoad_eq] at h
    have h00 := hxES 0; have he := hxEE 0; have hp := hxPV 0; have hd := hxDR 0
    change 65 + (-xEe 0 0 + -xPv 0 0 + (0 * xDr 0 0 - xDr 0 0) +
      (xEs.charge 0 0 - xEs.discharge 0 0)) ≤ lp 0 at h; linarith
  have hl1 : 55 - cap ≤ lp 1 := by
    have h := hfeas.2.1 1 0; rw [twoYearFourTech_totalLoad_eq] at h
    have h10 := hxES 1; have he := hxEE 1; have hp := hxPV 1; have hd := hxDR 1
    change 55 + (-xEe 1 0 + -xPv 1 0 + (0 * xDr 1 0 - xDr 1 0) +
      (xEs.charge 1 0 - xEs.discharge 1 0)) ≤ lp 1 at h; linarith
  refine ⟨hPVcap.1, hPVcap.2, hl0, hl1, fun hj ↦ ?_, ?_⟩
  · have hlim := hfeas.2.2.1 0 hj; change lp 0 ≤ 60 at hlim; linarith
  · rw [twoYearFourTech_epigraphObj_eq]; linarith

private lemma twoYearFourTech_val (j : ℕ) (hj : j ≤ 2) :
    fixedCapExProblemValue (twoYearFourTechProblem 14) j =
      if j = 0 then 220 else if j = 1 then 230 else 205 := by
  let capStar : ℝ := if j = 0 then 0 else 5
  let lpStar : Fin 2 → ℝ := fun a ↦ if a = 0 then 65 - capStar else 55 - capStar
  have hcapStar : 0 ≤ capStar ∧ capStar ≤ 10 := by dsimp [capStar]; split_ifs <;> norm_num
  have hfeasStar : IsFixedCapExFeasible (twoYearFourTechProblem 14) j
      (twoYearFourTechPhi capStar) (twoYearFourTechX capStar) lpStar := by
    refine ⟨twoYearFourTech_origFeasible_pvCap 14 capStar hcapStar.1 hcapStar.2,
      fun a t ↦ ?_, fun a ha ↦ ?_, hj⟩
    · rw [twoYearFourTech_totalLoad_pvCap]
    · fin_cases a
      · simp only [lpStar, capStar, twoYearFourTechProblem]; split_ifs <;> norm_num at *; omega
      · simp only [lpStar, capStar, twoYearFourTechProblem]; split_ifs <;> norm_num at *
  have hObj : epigraphObj (twoYearFourTechProblem 14)
      (twoYearFourTechPhi capStar) (twoYearFourTechX capStar) lpStar j =
      if j = 0 then 220 else if j = 1 then 230 else 205 := by
    rw [twoYearFourTech_epigraphObj_eq]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      · simp [twoYearFourTechPhi, lpStar, capStar]; norm_num
  have hLeast : IsLeast (fixedCapExObjSet (twoYearFourTechProblem 14) j)
      (if j = 0 then 220 else if j = 1 then 230 else 205) := by
    refine ⟨⟨twoYearFourTechPhi capStar, twoYearFourTechX capStar, lpStar, hfeasStar, hObj⟩, ?_⟩
    rintro v ⟨φ', x', lp', hfeas', hv⟩; rw [← hv]
    obtain ⟨h0, _, _, _, h5, hlb⟩ := twoYearFourTech_feasible_reduce j hfeas'
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact (by norm_num; linarith : (220 : ℝ) ≤ 12 * pvCapVal φ' + 120 + 100 / 2 ^ 0).trans hlb
    · have h5' := h5 Nat.one_pos
      exact (by norm_num; linarith : (230 : ℝ) ≤ 12 * pvCapVal φ' + 120 + 100 / 2 ^ 1).trans hlb
    · have h5' := h5 (by decide)
      exact (by norm_num; linarith : (205 : ℝ) ≤ 12 * pvCapVal φ' + 120 + 100 / 2 ^ 2).trans hlb
  exact hLeast.csInf_eq

/-- Sharpness witness for `alg1EarlyStopValue_eq_sInf`: even when every technology satisfies
`IsConvexNwaTech`, every cost is convex, `0 < capExCost`, `0 < discountRate`, and `peakCost` is
strictly monotone, `j ↦ fixedCapExProblemValue P j` need not be unimodal, and sequential early
stopping can terminate at a strictly suboptimal value (`220` instead of `205`). -/
theorem exists_alg1EarlyStopValue_ne_sInf :
    ∃ (P : NwaPlanningProblem 2 1 NwaKind (FourTechInv 1) (FourTechOp 2 1)),
      (∀ k, IsConvexNwaTech (P.tech k)) ∧
      (∀ k, ConvexOn ℝ Set.univ (P.opCost k)) ∧
      ConvexOn ℝ Set.univ P.peakCost ∧
      0 < P.capExCost ∧ 0 < P.discountRate ∧ StrictMono P.peakCost ∧
      (∀ j, j ∈ fixedCapExFeasibleYears P ↔ j ≤ 2) ∧
      BddBelow (epigraphObjSet P) ∧
      ¬ IsDiscreteUnimodalOn (fixedCapExProblemValue P) 2 ∧
      alg1EarlyStopValue P ≠ sInf (epigraphObjSet P) := by
  let P := twoYearFourTechProblem 14
  have hPeakConv : ConvexOn ℝ Set.univ P.peakCost := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
    simp only [P, twoYearFourTechProblem, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.isValue]; linarith
  have hFeasYears : ∀ j, j ∈ fixedCapExFeasibleYears P ↔ j ≤ 2 := by
    intro j
    refine ⟨fun hj ↦ hj.1, fun hj ↦ ⟨hj, ?_⟩⟩
    let lp : Fin 2 → ℝ := fun a ↦ if a = 0 then 60 else 50
    refine ⟨epigraphObj P (twoYearFourTechPhi 5) (twoYearFourTechX 5) lp j,
      twoYearFourTechPhi 5, twoYearFourTechX 5, lp,
      ⟨twoYearFourTech_origFeasible_pvCap 14 5 (by norm_num) (by norm_num),
        fun a t ↦ ?_, fun a _ ↦ ?_, hj⟩, rfl⟩
    · rw [show P = twoYearFourTechProblem 14 from rfl, twoYearFourTech_totalLoad_pvCap]
      fin_cases a <;> simp [lp] <;> norm_num
    · fin_cases a
      · simp [lp, P, twoYearFourTechProblem]
      · simp only [lp, P, twoYearFourTechProblem]; norm_num
  have hBdd : BddBelow (epigraphObjSet P) := by
    refine ⟨205, ?_⟩
    rintro v ⟨φ, x, lp, j, hfeas, hv⟩; rw [← hv]
    obtain ⟨h0, _, _, _, h5, hlb⟩ := twoYearFourTech_feasible_reduce j hfeas
    have hj2 : j ≤ 2 := hfeas.2.2.2
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact (by norm_num; linarith : (205 : ℝ) ≤ 12 * pvCapVal φ + 120 + 100 / 2 ^ 0).trans hlb
    · have h5' := h5 Nat.one_pos
      exact (by norm_num; linarith : (205 : ℝ) ≤ 12 * pvCapVal φ + 120 + 100 / 2 ^ 1).trans hlb
    · have h5' := h5 (by decide)
      exact (by norm_num; linarith : (205 : ℝ) ≤ 12 * pvCapVal φ + 120 + 100 / 2 ^ 2).trans hlb
  have hv0 : fixedCapExProblemValue P 0 = 220 := by
    simpa [P] using twoYearFourTech_val 0 (by decide)
  have hv1 : fixedCapExProblemValue P 1 = 230 := by
    simpa [P] using twoYearFourTech_val 1 (by decide)
  have hv2 : fixedCapExProblemValue P 2 = 205 := by
    simpa [P] using twoYearFourTech_val 2 le_rfl
  have hsInf : sInf (epigraphObjSet P) = 205 := by
    rw [sInf_epigraphObjSet_eq_sInf_fixedCapExProblemValue hBdd]
    have hLeast : IsLeast ((fixedCapExProblemValue P) '' fixedCapExFeasibleYears P) 205 := by
      refine ⟨⟨2, (hFeasYears 2).mpr le_rfl, hv2⟩, ?_⟩
      rintro _ ⟨j, hj, rfl⟩; have hj2 : j ≤ 2 := (hFeasYears j).mp hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rw [hv0]; norm_num
      · rw [hv1]; norm_num
      · rw [hv2]
    exact hLeast.csInf_eq
  have h0 : 0 ∈ fixedCapExFeasibleYears P := (hFeasYears 0).mpr (by decide)
  have h1 : 1 ∈ fixedCapExFeasibleYears P := (hFeasYears 1).mpr (by decide)
  have hAlg : alg1EarlyStopValue P = 220 := by
    rw [alg1EarlyStopValue_def, alg1EarlyStopAux]
    split_ifs
    · exfalso; omega
    · exfalso; omega
    · rw [alg1EarlyStopAux]
      split_ifs
      · exact hv0
      · exfalso; omega
      · exfalso; apply ‹¬(0 < 0 + 1 ∧ _)›; refine ⟨Nat.one_pos, ?_⟩; rw [hv0, hv1]; norm_num
      · exfalso; omega
    · exfalso; omega
  have hNotUnim : ¬ IsDiscreteUnimodalOn (fixedCapExProblemValue P) 2 := by
    intro hunim; linarith [alg1EarlyStopValue_eq_sInf hBdd hFeasYears hunim, hAlg, hsInf]
  refine ⟨P, isConvexNwaTech_twoYearFourTechProblem 14,
    fun _ ↦ convexOn_const 0 convex_univ, hPeakConv,
    by norm_num [P, twoYearFourTechProblem], by norm_num [P, twoYearFourTechProblem],
    twoYearFourTech_peakCost_strictMono, hFeasYears, hBdd, hNotUnim,
    by rw [hAlg, hsInf]; norm_num⟩

end DecompositionAndAlg1

end SubproblemConvexityAndAlg1

end Papers.arxiv_1906_01867
