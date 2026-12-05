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

public import Papers.arxiv_1906_01867.Defs

import Mathlib.Tactic.FinCases

/-!
# Deterministic NWA Planning Problem, Epigraph Formulations, and Four-Tech Benchmark

This module defines the deterministic co-optimization planning problem over generic and concrete
distributed energy resource technologies:

1. **Deterministic NWA planning problem**: `NwaPlanningProblem`, original feasibility
   `IsOrigFeasible`, net load `NwaPlanningProblem.totalLoad`, yearly peak load
   `NwaPlanningProblem.yearlyPeakLoad`, and original objective `origObj`.
2. **Epigraph formulations and fixed-year subproblems**: discrete (`IsEpigraphFeasible`,
   `epigraphObj`) and real-exponent (`IsEpigraphRealFeasible`, `epigraphRealObj`) epigraph
   problems, fixed-expansion-year convex subproblems `P(j)` (`IsFixedCapExFeasible`,
   `fixedCapExProblemValue`, `convex_fixedCapExFeasibleSet`).
3. **Four-technology portfolio and benchmark witness**: `NwaKind`, `FourTechInv`, `FourTechOp`,
   `fourTech`, `isConvexNwaTech_fourTech`, and the joint nontrivial four-technology deferral
   benchmark `exists_nontrivial_fourTech_benchmark`.

## Main declarations

- `NwaPlanningProblem`, `NwaPlanningProblem.totalLoad`, `NwaPlanningProblem.yearlyPeakLoad`,
  `IsOrigFeasible`, `origObj`, `origObjSet`.
- `IsEpigraphFeasible`, `epigraphObj`, `IsEpigraphRealFeasible`, `epigraphRealObj`,
  `IsFixedCapExFeasible`, `fixedCapExProblemValue`, `convex_fixedCapExFeasibleSet`.
- `NwaKind`, `FourTechInv`, `FourTechOp`, `fourTech`, `isConvexNwaTech_fourTech`,
  `exists_nontrivial_fourTech_benchmark`.

## Source correspondence

Corresponds to Section IV.A (`NWAs_planning.tex`, Eq. (6)–(7)), Section III (`NWAs.tex`,
four-technology portfolio), and Section V.B / Appendix D (`Solution_technique.tex`,
`Appendices.tex`, subproblem `P(j)`).

## Formalization Notes

See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1906_01867

open scoped BigOperators

/-! ### Deterministic NWA Planning Problem and Epigraph Reformulation -/

section PlanningProblem

/-- Deterministic NWA planning problem over `A` years, `T` intervals per year, and technology
index type `ι` with heterogeneous investment and operating carriers `Inv` and `Op`. -/
@[ext]
structure NwaPlanningProblem (A T : ℕ) (ι : Type*) (Inv Op : ι → Type*) where
  /-- Indexed family of NWA technology specifications. -/
  tech : ∀ i : ι, NwaTech A T (Inv i) (Op i)
  /-- Exogenous base load `l^b_{a,t}` at year `a` and interval `t`. -/
  baseLoad : Fin A → Fin T → ℝ
  /-- Operating cost/benefit functional `C^O_i(x_i)` for technology `i`. -/
  opCost : ∀ i : ι, Op i → ℝ
  /-- Yearly peak demand charge functional `C^D(l^p)`. -/
  peakCost : (Fin A → ℝ) → ℝ
  /-- Inflation-adjusted capacity expansion cost `I`. -/
  capExCost : ℝ
  /-- Annual discount rate `ρ`. -/
  discountRate : ℝ
  /-- Pre-expansion capacity limit `\bar{l}`. -/
  peakLimit : ℝ

section WithVars

variable {A T : ℕ} {ι : Type*} {Inv Op : ι → Type*}

/-- Feasibility predicate for the original deterministic NWA planning problem. -/
def IsOrigFeasible (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) : Prop :=
  ∀ i : ι, φ i ∈ (P.tech i).invSet ∧ x i ∈ (P.tech i).opSet (φ i)

lemma isOrigFeasible_def (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) :
    IsOrigFeasible P φ x ↔ ∀ i : ι, φ i ∈ (P.tech i).invSet ∧ x i ∈ (P.tech i).opSet (φ i) :=
  Iff.rfl

@[simp, grind =] lemma isOrigFeasible_iff (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) :
    IsOrigFeasible P φ x ↔ ∀ i : ι, φ i ∈ (P.tech i).invSet ∧ x i ∈ (P.tech i).opSet (φ i) :=
  Iff.rfl

lemma isOrigFeasible_iff_mem_jointSet (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) :
    IsOrigFeasible P φ x ↔ ∀ i : ι, (φ i, x i) ∈ (P.tech i).jointSet := Iff.rfl

section WithFintype

variable [Fintype ι]

/-- Total net load at year `a` and operating period `t` given NWA operating decisions `x`. -/
def NwaPlanningProblem.totalLoad (P : NwaPlanningProblem A T ι Inv Op) (x : ∀ i, Op i)
    (a : Fin A) (t : Fin T) : ℝ :=
  P.baseLoad a t + ∑ i : ι, (P.tech i).load (x i) a t

lemma NwaPlanningProblem.totalLoad_def (P : NwaPlanningProblem A T ι Inv Op) (x : ∀ i, Op i)
    (a : Fin A) (t : Fin T) :
    P.totalLoad x a t = P.baseLoad a t + ∑ i : ι, (P.tech i).load (x i) a t := rfl

@[simp, grind =] lemma NwaPlanningProblem.totalLoad_apply (P : NwaPlanningProblem A T ι Inv Op)
    (x : ∀ i, Op i) (a : Fin A) (t : Fin T) :
    P.totalLoad x a t = P.baseLoad a t + ∑ i : ι, (P.tech i).load (x i) a t := rfl

/-- Yearly peak load `max_{t} l_{a,t}(x)` during year `a`, guarded by `hT : 0 < T`. -/
noncomputable def NwaPlanningProblem.yearlyPeakLoad (P : NwaPlanningProblem A T ι Inv Op)
    (hT : 0 < T) (x : ∀ i, Op i) (a : Fin A) : ℝ :=
  (Finset.univ.image (fun t : Fin T ↦ P.totalLoad x a t)).max'
    (Finset.Nonempty.image ⟨⟨0, hT⟩, Finset.mem_univ _⟩ _)

lemma NwaPlanningProblem.yearlyPeakLoad_def (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    (x : ∀ i, Op i) (a : Fin A) :
    P.yearlyPeakLoad hT x a =
      (Finset.univ.image (fun t : Fin T ↦ P.totalLoad x a t)).max'
        (Finset.Nonempty.image ⟨⟨0, hT⟩, Finset.mem_univ _⟩ _) := rfl

theorem NwaPlanningProblem.le_yearlyPeakLoad (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    (x : ∀ i, Op i) (a : Fin A) (t : Fin T) :
    P.totalLoad x a t ≤ P.yearlyPeakLoad hT x a :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))

theorem NwaPlanningProblem.yearlyPeakLoad_le_iff (P : NwaPlanningProblem A T ι Inv Op)
    (hT : 0 < T) (x : ∀ i, Op i) (a : Fin A) {r : ℝ} :
    P.yearlyPeakLoad hT x a ≤ r ↔ ∀ t : Fin T, P.totalLoad x a t ≤ r := by
  rw [NwaPlanningProblem.yearlyPeakLoad_def, Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

theorem NwaPlanningProblem.exists_totalLoad_eq_yearlyPeakLoad
    (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T) (x : ∀ i, Op i) (a : Fin A) :
    ∃ t : Fin T, P.totalLoad x a t = P.yearlyPeakLoad hT x a := by
  have hmem := Finset.max'_mem (Finset.univ.image (fun t : Fin T ↦ P.totalLoad x a t))
    (Finset.Nonempty.image ⟨⟨0, hT⟩, Finset.mem_univ _⟩ _)
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

/-- Objective value of the original deterministic NWA planning problem. -/
noncomputable def origObj (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) : ℝ :=
  (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
    P.peakCost (P.yearlyPeakLoad hT x) +
    presentCapEx P.capExCost P.discountRate P.peakLimit (P.yearlyPeakLoad hT x)

lemma origObj_def (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) :
    origObj P hT φ x = (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
      P.peakCost (P.yearlyPeakLoad hT x) +
      presentCapEx P.capExCost P.discountRate P.peakLimit (P.yearlyPeakLoad hT x) := rfl

@[simp, grind =] lemma origObj_apply (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) :
    origObj P hT φ x = (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
      P.peakCost (P.yearlyPeakLoad hT x) +
      presentCapEx P.capExCost P.discountRate P.peakLimit (P.yearlyPeakLoad hT x) := rfl

/-- Set of achievable objective values of the original NWA planning problem. -/
def origObjSet (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T) : Set ℝ :=
  {v | ∃ φ x, IsOrigFeasible P φ x ∧ origObj P hT φ x = v}

/-- Feasibility predicate for the discrete-expansion epigraph formulation (`δ : ℕ`). -/
def IsEpigraphFeasible (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i) (x : ∀ i, Op i)
    (lp : Fin A → ℝ) (δ : ℕ) : Prop :=
  IsOrigFeasible P φ x ∧ (∀ a t, P.totalLoad x a t ≤ lp a) ∧
    (∀ a : Fin A, a.1 < δ → lp a ≤ P.peakLimit) ∧ δ ≤ A

lemma isEpigraphFeasible_def (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) :
    IsEpigraphFeasible P φ x lp δ ↔ IsOrigFeasible P φ x ∧ (∀ a t, P.totalLoad x a t ≤ lp a) ∧
      (∀ a : Fin A, a.1 < δ → lp a ≤ P.peakLimit) ∧ δ ≤ A := Iff.rfl

@[simp, grind =] lemma isEpigraphFeasible_iff (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) :
    IsEpigraphFeasible P φ x lp δ ↔ IsOrigFeasible P φ x ∧ (∀ a t, P.totalLoad x a t ≤ lp a) ∧
      (∀ a : Fin A, a.1 < δ → lp a ≤ P.peakLimit) ∧ δ ≤ A := Iff.rfl

/-- Objective value for the discrete-expansion epigraph formulation (`δ : ℕ`). -/
noncomputable def epigraphObj (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) : ℝ :=
  (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
    P.peakCost lp + capExPresentCost P.capExCost P.discountRate δ

lemma epigraphObj_def (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i) (x : ∀ i, Op i)
    (lp : Fin A → ℝ) (δ : ℕ) :
    epigraphObj P φ x lp δ = (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
      P.peakCost lp + capExPresentCost P.capExCost P.discountRate δ := rfl

@[simp, grind =] lemma epigraphObj_apply (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) :
    epigraphObj P φ x lp δ = (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
      P.peakCost lp + capExPresentCost P.capExCost P.discountRate δ := rfl

/-- Feasibility predicate for the real-valued expansion-time epigraph formulation (`δ : ℝ`). -/
def IsEpigraphRealFeasible (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) : Prop :=
  IsOrigFeasible P φ x ∧ (∀ a t, P.totalLoad x a t ≤ lp a) ∧
    (∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ P.peakLimit) ∧ 0 ≤ δ ∧ δ ≤ A

lemma isEpigraphRealFeasible_def (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) :
    IsEpigraphRealFeasible P φ x lp δ ↔
      IsOrigFeasible P φ x ∧ (∀ a t, P.totalLoad x a t ≤ lp a) ∧
        (∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ P.peakLimit) ∧ 0 ≤ δ ∧ δ ≤ A := Iff.rfl

@[simp, grind =] lemma isEpigraphRealFeasible_iff (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) :
    IsEpigraphRealFeasible P φ x lp δ ↔
      IsOrigFeasible P φ x ∧ (∀ a t, P.totalLoad x a t ≤ lp a) ∧
        (∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ P.peakLimit) ∧ 0 ≤ δ ∧ δ ≤ A := Iff.rfl

/-- Objective value for the real-valued expansion-time epigraph formulation (`δ : ℝ`). -/
noncomputable def epigraphRealObj (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) : ℝ :=
  (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
    P.peakCost lp + capExPresentCostReal P.capExCost P.discountRate δ

lemma epigraphRealObj_def (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) :
    epigraphRealObj P φ x lp δ = (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
      P.peakCost lp + capExPresentCostReal P.capExCost P.discountRate δ := rfl

@[simp, grind =] lemma epigraphRealObj_apply (P : NwaPlanningProblem A T ι Inv Op)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℝ) :
    epigraphRealObj P φ x lp δ = (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
      P.peakCost lp + capExPresentCostReal P.capExCost P.discountRate δ := rfl

theorem isEpigraphFeasible_iff_real (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) :
    IsEpigraphFeasible P φ x lp δ ↔ IsEpigraphRealFeasible P φ x lp (δ : ℝ) := by
  simp [Nat.cast_lt, Nat.cast_le, Nat.cast_nonneg]

theorem epigraphObj_eq_real (P : NwaPlanningProblem A T ι Inv Op) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) (δ : ℕ) :
    epigraphObj P φ x lp δ = epigraphRealObj P φ x lp (δ : ℝ) := by
  simp [epigraphObj, epigraphRealObj]

theorem isEpigraphFeasible_yearlyPeakLoad (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} (hfeas : IsOrigFeasible P φ x) :
    IsEpigraphFeasible P φ x (P.yearlyPeakLoad hT x)
      (capExYear P.peakLimit (P.yearlyPeakLoad hT x)) :=
  ⟨hfeas, fun a t ↦ P.le_yearlyPeakLoad hT x a t,
    (isCapExRule_capExYear P.peakLimit (P.yearlyPeakLoad hT x)).2.1, capExYear_le _ _⟩

theorem epigraphObj_yearlyPeakLoad (P : NwaPlanningProblem A T ι Inv Op) (hT : 0 < T)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) :
    epigraphObj P φ x (P.yearlyPeakLoad hT x) (capExYear P.peakLimit (P.yearlyPeakLoad hT x)) =
      origObj P hT φ x := rfl

/-- Feasibility predicate for the fixed-expansion-year convex subproblem `P(j)` (`δ = j`). -/
def IsFixedCapExFeasible (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) : Prop :=
  IsEpigraphFeasible P φ x lp j

lemma isFixedCapExFeasible_def (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) (φ : ∀ i, Inv i)
    (x : ∀ i, Op i) (lp : Fin A → ℝ) :
    IsFixedCapExFeasible P j φ x lp ↔ IsEpigraphFeasible P φ x lp j := Iff.rfl

@[simp, grind =] lemma isFixedCapExFeasible_iff (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ)
    (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ) :
    IsFixedCapExFeasible P j φ x lp ↔ IsEpigraphFeasible P φ x lp j := Iff.rfl

theorem isFixedCapExFeasible_anti (P : NwaPlanningProblem A T ι Inv Op) {j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ}
    (h : IsFixedCapExFeasible P j₂ φ x lp) : IsFixedCapExFeasible P j₁ φ x lp :=
  ⟨h.1, h.2.1, fun a ha ↦ h.2.2.1 a (lt_of_lt_of_le ha hle), hle.trans h.2.2.2⟩

/-- Achievable objective value set of the fixed-expansion-year subproblem `P(j)`. -/
def fixedCapExObjSet (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) : Set ℝ :=
  {v | ∃ φ x lp, IsFixedCapExFeasible P j φ x lp ∧ epigraphObj P φ x lp j = v}

lemma fixedCapExObjSet_def (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    fixedCapExObjSet P j =
      {v | ∃ φ x lp, IsFixedCapExFeasible P j φ x lp ∧ epigraphObj P φ x lp j = v} := rfl

@[simp, grind =] lemma mem_fixedCapExObjSet_iff (P : NwaPlanningProblem A T ι Inv Op)
    (j : ℕ) (v : ℝ) :
    v ∈ fixedCapExObjSet P j ↔
      ∃ φ x lp, IsFixedCapExFeasible P j φ x lp ∧ epigraphObj P φ x lp j = v := Iff.rfl

/-- Optimal value `sInf (fixedCapExObjSet P j)` of the fixed-expansion-year subproblem `P(j)`. -/
noncomputable def fixedCapExProblemValue (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) : ℝ :=
  sInf (fixedCapExObjSet P j)

lemma fixedCapExProblemValue_def (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    fixedCapExProblemValue P j = sInf (fixedCapExObjSet P j) := rfl

theorem fixedCapExProblemValue_le_of_feasible {P : NwaPlanningProblem A T ι Inv Op} {j : ℕ}
    (hbdd : BddBelow (fixedCapExObjSet P j)) {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ}
    (hfeas : IsFixedCapExFeasible P j φ x lp) :
    fixedCapExProblemValue P j ≤ epigraphObj P φ x lp j :=
  csInf_le hbdd ⟨φ, x, lp, hfeas, rfl⟩

/-- Feasible set of `(φ, x, lp)` for the fixed-expansion-year subproblem `P(j)`. -/
def fixedCapExFeasibleSet (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    Set ((∀ i, Inv i) × (∀ i, Op i) × (Fin A → ℝ)) :=
  {q | IsFixedCapExFeasible P j q.1 q.2.1 q.2.2}

/-- For fixed expansion year `j`, the feasible set of `P(j)` is convex whenever every technology
satisfies `IsConvexNwaTech`. -/
theorem convex_fixedCapExFeasibleSet
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i)) (j : ℕ) :
    Convex ℝ (fixedCapExFeasibleSet P j) := by
  intro q₁ h₁ q₂ h₂ a b ha hb hab
  rcases h₁ with ⟨horig₁, hload₁, hlim₁, hjle⟩
  rcases h₂ with ⟨horig₂, hload₂, hlim₂, _⟩
  refine ⟨fun i ↦ ?_, fun α t ↦ ?_, fun α hα ↦ ?_, hjle⟩
  · exact (hconv i).2.1 ((isOrigFeasible_iff_mem_jointSet P _ _).mp horig₁ i)
      ((isOrigFeasible_iff_mem_jointSet P _ _).mp horig₂ i) ha hb hab
  · simp only [NwaPlanningProblem.totalLoad_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : ∀ i : ι, (P.tech i).load (a • q₁.2.1 i + b • q₂.2.1 i) α t =
        a * (P.tech i).load (q₁.2.1 i) α t + b * (P.tech i).load (q₂.2.1 i) α t := by
      intro i
      have hl := (hconv i).2.2.2 α t
      rw [hl.map_add, hl.map_smul, hl.map_smul, smul_eq_mul, smul_eq_mul]
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hl₁ := hload₁ α t
    have hl₂ := hload₂ α t
    simp only [NwaPlanningProblem.totalLoad_apply] at hl₁ hl₂
    have h1 : a * (P.baseLoad α t + ∑ i : ι, (P.tech i).load (q₁.2.1 i) α t) ≤ a * q₁.2.2 α :=
      mul_le_mul_of_nonneg_left hl₁ ha
    have h2 : b * (P.baseLoad α t + ∑ i : ι, (P.tech i).load (q₂.2.1 i) α t) ≤ b * q₂.2.2 α :=
      mul_le_mul_of_nonneg_left hl₂ hb
    linarith [show a * P.baseLoad α t + b * P.baseLoad α t = P.baseLoad α t by
      linear_combination P.baseLoad α t * hab]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * q₁.2.2 α ≤ a * P.peakLimit := mul_le_mul_of_nonneg_left (hlim₁ α hα) ha
    have h2 : b * q₂.2.2 α ≤ b * P.peakLimit := mul_le_mul_of_nonneg_left (hlim₂ α hα) hb
    linarith [show a * P.peakLimit + b * P.peakLimit = P.peakLimit by
      linear_combination P.peakLimit * hab]

end WithFintype

end WithVars

end PlanningProblem

/-! ### Four-Technology Portfolio and Joint Benchmark Witness -/

section Benchmark

/-- Enumeration of the four NWA technologies considered in the portfolio: EE, PV, DR, and ES. -/
inductive NwaKind
  | ee
  | pv
  | dr
  | es
  deriving DecidableEq

instance : Fintype NwaKind :=
  ⟨⟨[NwaKind.ee, NwaKind.pv, NwaKind.dr, NwaKind.es], by decide⟩,
    fun k ↦ by cases k <;> simp⟩

/-- Investment carrier family indexed by `NwaKind`. -/
def FourTechInv (B : ℕ) : NwaKind → Type
  | .ee => Fin B → ℝ
  | .pv => ℝ
  | .dr => ℝ
  | .es => ℝ

/-- Operating carrier family indexed by `NwaKind`. -/
def FourTechOp (A T : ℕ) : NwaKind → Type
  | .ee => Fin A → Fin T → ℝ
  | .pv => Fin A → Fin T → ℝ
  | .dr => Fin A → Fin T → ℝ
  | .es => EsOp A T

instance (B : ℕ) : ∀ k : NwaKind, AddCommGroup (FourTechInv B k)
  | .ee => (inferInstance : AddCommGroup (Fin B → ℝ))
  | .pv => (inferInstance : AddCommGroup ℝ)
  | .dr => (inferInstance : AddCommGroup ℝ)
  | .es => (inferInstance : AddCommGroup ℝ)

instance (B : ℕ) : ∀ k : NwaKind, Module ℝ (FourTechInv B k)
  | .ee => (inferInstance : Module ℝ (Fin B → ℝ))
  | .pv => (inferInstance : Module ℝ ℝ)
  | .dr => (inferInstance : Module ℝ ℝ)
  | .es => (inferInstance : Module ℝ ℝ)

instance (A T : ℕ) : ∀ k : NwaKind, AddCommGroup (FourTechOp A T k)
  | .ee => (inferInstance : AddCommGroup (Fin A → Fin T → ℝ))
  | .pv => (inferInstance : AddCommGroup (Fin A → Fin T → ℝ))
  | .dr => (inferInstance : AddCommGroup (Fin A → Fin T → ℝ))
  | .es => (inferInstance : AddCommGroup (EsOp A T))

instance (A T : ℕ) : ∀ k : NwaKind, Module ℝ (FourTechOp A T k)
  | .ee => (inferInstance : Module ℝ (Fin A → Fin T → ℝ))
  | .pv => (inferInstance : Module ℝ (Fin A → Fin T → ℝ))
  | .dr => (inferInstance : Module ℝ (Fin A → Fin T → ℝ))
  | .es => (inferInstance : Module ℝ (EsOp A T))

/-- Combined four-technology NWA family `(EE, PV, DR, ES)` indexed by `NwaKind`. -/
def fourTech {B A T : ℕ} (ee : EeParams B A T) (pv : PvParams A T) (dr : DrParams)
    (es : EsParams A T) : ∀ k : NwaKind, NwaTech A T (FourTechInv B k) (FourTechOp A T k)
  | .ee => eeNwaTech ee
  | .pv => pvNwaTech pv
  | .dr => drNwaTech A T dr
  | .es => esNwaTech es

@[simp, grind =] lemma fourTech_ee {B A T : ℕ} (ee : EeParams B A T) (pv : PvParams A T)
    (dr : DrParams) (es : EsParams A T) :
    fourTech ee pv dr es .ee = eeNwaTech ee := rfl

@[simp, grind =] lemma fourTech_pv {B A T : ℕ} (ee : EeParams B A T) (pv : PvParams A T)
    (dr : DrParams) (es : EsParams A T) :
    fourTech ee pv dr es .pv = pvNwaTech pv := rfl

@[simp, grind =] lemma fourTech_dr {B A T : ℕ} (ee : EeParams B A T) (pv : PvParams A T)
    (dr : DrParams) (es : EsParams A T) :
    fourTech ee pv dr es .dr = drNwaTech A T dr := rfl

@[simp, grind =] lemma fourTech_es {B A T : ℕ} (ee : EeParams B A T) (pv : PvParams A T)
    (dr : DrParams) (es : EsParams A T) :
    fourTech ee pv dr es .es = esNwaTech es := rfl

/-- Every technology in the four-technology portfolio `fourTech` satisfies `IsConvexNwaTech`. -/
theorem isConvexNwaTech_fourTech {B A T : ℕ} (ee : EeParams B A T) (pv : PvParams A T)
    (dr : DrParams) (es : EsParams A T) (k : NwaKind) :
    IsConvexNwaTech (fourTech ee pv dr es k) := by
  cases k
  · exact isConvexNwaTech_eeNwaTech ee
  · exact isConvexNwaTech_pvNwaTech pv
  · exact isConvexNwaTech_drNwaTech A T dr
  · exact isConvexNwaTech_esNwaTech es

private lemma sum_nwaKind (f : NwaKind → ℝ) :
    (∑ k : NwaKind, f k) = f .ee + f .pv + f .dr + f .es := by
  have huniv : (Finset.univ : Finset NwaKind) = {.ee, .pv, .dr, .es} := by
    ext k; cases k <;> simp
  rw [huniv]; simp [Finset.sum_insert, add_assoc]

/-- Nontrivial joint non-vacuity witness on a `2`-year, `2`-interval, `2`-segment four-technology
NWA planning problem with positive PV, DR rebound, ES charging/discharging/degradation, and a
strict capacity expansion deferral (`capExYear = 1` vs `2`). -/
theorem exists_nontrivial_fourTech_benchmark :
    ∃ (P : NwaPlanningProblem 2 2 NwaKind (FourTechInv 2) (FourTechOp 2 2))
      (φ : ∀ k, FourTechInv 2 k) (x : ∀ k, FourTechOp 2 2 k),
      (∀ k, IsConvexNwaTech (P.tech k)) ∧
      IsOrigFeasible P φ x ∧
      IsEpigraphFeasible P φ x (P.yearlyPeakLoad (by decide) x)
        (capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x)) ∧
      capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x) = 1 ∧
      epigraphObj P φ x (P.yearlyPeakLoad (by decide) x) 1 =
        origObj P (by decide) φ x := by
  let ee : EeParams 2 2 2 :=
    ⟨fun _ ↦ 0.1, fun b ↦ if b = 0 then 100 else 200, fun _ _ ↦ 1, fun _ ↦ 60⟩
  let pv : PvParams 2 2 := ⟨10, fun _ t ↦ if t = 0 then 0 else 0.5, 2000⟩
  let dr : DrParams := ⟨5, 1.1, 200⟩
  let es : EsParams 2 2 := ⟨10, 1, 0.97, 0.95, 0.028, 4, 250⟩
  let P : NwaPlanningProblem 2 2 NwaKind (FourTechInv 2) (FourTechOp 2 2) :=
    { tech := fourTech ee pv dr es
      baseLoad := fun a t ↦ if a = 0 then 62 else if t = 0 then 70 else 65
      opCost := fun _ _ ↦ 0
      peakCost := fun lp ↦ ∑ a : Fin 2, 10 * lp a
      capExCost := 100
      discountRate := 0.07
      peakLimit := 60 }
  let φ : ∀ k : NwaKind, FourTechInv 2 k
    | .ee => fun _ ↦ (0.05 : ℝ)
    | .pv => (4 : ℝ)
    | .dr => (2 : ℝ)
    | .es => (8 : ℝ)
  let xEs : EsOp 2 2 :=
    { charge := fun a t ↦ if a = 0 ∧ t = 0 then 1 else 0
      discharge := fun a t ↦ if a = 0 ∧ t = 1 then 0.95 else 0
      soc := fun a t ↦ if a = 0 ∧ t = 1 then 0.97 else 0
      capYear := fun a ↦ if a = 0 then 8 else 8 - 0.028 * 1.95 }
  let x : ∀ k : NwaKind, FourTechOp 2 2 k
    | .ee => (fun _ _ ↦ 6 : Fin 2 → Fin 2 → ℝ)
    | .pv => (fun _ t ↦ if t = 0 then 0 else 2 : Fin 2 → Fin 2 → ℝ)
    | .dr => (fun _ t ↦ if t = 0 then 2 else 0 : Fin 2 → Fin 2 → ℝ)
    | .es => xEs
  have hOrig : IsOrigFeasible P φ x := by
    intro k
    cases k
    · refine ⟨fun b ↦ ?_, fun a t ↦ ?_⟩ <;> simp [ee, φ, x] <;> norm_num
    · refine ⟨⟨by norm_num [φ], by norm_num [pv, φ]⟩, fun a t ↦ ?_⟩
      fin_cases t <;> simp [pv, φ, x]; norm_num
    · refine ⟨⟨by norm_num [φ], by norm_num [dr, φ]⟩, fun a t ↦ ?_⟩
      fin_cases t <;> simp [φ, x]
    · refine ⟨⟨by norm_num [φ], by norm_num [es, φ]⟩, ⟨⟨by norm_num [es], by norm_num [es]⟩,
        fun a t ht ↦ ?_, fun a ↦ ?_, fun a t ↦ ?_⟩⟩
      · fin_cases a <;> fin_cases t <;>
          first | (dsimp at ht; omega) | simp [es, x, xEs]
      · fin_cases a <;> simp [es, φ, x, xEs, Finset.sum_filter]; norm_num
      · fin_cases a <;> fin_cases t <;> simp [es, x, xEs] <;> norm_num
  have hPeak0 : P.yearlyPeakLoad (by decide) x 0 ≤ 60 := by
    rw [NwaPlanningProblem.yearlyPeakLoad_le_iff]
    intro t
    fin_cases t <;>
      simp [P, fourTech, sum_nwaKind, ee, pv, dr, es, x, xEs] <;> norm_num
  have hPeak1 : 60 < P.yearlyPeakLoad (by decide) x 1 := by
    refine lt_of_lt_of_le ?_ (P.le_yearlyPeakLoad (by decide) x 1 0)
    simp [P, fourTech, sum_nwaKind, ee, pv, dr, es, x, xEs]; norm_num
  have hCapEx : capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x) = 1 := by
    refine (eq_capExYear_of_isCapExRule ⟨by decide, fun a ha ↦ ?_, fun _ ↦ hPeak1⟩).symm
    have ha0 : a = 0 := Fin.ext (by omega)
    simpa [ha0] using hPeak0
  refine ⟨P, φ, x, isConvexNwaTech_fourTech ee pv dr es, hOrig,
    isEpigraphFeasible_yearlyPeakLoad P (by decide) hOrig, hCapEx, ?_⟩
  rw [← hCapEx]; exact epigraphObj_yearlyPeakLoad P (by decide) φ x

end Benchmark

end Papers.arxiv_1906_01867
