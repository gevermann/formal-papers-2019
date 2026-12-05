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

public import Papers.arxiv_1906_01867.Decomposition
public import PaperLib.Optimization.Benders.Basic

import Mathlib.Tactic.FinCases

/-!
# Subproblem Benders Decomposition and Joint Four-Technology Witnesses

This module completes the Dantzig–Wolfe decomposition algorithm (DWDA) stack for
`arXiv:1906.01867` by formalizing investment-stage Benders variable-coupling decomposition for
the technology subproblems and providing nontrivial joint four-technology (`NwaKind`) and
year-zero expansion witnesses:

1. **Benders variable-coupling decomposition for subproblems**: operating-stage recourse
   `subproblemOpRecourse`, total recourse `subproblemTotalRecourse`, convexity on the feasible
   investment projection (`convexOn_subproblemOpRecourse`, `convexOn_subproblemTotalRecourse`),
   Benders cut lower bounds (`bendersMasterLowerBound_le_dwSubproblemValue`), and exact finite
   termination from tight supporting cuts (`dwSubproblem_optimal_of_benders_tight_cut`).
2. **Nontrivial joint four-technology and year-zero witnesses**: concrete `NwaKind` witness
   exercising `M(1)` master equivalence, exact subproblem values, zero Lagrangian dual
   decomposition gap, and LP pricing optimality (`exists_nontrivial_dwda_witness`), together with
   the year-zero witness showing `j = 0` cannot be omitted (`exists_zero_capExYear_only_feasible`).

## Main declarations

- `subproblemOpRecourse`, `subproblemTotalRecourse`,
  `subproblemTotalRecourse_eq_invCost_add_opRecourse`, `convexOn_subproblemOpRecourse`,
  `convexOn_subproblemTotalRecourse`, `dwSubproblemValue_eq_sInf_subproblemOpRecourse`,
  `isBendersCut_subproblemSupportingAffine`, `bendersMasterLowerBound_le_dwSubproblemValue`,
  `dwSubproblem_optimal_of_benders_tight_cut`.
- `exists_zero_capExYear_only_feasible`, `exists_nontrivial_dwda_witness`.

## Source correspondence

Corresponds to Section V (`Solution_technique.tex`, variable-coupling Benders decomposition for
subproblems) and Appendix D (`Appendices.tex`, Eq. (13)).

## Formalization Notes

In `Appendices.tex` Appendix D (final paragraph), the master decomposition text omits `j = 0` in
`P(j) ∀ j ∈ 𝒜`; `exists_zero_capExYear_only_feasible` witnesses that `j = 0` can be uniquely
feasible. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1906_01867

open scoped BigOperators InnerProductSpace Matrix
open PaperLib

/-! ### 1. Benders Variable-Coupling Decomposition for Subproblems -/

section SubproblemBenders

variable {A T : ℕ} {ι : Type*} {Inv Op : ι → Type*}

/-- Operating-stage recourse function `v_i(φ_i)` obtained by minimizing operating and penalty
costs over the fiber `{x_i | (φ_i, x_i) ∈ (P.tech i).jointSet}`. -/
noncomputable def subproblemOpRecourse (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) : Inv i → ℝ :=
  Optimization.infimalValue (P.tech i).jointSet
    (fun p ↦ P.opCost i p.2 + ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load p.2 a t)

lemma subproblemOpRecourse_def (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) (φ_i : Inv i) :
    subproblemOpRecourse P i π₁ φ_i = Optimization.infimalValue (P.tech i).jointSet
      (fun p ↦ P.opCost i p.2 + ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load p.2 a t)
      φ_i := rfl

@[simp, grind =] lemma subproblemOpRecourse_apply (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) (φ_i : Inv i) :
    subproblemOpRecourse P i π₁ φ_i =
      sInf ((fun y ↦ P.opCost i y + ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t) ''
        {y | (φ_i, y) ∈ (P.tech i).jointSet}) := rfl

/-- Total investment-stage value function obtained by partially minimizing `dwSubproblemObj` over
operating decisions `x_i ∈ (P.tech i).opSet φ_i`. -/
noncomputable def subproblemTotalRecourse (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) : Inv i → ℝ :=
  Optimization.infimalValue (P.tech i).jointSet
    (fun p ↦ (P.tech i).invCost p.1 + P.opCost i p.2 +
      ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load p.2 a t)

lemma subproblemTotalRecourse_def (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) (φ_i : Inv i) :
    subproblemTotalRecourse P i π₁ φ_i = Optimization.infimalValue (P.tech i).jointSet
      (fun p ↦ (P.tech i).invCost p.1 + P.opCost i p.2 +
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load p.2 a t) φ_i := rfl

@[simp, grind =] lemma subproblemTotalRecourse_apply (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) (φ_i : Inv i) :
    subproblemTotalRecourse P i π₁ φ_i =
      sInf ((fun y ↦ (P.tech i).invCost φ_i + P.opCost i y +
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t) ''
        {y | (φ_i, y) ∈ (P.tech i).jointSet}) := rfl

private lemma bddBelow_fiber_of_bddBelow_dwSubproblemObjSet
    {P : NwaPlanningProblem A T ι Inv Op} {i : ι} {π₁ : Fin A → Fin T → ℝ}
    (hbdd : BddBelow (dwSubproblemObjSet P i π₁)) (φ_i : Inv i) :
    BddBelow ((fun y ↦ P.opCost i y +
      ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t) ''
        {y | (φ_i, y) ∈ (P.tech i).jointSet}) := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨m - (P.tech i).invCost φ_i, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hle := hm ⟨φ_i, y, hy.1, hy.2, rfl⟩
  rw [dwSubproblemObj_apply] at hle
  linarith

theorem subproblemTotalRecourse_eq_invCost_add_opRecourse
    {P : NwaPlanningProblem A T ι Inv Op} {i : ι} {π₁ : Fin A → Fin T → ℝ}
    {φ_i : Inv i} (hφ : φ_i ∈ Prod.fst '' (P.tech i).jointSet)
    (hbdd : BddBelow (dwSubproblemObjSet P i π₁)) :
    subproblemTotalRecourse P i π₁ φ_i =
      (P.tech i).invCost φ_i + subproblemOpRecourse P i π₁ φ_i := by
  rcases hφ with ⟨⟨φ₀, y₀⟩, hy₀, hφeq⟩
  subst hφeq
  have hneF : {y | (φ₀, y) ∈ (P.tech i).jointSet}.Nonempty := ⟨y₀, hy₀⟩
  have hBddOp := bddBelow_fiber_of_bddBelow_dwSubproblemObjSet hbdd φ₀
  have hBddTot : BddBelow ((fun y ↦ (P.tech i).invCost φ₀ + P.opCost i y +
      ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t) ''
        {y | (φ₀, y) ∈ (P.tech i).jointSet}) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m, fun _ ⟨y, hy, hv⟩ ↦ by
      have hle := hm ⟨φ₀, y, hy.1, hy.2, rfl⟩
      rw [dwSubproblemObj_apply] at hle; rw [← hv]; linarith⟩
  rw [subproblemTotalRecourse_apply, subproblemOpRecourse_apply]
  refine le_antisymm ?_ (le_csInf (hneF.image _) fun _ ⟨y, hy, hv⟩ ↦ by
    have h1 := csInf_le hBddOp ⟨y, hy, rfl⟩
    rw [← hv]; linarith)
  have hle : sInf ((fun y ↦ (P.tech i).invCost φ₀ + P.opCost i y +
      ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t) ''
        {y | (φ₀, y) ∈ (P.tech i).jointSet}) - (P.tech i).invCost φ₀ ≤
      sInf ((fun y ↦ P.opCost i y +
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t) ''
        {y | (φ₀, y) ∈ (P.tech i).jointSet}) := by
    refine le_csInf (hneF.image _) fun _ ⟨y, hy, hv⟩ ↦ ?_
    have h1 := csInf_le hBddTot ⟨y, hy, rfl⟩
    rw [← hv]; linarith
  linarith

/-- Convexity of the operating-stage recourse function `subproblemOpRecourse P i π₁` on the
feasible investment projection `Prod.fst '' (P.tech i).jointSet`. -/
theorem convexOn_subproblemOpRecourse {i : ι}
    [AddCommGroup (Inv i)] [Module ℝ (Inv i)] [AddCommGroup (Op i)] [Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : IsConvexNwaTech (P.tech i))
    (hopCost : ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    (π₁ : Fin A → Fin T → ℝ) (hbdd : BddBelow (dwSubproblemObjSet P i π₁)) :
    ConvexOn ℝ (Prod.fst '' (P.tech i).jointSet) (subproblemOpRecourse P i π₁) := by
  have hOpJoint : ConvexOn ℝ (P.tech i).jointSet (fun p : Inv i × Op i ↦ P.opCost i p.2) :=
    ⟨hconv.2.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ hopCost.2 ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩ ha hb hab⟩
  have hPenLin : ConvexOn ℝ (P.tech i).jointSet
      (fun p : Inv i × Op i ↦ ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load p.2 a t) := by
    refine ⟨hconv.2.1, fun p₁ _ p₂ _ a b _ _ _ ↦ ?_⟩
    have hlin : ∀ α t, (P.tech i).load (a • p₁.2 + b • p₂.2) α t =
        a * (P.tech i).load p₁.2 α t + b * (P.tech i).load p₂.2 α t := fun α t ↦ by
      let L := (hconv.2.2.2 α t).mk'
      change L (a • p₁.2 + b • p₂.2) = a * L p₁.2 + b * L p₂.2
      simp [map_add, map_smul, smul_eq_mul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc
      ∑ α : Fin A, ∑ t : Fin T, π₁ α t * (P.tech i).load (a • p₁.2 + b • p₂.2) α t
          = ∑ α : Fin A, ∑ t : Fin T,
              (a * (π₁ α t * (P.tech i).load p₁.2 α t) +
                b * (π₁ α t * (P.tech i).load p₂.2 α t)) :=
            Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun t _ ↦ by
              rw [hlin α t]; ring
      _ = a * (∑ α : Fin A, ∑ t : Fin T, π₁ α t * (P.tech i).load p₁.2 α t) +
            b * (∑ α : Fin A, ∑ t : Fin T, π₁ α t * (P.tech i).load p₂.2 α t) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := le_rfl
  exact Optimization.convexOn_infimalValue hconv.2.1 (hOpJoint.add hPenLin)
    fun φ _ ↦ bddBelow_fiber_of_bddBelow_dwSubproblemObjSet hbdd φ

/-- Convexity of the total investment-stage value function `subproblemTotalRecourse P i π₁` on
`Prod.fst '' (P.tech i).jointSet`. -/
theorem convexOn_subproblemTotalRecourse {i : ι}
    [AddCommGroup (Inv i)] [Module ℝ (Inv i)] [AddCommGroup (Op i)] [Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : IsConvexNwaTech (P.tech i))
    (hopCost : ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    (π₁ : Fin A → Fin T → ℝ) (hbdd : BddBelow (dwSubproblemObjSet P i π₁)) :
    ConvexOn ℝ (Prod.fst '' (P.tech i).jointSet) (subproblemTotalRecourse P i π₁) := by
  have hOp := convexOn_subproblemOpRecourse hconv hopCost π₁ hbdd
  have hInv : ConvexOn ℝ (Prod.fst '' (P.tech i).jointSet) (P.tech i).invCost :=
    hconv.2.2.1.subset (fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp.1)
      (Optimization.convex_fst_image_of_convex hconv.2.1)
  exact (hInv.add hOp).congr fun φ hφ ↦
    (subproblemTotalRecourse_eq_invCost_add_opRecourse hφ hbdd).symm

theorem dwSubproblemValue_eq_sInf_subproblemOpRecourse
    {P : NwaPlanningProblem A T ι Inv Op} {i : ι} {π₁ : Fin A → Fin T → ℝ}
    (hne : ((P.tech i).jointSet).Nonempty) (hbdd : BddBelow (dwSubproblemObjSet P i π₁)) :
    dwSubproblemValue P i π₁ =
      sInf ((fun φ_i ↦ (P.tech i).invCost φ_i + subproblemOpRecourse P i π₁ φ_i) ''
        (Prod.fst '' (P.tech i).jointSet)) := by
  rcases hne with ⟨⟨φ₀, x₀⟩, hx₀⟩
  have hneSet : (dwSubproblemObjSet P i π₁).Nonempty := ⟨_, φ₀, x₀, hx₀.1, hx₀.2, rfl⟩
  have hneProj : ((fun φ_i ↦ (P.tech i).invCost φ_i + subproblemOpRecourse P i π₁ φ_i) ''
      (Prod.fst '' (P.tech i).jointSet)).Nonempty :=
    ⟨_, φ₀, ⟨(φ₀, x₀), hx₀, rfl⟩, rfl⟩
  rw [dwSubproblemValue_def]
  refine le_antisymm ?_ (le_csInf hneSet fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ ?_)
  · refine le_csInf hneProj ?_
    rintro _ ⟨φ, hφ, rfl⟩
    dsimp only
    rw [← subproblemTotalRecourse_eq_invCost_add_opRecourse hφ hbdd]
    rcases hφ with ⟨⟨φ', y₀⟩, hy₀, hφeq⟩
    dsimp only at hφeq
    subst hφeq
    have hneFib : {y | (φ', y) ∈ (P.tech i).jointSet}.Nonempty := ⟨y₀, hy₀⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hneFib.image (fun y ↦ (P.tech i).invCost φ' + P.opCost i y +
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t))
        (lt_add_of_pos_right _ hε)
    have hle := csInf_le hbdd ⟨φ', y, hy.1, hy.2, rfl⟩
    rw [dwSubproblemObj_apply] at hle
    change _ ≤ subproblemTotalRecourse P i π₁ φ' + ε
    rw [subproblemTotalRecourse_apply]; linarith
  · have hBddProj :
        BddBelow ((fun φ_i ↦ (P.tech i).invCost φ_i + subproblemOpRecourse P i π₁ φ_i) ''
          (Prod.fst '' (P.tech i).jointSet)) := by
      have ⟨m, hm⟩ := hbdd
      refine ⟨m, ?_⟩
      rintro _ ⟨φ', ⟨⟨φ'', y₀⟩, hy₀, rfl⟩, rfl⟩
      dsimp only
      have hneFib : {y | (φ'', y) ∈ (P.tech i).jointSet}.Nonempty := ⟨y₀, hy₀⟩
      rw [subproblemOpRecourse_apply]
      have hle : m - (P.tech i).invCost φ'' ≤ sInf ((fun y ↦ P.opCost i y +
          ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load y a t) ''
          {y | (φ'', y) ∈ (P.tech i).jointSet}) := by
        refine le_csInf (hneFib.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hm ⟨φ'', y, hy.1, hy.2, rfl⟩
        rw [dwSubproblemObj_apply] at h1; linarith
      linarith
    have hInfLe := csInf_le hBddProj ⟨φ, ⟨(φ, x), ⟨hφ, hx⟩, rfl⟩, rfl⟩
    have hFibLe : subproblemOpRecourse P i π₁ φ ≤
        P.opCost i x + ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load x a t := by
      rw [subproblemOpRecourse_apply]
      exact csInf_le (bddBelow_fiber_of_bddBelow_dwSubproblemObjSet hbdd φ) ⟨x, ⟨hφ, hx⟩, rfl⟩
    rw [← hv, dwSubproblemObj_apply]; linarith

theorem isBendersCut_subproblemSupportingAffine {i : ι}
    [AddCommGroup (Inv i)] [Module ℝ (Inv i)]
    {P : NwaPlanningProblem A T ι Inv Op} (π₁ : Fin A → Fin T → ℝ)
    {φ₀ : Inv i} {a : ℝ} {L : Inv i →ₗ[ℝ] ℝ}
    (hSupp : ∀ φ ∈ Prod.fst '' (P.tech i).jointSet,
      a + L (φ - φ₀) ≤ subproblemOpRecourse P i π₁ φ) :
    Optimization.IsBendersCut (Prod.fst '' (P.tech i).jointSet)
      (subproblemOpRecourse P i π₁) (fun φ ↦ a + L (φ - φ₀)) :=
  Optimization.isBendersCut_iff.mpr hSupp

theorem bendersMasterLowerBound_le_dwSubproblemValue
    {P : NwaPlanningProblem A T ι Inv Op} {i : ι} (π₁ : Fin A → Fin T → ℝ) {κ : Type*}
    {cuts : κ → Inv i → ℝ}
    (hCuts : Optimization.IsBendersCutFamily (Prod.fst '' (P.tech i).jointSet)
      (subproblemOpRecourse P i π₁) cuts)
    (hne : ((P.tech i).jointSet).Nonempty)
    (hbddSub : BddBelow (dwSubproblemObjSet P i π₁))
    (hbddMaster : BddBelow {z | ∃ φ α,
      Optimization.BendersMasterFeasible (Prod.fst '' (P.tech i).jointSet) cuts φ α ∧
        z = (P.tech i).invCost φ + α}) :
    Optimization.bendersMasterLowerBound (Prod.fst '' (P.tech i).jointSet)
        ((P.tech i).invCost) cuts ≤ dwSubproblemValue P i π₁ := by
  rw [dwSubproblemValue_eq_sInf_subproblemOpRecourse hne hbddSub]
  rcases hne with ⟨⟨φ, x⟩, hx⟩
  exact Optimization.bendersMasterLowerBound_le_sInf_true_obj hCuts ⟨φ, (φ, x), hx, rfl⟩
    hbddMaster

/-- Exact finite Benders termination for technology subproblem `i`: a relaxed Benders master
minimizer `(φ*, α*)` admitting a tight cut and an optimal operating response `x* ∈ opSet φ*`
globally minimizes `dwSubproblemObj P i π₁`. -/
theorem dwSubproblem_optimal_of_benders_tight_cut
    {P : NwaPlanningProblem A T ι Inv Op} {i : ι} (π₁ : Fin A → Fin T → ℝ) {κ : Type*}
    {cuts : κ → Inv i → ℝ}
    (hCuts : Optimization.IsBendersCutFamily (Prod.fst '' (P.tech i).jointSet)
      (subproblemOpRecourse P i π₁) cuts)
    (hbdd : BddBelow (dwSubproblemObjSet P i π₁))
    {φStar : Inv i} {αStar : ℝ}
    (hFeas : Optimization.BendersMasterFeasible (Prod.fst '' (P.tech i).jointSet) cuts φStar
      αStar)
    (hMin : IsMinOn (fun p : Inv i × ℝ ↦ Optimization.bendersMasterObj (P.tech i).invCost p.1 p.2)
      (Optimization.bendersMasterFeasibleSet (Prod.fst '' (P.tech i).jointSet) cuts)
      (φStar, αStar))
    (hTight : ∃ k : κ, cuts k φStar = subproblemOpRecourse P i π₁ φStar)
    {xStar : Op i} (hxMem : xStar ∈ (P.tech i).opSet φStar)
    (hxOpt : P.opCost i xStar + ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load xStar a t =
      subproblemOpRecourse P i π₁ φStar) :
    φStar ∈ (P.tech i).invSet ∧ xStar ∈ (P.tech i).opSet φStar ∧
      (∀ φ x, φ ∈ (P.tech i).invSet → x ∈ (P.tech i).opSet φ →
        dwSubproblemObj P i π₁ φStar xStar ≤ dwSubproblemObj P i π₁ φ x) ∧
      dwSubproblemObj P i π₁ φStar xStar = dwSubproblemValue P i π₁ := by
  have ⟨_, hMinInv⟩ := Optimization.benders_exact_of_tight_cut hCuts hFeas hMin hTight
  have hφMem : φStar ∈ (P.tech i).invSet := by
    rcases hFeas.1 with ⟨⟨φ', x'⟩, hx', heq⟩; exact heq ▸ hx'.1
  have hGlob : ∀ φ x, φ ∈ (P.tech i).invSet → x ∈ (P.tech i).opSet φ →
      dwSubproblemObj P i π₁ φStar xStar ≤ dwSubproblemObj P i π₁ φ x := fun φ x hφ hx ↦ by
    have hInvLe := hMinInv ⟨(φ, x), ⟨hφ, hx⟩, rfl⟩
    dsimp only [Set.mem_ofPred_eq] at hInvLe
    have hFibLe : subproblemOpRecourse P i π₁ φ ≤
        P.opCost i x + ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load x a t :=
      Optimization.infimalValue_le (bddBelow_fiber_of_bddBelow_dwSubproblemObjSet hbdd φ) ⟨hφ, hx⟩
    rw [dwSubproblemObj_apply, dwSubproblemObj_apply]; linarith
  have hVal : dwSubproblemObj P i π₁ φStar xStar = dwSubproblemValue P i π₁ :=
    le_antisymm (le_csInf ⟨_, φStar, xStar, hφMem, hxMem, rfl⟩ fun _ ⟨φ, x, hφ, hx, hv⟩ ↦
      hv ▸ hGlob φ x hφ hx) (dwSubproblemValue_le_of_feasible hbdd hφMem hxMem)
  exact ⟨hφMem, hxMem, hGlob, hVal⟩

end SubproblemBenders

/-! ### 2. Nontrivial Joint Four-Technology Benchmark and Year-Zero Witness -/

section Witnesses

private lemma sum_nwaKind (f : NwaKind → ℝ) :
    (∑ k : NwaKind, f k) = f .ee + f .pv + f .dr + f .es := by
  have huniv : (Finset.univ : Finset NwaKind) = {.ee, .pv, .dr, .es} := by
    ext k; cases k <;> simp
  rw [huniv]; simp [Finset.sum_insert, add_assoc]

/-- Year-zero expansion witness showing `j = 0` cannot be omitted from the fixed-year master
decomposition: every `j ≥ 1` subproblem `M(j)` is infeasible when base load exceeds `peakLimit`
beyond NWA capacity in year `0`, whereas `M(0)` is uniquely feasible and attains the master
optimum. -/
theorem exists_zero_capExYear_only_feasible :
    ∃ (P : NwaPlanningProblem 2 1 (Fin 1) (fun _ ↦ ℝ) (fun _ ↦ ℝ))
      (φProp : Fin 1 → ∀ _ : Fin 1, ℝ) (xProp : Fin 1 → ∀ _ : Fin 1, ℝ),
      (∀ k, IsOrigFeasible P (φProp k) (xProp k)) ∧
      (∀ j ∈ Finset.range 3, 1 ≤ j → masterFixedObjSet P φProp xProp j = ∅) ∧
      (masterFixedObjSet P φProp xProp 0).Nonempty ∧
      sInf (masterObjSet P φProp xProp) = masterFixedValue P φProp xProp 0 := by
  let tech : ∀ _ : Fin 1, NwaTech 2 1 ℝ ℝ := fun _ ↦
    ⟨Set.Icc 0 1, fun φ ↦ Set.Icc 0 φ, fun x _ _ ↦ -x, fun φ ↦ 10 * φ⟩
  let P : NwaPlanningProblem 2 1 (Fin 1) (fun _ ↦ ℝ) (fun _ ↦ ℝ) :=
    ⟨tech, fun _ _ ↦ 100, fun _ _ ↦ 0, fun lp ↦ ∑ a : Fin 2, lp a, 100, 0.1, 60⟩
  let φProp : Fin 1 → ∀ _ : Fin 1, ℝ := fun _ _ ↦ 1
  let xProp : Fin 1 → ∀ _ : Fin 1, ℝ := fun _ _ ↦ 1
  have hEmpty : ∀ j ∈ Finset.range 3, 1 ≤ j → masterFixedObjSet P φProp xProp j = ∅ := by
    intro j _ hj1
    ext v
    simp only [mem_masterFixedObjSet_iff, isMasterFixedFeasible_iff, isMasterFeasible_iff,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro lam lp hfeas _
    have hlam0 : lam 0 = 1 := by simpa using hfeas.2.2.1
    have hload := hfeas.2.2.2.1 0 0
    have hlim := hfeas.2.2.2.2 0 hj1
    simp only [P, tech, proposalLoad_apply, Fin.sum_univ_one, xProp, hlam0, one_mul] at hload hlim
    linarith
  have hFeas0 : IsMasterFixedFeasible P xProp 0 (fun _ ↦ 1) (fun _ ↦ 99) :=
    ⟨by decide, fun _ ↦ by norm_num, by simp, fun a t ↦ by
      fin_cases a <;> fin_cases t <;> norm_num [P, tech, proposalLoad_apply, xProp],
      fun _ ha ↦ by omega⟩
  have hBdd : BddBelow (masterObjSet P φProp xProp) := by
    refine ⟨308, fun v ⟨lam, lp, δ, hfeas, hv⟩ ↦ ?_⟩
    have hlam0 : lam 0 = 1 := by simpa using hfeas.2.2.1
    have hδ0 : δ = 0 := by
      by_contra hne
      have hload := hfeas.2.2.2.1 0 0
      have hlim := hfeas.2.2.2.2 0 (Nat.pos_of_ne_zero hne)
      simp only [P, tech, proposalLoad_apply, Fin.sum_univ_one, xProp, hlam0, one_mul]
        at hload hlim
      linarith
    subst hδ0
    have hl0 : 99 ≤ lp 0 := by
      have h := hfeas.2.2.2.1 0 0
      simp only [P, tech, proposalLoad_apply, Fin.sum_univ_one, xProp, hlam0, one_mul] at h
      linarith
    have hl1 : 99 ≤ lp 1 := by
      have h := hfeas.2.2.2.1 1 0
      simp only [P, tech, proposalLoad_apply, Fin.sum_univ_one, xProp, hlam0, one_mul] at h
      linarith
    rw [← hv]
    simp only [masterObj_apply, Fin.sum_univ_one, hlam0, one_mul, proposalCost_apply, P, tech,
      φProp, xProp, Fin.sum_univ_two, capExPresentCost_zero]
    linarith
  have hNe0 : (masterFixedObjSet P φProp xProp 0).Nonempty := ⟨_, _, _, hFeas0, rfl⟩
  refine ⟨P, φProp, xProp, fun _ _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    hEmpty, hNe0, ?_⟩
  rw [sInf_masterObjSet_eq_sInf_masterFixedValue ⟨_, _, _, 0, hFeas0, rfl⟩ hBdd]
  have hSetEq : {v | ∃ j ∈ Finset.range 3, (masterFixedObjSet P φProp xProp j).Nonempty ∧
      masterFixedValue P φProp xProp j = v} = {masterFixedValue P φProp xProp 0} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, hnej, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0; rfl
      · exfalso; rw [hEmpty j hj (Nat.pos_of_ne_zero hj0)] at hnej; exact hnej.ne_empty rfl
    · rintro rfl; exact ⟨0, by decide, hNe0, rfl⟩
  rw [hSetEq, csInf_singleton]

/-- Nontrivial joint four-technology (`NwaKind`) witness exercising DWDA master equivalence across
`δ ∈ {0, 1, 2}`, exact Dantzig–Wolfe subproblem evaluations, zero Lagrangian dual decomposition
gap, and LP master reduced-cost pricing optimality for `P(1)`. -/
theorem exists_nontrivial_dwda_witness :
    let ee : EeParams 2 2 2 :=
      ⟨fun _ ↦ 0.1, fun b ↦ if b = 0 then 1500 else 2400, fun _ _ ↦ 1, fun _ ↦ 60⟩
    let pv : PvParams 2 2 := ⟨4, fun _ t ↦ if t = 0 then 0.5 else 0, 15⟩
    let dr : DrParams := ⟨2, 1.1, 25⟩
    let es : EsParams 2 2 := ⟨8, 1, 0.97, 0.95, 0.028, 4, 5⟩
    let P : NwaPlanningProblem 2 2 NwaKind (FourTechInv 2) (FourTechOp 2 2) :=
      ⟨fourTech ee pv dr es,
        fun a t ↦ if a = 0 then (if t = 0 then 72 else 60) else (if t = 0 then 80 else 65),
        fun _ _ ↦ 0, fun lp ↦ ∑ a : Fin 2, 10 * lp a, 2000, 0.1, 60⟩
    let π₁ : Fin 2 → Fin 2 → ℝ := fun a t ↦ if t = 0 then (if a = 0 then 25 else 10) else 0
    ∃ (φProp : Fin 2 → ∀ k, FourTechInv 2 k) (xProp : Fin 2 → ∀ k, FourTechOp 2 2 k)
      (lamStar : Fin 2 → ℝ) (lpStar : Fin 2 → ℝ),
      (∀ k, IsConvexNwaTech (P.tech k)) ∧
      (∀ m : Fin 2, IsOrigFeasible P (φProp m) (xProp m)) ∧
      IsMasterFixedFeasible P xProp 1 lamStar lpStar ∧
      dwSubproblemValue P .ee π₁ = -60 ∧ dwSubproblemValue P .pv π₁ = -10 ∧
      dwSubproblemValue P .dr π₁ = -20 ∧ dwSubproblemValue P .es π₁ = -29.86 ∧
      IsFixedCapExFeasible P 1 (fun k ↦ ∑ m, lamStar m • φProp m k)
        (fun k ↦ ∑ m, lamStar m • xProp m k) lpStar ∧
      (∀ φ x lp, IsFixedCapExFeasible P 1 φ x lp →
        epigraphObj P (fun k ↦ ∑ m, lamStar m • φProp m k)
          (fun k ↦ ∑ m, lamStar m • xProp m k) lpStar 1 ≤ epigraphObj P φ x lp 1) ∧
      Optimization.dualFun (nwaBlockCost P 1) (nwaBlockCoupling P) (nwaCouplingRhs P)
        (nwaBlockSet P 1) (WithLp.toLp 2 (Function.uncurry π₁)) =
        fixedCapExProblemValue P 1 ∧
      masterFixedValue P φProp xProp 1 = fixedCapExProblemValue P 1 ∧
      sInf (masterObjSet P φProp xProp) = sInf (epigraphObjSet P) ∧
      fixedCapExObjSet P 2 = ∅ ∧
      fixedCapExProblemValue P 1 < fixedCapExProblemValue P 0 := by
  intro ee pv dr es P π₁
  let cPeak : Fin 2 → ℝ := fun _ ↦ 10
  have hpeak : P.peakCost = fun lp ↦ cPeak ⬝ᵥ lp := by ext lp; simp [P, cPeak, dotProduct]
  have hopCost : ∀ k, ConvexOn ℝ (Prod.snd '' (P.tech k).jointSet) (P.opCost k) := fun k ↦
    ⟨(isConvexNwaTech_fourTech ee pv dr es k).2.1.linear_image (LinearMap.snd ℝ _ _),
      fun _ _ _ _ _ _ _ _ _ ↦ by simp [P]⟩
  let φStar : ∀ k : NwaKind, FourTechInv 2 k
    | .ee => fun b ↦ if b = 0 then (0.1 : ℝ) else 0
    | .pv => (4 : ℝ) | .dr => (2 : ℝ) | .es => (8 : ℝ)
  let xEsStar : EsOp 2 2 :=
    ⟨fun _ _ ↦ 0, fun a t ↦ if t = 0 then (if a = 0 then 2 else 1.986) else 0,
      fun a t ↦ if a = 0 then (if t = 0 then 8 else 8 - 2 / 0.95)
        else (if t = 0 then 7.944 else 7.944 - 1.986 / 0.95),
      fun a ↦ if a = 0 then 8 else 7.944⟩
  let xStar : ∀ k : NwaKind, FourTechOp 2 2 k
    | .ee => (fun _ _ ↦ 6 : Fin 2 → Fin 2 → ℝ)
    | .pv => (fun _ t ↦ if t = 0 then 2 else 0 : Fin 2 → Fin 2 → ℝ)
    | .dr => (fun _ t ↦ if t = 0 then 2 else 0 : Fin 2 → Fin 2 → ℝ)
    | .es => xEsStar
  let lpStar : Fin 2 → ℝ := fun a ↦ if a = 0 then 60 else 68.014
  let φProp : Fin 2 → ∀ k : NwaKind, FourTechInv 2 k := fun m ↦ if m = 0 then 0 else φStar
  let xProp : Fin 2 → ∀ k : NwaKind, FourTechOp 2 2 k := fun m ↦ if m = 0 then 0 else xStar
  let lamStar : Fin 2 → ℝ := fun m ↦ if m = 0 then 0 else 1
  have hOrig0 : IsOrigFeasible P 0 0 := by
    intro k; cases k
    · refine ⟨fun b ↦ ?_, fun a t ↦ ?_⟩
      · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ ee.epsMax b; norm_num [ee]
      · change (0 : ℝ) = ee.acc a t * ee.baseLoad0 t * ∑ b : Fin 2, (0 : ℝ); simp
    · refine ⟨⟨le_rfl, by change (0 : ℝ) ≤ pv.capMax; norm_num [pv]⟩, fun a t ↦ ?_⟩
      change (0 : ℝ) = pv.perUnitGen a t * 0; ring
    · refine ⟨⟨le_rfl, by change (0 : ℝ) ≤ dr.capMax; norm_num [dr]⟩, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    · refine ⟨⟨le_rfl, by change (0 : ℝ) ≤ es.capMax0; norm_num [es]⟩,
        ⟨⟨by norm_num [es], by norm_num [es]⟩, fun a t _ ↦ ?_, fun a ↦ ?_, fun a t ↦ ?_⟩⟩
      · change (0 : ℝ) = 0 + es.dt * (es.etaC * 0 - 0 / es.etaD); norm_num
      · change (0 : ℝ) = (0 : ℝ) - es.betaEsd * ∑ k ∈ Finset.univ.filter (· < a),
          ∑ t : Fin 2, ((0 : ℝ) + 0)
        simp
      · change (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0) ∧ (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 / es.alphaEpr) ∧
          (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 / es.alphaEpr)
        norm_num [es]
  have hOrigStar : IsOrigFeasible P φStar xStar := by
    intro k; cases k
    · refine ⟨fun b ↦ ?_, fun _ _ ↦ ?_⟩
      · fin_cases b <;> norm_num [ee, φStar]
      · simp [ee, φStar, xStar]; norm_num
    · refine ⟨⟨by norm_num [φStar], by norm_num [pv, φStar]⟩, fun _ t ↦ ?_⟩
      fin_cases t <;> norm_num [pv, φStar, xStar]
    · refine ⟨⟨by norm_num [φStar], by norm_num [dr, φStar]⟩, fun _ t ↦ ?_⟩
      fin_cases t <;> norm_num [dr, φStar, xStar]
    · refine ⟨⟨by norm_num [φStar], by norm_num [es, φStar]⟩,
        ⟨⟨by norm_num [es], by norm_num [es]⟩, fun a t ht ↦ ?_, fun a ↦ ?_, fun a t ↦ ?_⟩⟩
      · fin_cases a <;> fin_cases t <;>
          first | (dsimp at ht; omega) | (dsimp [es, xStar, xEsStar]; norm_num)
      · fin_cases a <;> simp [es, φStar, xStar, xEsStar, Finset.sum_filter]; norm_num
      · fin_cases a <;> fin_cases t <;> dsimp [es, xStar, xEsStar] <;> norm_num
  have hprop : ∀ m : Fin 2, IsOrigFeasible P (φProp m) (xProp m) := fun m ↦ by
    fin_cases m
    · simpa [φProp, xProp] using hOrig0
    · simpa [φProp, xProp] using hOrigStar
  have hMasterFeas : IsMasterFixedFeasible P xProp 1 lamStar lpStar := by
    refine ⟨by decide, fun m ↦ by fin_cases m <;> norm_num [lamStar],
      by simp [Fin.sum_univ_two, lamStar], fun a t ↦ ?_, fun a ha ↦ ?_⟩
    · fin_cases a <;> fin_cases t <;>
        simp [P, fourTech_ee, fourTech_pv, fourTech_dr, fourTech_es, sum_nwaKind,
          proposalLoad_apply, Fin.sum_univ_two, lamStar, xProp, xStar, xEsStar, lpStar,
          ee, pv, dr, es] <;> norm_num
    · have ha0 : a = 0 := Fin.ext (by omega); subst ha0; norm_num [P, lpStar]
  have hπ₁Nonneg : ∀ a t, 0 ≤ π₁ a t := fun a t ↦ by fin_cases a <;> fin_cases t <;> norm_num [π₁]
  have hPeakDual : ∀ a : Fin 2, if a.1 < 1 then cPeak a ≤ ∑ t : Fin 2, π₁ a t
      else ∑ t : Fin 2, π₁ a t = cPeak a := fun a ↦ by
    fin_cases a <;> norm_num [cPeak, π₁, Fin.sum_univ_two]
  have hEeLower : ∀ (φ : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      φ ∈ (P.tech .ee).invSet → x ∈ (P.tech .ee).opSet φ →
      (-60 : ℝ) ≤ dwSubproblemObj P .ee π₁ φ x := by
    intro φ x hφ hx
    have hx00 : x 0 0 = 60 * (φ 0 + φ 1) := by
      have h : x 0 0 = ee.acc 0 0 * ee.baseLoad0 0 * ∑ b : Fin 2, φ b := hx 0 0
      dsimp [ee] at h; rw [Fin.sum_univ_two] at h; linarith
    have hx10 : x 1 0 = 60 * (φ 0 + φ 1) := by
      have h : x 1 0 = ee.acc 1 0 * ee.baseLoad0 0 * ∑ b : Fin 2, φ b := hx 1 0
      dsimp [ee] at h; rw [Fin.sum_univ_two] at h; linarith
    change (-60 : ℝ) ≤ 0 + eeInvCost ee φ + ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * (-x a t)
    simp only [ee, π₁, Fin.sum_univ_two, eeInvCost_apply]
    rw [hx00, hx10]
    have h0 := hφ 0; have h1 := hφ 1
    dsimp [ee] at h0 h1
    norm_num
    linarith [h0.1, h0.2, h1.1, h1.2]
  have hPvLower : ∀ (φ : ℝ) (x : Fin 2 → Fin 2 → ℝ),
      φ ∈ (P.tech .pv).invSet → x ∈ (P.tech .pv).opSet φ →
      (-10 : ℝ) ≤ dwSubproblemObj P .pv π₁ φ x := by
    intro φ x hφ hx
    have hφ' : 0 ≤ φ ∧ φ ≤ 4 := hφ
    have hx00 : x 0 0 = 0.5 * φ := hx 0 0
    have hx10 : x 1 0 = 0.5 * φ := hx 1 0
    change (-10 : ℝ) ≤ 0 + pvInvCost pv φ + ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * (-x a t)
    simp only [pvInvCost_apply, pv, π₁, Fin.sum_univ_two]; rw [hx00, hx10]
    norm_num; linarith [hφ'.1, hφ'.2]
  have hDrLower : ∀ (φ : ℝ) (x : Fin 2 → Fin 2 → ℝ),
      φ ∈ (P.tech .dr).invSet → x ∈ (P.tech .dr).opSet φ →
      (-20 : ℝ) ≤ dwSubproblemObj P .dr π₁ φ x := by
    intro φ x hφ hx
    have hφ' : 0 ≤ φ ∧ φ ≤ 2 := hφ
    have h00 : 0 ≤ x 0 0 ∧ x 0 0 ≤ φ := hx 0 0
    have h10 : 0 ≤ x 1 0 ∧ x 1 0 ≤ φ := hx 1 0
    change (-20 : ℝ) ≤ 0 + drInvCost dr φ + ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * drLoad dr x a t
    simp only [drInvCost_apply, dr, drLoad_apply, π₁, Fin.sum_univ_two]
    norm_num; linarith [hφ'.1, hφ'.2, h00.2, h10.2]
  have hEsLower : ∀ (φ : ℝ) (x : EsOp 2 2),
      φ ∈ (P.tech .es).invSet → x ∈ (P.tech .es).opSet φ →
      (-29.86 : ℝ) ≤ dwSubproblemObj P .es π₁ φ x := by
    intro φ x hφ hx
    have hφ' : 0 ≤ φ ∧ φ ≤ 8 := hφ
    rcases hx with ⟨_, _, hcap, hbox⟩
    have hc0 : x.capYear 0 = φ := by
      have h := hcap 0
      simpa using h
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ k.1 < 1) = {0} := by
      ext k; fin_cases k <;> simp
    have hc1 : x.capYear 1 = φ - 0.028 * ∑ t : Fin 2, (x.charge 0 t + x.discharge 0 t) := by
      have h := hcap 1; dsimp [es] at h; rw [hfilt, Finset.sum_singleton] at h; exact h
    have h00 := hbox 0 0; have h01 := hbox 0 1; have h10 := hbox 1 0
    dsimp [es] at h00 h01 h10
    change (-29.86 : ℝ) ≤ 0 + esInvCost es φ + ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * esLoad x a t
    simp only [esInvCost_apply, es, esLoad_apply, π₁, Fin.sum_univ_two]
    rw [Fin.sum_univ_two] at hc1
    norm_num
    linarith [hφ'.1, hφ'.2, h00.2.1.1, h00.2.2.1, h00.2.2.2, h01.2.1.1, h01.2.2.1,
      h10.2.1.1, h10.2.2.2]
  have hValEe : dwSubproblemValue P .ee π₁ = -60 := le_antisymm
    (csInf_le ⟨-60, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hEeLower φ x hφ hx⟩
      ⟨φStar .ee, xStar .ee, (hOrigStar .ee).1, (hOrigStar .ee).2, by
        rw [dwSubproblemObj_apply]
        change 0 + eeInvCost ee (φStar .ee) +
          ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * (-xStar .ee a t) = -60
        simp [ee, π₁, φStar, xStar, Fin.sum_univ_two]; norm_num⟩)
    (le_csInf ⟨_, φStar .ee, xStar .ee, (hOrigStar .ee).1, (hOrigStar .ee).2, rfl⟩
      fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hEeLower φ x hφ hx)
  have hValPv : dwSubproblemValue P .pv π₁ = -10 := le_antisymm
    (csInf_le ⟨-10, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hPvLower φ x hφ hx⟩
      ⟨φStar .pv, xStar .pv, (hOrigStar .pv).1, (hOrigStar .pv).2, by
        rw [dwSubproblemObj_apply]
        change 0 + pvInvCost pv (φStar .pv) +
          ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * (-xStar .pv a t) = -10
        simp [pv, π₁, φStar, xStar, Fin.sum_univ_two]; norm_num⟩)
    (le_csInf ⟨_, φStar .pv, xStar .pv, (hOrigStar .pv).1, (hOrigStar .pv).2, rfl⟩
      fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hPvLower φ x hφ hx)
  have hValDr : dwSubproblemValue P .dr π₁ = -20 := le_antisymm
    (csInf_le ⟨-20, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hDrLower φ x hφ hx⟩
      ⟨φStar .dr, xStar .dr, (hOrigStar .dr).1, (hOrigStar .dr).2, by
        rw [dwSubproblemObj_apply]
        change 0 + drInvCost dr (φStar .dr) +
          ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * drLoad dr (xStar .dr) a t = -20
        simp [dr, π₁, φStar, xStar, Fin.sum_univ_two]; norm_num⟩)
    (le_csInf ⟨_, φStar .dr, xStar .dr, (hOrigStar .dr).1, (hOrigStar .dr).2, rfl⟩
      fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hDrLower φ x hφ hx)
  have hValEs : dwSubproblemValue P .es π₁ = -29.86 := le_antisymm
    (csInf_le ⟨-29.86, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hEsLower φ x hφ hx⟩
      ⟨φStar .es, xStar .es, (hOrigStar .es).1, (hOrigStar .es).2, by
        rw [dwSubproblemObj_apply]
        change 0 + esInvCost es (φStar .es) +
          ∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * esLoad (xStar .es) a t = -29.86
        simp [es, π₁, φStar, xStar, xEsStar, Fin.sum_univ_two]; norm_num⟩)
    (le_csInf ⟨_, φStar .es, xStar .es, (hOrigStar .es).1, (hOrigStar .es).2, rfl⟩
      fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hEsLower φ x hφ hx)
  have hMatch : masterObj P φProp xProp lamStar lpStar 1 =
      (∑ a : Fin 2, ∑ t : Fin 2, π₁ a t * P.baseLoad a t) -
        (∑ a ∈ Finset.univ.filter (fun a : Fin 2 ↦ a.1 < 1),
          ((∑ t : Fin 2, π₁ a t) - cPeak a) * P.peakLimit) -
        119.86 + capExPresentCost P.capExCost P.discountRate 1 := by
    have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ a.1 < 1) = {0} := by
      ext a; fin_cases a <;> simp
    rw [masterObj_apply, hfilt, Finset.sum_singleton]
    simp only [proposalCost_apply, sum_nwaKind, Fin.sum_univ_two, lamStar, φProp, xProp, φStar,
      xStar, xEsStar, lpStar, P, fourTech_ee, fourTech_pv, fourTech_dr, fourTech_es,
      ee, pv, dr, es, π₁, cPeak]
    norm_num
  have hBddSub : ∀ i : NwaKind, BddBelow (dwSubproblemObjSet P i π₁) := fun i ↦ by
    cases i
    · exact ⟨-60, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hEeLower φ x hφ hx⟩
    · exact ⟨-10, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hPvLower φ x hφ hx⟩
    · exact ⟨-20, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hDrLower φ x hφ hx⟩
    · exact ⟨-29.86, fun _ ⟨φ, x, hφ, hx, hv⟩ ↦ hv ▸ hEsLower φ x hφ hx⟩
  have hPricing := master_dw_pricing_optimality_of_dwSubproblemValue
    (isConvexNwaTech_fourTech ee pv dr es) hopCost hpeak hprop hMasterFeas hπ₁Nonneg hPeakDual
    hMatch hBddSub (by rw [sum_nwaKind, hValEe, hValPv, hValDr, hValEs]; norm_num)
  have hCombPhi : (fun k ↦ ∑ m : Fin 2, lamStar m • φProp m k) = φStar := by
    ext k; cases k <;> simp [Fin.sum_univ_two, lamStar, φProp]
  have hCombX : (fun k ↦ ∑ m : Fin 2, lamStar m • xProp m k) = xStar := by
    ext k; cases k <;> simp [Fin.sum_univ_two, lamStar, xProp]
  have hInr := localDualFun_inr_eq_of_linear P (j := 1) (by decide) hpeak hπ₁Nonneg hPeakDual
  have hDualSep := dualFun_eq_sum_dwSubproblemValue (P := P) (j := 1) (by decide)
    (fun i ↦ ⟨(0, 0), (hOrig0 i).1, (hOrig0 i).2⟩) π₁ hBddSub hInr.1
  have hDualEq : Optimization.dualFun (nwaBlockCost P 1) (nwaBlockCoupling P) (nwaCouplingRhs P)
      (nwaBlockSet P 1) (WithLp.toLp 2 (Function.uncurry π₁)) = fixedCapExProblemValue P 1 := by
    rw [hDualSep, hInr.2, sum_nwaKind, hValEe, hValPv, hValDr, hValEs, ← hPricing.2.2.1,
      hPricing.2.2.2, hMatch]
    ring
  have hBarFeasStar : IsFixedCapExFeasible P 1 φStar xStar lpStar := by
    have h1 := hPricing.1
    change IsFixedCapExFeasible P 1 (fun i ↦ ∑ k : Fin 2, lamStar k • φProp k i)
      (fun i ↦ ∑ k : Fin 2, lamStar k • xProp k i) lpStar at h1
    rwa [hCombPhi, hCombX] at h1
  have hBarOptStar : ∀ φ x lp, IsFixedCapExFeasible P 1 φ x lp →
      epigraphObj P φStar xStar lpStar 1 ≤ epigraphObj P φ x lp 1 := fun φ x lp hf ↦ by
    have h2 := hPricing.2.1 φ x lp hf
    change epigraphObj P (fun i ↦ ∑ k : Fin 2, lamStar k • φProp k i)
      (fun i ↦ ∑ k : Fin 2, lamStar k • xProp k i) lpStar 1 ≤ epigraphObj P φ x lp 1 at h2
    rwa [hCombPhi, hCombX] at h2
  have hMaster1 : masterFixedValue P φProp xProp 1 = fixedCapExProblemValue P 1 :=
    masterFixedValue_eq_fixedCapExProblemValue_of_contains (isConvexNwaTech_fourTech ee pv dr es)
      hopCost hprop hBarFeasStar hBarOptStar ⟨1, rfl, rfl⟩
  have hEmpty2 : fixedCapExObjSet P 2 = ∅ := by
    ext v; simp only [mem_fixedCapExObjSet_iff, isFixedCapExFeasible_iff,
      isEpigraphFeasible_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro φ x lp ⟨hOrig, hload, hlim, _⟩ _
    let φEe : Fin 2 → ℝ := φ .ee; let xEe : Fin 2 → Fin 2 → ℝ := x .ee
    let φPv : ℝ := φ .pv; let xPv : Fin 2 → Fin 2 → ℝ := x .pv
    let φDr : ℝ := φ .dr; let xDr : Fin 2 → Fin 2 → ℝ := x .dr
    let φEs : ℝ := φ .es; let xEs : EsOp 2 2 := x .es
    have h10 := hload 1 0; have hlim1 := hlim 1 (by decide)
    rw [NwaPlanningProblem.totalLoad_apply, sum_nwaKind] at h10
    have hee : (-12 : ℝ) ≤ -xEe 1 0 := by
      have hm : xEe 1 0 = 60 * (φEe 0 + φEe 1) := by
        have h := (hOrig .ee).2 1 0
        have heq : xEe 1 0 = ee.acc 1 0 * ee.baseLoad0 0 * ∑ b : Fin 2, φEe b := h
        rw [Fin.sum_univ_two] at heq; dsimp [ee] at heq; linarith
      have h0 : 0 ≤ φEe 0 ∧ φEe 0 ≤ 0.1 := (hOrig .ee).1 0
      have h1 : 0 ≤ φEe 1 ∧ φEe 1 ≤ 0.1 := (hOrig .ee).1 1
      linarith [h0.2, h1.2]
    have hpv : (-2 : ℝ) ≤ -xPv 1 0 := by
      have hm : xPv 1 0 = 0.5 * φPv := by
        have h := (hOrig .pv).2 1 0; exact h
      have hcap : 0 ≤ φPv ∧ φPv ≤ 4 := (hOrig .pv).1
      linarith [hcap.2]
    have hdr : (-2 : ℝ) ≤ -xDr 1 0 := by
      have hm : 0 ≤ xDr 1 0 ∧ xDr 1 0 ≤ φDr := (hOrig .dr).2 1 0
      have hcap : 0 ≤ φDr ∧ φDr ≤ 2 := (hOrig .dr).1
      linarith [hcap.2, hm.2]
    have hes : (-2 : ℝ) ≤ xEs.charge 1 0 - xEs.discharge 1 0 := by
      rcases (hOrig .es).2 with ⟨_, _, hcap, hbox⟩
      have hinv : 0 ≤ φEs ∧ φEs ≤ 8 := (hOrig .es).1
      have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ k < 1) = {0} := by
        ext k; fin_cases k <;> simp
      have hc1 : xEs.capYear 1 =
          φEs - 0.028 * ∑ t : Fin 2, (xEs.charge 0 t + xEs.discharge 0 t) := by
        have h : xEs.capYear 1 = φEs - es.betaEsd *
            ∑ k ∈ Finset.univ.filter (· < (1 : Fin 2)),
              ∑ t : Fin 2, (xEs.charge k t + xEs.discharge k t) := hcap 1
        dsimp [es] at h; rw [hfilt, Finset.sum_singleton] at h; exact h
      have hb10 := hbox 1 0; have hb00 := hbox 0 0; have hb01 := hbox 0 1
      dsimp [es] at hb10 hb00 hb01
      rw [Fin.sum_univ_two] at hc1
      linarith [hinv.2, hb00.2.1.1, hb00.2.2.1, hb01.2.1.1, hb01.2.2.1, hb10.2.1.1, hb10.2.2.2]
    change 80 + (-xEe 1 0 + -xPv 1 0 + -xDr 1 0 + (xEs.charge 1 0 - xEs.discharge 1 0)) ≤
      lp 1 at h10
    dsimp [P] at hlim1; linarith
  have hP0Lower : ∀ φ x lp, IsFixedCapExFeasible P 0 φ x lp →
      (3520 : ℝ) ≤ epigraphObj P φ x lp 0 := by
    intro φ x lp ⟨hOrig, hload, _, _⟩
    let φEe : Fin 2 → ℝ := φ .ee; let xEe : Fin 2 → Fin 2 → ℝ := x .ee
    let φPv : ℝ := φ .pv; let xPv : Fin 2 → Fin 2 → ℝ := x .pv
    let φDr : ℝ := φ .dr; let xDr : Fin 2 → Fin 2 → ℝ := x .dr
    let φEs : ℝ := φ .es; let xEs : EsOp 2 2 := x .es
    have hee_load : ∀ a, xEe a 0 = 60 * (φEe 0 + φEe 1) := fun a ↦ by
      have h := (hOrig .ee).2 a 0
      have heq : xEe a 0 = ee.acc a 0 * ee.baseLoad0 0 * ∑ b : Fin 2, φEe b := h
      rw [Fin.sum_univ_two] at heq; dsimp [ee] at heq; linarith
    have hee0 : 0 ≤ eeInvCost ee φEe - 20 * 60 * (φEe 0 + φEe 1) := by
      have h0 : 0 ≤ φEe 0 ∧ φEe 0 ≤ 0.1 := (hOrig .ee).1 0
      have h1 : 0 ≤ φEe 1 ∧ φEe 1 ≤ 0.1 := (hOrig .ee).1 1
      simp only [eeInvCost_apply, ee, Fin.sum_univ_two]; norm_num; linarith [h0.1, h1.1]
    have hpv0 : 0 ≤ pvInvCost pv φPv - 10 * (xPv 0 0 + xPv 1 0) := by
      have hcap : 0 ≤ φPv ∧ φPv ≤ 4 := (hOrig .pv).1
      have hx0 : xPv 0 0 = 0.5 * φPv := (hOrig .pv).2 0 0
      have hx1 : xPv 1 0 = 0.5 * φPv := (hOrig .pv).2 1 0
      simp only [pvInvCost_apply, pv]; rw [hx0, hx1]; linarith [hcap.1]
    have hdr0 : 0 ≤ drInvCost dr φDr - 10 * (xDr 0 0 + xDr 1 0) := by
      have hcap : 0 ≤ φDr ∧ φDr ≤ 2 := (hOrig .dr).1
      have hx0 : 0 ≤ xDr 0 0 ∧ xDr 0 0 ≤ φDr := (hOrig .dr).2 0 0
      have hx1 : 0 ≤ xDr 1 0 ∧ xDr 1 0 ≤ φDr := (hOrig .dr).2 1 0
      simp only [drInvCost_apply, dr]; linarith [hcap.1, hx0.2, hx1.2]
    have hes0 : 0 ≤ esInvCost es φEs +
        10 * (xEs.charge 0 0 - xEs.discharge 0 0) +
        10 * (xEs.charge 1 0 - xEs.discharge 1 0) := by
      rcases (hOrig .es).2 with ⟨_, _, hcap, hbox⟩
      have hinv : 0 ≤ φEs ∧ φEs ≤ 8 := (hOrig .es).1
      have hc0 : xEs.capYear 0 = φEs := by
        have h := hcap 0
        have h0 : xEs.capYear 0 = φEs - es.betaEsd * ∑ k ∈ Finset.univ.filter (· < (0 : Fin 2)),
            ∑ t : Fin 2, (xEs.charge k t + xEs.discharge k t) := h
        have hfilt0 : (Finset.univ.filter fun k : Fin 2 ↦ k < 0) = ∅ := by ext k; simp
        rw [hfilt0, Finset.sum_empty, mul_zero, sub_zero] at h0
        exact h0
      have hfilt1 : (Finset.univ.filter fun k : Fin 2 ↦ k < 1) = {0} := by
        ext k; fin_cases k <;> simp
      have hc1 : xEs.capYear 1 =
          φEs - 0.028 * ∑ t : Fin 2, (xEs.charge 0 t + xEs.discharge 0 t) := by
        have h : xEs.capYear 1 = φEs - es.betaEsd *
            ∑ k ∈ Finset.univ.filter (· < (1 : Fin 2)),
              ∑ t : Fin 2, (xEs.charge k t + xEs.discharge k t) := hcap 1
        dsimp [es] at h; rw [hfilt1, Finset.sum_singleton] at h; exact h
      have hb00 := hbox 0 0; have hb01 := hbox 0 1; have hb10 := hbox 1 0
      dsimp [es] at hb00 hb01 hb10
      rw [Fin.sum_univ_two] at hc1
      simp only [esInvCost_apply, es]
      linarith [hinv.1, hb00.2.1.1, hb00.2.2.1, hb00.2.2.2, hb01.2.1.1, hb01.2.2.1,
        hb10.2.1.1, hb10.2.2.2]
    have hl0 := hload 0 0; have hl1 := hload 1 0
    rw [NwaPlanningProblem.totalLoad_apply, sum_nwaKind] at hl0 hl1
    change 72 + (-xEe 0 0 + -xPv 0 0 + -xDr 0 0 + (xEs.charge 0 0 - xEs.discharge 0 0)) ≤
      lp 0 at hl0
    change 80 + (-xEe 1 0 + -xPv 1 0 + -xDr 1 0 + (xEs.charge 1 0 - xEs.discharge 1 0)) ≤
      lp 1 at hl1
    rw [hee_load 0] at hl0; rw [hee_load 1] at hl1
    rw [epigraphObj_apply, sum_nwaKind]
    change (3520 : ℝ) ≤ (0 + eeInvCost ee φEe) + (0 + pvInvCost pv φPv) +
      (0 + drInvCost dr φDr) + (0 + esInvCost es φEs) +
      (∑ a : Fin 2, 10 * lp a) + capExPresentCost P.capExCost P.discountRate 0
    rw [Fin.sum_univ_two, capExPresentCost_zero]
    dsimp [P]
    simp only [eeInvCost_apply, ee, Fin.sum_univ_two, pvInvCost_apply, pv,
      drInvCost_apply, dr, esInvCost_apply, es] at hee0 hpv0 hdr0 hes0 ⊢
    linarith
  have hP0Ge : 3520 ≤ fixedCapExProblemValue P 0 := by
    have hFeasZero : IsFixedCapExFeasible P 0 0 0 (fun a ↦ if a = 0 then 72 else 80) := by
      refine ⟨hOrig0, fun a t ↦ ?_, fun _ ha ↦ by omega, Nat.zero_le 2⟩
      rw [NwaPlanningProblem.totalLoad_apply, sum_nwaKind]
      change P.baseLoad a t + (eeLoad (0 : Fin 2 → Fin 2 → ℝ) a t +
        pvLoad (0 : Fin 2 → Fin 2 → ℝ) a t + drLoad dr (0 : Fin 2 → Fin 2 → ℝ) a t +
        esLoad (0 : EsOp 2 2) a t) ≤ if a = 0 then 72 else 80
      rw [eeLoad_apply, pvLoad_apply, drLoad_apply, esLoad_apply]
      fin_cases a <;> fin_cases t <;> simp [P] <;> norm_num
    exact le_csInf ⟨_, 0, 0, fun a ↦ if a = 0 then 72 else 80, hFeasZero, rfl⟩
      fun _ ⟨φ, x, lp, hf, hv⟩ ↦ hv ▸ hP0Lower φ x lp hf
  have h1val : epigraphObj P φStar xStar lpStar 1 = 1580.14 + 2000 / 1.1 := by
    rw [epigraphObj_apply, sum_nwaKind]
    simp [P, fourTech_ee, fourTech_pv, fourTech_dr, fourTech_es, ee, pv, dr, es,
      φStar, lpStar, Fin.sum_univ_two, capExPresentCost_apply]
    norm_num
  have hP1LtP0 : fixedCapExProblemValue P 1 < fixedCapExProblemValue P 0 := by
    have hP1Val : fixedCapExProblemValue P 1 = 1580.14 + 2000 / 1.1 := by
      rw [← hPricing.2.2.1, hCombPhi, hCombX, h1val]
    rw [hP1Val]; linarith [hP0Ge]
  have hEpiOpt : ∀ φ x lp δ, IsEpigraphFeasible P φ x lp δ →
      epigraphObj P φStar xStar lpStar 1 ≤ epigraphObj P φ x lp δ := by
    intro φ x lp δ hfeas
    have hδle : δ ≤ 2 := hfeas.2.2.2
    interval_cases δ
    · linarith [hP0Lower φ x lp hfeas, h1val]
    · exact hBarOptStar φ x lp hfeas
    · exfalso; have hmem : epigraphObj P φ x lp 2 ∈ fixedCapExObjSet P 2 := ⟨φ, x, lp, hfeas, rfl⟩
      rw [hEmpty2] at hmem; exact hmem
  have hMasterEq : sInf (masterObjSet P φProp xProp) = sInf (epigraphObjSet P) :=
    sInf_masterObjSet_eq_sInf_epigraphObjSet_of_contains (isConvexNwaTech_fourTech ee pv dr es)
      hopCost hprop hBarFeasStar hEpiOpt ⟨1, rfl, rfl⟩
  refine ⟨φProp, xProp, lamStar, lpStar, isConvexNwaTech_fourTech ee pv dr es, hprop, hMasterFeas,
    hValEe, hValPv, hValDr, hValEs, hPricing.1, hPricing.2.1, hDualEq, hMaster1, hMasterEq,
    hEmpty2, hP1LtP0⟩

end Witnesses

end Papers.arxiv_1906_01867
