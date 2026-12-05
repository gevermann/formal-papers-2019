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

public import Papers.arxiv_1906_01867.Reformulation
public import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Analysis.Convex.Jensen

/-!
# Dantzig–Wolfe and Lagrangian Dual Decomposition for NWA Planning

This module formalizes the master decomposition theory, Lagrangian dual decomposition bridge, and
LP column-generation optimality conditions for the deterministic non-wire alternatives (NWAs)
planning problem:

1. **Dantzig–Wolfe proposals and NWA subproblems**: cost proposals `proposalCost`, load proposals
   `proposalLoad`, and technology subproblem objective/value `dwSubproblemObj` and
   `dwSubproblemValue`.
2. **DWDA master problem and `A + 1` decomposition**: master feasibility `IsMasterFeasible`, master
   objective `masterObj`, fixed-expansion-year master subproblems `M(j)` (`IsMasterFixedFeasible`,
   `masterFixedValue`, convexity of feasible sets and objectives), and the exact reduction across
   `j ∈ Finset.range (A + 1)` (`sInf_masterObjSet_eq_sInf_masterFixedValue`).
3. **Convex-combination upper bound and full-proposal equivalence**: feasibility and objective upper
   bounds for convex combinations of feasible NWA proposals (`convexComb_feasible_of_proposals`,
   `sInf_epigraphObjSet_le_masterObj`), and exact master-to-epigraph equivalence when optimal or
   infimizing proposals lie in the pool (`sInf_masterObjSet_eq_sInf_epigraphObjSet_of_contains`,
   `sInf_masterObjSet_eq_sInf_epigraphObjSet_of_eps_contains`).
4. **Lagrangian dual decomposition bridge**: `(ι ⊕ Unit)`-block constraint-coupled reformulation
   of `P(j)` (`NwaBlockVar`, `nwaBlockSet`, `nwaBlockCost`, `nwaBlockCoupling`, `nwaCouplingRhs`),
   blockwise separability into `dwSubproblemValue` (`dualFun_eq_sum_dwSubproblemValue`), weak
   duality (`dualFun_le_sInf_fixedCapEx`), and linear peak-cost dual evaluation.
5. **LP master duality and DWDA column-generation optimality**: inequality-form LP realization of
   `M(j)` via `lp = lp⁺ - lp⁻` (`masterLpMatrix`, `masterLpRhs`, `masterLpCost`), strong duality
   multiplier extraction (`exists_master_lp_optimal_and_dual_of_bddBelow`), and the reduced-cost
   global optimality certificate (`master_dw_pricing_optimality`).

Subproblem variable-coupling Benders decomposition and nontrivial joint four-technology witnesses
are formalized in `Papers.arxiv_1906_01867.DecompositionBenchmarks`.

## Main declarations

- `proposalCost`, `proposalLoad`, `dwSubproblemObj`, `dwSubproblemObjSet`, `dwSubproblemValue`.
- `IsMasterFeasible`, `masterObj`, `masterObjSet`, `IsMasterFixedFeasible`, `masterFixedObjSet`,
  `masterFixedValue`, `convex_masterFixedFeasibleSet`, `convexOn_masterObj_fixed`,
  `sInf_masterObjSet_eq_sInf_masterFixedValue`.
- `convexComb_feasible_of_proposals`, `sInf_epigraphObjSet_le_masterObj`,
  `sInf_masterObjSet_eq_sInf_epigraphObjSet_of_contains`,
  `sInf_masterObjSet_eq_sInf_epigraphObjSet_of_eps_contains`.
- `NwaBlockVar`, `nwaBlockSet`, `nwaBlockCost`, `nwaBlockCoupling`, `nwaCouplingRhs`,
  `dualFun_eq_sum_dwSubproblemValue`, `dualFun_le_sInf_fixedCapEx`.
- `MasterLpVar`, `MasterLpRow`, `masterLpMatrix`, `masterLpRhs`, `masterLpCost`,
  `exists_master_lp_optimal_and_dual_of_bddBelow`, `master_dw_pricing_optimality`,
  `master_dw_pricing_optimality_of_dwSubproblemValue`, `dw_column_generation_step_dichotomy`.

## Source correspondence

Corresponds to Section V (`Solution_technique.tex`) and Appendix D (`Appendices.tex`, Eq. (13)
and fixed-year master decomposition).

## Formalization Notes

In `Appendices.tex` Appendix D (final paragraph), the master decomposition text writes both
`|𝒜| + 1` linear problems and `P(j) ∀ j ∈ 𝒜`, omitting `j = 0`;
`sInf_masterObjSet_eq_sInf_masterFixedValue` ranges over `j ∈ Finset.range (A + 1)` (`0 ≤ j ≤ A`).
See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1906_01867

open scoped BigOperators InnerProductSpace Matrix
open PaperLib

/-! ### 1. Dantzig–Wolfe Proposals and Technology Subproblems -/

section ProposalsAndSubproblems

variable {A T K : ℕ} {ι : Type*} {Inv Op : ι → Type*}

/-- Cost proposal `k` summing operating and investment costs across all NWA technologies. -/
noncomputable def proposalCost [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (k : Fin K) : ℝ :=
  ∑ i : ι, (P.opCost i (xProp k i) + (P.tech i).invCost (φProp k i))

lemma proposalCost_def [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (k : Fin K) :
    proposalCost P φProp xProp k =
      ∑ i : ι, (P.opCost i (xProp k i) + (P.tech i).invCost (φProp k i)) := rfl

@[simp, grind =] lemma proposalCost_apply [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (k : Fin K) :
    proposalCost P φProp xProp k =
      ∑ i : ι, (P.opCost i (xProp k i) + (P.tech i).invCost (φProp k i)) := rfl

/-- Aggregate load contribution of proposal `k` at year `a` and interval `t`. -/
noncomputable def proposalLoad [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (k : Fin K) (a : Fin A) (t : Fin T) : ℝ :=
  ∑ i : ι, (P.tech i).load (xProp k i) a t

lemma proposalLoad_def [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (k : Fin K) (a : Fin A) (t : Fin T) :
    proposalLoad P xProp k a t = ∑ i : ι, (P.tech i).load (xProp k i) a t := rfl

@[simp, grind =] lemma proposalLoad_apply [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (k : Fin K) (a : Fin A) (t : Fin T) :
    proposalLoad P xProp k a t = ∑ i : ι, (P.tech i).load (xProp k i) a t := rfl

/-- Objective of the Dantzig–Wolfe subproblem for technology `i` with penalty multipliers `π₁`. -/
noncomputable def dwSubproblemObj (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) (φ_i : Inv i) (x_i : Op i) : ℝ :=
  P.opCost i x_i + (P.tech i).invCost φ_i +
    ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load x_i a t

lemma dwSubproblemObj_def (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) (φ_i : Inv i) (x_i : Op i) :
    dwSubproblemObj P i π₁ φ_i x_i = P.opCost i x_i + (P.tech i).invCost φ_i +
      ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load x_i a t := rfl

@[simp, grind =] lemma dwSubproblemObj_apply (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) (φ_i : Inv i) (x_i : Op i) :
    dwSubproblemObj P i π₁ φ_i x_i = P.opCost i x_i + (P.tech i).invCost φ_i +
      ∑ a : Fin A, ∑ t : Fin T, π₁ a t * (P.tech i).load x_i a t := rfl

/-- Set of achievable objective values of the Dantzig–Wolfe subproblem for technology `i`. -/
def dwSubproblemObjSet (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) : Set ℝ :=
  {v | ∃ φ_i x_i, φ_i ∈ (P.tech i).invSet ∧ x_i ∈ (P.tech i).opSet φ_i ∧
    dwSubproblemObj P i π₁ φ_i x_i = v}

lemma dwSubproblemObjSet_def (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) :
    dwSubproblemObjSet P i π₁ = {v | ∃ φ_i x_i, φ_i ∈ (P.tech i).invSet ∧
      x_i ∈ (P.tech i).opSet φ_i ∧ dwSubproblemObj P i π₁ φ_i x_i = v} := rfl

@[simp, grind =] lemma mem_dwSubproblemObjSet_iff {P : NwaPlanningProblem A T ι Inv Op} {i : ι}
    {π₁ : Fin A → Fin T → ℝ} {v : ℝ} :
    v ∈ dwSubproblemObjSet P i π₁ ↔ ∃ φ_i x_i, φ_i ∈ (P.tech i).invSet ∧
      x_i ∈ (P.tech i).opSet φ_i ∧ dwSubproblemObj P i π₁ φ_i x_i = v := Iff.rfl

/-- Infimal objective value of the Dantzig–Wolfe subproblem for technology `i`. -/
noncomputable def dwSubproblemValue (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) : ℝ :=
  sInf (dwSubproblemObjSet P i π₁)

lemma dwSubproblemValue_def (P : NwaPlanningProblem A T ι Inv Op) (i : ι)
    (π₁ : Fin A → Fin T → ℝ) :
    dwSubproblemValue P i π₁ = sInf (dwSubproblemObjSet P i π₁) := rfl

theorem dwSubproblemValue_le_of_feasible {P : NwaPlanningProblem A T ι Inv Op} {i : ι}
    {π₁ : Fin A → Fin T → ℝ} (hbdd : BddBelow (dwSubproblemObjSet P i π₁))
    {φ_i : Inv i} {x_i : Op i} (hφ : φ_i ∈ (P.tech i).invSet) (hx : x_i ∈ (P.tech i).opSet φ_i) :
    dwSubproblemValue P i π₁ ≤ dwSubproblemObj P i π₁ φ_i x_i :=
  csInf_le hbdd ⟨φ_i, x_i, hφ, hx, rfl⟩

theorem sum_dwSubproblemObj_eq [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (π₁ : Fin A → Fin T → ℝ) (φ : ∀ i, Inv i) (x : ∀ i, Op i) :
    ∑ i : ι, dwSubproblemObj P i π₁ (φ i) (x i) =
      (∑ i : ι, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * ∑ i : ι, (P.tech i).load (x i) a t := by
  simp only [dwSubproblemObj_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm

theorem sum_dwSubproblemObj_proposal_eq [Fintype ι] (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (π₁ : Fin A → Fin T → ℝ)
    (k : Fin K) :
    ∑ i : ι, dwSubproblemObj P i π₁ (φProp k i) (xProp k i) =
      proposalCost P φProp xProp k +
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * proposalLoad P xProp k a t :=
  sum_dwSubproblemObj_eq P π₁ (φProp k) (xProp k)

end ProposalsAndSubproblems

/-! ### 2. DWDA Master Problem and Fixed-Expansion-Year Decomposition -/

section MasterProblem

variable {A T K : ℕ} {ι : Type*} {Inv Op : ι → Type*} [Fintype ι]

/-- Feasibility predicate for the Dantzig–Wolfe master problem. -/
def IsMasterFeasible (P : NwaPlanningProblem A T ι Inv Op) (xProp : Fin K → ∀ i, Op i)
    (lam : Fin K → ℝ) (lp : Fin A → ℝ) (δ : ℕ) : Prop :=
  δ ≤ A ∧ (∀ k : Fin K, 0 ≤ lam k) ∧ (∑ k : Fin K, lam k = 1) ∧
    (∀ a t, P.baseLoad a t + ∑ k : Fin K, lam k * proposalLoad P xProp k a t ≤ lp a) ∧
    (∀ a : Fin A, a.1 < δ → lp a ≤ P.peakLimit)

lemma isMasterFeasible_def (P : NwaPlanningProblem A T ι Inv Op) (xProp : Fin K → ∀ i, Op i)
    (lam : Fin K → ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsMasterFeasible P xProp lam lp δ ↔ δ ≤ A ∧ (∀ k : Fin K, 0 ≤ lam k) ∧
      (∑ k : Fin K, lam k = 1) ∧
      (∀ a t, P.baseLoad a t + ∑ k : Fin K, lam k * proposalLoad P xProp k a t ≤ lp a) ∧
      (∀ a : Fin A, a.1 < δ → lp a ≤ P.peakLimit) := Iff.rfl

@[simp, grind =] lemma isMasterFeasible_iff (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (lam : Fin K → ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsMasterFeasible P xProp lam lp δ ↔ δ ≤ A ∧ (∀ k : Fin K, 0 ≤ lam k) ∧
      (∑ k : Fin K, lam k = 1) ∧
      (∀ a t, P.baseLoad a t + ∑ k : Fin K, lam k * proposalLoad P xProp k a t ≤ lp a) ∧
      (∀ a : Fin A, a.1 < δ → lp a ≤ P.peakLimit) := Iff.rfl

/-- Objective value of the Dantzig–Wolfe master problem. -/
noncomputable def masterObj (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i)
    (lam : Fin K → ℝ) (lp : Fin A → ℝ) (δ : ℕ) : ℝ :=
  (∑ k : Fin K, lam k * proposalCost P φProp xProp k) + P.peakCost lp +
    capExPresentCost P.capExCost P.discountRate δ

lemma masterObj_def (P : NwaPlanningProblem A T ι Inv Op) (φProp : Fin K → ∀ i, Inv i)
    (xProp : Fin K → ∀ i, Op i) (lam : Fin K → ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    masterObj P φProp xProp lam lp δ =
      (∑ k : Fin K, lam k * proposalCost P φProp xProp k) + P.peakCost lp +
        capExPresentCost P.capExCost P.discountRate δ := rfl

@[simp, grind =] lemma masterObj_apply (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i)
    (lam : Fin K → ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    masterObj P φProp xProp lam lp δ =
      (∑ k : Fin K, lam k * proposalCost P φProp xProp k) + P.peakCost lp +
        capExPresentCost P.capExCost P.discountRate δ := rfl

/-- Set of achievable objective values of the Dantzig–Wolfe master problem. -/
def masterObjSet (P : NwaPlanningProblem A T ι Inv Op) (φProp : Fin K → ∀ i, Inv i)
    (xProp : Fin K → ∀ i, Op i) : Set ℝ :=
  {v | ∃ lam lp δ, IsMasterFeasible P xProp lam lp δ ∧ masterObj P φProp xProp lam lp δ = v}

lemma masterObjSet_def (P : NwaPlanningProblem A T ι Inv Op) (φProp : Fin K → ∀ i, Inv i)
    (xProp : Fin K → ∀ i, Op i) :
    masterObjSet P φProp xProp =
      {v | ∃ lam lp δ, IsMasterFeasible P xProp lam lp δ ∧
        masterObj P φProp xProp lam lp δ = v} := rfl

@[simp, grind =] lemma mem_masterObjSet_iff {P : NwaPlanningProblem A T ι Inv Op}
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i} {v : ℝ} :
    v ∈ masterObjSet P φProp xProp ↔
      ∃ lam lp δ, IsMasterFeasible P xProp lam lp δ ∧
        masterObj P φProp xProp lam lp δ = v := Iff.rfl

/-- Feasibility predicate for the fixed-expansion-year master subproblem `M(j)` (`δ = j`). -/
def IsMasterFixedFeasible (P : NwaPlanningProblem A T ι Inv Op) (xProp : Fin K → ∀ i, Op i)
    (j : ℕ) (lam : Fin K → ℝ) (lp : Fin A → ℝ) : Prop :=
  IsMasterFeasible P xProp lam lp j

lemma isMasterFixedFeasible_def (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (lam : Fin K → ℝ) (lp : Fin A → ℝ) :
    IsMasterFixedFeasible P xProp j lam lp ↔ IsMasterFeasible P xProp lam lp j := Iff.rfl

@[simp, grind =] lemma isMasterFixedFeasible_iff (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (lam : Fin K → ℝ) (lp : Fin A → ℝ) :
    IsMasterFixedFeasible P xProp j lam lp ↔ IsMasterFeasible P xProp lam lp j := Iff.rfl

theorem isMasterFixedFeasible_anti (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {lam : Fin K → ℝ}
    {lp : Fin A → ℝ} (h : IsMasterFixedFeasible P xProp j₂ lam lp) :
    IsMasterFixedFeasible P xProp j₁ lam lp :=
  ⟨hle.trans h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha ↦ h.2.2.2.2 a (lt_of_lt_of_le ha hle)⟩

/-- Set of achievable objective values of the fixed-expansion-year master subproblem `M(j)`. -/
def masterFixedObjSet (P : NwaPlanningProblem A T ι Inv Op) (φProp : Fin K → ∀ i, Inv i)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) : Set ℝ :=
  {v | ∃ lam lp, IsMasterFixedFeasible P xProp j lam lp ∧ masterObj P φProp xProp lam lp j = v}

lemma masterFixedObjSet_def (P : NwaPlanningProblem A T ι Inv Op) (φProp : Fin K → ∀ i, Inv i)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) :
    masterFixedObjSet P φProp xProp j =
      {v | ∃ lam lp, IsMasterFixedFeasible P xProp j lam lp ∧
        masterObj P φProp xProp lam lp j = v} := rfl

@[simp, grind =] lemma mem_masterFixedObjSet_iff {P : NwaPlanningProblem A T ι Inv Op}
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i} {j : ℕ} {v : ℝ} :
    v ∈ masterFixedObjSet P φProp xProp j ↔
      ∃ lam lp, IsMasterFixedFeasible P xProp j lam lp ∧
        masterObj P φProp xProp lam lp j = v := Iff.rfl

/-- Optimal value of the fixed-expansion-year master subproblem `M(j)`. -/
noncomputable def masterFixedValue (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (j : ℕ) : ℝ :=
  sInf (masterFixedObjSet P φProp xProp j)

lemma masterFixedValue_def (P : NwaPlanningProblem A T ι Inv Op) (φProp : Fin K → ∀ i, Inv i)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) :
    masterFixedValue P φProp xProp j = sInf (masterFixedObjSet P φProp xProp j) := rfl

theorem masterFixedValue_le_of_feasible {P : NwaPlanningProblem A T ι Inv Op}
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i} {j : ℕ}
    (hbdd : BddBelow (masterFixedObjSet P φProp xProp j))
    {lam : Fin K → ℝ} {lp : Fin A → ℝ} (hfeas : IsMasterFixedFeasible P xProp j lam lp) :
    masterFixedValue P φProp xProp j ≤ masterObj P φProp xProp lam lp j :=
  csInf_le hbdd ⟨lam, lp, hfeas, rfl⟩

/-- Feasible set of `(lam, lp)` pairs for the fixed-expansion-year master subproblem `M(j)`. -/
def masterFixedFeasibleSet (P : NwaPlanningProblem A T ι Inv Op) (xProp : Fin K → ∀ i, Op i)
    (j : ℕ) : Set ((Fin K → ℝ) × (Fin A → ℝ)) :=
  {q | IsMasterFixedFeasible P xProp j q.1 q.2}

lemma masterFixedFeasibleSet_def (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) :
    masterFixedFeasibleSet P xProp j = {q | IsMasterFixedFeasible P xProp j q.1 q.2} := rfl

@[simp, grind =] lemma mem_masterFixedFeasibleSet_iff {P : NwaPlanningProblem A T ι Inv Op}
    {xProp : Fin K → ∀ i, Op i} {j : ℕ} {q : (Fin K → ℝ) × (Fin A → ℝ)} :
    q ∈ masterFixedFeasibleSet P xProp j ↔ IsMasterFixedFeasible P xProp j q.1 q.2 := Iff.rfl

/-- For fixed expansion year `j`, the master feasible set is convex. -/
theorem convex_masterFixedFeasibleSet (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) : Convex ℝ (masterFixedFeasibleSet P xProp j) := by
  rintro ⟨lam₁, lp₁⟩ h₁ ⟨lam₂, lp₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hj, hpos₁, hsum₁, hload₁, hlim₁⟩
  rcases h₂ with ⟨_, hpos₂, hsum₂, hload₂, hlim₂⟩
  refine ⟨hj, fun k ↦ add_nonneg (mul_nonneg ha (hpos₁ k)) (mul_nonneg hb (hpos₂ k)), ?_,
    fun α t ↦ ?_, fun α hα ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ k : Fin K, (a * lam₁ k + b * lam₂ k) * proposalLoad P xProp k α t =
        a * (∑ k : Fin K, lam₁ k * proposalLoad P xProp k α t) +
        b * (∑ k : Fin K, lam₂ k * proposalLoad P xProp k α t) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbase : P.baseLoad α t = a * P.baseLoad α t + b * P.baseLoad α t := by
      rw [← add_mul, hab, one_mul]
    rw [hsum]
    linarith [mul_le_mul_of_nonneg_left (hload₁ α t) ha,
      mul_le_mul_of_nonneg_left (hload₂ α t) hb]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlim : P.peakLimit = a * P.peakLimit + b * P.peakLimit := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hlim₁ α hα) ha,
      mul_le_mul_of_nonneg_left (hlim₂ α hα) hb]

/-- For fixed expansion year `j`, the master objective is convex when `P.peakCost` is convex. -/
theorem convexOn_masterObj_fixed (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (j : ℕ)
    (hpeak : ConvexOn ℝ Set.univ P.peakCost) :
    ConvexOn ℝ Set.univ
      (fun q : (Fin K → ℝ) × (Fin A → ℝ) ↦ masterObj P φProp xProp q.1 q.2 j) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨lam₁, lp₁⟩ _ ⟨lam₂, lp₂⟩ _ a b ha hb hab
  simp only [masterObj_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : ∑ k : Fin K, (a * lam₁ k + b * lam₂ k) * proposalCost P φProp xProp k =
      a * (∑ k : Fin K, lam₁ k * proposalCost P φProp xProp k) +
      b * (∑ k : Fin K, lam₂ k * proposalCost P φProp xProp k) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp := hpeak.2 (Set.mem_univ lp₁) (Set.mem_univ lp₂) ha hb hab
  simp only [smul_eq_mul] at hp
  have hcap : capExPresentCost P.capExCost P.discountRate j =
      a * capExPresentCost P.capExCost P.discountRate j +
      b * capExPresentCost P.capExCost P.discountRate j := by
    rw [← add_mul, hab, one_mul]
  linarith [hlin, hp, hcap]

theorem convexOn_masterObj_fixed_feasibleSet (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (j : ℕ)
    (hpeak : ConvexOn ℝ Set.univ P.peakCost) :
    ConvexOn ℝ (masterFixedFeasibleSet P xProp j)
      (fun q : (Fin K → ℝ) × (Fin A → ℝ) ↦ masterObj P φProp xProp q.1 q.2 j) :=
  (convexOn_masterObj_fixed P φProp xProp j hpeak).subset (Set.subset_univ _)
    (convex_masterFixedFeasibleSet P xProp j)

theorem masterObjSet_eq_iUnion_masterFixedObjSet (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) :
    masterObjSet P φProp xProp =
      ⋃ j ∈ Finset.range (A + 1), masterFixedObjSet P φProp xProp j := by
  ext v
  simp only [mem_masterObjSet_iff, Set.mem_iUnion, Finset.mem_range, mem_masterFixedObjSet_iff,
    isMasterFixedFeasible_iff]
  exact ⟨fun ⟨lam, lp, δ, h, hv⟩ ↦ ⟨δ, Nat.lt_succ_of_le h.1, lam, lp, h, hv⟩,
    fun ⟨j, _, lam, lp, h, hv⟩ ↦ ⟨lam, lp, j, h, hv⟩⟩

/-- The infimal master objective value equals the infimum of feasible fixed-year master optimal
values over `j ∈ Finset.range (A + 1)`. -/
theorem sInf_masterObjSet_eq_sInf_masterFixedValue {P : NwaPlanningProblem A T ι Inv Op}
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hne : (masterObjSet P φProp xProp).Nonempty)
    (hbdd : BddBelow (masterObjSet P φProp xProp)) :
    sInf (masterObjSet P φProp xProp) =
      sInf {v | ∃ j ∈ Finset.range (A + 1),
        (masterFixedObjSet P φProp xProp j).Nonempty ∧ masterFixedValue P φProp xProp j = v} := by
  let V : Set ℝ := {v | ∃ j ∈ Finset.range (A + 1),
    (masterFixedObjSet P φProp xProp j).Nonempty ∧ masterFixedValue P φProp xProp j = v}
  have hSub : ∀ j, masterFixedObjSet P φProp xProp j ⊆ masterObjSet P φProp xProp := by
    rintro j w ⟨lam, lp, hfeas, rfl⟩; exact ⟨lam, lp, j, hfeas, rfl⟩
  have hVne : V.Nonempty := by
    rcases hne with ⟨w, hw⟩
    rw [masterObjSet_eq_iUnion_masterFixedObjSet] at hw
    simp only [Set.mem_iUnion] at hw
    rcases hw with ⟨j, hj, hwj⟩
    exact ⟨masterFixedValue P φProp xProp j, j, hj, ⟨w, hwj⟩, rfl⟩
  have hVbdd : BddBelow V := ⟨sInf (masterObjSet P φProp xProp), fun u ⟨j, _, hnej, hu⟩ ↦
    hu ▸ le_csInf hnej fun w hw ↦ csInf_le hbdd (hSub j hw)⟩
  refine le_antisymm ?_ (le_csInf hne fun w hw ↦ ?_)
  · exact le_csInf hVne fun u ⟨j, _, hnej, hu⟩ ↦
      hu ▸ le_csInf hnej fun w hw ↦ csInf_le hbdd (hSub j hw)
  · rw [masterObjSet_eq_iUnion_masterFixedObjSet] at hw
    simp only [Set.mem_iUnion] at hw
    rcases hw with ⟨j, hj, hwj⟩
    exact (csInf_le hVbdd ⟨j, hj, ⟨w, hwj⟩, rfl⟩).trans (csInf_le (hbdd.mono (hSub j)) hwj)

/-- Specialization of `sInf_masterObjSet_eq_sInf_masterFixedValue` when every fixed-year master
problem `M(j)` (`0 ≤ j ≤ A`) is feasible. -/
theorem sInf_masterObjSet_eq_sInf_masterFixedValue_of_forall_nonempty
    {P : NwaPlanningProblem A T ι Inv Op} {φProp : Fin K → ∀ i, Inv i}
    {xProp : Fin K → ∀ i, Op i}
    (hAll : ∀ j ∈ Finset.range (A + 1), (masterFixedObjSet P φProp xProp j).Nonempty)
    (hbdd : BddBelow (masterObjSet P φProp xProp)) :
    sInf (masterObjSet P φProp xProp) =
      sInf {v | ∃ j ∈ Finset.range (A + 1), masterFixedValue P φProp xProp j = v} := by
  obtain ⟨_, lam, lp, hfeas, rfl⟩ := hAll 0 (Finset.mem_range.mpr (Nat.zero_lt_succ A))
  rw [sInf_masterObjSet_eq_sInf_masterFixedValue ⟨_, lam, lp, 0, hfeas, rfl⟩ hbdd]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun j ↦ and_congr_right fun hj ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hAll j hj, h⟩⟩

end MasterProblem

/-! ### 3. Convex-Combination Upper Bound and Full-Proposal Equivalence -/

section ConvexCombEquivalenceFintype

variable {A T K : ℕ} {ι : Type*} {Inv Op : ι → Type*}

theorem isOrigFeasible_convexComb
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {lam : Fin K → ℝ} (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∑ k : Fin K, lam k = 1) :
    IsOrigFeasible P (fun i ↦ ∑ k : Fin K, lam k • φProp k i)
      (fun i ↦ ∑ k : Fin K, lam k • xProp k i) := by
  rw [isOrigFeasible_iff_mem_jointSet]
  intro i
  have hmem := (hconv i).2.1.sum_mem (t := Finset.univ) (w := lam)
    (z := fun k ↦ (φProp k i, xProp k i)) (fun k _ ↦ hlam0 k) hlam1
    (fun k _ ↦ (isOrigFeasible_iff_mem_jointSet P _ _).mp (hprop k) i)
  have hpair : ∑ k : Fin K, lam k • (φProp k i, xProp k i) =
      (∑ k : Fin K, lam k • φProp k i, ∑ k : Fin K, lam k • xProp k i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rwa [hpair] at hmem

variable [Fintype ι]

theorem totalLoad_convexComb_eq
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (xProp : Fin K → ∀ i, Op i) (lam : Fin K → ℝ) (a : Fin A) (t : Fin T) :
    P.totalLoad (fun i ↦ ∑ k : Fin K, lam k • xProp k i) a t =
      P.baseLoad a t + ∑ k : Fin K, lam k * proposalLoad P xProp k a t := by
  rw [NwaPlanningProblem.totalLoad_apply]
  have hlin : ∀ i : ι, (P.tech i).load (∑ k : Fin K, lam k • xProp k i) a t =
      ∑ k : Fin K, lam k * (P.tech i).load (xProp k i) a t := fun i ↦ by
    let L : Op i →ₗ[ℝ] ℝ := ((hconv i).2.2.2 a t).mk'
    change L (∑ k : Fin K, lam k • xProp k i) = ∑ k : Fin K, lam k * L (xProp k i)
    simp [map_sum, map_smul, smul_eq_mul]
  simp_rw [hlin, proposalLoad_apply]
  rw [Finset.sum_comm]
  exact congrArg (P.baseLoad a t + ·) (Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm)

/-- Any feasible master solution `(lam, lp, δ)` built from feasible NWA proposals induces a
feasible epigraph solution `(φ̄, x̄, lp, δ)` with objective at most the master objective. -/
theorem convexComb_feasible_of_proposals
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {lam : Fin K → ℝ} {lp : Fin A → ℝ} {δ : ℕ}
    (hmaster : IsMasterFeasible P xProp lam lp δ) :
    IsEpigraphFeasible P (fun i ↦ ∑ k : Fin K, lam k • φProp k i)
      (fun i ↦ ∑ k : Fin K, lam k • xProp k i) lp δ ∧
    epigraphObj P (fun i ↦ ∑ k : Fin K, lam k • φProp k i)
      (fun i ↦ ∑ k : Fin K, lam k • xProp k i) lp δ ≤
      masterObj P φProp xProp lam lp δ := by
  rcases hmaster with ⟨hδ, hlam0, hlam1, hload, hlim⟩
  refine ⟨⟨isOrigFeasible_convexComb hconv hprop hlam0 hlam1, fun a t ↦ ?_, hlim, hδ⟩, ?_⟩
  · rw [totalLoad_convexComb_eq hconv xProp lam a t]; exact hload a t
  · simp only [epigraphObj_apply, masterObj_apply, proposalCost_apply]
    have hInv : ∀ i : ι, (P.tech i).invCost (∑ k : Fin K, lam k • φProp k i) ≤
        ∑ k : Fin K, lam k * (P.tech i).invCost (φProp k i) := fun i ↦ by
      simpa [smul_eq_mul] using (hconv i).2.2.1.map_sum_le (fun k _ ↦ hlam0 k) hlam1
        (fun k _ ↦ (hprop k i).1)
    have hOp : ∀ i : ι, P.opCost i (∑ k : Fin K, lam k • xProp k i) ≤
        ∑ k : Fin K, lam k * P.opCost i (xProp k i) := fun i ↦ by
      simpa [smul_eq_mul] using (hopCost i).map_sum_le (fun k _ ↦ hlam0 k) hlam1
        (fun k _ ↦ ⟨(φProp k i, xProp k i), (isOrigFeasible_iff_mem_jointSet P _ _).mp
          (hprop k) i, rfl⟩)
    have hCostLe :
        ∑ i : ι, (P.opCost i (∑ k : Fin K, lam k • xProp k i) +
            (P.tech i).invCost (∑ k : Fin K, lam k • φProp k i)) ≤
          ∑ k : Fin K, lam k *
            ∑ i : ι, (P.opCost i (xProp k i) + (P.tech i).invCost (φProp k i)) := by
      calc
        ∑ i : ι, (P.opCost i (∑ k : Fin K, lam k • xProp k i) +
            (P.tech i).invCost (∑ k : Fin K, lam k • φProp k i))
            ≤ ∑ i : ι, ((∑ k : Fin K, lam k * P.opCost i (xProp k i)) +
                ∑ k : Fin K, lam k * (P.tech i).invCost (φProp k i)) :=
              Finset.sum_le_sum fun i _ ↦ add_le_add (hOp i) (hInv i)
        _ = ∑ k : Fin K, lam k *
              ∑ i : ι, (P.opCost i (xProp k i) + (P.tech i).invCost (φProp k i)) := by
              simp_rw [← Finset.sum_add_distrib, ← mul_add, Finset.mul_sum]; exact Finset.sum_comm
    linarith

theorem convexComb_fixed_feasible_of_proposals
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {j : ℕ} {lam : Fin K → ℝ} {lp : Fin A → ℝ}
    (hmaster : IsMasterFixedFeasible P xProp j lam lp) :
    IsFixedCapExFeasible P j (fun i ↦ ∑ k : Fin K, lam k • φProp k i)
      (fun i ↦ ∑ k : Fin K, lam k • xProp k i) lp ∧
    epigraphObj P (fun i ↦ ∑ k : Fin K, lam k • φProp k i)
      (fun i ↦ ∑ k : Fin K, lam k • xProp k i) lp j ≤
      masterObj P φProp xProp lam lp j :=
  convexComb_feasible_of_proposals hconv hopCost hprop hmaster

theorem bddBelow_masterObjSet_of_bddBelow_epigraphObjSet
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    (hbdd : BddBelow (epigraphObjSet P)) :
    BddBelow (masterObjSet P φProp xProp) := by
  refine ⟨sInf (epigraphObjSet P), ?_⟩
  rintro v ⟨lam, lp, δ, hmaster, rfl⟩
  have ⟨hfeas, hle⟩ := convexComb_feasible_of_proposals hconv hopCost hprop hmaster
  exact (csInf_le hbdd ⟨(fun i ↦ ∑ k : Fin K, lam k • φProp k i),
    (fun i ↦ ∑ k : Fin K, lam k • xProp k i), lp, δ, hfeas, rfl⟩).trans hle

theorem bddBelow_masterFixedObjSet_of_bddBelow_fixedCapExObjSet
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {j : ℕ} (hbdd : BddBelow (fixedCapExObjSet P j)) :
    BddBelow (masterFixedObjSet P φProp xProp j) := by
  refine ⟨fixedCapExProblemValue P j, ?_⟩
  rintro v ⟨lam, lp, hmaster, rfl⟩
  have ⟨hfeas, hle⟩ := convexComb_fixed_feasible_of_proposals hconv hopCost hprop hmaster
  exact (fixedCapExProblemValue_le_of_feasible hbdd hfeas).trans hle

/-- Every feasible master objective value upper-bounds `sInf (epigraphObjSet P)`. -/
theorem sInf_epigraphObjSet_le_masterObj
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    (hbdd : BddBelow (epigraphObjSet P))
    {lam : Fin K → ℝ} {lp : Fin A → ℝ} {δ : ℕ}
    (hmaster : IsMasterFeasible P xProp lam lp δ) :
    sInf (epigraphObjSet P) ≤ masterObj P φProp xProp lam lp δ := by
  have ⟨hfeas, hle⟩ := convexComb_feasible_of_proposals hconv hopCost hprop hmaster
  exact (csInf_le hbdd ⟨(fun i ↦ ∑ k : Fin K, lam k • φProp k i),
    (fun i ↦ ∑ k : Fin K, lam k • xProp k i), lp, δ, hfeas, rfl⟩).trans hle

theorem sInf_epigraphObjSet_le_sInf_masterObjSet
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    (hbdd : BddBelow (epigraphObjSet P))
    (hne : (masterObjSet P φProp xProp).Nonempty) :
    sInf (epigraphObjSet P) ≤ sInf (masterObjSet P φProp xProp) :=
  le_csInf hne fun _ ⟨_, _, _, hm, hv⟩ ↦
    hv ▸ sInf_epigraphObjSet_le_masterObj hconv hopCost hprop hbdd hm

theorem fixedCapExProblemValue_le_masterFixedValue
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {j : ℕ} (hbdd : BddBelow (fixedCapExObjSet P j))
    (hne : (masterFixedObjSet P φProp xProp j).Nonempty) :
    fixedCapExProblemValue P j ≤ masterFixedValue P φProp xProp j := by
  refine le_csInf hne fun _ ⟨lam, lp, hm, hv⟩ ↦ ?_
  have ⟨hf, hle⟩ := convexComb_fixed_feasible_of_proposals hconv hopCost hprop hm
  exact hv ▸ (fixedCapExProblemValue_le_of_feasible hbdd hf).trans hle

private lemma isMasterFeasible_of_in_pool {P : NwaPlanningProblem A T ι Inv Op}
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    {φ : ∀ i, Inv i} {x : ∀ i, Op i} {lp : Fin A → ℝ} {δ : ℕ}
    (hfeas : IsEpigraphFeasible P φ x lp δ) {k₀ : Fin K} (hφ : φProp k₀ = φ)
    (hx : xProp k₀ = x) :
    let e : Fin K → ℝ := fun k ↦ if k = k₀ then 1 else 0
    IsMasterFeasible P xProp e lp δ ∧
      masterObj P φProp xProp e lp δ = epigraphObj P φ x lp δ := by
  intro e
  refine ⟨⟨hfeas.2.2.2, fun k ↦ by dsimp [e]; split_ifs <;> norm_num, by simp [e],
    fun a t ↦ ?_, hfeas.2.2.1⟩, ?_⟩
  · have hsum : ∑ k : Fin K, e k * proposalLoad P xProp k a t =
        ∑ i : ι, (P.tech i).load (x i) a t := by
      simp [e, proposalLoad_apply, hx]
    rw [hsum]; exact hfeas.2.1 a t
  · simp [masterObj_apply, epigraphObj_apply, proposalCost_apply, e, hφ, hx]

/-- If the proposal pool contains an optimal `(φ*, x*)` of the epigraph problem, then the master
and epigraph infimal values coincide. -/
theorem sInf_masterObjSet_eq_sInf_epigraphObjSet_of_contains
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {φStar : ∀ i, Inv i} {xStar : ∀ i, Op i} {lpStar : Fin A → ℝ} {δStar : ℕ}
    (hfeas : IsEpigraphFeasible P φStar xStar lpStar δStar)
    (hOpt : ∀ φ x lp δ, IsEpigraphFeasible P φ x lp δ →
      epigraphObj P φStar xStar lpStar δStar ≤ epigraphObj P φ x lp δ)
    (hInPool : ∃ k₀ : Fin K, φProp k₀ = φStar ∧ xProp k₀ = xStar) :
    sInf (masterObjSet P φProp xProp) = sInf (epigraphObjSet P) := by
  have hbddEpi : BddBelow (epigraphObjSet P) :=
    ⟨epigraphObj P φStar xStar lpStar δStar, fun _ ⟨φ, x, lp, δ, hf, hv⟩ ↦ hv ▸ hOpt φ x lp δ hf⟩
  have hEpiEq : sInf (epigraphObjSet P) = epigraphObj P φStar xStar lpStar δStar :=
    le_antisymm (csInf_le hbddEpi ⟨φStar, xStar, lpStar, δStar, hfeas, rfl⟩)
      (le_csInf ⟨_, φStar, xStar, lpStar, δStar, hfeas, rfl⟩ fun _ ⟨φ, x, lp, δ, hf, hv⟩ ↦
        hv ▸ hOpt φ x lp δ hf)
  rcases hInPool with ⟨k₀, hφ, hx⟩
  have ⟨hmf, hmeq⟩ := isMasterFeasible_of_in_pool hfeas hφ hx
  have hbddM := bddBelow_masterObjSet_of_bddBelow_epigraphObjSet hconv hopCost hprop hbddEpi
  refine le_antisymm ?_ (sInf_epigraphObjSet_le_sInf_masterObjSet hconv hopCost hprop hbddEpi
    ⟨_, _, lpStar, δStar, hmf, rfl⟩)
  rw [hEpiEq, ← hmeq]
  exact csInf_le hbddM ⟨_, lpStar, δStar, hmf, rfl⟩

/-- If every `ε`-optimal epigraph solution `(φ, x, lp, δ)` has `(φ, x)` in the proposal pool,
then the master and epigraph infimal values coincide even without optimal attainment. -/
theorem sInf_masterObjSet_eq_sInf_epigraphObjSet_of_eps_contains
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    (hbdd : BddBelow (epigraphObjSet P))
    (hEps : ∀ ε > 0, ∃ φ x lp δ, IsEpigraphFeasible P φ x lp δ ∧
      epigraphObj P φ x lp δ < sInf (epigraphObjSet P) + ε ∧
      ∃ k₀ : Fin K, φProp k₀ = φ ∧ xProp k₀ = x) :
    sInf (masterObjSet P φProp xProp) = sInf (epigraphObjSet P) := by
  have hbddM := bddBelow_masterObjSet_of_bddBelow_epigraphObjSet hconv hopCost hprop hbdd
  obtain ⟨_, _, lp₀, δ₀, hf₀, _, _, hφ₀, hx₀⟩ := hEps 1 zero_lt_one
  have ⟨hmf₀, _⟩ := isMasterFeasible_of_in_pool hf₀ hφ₀ hx₀
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (sInf_epigraphObjSet_le_sInf_masterObjSet hconv hopCost hprop hbdd
      ⟨_, _, lp₀, δ₀, hmf₀, rfl⟩)
  obtain ⟨φ, x, lp, δ, hfeas, hlt, k, hφ, hx⟩ := hEps ε hε
  have ⟨hmf, hmeq⟩ := isMasterFeasible_of_in_pool hfeas hφ hx
  have hleM := csInf_le hbddM ⟨_, lp, δ, hmf, rfl⟩
  linarith

/-- Fixed-year master and `P(j)` equivalence when an optimal `(φ*, x*)` of `P(j)` lies in the
proposal pool. -/
theorem masterFixedValue_eq_fixedCapExProblemValue_of_contains
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {j : ℕ} {φStar : ∀ i, Inv i} {xStar : ∀ i, Op i} {lpStar : Fin A → ℝ}
    (hfeas : IsFixedCapExFeasible P j φStar xStar lpStar)
    (hOpt : ∀ φ x lp, IsFixedCapExFeasible P j φ x lp →
      epigraphObj P φStar xStar lpStar j ≤ epigraphObj P φ x lp j)
    (hInPool : ∃ k₀ : Fin K, φProp k₀ = φStar ∧ xProp k₀ = xStar) :
    masterFixedValue P φProp xProp j = fixedCapExProblemValue P j := by
  have hbddP : BddBelow (fixedCapExObjSet P j) :=
    ⟨epigraphObj P φStar xStar lpStar j, fun _ ⟨φ, x, lp, hf, hv⟩ ↦ hv ▸ hOpt φ x lp hf⟩
  have hPEq : fixedCapExProblemValue P j = epigraphObj P φStar xStar lpStar j :=
    le_antisymm (fixedCapExProblemValue_le_of_feasible hbddP hfeas)
      (le_csInf ⟨_, φStar, xStar, lpStar, hfeas, rfl⟩ fun _ ⟨φ, x, lp, hf, hv⟩ ↦
        hv ▸ hOpt φ x lp hf)
  rcases hInPool with ⟨k₀, hφ, hx⟩
  have ⟨hmf, hmeq⟩ := isMasterFeasible_of_in_pool hfeas hφ hx
  have hbddM := bddBelow_masterFixedObjSet_of_bddBelow_fixedCapExObjSet hconv hopCost hprop hbddP
  refine le_antisymm ?_ (fixedCapExProblemValue_le_masterFixedValue hconv hopCost hprop hbddP
    ⟨_, _, lpStar, hmf, rfl⟩)
  rw [hPEq, ← hmeq]
  exact masterFixedValue_le_of_feasible hbddM hmf

end ConvexCombEquivalenceFintype

/-! ### 4. Constraint-Coupled Lagrangian Dual Decomposition Bridge -/

section DualDecompositionBridge

universe u₁ u₂

variable {A T : ℕ} {ι : Type*} {Inv : ι → Type u₁} {Op : ι → Type u₂}

/-- Block variable family for the constraint-coupled view of `P(j)`: technology pairs `(φ_i, x_i)`
for `.inl i` and the lifted peak-load/slack pair `(lp, s)` for `.inr ()`. -/
abbrev NwaBlockVar (A T : ℕ) {ι : Type*} (Inv : ι → Type u₁) (Op : ι → Type u₂) :
    ι ⊕ Unit → Type (max u₁ u₂)
  | .inl i => Inv i × Op i
  | .inr () => ULift.{max u₁ u₂} ((Fin A → ℝ) × (Fin A → Fin T → ℝ))

/-- Blockwise feasible sets for the constraint-coupled reformulation of `P(j)`. -/
def nwaBlockSet (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    ∀ b : ι ⊕ Unit, Set (NwaBlockVar A T Inv Op b)
  | .inl i => (P.tech i).jointSet
  | .inr () => {q | j ≤ A ∧ (∀ a : Fin A, a.1 < j → q.down.1 a ≤ P.peakLimit) ∧
      ∀ a t, 0 ≤ q.down.2 a t}

lemma nwaBlockSet_inl (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) (i : ι) :
    nwaBlockSet P j (.inl i) = (P.tech i).jointSet := rfl

lemma nwaBlockSet_inr (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    nwaBlockSet P j (.inr ()) =
      {q : ULift.{max u₁ u₂} ((Fin A → ℝ) × (Fin A → Fin T → ℝ)) |
        j ≤ A ∧ (∀ a : Fin A, a.1 < j → q.down.1 a ≤ P.peakLimit) ∧
          ∀ a t, 0 ≤ q.down.2 a t} := rfl

/-- Blockwise objective terms for `P(j)`. -/
noncomputable def nwaBlockCost (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    ∀ b : ι ⊕ Unit, NwaBlockVar A T Inv Op b → ℝ
  | .inl i => fun p ↦ P.opCost i p.2 + (P.tech i).invCost p.1
  | .inr () => fun q ↦ P.peakCost q.down.1 + capExPresentCost P.capExCost P.discountRate j

@[simp, grind =] lemma nwaBlockCost_inl (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) (i : ι)
    (p : Inv i × Op i) :
    nwaBlockCost P j (.inl i) p = P.opCost i p.2 + (P.tech i).invCost p.1 := rfl

@[simp, grind =] lemma nwaBlockCost_inr (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ)
    (q : ULift.{max u₁ u₂} ((Fin A → ℝ) × (Fin A → Fin T → ℝ))) :
    nwaBlockCost P j (.inr ()) q =
      P.peakCost q.down.1 + capExPresentCost P.capExCost P.discountRate j := rfl

/-- Coupling maps into `EuclideanSpace ℝ (Fin A × Fin T)` encoding
`∑ i, load_i(x_i)_{a,t} + s_{a,t} - l^p_a = -l^b_{a,t}`. -/
noncomputable def nwaBlockCoupling (P : NwaPlanningProblem A T ι Inv Op) :
    ∀ b : ι ⊕ Unit, NwaBlockVar A T Inv Op b → EuclideanSpace ℝ (Fin A × Fin T)
  | .inl i => fun p ↦ WithLp.toLp 2 fun at_ ↦ (P.tech i).load p.2 at_.1 at_.2
  | .inr () => fun q ↦ WithLp.toLp 2 fun at_ ↦ q.down.2 at_.1 at_.2 - q.down.1 at_.1

/-- Coupling right-hand side `-l^b_{a,t}` in `EuclideanSpace ℝ (Fin A × Fin T)`. -/
noncomputable def nwaCouplingRhs (P : NwaPlanningProblem A T ι Inv Op) :
    EuclideanSpace ℝ (Fin A × Fin T) :=
  WithLp.toLp 2 fun at_ ↦ -P.baseLoad at_.1 at_.2

lemma nwaBlockSet_nonempty_of_jointSet_nonempty (P : NwaPlanningProblem A T ι Inv Op) {j : ℕ}
    (hj : j ≤ A) (hne : ∀ i, ((P.tech i).jointSet).Nonempty) :
    ∀ b : ι ⊕ Unit, (nwaBlockSet P j b).Nonempty
  | .inl i => hne i
  | .inr () => ⟨ULift.up (fun _ ↦ P.peakLimit, fun _ _ ↦ 0),
      hj, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

lemma localLagrangian_inl_eq_dwSubproblemObj (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ)
    (i : ι) (π₁ : Fin A → Fin T → ℝ) (p : Inv i × Op i) :
    Optimization.localLagrangian (nwaBlockCost P j (.inl i)) (nwaBlockCoupling P (.inl i)) p
        (WithLp.toLp 2 (Function.uncurry π₁)) =
      dwSubproblemObj P i π₁ p.1 p.2 := by
  rw [Optimization.localLagrangian_def, nwaBlockCost_inl, dwSubproblemObj_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nwaBlockCoupling,
    Fintype.sum_prod_type, Function.uncurry_apply_pair]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

lemma localDualFun_inl_eq_dwSubproblemValue (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ)
    (i : ι) (π₁ : Fin A → Fin T → ℝ) :
    Optimization.localDualFun (nwaBlockCost P j) (nwaBlockCoupling P) (nwaBlockSet P j) (.inl i)
        (WithLp.toLp 2 (Function.uncurry π₁)) =
      dwSubproblemValue P i π₁ := by
  rw [Optimization.localDualFun_def, dwSubproblemValue_def]
  congr 1; ext v
  simp only [Set.mem_image, nwaBlockSet_inl, NwaTech.mem_jointSet_iff, mem_dwSubproblemObjSet_iff]
  constructor
  · rintro ⟨⟨φ, x⟩, h, hv⟩
    exact ⟨φ, x, h.1, h.2, (localLagrangian_inl_eq_dwSubproblemObj P j i π₁ (φ, x)).symm.trans hv⟩
  · rintro ⟨φ, x, h1, h2, hv⟩
    exact ⟨(φ, x), ⟨h1, h2⟩, (localLagrangian_inl_eq_dwSubproblemObj P j i π₁ (φ, x)).trans hv⟩

/-- Explicit evaluation of the peak-load block local dual function when `P.peakCost` is linear
and `π₁` satisfies the master LP dual peak conditions. -/
theorem localDualFun_inr_eq_of_linear (P : NwaPlanningProblem A T ι Inv Op) {j : ℕ} (hj : j ≤ A)
    {cPeak : Fin A → ℝ} (hpeak : P.peakCost = fun lp ↦ cPeak ⬝ᵥ lp)
    {π₁ : Fin A → Fin T → ℝ} (hπ₁ : ∀ a t, 0 ≤ π₁ a t)
    (hPeakDual : ∀ a : Fin A, if a.1 < j then cPeak a ≤ ∑ t : Fin T, π₁ a t
      else ∑ t : Fin T, π₁ a t = cPeak a) :
    BddBelow ((fun q ↦ Optimization.localLagrangian (nwaBlockCost P j (.inr ()))
      (nwaBlockCoupling P (.inr ())) q (WithLp.toLp 2 (Function.uncurry π₁))) ''
        nwaBlockSet P j (.inr ())) ∧
    Optimization.localDualFun (nwaBlockCost P j) (nwaBlockCoupling P) (nwaBlockSet P j)
        (.inr ()) (WithLp.toLp 2 (Function.uncurry π₁)) =
      capExPresentCost P.capExCost P.discountRate j -
        ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
          ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit := by
  classical
  let val := capExPresentCost P.capExCost P.discountRate j -
    ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
      ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit
  have hLagEq : ∀ q : NwaBlockVar A T Inv Op (.inr ()),
      Optimization.localLagrangian (nwaBlockCost P j (.inr ())) (nwaBlockCoupling P (.inr ())) q
          (WithLp.toLp 2 (Function.uncurry π₁)) =
        capExPresentCost P.capExCost P.discountRate j +
          (∑ a : Fin A, (cPeak a - ∑ t : Fin T, π₁ a t) * q.down.1 a) +
          ∑ a : Fin A, ∑ t : Fin T, π₁ a t * q.down.2 a t := by
    intro q
    rw [Optimization.localLagrangian_def, nwaBlockCost_inr, hpeak]
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nwaBlockCoupling,
      Fintype.sum_prod_type, Function.uncurry_apply_pair]
    have hsum : ∑ a : Fin A, ∑ t : Fin T, (q.down.2 a t - q.down.1 a) * π₁ a t =
        (∑ a : Fin A, ∑ t : Fin T, π₁ a t * q.down.2 a t) -
          ∑ a : Fin A, (∑ t : Fin T, π₁ a t) * q.down.1 a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    have hc : ∑ a : Fin A, (cPeak a - ∑ t : Fin T, π₁ a t) * q.down.1 a =
        (∑ a : Fin A, cPeak a * q.down.1 a) -
          ∑ a : Fin A, (∑ t : Fin T, π₁ a t) * q.down.1 a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsum, hc]
    ring
  have hLower : ∀ q ∈ nwaBlockSet P j (.inr ()), val ≤
      Optimization.localLagrangian (nwaBlockCost P j (.inr ())) (nwaBlockCoupling P (.inr ())) q
        (WithLp.toLp 2 (Function.uncurry π₁)) := by
    intro q ⟨_, hlim, hs0⟩
    rw [hLagEq q]
    have hsNonneg : 0 ≤ ∑ a : Fin A, ∑ t : Fin T, π₁ a t * q.down.2 a t :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun t _ ↦ mul_nonneg (hπ₁ a t) (hs0 a t)
    have hLp : - ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
        ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit ≤
        ∑ a : Fin A, (cPeak a - ∑ t : Fin T, π₁ a t) * q.down.1 a := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin A ↦ a.1 < j)]
      have hNot : ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ ¬ a.1 < j),
          (cPeak a - ∑ t : Fin T, π₁ a t) * q.down.1 a = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha' : ¬ a.1 < j := (Finset.mem_filter.mp ha).2
        have heq := hPeakDual a
        simp [ha'] at heq
        simp [heq]
      rw [hNot, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have ha' : a.1 < j := (Finset.mem_filter.mp ha).2
      have hge := hPeakDual a
      simp [ha'] at hge
      linarith [mul_le_mul_of_nonneg_left (hlim a ha') (sub_nonneg.mpr hge)]
    linarith
  have hBdd : BddBelow ((fun q ↦ Optimization.localLagrangian (nwaBlockCost P j (.inr ()))
      (nwaBlockCoupling P (.inr ())) q (WithLp.toLp 2 (Function.uncurry π₁))) ''
        nwaBlockSet P j (.inr ())) := ⟨val, fun _ ⟨q, hq, hv⟩ ↦ hv ▸ hLower q hq⟩
  refine ⟨hBdd, ?_⟩
  let qStar : NwaBlockVar A T Inv Op (.inr ()) := ULift.up (fun _ ↦ P.peakLimit, fun _ _ ↦ 0)
  have hqStar : qStar ∈ nwaBlockSet P j (.inr ()) := ⟨hj, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hAttain : Optimization.localLagrangian (nwaBlockCost P j (.inr ()))
      (nwaBlockCoupling P (.inr ())) qStar (WithLp.toLp 2 (Function.uncurry π₁)) = val := by
    rw [hLagEq qStar]
    simp only [qStar, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin A ↦ a.1 < j)]
    have hNot : ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ ¬ a.1 < j),
        (cPeak a - ∑ t : Fin T, π₁ a t) * P.peakLimit = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha' : ¬ a.1 < j := (Finset.mem_filter.mp ha).2
      have heq := hPeakDual a; simp [ha'] at heq; simp [heq]
    rw [hNot, add_zero]
    dsimp [val]; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [Optimization.localDualFun_def]
  change sInf _ = val
  exact le_antisymm (hAttain ▸ csInf_le hBdd ⟨qStar, hqStar, rfl⟩)
    (le_csInf ⟨_, qStar, hqStar, rfl⟩ fun _ ⟨q, hq, hv⟩ ↦ hv ▸ hLower q hq)

variable [Fintype ι]

lemma sum_nwaBlockCost_eq_epigraphObj (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ)
    (z : ∀ b : ι ⊕ Unit, NwaBlockVar A T Inv Op b) :
    (∑ b : ι ⊕ Unit, nwaBlockCost P j b (z b)) =
      epigraphObj P (fun i ↦ (z (.inl i)).1) (fun i ↦ (z (.inl i)).2)
        ((z (.inr ())).down.1) j := by
  rw [Fintype.sum_sum_type]
  have hUnit : (∑ x : Unit, nwaBlockCost P j (.inr x) (z (.inr x))) =
      nwaBlockCost P j (.inr ()) (z (.inr ())) := Fintype.sum_unique _
  rw [hUnit, nwaBlockCost_inr, epigraphObj_apply]
  simp only [nwaBlockCost_inl]
  ring

theorem mem_coupledFeasibleSet_iff_isFixedCapExFeasible (P : NwaPlanningProblem A T ι Inv Op)
    (j : ℕ) (z : ∀ b : ι ⊕ Unit, NwaBlockVar A T Inv Op b) :
    z ∈ Optimization.coupledFeasibleSet (nwaBlockCoupling P) (nwaCouplingRhs P)
        (nwaBlockSet P j) ↔
      IsFixedCapExFeasible P j (fun i ↦ (z (.inl i)).1) (fun i ↦ (z (.inl i)).2)
        ((z (.inr ())).down.1) ∧
      ∀ a t, (z (.inr ())).down.2 a t =
        (z (.inr ())).down.1 a - P.totalLoad (fun i ↦ (z (.inl i)).2) a t := by
  rw [Optimization.coupledFeasibleSet_def, Set.mem_ofPred_eq, Set.mem_univ_pi, Sum.forall,
    Fintype.sum_sum_type]
  have hUnit : (∑ x : Unit, nwaBlockCoupling P (.inr x) (z (.inr x))) =
      nwaBlockCoupling P (.inr ()) (z (.inr ())) := Fintype.sum_unique _
  have hUnitSet : (∀ x : Unit, z (.inr x) ∈ nwaBlockSet P j (.inr x)) ↔
      z (.inr ()) ∈ nwaBlockSet P j (.inr ()) := ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [hUnit, hUnitSet]
  simp only [nwaBlockSet_inl, nwaBlockSet_inr, Set.mem_ofPred_eq, isFixedCapExFeasible_iff,
    isEpigraphFeasible_iff, isOrigFeasible_iff_mem_jointSet, NwaPlanningProblem.totalLoad_apply]
  have hEqIff :
      ((∑ i : ι, nwaBlockCoupling P (.inl i) (z (.inl i))) +
          nwaBlockCoupling P (.inr ()) (z (.inr ())) = nwaCouplingRhs P) ↔
        ∀ a t, (z (.inr ())).down.2 a t =
          (z (.inr ())).down.1 a -
            (P.baseLoad a t + ∑ i : ι, (P.tech i).load (z (.inl i)).2 a t) := by
    rw [WithLp.ext_iff, funext_iff]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply,
      nwaBlockCoupling, nwaCouplingRhs, WithLp.ofLp_toLp, Prod.forall]
    exact forall_congr' fun a ↦ forall_congr' fun t ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hEqIff]
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨⟨h1, fun a t ↦ by linarith [h4 a t, h5 a t], h3, h2⟩, h5⟩,
    fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨⟨h1, h4, h3, fun a t ↦ by linarith [h2 a t, h5 a t]⟩, h5⟩⟩

theorem coupledFeasibleSet_obj_image_eq_fixedCapExObjSet
    (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    ((fun z ↦ ∑ b : ι ⊕ Unit, nwaBlockCost P j b (z b)) ''
        Optimization.coupledFeasibleSet (nwaBlockCoupling P) (nwaCouplingRhs P)
          (nwaBlockSet P j)) = fixedCapExObjSet P j := by
  ext v
  simp only [Set.mem_image, mem_fixedCapExObjSet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_coupledFeasibleSet_iff_isFixedCapExFeasible] at hz
    exact ⟨_, _, _, hz.1, (sum_nwaBlockCost_eq_epigraphObj P j z).symm⟩
  · rintro ⟨φ, x, lp, hfeas, rfl⟩
    let z : ∀ b : ι ⊕ Unit, NwaBlockVar A T Inv Op b
      | .inl i => (φ i, x i)
      | .inr () => ULift.up (lp, fun a t ↦ lp a - P.totalLoad x a t)
    exact ⟨z, (mem_coupledFeasibleSet_iff_isFixedCapExFeasible P j z).mpr ⟨hfeas, fun _ _ ↦ rfl⟩,
      sum_nwaBlockCost_eq_epigraphObj P j z⟩

theorem sInf_coupledFeasibleSet_eq_fixedCapExProblemValue
    (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    sInf ((fun z ↦ ∑ b : ι ⊕ Unit, nwaBlockCost P j b (z b)) ''
        Optimization.coupledFeasibleSet (nwaBlockCoupling P) (nwaCouplingRhs P)
          (nwaBlockSet P j)) = fixedCapExProblemValue P j := by
  rw [coupledFeasibleSet_obj_image_eq_fixedCapExObjSet, fixedCapExProblemValue_def]

/-- Blockwise separability of the Lagrangian dual function of `P(j)` into the sum of
Dantzig–Wolfe subproblem values `dwSubproblemValue`, the peak-load block dual, and the base-load
multiplier inner product. -/
theorem dualFun_eq_sum_dwSubproblemValue {P : NwaPlanningProblem A T ι Inv Op} {j : ℕ}
    (hj : j ≤ A) (hne : ∀ i, ((P.tech i).jointSet).Nonempty)
    (π₁ : Fin A → Fin T → ℝ)
    (hbddTech : ∀ i, BddBelow (dwSubproblemObjSet P i π₁))
    (hbddPeak : BddBelow ((fun q ↦ Optimization.localLagrangian (nwaBlockCost P j (.inr ()))
      (nwaBlockCoupling P (.inr ())) q (WithLp.toLp 2 (Function.uncurry π₁))) ''
        nwaBlockSet P j (.inr ()))) :
    Optimization.dualFun (nwaBlockCost P j) (nwaBlockCoupling P) (nwaCouplingRhs P)
        (nwaBlockSet P j) (WithLp.toLp 2 (Function.uncurry π₁)) =
      (∑ i : ι, dwSubproblemValue P i π₁) +
        Optimization.localDualFun (nwaBlockCost P j) (nwaBlockCoupling P) (nwaBlockSet P j)
          (.inr ()) (WithLp.toLp 2 (Function.uncurry π₁)) +
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * P.baseLoad a t := by
  have hS := nwaBlockSet_nonempty_of_jointSet_nonempty P hj hne
  have hBddAll : ∀ b : ι ⊕ Unit,
      BddBelow ((fun x_b ↦ Optimization.localLagrangian (nwaBlockCost P j b)
        (nwaBlockCoupling P b) x_b (WithLp.toLp 2 (Function.uncurry π₁))) ''
          nwaBlockSet P j b) := by
    intro b
    cases b with
    | inl i =>
      obtain ⟨m, hm⟩ := hbddTech i
      refine ⟨m, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [localLagrangian_inl_eq_dwSubproblemObj]
      exact hm ⟨p.1, p.2, hp.1, hp.2, rfl⟩
    | inr u => cases u; exact hbddPeak
  rw [Optimization.dualFun_eq_sum_localDualFun_sub hS hBddAll, Fintype.sum_sum_type]
  have hUnit : (∑ x : Unit, Optimization.localDualFun (nwaBlockCost P j) (nwaBlockCoupling P)
      (nwaBlockSet P j) (.inr x) (WithLp.toLp 2 (Function.uncurry π₁))) =
      Optimization.localDualFun (nwaBlockCost P j) (nwaBlockCoupling P) (nwaBlockSet P j)
        (.inr ()) (WithLp.toLp 2 (Function.uncurry π₁)) := Fintype.sum_unique _
  rw [hUnit]
  simp_rw [localDualFun_inl_eq_dwSubproblemValue]
  have hInner :
      -⟪WithLp.toLp 2 (Function.uncurry π₁), nwaCouplingRhs P⟫_ℝ =
        ∑ a : Fin A, ∑ t : Fin T, π₁ a t * P.baseLoad a t := by
    simp only [nwaCouplingRhs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type, Function.uncurry_apply_pair, neg_mul,
      Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [sub_eq_add_neg, hInner]

/-- Weak duality for the Lagrangian dual decomposition of `P(j)`. -/
theorem dualFun_le_sInf_fixedCapEx {P : NwaPlanningProblem A T ι Inv Op} {j : ℕ}
    {lam : EuclideanSpace ℝ (Fin A × Fin T)}
    (hbdd : BddBelow ((fun z ↦ Optimization.lagrangian (nwaBlockCost P j) (nwaBlockCoupling P)
      (nwaCouplingRhs P) z lam) '' Set.pi Set.univ (nwaBlockSet P j)))
    (hFeas : (fixedCapExObjSet P j).Nonempty) :
    Optimization.dualFun (nwaBlockCost P j) (nwaBlockCoupling P) (nwaCouplingRhs P)
        (nwaBlockSet P j) lam ≤ fixedCapExProblemValue P j := by
  have hNeCoupled :
      (Optimization.coupledFeasibleSet (nwaBlockCoupling P) (nwaCouplingRhs P)
        (nwaBlockSet P j)).Nonempty := by
    rcases hFeas with ⟨_, φ, x, lp, hfeas, rfl⟩
    let z : ∀ b : ι ⊕ Unit, NwaBlockVar A T Inv Op b
      | .inl i => (φ i, x i)
      | .inr () => ULift.up (lp, fun a t ↦ lp a - P.totalLoad x a t)
    exact ⟨z, (mem_coupledFeasibleSet_iff_isFixedCapExFeasible P j z).mpr ⟨hfeas, fun _ _ ↦ rfl⟩⟩
  rw [← sInf_coupledFeasibleSet_eq_fixedCapExProblemValue]
  exact Optimization.dualFun_le_sInf_primal hbdd hNeCoupled

end DualDecompositionBridge

/-! ### 5. LP Master Duality and DWDA Column-Generation Optimality -/

section LpMasterDuality

variable {A T K : ℕ} {ι : Type*} {Inv Op : ι → Type*}

/-- Nonnegative variable index type for the inequality-form LP of `M(j)` using split peak loads
`lp = lp⁺ - lp⁻`. -/
abbrev MasterLpVar (K A : ℕ) : Type := Fin K ⊕ (Fin A ⊕ Fin A)

/-- Constraint row index type for the inequality-form LP of `M(j)`. -/
abbrev MasterLpRow (A T j : ℕ) : Type := (Fin A × Fin T) ⊕ ({a : Fin A // a.1 < j} ⊕ Bool)

/-- Right-hand-side vector for the inequality-form LP realization of `M(j)`. -/
def masterLpRhs (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ) :
    MasterLpRow A T j → ℝ
  | .inl (a, t) => P.baseLoad a t
  | .inr (.inl _) => -P.peakLimit
  | .inr (.inr true) => 1
  | .inr (.inr false) => -1

private lemma masterLpRhs_dotProduct (P : NwaPlanningProblem A T ι Inv Op) (j : ℕ)
    (y : MasterLpRow A T j → ℝ) :
    masterLpRhs P j ⬝ᵥ y =
      (∑ a : Fin A, ∑ t : Fin T, y (.inl (a, t)) * P.baseLoad a t) -
        (∑ a : {a : Fin A // a.1 < j}, y (.inr (.inl a)) * P.peakLimit) +
        (y (.inr (.inr true)) - y (.inr (.inr false))) := by
  simp only [dotProduct, masterLpRhs, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool, neg_mul, one_mul, Finset.sum_neg_distrib]
  have h1 := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦
    Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦ mul_comm (P.baseLoad a t) (y (.inl (a, t)))
  have h2 := Finset.sum_congr rfl fun a (_ : a ∈ (Finset.univ : Finset {a : Fin A // a.1 < j})) ↦
    mul_comm P.peakLimit (y (.inr (.inl a)))
  rw [h1, h2]; ring

variable [Fintype ι]

/-- Constraint matrix for the inequality-form LP realization `b ≤ A z` of `M(j)`. -/
noncomputable def masterLpMatrix (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) :
    Matrix (MasterLpRow A T j) (MasterLpVar K A) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl (a, t), .inl k => -proposalLoad P xProp k a t
    | .inl (a, _), .inr (.inl a') => if a' = a then 1 else 0
    | .inl (a, _), .inr (.inr a') => if a' = a then -1 else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl a), .inr (.inl a') => if a' = a.1 then -1 else 0
    | .inr (.inl a), .inr (.inr a') => if a' = a.1 then 1 else 0
    | .inr (.inr true), .inl _ => 1
    | .inr (.inr false), .inl _ => -1
    | .inr (.inr _), .inr _ => 0

/-- Cost vector for the inequality-form LP realization of `M(j)` (excluding constant `capEx`). -/
noncomputable def masterLpCost (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (cPeak : Fin A → ℝ) :
    MasterLpVar K A → ℝ
  | .inl k => proposalCost P φProp xProp k
  | .inr (.inl a) => cPeak a
  | .inr (.inr a) => -cPeak a

private lemma masterLpCost_dotProduct (P : NwaPlanningProblem A T ι Inv Op)
    (φProp : Fin K → ∀ i, Inv i) (xProp : Fin K → ∀ i, Op i) (cPeak : Fin A → ℝ)
    (z : MasterLpVar K A → ℝ) :
    masterLpCost P φProp xProp cPeak ⬝ᵥ z =
      (∑ k : Fin K, z (.inl k) * proposalCost P φProp xProp k) +
        cPeak ⬝ᵥ (fun a ↦ z (.inr (.inl a)) - z (.inr (.inr a))) := by
  simp only [dotProduct, Fintype.sum_sum_type, masterLpCost]
  have hk := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦
    mul_comm (proposalCost P φProp xProp k) (z (.inl k))
  have ha : ∑ a : Fin A, cPeak a * z (.inr (.inl a)) +
      ∑ a : Fin A, -cPeak a * z (.inr (.inr a)) =
      ∑ a : Fin A, cPeak a * (z (.inr (.inl a)) - z (.inr (.inr a))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hk, ha]

private lemma masterLpMatrix_mulVec_inl (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (z : MasterLpVar K A → ℝ) (a : Fin A) (t : Fin T) :
    (masterLpMatrix P xProp j *ᵥ z) (.inl (a, t)) =
      (z (.inr (.inl a)) - z (.inr (.inr a))) -
        ∑ k : Fin K, z (.inl k) * proposalLoad P xProp k a t := by
  simp only [Matrix.mulVec, dotProduct, masterLpMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib]
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦
    mul_comm (proposalLoad P xProp k a t) (z (.inl k))
  rw [hsum]; ring

private lemma masterLpMatrix_mulVec_inr_inl (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (z : MasterLpVar K A → ℝ) (a : {a : Fin A // a.1 < j}) :
    (masterLpMatrix P xProp j *ᵥ z) (.inr (.inl a)) =
      -(z (.inr (.inl a.1)) - z (.inr (.inr a.1))) := by
  simp only [Matrix.mulVec, dotProduct, masterLpMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    zero_mul, Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma masterLpMatrix_mulVec_inr_inr (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (z : MasterLpVar K A → ℝ) (b : Bool) :
    (masterLpMatrix P xProp j *ᵥ z) (.inr (.inr b)) =
      if b then ∑ k : Fin K, z (.inl k) else -∑ k : Fin K, z (.inl k) := by
  cases b <;> simp [Matrix.mulVec, dotProduct, masterLpMatrix, Fintype.sum_sum_type]

theorem isIneqPrimalFeasible_masterLp_to_isMasterFixedFeasible
    {P : NwaPlanningProblem A T ι Inv Op} {xProp : Fin K → ∀ i, Op i} {j : ℕ} (hj : j ≤ A)
    {z : MasterLpVar K A → ℝ}
    (hz : LinearProgramming.IsIneqPrimalFeasible (masterLpMatrix P xProp j) (masterLpRhs P j) z) :
    IsMasterFixedFeasible P xProp j (fun k ↦ z (.inl k))
      (fun a ↦ z (.inr (.inl a)) - z (.inr (.inr a))) := by
  refine ⟨hj, fun k ↦ hz.nonneg (.inl k), ?_, fun a t ↦ ?_, fun a ha ↦ ?_⟩
  · have h1 := hz.le_mulVec (.inr (.inr true)); have h2 := hz.le_mulVec (.inr (.inr false))
    rw [masterLpMatrix_mulVec_inr_inr] at h1 h2
    simp only [masterLpRhs, ↓reduceIte, Bool.false_eq_true] at h1 h2; linarith
  · have h := hz.le_mulVec (.inl (a, t)); rw [masterLpMatrix_mulVec_inl] at h
    dsimp [masterLpRhs] at h; simp only [proposalLoad_apply] at h ⊢; linarith
  · have h := hz.le_mulVec (.inr (.inl ⟨a, ha⟩)); rw [masterLpMatrix_mulVec_inr_inl] at h
    dsimp [masterLpRhs] at h; linarith

theorem isMasterFixedFeasible_to_isIneqPrimalFeasible_masterLp
    {P : NwaPlanningProblem A T ι Inv Op} {xProp : Fin K → ∀ i, Op i} {j : ℕ}
    {lam : Fin K → ℝ} {lp : Fin A → ℝ} (hfeas : IsMasterFixedFeasible P xProp j lam lp) :
    let z : MasterLpVar K A → ℝ := Sum.elim lam (Sum.elim (fun a ↦ max (lp a) 0)
      (fun a ↦ max (-lp a) 0))
    LinearProgramming.IsIneqPrimalFeasible (masterLpMatrix P xProp j) (masterLpRhs P j) z ∧
      ∀ a : Fin A, z (.inr (.inl a)) - z (.inr (.inr a)) = lp a := by
  intro z
  have hsplit : ∀ a : Fin A, z (.inr (.inl a)) - z (.inr (.inr a)) = lp a := fun a ↦ by
    dsimp [z]; rcases le_total 0 (lp a) with h | h <;> simp [h]
  refine ⟨⟨fun r ↦ ?_, fun c ↦ ?_⟩, hsplit⟩
  · rcases r with ⟨a, t⟩ | ⟨⟨a, ha⟩ | b⟩
    · rw [masterLpMatrix_mulVec_inl, hsplit]; dsimp [z, masterLpRhs]
      have hl := hfeas.2.2.2.1 a t; simp only [proposalLoad_apply] at hl; linarith
    · rw [masterLpMatrix_mulVec_inr_inl, hsplit]; dsimp [masterLpRhs]
      linarith [hfeas.2.2.2.2 a ha]
    · cases b <;> rw [masterLpMatrix_mulVec_inr_inr] <;> simp [z, masterLpRhs, hfeas.2.2.1]
  · rcases c with k | (a | a)
    · exact hfeas.2.1 k
    · exact le_max_right _ _
    · exact le_max_right _ _

private lemma masterLpMatrix_transpose_mulVec_inl (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (y : MasterLpRow A T j → ℝ) (k : Fin K) :
    ((masterLpMatrix P xProp j)ᵀ *ᵥ y) (.inl k) =
      -(∑ a : Fin A, ∑ t : Fin T, y (.inl (a, t)) * proposalLoad P xProp k a t) +
        (y (.inr (.inr true)) - y (.inr (.inr false))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, masterLpMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, zero_mul, Finset.sum_const_zero,
    neg_mul, one_mul, Finset.sum_neg_distrib]
  have hc : ∑ a : Fin A, ∑ t : Fin T, proposalLoad P xProp k a t * y (.inl (a, t)) =
      ∑ a : Fin A, ∑ t : Fin T, y (.inl (a, t)) * proposalLoad P xProp k a t :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [hc]; ring

private lemma masterLpMatrix_transpose_mulVec_inr_inl (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (y : MasterLpRow A T j → ℝ) (a : Fin A) :
    ((masterLpMatrix P xProp j)ᵀ *ᵥ y) (.inr (.inl a)) =
      (∑ t : Fin T, y (.inl (a, t))) -
        if h : a.1 < j then y (.inr (.inl ⟨a, h⟩)) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, masterLpMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, neg_mul,
    Finset.sum_const_zero, add_zero]
  have h1 : ∑ a' : Fin A, ∑ t : Fin T, (if a = a' then y (.inl (a', t)) else 0) =
      ∑ t : Fin T, y (.inl (a, t)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by simp [Finset.sum_ite_eq]
  have h2 : ∑ b : {x : Fin A // x.1 < j}, (if a = b.1 then -y (.inr (.inl b)) else 0) =
      if h : a.1 < j then -y (.inr (.inl ⟨a, h⟩)) else 0 := by
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro b _ hb; simp [show a ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · exact Finset.sum_eq_zero fun b _ ↦ by simp [show a ≠ b.1 from fun h ↦ ha (h ▸ b.2)]
  rw [h1, h2]; split_ifs <;> ring

private lemma masterLpMatrix_transpose_mulVec_inr_inr (P : NwaPlanningProblem A T ι Inv Op)
    (xProp : Fin K → ∀ i, Op i) (j : ℕ) (y : MasterLpRow A T j → ℝ) (a : Fin A) :
    ((masterLpMatrix P xProp j)ᵀ *ᵥ y) (.inr (.inr a)) =
      -((masterLpMatrix P xProp j)ᵀ *ᵥ y) (.inr (.inl a)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, masterLpMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a' _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : a = a' <;> simp [h]
  · exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : a = b.1 <;> simp [h]

/-- Strong LP duality extraction for the fixed-year master problem `M(j)` when `P.peakCost` is
linear (`cPeak ⬝ᵥ lp`): produces primal optimal `(lam*, lp*)` and dual multipliers `(π₁, π₂)`
satisfying nonnegativity, peak dual feasibility, nonnegativity of existing proposal reduced costs,
and zero duality gap. -/
theorem exists_master_lp_optimal_and_dual_of_bddBelow
    {P : NwaPlanningProblem A T ι Inv Op} {φProp : Fin K → ∀ i, Inv i}
    {xProp : Fin K → ∀ i, Op i} {j : ℕ} (hj : j ≤ A)
    {cPeak : Fin A → ℝ} (hpeak : P.peakCost = fun lp ↦ cPeak ⬝ᵥ lp)
    (hne : (masterFixedObjSet P φProp xProp j).Nonempty)
    (hbdd : BddBelow (masterFixedObjSet P φProp xProp j)) :
    ∃ (lamStar : Fin K → ℝ) (lpStar : Fin A → ℝ) (π₁ : Fin A → Fin T → ℝ) (π₂ : ℝ),
      IsMasterFixedFeasible P xProp j lamStar lpStar ∧
      (∀ lam lp, IsMasterFixedFeasible P xProp j lam lp →
        masterObj P φProp xProp lamStar lpStar j ≤ masterObj P φProp xProp lam lp j) ∧
      (∀ a t, 0 ≤ π₁ a t) ∧
      (∀ a : Fin A, if a.1 < j then cPeak a ≤ ∑ t : Fin T, π₁ a t
        else ∑ t : Fin T, π₁ a t = cPeak a) ∧
      (∀ k : Fin K, 0 ≤ (∑ i : ι, dwSubproblemObj P i π₁ (φProp k i) (xProp k i)) + π₂) ∧
      masterObj P φProp xProp lamStar lpStar j =
        (∑ a : Fin A, ∑ t : Fin T, π₁ a t * P.baseLoad a t) -
          (∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
            ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit) -
          π₂ + capExPresentCost P.capExCost P.discountRate j := by
  classical
  rcases hne with ⟨_, lam₀, lp₀, hfeas₀, rfl⟩
  have hP0 := isMasterFixedFeasible_to_isIneqPrimalFeasible_masterLp hfeas₀
  have hBddLp : BddBelow ((masterLpCost P φProp xProp cPeak ⬝ᵥ ·) ''
      {z | LinearProgramming.IsIneqPrimalFeasible (masterLpMatrix P xProp j)
        (masterLpRhs P j) z}) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m - capExPresentCost P.capExCost P.discountRate j, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hle := hm ⟨_, _, isIneqPrimalFeasible_masterLp_to_isMasterFixedFeasible hj hz, rfl⟩
    rw [masterObj_apply, hpeak, ← masterLpCost_dotProduct] at hle
    linarith
  obtain ⟨zStar, yStar, hzOpt, hyOpt, hGap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow ⟨_, hP0.1⟩ hBddLp
  let lamStar : Fin K → ℝ := fun k ↦ zStar (.inl k)
  let lpStar : Fin A → ℝ := fun a ↦ zStar (.inr (.inl a)) - zStar (.inr (.inr a))
  let π₁ : Fin A → Fin T → ℝ := fun a t ↦ yStar (.inl (a, t))
  let π₂ : ℝ := yStar (.inr (.inr false)) - yStar (.inr (.inr true))
  have hFeasStar :=
    isIneqPrimalFeasible_masterLp_to_isMasterFixedFeasible hj hzOpt.isIneqPrimalFeasible
  have hOptStar : ∀ lam lp, IsMasterFixedFeasible P xProp j lam lp →
      masterObj P φProp xProp lamStar lpStar j ≤ masterObj P φProp xProp lam lp j := by
    intro lam lp hfeas
    have hsplit := isMasterFixedFeasible_to_isIneqPrimalFeasible_masterLp hfeas
    have hle := hzOpt.le_dotProduct hsplit.1
    rw [masterObj_apply, masterObj_apply, hpeak]
    have h1 : (∑ k : Fin K, lamStar k * proposalCost P φProp xProp k) + cPeak ⬝ᵥ lpStar =
        masterLpCost P φProp xProp cPeak ⬝ᵥ zStar :=
      (masterLpCost_dotProduct P φProp xProp cPeak zStar).symm
    have h2 : (∑ k : Fin K, lam k * proposalCost P φProp xProp k) + cPeak ⬝ᵥ lp =
        masterLpCost P φProp xProp cPeak ⬝ᵥ
          Sum.elim lam (Sum.elim (fun a ↦ max (lp a) 0) (fun a ↦ max (-lp a) 0)) := by
      rw [masterLpCost_dotProduct]; congr 1
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (cPeak a * ·) (hsplit.2 a).symm
    linarith
  have hDual := hyOpt.isIneqDualFeasible
  have hPeakEq : ∀ a : Fin A,
      (∑ t : Fin T, π₁ a t) - (if h : a.1 < j then yStar (.inr (.inl ⟨a, h⟩)) else 0) =
        cPeak a := fun a ↦ by
    have hpos := hDual.le (.inr (.inl a)); have hneg := hDual.le (.inr (.inr a))
    rw [masterLpMatrix_transpose_mulVec_inr_inr] at hneg
    rw [masterLpMatrix_transpose_mulVec_inr_inl] at hpos hneg
    dsimp [masterLpCost, π₁] at hpos hneg ⊢; linarith
  have hPeakDual : ∀ a : Fin A, if a.1 < j then cPeak a ≤ ∑ t : Fin T, π₁ a t
      else ∑ t : Fin T, π₁ a t = cPeak a := fun a ↦ by
    have heq := hPeakEq a
    split_ifs with ha
    · simp only [ha, ↓reduceDIte] at heq; linarith [hDual.nonneg (.inr (.inl ⟨a, ha⟩))]
    · simp only [ha, ↓reduceDIte, sub_zero] at heq; exact heq
  have hRed : ∀ k : Fin K,
      0 ≤ (∑ i : ι, dwSubproblemObj P i π₁ (φProp k i) (xProp k i)) + π₂ := fun k ↦ by
    have hk := hDual.le (.inl k); rw [masterLpMatrix_transpose_mulVec_inl] at hk
    dsimp [masterLpCost] at hk; rw [sum_dwSubproblemObj_proposal_eq]; dsimp [π₁, π₂]; linarith
  have hSumFilter :
      (∑ a : {a : Fin A // a.1 < j}, yStar (.inr (.inl a)) * P.peakLimit) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
          ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit := by
    have hSub : ∀ a : {a : Fin A // a.1 < j}, yStar (.inr (.inl a)) * P.peakLimit =
        ((∑ t : Fin T, π₁ a.1 t) - cPeak a.1) * P.peakLimit := fun a ↦ by
      have heq := hPeakEq a.1; simp only [a.2, ↓reduceDIte] at heq
      exact congrArg (· * P.peakLimit) (by linarith)
    simp_rw [hSub]
    exact (Finset.sum_subtype (Finset.univ.filter fun a : Fin A ↦ a.1 < j)
      (fun a ↦ by simp) (fun a ↦ ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit)).symm
  refine ⟨lamStar, lpStar, π₁, π₂, hFeasStar, hOptStar, fun a t ↦ hDual.nonneg (.inl (a, t)),
    hPeakDual, hRed, ?_⟩
  rw [masterObj_apply, hpeak, ← masterLpCost_dotProduct, hGap, masterLpRhs_dotProduct, hSumFilter]
  dsimp [π₁, π₂]; ring

/-- Dantzig–Wolfe pricing optimality certificate for `P(j)`: if `(lam*, lp*)` is master-feasible
with dual variables `(π₁ ≥ 0, π₂)` matching its objective and every feasible NWA action has
nonnegative reduced cost `∑ i, dwSubproblemObj P i π₁ (φ i) (x i) + π₂ ≥ 0`, then the induced
convex-combination solution `(φ̄, x̄, lp*)` is globally optimal for `P(j)`. -/
theorem master_dw_pricing_optimality
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {cPeak : Fin A → ℝ} (hpeak : P.peakCost = fun lp ↦ cPeak ⬝ᵥ lp)
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {j : ℕ} {lamStar : Fin K → ℝ} {lpStar : Fin A → ℝ}
    (hfeas : IsMasterFixedFeasible P xProp j lamStar lpStar)
    {π₁ : Fin A → Fin T → ℝ} {π₂ : ℝ} (hπ₁ : ∀ a t, 0 ≤ π₁ a t)
    (hPeakDual : ∀ a : Fin A, if a.1 < j then cPeak a ≤ ∑ t : Fin T, π₁ a t
      else ∑ t : Fin T, π₁ a t = cPeak a)
    (hMatch : masterObj P φProp xProp lamStar lpStar j =
      (∑ a : Fin A, ∑ t : Fin T, π₁ a t * P.baseLoad a t) -
        (∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
          ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit) -
        π₂ + capExPresentCost P.capExCost P.discountRate j)
    (hRed : ∀ (φ : ∀ i, Inv i) (x : ∀ i, Op i), IsOrigFeasible P φ x →
      0 ≤ (∑ i : ι, dwSubproblemObj P i π₁ (φ i) (x i)) + π₂) :
    let φBar : ∀ i, Inv i := fun i ↦ ∑ k : Fin K, lamStar k • φProp k i
    let xBar : ∀ i, Op i := fun i ↦ ∑ k : Fin K, lamStar k • xProp k i
    IsFixedCapExFeasible P j φBar xBar lpStar ∧
      (∀ φ x lp, IsFixedCapExFeasible P j φ x lp →
        epigraphObj P φBar xBar lpStar j ≤ epigraphObj P φ x lp j) ∧
      epigraphObj P φBar xBar lpStar j = fixedCapExProblemValue P j ∧
      epigraphObj P φBar xBar lpStar j = masterObj P φProp xProp lamStar lpStar j := by
  classical
  intro φBar xBar
  have ⟨hBarFeas, hBarLe⟩ := convexComb_fixed_feasible_of_proposals hconv hopCost hprop hfeas
  have hDualLower : ∀ φ x lp, IsFixedCapExFeasible P j φ x lp →
      masterObj P φProp xProp lamStar lpStar j ≤ epigraphObj P φ x lp j := by
    intro φ x lp hf
    have hCoupling :
        (∑ a : Fin A, ∑ t : Fin T, π₁ a t * P.baseLoad a t) +
          (∑ a : Fin A, ∑ t : Fin T, π₁ a t * ∑ i : ι, (P.tech i).load (x i) a t) ≤
          ∑ a : Fin A, (∑ t : Fin T, π₁ a t) * lp a := by
      calc
        _ = ∑ a : Fin A, ∑ t : Fin T,
              π₁ a t * (P.baseLoad a t + ∑ i : ι, (P.tech i).load (x i) a t) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ ≤ ∑ a : Fin A, ∑ t : Fin T, π₁ a t * lp a := Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hf.2.1 a t) (hπ₁ a t)
        _ = ∑ a : Fin A, (∑ t : Fin T, π₁ a t) * lp a :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    have hPeakBound :
        (∑ a : Fin A, (∑ t : Fin T, π₁ a t) * lp a) - cPeak ⬝ᵥ lp ≤
          ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
            ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin A ↦ a.1 < j)]
      have hNot : ∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ ¬ a.1 < j),
          ((∑ t : Fin T, π₁ a t) * lp a - cPeak a * lp a) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha' : ¬ a.1 < j := (Finset.mem_filter.mp ha).2
        have heq := hPeakDual a; simp [ha'] at heq; simp [heq]
      rw [hNot, add_zero]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have ha' : a.1 < j := (Finset.mem_filter.mp ha).2
      have hge : cPeak a ≤ ∑ t : Fin T, π₁ a t := by simpa [ha'] using hPeakDual a
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_left (hf.2.2.1 a ha') (sub_nonneg.mpr hge)
    have hSub := hRed φ x hf.1
    rw [sum_dwSubproblemObj_eq] at hSub
    rw [hMatch, epigraphObj_apply, hpeak]
    linarith
  have hGlobal : ∀ φ x lp, IsFixedCapExFeasible P j φ x lp →
      epigraphObj P φBar xBar lpStar j ≤ epigraphObj P φ x lp j :=
    fun φ x lp hf ↦ hBarLe.trans (hDualLower φ x lp hf)
  have hBdd : BddBelow (fixedCapExObjSet P j) :=
    ⟨epigraphObj P φBar xBar lpStar j, fun _ ⟨φ, x, lp, hf, hv⟩ ↦ hv ▸ hGlobal φ x lp hf⟩
  exact ⟨hBarFeas, hGlobal,
    le_antisymm (le_csInf ⟨_, φBar, xBar, lpStar, hBarFeas, rfl⟩ fun _ ⟨φ, x, lp, hf, hv⟩ ↦
      hv ▸ hGlobal φ x lp hf) (fixedCapExProblemValue_le_of_feasible hBdd hBarFeas),
    le_antisymm hBarLe (hDualLower φBar xBar lpStar hBarFeas)⟩

/-- Column-generation stopping criterion expressed directly in terms of `dwSubproblemValue`. -/
theorem master_dw_pricing_optimality_of_dwSubproblemValue
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {cPeak : Fin A → ℝ} (hpeak : P.peakCost = fun lp ↦ cPeak ⬝ᵥ lp)
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {j : ℕ} {lamStar : Fin K → ℝ} {lpStar : Fin A → ℝ}
    (hfeas : IsMasterFixedFeasible P xProp j lamStar lpStar)
    {π₁ : Fin A → Fin T → ℝ} {π₂ : ℝ} (hπ₁ : ∀ a t, 0 ≤ π₁ a t)
    (hPeakDual : ∀ a : Fin A, if a.1 < j then cPeak a ≤ ∑ t : Fin T, π₁ a t
      else ∑ t : Fin T, π₁ a t = cPeak a)
    (hMatch : masterObj P φProp xProp lamStar lpStar j =
      (∑ a : Fin A, ∑ t : Fin T, π₁ a t * P.baseLoad a t) -
        (∑ a ∈ Finset.univ.filter (fun a : Fin A ↦ a.1 < j),
          ((∑ t : Fin T, π₁ a t) - cPeak a) * P.peakLimit) -
        π₂ + capExPresentCost P.capExCost P.discountRate j)
    (hBddSub : ∀ i, BddBelow (dwSubproblemObjSet P i π₁))
    (hStop : 0 ≤ (∑ i : ι, dwSubproblemValue P i π₁) + π₂) :
    let φBar : ∀ i, Inv i := fun i ↦ ∑ k : Fin K, lamStar k • φProp k i
    let xBar : ∀ i, Op i := fun i ↦ ∑ k : Fin K, lamStar k • xProp k i
    IsFixedCapExFeasible P j φBar xBar lpStar ∧
      (∀ φ x lp, IsFixedCapExFeasible P j φ x lp →
        epigraphObj P φBar xBar lpStar j ≤ epigraphObj P φ x lp j) ∧
      epigraphObj P φBar xBar lpStar j = fixedCapExProblemValue P j ∧
      epigraphObj P φBar xBar lpStar j = masterObj P φProp xProp lamStar lpStar j := by
  refine master_dw_pricing_optimality hconv hopCost hpeak hprop hfeas hπ₁ hPeakDual hMatch
    fun φ x hOrig ↦ ?_
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    dwSubproblemValue_le_of_feasible (hBddSub i) (hOrig i).1 (hOrig i).2
  linarith

/-- Dantzig–Wolfe column-generation step dichotomy for `M(j)`: either the LP master optimal
solution induces a globally optimal solution for `P(j)`, or there exists a feasible NWA action
`(φNew, xNew)` with strictly negative reduced cost strictly outperforming all existing proposals. -/
theorem dw_column_generation_step_dichotomy
    [∀ i, AddCommGroup (Inv i)] [∀ i, Module ℝ (Inv i)]
    [∀ i, AddCommGroup (Op i)] [∀ i, Module ℝ (Op i)]
    {P : NwaPlanningProblem A T ι Inv Op} (hconv : ∀ i, IsConvexNwaTech (P.tech i))
    (hopCost : ∀ i, ConvexOn ℝ (Prod.snd '' (P.tech i).jointSet) (P.opCost i))
    {cPeak : Fin A → ℝ} (hpeak : P.peakCost = fun lp ↦ cPeak ⬝ᵥ lp)
    {φProp : Fin K → ∀ i, Inv i} {xProp : Fin K → ∀ i, Op i}
    (hprop : ∀ k, IsOrigFeasible P (φProp k) (xProp k))
    {j : ℕ} (hj : j ≤ A) (hne : (masterFixedObjSet P φProp xProp j).Nonempty)
    (hbdd : BddBelow (masterFixedObjSet P φProp xProp j)) :
    ∃ (lamStar : Fin K → ℝ) (lpStar : Fin A → ℝ) (π₁ : Fin A → Fin T → ℝ) (π₂ : ℝ),
      IsMasterFixedFeasible P xProp j lamStar lpStar ∧
      (∀ k : Fin K, 0 ≤ (∑ i : ι, dwSubproblemObj P i π₁ (φProp k i) (xProp k i)) + π₂) ∧
      ((IsFixedCapExFeasible P j (fun i ↦ ∑ k, lamStar k • φProp k i)
          (fun i ↦ ∑ k, lamStar k • xProp k i) lpStar ∧
        (∀ φ x lp, IsFixedCapExFeasible P j φ x lp →
          epigraphObj P (fun i ↦ ∑ k, lamStar k • φProp k i)
            (fun i ↦ ∑ k, lamStar k • xProp k i) lpStar j ≤ epigraphObj P φ x lp j)) ∨
       (∃ (φNew : ∀ i, Inv i) (xNew : ∀ i, Op i), IsOrigFeasible P φNew xNew ∧
          (∑ i : ι, dwSubproblemObj P i π₁ (φNew i) (xNew i)) + π₂ < 0 ∧
          ∀ k : Fin K,
            ∑ i : ι, dwSubproblemObj P i π₁ (φNew i) (xNew i) <
              ∑ i : ι, dwSubproblemObj P i π₁ (φProp k i) (xProp k i))) := by
  obtain ⟨lamStar, lpStar, π₁, π₂, hfeas, _, hπ₁, hPeakDual, hRedPool, hMatch⟩ :=
    exists_master_lp_optimal_and_dual_of_bddBelow hj hpeak hne hbdd
  refine ⟨lamStar, lpStar, π₁, π₂, hfeas, hRedPool, ?_⟩
  by_cases hAll : ∀ (φ : ∀ i, Inv i) (x : ∀ i, Op i), IsOrigFeasible P φ x →
      0 ≤ (∑ i : ι, dwSubproblemObj P i π₁ (φ i) (x i)) + π₂
  · have hOpt := master_dw_pricing_optimality hconv hopCost hpeak hprop hfeas hπ₁ hPeakDual hMatch
      hAll
    exact Or.inl ⟨hOpt.1, hOpt.2.1⟩
  · push Not at hAll
    rcases hAll with ⟨φNew, xNew, hNew, hNeg⟩
    exact Or.inr ⟨φNew, xNew, hNew, hNeg, fun k ↦ by linarith [hRedPool k]⟩

end LpMasterDuality

end Papers.arxiv_1906_01867
