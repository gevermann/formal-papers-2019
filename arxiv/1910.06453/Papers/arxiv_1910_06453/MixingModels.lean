module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_1910_06453.NetworkTopology
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import PaperLib.Optimization.Complementarity.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MPCC and NLP Temperature Mixing Models and Tangent Cones (`arXiv:1910.06453v2`)

This module formalizes the complementarity-constrained (MPCC) and nonlinear-programming (NLP)
reformulations of nodal Richmann temperature mixing, their equivalence theorems, and the
tangential-cone and Abadie constraint qualification analysis from Section 4 (`mixing-model.tex`,
`mixing-model-mpcc.tex`, and `mixing-model-nlp.tex`) of Krug, Mehrmann, and Schmidt
(`arXiv:1910.06453v2`).

## Main declarations

- `posMassFlow`, `negMassFlow`, `negMassFlow_eq_max`, `eq_posMassFlow_iff_sub_eq_max`,
  `IsMPCCFlowSplit`, `isMPCCFlowSplit_iff_pos_neg`, `isMPCCFlowSplit_iff_isNCPSolution`
- `Network.HasMPCCMixingAt`, `Network.HasMPCCMixing`,
  `Network.hasMPCCMixingAt_iff_hasTemperatureMixingAt`,
  `Network.hasMPCCMixing_iff_hasTemperatureMixing`
- `Network.HasThermalBalanceWithCp`, `Network.HasThermalBalance`,
  `Network.sum_inEdges_thermal_sub_sum_outEdges_thermal`, `Network.HasTempPropagation`,
  `Network.hasThermalBalanceAt_and_hasTempPropagationAt_iff`,
  `Network.nlp_mixing_iff_hasTemperatureMixing`,
  `exists_zero_inflow_nlp_mixing_not_hasTemperatureMixing`
- `Network.HasNoAbsTempPropagationAt`, `Network.HasNoAbsTempPropagation`,
  `Network.exists_hasNoAbsTempPropagation_iff_hasTempPropagation`,
  `Network.feasible_noAbsTempPropagation_iff_feasible_tempPropagation`
- `HasAbadieCQ`, `convex_linearizedFeasibleCone`, `not_hasAbadieCQ_mpccFlowSplitNLP_zero`,
  `not_hasAbadieCQ_nlpOutPropNLP_zero`, `mpccCone2D_ssubset_nlpInCone2D`,
  `interior_mpccCone2D_eq_empty`, `nonempty_interior_nlpInCone2D`

## Source correspondence

- `mixing-model-mpcc.tex`:
  , ,
  ,
  ,
  (lines 1--143).
- `mixing-model-nlp.tex`:
  , ,
  ,
  ,
  ,  (lines 1--411).

## Formalization Notes

None.
-/

public section

open Finset Optimization VariationalAnalysis

namespace Papers.arxiv_1910_06453

/-! ### 1. Positive/Negative Mass-Flow Splitting and MPCC Complementarity -/

/-- Positive part $\beta = \max\{0, q\}$ of an arc mass flow $q \in \mathbb{R}$. -/
def posMassFlow (q : ℝ) : ℝ := max 0 q
/-- Definitional unfolding of `posMassFlow`. -/
lemma posMassFlow_def (q : ℝ) : posMassFlow q = max 0 q := by rfl

/-- Negative part $\gamma = \beta - q$ of an arc mass flow $q \in \mathbb{R}$. -/
def negMassFlow (q : ℝ) : ℝ := posMassFlow q - q
/-- Definitional unfolding of `negMassFlow`. -/
lemma negMassFlow_def (q : ℝ) : negMassFlow q = posMassFlow q - q := by rfl

/-- Equivalent max-formulation $\beta = \max\{0, q\} \iff \beta - q = \max\{0, -q\}$. -/
theorem eq_posMassFlow_iff_sub_eq_max (β q : ℝ) : β = max 0 q ↔ β - q = max 0 (-q) := by
  rcases le_total 0 q with hq | hq
  · rw [max_eq_right hq, max_eq_left (neg_nonpos.mpr hq), sub_eq_zero]
  · rw [max_eq_left hq, max_eq_right (neg_nonneg.mpr hq)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The negative mass-flow variable $\gamma = \beta - q$ equals $\max\{0, -q\}$. -/
theorem negMassFlow_eq_max (q : ℝ) : negMassFlow q = max 0 (-q) :=
  (eq_posMassFlow_iff_sub_eq_max (posMassFlow q) q).mp (posMassFlow_def q)

/-- At zero mass flow, `posMassFlow 0 = 0`. -/
@[simp, grind =] theorem posMassFlow_zero : posMassFlow 0 = 0 := by simp [posMassFlow_def]
/-- At zero mass flow, `negMassFlow 0 = 0`. -/
@[simp, grind =] theorem negMassFlow_zero : negMassFlow 0 = 0 := by
  simp [negMassFlow_def, posMassFlow_zero]

/-- Positive mass flow is always nonnegative. -/
theorem posMassFlow_nonneg (q : ℝ) : 0 ≤ posMassFlow q := by
  rw [posMassFlow_def]; exact le_max_left 0 q
/-- Negative mass flow is always nonnegative. -/
theorem negMassFlow_nonneg (q : ℝ) : 0 ≤ negMassFlow q := by
  rw [negMassFlow_eq_max]; exact le_max_left 0 (-q)

/-- For nonnegative $q \ge 0$, `posMassFlow q = q`. -/
theorem posMassFlow_of_nonneg {q : ℝ} (hq : 0 ≤ q) : posMassFlow q = q := by
  rw [posMassFlow_def, max_eq_right hq]
/-- For nonpositive $q \le 0$, `posMassFlow q = 0`. -/
theorem posMassFlow_of_nonpos {q : ℝ} (hq : q ≤ 0) : posMassFlow q = 0 := by
  rw [posMassFlow_def, max_eq_left hq]
/-- For nonnegative $q \ge 0$, `negMassFlow q = 0`. -/
theorem negMassFlow_of_nonneg {q : ℝ} (hq : 0 ≤ q) : negMassFlow q = 0 := by
  rw [negMassFlow_def, posMassFlow_of_nonneg hq, sub_self]
/-- For nonpositive $q \le 0$, `negMassFlow q = -q`. -/
theorem negMassFlow_of_nonpos {q : ℝ} (hq : q ≤ 0) : negMassFlow q = -q := by
  rw [negMassFlow_def, posMassFlow_of_nonpos hq, zero_sub]

/-- Difference identity $\beta - \gamma = q$. -/
theorem posMassFlow_sub_negMassFlow (q : ℝ) : posMassFlow q - negMassFlow q = q := by
  rw [negMassFlow_def]; ring

/-- Sum identity $\beta + \gamma = |q|$. -/
theorem posMassFlow_add_negMassFlow (q : ℝ) : posMassFlow q + negMassFlow q = |q| := by
  rcases le_total 0 q with hq | hq
  · rw [posMassFlow_of_nonneg hq, negMassFlow_of_nonneg hq, abs_of_nonneg hq, add_zero]
  · rw [posMassFlow_of_nonpos hq, negMassFlow_of_nonpos hq, abs_of_nonpos hq, zero_add]

/-- Orthogonality $\beta \gamma = 0$ of positive and negative mass-flow parts. -/
theorem posMassFlow_mul_negMassFlow (q : ℝ) : posMassFlow q * negMassFlow q = 0 := by
  rcases le_total 0 q with hq | hq
  · rw [negMassFlow_of_nonneg hq, mul_zero]
  · rw [posMassFlow_of_nonpos hq, zero_mul]

/-- Complementarity-constrained splitting $q = \beta - \gamma$, $\beta \ge 0$, $\gamma \ge 0$,
$\beta \gamma = 0$ of an arc mass flow $q$. -/
def IsMPCCFlowSplit (q β γ : ℝ) : Prop := q = β - γ ∧ 0 ≤ β ∧ 0 ≤ γ ∧ β * γ = 0
/-- Equivalence characterization of `IsMPCCFlowSplit`. -/
@[grind =] theorem isMPCCFlowSplit_iff {q β γ : ℝ} :
    IsMPCCFlowSplit q β γ ↔ q = β - γ ∧ 0 ≤ β ∧ 0 ≤ γ ∧ β * γ = 0 := by rfl

/-- `posMassFlow q` and `negMassFlow q` satisfy `IsMPCCFlowSplit`. -/
theorem isMPCCFlowSplit_posMassFlow_negMassFlow (q : ℝ) :
    IsMPCCFlowSplit q (posMassFlow q) (negMassFlow q) :=
  ⟨(posMassFlow_sub_negMassFlow q).symm, posMassFlow_nonneg q, negMassFlow_nonneg q,
    posMassFlow_mul_negMassFlow q⟩

/-- Exact equivalence between the complementarity constraints `IsMPCCFlowSplit q β γ` and the
nonsmooth max-definitions $\beta = \max\{0, q\}$, $\gamma = \max\{0, -q\}$. -/
theorem isMPCCFlowSplit_iff_pos_neg {q β γ : ℝ} :
    IsMPCCFlowSplit q β γ ↔ β = posMassFlow q ∧ γ = negMassFlow q := by
  refine ⟨?_, fun ⟨hβ, hγ⟩ ↦ hβ ▸ hγ ▸ isMPCCFlowSplit_posMassFlow_negMassFlow q⟩
  rintro ⟨hq, hβ, hγ, hmul⟩
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · have hqle : q ≤ 0 := by linarith
    exact ⟨(posMassFlow_of_nonpos hqle).symm, by rw [negMassFlow_of_nonpos hqle]; linarith⟩
  · have hqge : 0 ≤ q := by linarith
    exact ⟨by rw [posMassFlow_of_nonneg hqge]; linarith, (negMassFlow_of_nonneg hqge).symm⟩

/-- Bridge between `IsMPCCFlowSplit q β (β - q)` and 1D nonlinear complementarity
`Complementarity.IsNCPSolution`. -/
theorem isMPCCFlowSplit_iff_isNCPSolution (q β : ℝ) :
    IsMPCCFlowSplit q β (β - q) ↔
      Complementarity.IsNCPSolution (fun x : Fin 1 → ℝ ↦ fun _ ↦ x 0 - q) (fun _ ↦ β) := by
  rw [isMPCCFlowSplit_iff, Complementarity.isNCPSolution_iff]
  refine ⟨fun ⟨_, hβ, hγ, hmul⟩ ↦ ⟨fun _ ↦ hβ, fun _ ↦ hγ, fun _ ↦ hmul⟩, ?_⟩
  rintro ⟨hβ, hγ, hmul⟩; exact ⟨by ring, hβ 0, hγ 0, hmul 0⟩

/-! ### 2. MPCC Temperature Mixing Model on a District Heating Network -/

namespace Network

section MPCCMixing
variable {V : Type*}

/-- For $a \in \mathcal{I}(u, t) \cap \delta^{\mathrm{in}}(u)$, the positive mass flow equals $q_a$
and the negative mass flow vanishes. -/
theorem posMassFlow_and_negMassFlow_of_mem_inflowArcs_of_mem_inEdges (N : Network V)
    {diam : (V × V) → ℝ} {rho : ℝ} {vel : (V × V) → ℝ} {u : V} {a : V × V}
    (hrho : 0 < rho) (hdiam : 0 < diam a)
    (hainf : a ∈ N.inflowArcs vel u) (hain : a ∈ N.inEdges u) :
    posMassFlow (arcMassFlow diam rho vel a) = arcMassFlow diam rho vel a ∧
      negMassFlow (arcMassFlow diam rho vel a) = 0 := by
  have hq : 0 ≤ arcMassFlow diam rho vel a := by
    rw [arcMassFlow_def, massFlow_nonneg_iff hdiam hrho]
    exact (N.mem_inflowArcs_iff_of_mem_inEdges vel hain).mp hainf
  exact ⟨posMassFlow_of_nonneg hq, negMassFlow_of_nonneg hq⟩

/-- For $a \in \mathcal{O}(u, t) \cap \delta^{\mathrm{in}}(u)$, the positive mass flow vanishes and
the negative mass flow equals $-q_a$. -/
theorem posMassFlow_and_negMassFlow_of_mem_outflowArcs_of_mem_inEdges (N : Network V)
    {diam : (V × V) → ℝ} {rho : ℝ} {vel : (V × V) → ℝ} {u : V} {a : V × V}
    (hrho : 0 < rho) (hdiam : 0 < diam a)
    (haoutf : a ∈ N.outflowArcs vel u) (hain : a ∈ N.inEdges u) :
    posMassFlow (arcMassFlow diam rho vel a) = 0 ∧
      negMassFlow (arcMassFlow diam rho vel a) = -arcMassFlow diam rho vel a := by
  have hq : arcMassFlow diam rho vel a ≤ 0 := by
    rw [arcMassFlow_def, massFlow_nonpos_iff hdiam hrho]
    exact ((N.mem_outflowArcs_iff_of_mem_inEdges vel hain).mp haoutf).le
  exact ⟨posMassFlow_of_nonpos hq, negMassFlow_of_nonpos hq⟩

/-- For $a \in \mathcal{I}(u, t) \cap \delta^{\mathrm{out}}(u)$, the positive mass flow vanishes
and the negative mass flow equals $-q_a$. -/
theorem posMassFlow_and_negMassFlow_of_mem_inflowArcs_of_mem_outEdges (N : Network V)
    {diam : (V × V) → ℝ} {rho : ℝ} {vel : (V × V) → ℝ} {u : V} {a : V × V}
    (hrho : 0 < rho) (hdiam : 0 < diam a)
    (hainf : a ∈ N.inflowArcs vel u) (haout : a ∈ N.outEdges u) :
    posMassFlow (arcMassFlow diam rho vel a) = 0 ∧
      negMassFlow (arcMassFlow diam rho vel a) = -arcMassFlow diam rho vel a := by
  have hq : arcMassFlow diam rho vel a ≤ 0 := by
    rw [arcMassFlow_def, massFlow_nonpos_iff hdiam hrho]
    exact (N.mem_inflowArcs_iff_of_mem_outEdges vel haout).mp hainf
  exact ⟨posMassFlow_of_nonpos hq, negMassFlow_of_nonpos hq⟩

/-- For $a \in \mathcal{O}(u, t) \cap \delta^{\mathrm{out}}(u)$, the positive mass flow equals
$q_a$ and the negative mass flow vanishes. -/
theorem posMassFlow_and_negMassFlow_of_mem_outflowArcs_of_mem_outEdges (N : Network V)
    {diam : (V × V) → ℝ} {rho : ℝ} {vel : (V × V) → ℝ} {u : V} {a : V × V}
    (hrho : 0 < rho) (hdiam : 0 < diam a)
    (haoutf : a ∈ N.outflowArcs vel u) (haout : a ∈ N.outEdges u) :
    posMassFlow (arcMassFlow diam rho vel a) = arcMassFlow diam rho vel a ∧
      negMassFlow (arcMassFlow diam rho vel a) = 0 := by
  have hq : 0 ≤ arcMassFlow diam rho vel a := by
    rw [arcMassFlow_def, massFlow_nonneg_iff hdiam hrho]
    exact ((N.mem_outflowArcs_iff_of_mem_outEdges vel haout).mp haoutf).le
  exact ⟨posMassFlow_of_nonneg hq, negMassFlow_of_nonneg hq⟩

private theorem sum_inEdges_posFlow_add_sum_outEdges_negFlow_mul (N : Network V)
    {diam : (V × V) → ℝ} {rho : ℝ} {vel posFlow negFlow : (V × V) → ℝ}
    (w : (V × V) → ℝ) {u : V} (hrho : 0 < rho) (hdiam : ∀ a ∈ N.incEdges u, 0 < diam a)
    (hsplit : ∀ a ∈ N.incEdges u,
      IsMPCCFlowSplit (arcMassFlow diam rho vel a) (posFlow a) (negFlow a)) :
    (∑ a ∈ N.inEdges u, posFlow a * w a) + ∑ a ∈ N.outEdges u, negFlow a * w a =
      ∑ a ∈ N.inflowArcs vel u, |arcMassFlow diam rho vel a| * w a := by
  classical
  let g : (V × V) → ℝ := fun a ↦ if a ∈ N.inEdges u then posFlow a * w a else negFlow a * w a
  have hinc1 : ∑ a ∈ N.incEdges u, g a =
      (∑ a ∈ N.inEdges u, posFlow a * w a) + ∑ a ∈ N.outEdges u, negFlow a * w a := by
    rw [N.incEdges_def, Finset.sum_disjUnion, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun a ha ↦ by simp only [g, ha, ↓reduceIte]
    · exact Finset.sum_congr rfl fun a ha ↦ by
        have hnot : a ∉ N.inEdges u := Finset.disjoint_left.mp (N.disjoint_outEdges_inEdges u) ha
        simp only [g, hnot, ↓reduceIte]
  have hinc2 : ∑ a ∈ N.incEdges u, g a =
      ∑ a ∈ N.inflowArcs vel u, |arcMassFlow diam rho vel a| * w a := by
    rw [← N.inflowArcs_disjUnion_outflowArcs_eq_incEdges vel u, Finset.sum_disjUnion]
    have hout0 : ∑ a ∈ N.outflowArcs vel u, g a = 0 := Finset.sum_eq_zero fun a ha ↦ by
      have hinc := N.outflowArcs_subset_incEdges vel u ha
      rcases (N.mem_outflowArcs_iff vel).mp ha with ⟨hain, _⟩ | ⟨haout, _⟩
      · simp only [g, hain, ↓reduceIte, (isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).1,
          (N.posMassFlow_and_negMassFlow_of_mem_outflowArcs_of_mem_inEdges
            hrho (hdiam a hinc) ha hain).1, zero_mul]
      · have hnot : a ∉ N.inEdges u :=
          Finset.disjoint_left.mp (N.disjoint_outEdges_inEdges u) haout
        simp only [g, hnot, ↓reduceIte, (isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).2,
          (N.posMassFlow_and_negMassFlow_of_mem_outflowArcs_of_mem_outEdges
            hrho (hdiam a hinc) ha haout).2, zero_mul]
    rw [hout0, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hinc := N.inflowArcs_subset_incEdges vel u ha
    rcases (N.mem_inflowArcs_iff vel).mp ha with ⟨hain, _⟩ | ⟨haout, _⟩
    · have h1 := (N.posMassFlow_and_negMassFlow_of_mem_inflowArcs_of_mem_inEdges
        hrho (hdiam a hinc) ha hain).1
      have hq_ge : 0 ≤ arcMassFlow diam rho vel a := by rw [← h1]; exact posMassFlow_nonneg _
      simp only [g, hain, ↓reduceIte, (isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).1, h1,
        abs_of_nonneg hq_ge]
    · have h2 := (N.posMassFlow_and_negMassFlow_of_mem_inflowArcs_of_mem_outEdges
        hrho (hdiam a hinc) ha haout).2
      have hq_le : arcMassFlow diam rho vel a ≤ 0 := by
        linarith [negMassFlow_nonneg (arcMassFlow diam rho vel a), h2]
      have hnot : a ∉ N.inEdges u :=
        Finset.disjoint_left.mp (N.disjoint_outEdges_inEdges u) haout
      simp only [g, hnot, ↓reduceIte, (isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).2, h2,
        abs_of_nonpos hq_le]
  exact hinc1.symm.trans hinc2

/-- Complementarity-constrained nodal temperature mixing at vertex `u` in terms of `posFlow`
($\beta_a$) and `negFlow` ($\gamma_a$), defined at nodes with strictly positive inflow. -/
def HasMPCCMixingAt (N : Network V) (posFlow negFlow : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) : Prop :=
  0 < (∑ a ∈ N.inEdges u, posFlow a) + ∑ a ∈ N.outEdges u, negFlow a ∧
    tNode u =
      ((∑ a ∈ N.inEdges u, posFlow a * arcNodeVal tStart tEnd a u) +
        ∑ a ∈ N.outEdges u, negFlow a * arcNodeVal tStart tEnd a u) /
      ((∑ a ∈ N.inEdges u, posFlow a) + ∑ a ∈ N.outEdges u, negFlow a) ∧
    (∀ a ∈ N.outEdges u, 0 = posFlow a * (arcNodeVal tStart tEnd a u - tNode u)) ∧
    (∀ a ∈ N.inEdges u, 0 = negFlow a * (arcNodeVal tStart tEnd a u - tNode u))
/-- Equivalence characterization of `Network.HasMPCCMixingAt`. -/
@[grind =] theorem hasMPCCMixingAt_iff {N : Network V} {posFlow negFlow : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {u : V} :
    N.HasMPCCMixingAt posFlow negFlow tNode tStart tEnd u ↔
      0 < (∑ a ∈ N.inEdges u, posFlow a) + ∑ a ∈ N.outEdges u, negFlow a ∧
        tNode u =
          ((∑ a ∈ N.inEdges u, posFlow a * arcNodeVal tStart tEnd a u) +
            ∑ a ∈ N.outEdges u, negFlow a * arcNodeVal tStart tEnd a u) /
          ((∑ a ∈ N.inEdges u, posFlow a) + ∑ a ∈ N.outEdges u, negFlow a) ∧
        (∀ a ∈ N.outEdges u, 0 = posFlow a * (arcNodeVal tStart tEnd a u - tNode u)) ∧
        (∀ a ∈ N.inEdges u, 0 = negFlow a * (arcNodeVal tStart tEnd a u - tNode u)) := by rfl

/-- Network-wide complementarity-constrained temperature mixing across `N.nodes`. -/
def HasMPCCMixing (N : Network V) (posFlow negFlow : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasMPCCMixingAt posFlow negFlow tNode tStart tEnd u
/-- Equivalence characterization of `Network.HasMPCCMixing`. -/
@[grind =] theorem hasMPCCMixing_iff {N : Network V} {posFlow negFlow : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} :
    N.HasMPCCMixing posFlow negFlow tNode tStart tEnd ↔
      ∀ u ∈ N.nodes, N.HasMPCCMixingAt posFlow negFlow tNode tStart tEnd u := by rfl

/-- Node-level equivalence between complementarity-constrained mixing `HasMPCCMixingAt` and
Richmann temperature mixing `HasTemperatureMixingAt` under positive density, positive incident pipe
diameters, and MPCC flow splitting on incident arcs. -/
theorem hasMPCCMixingAt_iff_hasTemperatureMixingAt (N : Network V)
    {diam : (V × V) → ℝ} {rho : ℝ} {vel posFlow negFlow : (V × V) → ℝ}
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) {u : V}
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.incEdges u, 0 < diam a)
    (hsplit : ∀ a ∈ N.incEdges u,
      IsMPCCFlowSplit (arcMassFlow diam rho vel a) (posFlow a) (negFlow a)) :
    N.HasMPCCMixingAt posFlow negFlow tNode tStart tEnd u ↔
      N.HasTemperatureMixingAt vel (arcMassFlow diam rho vel) tNode tStart tEnd u := by
  have hden : (∑ a ∈ N.inEdges u, posFlow a) + ∑ a ∈ N.outEdges u, negFlow a =
      N.nodalInflow vel (arcMassFlow diam rho vel) u := by
    rw [N.nodalInflow_def]
    simpa only [mul_one] using
      N.sum_inEdges_posFlow_add_sum_outEdges_negFlow_mul (fun _ ↦ 1) hrho hdiam hsplit
  rw [hasMPCCMixingAt_iff, hasTemperatureMixingAt_iff,
    N.sum_inEdges_posFlow_add_sum_outEdges_negFlow_mul
      (fun a ↦ arcNodeVal tStart tEnd a u) hrho hdiam hsplit, hden]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨hout, hin⟩ a haoutf ↦ ?_, fun houtf ↦ ⟨?_, ?_⟩⟩
  · rcases (N.mem_outflowArcs_iff vel).mp haoutf with ⟨hain, hlt⟩ | ⟨haout, hgt⟩
    · have hinc := N.inEdges_subset_incEdges u hain
      have hq_neg : arcMassFlow diam rho vel a < 0 := by
        rwa [arcMassFlow_def, massFlow_neg_iff (hdiam a hinc) hrho]
      have hne : negFlow a ≠ 0 := by
        rw [(isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).2,
          (N.posMassFlow_and_negMassFlow_of_mem_outflowArcs_of_mem_inEdges
            hrho (hdiam a hinc) haoutf hain).2]; linarith
      linarith [(mul_eq_zero.mp (hin a hain).symm).resolve_left hne]
    · have hinc := N.outEdges_subset_incEdges u haout
      have hq_pos : 0 < arcMassFlow diam rho vel a := by
        rwa [arcMassFlow_def, massFlow_pos_iff (hdiam a hinc) hrho]
      have hne : posFlow a ≠ 0 := by
        rw [(isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).1,
          (N.posMassFlow_and_negMassFlow_of_mem_outflowArcs_of_mem_outEdges
            hrho (hdiam a hinc) haoutf haout).1]; linarith
      linarith [(mul_eq_zero.mp (hout a haout).symm).resolve_left hne]
  · intro a haout
    have hinc := N.outEdges_subset_incEdges u haout
    rcases le_or_gt (vel a) 0 with hle | hgt
    · rw [(isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).1,
        (N.posMassFlow_and_negMassFlow_of_mem_inflowArcs_of_mem_outEdges hrho (hdiam a hinc)
          ((N.mem_inflowArcs_iff_of_mem_outEdges vel haout).mpr hle) haout).1, zero_mul]
    · rw [← houtf a ((N.mem_outflowArcs_iff_of_mem_outEdges vel haout).mpr hgt), sub_self, mul_zero]
  · intro a hain
    have hinc := N.inEdges_subset_incEdges u hain
    rcases le_or_gt 0 (vel a) with hge | hlt
    · rw [(isMPCCFlowSplit_iff_pos_neg.mp (hsplit a hinc)).2,
        (N.posMassFlow_and_negMassFlow_of_mem_inflowArcs_of_mem_inEdges hrho (hdiam a hinc)
          ((N.mem_inflowArcs_iff_of_mem_inEdges vel hain).mpr hge) hain).2, zero_mul]
    · rw [← houtf a ((N.mem_outflowArcs_iff_of_mem_inEdges vel hain).mpr hlt), sub_self, mul_zero]

/-- Network-wide equivalence between complementarity-constrained mixing `HasMPCCMixing` and
Richmann temperature mixing `HasTemperatureMixing` under positive fluid density, positive pipe
diameters across `N.arcs`, and `IsMPCCFlowSplit` across `N.arcs`. -/
theorem hasMPCCMixing_iff_hasTemperatureMixing (N : Network V)
    {diam : (V × V) → ℝ} {rho : ℝ} {vel posFlow negFlow : (V × V) → ℝ}
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ)
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.arcs, 0 < diam a)
    (hsplit : ∀ a ∈ N.arcs,
      IsMPCCFlowSplit (arcMassFlow diam rho vel a) (posFlow a) (negFlow a)) :
    N.HasMPCCMixing posFlow negFlow tNode tStart tEnd ↔
      N.HasTemperatureMixing vel (arcMassFlow diam rho vel) tNode tStart tEnd := by
  rw [hasMPCCMixing_iff, hasTemperatureMixing_iff]
  exact forall₂_congr fun u _ ↦
    N.hasMPCCMixingAt_iff_hasTemperatureMixingAt tNode tStart tEnd hrho
      (fun a ha ↦ hdiam a (N.incEdges_subset_arcs u ha))
      (fun a ha ↦ hsplit a (N.incEdges_subset_arcs u ha))

end MPCCMixing

/-! ### 3. NLP Thermal Energy Balance, Temperature Propagation, and Equivalences -/

section NLPMixing
variable {V : Type*}

/-- Nodal thermal energy balance $\sum_{a \in \delta^{\mathrm{in}}(u)} q_a T_{a:u} c_{\mathrm{p}} =
\sum_{a \in \delta^{\mathrm{out}}(u)} q_a T_{a:u} c_{\mathrm{p}}$ with heat capacity `cp` at `u`. -/
def HasThermalBalanceWithCpAt (N : Network V) (cp : ℝ) (q tStart tEnd : (V × V) → ℝ)
    (u : V) : Prop :=
  ∑ a ∈ N.inEdges u, q a * arcNodeVal tStart tEnd a u * cp =
    ∑ a ∈ N.outEdges u, q a * arcNodeVal tStart tEnd a u * cp
/-- Equivalence characterization of `Network.HasThermalBalanceWithCpAt`. -/
@[grind =] theorem hasThermalBalanceWithCpAt_iff {N : Network V} {cp : ℝ}
    {q tStart tEnd : (V × V) → ℝ} {u : V} :
    N.HasThermalBalanceWithCpAt cp q tStart tEnd u ↔
      ∑ a ∈ N.inEdges u, q a * arcNodeVal tStart tEnd a u * cp =
        ∑ a ∈ N.outEdges u, q a * arcNodeVal tStart tEnd a u * cp := by rfl

/-- Network-wide thermal energy balance with specific heat capacity `cp` across `N.nodes`. -/
def HasThermalBalanceWithCp (N : Network V) (cp : ℝ) (q tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasThermalBalanceWithCpAt cp q tStart tEnd u
/-- Equivalence characterization of `Network.HasThermalBalanceWithCp`. -/
@[grind =] theorem hasThermalBalanceWithCp_iff {N : Network V} {cp : ℝ}
    {q tStart tEnd : (V × V) → ℝ} :
    N.HasThermalBalanceWithCp cp q tStart tEnd ↔
      ∀ u ∈ N.nodes, N.HasThermalBalanceWithCpAt cp q tStart tEnd u := by rfl

/-- Constant-heat-capacity nodal thermal energy balance $\sum_{a \in \delta^{\mathrm{in}}(u)}
q_a T_{a:u} = \sum_{a \in \delta^{\mathrm{out}}(u)} q_a T_{a:u}$ at vertex `u`. -/
def HasThermalBalanceAt (N : Network V) (q tStart tEnd : (V × V) → ℝ) (u : V) : Prop :=
  ∑ a ∈ N.inEdges u, q a * arcNodeVal tStart tEnd a u =
    ∑ a ∈ N.outEdges u, q a * arcNodeVal tStart tEnd a u
/-- Equivalence characterization of `Network.HasThermalBalanceAt`. -/
@[grind =] theorem hasThermalBalanceAt_iff {N : Network V} {q tStart tEnd : (V × V) → ℝ} {u : V} :
    N.HasThermalBalanceAt q tStart tEnd u ↔
      ∑ a ∈ N.inEdges u, q a * arcNodeVal tStart tEnd a u =
        ∑ a ∈ N.outEdges u, q a * arcNodeVal tStart tEnd a u := by rfl

/-- Network-wide constant-heat-capacity thermal energy balance across `N.nodes`. -/
def HasThermalBalance (N : Network V) (q tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasThermalBalanceAt q tStart tEnd u
/-- Equivalence characterization of `Network.HasThermalBalance`. -/
@[grind =] theorem hasThermalBalance_iff {N : Network V} {q tStart tEnd : (V × V) → ℝ} :
    N.HasThermalBalance q tStart tEnd ↔
      ∀ u ∈ N.nodes, N.HasThermalBalanceAt q tStart tEnd u := by rfl

/-- For positive specific heat capacity $c_{\mathrm{p}} > 0$, nodal thermal energy balance with
`cp` is equivalent to `HasThermalBalanceAt`. -/
theorem hasThermalBalanceWithCpAt_iff_hasThermalBalanceAt (N : Network V) {cp : ℝ} (hcp : 0 < cp)
    (q tStart tEnd : (V × V) → ℝ) (u : V) :
    N.HasThermalBalanceWithCpAt cp q tStart tEnd u ↔ N.HasThermalBalanceAt q tStart tEnd u := by
  rw [hasThermalBalanceWithCpAt_iff, hasThermalBalanceAt_iff, ← Finset.sum_mul, ← Finset.sum_mul,
    mul_eq_mul_right_iff]
  exact or_iff_left (ne_of_gt hcp)

/-- For positive specific heat capacity $c_{\mathrm{p}} > 0$, network-wide thermal energy balance
with `cp` is equivalent to `HasThermalBalance`. -/
theorem hasThermalBalanceWithCp_iff_hasThermalBalance (N : Network V) {cp : ℝ} (hcp : 0 < cp)
    (q tStart tEnd : (V × V) → ℝ) :
    N.HasThermalBalanceWithCp cp q tStart tEnd ↔ N.HasThermalBalance q tStart tEnd :=
  forall₂_congr fun u _ ↦ N.hasThermalBalanceWithCpAt_iff_hasThermalBalanceAt hcp q tStart tEnd u

/-- Inflow/outflow reformulation of the nodal thermal energy balance difference for
`arcMassFlow diam rho vel` under positive density and positive incident pipe diameters. -/
theorem sum_inEdges_thermal_sub_sum_outEdges_thermal (N : Network V)
    (diam : (V × V) → ℝ) {rho : ℝ} (vel tStart tEnd : (V × V) → ℝ) (u : V)
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.incEdges u, 0 < diam a) :
    ∑ a ∈ N.inEdges u, arcMassFlow diam rho vel a * arcNodeVal tStart tEnd a u -
        ∑ a ∈ N.outEdges u, arcMassFlow diam rho vel a * arcNodeVal tStart tEnd a u =
      ∑ a ∈ N.inflowArcs vel u, |arcMassFlow diam rho vel a| * arcNodeVal tStart tEnd a u -
        ∑ a ∈ N.outflowArcs vel u, |arcMassFlow diam rho vel a| * arcNodeVal tStart tEnd a u :=
  N.sum_inEdges_mul_sub_sum_outEdges_mul vel (arcMassFlow diam rho vel)
    (fun a ↦ arcNodeVal tStart tEnd a u) u fun a ha ↦
    ⟨fun hv ↦ by rw [arcMassFlow_def]; exact (massFlow_nonneg_iff (hdiam a ha) hrho).mpr hv,
      fun hv ↦ by rw [arcMassFlow_def]; exact (massFlow_nonpos_iff (hdiam a ha) hrho).mpr hv⟩

/-- Nodal thermal energy balance for `arcMassFlow diam rho vel` is equivalent to equality of
inflow and outflow absolute thermal-flux sums. -/
theorem hasThermalBalanceAt_arcMassFlow_iff (N : Network V)
    (diam : (V × V) → ℝ) {rho : ℝ} (vel tStart tEnd : (V × V) → ℝ) (u : V)
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.incEdges u, 0 < diam a) :
    N.HasThermalBalanceAt (arcMassFlow diam rho vel) tStart tEnd u ↔
      ∑ a ∈ N.inflowArcs vel u, |arcMassFlow diam rho vel a| * arcNodeVal tStart tEnd a u =
        ∑ a ∈ N.outflowArcs vel u, |arcMassFlow diam rho vel a| * arcNodeVal tStart tEnd a u := by
  rw [hasThermalBalanceAt_iff, ← sub_eq_zero,
    N.sum_inEdges_thermal_sub_sum_outEdges_thermal diam vel tStart tEnd u hrho hdiam, sub_eq_zero]

/-- Nonsmooth nodal temperature propagation inequalities $v_a |T_{a:u} - T_u| \le 0$ on
$\delta^{\mathrm{out}}(u)$ and $v_a |T_{a:u} - T_u| \ge 0$ on $\delta^{\mathrm{in}}(u)$. -/
def HasTempPropagationAt (N : Network V) (vel : (V × V) → ℝ) (tNode : V → ℝ)
    (tStart tEnd : (V × V) → ℝ) (u : V) : Prop :=
  (∀ a ∈ N.outEdges u, vel a * |arcNodeVal tStart tEnd a u - tNode u| ≤ 0) ∧
    (∀ a ∈ N.inEdges u, 0 ≤ vel a * |arcNodeVal tStart tEnd a u - tNode u|)
/-- Equivalence characterization of `Network.HasTempPropagationAt`. -/
@[grind =] theorem hasTempPropagationAt_iff {N : Network V} {vel : (V × V) → ℝ} {tNode : V → ℝ}
    {tStart tEnd : (V × V) → ℝ} {u : V} :
    N.HasTempPropagationAt vel tNode tStart tEnd u ↔
      (∀ a ∈ N.outEdges u, vel a * |arcNodeVal tStart tEnd a u - tNode u| ≤ 0) ∧
        (∀ a ∈ N.inEdges u, 0 ≤ vel a * |arcNodeVal tStart tEnd a u - tNode u|) := by rfl

/-- Network-wide nonsmooth temperature propagation across `N.nodes`. -/
def HasTempPropagation (N : Network V) (vel : (V × V) → ℝ) (tNode : V → ℝ)
    (tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasTempPropagationAt vel tNode tStart tEnd u
/-- Equivalence characterization of `Network.HasTempPropagation`. -/
@[grind =] theorem hasTempPropagation_iff {N : Network V} {vel : (V × V) → ℝ} {tNode : V → ℝ}
    {tStart tEnd : (V × V) → ℝ} :
    N.HasTempPropagation vel tNode tStart tEnd ↔
      ∀ u ∈ N.nodes, N.HasTempPropagationAt vel tNode tStart tEnd u := by rfl

/-- Nodal temperature propagation `HasTempPropagationAt` holds if and only if every outflow arc
$a \in \mathcal{O}(u, t)$ carries the mixed node temperature $T_u = T_{a:u}$. -/
theorem hasTempPropagationAt_iff_forall_outflowArcs (N : Network V) (vel : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) :
    N.HasTempPropagationAt vel tNode tStart tEnd u ↔
      ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u := by
  rw [hasTempPropagationAt_iff]
  refine ⟨fun ⟨hout, hin⟩ a haoutf ↦ ?_, fun houtf ↦ ⟨?_, ?_⟩⟩
  · rcases (N.mem_outflowArcs_iff vel).mp haoutf with ⟨hain, hlt⟩ | ⟨haout, hgt⟩
    · have habs : |arcNodeVal tStart tEnd a u - tNode u| = 0 := by
        by_contra hne
        linarith [hin a hain,
          mul_neg_of_neg_of_pos hlt (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))]
      linarith [abs_eq_zero.mp habs]
    · have habs : |arcNodeVal tStart tEnd a u - tNode u| = 0 := by
        by_contra hne
        linarith [hout a haout, mul_pos hgt (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))]
      linarith [abs_eq_zero.mp habs]
  · intro a haout
    rcases le_or_gt (vel a) 0 with hle | hgt
    · exact mul_nonpos_of_nonpos_of_nonneg hle (abs_nonneg _)
    · rw [← houtf a ((N.mem_outflowArcs_iff_of_mem_outEdges vel haout).mpr hgt), sub_self,
        abs_zero, mul_zero]
  · intro a hain
    rcases le_or_gt 0 (vel a) with hge | hlt
    · exact mul_nonneg hge (abs_nonneg _)
    · rw [← houtf a ((N.mem_outflowArcs_iff_of_mem_inEdges vel hain).mpr hlt), sub_self,
        abs_zero, mul_zero]

/-- Node-level equivalence between the NLP mixing system (`HasThermalBalanceAt` and
`HasTempPropagationAt`) and Richmann temperature mixing `HasTemperatureMixingAt` under mass
balance and strictly positive nodal inflow. -/
theorem hasThermalBalanceAt_and_hasTempPropagationAt_iff (N : Network V)
    (diam : (V × V) → ℝ) {rho : ℝ} (vel : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) {u : V}
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.incEdges u, 0 < diam a)
    (hbal : N.IsMassBalancedAt (arcMassFlow diam rho vel) u)
    (hin : 0 < N.nodalInflow vel (arcMassFlow diam rho vel) u) :
    (N.HasThermalBalanceAt (arcMassFlow diam rho vel) tStart tEnd u ∧
      N.HasTempPropagationAt vel tNode tStart tEnd u) ↔
      N.HasTemperatureMixingAt vel (arcMassFlow diam rho vel) tNode tStart tEnd u := by
  set q := arcMassFlow diam rho vel
  have hmass : N.nodalInflow vel q u = ∑ a ∈ N.outflowArcs vel u, |q a| := by
    rw [N.nodalInflow_def]
    exact (N.isMassBalancedAt_arcMassFlow_iff diam vel u hrho hdiam).mp hbal
  rw [N.hasThermalBalanceAt_arcMassFlow_iff diam vel tStart tEnd u hrho hdiam,
    N.hasTempPropagationAt_iff_forall_outflowArcs,
    N.hasTemperatureMixingAt_iff_mul_nodalInflow hin]
  refine ⟨fun ⟨htherm, hout⟩ ↦ ⟨?_, hout⟩, fun ⟨hmix, hout⟩ ↦ ⟨?_, hout⟩⟩
  · calc tNode u * N.nodalInflow vel q u
        = (∑ a ∈ N.outflowArcs vel u, |q a|) * tNode u := by rw [hmass, mul_comm]
      _ = ∑ a ∈ N.outflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha ↦ by rw [hout a ha]
      _ = ∑ a ∈ N.inflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u := htherm.symm
  · calc ∑ a ∈ N.inflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u
        = (∑ a ∈ N.outflowArcs vel u, |q a|) * tNode u := by rw [← hmix, hmass, mul_comm]
      _ = ∑ a ∈ N.outflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha ↦ by rw [hout a ha]

/-- Network-wide equivalence between the NLP mixing model (`HasThermalBalance` and
`HasTempPropagation`) and Richmann temperature mixing `HasTemperatureMixing` under nodal mass
balance and strictly positive nodal inflows at all nodes. -/
theorem nlp_mixing_iff_hasTemperatureMixing (N : Network V)
    (diam : (V × V) → ℝ) {rho : ℝ} (vel : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ)
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.arcs, 0 < diam a)
    (hbal : N.IsMassBalanced (arcMassFlow diam rho vel))
    (hin : ∀ u ∈ N.nodes, 0 < N.nodalInflow vel (arcMassFlow diam rho vel) u) :
    (N.HasThermalBalance (arcMassFlow diam rho vel) tStart tEnd ∧
      N.HasTempPropagation vel tNode tStart tEnd) ↔
      N.HasTemperatureMixing vel (arcMassFlow diam rho vel) tNode tStart tEnd := by
  rw [N.isMassBalanced_iff] at hbal
  rw [hasThermalBalance_iff, hasTempPropagation_iff, hasTemperatureMixing_iff, ← forall_and]
  refine ⟨fun h u hu ↦ ?_, fun h ↦ ?_⟩
  · exact (N.hasThermalBalanceAt_and_hasTempPropagationAt_iff diam vel tNode tStart tEnd hrho
      (fun a ha ↦ hdiam a (N.incEdges_subset_arcs u ha)) (hbal u hu) (hin u hu)).mp
      ⟨(forall_and.mp h).1 u hu, (forall_and.mp h).2 u hu⟩
  · rw [forall_and]
    exact ⟨fun u hu ↦ ((N.hasThermalBalanceAt_and_hasTempPropagationAt_iff diam vel tNode tStart
        tEnd hrho (fun a ha ↦ hdiam a (N.incEdges_subset_arcs u ha)) (hbal u hu)
        (hin u hu)).mpr (h u hu)).1,
      fun u hu ↦ ((N.hasThermalBalanceAt_and_hasTempPropagationAt_iff diam vel tNode tStart
        tEnd hrho (fun a ha ↦ hdiam a (N.incEdges_subset_arcs u ha)) (hbal u hu)
        (hin u hu)).mpr (h u hu)).2⟩

/-- Smooth slack-lifted temperature propagation at vertex `u` introducing auxiliary variables
`tempDiff a u` ($\Delta T_{a, u}$) to eliminate absolute values across $\delta^{\mathrm{out}}(u)$
and $\delta^{\mathrm{in}}(u)$. -/
def HasNoAbsTempPropagationAt (N : Network V) (vel : (V × V) → ℝ) (tNode : V → ℝ)
    (tStart tEnd : (V × V) → ℝ) (tempDiff : (V × V) → V → ℝ) (u : V) : Prop :=
  (∀ a ∈ N.outEdges u, vel a * tempDiff a u ≤ 0) ∧
    (∀ a ∈ N.outEdges u, arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
    (∀ a ∈ N.outEdges u, tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u) ∧
    (∀ a ∈ N.inEdges u, 0 ≤ vel a * tempDiff a u) ∧
    (∀ a ∈ N.inEdges u, arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
    (∀ a ∈ N.inEdges u, tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u)
/-- Equivalence characterization of `Network.HasNoAbsTempPropagationAt`. -/
@[grind =] theorem hasNoAbsTempPropagationAt_iff {N : Network V} {vel : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {tempDiff : (V × V) → V → ℝ} {u : V} :
    N.HasNoAbsTempPropagationAt vel tNode tStart tEnd tempDiff u ↔
      (∀ a ∈ N.outEdges u, vel a * tempDiff a u ≤ 0) ∧
        (∀ a ∈ N.outEdges u, arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
        (∀ a ∈ N.outEdges u, tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u) ∧
        (∀ a ∈ N.inEdges u, 0 ≤ vel a * tempDiff a u) ∧
        (∀ a ∈ N.inEdges u, arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
        (∀ a ∈ N.inEdges u, tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u) := by rfl

/-- Network-wide smooth slack-lifted temperature propagation across `N.nodes`. -/
def HasNoAbsTempPropagation (N : Network V) (vel : (V × V) → ℝ) (tNode : V → ℝ)
    (tStart tEnd : (V × V) → ℝ) (tempDiff : (V × V) → V → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasNoAbsTempPropagationAt vel tNode tStart tEnd tempDiff u
/-- Equivalence characterization of `Network.HasNoAbsTempPropagation`. -/
@[grind =] theorem hasNoAbsTempPropagation_iff {N : Network V} {vel : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {tempDiff : (V × V) → V → ℝ} :
    N.HasNoAbsTempPropagation vel tNode tStart tEnd tempDiff ↔
      ∀ u ∈ N.nodes, N.HasNoAbsTempPropagationAt vel tNode tStart tEnd tempDiff u := by rfl

private theorem noAbs_step_out {v x y d : ℝ} (hv : v * d ≤ 0) (h1 : x - y ≤ d) (h2 : y - x ≤ d) :
    v * |x - y| ≤ 0 := by
  have habs : |x - y| ≤ d := abs_sub_le_iff.mpr ⟨h1, h2⟩
  rcases le_or_gt v 0 with hv_le | hv_gt
  · exact mul_nonpos_of_nonpos_of_nonneg hv_le (abs_nonneg _)
  · have hd0 : d = 0 := le_antisymm (by nlinarith) ((abs_nonneg _).trans habs)
    rw [le_antisymm (hd0 ▸ habs) (abs_nonneg _), mul_zero]

private theorem noAbs_step_in {v x y d : ℝ} (hv : 0 ≤ v * d) (h1 : x - y ≤ d) (h2 : y - x ≤ d) :
    0 ≤ v * |x - y| := by
  have habs : |x - y| ≤ d := abs_sub_le_iff.mpr ⟨h1, h2⟩
  rcases le_or_gt 0 v with hv_ge | hv_lt
  · exact mul_nonneg hv_ge (abs_nonneg _)
  · have hd0 : d = 0 := le_antisymm (by nlinarith) ((abs_nonneg _).trans habs)
    rw [le_antisymm (hd0 ▸ habs) (abs_nonneg _), mul_zero]

/-- Node-level slack-projection equivalence: smooth slack-lifted propagation holds for some
`tempDiff` if and only if nonsmooth propagation `HasTempPropagationAt` holds. -/
theorem exists_hasNoAbsTempPropagationAt_iff (N : Network V) (vel : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) :
    (∃ tempDiff : (V × V) → V → ℝ,
        N.HasNoAbsTempPropagationAt vel tNode tStart tEnd tempDiff u) ↔
      N.HasTempPropagationAt vel tNode tStart tEnd u := by
  refine ⟨?_, fun ⟨hout, hin⟩ ↦ ⟨fun a w ↦ |arcNodeVal tStart tEnd a w - tNode w|,
    hout, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).1, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2,
    hin, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).1, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2⟩⟩
  rintro ⟨tempDiff, hout, hout1, hout2, hin, hin1, hin2⟩
  exact ⟨fun a ha ↦ noAbs_step_out (hout a ha) (hout1 a ha) (hout2 a ha),
    fun a ha ↦ noAbs_step_in (hin a ha) (hin1 a ha) (hin2 a ha)⟩

/-- Network-wide slack-projection equivalence: for any fixed state `(vel, tNode, tStart, tEnd)`,
there exist auxiliary slack variables `tempDiff` satisfying `HasNoAbsTempPropagation` if and only
if `HasTempPropagation` holds. -/
theorem exists_hasNoAbsTempPropagation_iff_hasTempPropagation (N : Network V)
    (vel : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) :
    (∃ tempDiff : (V × V) → V → ℝ,
        N.HasNoAbsTempPropagation vel tNode tStart tEnd tempDiff) ↔
      N.HasTempPropagation vel tNode tStart tEnd := by
  refine ⟨fun ⟨tempDiff, h⟩ u hu ↦
    (N.exists_hasNoAbsTempPropagationAt_iff vel tNode tStart tEnd u).mp ⟨tempDiff, h u hu⟩,
    fun h ↦ ⟨fun a w ↦ |arcNodeVal tStart tEnd a w - tNode w|, fun u hu ↦ ?_⟩⟩
  obtain ⟨hout, hin⟩ := h u hu
  exact ⟨hout, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).1, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2,
    hin, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).1, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2⟩

/-- Full-system feasibility equivalence: the smooth slack-lifted temperature propagation system is
feasible if and only if the nonsmooth temperature propagation system is feasible. -/
theorem feasible_noAbsTempPropagation_iff_feasible_tempPropagation (N : Network V) :
    (∃ (vel : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ)
        (tempDiff : (V × V) → V → ℝ),
      N.HasNoAbsTempPropagation vel tNode tStart tEnd tempDiff) ↔
      ∃ (vel : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ),
        N.HasTempPropagation vel tNode tStart tEnd := by
  simp only [N.exists_hasNoAbsTempPropagation_iff_hasTempPropagation]

/-- Combined smooth NLP mixing equivalence: under mass balance and positive nodal inflows, thermal
energy balance together with smooth slack-lifted propagation is equivalent to Richmann mixing. -/
theorem nlp_noAbs_mixing_iff_hasTemperatureMixing (N : Network V)
    (diam : (V × V) → ℝ) {rho : ℝ} (vel : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ)
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.arcs, 0 < diam a)
    (hbal : N.IsMassBalanced (arcMassFlow diam rho vel))
    (hin : ∀ u ∈ N.nodes, 0 < N.nodalInflow vel (arcMassFlow diam rho vel) u) :
    (N.HasThermalBalance (arcMassFlow diam rho vel) tStart tEnd ∧
      ∃ tempDiff : (V × V) → V → ℝ,
        N.HasNoAbsTempPropagation vel tNode tStart tEnd tempDiff) ↔
      N.HasTemperatureMixing vel (arcMassFlow diam rho vel) tNode tStart tEnd := by
  rw [N.exists_hasNoAbsTempPropagation_iff_hasTempPropagation,
    N.nlp_mixing_iff_hasTemperatureMixing diam vel tNode tStart tEnd hrho hdiam hbal hin]

end NLPMixing

end Network

/-! ### 4. Tangential Cones, Failure of Abadie CQ, and 2D Cone Comparison -/

/-- The Abadie constraint qualification (ACQ) for a nonlinear program `P` at `x`: the Bouligand
tangent cone `posTangentConeAt P.feasibleSet x` coincides with `P.linearizedFeasibleCone x`. -/
def HasAbadieCQ {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  posTangentConeAt P.feasibleSet x = P.linearizedFeasibleCone x
/-- Equivalence characterization of `HasAbadieCQ`. -/
@[grind =] theorem hasAbadieCQ_iff {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {P : NonlinearProgram E ιEq ιIneq} {x : E} :
    HasAbadieCQ P x ↔ posTangentConeAt P.feasibleSet x = P.linearizedFeasibleCone x := by rfl

/-- The linearized feasible cone `P.linearizedFeasibleCone x` of any nonlinear program is convex. -/
theorem convex_linearizedFeasibleCone {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    Convex ℝ (P.linearizedFeasibleCone x) := by
  intro u hu v hv a b ha hb _
  rw [NonlinearProgram.mem_linearizedFeasibleCone_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, hu.1 i, hv.1 i, smul_zero, smul_zero, add_zero]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu.2 j hj)) (mul_nonneg hb (hv.2 j hj))

/-- Whenever the Bouligand tangent cone `posTangentConeAt P.feasibleSet x` is nonconvex, the
Abadie constraint qualification `HasAbadieCQ P x` fails. -/
theorem not_hasAbadieCQ_of_not_convex_posTangentConeAt {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hnc : ¬ Convex ℝ (posTangentConeAt P.feasibleSet x)) : ¬ HasAbadieCQ P x := by
  rw [hasAbadieCQ_iff]; exact fun heq ↦ hnc (heq ▸ convex_linearizedFeasibleCone P x)

private theorem isClosed_feasibleSet {E ιEq ιIneq : Type*} [TopologicalSpace E]
    (P : NonlinearProgram E ιEq ιIneq)
    (hEq : ∀ i, Continuous (P.eqCon i)) (hIneq : ∀ j, Continuous (P.ineqCon j)) :
    IsClosed P.feasibleSet := by
  have heq : P.feasibleSet = (⋂ i, {x | P.eqCon i x = 0}) ∩ (⋂ j, {x | 0 ≤ P.ineqCon j x}) := by
    ext x; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_eq (hEq i) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (hIneq j))

private theorem posTangentConeAt_zero_of_isClosed_cone {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : IsClosed C) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ C, c • v ∈ C) :
    posTangentConeAt C 0 = C := by
  simpa only [zero_add, Set.image_id'] using
    VariationalAnalysis.posTangentConeAt_cone_eq hC hcone (0 : E)

private def eucCoord {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ := x k

private theorem continuous_coord_euclidean {n : ℕ} (k : Fin n) :
    Continuous (eucCoord (n := n) k) :=
  (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))

/-- Nonlinear program on `EuclideanSpace ℝ (Fin 3)` with variables $x = (q, \beta, \gamma)$
encoding the MPCC flow-splitting constraints $q - \beta + \gamma = 0$, $\beta \gamma = 0$,
$\beta \ge 0$, and $\gamma \ge 0$. -/
def mpccFlowSplitNLP : NonlinearProgram (EuclideanSpace ℝ (Fin 3)) (Fin 2) (Fin 2) where
  obj := fun _ ↦ 0
  eqCon := ![fun x ↦ x 0 - x 1 + x 2, fun x ↦ x 1 * x 2]
  ineqCon := ![fun x ↦ x 1, fun x ↦ x 2]
/-- Definitional unfolding of `mpccFlowSplitNLP`. -/
lemma mpccFlowSplitNLP_def : mpccFlowSplitNLP = NonlinearProgram.mk (fun _ ↦ 0)
    ![fun x ↦ x 0 - x 1 + x 2, fun x ↦ x 1 * x 2] ![fun x ↦ x 1, fun x ↦ x 2] := by rfl

/-- Feasibility for `mpccFlowSplitNLP` on $x = (q, \beta, \gamma)$ is equivalent to
`IsMPCCFlowSplit (x 0) (x 1) (x 2)`. -/
theorem mem_feasibleSet_mpccFlowSplitNLP_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ mpccFlowSplitNLP.feasibleSet ↔ IsMPCCFlowSplit (x 0) (x 1) (x 2) := by
  rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
    isMPCCFlowSplit_iff, mpccFlowSplitNLP_def]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨⟨hlin, hmul⟩, h1, h2⟩ ↦ ⟨by linarith, h1, h2, hmul⟩,
    fun ⟨hq, h1, h2, hmul⟩ ↦ ⟨⟨by linarith, hmul⟩, h1, h2⟩⟩

/-- At zero flow $x = 0$, the Bouligand tangent cone of `mpccFlowSplitNLP.feasibleSet` equals
`mpccFlowSplitNLP.feasibleSet`. -/
theorem posTangentConeAt_mpccFlowSplitNLP_zero :
    posTangentConeAt mpccFlowSplitNLP.feasibleSet 0 = mpccFlowSplitNLP.feasibleSet := by
  refine posTangentConeAt_zero_of_isClosed_cone (isClosed_feasibleSet mpccFlowSplitNLP ?_ ?_) ?_
  · simp only [Fin.forall_fin_two, mpccFlowSplitNLP_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨((continuous_coord_euclidean 0).sub (continuous_coord_euclidean 1)).add
      (continuous_coord_euclidean 2),
      (continuous_coord_euclidean 1).mul (continuous_coord_euclidean 2)⟩
  · simp only [Fin.forall_fin_two, mpccFlowSplitNLP_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨continuous_coord_euclidean 1, continuous_coord_euclidean 2⟩
  · intro c hc v hv
    rw [mem_feasibleSet_mpccFlowSplitNLP_iff] at hv ⊢
    obtain ⟨hq, h1, h2, hmul⟩ := hv
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination c * hq, mul_nonneg hc h1, mul_nonneg hc h2,
      by linear_combination c ^ 2 * hmul⟩

/-- The Bouligand tangent cone of `mpccFlowSplitNLP` at zero flow is nonconvex. -/
theorem not_convex_posTangentConeAt_mpccFlowSplitNLP_zero :
    ¬ Convex ℝ (posTangentConeAt mpccFlowSplitNLP.feasibleSet 0) := by
  rw [posTangentConeAt_mpccFlowSplitNLP_zero]; intro hconv
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 1]
  have hu : u ∈ mpccFlowSplitNLP.feasibleSet := by
    rw [mem_feasibleSet_mpccFlowSplitNLP_iff, isMPCCFlowSplit_iff]; simp [u]
  have hv : v ∈ mpccFlowSplitNLP.feasibleSet := by
    rw [mem_feasibleSet_mpccFlowSplitNLP_iff, isMPCCFlowSplit_iff]; simp [v]
  have hm := hconv hu hv (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [mem_feasibleSet_mpccFlowSplitNLP_iff, isMPCCFlowSplit_iff] at hm
  have hmul := hm.2.2.2; simp [u, v] at hmul

/-- The MPCC flow-splitting constraints violate the Abadie constraint qualification at zero flow. -/
theorem not_hasAbadieCQ_mpccFlowSplitNLP_zero : ¬ HasAbadieCQ mpccFlowSplitNLP 0 :=
  not_hasAbadieCQ_of_not_convex_posTangentConeAt not_convex_posTangentConeAt_mpccFlowSplitNLP_zero

/-- Nonlinear program on `EuclideanSpace ℝ (Fin 4)` with variables $x = (v, \Delta T, T_{a:u}, T_u)$
encoding the smooth outgoing-arc temperature propagation constraints $-v \Delta T \ge 0$,
$\Delta T - (T_{a:u} - T_u) \ge 0$, and $\Delta T - (T_u - T_{a:u}) \ge 0$. -/
def nlpOutPropNLP : NonlinearProgram (EuclideanSpace ℝ (Fin 4)) Empty (Fin 3) where
  obj := fun _ ↦ 0
  eqCon := Empty.elim
  ineqCon := ![fun x ↦ -x 0 * x 1, fun x ↦ x 1 - (x 2 - x 3), fun x ↦ x 1 - (x 3 - x 2)]
/-- Definitional unfolding of `nlpOutPropNLP`. -/
lemma nlpOutPropNLP_def : nlpOutPropNLP = NonlinearProgram.mk (fun _ ↦ 0) Empty.elim
    ![fun x ↦ -x 0 * x 1, fun x ↦ x 1 - (x 2 - x 3), fun x ↦ x 1 - (x 3 - x 2)] := by rfl

/-- Explicit coordinate characterization of `nlpOutPropNLP.feasibleSet`. -/
theorem mem_feasibleSet_nlpOutPropNLP_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ nlpOutPropNLP.feasibleSet ↔ x 0 * x 1 ≤ 0 ∧ x 2 - x 3 ≤ x 1 ∧ x 3 - x 2 ≤ x 1 := by
  rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff, nlpOutPropNLP_def]
  simp only [IsEmpty.forall_iff, true_and, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, and_true]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- At $x = 0$ ($v = \Delta T = 0$), the Bouligand tangent cone of `nlpOutPropNLP.feasibleSet`
equals `nlpOutPropNLP.feasibleSet`. -/
theorem posTangentConeAt_nlpOutPropNLP_zero :
    posTangentConeAt nlpOutPropNLP.feasibleSet 0 = nlpOutPropNLP.feasibleSet := by
  refine posTangentConeAt_zero_of_isClosed_cone
    (isClosed_feasibleSet nlpOutPropNLP (fun i ↦ i.elim) ?_) ?_
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, nlpOutPropNLP_def,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    exact ⟨(continuous_coord_euclidean 0).neg.mul (continuous_coord_euclidean 1),
      (continuous_coord_euclidean 1).sub
        ((continuous_coord_euclidean 2).sub (continuous_coord_euclidean 3)),
      (continuous_coord_euclidean 1).sub
        ((continuous_coord_euclidean 3).sub (continuous_coord_euclidean 2))⟩
  · intro c hc v hv
    rw [mem_feasibleSet_nlpOutPropNLP_iff] at hv ⊢
    obtain ⟨h0, h1, h2⟩ := hv
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The Bouligand tangent cone of `nlpOutPropNLP` at $v = \Delta T = 0$ is nonconvex. -/
theorem not_convex_posTangentConeAt_nlpOutPropNLP_zero :
    ¬ Convex ℝ (posTangentConeAt nlpOutPropNLP.feasibleSet 0) := by
  rw [posTangentConeAt_nlpOutPropNLP_zero]; intro hconv
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, 0, 0]
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-1, 2, 0, 0]
  have hu : u ∈ nlpOutPropNLP.feasibleSet := by rw [mem_feasibleSet_nlpOutPropNLP_iff]; simp [u]
  have hv : v ∈ nlpOutPropNLP.feasibleSet := by rw [mem_feasibleSet_nlpOutPropNLP_iff]; simp [v]
  have hm := hconv hu hv (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [mem_feasibleSet_nlpOutPropNLP_iff] at hm
  have h0 := hm.1; simp [u, v] at h0; norm_num at h0

/-- The smooth NLP temperature propagation constraints also violate `HasAbadieCQ` at
$v = \Delta T = 0$. -/
theorem not_hasAbadieCQ_nlpOutPropNLP_zero : ¬ HasAbadieCQ nlpOutPropNLP 0 :=
  not_hasAbadieCQ_of_not_convex_posTangentConeAt not_convex_posTangentConeAt_nlpOutPropNLP_zero

/-- Two-dimensional complementarity cone $\{p \in \mathbb{R}^2 \mid p_0 \ge 0,\ p_1 \ge 0,\
p_0 p_1 = 0\}$ consisting of the two nonnegative coordinate axes of the MPCC mixing model. -/
def mpccCone2D : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 * p 1 = 0}
/-- Definitional unfolding of `mpccCone2D`. -/
lemma mpccCone2D_def :
    mpccCone2D = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 * p 1 = 0} := by rfl
/-- Membership characterization of `mpccCone2D`. -/
@[simp, grind =] theorem mem_mpccCone2D_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ mpccCone2D ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 * p 1 = 0 := by rfl

/-- Two-dimensional NLP incoming-propagation cone $\{p \in \mathbb{R}^2 \mid p_1 \ge 0,\
p_0 p_1 \ge 0\}$ consisting of the entire first quadrant together with the nonpositive first axis.
-/
def nlpInCone2D : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1 ∧ 0 ≤ p 0 * p 1}
/-- Definitional unfolding of `nlpInCone2D`. -/
lemma nlpInCone2D_def :
    nlpInCone2D = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ 0 ≤ p 0 * p 1} := by rfl
/-- Membership characterization of `nlpInCone2D`. -/
@[simp, grind =] theorem mem_nlpInCone2D_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ nlpInCone2D ↔ 0 ≤ p 1 ∧ 0 ≤ p 0 * p 1 := by rfl

/-- At the origin, `posTangentConeAt mpccCone2D 0 = mpccCone2D`. -/
theorem posTangentConeAt_mpccCone2D_zero : posTangentConeAt mpccCone2D 0 = mpccCone2D := by
  refine posTangentConeAt_zero_of_isClosed_cone ?_ ?_
  · rw [mpccCone2D_def]
    exact (isClosed_le continuous_const (continuous_coord_euclidean 0)).inter
      ((isClosed_le continuous_const (continuous_coord_euclidean 1)).inter
        (isClosed_eq ((continuous_coord_euclidean 0).mul (continuous_coord_euclidean 1))
          continuous_const))
  · intro c hc v hv
    rw [mem_mpccCone2D_iff] at hv ⊢
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc hv.1, mul_nonneg hc hv.2.1, by linear_combination c ^ 2 * hv.2.2⟩

/-- At the origin, `posTangentConeAt nlpInCone2D 0 = nlpInCone2D`. -/
theorem posTangentConeAt_nlpInCone2D_zero : posTangentConeAt nlpInCone2D 0 = nlpInCone2D := by
  refine posTangentConeAt_zero_of_isClosed_cone ?_ ?_
  · rw [nlpInCone2D_def]
    exact (isClosed_le continuous_const (continuous_coord_euclidean 1)).inter
      (isClosed_le continuous_const
        ((continuous_coord_euclidean 0).mul (continuous_coord_euclidean 1)))
  · intro c hc v hv
    rw [mem_nlpInCone2D_iff] at hv ⊢
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    exact ⟨mul_nonneg hc hv.1, by nlinarith [hv.2]⟩

/-- Strict inclusion `mpccCone2D ⊂ nlpInCone2D`: the NLP tangential cone strictly enlarges the MPCC
complementarity cone by including the positive open quadrant. -/
theorem mpccCone2D_ssubset_nlpInCone2D : mpccCone2D ⊂ nlpInCone2D := by
  rw [Set.ssubset_def]
  refine ⟨fun p ⟨_, hp1, hmul⟩ ↦ ⟨hp1, le_of_eq hmul.symm⟩, fun hsub ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hw : w ∈ nlpInCone2D := by simp [w]
  have hmpcc := (mem_mpccCone2D_iff w).mp (hsub hw)
  simp [w] at hmpcc

/-- Despite having nonempty interior, `nlpInCone2D` remains nonconvex. -/
theorem not_convex_nlpInCone2D : ¬ Convex ℝ nlpInCone2D := by
  intro hconv
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  have hu : u ∈ nlpInCone2D := by simp [u]
  have hv : v ∈ nlpInCone2D := by simp [v]
  have hm := (mem_nlpInCone2D_iff _).mp (hconv hu hv
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
  have hmul := hm.2; simp [u, v] at hmul; norm_num at hmul

/-- The 2D MPCC complementarity cone `mpccCone2D` has empty topological interior. -/
theorem interior_mpccCone2D_eq_empty : interior mpccCone2D = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hp_mem : p ∈ mpccCone2D := hball (Metric.mem_ball_self hε)
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let δ : ℝ := ε / (2 * (‖e‖ + 1))
  have hden_pos : 0 < 2 * (‖e‖ + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos hε hden_pos
  have hq_ball : p + δ • e ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖e‖ = ε * ‖e‖ / (2 * (‖e‖ + 1)) := div_mul_eq_mul_div _ _ _
      _ < ε := (div_lt_iff₀ hden_pos).mpr (by nlinarith [norm_nonneg e])
  obtain ⟨_, _, hmul⟩ := (mem_mpccCone2D_iff _).mp (hball hq_ball)
  have hq0 : 0 < (p + δ • e) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero]
    linarith [hp_mem.1]
  have hq1 : 0 < (p + δ • e) 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    linarith [hp_mem.2.1]
  linarith [mul_pos hq0 hq1]

/-- The point `(1, 1)` belongs to the topological interior of `nlpInCone2D`. -/
theorem mem_interior_nlpInCone2D_one_one :
    WithLp.toLp 2 ![(1 : ℝ), 1] ∈ interior nlpInCone2D := by
  refine mem_interior.mpr ⟨{p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1},
    fun p ⟨h0, h1⟩ ↦ ⟨h1.le, (mul_pos h0 h1).le⟩,
    (isOpen_lt continuous_const (continuous_coord_euclidean 0)).inter
      (isOpen_lt continuous_const (continuous_coord_euclidean 1)), by simp⟩

/-- Unlike `mpccCone2D`, the 2D NLP tangent cone `nlpInCone2D` has nonempty interior. -/
theorem nonempty_interior_nlpInCone2D : (interior nlpInCone2D).Nonempty :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 1], mem_interior_nlpInCone2D_one_one⟩

/-! ### 5. Zero-Inflow Sharpness and Joint Benchmark Satisfiability (`simpleLoopNetwork`) -/

/-- Sharpness of the positive-inflow hypothesis in `Network.nlp_mixing_iff_hasTemperatureMixing`:
on `simpleLoopNetwork` at zero flow velocity (`nodalInflow = 0`), nodal mass balance, thermal
energy balance, and temperature propagation all hold for distinct temperatures `tNode₁ ≠ tNode₂`,
while `HasTemperatureMixing` fails for every `tNode` because nodal inflow vanishes. -/
theorem exists_zero_inflow_nlp_mixing_not_hasTemperatureMixing :
    ∃ (diam : (Fin 4 × Fin 4) → ℝ) (rho : ℝ) (vel : (Fin 4 × Fin 4) → ℝ)
      (tNode₁ tNode₂ : Fin 4 → ℝ) (tStart tEnd : (Fin 4 × Fin 4) → ℝ),
      0 < rho ∧ (∀ a ∈ simpleLoopNetwork.arcs, 0 < diam a) ∧
      simpleLoopNetwork.IsMassBalanced (arcMassFlow diam rho vel) ∧
      (∀ u ∈ simpleLoopNetwork.nodes,
        simpleLoopNetwork.nodalInflow vel (arcMassFlow diam rho vel) u = 0) ∧
      tNode₁ ≠ tNode₂ ∧
      simpleLoopNetwork.HasThermalBalance (arcMassFlow diam rho vel) tStart tEnd ∧
      simpleLoopNetwork.HasTempPropagation vel tNode₁ tStart tEnd ∧
      simpleLoopNetwork.HasTempPropagation vel tNode₂ tStart tEnd ∧
      ∀ tNode : Fin 4 → ℝ, ¬ simpleLoopNetwork.HasTemperatureMixing vel (arcMassFlow diam rho vel)
        tNode tStart tEnd := by
  let diam : (Fin 4 × Fin 4) → ℝ := fun _ ↦ 1
  let rho : ℝ := 1000
  let vel : (Fin 4 × Fin 4) → ℝ := fun _ ↦ 0
  let tNode₁ : Fin 4 → ℝ := fun _ ↦ 350
  let tNode₂ : Fin 4 → ℝ := fun _ ↦ 360
  let tStart : (Fin 4 × Fin 4) → ℝ := fun _ ↦ 350
  let tEnd : (Fin 4 × Fin 4) → ℝ := fun _ ↦ 350
  have hq0 : ∀ a, arcMassFlow diam rho vel a = 0 := fun a ↦ by simp [arcMassFlow_def, vel]
  have hin0 : ∀ u, simpleLoopNetwork.nodalInflow vel (arcMassFlow diam rho vel) u = 0 := fun u ↦ by
    rw [Network.nodalInflow_def]; exact Finset.sum_eq_zero fun a _ ↦ by rw [hq0, abs_zero]
  refine ⟨diam, rho, vel, tNode₁, tNode₂, tStart, tEnd, by norm_num, fun _ _ ↦ one_pos,
    ?_, fun u _ ↦ hin0 u, ?_, ?_,
    fun u _ ↦ ⟨fun _ _ ↦ by simp [vel], fun _ _ ↦ by simp [vel]⟩,
    fun u _ ↦ ⟨fun _ _ ↦ by simp [vel], fun _ _ ↦ by simp [vel]⟩, ?_⟩
  · rw [Network.isMassBalanced_iff]; intro u _; rw [Network.isMassBalancedAt_iff]; simp [hq0]
  · intro heq; have h0 := congr_fun heq 0; norm_num [tNode₁, tNode₂] at h0
  · rw [Network.hasThermalBalance_iff]; intro u _; rw [Network.hasThermalBalanceAt_iff]; simp [hq0]
  · intro tNode hmix
    have h0 : (0 : Fin 4) ∈ simpleLoopNetwork.nodes := by rw [simpleLoopNetwork_nodes]; decide
    have hpos := (Network.hasTemperatureMixingAt_iff.mp
      (Network.hasTemperatureMixing_iff.mp hmix 0 h0)).1
    exact lt_irrefl (0 : ℝ) (hin0 0 ▸ hpos)

/-- Joint intended-domain non-vacuity witness on `simpleLoopNetwork` simultaneously satisfying
positive nodal inflows, nodal mass balance, MPCC flow splitting and complementarity mixing, thermal
energy balance (with and without $c_{\mathrm{p}}$), nonsmooth and smooth slack-lifted temperature
propagation, and Richmann temperature mixing. -/
theorem exists_mpcc_and_nlp_mixing_simpleLoopNetwork :
    ∃ (diam : (Fin 4 × Fin 4) → ℝ) (rho cp : ℝ)
      (vel posFlow negFlow : (Fin 4 × Fin 4) → ℝ) (tNode : Fin 4 → ℝ)
      (tStart tEnd : (Fin 4 × Fin 4) → ℝ) (tempDiff : (Fin 4 × Fin 4) → Fin 4 → ℝ),
      (∀ a ∈ simpleLoopNetwork.arcs, 0 < diam a) ∧ 0 < rho ∧ 0 < cp ∧
      (∀ u ∈ simpleLoopNetwork.nodes,
        0 < simpleLoopNetwork.nodalInflow vel (arcMassFlow diam rho vel) u) ∧
      simpleLoopNetwork.IsMassBalanced (arcMassFlow diam rho vel) ∧
      (∀ a ∈ simpleLoopNetwork.arcs,
        IsMPCCFlowSplit (arcMassFlow diam rho vel a) (posFlow a) (negFlow a)) ∧
      simpleLoopNetwork.HasMPCCMixing posFlow negFlow tNode tStart tEnd ∧
      simpleLoopNetwork.HasThermalBalanceWithCp cp (arcMassFlow diam rho vel) tStart tEnd ∧
      simpleLoopNetwork.HasThermalBalance (arcMassFlow diam rho vel) tStart tEnd ∧
      simpleLoopNetwork.HasTempPropagation vel tNode tStart tEnd ∧
      simpleLoopNetwork.HasNoAbsTempPropagation vel tNode tStart tEnd tempDiff ∧
      simpleLoopNetwork.HasTemperatureMixing vel (arcMassFlow diam rho vel)
        tNode tStart tEnd := by
  obtain ⟨diam, rho, cp, vel, _, tNode, _, _, tStart, tEnd,
    hdiam, hrho, hcp, hin, hbal, _, _, hmix⟩ := exists_physical_state_simpleLoopNetwork
  let posFlow : (Fin 4 × Fin 4) → ℝ := fun a ↦ posMassFlow (arcMassFlow diam rho vel a)
  let negFlow : (Fin 4 × Fin 4) → ℝ := fun a ↦ negMassFlow (arcMassFlow diam rho vel a)
  have hsplit : ∀ a ∈ simpleLoopNetwork.arcs,
      IsMPCCFlowSplit (arcMassFlow diam rho vel a) (posFlow a) (negFlow a) :=
    fun a _ ↦ isMPCCFlowSplit_posMassFlow_negMassFlow _
  have hmpcc := (simpleLoopNetwork.hasMPCCMixing_iff_hasTemperatureMixing tNode tStart tEnd
    hrho hdiam hsplit).mpr hmix
  obtain ⟨htherm, hprop⟩ := (simpleLoopNetwork.nlp_mixing_iff_hasTemperatureMixing diam vel
    tNode tStart tEnd hrho hdiam hbal hin).mpr hmix
  have htherm_cp := (simpleLoopNetwork.hasThermalBalanceWithCp_iff_hasThermalBalance hcp _
    tStart tEnd).mpr htherm
  obtain ⟨tempDiff, hnoabs⟩ :=
    (simpleLoopNetwork.exists_hasNoAbsTempPropagation_iff_hasTempPropagation
      vel tNode tStart tEnd).mpr hprop
  exact ⟨diam, rho, cp, vel, posFlow, negFlow, tNode, tStart, tEnd, tempDiff,
    hdiam, hrho, hcp, hin, hbal, hsplit, hmpcc, htherm_cp, htherm, hprop, hnoabs, hmix⟩

end Papers.arxiv_1910_06453
