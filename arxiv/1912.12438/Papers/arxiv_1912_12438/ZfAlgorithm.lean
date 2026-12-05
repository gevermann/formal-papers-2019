module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Pilot and Payload Power Allocation for
   Massive-MIMO-enabled URLLC IIoT Networks", arXiv:1912.12438 (v1),
   https://arxiv.org/abs/1912.12438. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.RateCalculus
public import Papers.arxiv_1912_12438.ProblemEquivalence
public import Papers.arxiv_1912_12438.ZfApproximation
public import PaperLib.Optimization.GeometricProgramming.Basic
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences

/-!
# Zero-Forcing GP Subproblem and Algorithm 2 Convergence

Formalization of the geometric-programming subproblem `(47)` and Algorithm 2 feasibility
invariance `(48)`–`(51)` and iterate convergence (`Massive_MIMO_URLLC.tex:607-671`, Section 4) for
`arXiv:1912.12438v1`, using standard Lean axioms:

1. **Surrogate objective and GP `(47)`**: `zfSurrogateObj`, `zfSurrogateFullObj`,
   `ZfSubproblemIneqTermIdx`, `zfSubproblemGP`, feasibility/optimality characterizations, log-space
   convexity, and the implication from GP `(47)` to literal `(47c)`
   (`reqSinrThreshold ≤ zfEffSinr`).
2. **Algorithm 2 invariance `(48)`–`(51)` and convergence**: `ZfAlgIterates`, self-feasibility
   anchor lemma, step-to-step feasibility invariance, `Optimization.IsMajorizerOn` connection,
   monotone ascent, objective convergence (`zfAlgIterates_obj_tendsto`), feasible-set compactness
   (`isCompact_zfProblem20FeasibleSet`), and iterate cluster-point convergence
   (`zfAlgIterates_clusterPt_feasible`, `zfAlgIterates_exists_subseq_tendsto`).
3. **Non-vacuity witness**: `witness_zfSubproblemGP_and_step_fin_two` on `K = 2, M = 20, L = 100`.

## Main declarations

- `Papers.arxiv_1912_12438.zfSurrogateObj`, `Papers.arxiv_1912_12438.zfSurrogateFullObj`,
  `Papers.arxiv_1912_12438.zfSubproblemGP`,
  `Papers.arxiv_1912_12438.zfSubproblemGP_isFeasible_iff`,
  `Papers.arxiv_1912_12438.zfSubproblemGP_implies_problem20Feasible`,
  `Papers.arxiv_1912_12438.zfSubproblemGP_implies_reqSinrThreshold_le_zfEffSinr`,
  `Papers.arxiv_1912_12438.zfSubproblemGP_isPrimalOpt_iff`
- `Papers.arxiv_1912_12438.ZfAlgIterates`,
  `Papers.arxiv_1912_12438.zfSubproblemGP_isFeasible_self_of_isFeasible`,
  `Papers.arxiv_1912_12438.zfAlgIterates_obj_mono`,
  `Papers.arxiv_1912_12438.zfAlgIterates_obj_tendsto`,
  `Papers.arxiv_1912_12438.zfProblem20FeasibleSet`,
  `Papers.arxiv_1912_12438.isCompact_zfProblem20FeasibleSet`,
  `Papers.arxiv_1912_12438.zfAlgIterates_clusterPt_feasible`,
  `Papers.arxiv_1912_12438.zfAlgIterates_exists_subseq_tendsto`,
  `Papers.arxiv_1912_12438.witness_zfSubproblemGP_and_step_fin_two`

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Section 4.1 (`:607-634`): GP subproblem `(47)` and Algorithm 2.
- Section 4.2 (`:637-671`): eqs. `(48)`–`(51)` and Algorithm 2 iterate convergence analysis.

## Formalization notes

At `Massive_MIMO_URLLC.tex:614` (`arXiv:1912.12438v1`), constraint `(47c)` prints
$\hat{\gamma}_k \ge \theta_k$ while standard GP form `(47)` and line `:641` (matching `(36c)` in
the MRC GP) use the monomial constraint $\chi_k \ge \theta_k$. `zfSubproblemGP` formalizes `(47)`
with $\chi_k \ge \theta_k$, which together with `(46)` and Theorem 3 implies both
`Problem20Feasible` and the printed bound $\theta_k \le \hat{\gamma}_k^{\mathrm{ZF}}$
(`zfSubproblemGP_implies_reqSinrThreshold_le_zfEffSinr`).
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Filter Finset PaperLib Real Set
open scoped BigOperators Topology

private lemma prod_rpow_ite_eq {K : ℕ} (f : Fin K → ℝ) (k : Fin K) (c : ℝ) :
    ∏ j : Fin K, (f j) ^ (if j = k then c else 0) = (f k) ^ c := by
  rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp

/-! ### 1. Surrogate Objective and Standard-Form GP `(47)` -/

/-- Log-space surrogate objective $\sum_k \hat{w}_k(\tilde{\chi}_k) \ln \chi_k$ of GP `(47)`. -/
def zfSurrogateObj (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, gpWeightCoeff K L (w k) (ε k) (χTilde k) * Real.log (χ k)

/-- Definitional unfolding of `zfSurrogateObj`. -/
theorem zfSurrogateObj_def (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) :
    zfSurrogateObj K L w ε χTilde χ =
      ∑ k : Fin K, gpWeightCoeff K L (w k) (ε k) (χTilde k) * Real.log (χ k) := by rfl

/-- Full lower-bound surrogate objective of `(47)` including anchor constant terms. -/
def zfSurrogateFullObj (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, scaledWeight K L (w k) * (logOneAddApprox (χTilde k) (χ k) -
    penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (χTilde k) (χ k))

/-- Definitional unfolding of `zfSurrogateFullObj`. -/
theorem zfSurrogateFullObj_def (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) :
    zfSurrogateFullObj K L w ε χTilde χ =
      ∑ k : Fin K, scaledWeight K L (w k) * (logOneAddApprox (χTilde k) (χ k) -
        penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (χTilde k) (χ k)) := by rfl

/-- Exact diagonal identity
`zfSurrogateFullObj K L w ε χTilde χTilde = weightedSumAuxObj K L w ε χTilde`. -/
theorem zfSurrogateFullObj_self (K L : ℕ) (w ε χTilde : Fin K → ℝ) :
    zfSurrogateFullObj K L w ε χTilde χTilde = weightedSumAuxObj K L w ε χTilde := by
  rw [zfSurrogateFullObj_def, weightedSumAuxObj_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [logOneAddApprox_self, sqrtDispersionLogApprox_self]

/-- Splitting `zfSurrogateFullObj` into `zfSurrogateObj` plus an anchor-only constant. -/
theorem zfSurrogateFullObj_eq_add_const (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) :
    zfSurrogateFullObj K L w ε χTilde χ = zfSurrogateObj K L w ε χTilde χ +
      ∑ k : Fin K, scaledWeight K L (w k) * (logOneAddApproxConst (χTilde k) -
        penaltyCoeff K L (ε k) * sqrtDispersionApproxConst (χTilde k)) := by
  rw [zfSurrogateFullObj_def, zfSurrogateObj_def,
    surrogate_eq_gpWeightCoeff_sum K L w ε χTilde χ, Finset.sum_add_distrib]

/-- Inequality-constraint term index type family for `zfSubproblemGP`. -/
@[expose] def ZfSubproblemIneqTermIdx (K : ℕ) : Fin K ⊕ (Fin K ⊕ Fin K) → Type
  | .inl _ => ZfSinrIneqTermIdx K
  | .inr (.inl _) => Fin 1
  | .inr (.inr _) => Fin 2

/-- `Fintype` instance on `ZfSubproblemIneqTermIdx K j`. -/
instance instFintypeZfSubproblemIneqTermIdx (K : ℕ) (j : Fin K ⊕ (Fin K ⊕ Fin K)) :
    Fintype (ZfSubproblemIneqTermIdx K j) :=
  match j with
  | .inl _ => inferInstanceAs (Fintype (ZfSinrIneqTermIdx K))
  | .inr (.inl _) => inferInstanceAs (Fintype (Fin 1))
  | .inr (.inr _) => inferInstanceAs (Fintype (Fin 2))

/-- `Nonempty` instance on `ZfSubproblemIneqTermIdx K j`. -/
instance instNonemptyZfSubproblemIneqTermIdx (K : ℕ) (j : Fin K ⊕ (Fin K ⊕ Fin K)) :
    Nonempty (ZfSubproblemIneqTermIdx K j) :=
  match j with
  | .inl _ => ⟨(Sum.inr (0, ∅) : ZfSinrIneqTermIdx K)⟩
  | .inr (.inl _) => ⟨(0 : Fin 1)⟩
  | .inr (.inr _) => ⟨(0 : Fin 2)⟩

/-- Standard-form geometric program `(47)` (`:609-618`) anchored at `(χTilde, pPTilde)`. -/
def zfSubproblemGP (K L M : ℕ) (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    (α w ε Rreq E : Fin K → ℝ) (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χTilde pPTilde : Fin K → ℝ) (hpPTilde : ∀ k, 0 < pPTilde k) :
    Optimization.GeometricProgram (ZfVarIdx K) (Fin 1) Empty (Fin K ⊕ (Fin K ⊕ Fin K))
      (ZfSubproblemIneqTermIdx K) where
  obj :=
    ⟨fun _ ↦
      { coeff := 1
        coeff_pos := zero_lt_one
        exp := fun v ↦ match v with
          | .inl k => -(gpWeightCoeff K L (w k) (ε k) (χTilde k))
          | .inr _ => 0 }⟩
  eqCon := Empty.elim
  ineqCon j := match j with
    | .inl k => zfSinrIneqPosy K M hK hKM α hα pPTilde hpPTilde k
    | .inr (.inl k) =>
      ⟨fun _ ↦
        { coeff := reqSinrThreshold K L (ε k) (Rreq k)
          coeff_pos := reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le
          exp := fun v ↦ match v with
            | .inl m => if m = k then -1 else 0
            | .inr _ => 0 }⟩
    | .inr (.inr k) =>
      ⟨fun (b : Fin 2) ↦ match b with
        | 0 =>
          { coeff := (K : ℝ) / E k
            coeff_pos := div_pos (Nat.cast_pos.mpr hK) (hE k)
            exp := fun v ↦ match v with
              | .inr (.inl m) => if m = k then 1 else 0
              | _ => 0 }
        | 1 =>
          { coeff := ((L : ℝ) - (K : ℝ)) / E k
            coeff_pos := div_pos (sub_pos.mpr (Nat.cast_lt.mpr hKL)) (hE k)
            exp := fun v ↦ match v with
              | .inr (.inr m) => if m = k then 1 else 0
              | _ => 0 }⟩

/-- Evaluation of the GP `(47a)` objective in terms of `zfSurrogateObj`. -/
theorem zfSubproblemGP_obj_eval {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    {χTilde pPTilde χ pP pD : Fin K → ℝ} (hpPTilde : ∀ k, 0 < pPTilde k)
    (hχ : ∀ k, 0 < χ k) :
    (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).obj.eval (zfPack χ pP pD) =
      Real.exp (-zfSurrogateObj K L w ε χTilde χ) := by
  rw [Optimization.Posynomial.eval_def, Finset.univ_unique, Finset.sum_singleton,
    Optimization.Monomial.eval_def, zfSubproblemGP]
  simp only [Fintype.prod_sum_type, zfPack_inl, Real.rpow_zero, Finset.prod_const_one,
    mul_one, one_mul]
  rw [zfSurrogateObj_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_def_of_pos (hχ k), mul_comm, neg_mul]

/-- Characterization of primal feasibility for `zfSubproblemGP` (`eq. (47)`). -/
theorem zfSubproblemGP_isFeasible_iff {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    {χTilde pPTilde χ pP pD : Fin K → ℝ} (hpPTilde : ∀ k, 0 < pPTilde k) :
    (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).IsFeasible (zfPack χ pP pD) ↔
      (∀ k, 0 < χ k) ∧ (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) ∧
        EnergyBudgetFeasible K L E pP pD ∧
        (∀ k, zfCondSinrBound K M α pP pD χ pPTilde k) ∧
        (∀ k, reqSinrThreshold K L (ε k) (Rreq k) ≤ χ k) := by
  set G := zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
    χTilde pPTilde hpPTilde
  have hsinr_eval : ∀ k, (∀ j, 0 < χ j) → (∀ j, 0 < pP j) → (∀ j, 0 < pD j) →
      ((G.ineqCon (.inl k)).eval (zfPack χ pP pD) ≤ 1 ↔
        zfCondSinrBound K M α pP pD χ pPTilde k) := fun k hχ hpP hpD ↦ by
    change (zfSinrIneqPosy K M hK hKM α hα pPTilde hpPTilde k).eval (zfPack χ pP pD) ≤ 1 ↔ _
    exact zfSinrIneqPosy_eval_le_one_iff hK hKM hα hpPTilde hχ hpP hpD k
  have hth_eval : ∀ k, (0 < χ k) →
      ((G.ineqCon (.inr (.inl k))).eval (zfPack χ pP pD) ≤ 1 ↔
        reqSinrThreshold K L (ε k) (Rreq k) ≤ χ k) := fun k hχk ↦ by
    rw [Optimization.Posynomial.eval_def]
    change ∑ _ : Fin 1, Optimization.Monomial.eval
        { coeff := reqSinrThreshold K L (ε k) (Rreq k)
          coeff_pos := reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le
          exp := fun v ↦ match v with | .inl m => if m = k then -1 else 0 | .inr _ => 0 }
        (zfPack χ pP pD) ≤ 1 ↔ _
    rw [Finset.univ_unique, Finset.sum_singleton, Optimization.Monomial.eval_def]
    simp only [Fintype.prod_sum_type, zfPack_inl, prod_rpow_ite_eq, Real.rpow_zero,
      Finset.prod_const_one, mul_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hχk]
  have henr_eval : ∀ k,
      ((G.ineqCon (.inr (.inr k))).eval (zfPack χ pP pD) ≤ 1 ↔
        (K : ℝ) * pP k + ((L : ℝ) - (K : ℝ)) * pD k ≤ E k) := fun k ↦ by
    rw [Optimization.Posynomial.eval_def]
    change ∑ b : Fin 2, ((G.ineqCon (.inr (.inr k))).terms b).eval (zfPack χ pP pD) ≤ 1 ↔ _
    rw [Fin.sum_univ_two]
    dsimp only [G, zfSubproblemGP]
    rw [Optimization.Monomial.eval_def, Optimization.Monomial.eval_def]
    simp only [Fintype.prod_sum_type, zfPack_inr_inl, zfPack_inr_inr, prod_rpow_ite_eq,
      Real.rpow_one, Real.rpow_zero, Finset.prod_const_one, mul_one, one_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_one (hE k)]
  rw [Optimization.GeometricProgram.isFeasible_iff, zfPack_mem_positiveOrthant_iff]
  constructor
  · rintro ⟨⟨hχ, hpP, hpD⟩, _, hineq⟩
    refine ⟨hχ, hpP, hpD, (energyBudgetFeasible_iff K L E pP pD).mpr
        ⟨fun k ↦ (hpP k).le, fun k ↦ (hpD k).le, fun k ↦ (henr_eval k).mp (hineq (.inr (.inr k)))⟩,
      fun k ↦ (hsinr_eval k hχ hpP hpD).mp (hineq (.inl k)),
      fun k ↦ (hth_eval k (hχ k)).mp (hineq (.inr (.inl k)))⟩
  · rintro ⟨hχ, hpP, hpD, hbud, hcond, hth⟩
    refine ⟨⟨hχ, hpP, hpD⟩, fun e ↦ Empty.elim e, fun j ↦ ?_⟩
    rcases j with k | (k | k)
    · exact (hsinr_eval k hχ hpP hpD).mpr (hcond k)
    · exact (hth_eval k (hχ k)).mpr (hth k)
    · exact (henr_eval k).mpr (((energyBudgetFeasible_iff K L E pP pD).mp hbud).2.2 k)

/-- Every feasible point of GP `(47)` is `Problem20Feasible` and satisfies the printed constraint
`(47c)` (`reqSinrThreshold K L (ε k) (Rreq k) ≤ zfEffSinr K M α pP pD k`). -/
theorem zfSubproblemGP_implies_problem20Feasible {K L M : ℕ} (hK : 0 < K) (hKL : K < L)
    (hKM : K < M) {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    {χTilde pPTilde χ pP pD : Fin K → ℝ} (hpPTilde : ∀ k, 0 < pPTilde k)
    (hfeas : (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).IsFeasible (zfPack χ pP pD)) :
    Problem20Feasible K L (zfEffSinr K M α) ε Rreq E χ pP pD ∧
      ∀ k, reqSinrThreshold K L (ε k) (Rreq k) ≤ zfEffSinr K M α pP pD k := by
  obtain ⟨_, hpP, hpD, hbud, hcond, hth⟩ :=
    (zfSubproblemGP_isFeasible_iff hK hKL hKM hα hE hε0 hεHalf hR hpPTilde).mp hfeas
  have hsinr : ∀ k, χ k ≤ zfEffSinr K M α pP pD k := fun k ↦
    zfEffSinr_ge_of_zfCondSinrBound hK hKM hα hpPTilde hpP hpD (hcond k)
  exact ⟨(problem20Feasible_iff K L (zfEffSinr K M α) ε Rreq E χ pP pD).mpr ⟨hbud, hsinr, hth⟩,
    fun k ↦ (hth k).trans (hsinr k)⟩

/-- Literal `(47c)` implication (`Massive_MIMO_URLLC.tex:614`): feasibility for GP `(47)` implies
`reqSinrThreshold K L (ε k) (Rreq k) ≤ zfEffSinr K M α pP pD k`. -/
theorem zfSubproblemGP_implies_reqSinrThreshold_le_zfEffSinr {K L M : ℕ} (hK : 0 < K)
    (hKL : K < L) (hKM : K < M) {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) {χTilde pPTilde χ pP pD : Fin K → ℝ} (hpPTilde : ∀ k, 0 < pPTilde k)
    (hfeas : (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).IsFeasible (zfPack χ pP pD)) (k : Fin K) :
    reqSinrThreshold K L (ε k) (Rreq k) ≤ zfEffSinr K M α pP pD k :=
  (zfSubproblemGP_implies_problem20Feasible hK hKL hKM hα hE hε0 hεHalf hR hpPTilde hfeas).2 k

/-- Characterization of primal global optimality for `zfSubproblemGP` via `zfSurrogateObj`. -/
theorem zfSubproblemGP_isPrimalOpt_iff {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    {χTilde pPTilde χ pP pD : Fin K → ℝ} (hpPTilde : ∀ k, 0 < pPTilde k) :
    (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).IsPrimalOpt (zfPack χ pP pD) ↔
      (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
          χTilde pPTilde hpPTilde).IsFeasible (zfPack χ pP pD) ∧
        ∀ χ' pP' pD',
          (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
            χTilde pPTilde hpPTilde).IsFeasible (zfPack χ' pP' pD') →
            zfSurrogateObj K L w ε χTilde χ' ≤ zfSurrogateObj K L w ε χTilde χ := by
  rw [Optimization.GeometricProgram.isPrimalOpt_iff]
  refine and_congr_right fun hfeas ↦ ?_
  have hχ : ∀ k, 0 < χ k :=
    ((zfSubproblemGP_isFeasible_iff hK hKL hKM hα hE hε0 hεHalf hR hpPTilde).mp hfeas).1
  constructor
  · intro hopt χ' pP' pD' hfeas'
    have hχ' : ∀ k, 0 < χ' k :=
      ((zfSubproblemGP_isFeasible_iff hK hKL hKM hα hE hε0 hεHalf hR hpPTilde).mp hfeas').1
    have hle := hopt (zfPack χ' pP' pD') hfeas'
    rw [zfSubproblemGP_obj_eval hK hKL hKM hα hE hε0 hεHalf hR hpPTilde hχ,
      zfSubproblemGP_obj_eval hK hKL hKM hα hE hε0 hεHalf hR hpPTilde hχ',
      Real.exp_le_exp, neg_le_neg_iff] at hle
    exact hle
  · intro hopt z' hz'
    rw [← zfPack_unpack z'] at hz' ⊢
    have hχ' : ∀ k, 0 < z' (.inl k) :=
      ((zfSubproblemGP_isFeasible_iff hK hKL hKM hα hE hε0 hεHalf hR hpPTilde).mp hz').1
    rw [zfSubproblemGP_obj_eval hK hKL hKM hα hE hε0 hεHalf hR hpPTilde hχ,
      zfSubproblemGP_obj_eval hK hKL hKM hα hE hε0 hεHalf hR hpPTilde hχ',
      Real.exp_le_exp, neg_le_neg_iff]
    exact hopt _ _ _ hz'

/-- Convexity of the log-transformed objective of `zfSubproblemGP`. -/
theorem convexOn_log_zfSubproblemGP_obj {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χTilde pPTilde : Fin K → ℝ) (hpPTilde : ∀ k, 0 < pPTilde k) :
    ConvexOn ℝ Set.univ (fun y : ZfVarIdx K → ℝ ↦
      Real.log ((zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).obj.eval (Optimization.coordExp y))) :=
  Optimization.Posynomial.convexOn_univ_log_eval_coordExp _

/-- Convexity of the log-transformed feasible set of `zfSubproblemGP`. -/
theorem convex_zfSubproblemGP_logFeasibleSet {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χTilde pPTilde : Fin K → ℝ) (hpPTilde : ∀ k, 0 < pPTilde k) :
    Convex ℝ (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
      χTilde pPTilde hpPTilde).logFeasibleSet :=
  Optimization.GeometricProgram.convex_logFeasibleSet _

/-- Primal/log-space optimality equivalence for `zfSubproblemGP`. -/
theorem zfSubproblemGP_isPrimalOpt_coordExp_iff {K L M : ℕ} (hK : 0 < K) (hKL : K < L)
    (hKM : K < M) {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χTilde pPTilde : Fin K → ℝ) (hpPTilde : ∀ k, 0 < pPTilde k) (y : ZfVarIdx K → ℝ) :
    (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).IsPrimalOpt (Optimization.coordExp y) ↔
      (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).IsLogOpt y :=
  Optimization.GeometricProgram.isPrimalOpt_coordExp_iff _ y

/-! ### 2. Algorithm 2 Feasibility Invariance `(48)`–`(51)` and Convergence -/

/-- **Self-feasibility anchor lemma**: any `Problem20Feasible` ZF allocation `(χ, pP, pD)` is
feasible for `zfSubproblemGP` anchored at `(χ, pP)`. -/
theorem zfSubproblemGP_isFeasible_self_of_problem20Feasible {K L M : ℕ} (hK : 0 < K)
    (hKL : K < L) (hKM : K < M) {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) {χ pP pD : Fin K → ℝ}
    (hfeas : Problem20Feasible K L (zfEffSinr K M α) ε Rreq E χ pP pD) :
    ∃ hpP : ∀ k, 0 < pP k,
      (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χ pP hpP).IsFeasible (zfPack χ pP pD) := by
  obtain ⟨hχ, hpP, hpD⟩ := problem20Feasible_zf_pos hKL hε0 hεHalf hR hfeas
  obtain ⟨hbud, hsinr, hth⟩ :=
    (problem20Feasible_iff K L (zfEffSinr K M α) ε Rreq E χ pP pD).mp hfeas
  refine ⟨hpP, (zfSubproblemGP_isFeasible_iff hK hKL hKM hα hE hε0 hεHalf hR hpP).mpr ?_⟩
  exact ⟨hχ, hpP, hpD, hbud, fun k ↦
    (zfCondSinrBound_self_iff hK hα hpP (fun i ↦ (hpD i).le) k).mpr (hsinr k), hth⟩

/-- **Feasibility invariance (`eqs. (48)–(51)`, `:641-670`)**: if `(χ, pP, pD)` is feasible for
`zfSubproblemGP` anchored at `(χTilde, pPTilde)`, then it satisfies `Problem20Feasible` and is also
feasible for `zfSubproblemGP` anchored at `(χ, pP)`. -/
theorem zfSubproblemGP_isFeasible_self_of_isFeasible {K L M : ℕ} (hK : 0 < K) (hKL : K < L)
    (hKM : K < M) {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    {χTilde pPTilde χ pP pD : Fin K → ℝ} (hpPTilde : ∀ k, 0 < pPTilde k)
    (hfeas : (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        χTilde pPTilde hpPTilde).IsFeasible (zfPack χ pP pD)) :
    Problem20Feasible K L (zfEffSinr K M α) ε Rreq E χ pP pD ∧
      ∃ hpP : ∀ k, 0 < pP k,
        (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
          χ pP hpP).IsFeasible (zfPack χ pP pD) := by
  obtain ⟨h20, _⟩ := zfSubproblemGP_implies_problem20Feasible hK hKL hKM hα hE hε0 hεHalf hR
    hpPTilde hfeas
  exact ⟨h20, zfSubproblemGP_isFeasible_self_of_problem20Feasible hK hKL hKM hα hE hε0 hεHalf hR
    h20⟩

/-- Predicate characterizing an iterate sequence `(χ, pP, pD)` generated by **Algorithm 2**
(`:624-634`): initial feasibility for Problem `(26)` and successive
global optimality for GP subproblem `(47)` anchored at `(χ n, pP n)`. -/
def ZfAlgIterates (K L M : ℕ) (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    (α w ε Rreq E : Fin K → ℝ) (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χ pP pD : ℕ → Fin K → ℝ) : Prop :=
  Problem20Feasible K L (zfEffSinr K M α) ε Rreq E (χ 0) (pP 0) (pD 0) ∧
    ∀ n : ℕ, ∃ hpPn : ∀ k, 0 < pP n k,
      (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
        (χ n) (pP n) hpPn).IsPrimalOpt (zfPack (χ (n + 1)) (pP (n + 1)) (pD (n + 1)))

/-- Definitional unfolding of `ZfAlgIterates`. -/
theorem zfAlgIterates_def (K L M : ℕ) (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    (α w ε Rreq E : Fin K → ℝ) (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χ pP pD : ℕ → Fin K → ℝ) :
    ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD =
      (Problem20Feasible K L (zfEffSinr K M α) ε Rreq E (χ 0) (pP 0) (pD 0) ∧
        ∀ n : ℕ, ∃ hpPn : ∀ k, 0 < pP n k,
          (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
            (χ n) (pP n) hpPn).IsPrimalOpt (zfPack (χ (n + 1)) (pP (n + 1)) (pD (n + 1)))) := by
  rfl

/-- Equational characterization of `ZfAlgIterates`. -/
@[simp] theorem zfAlgIterates_iff (K L M : ℕ) (hK : 0 < K) (hKL : K < L) (hKM : K < M)
    (α w ε Rreq E : Fin K → ℝ) (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χ pP pD : ℕ → Fin K → ℝ) :
    ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD ↔
      Problem20Feasible K L (zfEffSinr K M α) ε Rreq E (χ 0) (pP 0) (pD 0) ∧
        ∀ n : ℕ, ∃ hpPn : ∀ k, 0 < pP n k,
          (zfSubproblemGP K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
            (χ n) (pP n) hpPn).IsPrimalOpt (zfPack (χ (n + 1)) (pP (n + 1)) (pD (n + 1))) :=
  Iff.rfl

/-- Every iterate of Algorithm 2 is `Problem20Feasible`. -/
theorem zfAlgIterates_problem20Feasible {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hKM : K < M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    (n : ℕ) :
    Problem20Feasible K L (zfEffSinr K M α) ε Rreq E (χ n) (pP n) (pD n) := by
  rw [zfAlgIterates_iff] at halg
  cases n with
  | zero => exact halg.1
  | succ m =>
    obtain ⟨hpPm, hopt⟩ := halg.2 m
    exact (zfSubproblemGP_implies_problem20Feasible hK hKL hKM hα hE hε0 hεHalf hR hpPm hopt.1).1

/-- Every iterate `(pP n, pD n)` of Algorithm 2 is `Problem17Feasible`. -/
theorem zfAlgIterates_problem17Feasible {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hKM : K < M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    (n : ℕ) :
    Problem17Feasible K L (zfEffSinr K M α) ε Rreq E (pP n) (pD n) :=
  problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR
    (zfAlgIterates_problem20Feasible halg n)

/-- Majorization–minimization link (`Optimization.IsMajorizerOn`): negated `zfSurrogateFullObj`
majorizes negated `weightedSumAuxObj` on the Lemma 3 feasible region. -/
theorem zfSurrogateFullObj_isMajorizerOn {K L : ℕ} (hKL : K < L) {w ε : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (S : Set (Fin K → ℝ)) (hS : ∀ χ ∈ S, ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ k) :
    Optimization.IsMajorizerOn (fun χ ↦ -weightedSumAuxObj K L w ε χ)
      (fun χ χTilde ↦ -zfSurrogateFullObj K L w ε χTilde χ) S := by
  rw [Optimization.isMajorizerOn_iff]
  intro χTilde hxt
  refine ⟨by rw [zfSurrogateFullObj_self], fun χ hx ↦ neg_le_neg ?_⟩
  rw [zfSurrogateFullObj_def]
  exact weightedSumAuxObj_ge_surrogate hKL hw hε0 hεHalf (hS χTilde hxt) (hS χ hx)

private theorem zfAlgIterates_surrogate_step {K L M : ℕ} {hK : 0 < K} {hKL : K < L}
    {hKM : K < M} {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    (n : ℕ) :
    zfSurrogateFullObj K L w ε (χ n) (χ n) ≤ zfSurrogateFullObj K L w ε (χ n) (χ (n + 1)) := by
  obtain ⟨hpPn, hopt⟩ := ((zfAlgIterates_iff K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR
    χ pP pD).mp halg).2 n
  have h20n := zfAlgIterates_problem20Feasible halg n
  obtain ⟨_, hfeas_self⟩ :=
    zfSubproblemGP_isFeasible_self_of_problem20Feasible (w := w) hK hKL hKM hα hE hε0 hεHalf hR
      h20n
  have hopt_iff := zfSubproblemGP_isPrimalOpt_iff (w := w) (χTilde := χ n)
    (χ := χ (n + 1)) (pP := pP (n + 1)) (pD := pD (n + 1))
    hK hKL hKM hα hE hε0 hεHalf hR hpPn
  have hle_obj := (hopt_iff.mp hopt).2 (χ n) (pP n) (pD n) hfeas_self
  rw [zfSurrogateFullObj_eq_add_const, zfSurrogateFullObj_eq_add_const]
  linarith

/-- **Monotone ascent of Algorithm 2 (`:670`)**: under the Lemma 3 threshold assumption
`(√17 - 3)/4 ≤ reqSinrThreshold K L (ε k) (Rreq k)`, `weightedSumAuxObj` is nondecreasing along
`ZfAlgIterates`. -/
theorem zfAlgIterates_obj_mono {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hKM : K < M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    Monotone (fun n ↦ weightedSumAuxObj K L w ε (χ n)) := by
  let S : Set (Fin K → ℝ) := {χ' | ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ' k}
  have hmaj := zfSurrogateFullObj_isMajorizerOn hKL hw hε0 hεHalf S fun _ hx ↦ hx
  have hmem : ∀ n, χ n ∈ S := fun n k ↦
    (hThresh k).trans
      ((((problem20Feasible_iff K L (zfEffSinr K M α) ε Rreq E (χ n) (pP n) (pD n)).mp
        (zfAlgIterates_problem20Feasible halg n)).2.2) k)
  have hanti : Antitone (fun n ↦ -weightedSumAuxObj K L w ε (χ n)) :=
    hmaj.antitone_of_step hmem fun n ↦ neg_le_neg (zfAlgIterates_surrogate_step halg n)
  exact monotone_nat_of_le_succ fun n ↦ neg_le_neg_iff.mp (hanti (Nat.le_succ n))

/-- **Convergence of Algorithm 2 (`:670`)**: `weightedSumAuxObj K L w ε (χ n)` converges to a
finite limit `Lstar` bounded above by the energy-budget ceiling. -/
theorem zfAlgIterates_obj_tendsto {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hKM : K < M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    ∃ Lstar : ℝ,
      Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop (𝓝 Lstar) ∧
        (∀ n, weightedSumAuxObj K L w ε (χ n) ≤ Lstar) ∧
        Lstar ≤ ∑ k : Fin K, scaledWeight K L (w k) *
          Real.log (1 + ((M : ℝ) - (K : ℝ)) * α k * (E k / ((L : ℝ) - (K : ℝ)))) := by
  let S : Set (Fin K → ℝ) := {χ' | (∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ' k) ∧
    ∃ pP' pD', Problem20Feasible K L (zfEffSinr K M α) ε Rreq E χ' pP' pD'}
  let U : ℝ := ∑ k : Fin K, scaledWeight K L (w k) *
    Real.log (1 + ((M : ℝ) - (K : ℝ)) * α k * (E k / ((L : ℝ) - (K : ℝ))))
  have hmaj := zfSurrogateFullObj_isMajorizerOn hKL hw hε0 hεHalf S fun _ hx ↦ hx.1
  have hmem : ∀ n, χ n ∈ S := fun n ↦
    ⟨fun k ↦ (hThresh k).trans
        ((((problem20Feasible_iff K L (zfEffSinr K M α) ε Rreq E (χ n) (pP n) (pD n)).mp
          (zfAlgIterates_problem20Feasible halg n)).2.2) k),
      pP n, pD n, zfAlgIterates_problem20Feasible halg n⟩
  have hbd : ∀ χ' ∈ S, -U ≤ -weightedSumAuxObj K L w ε χ' := by
    rintro χ' ⟨_, pP', pD', h20'⟩
    have h20u := (problem20Feasible_iff K L (zfEffSinr K M α) ε Rreq E χ' pP' pD').mp h20'
    refine neg_le_neg (weightedSumAuxObj_le_of_energyBudgetFeasible_zf hKL hKM.le hα
      (fun k ↦ (hw k).le) hε0 hεHalf h20u.1 ?_ h20u.2.1)
    exact fun k ↦ (problem20Feasible_chi_pos hKL hε0 hεHalf hR h20' k).le
  obtain ⟨hle, htend⟩ := hmaj.tendsto_atTop_ciInf_of_step hmem
    (fun n ↦ neg_le_neg (zfAlgIterates_surrogate_step halg n)) hbd
  refine ⟨-(⨅ n, -weightedSumAuxObj K L w ε (χ n)), ?_, fun n ↦ ?_, by linarith⟩
  · simpa using htend.neg
  · have hbdd : BddBelow (Set.range fun m ↦ -weightedSumAuxObj K L w ε (χ m)) :=
      ⟨-U, by rintro _ ⟨m, rfl⟩; exact hbd (χ m) (hmem m)⟩
    exact le_neg.mp (ciInf_le hbdd n)

/-- Feasible set of Problem `(26)` for ZF on triples `(χ, pP, pD)`. -/
def zfProblem20FeasibleSet (K L M : ℕ) (α ε Rreq E : Fin K → ℝ) :
    Set ((Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)) :=
  {z | Problem20Feasible K L (zfEffSinr K M α) ε Rreq E z.1 z.2.1 z.2.2}

/-- Definitional unfolding of `zfProblem20FeasibleSet`. -/
theorem zfProblem20FeasibleSet_def (K L M : ℕ) (α ε Rreq E : Fin K → ℝ) :
    zfProblem20FeasibleSet K L M α ε Rreq E =
      {z | Problem20Feasible K L (zfEffSinr K M α) ε Rreq E z.1 z.2.1 z.2.2} := by rfl

/-- Membership characterization for `zfProblem20FeasibleSet`. -/
@[simp] theorem mem_zfProblem20FeasibleSet_iff (K L M : ℕ) (α ε Rreq E : Fin K → ℝ)
    (z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)) :
    z ∈ zfProblem20FeasibleSet K L M α ε Rreq E ↔
      Problem20Feasible K L (zfEffSinr K M α) ε Rreq E z.1 z.2.1 z.2.2 := by rfl

private lemma continuousOn_pilotEstVar_coord {K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (i : Fin K) :
    ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ pilotEstVar (α i) K (p.1 i))
      {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} := by
  have hp1 : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ p.1 i :=
    (continuous_apply i).comp continuous_fst
  have heq : (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ pilotEstVar (α i) K (p.1 i)) =
      fun p ↦ α i ^ 2 * (K : ℝ) * p.1 i / (α i * (K : ℝ) * p.1 i + 1) :=
    funext fun p ↦ pilotEstVar_def (α i) K (p.1 i)
  rw [heq]
  refine (continuousOn_const.mul hp1.continuousOn).div₀
    ((continuousOn_const.mul hp1.continuousOn).add continuousOn_const) fun p hp ↦ ?_
  have := hα i; have := hp.1 i; positivity

private lemma continuousOn_pilotErrVar_coord {K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (i : Fin K) :
    ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ pilotErrVar (α i) K (p.1 i))
      {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} := by
  have hp1 : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ p.1 i :=
    (continuous_apply i).comp continuous_fst
  have heq : (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ pilotErrVar (α i) K (p.1 i)) =
      fun p ↦ α i / (α i * (K : ℝ) * p.1 i + 1) :=
    funext fun p ↦ pilotErrVar_def (α i) K (p.1 i)
  rw [heq]
  refine continuousOn_const.div₀
    ((continuousOn_const.mul hp1.continuousOn).add continuousOn_const) fun p hp ↦ ?_
  have := hα i; have := hp.1 i; positivity

private lemma continuousOn_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_zfEffSinr {K M : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (k : Fin K) :
    ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ zfEffSinr K M α p.1 p.2 k)
      {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} := by
  have heq : (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ zfEffSinr K M α p.1 p.2 k) = fun p ↦
      ((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (p.1 k) * p.2 k /
        ((∑ i : Fin K, p.2 i * pilotErrVar (α i) K (p.1 i)) + 1) :=
    funext fun p ↦ zfEffSinr_def K M α p.1 p.2 k
  rw [heq]
  have hp2 : ∀ i, Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ p.2 i := fun i ↦
    (continuous_apply i).comp continuous_snd
  have hnum : ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
      ((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (p.1 k) * p.2 k)
      {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} :=
    (continuousOn_const.mul (continuousOn_pilotEstVar_coord hα k)).mul
      (hp2 k).continuousOn
  have hden : ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
      (∑ i : Fin K, p.2 i * pilotErrVar (α i) K (p.1 i)) + 1)
      {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} :=
    (continuousOn_finset_sum_real Finset.univ fun i _ ↦
      (hp2 i).continuousOn.mul (continuousOn_pilotErrVar_coord hα i)).add continuousOn_const
  exact hnum.div₀ hden fun p hp ↦ (lt_of_lt_of_le zero_lt_one
    (zfEffSinr_denom_ge_one hα hp.1 hp.2)).ne'

private lemma continuousAt_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_weightedSumAuxObj {K L : ℕ} {w ε χ : Fin K → ℝ}
    (hχ : ∀ k, 0 < χ k) : ContinuousAt (weightedSumAuxObj K L w ε) χ := by
  have heq : weightedSumAuxObj K L w ε = fun x ↦ ∑ k : Fin K, scaledWeight K L (w k) *
      (Real.log (1 + x k) - penaltyCoeff K L (ε k) * sqrtDispersion (x k)) :=
    funext fun x ↦ weightedSumAuxObj_def K L w ε x
  rw [heq]
  refine continuousAt_finset_sum_real Finset.univ fun k _ ↦ ContinuousAt.mul continuousAt_const ?_
  have hk : ContinuousAt (fun x : Fin K → ℝ ↦ x k) χ := continuousAt_apply k χ
  have hlog : ContinuousAt (fun x : Fin K → ℝ ↦ Real.log (1 + x k)) χ :=
    (continuousAt_const.add hk).log (by change 1 + χ k ≠ 0; linarith [hχ k])
  have hdisp : ContinuousAt (fun x : Fin K → ℝ ↦ sqrtDispersion (x k)) χ := by
    have heq2 : (fun x : Fin K → ℝ ↦ sqrtDispersion (x k)) =
        fun x ↦ Real.sqrt (1 - ((1 + x k) ^ 2)⁻¹) :=
      funext fun x ↦ by rw [sqrtDispersion_def, channelDispersion_def]
    rw [heq2]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub
      (((continuousAt_const.add hk).pow 2).inv₀
        (by change (1 + χ k) ^ 2 ≠ 0; have := hχ k; positivity)))
  exact hlog.sub (continuousAt_const.mul hdisp)

/-- Compactness of `zfProblem20FeasibleSet` (`Massive_MIMO_URLLC.tex:670`): the feasible region of
Problem `(26)` for ZF is a closed bounded subset of `(Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)`. -/
theorem isCompact_zfProblem20FeasibleSet {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hKM : K ≤ M)
    {α ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    IsCompact (zfProblem20FeasibleSet K L M α ε Rreq E) := by
  let Bχ : Set (Fin K → ℝ) := Set.pi Set.univ fun k ↦
    Set.Icc (reqSinrThreshold K L (ε k) (Rreq k))
      (((M : ℝ) - (K : ℝ)) * α k * (E k / ((L : ℝ) - (K : ℝ))))
  let BpP : Set (Fin K → ℝ) := Set.pi Set.univ fun k ↦ Set.Icc 0 (E k / (K : ℝ))
  let BpD : Set (Fin K → ℝ) :=
    Set.pi Set.univ fun k ↦ Set.Icc 0 (E k / ((L : ℝ) - (K : ℝ)))
  let B : Set ((Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)) := Bχ ×ˢ (BpP ×ˢ BpD)
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hSub : zfProblem20FeasibleSet K L M α ε Rreq E ⊆ B := by
    rintro ⟨χ, pP, pD⟩ hmem
    rw [mem_zfProblem20FeasibleSet_iff, problem20Feasible_iff] at hmem
    obtain ⟨hbud, hsinr, hth⟩ := hmem
    obtain ⟨hpP0, hpD0, _⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hbud
    refine ⟨fun k _ ↦ ⟨hth k, (hsinr k).trans (zfEffSinr_le_of_energyBudgetFeasible hKL hKM hα
      hbud k)⟩, fun k _ ↦ ⟨hpP0 k, pilotPower_le_of_energyBudgetFeasible hK hKL hbud k⟩,
      fun k _ ↦ ⟨hpD0 k, payloadPower_le_of_energyBudgetFeasible hKL hbud k⟩⟩
  have hBnonneg : ∀ z ∈ B, (∀ j, 0 ≤ z.2.1 j) ∧ (∀ j, 0 ≤ z.2.2 j) := fun z hz ↦
    ⟨fun j ↦ (hz.2.1 j trivial).1, fun j ↦ (hz.2.2 j trivial).1⟩
  have hSinrClosed : ∀ k : Fin K, IsClosed
      (B ∩ (fun z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ↦
        zfEffSinr K M α z.2.1 z.2.2 k - z.1 k) ⁻¹' Set.Ici 0) := fun k ↦ by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hB.isClosed isClosed_Ici
    have hcont1 := (continuousOn_zfEffSinr (M := M) hα k).comp continuous_snd.continuousOn
      hBnonneg
    have hcont2 : ContinuousOn
        (fun z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ↦ z.1 k) B :=
      ((continuous_apply k).comp continuous_fst).continuousOn
    exact hcont1.sub hcont2
  have hClosed : IsClosed (zfProblem20FeasibleSet K L M α ε Rreq E) := by
    let Ssinr := ⋂ k : Fin K, (B ∩ (fun z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ↦
      zfEffSinr K M α z.2.1 z.2.2 k - z.1 k) ⁻¹' Set.Ici 0)
    let Sth := ⋂ k : Fin K, (fun z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ↦
      z.1 k - reqSinrThreshold K L (ε k) (Rreq k)) ⁻¹' Set.Ici 0
    let SpP := ⋂ k : Fin K, (fun z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ↦
      z.2.1 k) ⁻¹' Set.Ici 0
    let SpD := ⋂ k : Fin K, (fun z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ↦
      z.2.2 k) ⁻¹' Set.Ici 0
    let Sbud := ⋂ k : Fin K, (fun z : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ↦
      (K : ℝ) * z.2.1 k + ((L : ℝ) - (K : ℝ)) * z.2.2 k) ⁻¹' Set.Iic (E k)
    have hEq : zfProblem20FeasibleSet K L M α ε Rreq E =
        Ssinr ∩ (Sth ∩ (SpP ∩ (SpD ∩ Sbud))) := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzB := hSub hz
        rw [mem_zfProblem20FeasibleSet_iff, problem20Feasible_iff,
          energyBudgetFeasible_iff] at hz
        obtain ⟨⟨hpP, hpD, hbud⟩, hsinr, hth⟩ := hz
        refine ⟨Set.mem_iInter.mpr fun k ↦ ⟨hzB, sub_nonneg.mpr (hsinr k)⟩,
          Set.mem_iInter.mpr fun k ↦ sub_nonneg.mpr (hth k),
          Set.mem_iInter.mpr hpP, Set.mem_iInter.mpr hpD, Set.mem_iInter.mpr hbud⟩
      · rcases hz with ⟨h1, h2, h3, h4, h5⟩
        rw [mem_zfProblem20FeasibleSet_iff, problem20Feasible_iff, energyBudgetFeasible_iff]
        exact ⟨⟨Set.mem_iInter.mp h3, Set.mem_iInter.mp h4, Set.mem_iInter.mp h5⟩,
          fun k ↦ sub_nonneg.mp (Set.mem_iInter.mp h1 k).2,
          fun k ↦ sub_nonneg.mp (Set.mem_iInter.mp h2 k)⟩
    rw [hEq]
    refine (isClosed_iInter hSinrClosed).inter ((isClosed_iInter fun k ↦ isClosed_Ici.preimage
      (((continuous_apply k).comp continuous_fst).sub continuous_const)).inter
      ((isClosed_iInter fun k ↦ isClosed_Ici.preimage
        ((continuous_apply k).comp (continuous_fst.comp continuous_snd))).inter
      ((isClosed_iInter fun k ↦ isClosed_Ici.preimage
        ((continuous_apply k).comp (continuous_snd.comp continuous_snd))).inter
      (isClosed_iInter fun k ↦ isClosed_Iic.preimage
        ((continuous_const.mul ((continuous_apply k).comp
          (continuous_fst.comp continuous_snd))).add (continuous_const.mul
          ((continuous_apply k).comp (continuous_snd.comp continuous_snd))))))))
  exact hB.of_isClosed_subset hClosed hSub

/-- **Cluster-point feasibility and objective limit of Algorithm 2 (`:670`)**: every cluster point
`zStar = (χ*, pP*, pD*)` of `ZfAlgIterates` is feasible for Problem `(26)` and Problem `(24)`, and
its objective value equals the limit of `weightedSumAuxObj K L w ε (χ n)`. -/
theorem zfAlgIterates_clusterPt_feasible {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hKM : K < M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    {zStar : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)}
    (hclust : MapClusterPt zStar atTop fun n ↦ (χ n, pP n, pD n)) :
    Problem20Feasible K L (zfEffSinr K M α) ε Rreq E zStar.1 zStar.2.1 zStar.2.2 ∧
      Problem17Feasible K L (zfEffSinr K M α) ε Rreq E zStar.2.1 zStar.2.2 ∧
      Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop
        (𝓝 (weightedSumAuxObj K L w ε zStar.1)) := by
  have hcomp : IsCompact (zfProblem20FeasibleSet K L M α ε Rreq E) :=
    isCompact_zfProblem20FeasibleSet hK hKL hKM.le hα
  have hzStar : zStar ∈ zfProblem20FeasibleSet K L M α ε Rreq E :=
    hcomp.isClosed.mem_of_mapClusterPt hclust
      (Eventually.of_forall fun n ↦ zfAlgIterates_problem20Feasible halg n)
  rw [mem_zfProblem20FeasibleSet_iff] at hzStar
  have h17 := problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR hzStar
  obtain ⟨Lstar, htend, _, _⟩ := zfAlgIterates_obj_tendsto hw hThresh halg
  have hχPos := problem20Feasible_chi_pos hKL hε0 hεHalf hR hzStar
  have hclustχ : MapClusterPt zStar.1 atTop χ :=
    hclust.continuousAt_comp continuous_fst.continuousAt
  have hclObj : MapClusterPt (weightedSumAuxObj K L w ε zStar.1) atTop
      (fun n ↦ weightedSumAuxObj K L w ε (χ n)) :=
    hclustχ.continuousAt_comp (continuousAt_weightedSumAuxObj hχPos)
  have hL_eq : weightedSumAuxObj K L w ε zStar.1 = Lstar :=
    eq_of_nhds_neBot (hclObj.clusterPt.mono htend)
  exact ⟨hzStar, h17, hL_eq.symm ▸ htend⟩

/-- **Iterate subsequence convergence of Algorithm 2 (`:670`)**: every `ZfAlgIterates` sequence
admits a convergent subsequence `(χ (φ m), pP (φ m), pD (φ m)) → zStar` whose limit `zStar` is
feasible for Problem `(26)` and Problem `(24)` and achieves the limiting objective value. -/
theorem zfAlgIterates_exists_subseq_tendsto {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hKM : K < M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : ZfAlgIterates K L M hK hKL hKM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    ∃ (zStar : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun m ↦ (χ (φ m), pP (φ m), pD (φ m))) atTop (𝓝 zStar) ∧
        Problem20Feasible K L (zfEffSinr K M α) ε Rreq E zStar.1 zStar.2.1 zStar.2.2 ∧
        Problem17Feasible K L (zfEffSinr K M α) ε Rreq E zStar.2.1 zStar.2.2 ∧
        Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop
          (𝓝 (weightedSumAuxObj K L w ε zStar.1)) := by
  have hcomp : IsCompact (zfProblem20FeasibleSet K L M α ε Rreq E) :=
    isCompact_zfProblem20FeasibleSet hK hKL hKM.le hα
  obtain ⟨zStar, _, φ, hmono, htend⟩ := hcomp.tendsto_subseq
    (x := fun n ↦ (χ n, pP n, pD n)) fun n ↦
      (mem_zfProblem20FeasibleSet_iff K L M α ε Rreq E (χ n, pP n, pD n)).mpr
        (zfAlgIterates_problem20Feasible halg n)
  have hcl : MapClusterPt zStar atTop fun n ↦ (χ n, pP n, pD n) :=
    htend.mapClusterPt.of_comp hmono.tendsto_atTop
  obtain ⟨h20, h17, hobj⟩ := zfAlgIterates_clusterPt_feasible hw hThresh halg hcl
  exact ⟨zStar, φ, hmono, htend, h20, h17, hobj⟩

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness (`K = 2, M = 20, L = 100`): concrete parameters satisfy all standing
hypotheses (including the Lemma 3 threshold `(√17 - 3)/4 ≤ reqSinrThreshold`), inhabit
`zfSubproblemGP.IsFeasible` at self-anchor `(χ₀, pP₀)`, and admit a nontrivial condensed GP step
`(χ₁, pP₁, pD₁)` preserving feasibility at `(χ₁, pP₁)` with strictly larger `weightedSumAuxObj`.
-/
theorem witness_zfSubproblemGP_and_step_fin_two :
    ∃ (α w ε Rreq E χ₀ pP₀ pD₀ χ₁ pP₁ pD₁ : Fin 2 → ℝ)
      (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
      (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
      (hR : ∀ k, 0 < Rreq k) (hpP₀ : ∀ k, 0 < pP₀ k) (hpP₁ : ∀ k, 0 < pP₁ k),
      (∀ k, 0 < w k) ∧
      (∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold 2 100 (ε k) (Rreq k)) ∧
      (zfSubproblemGP 2 100 20 (by norm_num) (by norm_num) (by norm_num)
        α w ε Rreq E hα hE hε0 hεHalf hR χ₀ pP₀ hpP₀).IsFeasible (zfPack χ₀ pP₀ pD₀) ∧
      (zfSubproblemGP 2 100 20 (by norm_num) (by norm_num) (by norm_num)
        α w ε Rreq E hα hE hε0 hεHalf hR χ₀ pP₀ hpP₀).IsFeasible (zfPack χ₁ pP₁ pD₁) ∧
      (zfSubproblemGP 2 100 20 (by norm_num) (by norm_num) (by norm_num)
        α w ε Rreq E hα hE hε0 hεHalf hR χ₁ pP₁ hpP₁).IsFeasible (zfPack χ₁ pP₁ pD₁) ∧
      weightedSumAuxObj 2 100 w ε χ₀ < weightedSumAuxObj 2 100 w ε χ₁ := by
  let α : Fin 2 → ℝ := fun _ ↦ 1; let w : Fin 2 → ℝ := fun _ ↦ 1
  let ε : Fin 2 → ℝ := fun _ ↦ ProbabilityTheory.gaussianQ 1
  let Rreq : Fin 2 → ℝ := fun _ ↦ 1 / 2; let E : Fin 2 → ℝ := fun _ ↦ 400
  let χ₀ : Fin 2 → ℝ := fun _ ↦ 36 / 5; let pP₀ : Fin 2 → ℝ := fun _ ↦ 1
  let pD₀ : Fin 2 → ℝ := fun _ ↦ 1; let χ₁ : Fin 2 → ℝ := fun _ ↦ 8
  let pP₁ : Fin 2 → ℝ := fun _ ↦ 2; let pD₁ : Fin 2 → ℝ := fun _ ↦ 2
  have hα : ∀ k, 0 < α k := fun _ ↦ by norm_num
  have hE : ∀ k, 0 < E k := fun _ ↦ by norm_num
  have hε0 : ∀ k, 0 < ε k := fun _ ↦ ProbabilityTheory.gaussianQ_pos 1
  have hεHalf : ∀ k, ε k < 1 / 2 := fun _ ↦ by
    simpa [ε, ProbabilityTheory.gaussianQ_zero] using ProbabilityTheory.strictAnti_gaussianQ one_pos
  have hR : ∀ k, 0 < Rreq k := fun _ ↦ by norm_num
  have hpP₀ : ∀ k, 0 < pP₀ k := fun _ ↦ by norm_num
  have hpP₁ : ∀ k, 0 < pP₁ k := fun _ ↦ by norm_num
  have hhw : ∀ k, 0 < w k := fun _ ↦ by norm_num
  have hln2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have h1b : 1 - pilotFraction 2 100 = 49 / 50 := by rw [pilotFraction_def]; norm_num
  have hpen_pos : 0 < penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) :=
    penaltyCoeff_pos (by norm_num) (hε0 0) (hεHalf 0)
  have hpen : penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) < 1 / 9 := by
    rw [penaltyCoeff_def, ProbabilityTheory.stdNormalUpperQuantile_gaussianQ 1, h1b]
    norm_num [show (100 : ℝ) * (49 / 50) = 98 by norm_num]
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (9 : ℝ) ^ 2 < 98)]
  have hreq_le_one : ∀ k, reqSinrThreshold 2 100 (ε k) (Rreq k) ≤ 1 := fun k ↦ by
    refine (effRateFromSinr_ge_iff (by norm_num) (hε0 k) (hεHalf k) (hR k).le one_pos).mp ?_
    rw [effRateFromSinr_eq_effRateAlt 2 100 _ one_pos, effRateAlt_def]
    have hmul : penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) * sqrtDispersion 1 < 1 / 9 :=
      (mul_le_mul_of_nonneg_left (sqrtDispersion_lt_one zero_le_one).le hpen_pos.le).trans_lt
        (by simpa using hpen)
    have hfac : (49 / 50 : ℝ) / (3 / 4) < (1 - pilotFraction 2 100) / Real.log 2 := by
      rw [h1b]; exact div_lt_div_of_pos_left (by norm_num) (Real.log_pos one_lt_two) hln2_lt
    have hsub : 5 / 9 < Real.log (1 + 1) - penaltyCoeff 2 100 (ε k) * sqrtDispersion 1 := by
      norm_num; change 5 / 9 < Real.log 2 - penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) *
        sqrtDispersion 1
      linarith
    have hprod := mul_lt_mul' hfac.le hsub (by positivity) (lt_trans (by norm_num) hfac)
    have hnum : (1 / 2 : ℝ) ≤ (49 / 50) / (3 / 4) * (5 / 9) := by norm_num
    exact hnum.trans hprod.le
  have hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold 2 100 (ε k) (Rreq k) := fun k ↦ by
    have h17 : Real.sqrt 17 < 13 / 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h13_gt : effRateFromSinr 2 100 (ε k) (1 / 3) < Rreq k := by
      rw [effRateFromSinr_eq_effRateAlt 2 100 _ (by norm_num), effRateAlt_def]
      have hlog43 : Real.log (1 + 1 / 3) ≤ 1 / 3 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 3 by norm_num)]
      have hsub : Real.log (1 + 1 / 3) - penaltyCoeff 2 100 (ε k) * sqrtDispersion (1 / 3) ≤
          1 / 3 := by
        have := mul_nonneg hpen_pos.le (sqrtDispersion_nonneg (1 / 3 : ℝ)); linarith
      have hfac : (1 - pilotFraction 2 100) / Real.log 2 < (49 / 50) / (2 / 3) := by
        rw [h1b]; exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hln2_gt
      have hpos_fac : 0 ≤ (1 - pilotFraction 2 100) / Real.log 2 := by rw [h1b]; positivity
      have hm1 := mul_le_mul_of_nonneg_left hsub hpos_fac
      have hm2 := mul_lt_mul_of_pos_right hfac (by norm_num : (0 : ℝ) < 1 / 3)
      have h49 : (49 / 50 : ℝ) / (2 / 3) * (1 / 3) < 1 / 2 := by norm_num
      change (1 - pilotFraction 2 100) / Real.log 2 *
        (Real.log (1 + 1 / 3) - penaltyCoeff 2 100 (ε k) * sqrtDispersion (1 / 3)) < 1 / 2
      linarith
    have hlt_th : (1 / 3 : ℝ) < reqSinrThreshold 2 100 (ε k) (Rreq k) := by
      by_contra hle; push Not at hle
      linarith [(effRateFromSinr_ge_iff (by norm_num) (hε0 k) (hεHalf k) (hR k).le
        (by norm_num : (0 : ℝ) < 1 / 3)).mpr hle]
    linarith
  have hfeas0 :
      (zfSubproblemGP 2 100 20 (by norm_num) (by norm_num) (by norm_num)
        α w ε Rreq E hα hE hε0 hεHalf hR χ₀ pP₀ hpP₀).IsFeasible (zfPack χ₀ pP₀ pD₀) := by
    refine (zfSubproblemGP_isFeasible_iff (K := 2) (L := 100) (M := 20) (w := w)
      (by norm_num) (by norm_num) (by norm_num) hα hE hε0 hεHalf hR hpP₀).mpr
      ⟨fun _ ↦ by norm_num, hpP₀, fun _ ↦ by norm_num,
        (energyBudgetFeasible_iff 2 100 E pP₀ pD₀).mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num,
          fun _ ↦ by norm_num [E, pP₀, pD₀]⟩, fun k ↦ ?_,
        fun k ↦ (hreq_le_one k).trans (by norm_num)⟩
    rw [zfCondSinrBound_self_iff (by norm_num) hα hpP₀ (fun _ ↦ by norm_num) k, zfEffSinr_def,
      pilotEstVar_def]
    simp_rw [pilotErrVar_def]
    norm_num [α, pP₀, pD₀, χ₀, Fin.sum_univ_two]
  have hfeas1 :
      (zfSubproblemGP 2 100 20 (by norm_num) (by norm_num) (by norm_num)
        α w ε Rreq E hα hE hε0 hεHalf hR χ₀ pP₀ hpP₀).IsFeasible (zfPack χ₁ pP₁ pD₁) := by
    refine (zfSubproblemGP_isFeasible_iff (K := 2) (L := 100) (M := 20) (w := w)
      (by norm_num) (by norm_num) (by norm_num) hα hE hε0 hεHalf hR hpP₀).mpr
      ⟨fun _ ↦ by norm_num, hpP₁, fun _ ↦ by norm_num,
        (energyBudgetFeasible_iff 2 100 E pP₁ pD₁).mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num,
          fun _ ↦ by norm_num [E, pP₁, pD₁]⟩, fun k ↦ ?_,
        fun k ↦ (hreq_le_one k).trans (by norm_num)⟩
    rw [zfCondSinrBound_iff]
    have hprod_val : zfProdMonomial (zfPilotProdArg 2 α pP₀) (zfPilotProdArg 2 α pP₁) =
        9 * (2 : ℝ) ^ (4 / 3 : ℝ) := by
      rw [zfProdMonomial_eq_prod (zfPilotProdArg_pos (by norm_num) hα hpP₀)
        (fun i ↦ (zfPilotProdArg_pos (by norm_num) hα hpP₁ i).le)]
      simp only [Fin.prod_univ_two, zfCondExp_apply, zfPilotProdArg_apply, α, pP₀, pP₁]
      norm_num
      rw [show (3 : ℝ) * 2 ^ (2 / 3 : ℝ) * (3 * 2 ^ (2 / 3 : ℝ)) =
          9 * (2 ^ (2 / 3 : ℝ) * 2 ^ (2 / 3 : ℝ)) by ring,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have h2_gt : (5 / 2 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) := by
      have h5 : (5 / 2 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h5
    have hLHS : χ₁ k * (1 + α k * ((2 : ℕ) : ℝ) * pP₁ k) *
        (∑ i : Fin 2, pD₁ i * α i * ∏ j ∈ Finset.univ.erase i,
            (1 + α j * ((2 : ℕ) : ℝ) * pP₁ j) +
          ∏ i : Fin 2, (1 + α i * ((2 : ℕ) : ℝ) * pP₁ i)) = 1800 := by
      fin_cases k <;> simp [χ₁, α, pP₁, pD₁] <;> norm_num
    have hRHS_pre :
        (((20 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * α k ^ 2 * ((2 : ℕ) : ℝ) * pP₁ k * pD₁ k = 144 := by
      simp [α, pP₁, pD₁]; norm_num
    rw [hLHS, hprod_val, hRHS_pre]; linarith
  have hfeas1_self :
      (zfSubproblemGP 2 100 20 (by norm_num) (by norm_num) (by norm_num)
        α w ε Rreq E hα hE hε0 hεHalf hR χ₁ pP₁ hpP₁).IsFeasible (zfPack χ₁ pP₁ pD₁) :=
    (zfSubproblemGP_isFeasible_self_of_isFeasible (K := 2) (L := 100) (M := 20) (w := w)
      (by norm_num) (by norm_num) (by norm_num) hα hE hε0 hεHalf hR hpP₀ hfeas1).2.choose_spec
  have hobj_lt : weightedSumAuxObj 2 100 w ε χ₀ < weightedSumAuxObj 2 100 w ε χ₁ := by
    have hm := strictMonoOn_effRateAlt (K := 2) (L := 100) (by norm_num) (hε0 0) (hεHalf 0)
    have hmem0 : (36 / 5 : ℝ) ∈ Set.Ici (rateThresholdInv (penaltyCoeff 2 100 (ε 0)))⁻¹ :=
      (reqSinrThreshold_ge_inv_rateThresholdInv (by norm_num) (hε0 0) (hεHalf 0) (hR 0).le).trans
        ((hreq_le_one 0).trans (by norm_num))
    have hlt_rate := hm hmem0 (hmem0.trans (by norm_num)) (by norm_num : (36 / 5 : ℝ) < 8)
    rw [weightedSumAuxObj_eq_sum_effRateAlt, weightedSumAuxObj_eq_sum_effRateAlt,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [w, χ₀, χ₁]; linarith
  exact ⟨α, w, ε, Rreq, E, χ₀, pP₀, pD₀, χ₁, pP₁, pD₁, hα, hE, hε0, hεHalf, hR, hpP₀, hpP₁,
    hhw, hThresh, hfeas0, hfeas1, hfeas1_self, hobj_lt⟩

end Papers.arxiv_1912_12438

end
