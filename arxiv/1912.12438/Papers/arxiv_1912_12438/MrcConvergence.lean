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

public import PaperLib.Optimization.GeometricProgramming.Basic
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.MrcAlgorithm
public import Papers.arxiv_1912_12438.ProblemEquivalence
public import Papers.arxiv_1912_12438.RateCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences

/-!
# MRC Algorithm 1 Convergence, Majorization–Minimization, and Cluster-Point Optimality

Formalization of Algorithm 1 MM monotone convergence, smooth NLP formulations, KKT tangency /
equivalence at self-anchor, feasible-set compactness, subsequence convergence, and cluster-point
surrogate optimality (`Massive_MIMO_URLLC.tex:482-543`, Section 3.1 and Section 3.2.2–3.2.3) for
*Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*
(`arXiv:1912.12438v1`), under standard Lean axioms (`MrcKkt.lean` continues with constraint $C^1$
regularity, LICQ under strict QoS slack, KKT projection to Problem `(24)`, and the step witness):

1. **Algorithm 1 sequence and MM monotone convergence**: `MrcAlgIterates`, feasibility along the
   sequence, `mrcSurrogateFullObj_isMajorizerOn` (`Optimization.IsMajorizerOn`), monotone ascent
   (`eqs. (38)–(40)`), vanishing surrogate-increment convergence, and energy-budget ceiling.
2. **Smooth NLP formulations and KKT equivalence**: `mrcProblem20NLP` (`Problem (26)`) and
   surrogate subproblems `(34)–(35)` sharing identical constraints, exact Fréchet-derivative
   tangency at self-anchor `χ̃ = χ`, and exact equivalence of KKT tuples
   (`isKKTPoint_mrcSubproblem_self_iff_problem20`).
3. **Feasible-set compactness and cluster-point surrogate optimality (`:541-543`)**: compactness
   `isCompact_mrcProblem20FeasibleSet`, cluster-point feasibility
   (`mrcAlgIterates_clusterPt_feasible`), subsequence convergence
   (`mrcAlgIterates_exists_subseq_tendsto`), and surrogate global optimality
   at every cluster point (`mrcAlgIterates_clusterPt_isMinOn_surrogate`).

## Main declarations

- `Papers.arxiv_1912_12438.MrcAlgIterates`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_problem20Feasible`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_problem17Feasible`.
- `Papers.arxiv_1912_12438.mrcSurrogateFullObj_isMajorizerOn`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_surrogate_step`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_obj_step`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_obj_mono`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_obj_tendsto`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_tendsto_surrogate_sub_zero`.
- `Papers.arxiv_1912_12438.MrcProblem20IneqIdx`,
  `Papers.arxiv_1912_12438.mrcProblem20IneqCon`,
  `Papers.arxiv_1912_12438.mrcProblem20NLP`,
  `Papers.arxiv_1912_12438.mrcSurrogateNLP`,
  `Papers.arxiv_1912_12438.mrcSurrogateReducedNLP`,
  `Papers.arxiv_1912_12438.hasFDerivAt_mrcSurrogateFullObj_eq_problem20`,
  `Papers.arxiv_1912_12438.isKKTPoint_mrcSubproblem_self_iff_problem20`.
- `Papers.arxiv_1912_12438.mrcProblem20FeasibleSet`,
  `Papers.arxiv_1912_12438.isCompact_mrcProblem20FeasibleSet`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_clusterPt_feasible`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_exists_subseq_tendsto`,
  `Papers.arxiv_1912_12438.mrcAlgIterates_clusterPt_isMinOn_surrogate`.

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Algorithm 1 (`:482-492`): `MrcAlgIterates`.
- Section 3.2.2 (`:515-540`, eqs. `(38)–(40)`): `mrcAlgIterates_surrogate_step`,
  `mrcAlgIterates_obj_step`, `mrcAlgIterates_obj_mono`, `mrcAlgIterates_obj_tendsto`.
- Section 3.2.3 (`:541-543`): `mrcProblem20NLP`, `mrcSurrogateNLP`,
  `isKKTPoint_mrcSubproblem_self_iff_problem20`, `mrcAlgIterates_exists_subseq_tendsto`,
  `mrcAlgIterates_clusterPt_isMinOn_surrogate`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Filter Finset Optimization PaperLib Real Set
open scoped BigOperators Topology

/-! ### 1. Algorithm 1 Iterates, Majorization–Minimization, and Convergence -/

/-- Predicate characterizing an iterate sequence `(χ, pP, pD)` generated by **Algorithm 1**
(`:482-492`): initial `Problem20Feasible` point and successive global
optimality of `mrcPack (χ (n + 1)) (pP (n + 1)) (pD (n + 1))` for GP `(36)` anchored at `χ n`.
-/
def MrcAlgIterates (K L M : ℕ) (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (α w ε Rreq E : Fin K → ℝ) (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χ pP pD : ℕ → Fin K → ℝ) : Prop :=
  Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E (χ 0) (pP 0) (pD 0) ∧
    ∀ n : ℕ,
      (mrcSubproblemGP K L M α w ε Rreq E (χ n)
        hK hKL hM hα hE hε0 hεHalf hR).IsPrimalOpt
          (mrcPack (χ (n + 1)) (pP (n + 1)) (pD (n + 1)))

/-- Definitional unfolding of `MrcAlgIterates`. -/
theorem mrcAlgIterates_def (K L M : ℕ) (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (α w ε Rreq E : Fin K → ℝ) (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χ pP pD : ℕ → Fin K → ℝ) :
    MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD =
      (Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E (χ 0) (pP 0) (pD 0) ∧
        ∀ n : ℕ,
          (mrcSubproblemGP K L M α w ε Rreq E (χ n)
            hK hKL hM hα hE hε0 hεHalf hR).IsPrimalOpt
              (mrcPack (χ (n + 1)) (pP (n + 1)) (pD (n + 1)))) := by rfl

/-- Equational characterization of `MrcAlgIterates`. -/
@[simp] theorem mrcAlgIterates_iff (K L M : ℕ) (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (α w ε Rreq E : Fin K → ℝ) (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (χ pP pD : ℕ → Fin K → ℝ) :
    MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E (χ 0) (pP 0) (pD 0) ∧
        ∀ n : ℕ,
          (mrcSubproblemGP K L M α w ε Rreq E (χ n)
            hK hKL hM hα hE hε0 hεHalf hR).IsPrimalOpt
              (mrcPack (χ (n + 1)) (pP (n + 1)) (pD (n + 1))) := by rfl

/-- Every iterate `(χ n, pP n, pD n)` of Algorithm 1 is `Problem20Feasible`. -/
theorem mrcAlgIterates_problem20Feasible {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    (n : ℕ) :
    Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E (χ n) (pP n) (pD n) := by
  rw [mrcAlgIterates_iff] at halg
  cases n with
  | zero => exact halg.1
  | succ m =>
    exact (mrcSubproblemGP_isFeasible_iff hK hKL hM hα hE hε0 hεHalf hR).mp (halg.2 m).1

/-- Every power allocation iterate `(pP n, pD n)` of Algorithm 1 is `Problem17Feasible`. -/
theorem mrcAlgIterates_problem17Feasible {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    (n : ℕ) :
    Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E (pP n) (pD n) :=
  problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR
    (mrcAlgIterates_problem20Feasible halg n)

/-- Majorization–minimization link (`Optimization.IsMajorizerOn`): negated `mrcSurrogateFullObj`
majorizes negated `weightedSumAuxObj` on any set `S` satisfying the Lemma 3 lower bound
`(√17 - 3)/4 ≤ χ k`. -/
theorem mrcSurrogateFullObj_isMajorizerOn {K L : ℕ} (hKL : K < L) {w ε : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (S : Set (Fin K → ℝ)) (hS : ∀ χ ∈ S, ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ k) :
    Optimization.IsMajorizerOn (fun χ ↦ -weightedSumAuxObj K L w ε χ)
      (fun χ χTilde ↦ -mrcSurrogateFullObj K L w ε χTilde χ) S := by
  rw [Optimization.isMajorizerOn_iff]
  intro χTilde hxt
  refine ⟨by rw [mrcSurrogateFullObj_self], fun χ hx ↦ neg_le_neg ?_⟩
  rw [mrcSurrogateFullObj_def]
  exact weightedSumAuxObj_ge_surrogate hKL hw hε0 hεHalf (hS χTilde hxt) (hS χ hx)

/-- Surrogate maximization step (`eq. (38)`, `:521-526`):
`weightedSumAuxObj (χ n) = mrcSurrogateFullObj (χ n) (χ n) ≤ mrcSurrogateFullObj (χ n) (χ (n + 1))`.
-/
theorem mrcAlgIterates_surrogate_step {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    (n : ℕ) :
    mrcSurrogateFullObj K L w ε (χ n) (χ n) ≤ mrcSurrogateFullObj K L w ε (χ n) (χ (n + 1)) := by
  have hopt := ((mrcAlgIterates_iff K L M hK hKL hM α w ε Rreq E
    hα hE hε0 hεHalf hR χ pP pD).mp halg).2 n
  have hmax := ((mrcSubproblemGP_isPrimalOpt_iff (w := w) (χTilde := χ n)
    (χ := χ (n + 1)) (pP := pP (n + 1)) (pD := pD (n + 1))
    hK hKL hM hα hE hε0 hεHalf hR).mp hopt).2
  exact (mrcSurrogateFullObj_le_iff_mrcSurrogateObj_le K L w ε (χ n) (χ n) (χ (n + 1))).mpr
    (hmax (χ n) (pP n) (pD n) (mrcAlgIterates_problem20Feasible halg n))

/-- Single-step objective improvement (`eqs. (39)–(40)`, `:527-537`):
`Obj^(n) ≤ Obj^(n + 1)` under the Lemma 3 threshold assumption. -/
theorem mrcAlgIterates_obj_step {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    (n : ℕ) :
    weightedSumAuxObj K L w ε (χ n) ≤ weightedSumAuxObj K L w ε (χ (n + 1)) := by
  let S : Set (Fin K → ℝ) := {χ' | ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ' k}
  have hmaj := mrcSurrogateFullObj_isMajorizerOn hKL hw hε0 hεHalf S fun _ hx ↦ hx
  have hmem : ∀ m, χ m ∈ S := fun m k ↦
    (hThresh k).trans
      (((problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E (χ m) (pP m) (pD m)).mp
        (mrcAlgIterates_problem20Feasible halg m)).2.2 k)
  exact neg_le_neg_iff.mp (hmaj.le_of_le (hmem n) (hmem (n + 1))
    (neg_le_neg (mrcAlgIterates_surrogate_step halg n)))

/-- **Monotone ascent of Algorithm 1 (`:517-537`)**: `weightedSumAuxObj K L w ε (χ n)` is
monotonically nondecreasing in `n`. -/
theorem mrcAlgIterates_obj_mono {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    Monotone (fun n ↦ weightedSumAuxObj K L w ε (χ n)) :=
  monotone_nat_of_le_succ fun n ↦ mrcAlgIterates_obj_step hw hThresh halg n

/-- **Convergence of Algorithm 1 (`:539-540`)**: `weightedSumAuxObj K L w ε (χ n)` converges to
a finite limit `Lstar` bounded above by the per-device energy-budget ceiling. -/
theorem mrcAlgIterates_obj_tendsto {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    ∃ Lstar : ℝ,
      Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop (𝓝 Lstar) ∧
        (∀ n, weightedSumAuxObj K L w ε (χ n) ≤ Lstar) ∧
        Lstar ≤ ∑ k : Fin K, scaledWeight K L (w k) *
          Real.log (1 + ((M : ℝ) - 1) * α k * (E k / ((L : ℝ) - (K : ℝ)))) := by
  let S : Set (Fin K → ℝ) := {χ' | (∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ' k) ∧
    ∃ pP' pD', Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E χ' pP' pD'}
  let U : ℝ := ∑ k : Fin K, scaledWeight K L (w k) *
    Real.log (1 + ((M : ℝ) - 1) * α k * (E k / ((L : ℝ) - (K : ℝ))))
  have hmaj := mrcSurrogateFullObj_isMajorizerOn hKL hw hε0 hεHalf S fun _ hx ↦ hx.1
  have hmem : ∀ n, χ n ∈ S := fun n ↦
    ⟨fun k ↦ (hThresh k).trans
        (((problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E (χ n) (pP n) (pD n)).mp
          (mrcAlgIterates_problem20Feasible halg n)).2.2 k),
      pP n, pD n, mrcAlgIterates_problem20Feasible halg n⟩
  have hbd : ∀ χ' ∈ S, -U ≤ -weightedSumAuxObj K L w ε χ' := by
    rintro χ' ⟨_, pP', pD', h20'⟩
    have h20u := (problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E χ' pP' pD').mp h20'
    refine neg_le_neg (weightedSumAuxObj_le_of_energyBudgetFeasible_mrc hKL
      (le_trans (by norm_num) hM) hα (fun k ↦ (hw k).le) hε0 hεHalf h20u.1 ?_ h20u.2.1)
    exact fun k ↦ (problem20Feasible_chi_pos hKL hε0 hεHalf hR h20' k).le
  obtain ⟨hle, htend⟩ := hmaj.tendsto_atTop_ciInf_of_step hmem
    (fun n ↦ neg_le_neg (mrcAlgIterates_surrogate_step halg n)) hbd
  refine ⟨-(⨅ n, -weightedSumAuxObj K L w ε (χ n)), ?_, fun n ↦ ?_, by linarith⟩
  · simpa using htend.neg
  · have hbdd : BddBelow (Set.range fun m ↦ -weightedSumAuxObj K L w ε (χ m)) :=
      ⟨-U, by rintro _ ⟨m, rfl⟩; exact hbd (χ m) (hmem m)⟩
    exact le_neg.mp (ciInf_le hbdd n)

/-- Summability and vanishing of per-step surrogate increments along `MrcAlgIterates`. -/
theorem mrcAlgIterates_tendsto_surrogate_sub_zero {K L M : ℕ} {hK : 0 < K} {hKL : K < L}
    {hM : 2 ≤ M} {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    Summable (fun n ↦ mrcSurrogateFullObj K L w ε (χ n) (χ (n + 1)) -
        weightedSumAuxObj K L w ε (χ n)) ∧
      Tendsto (fun n ↦ mrcSurrogateFullObj K L w ε (χ n) (χ (n + 1)) -
        weightedSumAuxObj K L w ε (χ n)) atTop (𝓝 0) := by
  let S : Set (Fin K → ℝ) := {χ' | (∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ' k) ∧
    ∃ pP' pD', Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E χ' pP' pD'}
  let U : ℝ := ∑ k : Fin K, scaledWeight K L (w k) *
    Real.log (1 + ((M : ℝ) - 1) * α k * (E k / ((L : ℝ) - (K : ℝ))))
  have hmaj := mrcSurrogateFullObj_isMajorizerOn hKL hw hε0 hεHalf S fun _ hx ↦ hx.1
  have hmem : ∀ n, χ n ∈ S := fun n ↦
    ⟨fun k ↦ (hThresh k).trans
        (((problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E (χ n) (pP n) (pD n)).mp
          (mrcAlgIterates_problem20Feasible halg n)).2.2 k),
      pP n, pD n, mrcAlgIterates_problem20Feasible halg n⟩
  have hbd : ∀ χ' ∈ S, -U ≤ -weightedSumAuxObj K L w ε χ' := by
    rintro χ' ⟨_, pP', pD', h20'⟩
    have h20u := (problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E χ' pP' pD').mp h20'
    refine neg_le_neg (weightedSumAuxObj_le_of_energyBudgetFeasible_mrc hKL
      (le_trans (by norm_num) hM) hα (fun k ↦ (hw k).le) hε0 hεHalf h20u.1 ?_ h20u.2.1)
    exact fun k ↦ (problem20Feasible_chi_pos hKL hε0 hεHalf hR h20' k).le
  have hsum := (hmaj.summable_surrogate_sub_of_step hmem
    (fun n ↦ neg_le_neg (mrcAlgIterates_surrogate_step halg n)) hbd).1
  have htend := hmaj.tendsto_surrogate_sub_zero_of_step hmem
    (fun n ↦ neg_le_neg (mrcAlgIterates_surrogate_step halg n)) hbd
  have heq : (fun n ↦ mrcSurrogateFullObj K L w ε (χ n) (χ (n + 1)) -
      weightedSumAuxObj K L w ε (χ n)) =
      fun n ↦ -mrcSurrogateFullObj K L w ε (χ n) (χ n) -
        (-mrcSurrogateFullObj K L w ε (χ n) (χ (n + 1))) := by
    ext n
    rw [mrcSurrogateFullObj_self]
    ring
  rw [heq]
  exact ⟨hsum, htend⟩

/-! ### 2. Nonlinear Program Formulations, Tangent Gradient, and KKT Equivalence -/

/-- Inequality constraint index type for the nonlinear-program view of Problems `(26)` and `(35)`:
SINR bounds `(26b)`, threshold bounds `(25)/(26c)`, energy budgets `(24c)`, and nonnegative pilot
and payload powers. -/
abbrev MrcProblem20IneqIdx (K : ℕ) : Type :=
  Fin K ⊕ (Fin K ⊕ (Fin K ⊕ (Fin K ⊕ Fin K)))

/-- Lower-bounded inequality constraint family `0 ≤ g_j(x)` capturing `Problem20Feasible` on
`MrcVarIdx K → ℝ`. -/
def mrcProblem20IneqCon (K L M : ℕ) (α ε Rreq E : Fin K → ℝ) :
    MrcProblem20IneqIdx K → (MrcVarIdx K → ℝ) → ℝ
  | .inl k, x => mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k - mrcChi x k
  | .inr (.inl k), x => mrcChi x k - reqSinrThreshold K L (ε k) (Rreq k)
  | .inr (.inr (.inl k)), x =>
    E k - ((K : ℝ) * mrcPilotP x k + ((L : ℝ) - (K : ℝ)) * mrcPayloadP x k)
  | .inr (.inr (.inr (.inl k))), x => mrcPilotP x k
  | .inr (.inr (.inr (.inr k))), x => mrcPayloadP x k

/-- Definitional unfolding of `mrcProblem20IneqCon`. -/
theorem mrcProblem20IneqCon_def (K L M : ℕ) (α ε Rreq E : Fin K → ℝ)
    (j : MrcProblem20IneqIdx K) (x : MrcVarIdx K → ℝ) :
    mrcProblem20IneqCon K L M α ε Rreq E j x =
      match j with
      | .inl k => mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k - mrcChi x k
      | .inr (.inl k) => mrcChi x k - reqSinrThreshold K L (ε k) (Rreq k)
      | .inr (.inr (.inl k)) =>
        E k - ((K : ℝ) * mrcPilotP x k + ((L : ℝ) - (K : ℝ)) * mrcPayloadP x k)
      | .inr (.inr (.inr (.inl k))) => mrcPilotP x k
      | .inr (.inr (.inr (.inr k))) => mrcPayloadP x k := by
  cases j with
  | inl _ => rfl
  | inr j => cases j with
    | inl _ => rfl
    | inr j => cases j with
      | inl _ => rfl
      | inr j => cases j <;> rfl

/-- Characterization of constraint nonnegativity `∀ j, 0 ≤ mrcProblem20IneqCon ... j x` as
`Problem20Feasible`. -/
theorem forall_nonneg_mrcProblem20IneqCon_iff (K L M : ℕ) (α ε Rreq E : Fin K → ℝ)
    (x : MrcVarIdx K → ℝ) :
    (∀ j, 0 ≤ mrcProblem20IneqCon K L M α ε Rreq E j x) ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi x) (mrcPilotP x) (mrcPayloadP x) := by
  rw [problem20Feasible_iff, energyBudgetFeasible_iff]
  refine ⟨fun h ↦ ⟨⟨fun k ↦ h (.inr (.inr (.inr (.inl k)))),
      fun k ↦ h (.inr (.inr (.inr (.inr k)))),
      fun k ↦ sub_nonneg.mp (h (.inr (.inr (.inl k))))⟩,
      fun k ↦ sub_nonneg.mp (h (.inl k)),
      fun k ↦ sub_nonneg.mp (h (.inr (.inl k)))⟩,
    fun ⟨⟨hpP, hpD, hbud⟩, hsinr, hth⟩ j ↦ ?_⟩
  rcases j with k | (k | (k | (k | k)))
  · exact sub_nonneg.mpr (hsinr k)
  · exact sub_nonneg.mpr (hth k)
  · exact sub_nonneg.mpr (hbud k)
  · exact hpP k
  · exact hpD k

/-- Nonlinear program formulation of Problem `(26)` minimizing
`-weightedSumAuxObj` subject to `mrcProblem20IneqCon`. -/
def mrcProblem20NLP (K L M : ℕ) (α w ε Rreq E : Fin K → ℝ) :
    Optimization.NonlinearProgram (MrcVarIdx K → ℝ) Empty (MrcProblem20IneqIdx K) where
  obj := fun x ↦ -weightedSumAuxObj K L w ε (mrcChi x)
  eqCon := Empty.elim
  ineqCon := mrcProblem20IneqCon K L M α ε Rreq E

/-- Objective accessor for `mrcProblem20NLP`. -/
@[simp] theorem mrcProblem20NLP_obj (K L M : ℕ) (α w ε Rreq E : Fin K → ℝ) :
    (mrcProblem20NLP K L M α w ε Rreq E).obj =
      fun x ↦ -weightedSumAuxObj K L w ε (mrcChi x) := by rfl

/-- Equality-constraint accessor for `mrcProblem20NLP`. -/
@[simp] theorem mrcProblem20NLP_eqCon (K L M : ℕ) (α w ε Rreq E : Fin K → ℝ) :
    (mrcProblem20NLP K L M α w ε Rreq E).eqCon = Empty.elim := by rfl

/-- Inequality-constraint accessor for `mrcProblem20NLP`. -/
@[simp] theorem mrcProblem20NLP_ineqCon (K L M : ℕ) (α w ε Rreq E : Fin K → ℝ) :
    (mrcProblem20NLP K L M α w ε Rreq E).ineqCon = mrcProblem20IneqCon K L M α ε Rreq E := by rfl

/-- Nonlinear program formulation of the anchored surrogate subproblem `(34)–(35)` with full
surrogate objective `-mrcSurrogateFullObj` and identical constraints `mrcProblem20IneqCon`. -/
def mrcSurrogateNLP (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ) :
    Optimization.NonlinearProgram (MrcVarIdx K → ℝ) Empty (MrcProblem20IneqIdx K) where
  obj := fun x ↦ -mrcSurrogateFullObj K L w ε χTilde (mrcChi x)
  eqCon := Empty.elim
  ineqCon := mrcProblem20IneqCon K L M α ε Rreq E

/-- Objective accessor for `mrcSurrogateNLP`. -/
@[simp] theorem mrcSurrogateNLP_obj (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ) :
    (mrcSurrogateNLP K L M α w ε Rreq E χTilde).obj =
      fun x ↦ -mrcSurrogateFullObj K L w ε χTilde (mrcChi x) := by rfl

/-- Equality-constraint accessor for `mrcSurrogateNLP`. -/
@[simp] theorem mrcSurrogateNLP_eqCon (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ) :
    (mrcSurrogateNLP K L M α w ε Rreq E χTilde).eqCon = Empty.elim := by rfl

/-- Inequality-constraint accessor for `mrcSurrogateNLP`. -/
@[simp] theorem mrcSurrogateNLP_ineqCon (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ) :
    (mrcSurrogateNLP K L M α w ε Rreq E χTilde).ineqCon =
      mrcProblem20IneqCon K L M α ε Rreq E := by rfl

/-- Nonlinear program formulation of Problem `(35)` omitting the anchor-only
constant term (`-mrcSurrogateObj`), sharing the exact same constraints `mrcProblem20IneqCon`. -/
def mrcSurrogateReducedNLP (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ) :
    Optimization.NonlinearProgram (MrcVarIdx K → ℝ) Empty (MrcProblem20IneqIdx K) where
  obj := fun x ↦ -mrcSurrogateObj K L w ε χTilde (mrcChi x)
  eqCon := Empty.elim
  ineqCon := mrcProblem20IneqCon K L M α ε Rreq E

/-- Feasibility equivalence for `mrcProblem20NLP` and `Problem20Feasible`. -/
theorem mrcProblem20NLP_isFeasible_iff (K L M : ℕ) (α w ε Rreq E : Fin K → ℝ)
    (x : MrcVarIdx K → ℝ) :
    (mrcProblem20NLP K L M α w ε Rreq E).IsFeasible x ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi x) (mrcPilotP x) (mrcPayloadP x) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  dsimp only [mrcProblem20NLP]
  rw [forall_nonneg_mrcProblem20IneqCon_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Empty.elim i, h⟩⟩

/-- Feasibility equivalence for `mrcSurrogateNLP` and `Problem20Feasible`. -/
theorem mrcSurrogateNLP_isFeasible_iff (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ)
    (x : MrcVarIdx K → ℝ) :
    (mrcSurrogateNLP K L M α w ε Rreq E χTilde).IsFeasible x ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi x) (mrcPilotP x) (mrcPayloadP x) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  dsimp only [mrcSurrogateNLP]
  rw [forall_nonneg_mrcProblem20IneqCon_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Empty.elim i, h⟩⟩

/-- Feasibility equivalence for `mrcSurrogateReducedNLP` and `Problem20Feasible`. -/
theorem mrcSurrogateReducedNLP_isFeasible_iff (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ)
    (x : MrcVarIdx K → ℝ) :
    (mrcSurrogateReducedNLP K L M α w ε Rreq E χTilde).IsFeasible x ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi x) (mrcPilotP x) (mrcPayloadP x) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  dsimp only [mrcSurrogateReducedNLP]
  rw [forall_nonneg_mrcProblem20IneqCon_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Empty.elim i, h⟩⟩

/-- Derivative of `t ↦ Real.log (1 + t)` at any `x > 0`. -/
theorem hasDerivAt_log_one_add {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
  have hx1 : 1 + x ≠ 0 := by linarith
  simpa using ((hasDerivAt_id' x).const_add (1 : ℝ)).log hx1

private theorem hasDerivAt_logOneAddApprox_self {xTilde : ℝ} (hx : 0 < xTilde) :
    HasDerivAt (logOneAddApprox xTilde) ((1 + xTilde)⁻¹) xTilde := by
  have hx1 : 1 + xTilde ≠ 0 := by linarith
  refine ((((Real.hasDerivAt_log hx.ne').const_mul (logOneAddApproxCoeff xTilde)).fun_add
    (hasDerivAt_const xTilde (logOneAddApproxConst xTilde))).congr_of_eventuallyEq
    (Eventually.of_forall (logOneAddApprox_def xTilde))).congr_deriv ?_
  rw [add_zero, logOneAddApproxCoeff_def]
  field_simp [hx.ne', hx1]

/-- Fréchet derivative of the `k`-th auxiliary SINR coordinate `y ↦ mrcChi y k`. -/
theorem hasFDerivAt_mrcChiCoord {K : ℕ} (k : Fin K) (x : MrcVarIdx K → ℝ) :
    HasFDerivAt (fun y : MrcVarIdx K → ℝ ↦ mrcChi y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (Sum.inl k)) x := by
  have heq : (fun y : MrcVarIdx K → ℝ ↦ mrcChi y k) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (Sum.inl k) := by
    ext y; exact mrcChi_apply y k
  rw [heq]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (Sum.inl k)).hasFDerivAt

/-- Exact Fréchet derivative linear form of `-weightedSumAuxObj K L w ε (mrcChi ·)` at `χ`. -/
def problem20ObjFDeriv (K L : ℕ) (w ε χ : Fin K → ℝ) : (MrcVarIdx K → ℝ) →L[ℝ] ℝ :=
  -∑ k : Fin K,
    (scaledWeight K L (w k) *
      ((1 + χ k)⁻¹ - penaltyCoeff K L (ε k) * sqrtDispersionDeriv (χ k))) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (Sum.inl k)

/-- Definitional unfolding of `problem20ObjFDeriv`. -/
theorem problem20ObjFDeriv_def (K L : ℕ) (w ε χ : Fin K → ℝ) :
    problem20ObjFDeriv K L w ε χ =
      -∑ k : Fin K,
        (scaledWeight K L (w k) *
          ((1 + χ k)⁻¹ - penaltyCoeff K L (ε k) * sqrtDispersionDeriv (χ k))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (Sum.inl k) := by
  rfl

/-- Exact Fréchet derivative of `-weightedSumAuxObj` on `MrcVarIdx K → ℝ` at any `x` with
`∀ k, 0 < mrcChi x k`. -/
theorem hasFDerivAt_neg_weightedSumAuxObj {K L : ℕ} {w ε : Fin K → ℝ}
    {x : MrcVarIdx K → ℝ} (hχ : ∀ k, 0 < mrcChi x k) :
    HasFDerivAt (fun y : MrcVarIdx K → ℝ ↦ -weightedSumAuxObj K L w ε (mrcChi y))
      (problem20ObjFDeriv K L w ε (mrcChi x)) x := by
  have hsum :
      HasFDerivAt (fun y : MrcVarIdx K → ℝ ↦ weightedSumAuxObj K L w ε (mrcChi y))
        (∑ k : Fin K,
          (scaledWeight K L (w k) *
            ((1 + mrcChi x k)⁻¹ - penaltyCoeff K L (ε k) *
              sqrtDispersionDeriv (mrcChi x k))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (Sum.inl k)) x := by
    have heq : (fun y : MrcVarIdx K → ℝ ↦ weightedSumAuxObj K L w ε (mrcChi y)) =
        fun y ↦ ∑ k : Fin K, scaledWeight K L (w k) *
          (Real.log (1 + mrcChi y k) - penaltyCoeff K L (ε k) * sqrtDispersion (mrcChi y k)) := by
      ext y; exact weightedSumAuxObj_def K L w ε (mrcChi y)
    rw [heq]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hk : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) -
        penaltyCoeff K L (ε k) * sqrtDispersion t)
        ((1 + mrcChi x k)⁻¹ - penaltyCoeff K L (ε k) * sqrtDispersionDeriv (mrcChi x k))
        (mrcChi x k) :=
      (hasDerivAt_log_one_add (hχ k)).sub
        ((hasDerivAt_sqrtDispersion (hχ k)).const_mul (penaltyCoeff K L (ε k)))
    have hcomp := (hk.comp_hasFDerivAt x (hasFDerivAt_mrcChiCoord k x)).const_smul
      (scaledWeight K L (w k))
    dsimp only [Function.comp_def] at hcomp
    rw [smul_smul] at hcomp
    rwa [show (fun y ↦ scaledWeight K L (w k) *
        (Real.log (1 + mrcChi y k) - penaltyCoeff K L (ε k) * sqrtDispersion (mrcChi y k))) =
      (scaledWeight K L (w k) • fun y ↦
        Real.log (1 + mrcChi y k) - penaltyCoeff K L (ε k) * sqrtDispersion (mrcChi y k)) from
      funext fun _ ↦ (smul_eq_mul _ _).symm]
  rw [problem20ObjFDeriv_def]
  exact hsum.neg

/-- Exact Fréchet derivative of `-mrcSurrogateFullObj` at self-anchor `χTilde = mrcChi x`,
matching `problem20ObjFDeriv`. -/
theorem hasFDerivAt_neg_mrcSurrogateFullObj_self {K L : ℕ} {w ε : Fin K → ℝ}
    {x : MrcVarIdx K → ℝ} (hχ : ∀ k, 0 < mrcChi x k) :
    HasFDerivAt
      (fun y : MrcVarIdx K → ℝ ↦ -mrcSurrogateFullObj K L w ε (mrcChi x) (mrcChi y))
      (problem20ObjFDeriv K L w ε (mrcChi x)) x := by
  have hsum :
      HasFDerivAt
        (fun y : MrcVarIdx K → ℝ ↦ mrcSurrogateFullObj K L w ε (mrcChi x) (mrcChi y))
        (∑ k : Fin K,
          (scaledWeight K L (w k) *
            ((1 + mrcChi x k)⁻¹ - penaltyCoeff K L (ε k) *
              sqrtDispersionDeriv (mrcChi x k))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MrcVarIdx K ↦ ℝ) (Sum.inl k)) x := by
    have heq :
        (fun y : MrcVarIdx K → ℝ ↦ mrcSurrogateFullObj K L w ε (mrcChi x) (mrcChi y)) =
        fun y ↦ ∑ k : Fin K, scaledWeight K L (w k) *
          (logOneAddApprox (mrcChi x k) (mrcChi y k) -
            penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (mrcChi x k) (mrcChi y k)) := by
      ext y; exact mrcSurrogateFullObj_def K L w ε (mrcChi x) (mrcChi y)
    rw [heq]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hk : HasDerivAt (fun t : ℝ ↦ logOneAddApprox (mrcChi x k) t -
        penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (mrcChi x k) t)
        ((1 + mrcChi x k)⁻¹ - penaltyCoeff K L (ε k) * sqrtDispersionDeriv (mrcChi x k))
        (mrcChi x k) :=
      (hasDerivAt_logOneAddApprox_self (hχ k)).sub
        ((hasDerivAt_sqrtDispersionLogApprox_self (hχ k)).const_mul (penaltyCoeff K L (ε k)))
    have hcomp := (hk.comp_hasFDerivAt x (hasFDerivAt_mrcChiCoord k x)).const_smul
      (scaledWeight K L (w k))
    dsimp only [Function.comp_def] at hcomp
    rw [smul_smul] at hcomp
    rwa [show (fun y ↦ scaledWeight K L (w k) *
        (logOneAddApprox (mrcChi x k) (mrcChi y k) -
          penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (mrcChi x k) (mrcChi y k))) =
      (scaledWeight K L (w k) • fun y ↦
        logOneAddApprox (mrcChi x k) (mrcChi y k) -
          penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (mrcChi x k) (mrcChi y k)) from
      funext fun _ ↦ (smul_eq_mul _ _).symm]
  rw [problem20ObjFDeriv_def]
  exact hsum.neg

/-- Exact Fréchet derivative of `-mrcSurrogateObj` at self-anchor `χTilde = mrcChi x`,
matching `problem20ObjFDeriv`. -/
theorem hasFDerivAt_neg_mrcSurrogateObj_self {K L : ℕ} {w ε : Fin K → ℝ}
    {x : MrcVarIdx K → ℝ} (hχ : ∀ k, 0 < mrcChi x k) :
    HasFDerivAt
      (fun y : MrcVarIdx K → ℝ ↦ -mrcSurrogateObj K L w ε (mrcChi x) (mrcChi y))
      (problem20ObjFDeriv K L w ε (mrcChi x)) x := by
  let C : ℝ := ∑ k : Fin K, scaledWeight K L (w k) *
    (logOneAddApproxConst (mrcChi x k) -
      penaltyCoeff K L (ε k) * sqrtDispersionApproxConst (mrcChi x k))
  have heq : (fun y : MrcVarIdx K → ℝ ↦ -mrcSurrogateObj K L w ε (mrcChi x) (mrcChi y)) =
      fun y ↦ -mrcSurrogateFullObj K L w ε (mrcChi x) (mrcChi y) + C := by
    ext y
    rw [mrcSurrogateFullObj_eq_mrcSurrogateObj_add_const]
    dsimp [C]; ring
  rw [heq]
  exact (hasFDerivAt_neg_mrcSurrogateFullObj_self hχ).add_const C

/-- Exact equality of objective Fréchet derivatives for Problem `(26)` and full surrogate `(34)` at
self-anchor `χTilde = mrcChi x`. -/
theorem hasFDerivAt_mrcSurrogateFullObj_eq_problem20 {K L M : ℕ} (α w ε Rreq E : Fin K → ℝ)
    {x : MrcVarIdx K → ℝ} (hχ : ∀ k, 0 < mrcChi x k) :
    fderiv ℝ (mrcSurrogateNLP K L M α w ε Rreq E (mrcChi x)).obj x =
      fderiv ℝ (mrcProblem20NLP K L M α w ε Rreq E).obj x := by
  change fderiv ℝ (fun y ↦ -mrcSurrogateFullObj K L w ε (mrcChi x) (mrcChi y)) x =
    fderiv ℝ (fun y ↦ -weightedSumAuxObj K L w ε (mrcChi y)) x
  rw [(hasFDerivAt_neg_mrcSurrogateFullObj_self (L := L) hχ).fderiv,
    (hasFDerivAt_neg_weightedSumAuxObj (L := L) hχ).fderiv]

/-- Exact equality of objective Fréchet derivatives for Problem `(26)` and reduced surrogate `(35)`
at self-anchor `χTilde = mrcChi x`. -/
theorem hasFDerivAt_mrcSurrogateObj_eq_problem20 {K L M : ℕ} (α w ε Rreq E : Fin K → ℝ)
    {x : MrcVarIdx K → ℝ} (hχ : ∀ k, 0 < mrcChi x k) :
    fderiv ℝ (mrcSurrogateReducedNLP K L M α w ε Rreq E (mrcChi x)).obj x =
      fderiv ℝ (mrcProblem20NLP K L M α w ε Rreq E).obj x := by
  change fderiv ℝ (fun y ↦ -mrcSurrogateObj K L w ε (mrcChi x) (mrcChi y)) x =
    fderiv ℝ (fun y ↦ -weightedSumAuxObj K L w ε (mrcChi y)) x
  rw [(hasFDerivAt_neg_mrcSurrogateObj_self (L := L) hχ).fderiv,
    (hasFDerivAt_neg_weightedSumAuxObj (L := L) hχ).fderiv]

/-- **KKT equivalence (`:541-543`)**: a point `x` with multipliers `(μ, lam)` is a KKT point of
surrogate subproblem `(34)–(35)` (`mrcSurrogateNLP`) anchored at `mrcChi x` if and only if it is
a KKT point of Problem `(26)` (`mrcProblem20NLP`) with the exact same multipliers. -/
theorem isKKTPoint_mrcSubproblem_self_iff_problem20 {K L M : ℕ} (hKL : K < L)
    (α w ε Rreq E : Fin K → ℝ) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) (x : MrcVarIdx K → ℝ) (μ : Empty → ℝ)
    (lam : MrcProblem20IneqIdx K → ℝ) :
    (mrcSurrogateNLP K L M α w ε Rreq E (mrcChi x)).IsKKTPoint x μ lam ↔
      (mrcProblem20NLP K L M α w ε Rreq E).IsKKTPoint x μ lam := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff,
    Optimization.NonlinearProgram.isKKTPoint_iff,
    mrcSurrogateNLP_isFeasible_iff, mrcProblem20NLP_isFeasible_iff]
  refine and_congr_right fun hfeas ↦ ?_
  have hχ := problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas
  have hfderiv := hasFDerivAt_mrcSurrogateFullObj_eq_problem20 (L := L) (M := M) α w ε Rreq E hχ
  dsimp only [mrcSurrogateNLP, mrcProblem20NLP]
  dsimp only [mrcSurrogateNLP, mrcProblem20NLP] at hfderiv
  rw [hfderiv]

/-- **KKT equivalence (`:541-543`, constant-omitted Problem `(35)`)**: a point `x` with multipliers
`(μ, lam)` is a KKT point of `mrcSurrogateReducedNLP` anchored at `mrcChi x` if and only if it is
a KKT point of Problem `(26)` (`mrcProblem20NLP`) with the exact same multipliers. -/
theorem isKKTPoint_mrcSurrogateReduced_self_iff_problem20 {K L M : ℕ} (hKL : K < L)
    (α w ε Rreq E : Fin K → ℝ) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) (x : MrcVarIdx K → ℝ) (μ : Empty → ℝ)
    (lam : MrcProblem20IneqIdx K → ℝ) :
    (mrcSurrogateReducedNLP K L M α w ε Rreq E (mrcChi x)).IsKKTPoint x μ lam ↔
      (mrcProblem20NLP K L M α w ε Rreq E).IsKKTPoint x μ lam := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff,
    Optimization.NonlinearProgram.isKKTPoint_iff,
    mrcSurrogateReducedNLP_isFeasible_iff, mrcProblem20NLP_isFeasible_iff]
  refine and_congr_right fun hfeas ↦ ?_
  have hχ := problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas
  have hfderiv := hasFDerivAt_mrcSurrogateObj_eq_problem20 (L := L) (M := M) α w ε Rreq E hχ
  dsimp only [mrcSurrogateReducedNLP, mrcProblem20NLP]
  dsimp only [mrcSurrogateReducedNLP, mrcProblem20NLP] at hfderiv
  rw [hfderiv]

/-! ### 3. Feasible-Set Compactness and Cluster-Point Surrogate Optimality -/

/-- Feasible set of Problem `(26)` on `MrcVarIdx K → ℝ`. -/
def mrcProblem20FeasibleSet (K L M : ℕ) (α ε Rreq E : Fin K → ℝ) : Set (MrcVarIdx K → ℝ) :=
  {x | Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E (mrcChi x) (mrcPilotP x) (mrcPayloadP x)}

/-- Definitional unfolding of `mrcProblem20FeasibleSet`. -/
theorem mrcProblem20FeasibleSet_def (K L M : ℕ) (α ε Rreq E : Fin K → ℝ) :
    mrcProblem20FeasibleSet K L M α ε Rreq E =
      {x | Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi x) (mrcPilotP x) (mrcPayloadP x)} := by rfl

/-- Membership characterization for `mrcProblem20FeasibleSet`. -/
@[simp] theorem mem_mrcProblem20FeasibleSet_iff (K L M : ℕ) (α ε Rreq E : Fin K → ℝ)
    (x : MrcVarIdx K → ℝ) :
    x ∈ mrcProblem20FeasibleSet K L M α ε Rreq E ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi x) (mrcPilotP x) (mrcPayloadP x) := by rfl

/-- `(mrcProblem20NLP ...).feasibleSet` equals `mrcProblem20FeasibleSet`. -/
theorem mrcProblem20NLP_feasibleSet_eq (K L M : ℕ) (α w ε Rreq E : Fin K → ℝ) :
    (mrcProblem20NLP K L M α w ε Rreq E).feasibleSet =
      mrcProblem20FeasibleSet K L M α ε Rreq E := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, mrcProblem20NLP_isFeasible_iff,
    mem_mrcProblem20FeasibleSet_iff]

/-- `(mrcSurrogateNLP ... χTilde).feasibleSet` equals `mrcProblem20FeasibleSet`. -/
theorem mrcSurrogateNLP_feasibleSet_eq (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ) :
    (mrcSurrogateNLP K L M α w ε Rreq E χTilde).feasibleSet =
      mrcProblem20FeasibleSet K L M α ε Rreq E := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, mrcSurrogateNLP_isFeasible_iff,
    mem_mrcProblem20FeasibleSet_iff]

/-- LICQ invariance between `mrcSurrogateNLP` and `mrcProblem20NLP`. -/
theorem mrcSurrogateNLP_hasLICQ_iff (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ)
    (x : MrcVarIdx K → ℝ) :
    (mrcSurrogateNLP K L M α w ε Rreq E χTilde).HasLICQ x ↔
      (mrcProblem20NLP K L M α w ε Rreq E).HasLICQ x := by rfl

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

private lemma continuousOn_mrcPilotEstVar {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (i : Fin K) :
    ContinuousOn (fun x : MrcVarIdx K → ℝ ↦ pilotEstVar (α i) K (mrcPilotP x i))
      {x | (∀ j, 0 ≤ mrcPilotP x j) ∧ (∀ j, 0 ≤ mrcPayloadP x j)} := by
  have heq : (fun x : MrcVarIdx K → ℝ ↦ pilotEstVar (α i) K (mrcPilotP x i)) =
      fun x ↦ α i ^ 2 * (K : ℝ) * x (.inr (.inl i)) /
        (α i * (K : ℝ) * x (.inr (.inl i)) + 1) :=
    funext fun x ↦ by rw [pilotEstVar_def, mrcPilotP_apply]
  rw [heq]
  have hx : Continuous fun x : MrcVarIdx K → ℝ ↦ x (.inr (.inl i)) :=
    continuous_apply (.inr (.inl i) : MrcVarIdx K)
  refine (continuousOn_const.mul hx.continuousOn).div₀
    ((continuousOn_const.mul hx.continuousOn).add continuousOn_const) fun x hxp ↦ ?_
  have := hα i; have := hxp.1 i; rw [mrcPilotP_apply] at this; positivity

private lemma continuousOn_mrcPilotErrVar {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (i : Fin K) :
    ContinuousOn (fun x : MrcVarIdx K → ℝ ↦ pilotErrVar (α i) K (mrcPilotP x i))
      {x | (∀ j, 0 ≤ mrcPilotP x j) ∧ (∀ j, 0 ≤ mrcPayloadP x j)} := by
  have heq : (fun x : MrcVarIdx K → ℝ ↦ pilotErrVar (α i) K (mrcPilotP x i)) =
      fun x ↦ α i / (α i * (K : ℝ) * x (.inr (.inl i)) + 1) :=
    funext fun x ↦ by rw [pilotErrVar_def, mrcPilotP_apply]
  rw [heq]
  have hx : Continuous fun x : MrcVarIdx K → ℝ ↦ x (.inr (.inl i)) :=
    continuous_apply (.inr (.inl i) : MrcVarIdx K)
  refine continuousOn_const.div₀
    ((continuousOn_const.mul hx.continuousOn).add continuousOn_const) fun x hxp ↦ ?_
  have := hα i; have := hxp.1 i; rw [mrcPilotP_apply] at this; positivity

private lemma continuousOn_mrcEffSinr {K M : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (k : Fin K) :
    ContinuousOn (fun x : MrcVarIdx K → ℝ ↦ mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k)
      {x | (∀ j, 0 ≤ mrcPilotP x j) ∧ (∀ j, 0 ≤ mrcPayloadP x j)} := by
  have heq :
      (fun x : MrcVarIdx K → ℝ ↦ mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k) =
      fun x ↦ mrcPayloadP x k * ((M : ℝ) - 1) * pilotEstVar (α k) K (mrcPilotP x k) /
        ((∑ i ∈ Finset.univ.erase k, mrcPayloadP x i * pilotEstVar (α i) K (mrcPilotP x i)) +
          (∑ i : Fin K, mrcPayloadP x i * pilotErrVar (α i) K (mrcPilotP x i)) + 1) :=
    funext fun x ↦ mrcEffSinr_def K M α (mrcPilotP x) (mrcPayloadP x) k
  rw [heq]
  have hpD : ∀ i, Continuous fun x : MrcVarIdx K → ℝ ↦ mrcPayloadP x i := fun i ↦ by
    simpa only [mrcPayloadP_def] using continuous_apply (Sum.inr (Sum.inr i) : MrcVarIdx K)
  have hnum : ContinuousOn (fun x : MrcVarIdx K → ℝ ↦
      mrcPayloadP x k * ((M : ℝ) - 1) * pilotEstVar (α k) K (mrcPilotP x k))
      {x | (∀ j, 0 ≤ mrcPilotP x j) ∧ (∀ j, 0 ≤ mrcPayloadP x j)} :=
    ((hpD k).continuousOn.mul continuousOn_const).mul (continuousOn_mrcPilotEstVar hα k)
  have hden1 : ContinuousOn (fun x : MrcVarIdx K → ℝ ↦
      ∑ i ∈ Finset.univ.erase k, mrcPayloadP x i * pilotEstVar (α i) K (mrcPilotP x i))
      {x | (∀ j, 0 ≤ mrcPilotP x j) ∧ (∀ j, 0 ≤ mrcPayloadP x j)} :=
    continuousOn_finset_sum_real (Finset.univ.erase k) fun i _ ↦
      (hpD i).continuousOn.mul (continuousOn_mrcPilotEstVar hα i)
  have hden2 : ContinuousOn (fun x : MrcVarIdx K → ℝ ↦
      ∑ i : Fin K, mrcPayloadP x i * pilotErrVar (α i) K (mrcPilotP x i))
      {x | (∀ j, 0 ≤ mrcPilotP x j) ∧ (∀ j, 0 ≤ mrcPayloadP x j)} :=
    continuousOn_finset_sum_real Finset.univ fun i _ ↦
      (hpD i).continuousOn.mul (continuousOn_mrcPilotErrVar hα i)
  exact hnum.div₀ ((hden1.add hden2).add continuousOn_const) fun x hx ↦
    (lt_of_lt_of_le zero_lt_one (mrcEffSinr_denom_ge_one hα hx.1 hx.2 k)).ne'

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

private lemma continuousAt_logOneAddApprox_anchor {t₀ : ℝ} (ht₀ : 0 < t₀) (y : ℝ) :
    ContinuousAt (fun t : ℝ ↦ logOneAddApprox t y) t₀ := by
  have heq : (fun t : ℝ ↦ logOneAddApprox t y) = fun t ↦
      (t / (1 + t)) * Real.log y + (Real.log (1 + t) - (t / (1 + t)) * Real.log t) :=
    funext fun t ↦ by
      rw [logOneAddApprox_def, logOneAddApproxCoeff_def, logOneAddApproxConst_def]
  rw [heq]
  have hdiv : ContinuousAt (fun t : ℝ ↦ t / (1 + t)) t₀ :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id)
      (by change 1 + t₀ ≠ 0; linarith)
  have hlog1 : ContinuousAt (fun t : ℝ ↦ Real.log (1 + t)) t₀ :=
    (continuousAt_const.add continuousAt_id).log (by change 1 + t₀ ≠ 0; linarith)
  have hlog0 : ContinuousAt (fun t : ℝ ↦ Real.log t) t₀ := continuousAt_id.log ht₀.ne'
  exact (hdiv.mul continuousAt_const).add (hlog1.sub (hdiv.mul hlog0))

private lemma continuousAt_sqrtDispersionLogApprox_anchor {t₀ : ℝ} (ht₀ : 0 < t₀) (y : ℝ) :
    ContinuousAt (fun t : ℝ ↦ sqrtDispersionLogApprox t y) t₀ := by
  have heq1 : sqrtDispersionApproxCoeff = fun t ↦
      t / Real.sqrt (t ^ 2 + 2 * t) - t * Real.sqrt (t ^ 2 + 2 * t) / (1 + t) ^ 2 :=
    funext sqrtDispersionApproxCoeff_def
  have hsq : ContinuousAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 2 * t)) t₀ :=
    Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_id.pow 2).add (continuousAt_const.mul continuousAt_id))
  have hsq_ne : Real.sqrt (t₀ ^ 2 + 2 * t₀) ≠ 0 := by positivity
  have h1t_ne : (1 + t₀) ^ 2 ≠ 0 := by positivity
  have hcoeff : ContinuousAt sqrtDispersionApproxCoeff t₀ := by
    rw [heq1]
    exact (continuousAt_id.div hsq hsq_ne).sub
      ((continuousAt_id.mul hsq).div ((continuousAt_const.add continuousAt_id).pow 2) h1t_ne)
  have hG : ContinuousAt sqrtDispersion t₀ := by
    have heqG : sqrtDispersion = fun t ↦ Real.sqrt (1 - ((1 + t) ^ 2)⁻¹) :=
      funext fun t ↦ by rw [sqrtDispersion_def, channelDispersion_def]
    rw [heqG]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub
      (((continuousAt_const.add continuousAt_id).pow 2).inv₀
        (by change (1 + t₀) ^ 2 ≠ 0; positivity)))
  have heq : (fun t : ℝ ↦ sqrtDispersionLogApprox t y) = fun t ↦
      sqrtDispersionApproxCoeff t * Real.log y +
        (sqrtDispersion t - sqrtDispersionApproxCoeff t * Real.log t) :=
    funext fun t ↦ by rw [sqrtDispersionLogApprox_def, sqrtDispersionApproxConst_def]
  rw [heq]
  exact (hcoeff.mul continuousAt_const).add
    (hG.sub (hcoeff.mul (continuousAt_id.log ht₀.ne')))

private lemma continuousAt_mrcSurrogateFullObj_anchor {K L : ℕ} {w ε χTilde χ : Fin K → ℝ}
    (hχ : ∀ k, 0 < χTilde k) :
    ContinuousAt (fun t : Fin K → ℝ ↦ mrcSurrogateFullObj K L w ε t χ) χTilde := by
  have heq : (fun t : Fin K → ℝ ↦ mrcSurrogateFullObj K L w ε t χ) = fun t ↦
      ∑ k : Fin K, scaledWeight K L (w k) *
        (logOneAddApprox (t k) (χ k) -
          penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (t k) (χ k)) :=
    funext fun t ↦ mrcSurrogateFullObj_def K L w ε t χ
  rw [heq]
  refine continuousAt_finset_sum_real Finset.univ fun k _ ↦ ContinuousAt.mul continuousAt_const ?_
  have hk : ContinuousAt (fun t : Fin K → ℝ ↦ t k) χTilde := (continuous_apply k).continuousAt
  exact ((continuousAt_logOneAddApprox_anchor (hχ k) (χ k)).comp_of_eq hk rfl).sub
    (continuousAt_const.mul
      ((continuousAt_sqrtDispersionLogApprox_anchor (hχ k) (χ k)).comp_of_eq hk rfl))

/-- Compactness of `mrcProblem20FeasibleSet` (`Massive_MIMO_URLLC.tex:541-543`): the feasible
region of Problem `(26)` for MRC is a closed bounded subset of `MrcVarIdx K → ℝ`. -/
theorem isCompact_mrcProblem20FeasibleSet {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hM : 1 ≤ M)
    {α ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    IsCompact (mrcProblem20FeasibleSet K L M α ε Rreq E) := by
  let B : Set (MrcVarIdx K → ℝ) := Set.pi Set.univ fun v ↦ match v with
    | .inl k => Set.Icc (reqSinrThreshold K L (ε k) (Rreq k))
        (((M : ℝ) - 1) * α k * (E k / ((L : ℝ) - (K : ℝ))))
    | .inr (.inl k) => Set.Icc 0 (E k / (K : ℝ))
    | .inr (.inr k) => Set.Icc 0 (E k / ((L : ℝ) - (K : ℝ)))
  have hB : IsCompact B := isCompact_univ_pi fun v ↦ by
    rcases v with k | (k | k) <;> exact isCompact_Icc
  have hSub : mrcProblem20FeasibleSet K L M α ε Rreq E ⊆ B := by
    intro x hx
    rw [mem_mrcProblem20FeasibleSet_iff, problem20Feasible_iff] at hx
    obtain ⟨hbud, hsinr, hth⟩ := hx
    obtain ⟨hpP0, hpD0, _⟩ := (energyBudgetFeasible_iff K L E (mrcPilotP x) (mrcPayloadP x)).mp hbud
    rintro (k | (k | k)) _
    · simp only [← mrcChi_apply x k]
      exact ⟨hth k, (hsinr k).trans (mrcEffSinr_le_of_energyBudgetFeasible hKL hM hα hbud k)⟩
    · simp only [← mrcPilotP_apply x k]
      exact ⟨hpP0 k, pilotPower_le_of_energyBudgetFeasible hK hKL hbud k⟩
    · simp only [← mrcPayloadP_apply x k]
      exact ⟨hpD0 k, payloadPower_le_of_energyBudgetFeasible hKL hbud k⟩
  have hBnonneg : ∀ x ∈ B, (∀ j, 0 ≤ mrcPilotP x j) ∧ (∀ j, 0 ≤ mrcPayloadP x j) := fun x hx ↦
    ⟨fun j ↦ by simpa only [mrcPilotP_apply] using (hx (.inr (.inl j)) trivial).1,
     fun j ↦ by simpa only [mrcPayloadP_apply] using (hx (.inr (.inr j)) trivial).1⟩
  have hSinrClosed : ∀ k : Fin K, IsClosed
      (B ∩ (fun x : MrcVarIdx K → ℝ ↦
        mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k - mrcChi x k) ⁻¹' Set.Ici 0) := fun k ↦ by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hB.isClosed isClosed_Ici
    have hcont1 := (continuousOn_mrcEffSinr (M := M) hα k).mono hBnonneg
    have hcont2 : ContinuousOn (fun x : MrcVarIdx K → ℝ ↦ mrcChi x k) B := by
      simpa only [mrcChi_def] using (continuous_apply (Sum.inl k : MrcVarIdx K)).continuousOn
    exact hcont1.sub hcont2
  have hClosed : IsClosed (mrcProblem20FeasibleSet K L M α ε Rreq E) := by
    let Ssinr := ⋂ k : Fin K, (B ∩ (fun x : MrcVarIdx K → ℝ ↦
      mrcEffSinr K M α (mrcPilotP x) (mrcPayloadP x) k - mrcChi x k) ⁻¹' Set.Ici 0)
    let Sth := ⋂ k : Fin K, (fun x : MrcVarIdx K → ℝ ↦
      mrcChi x k - reqSinrThreshold K L (ε k) (Rreq k)) ⁻¹' Set.Ici 0
    let SpP := ⋂ k : Fin K, (fun x : MrcVarIdx K → ℝ ↦ mrcPilotP x k) ⁻¹' Set.Ici 0
    let SpD := ⋂ k : Fin K, (fun x : MrcVarIdx K → ℝ ↦ mrcPayloadP x k) ⁻¹' Set.Ici 0
    let Sbud := ⋂ k : Fin K, (fun x : MrcVarIdx K → ℝ ↦
      (K : ℝ) * mrcPilotP x k + ((L : ℝ) - (K : ℝ)) * mrcPayloadP x k) ⁻¹' Set.Iic (E k)
    have hEq : mrcProblem20FeasibleSet K L M α ε Rreq E =
        Ssinr ∩ (Sth ∩ (SpP ∩ (SpD ∩ Sbud))) := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hxB := hSub hx
        rw [mem_mrcProblem20FeasibleSet_iff, problem20Feasible_iff,
          energyBudgetFeasible_iff] at hx
        obtain ⟨⟨hpP, hpD, hbud⟩, hsinr, hth⟩ := hx
        refine ⟨Set.mem_iInter.mpr fun k ↦ ⟨hxB, sub_nonneg.mpr (hsinr k)⟩,
          Set.mem_iInter.mpr fun k ↦ sub_nonneg.mpr (hth k),
          Set.mem_iInter.mpr hpP, Set.mem_iInter.mpr hpD, Set.mem_iInter.mpr hbud⟩
      · rcases hx with ⟨h1, h2, h3, h4, h5⟩
        rw [mem_mrcProblem20FeasibleSet_iff, problem20Feasible_iff, energyBudgetFeasible_iff]
        exact ⟨⟨Set.mem_iInter.mp h3, Set.mem_iInter.mp h4, Set.mem_iInter.mp h5⟩,
          fun k ↦ sub_nonneg.mp (Set.mem_iInter.mp h1 k).2,
          fun k ↦ sub_nonneg.mp (Set.mem_iInter.mp h2 k)⟩
    have hcontChi : ∀ k : Fin K, Continuous fun x : MrcVarIdx K → ℝ ↦ mrcChi x k := fun k ↦ by
      simpa only [mrcChi_def] using continuous_apply (Sum.inl k : MrcVarIdx K)
    have hcontP : ∀ k : Fin K, Continuous fun x : MrcVarIdx K → ℝ ↦ mrcPilotP x k := fun k ↦ by
      simpa only [mrcPilotP_def] using continuous_apply (Sum.inr (Sum.inl k) : MrcVarIdx K)
    have hcontD : ∀ k : Fin K, Continuous fun x : MrcVarIdx K → ℝ ↦ mrcPayloadP x k := fun k ↦ by
      simpa only [mrcPayloadP_def] using continuous_apply (Sum.inr (Sum.inr k) : MrcVarIdx K)
    rw [hEq]
    refine (isClosed_iInter hSinrClosed).inter ((isClosed_iInter fun k ↦ isClosed_Ici.preimage
      ((hcontChi k).sub continuous_const)).inter
      ((isClosed_iInter fun k ↦ isClosed_Ici.preimage (hcontP k)).inter
      ((isClosed_iInter fun k ↦ isClosed_Ici.preimage (hcontD k)).inter
      (isClosed_iInter fun k ↦ isClosed_Iic.preimage
        ((continuous_const.mul (hcontP k)).add (continuous_const.mul (hcontD k)))))))
  exact hB.of_isClosed_subset hClosed hSub

/-- **Cluster-point feasibility and objective limit of Algorithm 1**: every cluster point `xStar`
of `MrcAlgIterates` is feasible for Problem `(26)` and Problem `(24)`, and achieves the limiting
objective value `Lstar` of `weightedSumAuxObj K L w ε (χ n)`. -/
theorem mrcAlgIterates_clusterPt_feasible {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    {xStar : MrcVarIdx K → ℝ}
    (hclust : MapClusterPt xStar atTop fun n ↦ mrcPack (χ n) (pP n) (pD n)) :
    Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcChi xStar) (mrcPilotP xStar) (mrcPayloadP xStar) ∧
      Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E
        (mrcPilotP xStar) (mrcPayloadP xStar) ∧
      Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop
        (𝓝 (weightedSumAuxObj K L w ε (mrcChi xStar))) := by
  have hcomp : IsCompact (mrcProblem20FeasibleSet K L M α ε Rreq E) :=
    isCompact_mrcProblem20FeasibleSet hK hKL (le_trans (by norm_num) hM) hα
  have hxStar : xStar ∈ mrcProblem20FeasibleSet K L M α ε Rreq E :=
    hcomp.isClosed.mem_of_mapClusterPt hclust (Eventually.of_forall fun n ↦ by
      simpa only [mem_mrcProblem20FeasibleSet_iff, mrcChi_mrcPack, mrcPilotP_mrcPack,
        mrcPayloadP_mrcPack] using mrcAlgIterates_problem20Feasible halg n)
  rw [mem_mrcProblem20FeasibleSet_iff] at hxStar
  have h17 := problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR hxStar
  obtain ⟨Lstar, htend, _, _⟩ := mrcAlgIterates_obj_tendsto hw hThresh halg
  have hχPos := problem20Feasible_chi_pos hKL hε0 hεHalf hR hxStar
  have hcontChi : Continuous (mrcChi (K := K)) := continuous_pi fun k ↦ by
    simpa only [mrcChi_def] using continuous_apply (Sum.inl k : MrcVarIdx K)
  have hclustχ : MapClusterPt (mrcChi xStar) atTop χ := by
    simpa [Function.comp_def] using hclust.continuousAt_comp hcontChi.continuousAt
  have hclObj : MapClusterPt (weightedSumAuxObj K L w ε (mrcChi xStar)) atTop
      (fun n ↦ weightedSumAuxObj K L w ε (χ n)) :=
    hclustχ.continuousAt_comp (continuousAt_weightedSumAuxObj hχPos)
  have hL_eq : weightedSumAuxObj K L w ε (mrcChi xStar) = Lstar :=
    eq_of_nhds_neBot (hclObj.clusterPt.mono htend)
  exact ⟨hxStar, h17, hL_eq.symm ▸ htend⟩

/-- **Iterate subsequence convergence of Algorithm 1**: every `MrcAlgIterates` sequence admits a
convergent subsequence converging to a cluster point `xStar` feasible for Problems `(26)` and `(24)`
and attaining the limiting objective value. -/
theorem mrcAlgIterates_exists_subseq_tendsto {K L M : ℕ} {hK : 0 < K} {hKL : K < L} {hM : 2 ≤ M}
    {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD) :
    ∃ (xStar : MrcVarIdx K → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun m ↦ mrcPack (χ (φ m)) (pP (φ m)) (pD (φ m))) atTop (𝓝 xStar) ∧
        Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E
          (mrcChi xStar) (mrcPilotP xStar) (mrcPayloadP xStar) ∧
        Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E
          (mrcPilotP xStar) (mrcPayloadP xStar) ∧
        Tendsto (fun n ↦ weightedSumAuxObj K L w ε (χ n)) atTop
          (𝓝 (weightedSumAuxObj K L w ε (mrcChi xStar))) := by
  have hcomp : IsCompact (mrcProblem20FeasibleSet K L M α ε Rreq E) :=
    isCompact_mrcProblem20FeasibleSet hK hKL (le_trans (by norm_num) hM) hα
  obtain ⟨xStar, _, φ, hmono, htend⟩ := hcomp.tendsto_subseq
    (x := fun n ↦ mrcPack (χ n) (pP n) (pD n)) fun n ↦ by
      simpa only [mem_mrcProblem20FeasibleSet_iff, mrcChi_mrcPack, mrcPilotP_mrcPack,
        mrcPayloadP_mrcPack] using mrcAlgIterates_problem20Feasible halg n
  have hcl : MapClusterPt xStar atTop fun n ↦ mrcPack (χ n) (pP n) (pD n) :=
    htend.mapClusterPt.of_comp hmono.tendsto_atTop
  obtain ⟨h20, h17, hobj⟩ := mrcAlgIterates_clusterPt_feasible hw hThresh halg hcl
  exact ⟨xStar, φ, hmono, htend, h20, h17, hobj⟩

/-- **Surrogate global optimality at any cluster point**: every cluster point `xStar` of
`MrcAlgIterates` globally minimizes the self-anchored surrogate objective
`(mrcSurrogateNLP K L M α w ε Rreq E (mrcChi xStar)).obj` over
`(mrcProblem20NLP K L M α w ε Rreq E).feasibleSet`. -/
theorem mrcAlgIterates_clusterPt_isMinOn_surrogate {K L M : ℕ} {hK : 0 < K} {hKL : K < L}
    {hM : 2 ≤ M} {α w ε Rreq E : Fin K → ℝ} {hα : ∀ k, 0 < α k} {hE : ∀ k, 0 < E k}
    {hε0 : ∀ k, 0 < ε k} {hεHalf : ∀ k, ε k < 1 / 2} {hR : ∀ k, 0 < Rreq k}
    (hw : ∀ k, 0 < w k)
    (hThresh : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L (ε k) (Rreq k))
    {χ pP pD : ℕ → Fin K → ℝ}
    (halg : MrcAlgIterates K L M hK hKL hM α w ε Rreq E hα hE hε0 hεHalf hR χ pP pD)
    {xStar : MrcVarIdx K → ℝ}
    (hclust : MapClusterPt xStar atTop fun n ↦ mrcPack (χ n) (pP n) (pD n)) :
    IsMinOn (mrcSurrogateNLP K L M α w ε Rreq E (mrcChi xStar)).obj
      (mrcProblem20NLP K L M α w ε Rreq E).feasibleSet xStar := by
  obtain ⟨hxStar, _, htendObj⟩ := mrcAlgIterates_clusterPt_feasible hw hThresh halg hclust
  obtain ⟨Lstar, htend', hleL, _⟩ := mrcAlgIterates_obj_tendsto hw hThresh halg
  have hL_eq : weightedSumAuxObj K L w ε (mrcChi xStar) = Lstar :=
    tendsto_nhds_unique htendObj htend'
  have hχPos := problem20Feasible_chi_pos hKL hε0 hεHalf hR hxStar
  have hcontChi : Continuous (mrcChi (K := K)) := continuous_pi fun k ↦ by
    simpa only [mrcChi_def] using continuous_apply (Sum.inl k : MrcVarIdx K)
  have hclustχ : MapClusterPt (mrcChi xStar) atTop χ := by
    simpa [Function.comp_def] using hclust.continuousAt_comp hcontChi.continuousAt
  intro y hy
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, mrcProblem20NLP_isFeasible_iff] at hy
  have hbd : ∀ n : ℕ,
      mrcSurrogateFullObj K L w ε (χ n) (mrcChi y) ≤ Lstar := fun n ↦ by
    have hopt := ((mrcAlgIterates_iff K L M hK hKL hM α w ε Rreq E
      hα hE hε0 hεHalf hR χ pP pD).mp halg).2 n
    have hmax := ((mrcSubproblemGP_isPrimalOpt_iff (w := w) (χTilde := χ n)
      (χ := χ (n + 1)) (pP := pP (n + 1)) (pD := pD (n + 1))
      hK hKL hM hα hE hε0 hεHalf hR).mp hopt).2
    have h1 := (mrcSurrogateFullObj_le_iff_mrcSurrogateObj_le K L w ε (χ n) (mrcChi y)
      (χ (n + 1))).mpr (hmax (mrcChi y) (mrcPilotP y) (mrcPayloadP y) hy)
    have hn_feas := (problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E
      (χ n) (pP n) (pD n)).mp (mrcAlgIterates_problem20Feasible halg n)
    have hnext_feas := (problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E
      (χ (n + 1)) (pP (n + 1)) (pD (n + 1))).mp (mrcAlgIterates_problem20Feasible halg (n + 1))
    have h2 : mrcSurrogateFullObj K L w ε (χ n) (χ (n + 1)) ≤
        weightedSumAuxObj K L w ε (χ (n + 1)) := by
      rw [mrcSurrogateFullObj_def]
      exact weightedSumAuxObj_ge_surrogate hKL hw hε0 hεHalf
        (fun k ↦ (hThresh k).trans (hn_feas.2.2 k))
        (fun k ↦ (hThresh k).trans (hnext_feas.2.2 k))
    exact h1.trans (h2.trans (hleL (n + 1)))
  have hclG : MapClusterPt (mrcSurrogateFullObj K L w ε (mrcChi xStar) (mrcChi y)) atTop
      (fun n ↦ mrcSurrogateFullObj K L w ε (χ n) (mrcChi y)) :=
    hclustχ.continuousAt_comp (continuousAt_mrcSurrogateFullObj_anchor hχPos)
  have hlim_le : mrcSurrogateFullObj K L w ε (mrcChi xStar) (mrcChi y) ≤ Lstar :=
    isClosed_Iic.mem_of_mapClusterPt hclG (Eventually.of_forall hbd)
  change -mrcSurrogateFullObj K L w ε (mrcChi xStar) (mrcChi xStar) ≤
    -mrcSurrogateFullObj K L w ε (mrcChi xStar) (mrcChi y)
  rw [mrcSurrogateFullObj_self, hL_eq]
  exact neg_le_neg hlim_le

end Papers.arxiv_1912_12438

end
