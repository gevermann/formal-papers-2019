module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. V. Castelani, R. Lopes, W. V. I.
   Shirabayashi, F. N. C. Sobral, "A robust method based on LOVO functions for solving least
   squares problems", arXiv:1911.13078, https://arxiv.org/abs/1911.13078. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_13078.Convergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# RAFF Voting System, Adaptive Tolerance, Parametric Models, and Adjustment Error

Formalization of the Robust Algebraic Fitting Function (RAFF) voting system, global-minimizer
preprocessing elimination, similarity matrix, adaptive threshold formula, parametric test models,
relative adjustment error, and `LM-LOVO` stopping criterion from Sections 3–4 of
Castelani–Lopes–Shirabayashi–Sobral (`arXiv:1911.13078`).

## Main declarations

- **Section 3 monotonicity & elimination**:
  `Papers.arxiv_1911_13078.lovoLeastSquaresObj_mono`,
  `Papers.arxiv_1911_13078.lovoLeastSquaresObj_le_of_isMinOn`,
  `Papers.arxiv_1911_13078.not_isMinOn_of_lovoLeastSquaresObj_gt`.
- **Algorithm 2 preprocessing & similarity matrix**:
  `Papers.arxiv_1911_13078.raffElimFirstPass`, `Papers.arxiv_1911_13078.raffSurviveFirst`,
  `Papers.arxiv_1911_13078.raffBestBeforePmax`, `Papers.arxiv_1911_13078.raffElimPmax`,
  `Papers.arxiv_1911_13078.raffSurvives`, `Papers.arxiv_1911_13078.raffEliminated`,
  `Papers.arxiv_1911_13078.raffSimilarity`.
- **Adaptive tolerance & voting**:
  `Papers.arxiv_1911_13078.raffLowerTriPairs`, `Papers.arxiv_1911_13078.raffAdaptiveTol`,
  `Papers.arxiv_1911_13078.raffAdaptiveTol_nonneg`, `Papers.arxiv_1911_13078.raffVoteCount`,
  `Papers.arxiv_1911_13078.raffSelect`, `Papers.arxiv_1911_13078.raffSelect_spec`,
  `Papers.arxiv_1911_13078.raffSelect_eq_pMax_of_nonpos`,
  `Papers.arxiv_1911_13078.raffSelect_eq_pMax_of_large`,
  `Papers.arxiv_1911_13078.raffSelect_eq_pMax_of_small`,
  `Papers.arxiv_1911_13078.raffSelectedSol`.
- **Section 4 models, adjustment error, stopping criterion & witness**:
  `Papers.arxiv_1911_13078.linearModel`, `Papers.arxiv_1911_13078.cubicModel`,
  `Papers.arxiv_1911_13078.expModel`, `Papers.arxiv_1911_13078.logisticModel`,
  `Papers.arxiv_1911_13078.circleModel`, `Papers.arxiv_1911_13078.adjustmentError`,
  `Papers.arxiv_1911_13078.relAdjustmentError`,
  `Papers.arxiv_1911_13078.IsLMLOVOSuccessful`,
  `Papers.arxiv_1911_13078.isLMLOVOSuccessful_of_canonicalLMLOVOStopped`,
  `Papers.arxiv_1911_13078.exists_isLMLOVOSuccessful_of_pos_tol`,
  `Papers.arxiv_1911_13078.isWeaklyCritical_of_isLMLOVOSuccessful`,
  `Papers.arxiv_1911_13078.isLMLOVOSuccessful_zero_iff_isWeaklyCritical`,
  `Papers.arxiv_1911_13078.raff_voting_witness`.

## Source correspondence

- `clss.tex`:
  - Section 3 (, lines 554–561): global-minimizer monotonicity and elimination.
  - Algorithm 2 (, lines 573–611) and Section 4 (, lines
    744–790, `\eqref{impl:tvs}`): preprocessing passes, similarity matrix, adaptive tolerance,
    voting count, argmax tie-breaking, and extreme-tolerance selection.
  - Section 4 (, lines 673–679, `\eqref{impl:success}`): `LM-LOVO` stopping
    criterion (`IsLMLOVOSuccessful`), finite termination at positive tolerance, and equivalence
    with weak criticality at zero tolerance.
  - Section 4 (, , ,
    lines 688, 799–805, 1158–1172, 1265, `\eqref{eq:adjerror}`): parametric models and relative
    adjustment error.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1911_13078

/-! ### 1. Section 3 Monotonicity and Global-Minimizer Elimination -/

section GlobalMinElimination

variable {n r : ℕ}

/-- Monotonicity of the LOVO least-squares objective `S_p(x)` with respect to `p`. -/
theorem lovoLeastSquaresObj_mono
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    {p q : ℕ} (hpq : p ≤ q) (x : EuclideanSpace ℝ (Fin n)) :
    lovoLeastSquaresObj F p x ≤ lovoLeastSquaresObj F q x := by
  rw [lovoLeastSquaresObj_def, lovoLeastSquaresObj_def]
  exact Optimization.lovoObj_mono_of_nonneg (fun i y ↦ residualSq_nonneg F i y) hpq x

/-- If `xP` is a global minimizer of `S_p`, then `S_p(xP) ≤ S_q(xQ)` whenever `p ≤ q`. -/
theorem lovoLeastSquaresObj_le_of_isMinOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p q : ℕ}
    {xP xQ : EuclideanSpace ℝ (Fin n)}
    (hxP : IsMinOn (lovoLeastSquaresObj F p) Set.univ xP) (hpq : p ≤ q) :
    lovoLeastSquaresObj F p xP ≤ lovoLeastSquaresObj F q xQ :=
  (hxP (Set.mem_univ xQ)).trans (lovoLeastSquaresObj_mono F hpq xQ)

/-- Global-minimizer elimination criterion: if `p ≤ q` and `S_q(xQ) < S_p(xP)`, then `xP` is not
a global minimizer of `S_p`. -/
theorem not_isMinOn_of_lovoLeastSquaresObj_gt
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p q : ℕ}
    {xP xQ : EuclideanSpace ℝ (Fin n)}
    (hpq : p ≤ q) (hgt : lovoLeastSquaresObj F q xQ < lovoLeastSquaresObj F p xP) :
    ¬ IsMinOn (lovoLeastSquaresObj F p) Set.univ xP := fun hxP ↦
  not_le_of_gt hgt (lovoLeastSquaresObj_le_of_isMinOn hxP hpq)

end GlobalMinElimination

/-! ### 2. Algorithm 2 Preprocessing, Similarity Matrix, and Adaptive Tolerance -/

section RaffPreprocessing

variable {n r : ℕ}

/-- First-pass preprocessing elimination test: eliminates `q` if it failed to converge or if some
converged `p ∈ (q, pMax]` achieves strictly smaller LOVO objective `S_p(sol p) < S_q(sol q)`. -/
noncomputable def raffElimFirstPass
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMax q : ℕ) : Bool := by
  classical
  exact decide (!converged q ∨ ∃ p ∈ Finset.Ioc q pMax,
    converged p = true ∧ lovoLeastSquaresObj F p (sol p) < lovoLeastSquaresObj F q (sol q))

/-- Characterization of first-pass elimination in `raffElimFirstPass`. -/
@[simp, grind =]
theorem raffElimFirstPass_eq_true_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMax q : ℕ) :
    raffElimFirstPass F sol converged pMax q = true ↔
      converged q = false ∨ ∃ p ∈ Finset.Ioc q pMax,
        converged p = true ∧
          lovoLeastSquaresObj F p (sol p) < lovoLeastSquaresObj F q (sol q) := by
  classical
  rw [raffElimFirstPass, decide_eq_true_eq]
  simp only [Bool.not_eq_true']

/-- Any converged candidate eliminated by `raffElimFirstPass` is not a global minimizer
of `S_q`. -/
theorem not_isMinOn_of_raffElimFirstPass
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMax q : ℕ}
    (hconv : converged q = true)
    (helim : raffElimFirstPass F sol converged pMax q = true) :
    ¬ IsMinOn (lovoLeastSquaresObj F q) Set.univ (sol q) := by
  rw [raffElimFirstPass_eq_true_iff] at helim
  rcases helim with hfalse | ⟨p, hp, _, hlt⟩
  · rw [hconv] at hfalse; cases hfalse
  · exact not_isMinOn_of_lovoLeastSquaresObj_gt (Finset.mem_Ioc.mp hp).1.le hlt

/-- Indices in `[pMin, pMax]` surviving the first preprocessing pass. -/
noncomputable def raffSurviveFirst
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax : ℕ) : Finset ℕ :=
  (Finset.Icc pMin pMax).filter fun q ↦ !raffElimFirstPass F sol converged pMax q

/-- Definitional formula for `raffSurviveFirst`. -/
theorem raffSurviveFirst_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax : ℕ) :
    raffSurviveFirst F sol converged pMin pMax =
      (Finset.Icc pMin pMax).filter fun q ↦ !raffElimFirstPass F sol converged pMax q := by rfl

/-- Membership characterization for `raffSurviveFirst`. -/
@[simp, grind =]
theorem mem_raffSurviveFirst_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMin pMax q : ℕ} :
    q ∈ raffSurviveFirst F sol converged pMin pMax ↔
      q ∈ Finset.Icc pMin pMax ∧ converged q = true ∧
        ∀ p ∈ Finset.Ioc q pMax, converged p = true →
          lovoLeastSquaresObj F q (sol q) ≤ lovoLeastSquaresObj F p (sol p) := by
  rw [raffSurviveFirst_def, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hnot⟩
    have hnottrue : ¬ raffElimFirstPass F sol converged pMax q = true :=
      fun h ↦ by simp [h] at hnot
    rw [raffElimFirstPass_eq_true_iff] at hnottrue
    push Not at hnottrue
    exact ⟨hq, Bool.eq_true_of_not_eq_false hnottrue.1, hnottrue.2⟩
  · rintro ⟨hq, hconv, hle⟩
    refine ⟨hq, ?_⟩
    rw [Bool.not_eq_true']
    by_contra htrue
    rcases (raffElimFirstPass_eq_true_iff F sol converged pMax q).mp
        (Bool.eq_true_of_not_eq_false htrue) with hf | ⟨p, hp, hcp, hlt⟩
    · rw [hconv] at hf; cases hf
    · exact not_le_of_gt hlt (hle p hp hcp)

/-- Smallest surviving index `p < pMax` minimizing `S_p(sol p)` on `raffSurviveFirst.erase pMax`
(defaulting to `pMax` when that set is empty). -/
noncomputable def raffBestBeforePmax
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax : ℕ) : ℕ := by
  classical
  let S := (raffSurviveFirst F sol converged pMin pMax).erase pMax
  if h : S.Nonempty then
    let mins := S.filter fun p ↦
      lovoLeastSquaresObj F p (sol p) = S.inf' h fun q ↦ lovoLeastSquaresObj F q (sol q)
    have hmins : mins.Nonempty := by
      obtain ⟨a, ha, ham⟩ := Finset.exists_mem_eq_inf' h fun q ↦ lovoLeastSquaresObj F q (sol q)
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, ham.symm⟩⟩
    exact mins.min' hmins
  else
    exact pMax

/-- When `(raffSurviveFirst.erase pMax).Nonempty`, `raffBestBeforePmax` belongs to that set. -/
theorem raffBestBeforePmax_mem
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMin pMax : ℕ}
    (hne : ((raffSurviveFirst F sol converged pMin pMax).erase pMax).Nonempty) :
    raffBestBeforePmax F sol converged pMin pMax ∈
      (raffSurviveFirst F sol converged pMin pMax).erase pMax := by
  classical
  rw [raffBestBeforePmax]
  simp only [hne, ↓reduceDIte]
  generalize_proofs hmins
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hmins)).1

/-- When `(raffSurviveFirst.erase pMax).Nonempty`, `raffBestBeforePmax < pMax`. -/
theorem raffBestBeforePmax_lt
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMin pMax : ℕ}
    (hne : ((raffSurviveFirst F sol converged pMin pMax).erase pMax).Nonempty) :
    raffBestBeforePmax F sol converged pMin pMax < pMax := by
  have hmem := raffBestBeforePmax_mem hne
  rw [Finset.mem_erase, mem_raffSurviveFirst_iff, Finset.mem_Icc] at hmem
  exact lt_of_le_of_ne hmem.2.1.2 hmem.1

/-- `raffBestBeforePmax` minimizes `S_p(sol p)` over `raffSurviveFirst.erase pMax`. -/
theorem raffBestBeforePmax_le_obj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMin pMax q : ℕ}
    (hq : q ∈ (raffSurviveFirst F sol converged pMin pMax).erase pMax) :
    lovoLeastSquaresObj F (raffBestBeforePmax F sol converged pMin pMax)
        (sol (raffBestBeforePmax F sol converged pMin pMax)) ≤
      lovoLeastSquaresObj F q (sol q) := by
  classical
  have hne : ((raffSurviveFirst F sol converged pMin pMax).erase pMax).Nonempty := ⟨q, hq⟩
  rw [raffBestBeforePmax]
  simp only [hne, ↓reduceDIte]
  generalize_proofs hmins
  have hmin_eq := (Finset.mem_filter.mp (Finset.min'_mem _ hmins)).2
  rw [hmin_eq]
  exact Finset.inf'_le _ hq

/-- Second-pass elimination test for `pMax`: eliminates `pMax` when it survived the first pass,
some `p < pMax` also survived, `S_{pBest}(sol pBest) < S_{pMax}(sol pMax)`, and at least
`r / 2` residual magnitudes are strictly smaller at `sol pBest` than at `sol pMax`. -/
noncomputable def raffElimPmax
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax : ℕ) : Bool := by
  classical
  let S := raffSurviveFirst F sol converged pMin pMax
  let pBest := raffBestBeforePmax F sol converged pMin pMax
  exact decide (pMax ∈ S ∧ (S.erase pMax).Nonempty ∧
    lovoLeastSquaresObj F pBest (sol pBest) < lovoLeastSquaresObj F pMax (sol pMax) ∧
    (r : ℝ) / 2 ≤
      ((Finset.univ.filter fun i : Fin r ↦
        |F (sol pBest) i| < |F (sol pMax) i|).card : ℝ))

/-- Characterization of `raffElimPmax = true`. -/
@[simp, grind =]
theorem raffElimPmax_eq_true_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax : ℕ) :
    raffElimPmax F sol converged pMin pMax = true ↔
      pMax ∈ raffSurviveFirst F sol converged pMin pMax ∧
        ((raffSurviveFirst F sol converged pMin pMax).erase pMax).Nonempty ∧
        lovoLeastSquaresObj F (raffBestBeforePmax F sol converged pMin pMax)
            (sol (raffBestBeforePmax F sol converged pMin pMax)) <
          lovoLeastSquaresObj F pMax (sol pMax) ∧
        (r : ℝ) / 2 ≤
          ((Finset.univ.filter fun i : Fin r ↦
            |F (sol (raffBestBeforePmax F sol converged pMin pMax)) i| <
              |F (sol pMax) i|).card : ℝ) := by
  classical
  rw [raffElimPmax, decide_eq_true_eq]

/-- Survival indicator after both preprocessing passes of RAFF. -/
noncomputable def raffSurvives
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax q : ℕ) : Bool := by
  classical
  exact decide (q ∈ raffSurviveFirst F sol converged pMin pMax) &&
    !(decide (q = pMax) && raffElimPmax F sol converged pMin pMax)

/-- Characterization of survival after both RAFF preprocessing passes. -/
@[simp, grind =]
theorem raffSurvives_eq_true_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax q : ℕ) :
    raffSurvives F sol converged pMin pMax q = true ↔
      q ∈ raffSurviveFirst F sol converged pMin pMax ∧
        (q = pMax → raffElimPmax F sol converged pMin pMax = false) := by
  classical
  rw [raffSurvives]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨hq, hne | helim⟩
    · exact ⟨hq, fun heq ↦ absurd heq hne⟩
    · exact ⟨hq, fun _ ↦ helim⟩
  · rintro ⟨hq, himp⟩
    refine ⟨hq, ?_⟩
    by_cases heq : q = pMax
    · exact Or.inr (himp heq)
    · exact Or.inl heq

/-- Any surviving index belongs to `Finset.Icc pMin pMax`. -/
theorem raffSurvives_mem_Icc
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMin pMax q : ℕ}
    (hq : raffSurvives F sol converged pMin pMax q = true) :
    q ∈ Finset.Icc pMin pMax :=
  (mem_raffSurviveFirst_iff.mp ((raffSurvives_eq_true_iff F sol converged pMin pMax q).mp hq).1).1

/-- Elimination indicator after both preprocessing passes of RAFF. -/
noncomputable def raffEliminated
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax q : ℕ) : Bool :=
  !raffSurvives F sol converged pMin pMax q

/-- Definitional formula for `raffEliminated`. -/
theorem raffEliminated_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax q : ℕ) :
    raffEliminated F sol converged pMin pMax q =
      !raffSurvives F sol converged pMin pMax q := by rfl

/-- Characterization of elimination after both RAFF preprocessing passes. -/
@[simp, grind =]
theorem raffEliminated_eq_true_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax q : ℕ) :
    raffEliminated F sol converged pMin pMax q = true ↔
      raffSurvives F sol converged pMin pMax q = false := by
  rw [raffEliminated_def, Bool.not_eq_true']

/-- Similarity matrix `M : ℕ → ℕ → WithTop ℝ`, taking finite value `‖sol p - sol q‖` when both
`p` and `q` belong to `[pMin, pMax]` and survive preprocessing, and `⊤` otherwise. -/
noncomputable def raffSimilarity
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax p q : ℕ) :
    WithTop ℝ :=
  if decide (p ∈ Finset.Icc pMin pMax) && decide (q ∈ Finset.Icc pMin pMax) &&
      raffSurvives F sol converged pMin pMax p &&
      raffSurvives F sol converged pMin pMax q then
    (‖sol p - sol q‖ : WithTop ℝ)
  else
    ⊤

/-- Definitional formula for `raffSimilarity`. -/
theorem raffSimilarity_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax p q : ℕ) :
    raffSimilarity F sol converged pMin pMax p q =
      if decide (p ∈ Finset.Icc pMin pMax) && decide (q ∈ Finset.Icc pMin pMax) &&
          raffSurvives F sol converged pMin pMax p &&
          raffSurvives F sol converged pMin pMax q then
        (‖sol p - sol q‖ : WithTop ℝ)
      else
        ⊤ := by rfl

/-- Value of `raffSimilarity` when both `p` and `q` survive preprocessing. -/
theorem raffSimilarity_of_survives
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMin pMax p q : ℕ}
    (hp : raffSurvives F sol converged pMin pMax p = true)
    (hq : raffSurvives F sol converged pMin pMax q = true) :
    raffSimilarity F sol converged pMin pMax p q = (‖sol p - sol q‖ : ℝ) := by
  rw [raffSimilarity_def]
  simp [hp, hq, raffSurvives_mem_Icc hp, raffSurvives_mem_Icc hq]

/-- Characterization of finite entries in `raffSimilarity`. -/
@[simp, grind =]
theorem raffSimilarity_ne_top_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax p q : ℕ) :
    raffSimilarity F sol converged pMin pMax p q ≠ ⊤ ↔
      raffSurvives F sol converged pMin pMax p = true ∧
        raffSurvives F sol converged pMin pMax q = true := by
  rw [raffSimilarity_def]
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ ↦ ⟨h.1.2, h.2⟩, fun _ ↦ WithTop.coe_ne_top⟩
  · refine ⟨fun ht ↦ absurd rfl ht, fun ⟨hp, hq⟩ ↦ ?_⟩
    exfalso
    apply h
    simp [hp, hq, raffSurvives_mem_Icc hp, raffSurvives_mem_Icc hq]

/-- Diagonal entries of `raffSimilarity` are `0` for surviving indices. -/
theorem raffSimilarity_self_of_survives
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool} {pMin pMax p : ℕ}
    (hp : raffSurvives F sol converged pMin pMax p = true) :
    raffSimilarity F sol converged pMin pMax p p = (0 : ℝ) := by
  rw [raffSimilarity_of_survives hp hp, sub_self, norm_zero]

/-- Symmetry of the RAFF similarity matrix `raffSimilarity`. -/
theorem raffSimilarity_symm
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax p q : ℕ) :
    raffSimilarity F sol converged pMin pMax p q =
      raffSimilarity F sol converged pMin pMax q p := by
  by_cases h : raffSurvives F sol converged pMin pMax p = true ∧
      raffSurvives F sol converged pMin pMax q = true
  · rw [raffSimilarity_of_survives h.1 h.2, raffSimilarity_of_survives h.2 h.1, norm_sub_rev]
  · have ht1 : raffSimilarity F sol converged pMin pMax p q = ⊤ := by
      by_contra hne
      exact h ((raffSimilarity_ne_top_iff F sol converged pMin pMax p q).mp hne)
    have ht2 : raffSimilarity F sol converged pMin pMax q p = ⊤ := by
      by_contra hne
      exact h ((raffSimilarity_ne_top_iff F sol converged pMin pMax q p).mp hne).symm
    rw [ht1, ht2]

/-- Every entry of `raffSimilarity` is nonnegative in `WithTop ℝ`. -/
theorem raffSimilarity_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax p q : ℕ) :
    (0 : WithTop ℝ) ≤ raffSimilarity F sol converged pMin pMax p q := by
  by_cases h : raffSurvives F sol converged pMin pMax p = true ∧
      raffSurvives F sol converged pMin pMax q = true
  · rw [raffSimilarity_of_survives h.1 h.2]
    exact WithTop.coe_le_coe.mpr (norm_nonneg _)
  · have ht : raffSimilarity F sol converged pMin pMax p q = ⊤ := by
      by_contra hne
      exact h ((raffSimilarity_ne_top_iff F sol converged pMin pMax p q).mp hne)
    rw [ht]
    exact le_top

/-- Finite strict lower-triangular index pairs `(p, q)` with `pMin ≤ q < p ≤ pMax` and
`M p q ≠ ⊤`. -/
noncomputable def raffLowerTriPairs
    (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc pMin pMax) ×ˢ (Finset.Icc pMin pMax)).filter fun pq ↦
    pq.2 < pq.1 ∧ M pq.1 pq.2 ≠ ⊤

/-- Membership characterization for `raffLowerTriPairs`. -/
@[simp, grind =]
theorem mem_raffLowerTriPairs_iff (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ) (pq : ℕ × ℕ) :
    pq ∈ raffLowerTriPairs M pMin pMax ↔
      pMin ≤ pq.2 ∧ pq.2 < pq.1 ∧ pq.1 ≤ pMax ∧ M pq.1 pq.2 ≠ ⊤ := by
  classical
  rw [raffLowerTriPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, hp2⟩, ⟨hq1, _⟩⟩, hlt, hne⟩
    exact ⟨hq1, hlt, hp2, hne⟩
  · rintro ⟨hq1, hlt, hp2, hne⟩
    exact ⟨⟨⟨hq1.trans hlt.le, hp2⟩, ⟨hq1, hlt.le.trans hp2⟩⟩, hlt, hne⟩

/-- Adaptive voting tolerance `ε = min(M) + avg(M) / (1 + √pMax)` computed over
non-`⊤` strict lower-triangular pairs `raffLowerTriPairs M pMin pMax` (defaulting to `0` when
empty). -/
noncomputable def raffAdaptiveTol (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ) : ℝ :=
  if h : (raffLowerTriPairs M pMin pMax).Nonempty then
    (raffLowerTriPairs M pMin pMax).inf' h (fun pq ↦ WithTop.untopD 0 (M pq.1 pq.2)) +
      ((∑ pq ∈ raffLowerTriPairs M pMin pMax, WithTop.untopD 0 (M pq.1 pq.2)) /
        ((raffLowerTriPairs M pMin pMax).card : ℝ)) / (1 + Real.sqrt pMax)
  else
    0

/-- Definitional formula for `raffAdaptiveTol`. -/
theorem raffAdaptiveTol_def (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ) :
    raffAdaptiveTol M pMin pMax =
      if h : (raffLowerTriPairs M pMin pMax).Nonempty then
        (raffLowerTriPairs M pMin pMax).inf' h (fun pq ↦ WithTop.untopD 0 (M pq.1 pq.2)) +
          ((∑ pq ∈ raffLowerTriPairs M pMin pMax, WithTop.untopD 0 (M pq.1 pq.2)) /
            ((raffLowerTriPairs M pMin pMax).card : ℝ)) / (1 + Real.sqrt pMax)
      else
        0 := by rfl

/-- When no finite strict lower-triangular pairs exist, `raffAdaptiveTol` evaluates to `0`. -/
theorem raffAdaptiveTol_eq_zero_of_empty
    {M : ℕ → ℕ → WithTop ℝ} {pMin pMax : ℕ}
    (hempty : raffLowerTriPairs M pMin pMax = ∅) :
    raffAdaptiveTol M pMin pMax = 0 := by
  rw [raffAdaptiveTol_def]
  split_ifs with h
  · rw [hempty] at h; exact absurd h Finset.not_nonempty_empty
  · rfl

/-- Nonnegativity of `raffAdaptiveTol` when strict lower-triangular entries of `M` are
nonnegative. -/
theorem raffAdaptiveTol_nonneg
    {M : ℕ → ℕ → WithTop ℝ} {pMin pMax : ℕ}
    (hM : ∀ p q, pMin ≤ q → q < p → p ≤ pMax → (0 : WithTop ℝ) ≤ M p q) :
    0 ≤ raffAdaptiveTol M pMin pMax := by
  rw [raffAdaptiveTol_def]
  split_ifs with h
  · have hterm : ∀ pq ∈ raffLowerTriPairs M pMin pMax,
        0 ≤ WithTop.untopD 0 (M pq.1 pq.2) := by
      intro pq hpq
      rw [mem_raffLowerTriPairs_iff] at hpq
      have hnn := hM pq.1 pq.2 hpq.1 hpq.2.1 hpq.2.2.1
      cases hval : M pq.1 pq.2 with
      | top => exact absurd hval hpq.2.2.2
      | coe r =>
        rw [hval] at hnn
        simpa [WithTop.untopD] using WithTop.coe_le_coe.mp hnn
    have hinf : 0 ≤ (raffLowerTriPairs M pMin pMax).inf' h
        (fun pq ↦ WithTop.untopD 0 (M pq.1 pq.2)) :=
      (Finset.le_inf'_iff _ _).mpr hterm
    have hsum : 0 ≤ ∑ pq ∈ raffLowerTriPairs M pMin pMax, WithTop.untopD 0 (M pq.1 pq.2) :=
      Finset.sum_nonneg hterm
    have hden : 0 ≤ 1 + Real.sqrt pMax := by positivity
    exact add_nonneg hinf (div_nonneg (div_nonneg hsum (Nat.cast_nonneg _)) hden)
  · exact le_rfl

/-- Nonnegativity of `raffAdaptiveTol` for `raffSimilarity`. -/
theorem raffAdaptiveTol_similarity_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool) (pMin pMax : ℕ) :
    0 ≤ raffAdaptiveTol (raffSimilarity F sol converged pMin pMax) pMin pMax :=
  raffAdaptiveTol_nonneg fun p q _ _ _ ↦ raffSimilarity_nonneg F sol converged pMin pMax p q

end RaffPreprocessing

/-! ### 3. Voting Counts, Selection, and Extreme-Tolerance Theorems -/

section VotingSystem

variable {n r : ℕ}

/-- Vote count `C_p` recording how many `q ∈ [pMin, pMax]` satisfy `M p q < ε`. -/
noncomputable def raffVoteCount (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ)
    (eps : ℝ) (p : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc pMin pMax).filter fun q ↦ M p q < (eps : WithTop ℝ)).card

/-- Computing `raffVoteCount` from an explicit matching subset `S ⊆ [pMin, pMax]`. -/
theorem raffVoteCount_eq_card_of_subset
    (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ) (eps : ℝ) (p : ℕ) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc pMin pMax)
    (hmem : ∀ q ∈ Finset.Icc pMin pMax, q ∈ S ↔ M p q < (eps : WithTop ℝ)) :
    raffVoteCount M pMin pMax eps p = S.card := by
  classical
  rw [raffVoteCount]
  congr 1
  ext q
  rw [Finset.mem_filter]
  exact ⟨fun ⟨hq, hlt⟩ ↦ (hmem q hq).mpr hlt, fun hqS ↦ ⟨hS hqS, (hmem q (hS hqS)).mp hqS⟩⟩

/-- Every `raffVoteCount M pMin pMax eps p` is bounded by `(Finset.Icc pMin pMax).card`. -/
theorem raffVoteCount_le_card (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ) (eps : ℝ) (p : ℕ) :
    raffVoteCount M pMin pMax eps p ≤ (Finset.Icc pMin pMax).card := by
  classical
  rw [raffVoteCount]
  exact Finset.card_filter_le _ _

/-- RAFF index selector returning the largest `p ∈ [pMin, pMax]` maximizing `raffVoteCount`
(defaulting to `pMax` if `pMax < pMin`). -/
noncomputable def raffSelect (M : ℕ → ℕ → WithTop ℝ) (pMin pMax : ℕ) (eps : ℝ) : ℕ := by
  classical
  let S := Finset.Icc pMin pMax
  if h : S.Nonempty then
    let maxs := S.filter fun p ↦
      ∀ q ∈ S, raffVoteCount M pMin pMax eps q ≤ raffVoteCount M pMin pMax eps p
    have hmaxs : maxs.Nonempty := by
      obtain ⟨m, hm, hmax⟩ := S.exists_max_image (raffVoteCount M pMin pMax eps) h
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmax⟩⟩
    exact maxs.max' hmaxs
  else
    exact pMax

/-- Optimality and largest-`p` tie-breaking specification for `raffSelect` when `pMin ≤ pMax`. -/
theorem raffSelect_spec (M : ℕ → ℕ → WithTop ℝ) {pMin pMax : ℕ} (hp : pMin ≤ pMax)
    (eps : ℝ) :
    let s := raffSelect M pMin pMax eps
    s ∈ Finset.Icc pMin pMax ∧
      (∀ q ∈ Finset.Icc pMin pMax,
        raffVoteCount M pMin pMax eps q ≤ raffVoteCount M pMin pMax eps s) ∧
      (∀ q ∈ Finset.Icc pMin pMax,
        raffVoteCount M pMin pMax eps q = raffVoteCount M pMin pMax eps s → q ≤ s) := by
  classical
  have hne : (Finset.Icc pMin pMax).Nonempty := ⟨pMin, Finset.left_mem_Icc.mpr hp⟩
  dsimp only
  rw [raffSelect]
  simp only [hne, ↓reduceDIte]
  generalize_proofs hmaxs
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hmaxs)
  refine ⟨hmem.1, hmem.2, fun q hq heq ↦ ?_⟩
  refine Finset.le_max' _ q (Finset.mem_filter.mpr ⟨hq, fun u hu ↦ ?_⟩)
  rw [heq]
  exact hmem.2 u hu

/-- Whenever `pMax` achieves the maximum vote count over `[pMin, pMax]`, tie-breaking selects
`pMax`. -/
theorem raffSelect_eq_pMax_of_le_voteCount
    {M : ℕ → ℕ → WithTop ℝ} {pMin pMax : ℕ} (hp : pMin ≤ pMax) {eps : ℝ}
    (hmax : ∀ q ∈ Finset.Icc pMin pMax,
      raffVoteCount M pMin pMax eps q ≤ raffVoteCount M pMin pMax eps pMax) :
    raffSelect M pMin pMax eps = pMax := by
  obtain ⟨hs_mem, hs_max, hs_tie⟩ := raffSelect_spec M hp eps
  have hs_le : raffSelect M pMin pMax eps ≤ pMax := (Finset.mem_Icc.mp hs_mem).2
  have hpMax_mem : pMax ∈ Finset.Icc pMin pMax := Finset.right_mem_Icc.mpr hp
  have heq : raffVoteCount M pMin pMax eps pMax =
      raffVoteCount M pMin pMax eps (raffSelect M pMin pMax eps) :=
    le_antisymm (hs_max pMax hpMax_mem) (hmax _ hs_mem)
  exact le_antisymm hs_le (hs_tie pMax hpMax_mem heq)

/-- If `eps ≤ 0` and the similarity matrix is nonnegative on `[pMin, pMax]`, every vote count is
zero and `raffSelect` returns `pMax`. -/
theorem raffSelect_eq_pMax_of_nonpos
    {M : ℕ → ℕ → WithTop ℝ} {pMin pMax : ℕ} (hp : pMin ≤ pMax)
    (hM : ∀ p ∈ Finset.Icc pMin pMax, ∀ q ∈ Finset.Icc pMin pMax, (0 : WithTop ℝ) ≤ M p q)
    {eps : ℝ} (heps : eps ≤ 0) :
    raffSelect M pMin pMax eps = pMax := by
  refine raffSelect_eq_pMax_of_le_voteCount hp fun q hq ↦ ?_
  classical
  rw [raffVoteCount]
  have hempty : ((Finset.Icc pMin pMax).filter fun j ↦ M q j < (eps : WithTop ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj
    exact not_lt_of_ge ((WithTop.coe_le_coe.mpr heps).trans (hM q hq j hj))
  rw [hempty, Finset.card_empty]
  exact Nat.zero_le _

/-- For `raffSimilarity`, `eps ≤ 0` always selects `pMax`. -/
theorem raffSelect_similarity_eq_pMax_of_nonpos
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool)
    {pMin pMax : ℕ} (hp : pMin ≤ pMax) {eps : ℝ} (heps : eps ≤ 0) :
    raffSelect (raffSimilarity F sol converged pMin pMax) pMin pMax eps = pMax :=
  raffSelect_eq_pMax_of_nonpos hp
    (fun p _ q _ ↦ raffSimilarity_nonneg F sol converged pMin pMax p q) heps

/-- When `eps` exceeds all finite entries on `[pMin, pMax]` and every `pMax`-masked entry stays
finite whenever any row entry is finite, `raffSelect` returns `pMax`. -/
theorem raffSelect_eq_pMax_of_large
    {M : ℕ → ℕ → WithTop ℝ} {pMin pMax : ℕ} (hp : pMin ≤ pMax)
    (hMask : ∀ p ∈ Finset.Icc pMin pMax, ∀ q ∈ Finset.Icc pMin pMax,
      M p q ≠ ⊤ → M pMax q ≠ ⊤)
    {eps : ℝ}
    (hlarge : ∀ p ∈ Finset.Icc pMin pMax, ∀ q ∈ Finset.Icc pMin pMax,
      M p q ≠ ⊤ → M p q < (eps : WithTop ℝ)) :
    raffSelect M pMin pMax eps = pMax := by
  refine raffSelect_eq_pMax_of_le_voteCount hp fun p hpI ↦ ?_
  classical
  rw [raffVoteCount, raffVoteCount]
  refine Finset.card_le_card fun q hq ↦ ?_
  rw [Finset.mem_filter] at hq ⊢
  have hne : M p q ≠ ⊤ := fun ht ↦ by rw [ht] at hq; exact not_top_lt hq.2
  exact ⟨hq.1, hlarge pMax (Finset.right_mem_Icc.mpr hp) q hq.1 (hMask p hpI q hq.1 hne)⟩

/-- For `raffSimilarity`, if `pMax` survives and `eps` strictly exceeds all pairwise distances
among surviving solutions, then `raffSelect` returns `pMax`. -/
theorem raffSelect_similarity_eq_pMax_of_large
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool}
    {pMin pMax : ℕ} (hp : pMin ≤ pMax)
    (hsurv : raffSurvives F sol converged pMin pMax pMax = true) {eps : ℝ}
    (hlarge : ∀ p ∈ Finset.Icc pMin pMax, ∀ q ∈ Finset.Icc pMin pMax,
      raffSurvives F sol converged pMin pMax p = true →
      raffSurvives F sol converged pMin pMax q = true → ‖sol p - sol q‖ < eps) :
    raffSelect (raffSimilarity F sol converged pMin pMax) pMin pMax eps = pMax := by
  refine raffSelect_eq_pMax_of_large hp ?_ ?_
  · intro p _ q _ hne
    rw [raffSimilarity_ne_top_iff] at hne ⊢
    exact ⟨hsurv, hne.2⟩
  · intro p hpI q hqI hne
    rw [raffSimilarity_ne_top_iff] at hne
    rw [raffSimilarity_of_survives hne.1 hne.2]
    exact WithTop.coe_lt_coe.mpr (hlarge p hpI q hqI hne.1 hne.2)

/-- When `M pMax pMax < eps` and every off-diagonal finite entry is at least `eps`, each candidate
receives at most one vote (`C_p ≤ 1 ≤ C_{pMax}`) and `raffSelect` returns `pMax`. -/
theorem raffSelect_eq_pMax_of_small
    {M : ℕ → ℕ → WithTop ℝ} {pMin pMax : ℕ} (hp : pMin ≤ pMax) {eps : ℝ}
    (hpMax : M pMax pMax < (eps : WithTop ℝ))
    (hsmall : ∀ p ∈ Finset.Icc pMin pMax, ∀ q ∈ Finset.Icc pMin pMax,
      p ≠ q → M p q ≠ ⊤ → (eps : WithTop ℝ) ≤ M p q) :
    raffSelect M pMin pMax eps = pMax := by
  refine raffSelect_eq_pMax_of_le_voteCount hp fun p hpI ↦ ?_
  classical
  rw [raffVoteCount, raffVoteCount]
  have hsub : ((Finset.Icc pMin pMax).filter fun q ↦ M p q < (eps : WithTop ℝ)) ⊆ {p} := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_singleton]
    by_contra hne
    have htop : M p q ≠ ⊤ := fun ht ↦ by rw [ht] at hq; exact not_top_lt hq.2
    exact not_le_of_gt hq.2 (hsmall p hpI q hq.1 (Ne.symm hne) htop)
  exact ((Finset.card_le_card hsub).trans (by simp)).trans
    (Finset.card_pos.mpr ⟨pMax, Finset.mem_filter.mpr ⟨Finset.right_mem_Icc.mpr hp, hpMax⟩⟩)

/-- For `raffSimilarity`, if `pMax` survives, `0 < eps`, and `eps` is at most every distinct-index
distance among surviving solutions, then `raffSelect` returns `pMax`. -/
theorem raffSelect_similarity_eq_pMax_of_small
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool}
    {pMin pMax : ℕ} (hp : pMin ≤ pMax)
    (hsurv : raffSurvives F sol converged pMin pMax pMax = true)
    {eps : ℝ} (heps : 0 < eps)
    (hsmall : ∀ p ∈ Finset.Icc pMin pMax, ∀ q ∈ Finset.Icc pMin pMax, p ≠ q →
      raffSurvives F sol converged pMin pMax p = true →
      raffSurvives F sol converged pMin pMax q = true → eps ≤ ‖sol p - sol q‖) :
    raffSelect (raffSimilarity F sol converged pMin pMax) pMin pMax eps = pMax := by
  refine raffSelect_eq_pMax_of_small hp ?_ ?_
  · rw [raffSimilarity_self_of_survives hsurv]
    exact WithTop.coe_lt_coe.mpr heps
  · intro p hpI q hqI hne hntop
    rw [raffSimilarity_ne_top_iff] at hntop
    rw [raffSimilarity_of_survives hntop.1 hntop.2]
    exact WithTop.coe_le_coe.mpr (hsmall p hpI q hqI hne hntop.1 hntop.2)

/-- If no `p ∈ [pMin, pMax]` converges, every similarity entry is `⊤` and `raffSelect` defaults
to `pMax`. -/
theorem raffSelect_similarity_eq_pMax_of_none_converged
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {sol : ℕ → EuclideanSpace ℝ (Fin n)} {converged : ℕ → Bool}
    {pMin pMax : ℕ} (hp : pMin ≤ pMax)
    (hnone : ∀ p ∈ Finset.Icc pMin pMax, converged p = false) (eps : ℝ) :
    raffSelect (raffSimilarity F sol converged pMin pMax) pMin pMax eps = pMax := by
  refine raffSelect_eq_pMax_of_le_voteCount hp fun q hq ↦ ?_
  classical
  rw [raffVoteCount]
  have hempty : ((Finset.Icc pMin pMax).filter fun j ↦
      raffSimilarity F sol converged pMin pMax q j < (eps : WithTop ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    have htop : raffSimilarity F sol converged pMin pMax q j = ⊤ := by
      by_contra hne
      have hsurv := ((raffSimilarity_ne_top_iff F sol converged pMin pMax q j).mp hne).1
      have hc := (mem_raffSurviveFirst_iff.mp
        ((raffSurvives_eq_true_iff F sol converged pMin pMax q).mp hsurv).1).2.1
      rw [hnone q hq] at hc; cases hc
    rw [htop]
    exact not_top_lt
  rw [hempty, Finset.card_empty]
  exact Nat.zero_le _

/-- Solution `x⋆ = sol (raffSelect ...)` selected by the RAFF voting system. -/
noncomputable def raffSelectedSol
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool)
    (pMin pMax : ℕ) (eps : ℝ) : EuclideanSpace ℝ (Fin n) :=
  sol (raffSelect (raffSimilarity F sol converged pMin pMax) pMin pMax eps)

/-- Definitional formula for `raffSelectedSol`. -/
theorem raffSelectedSol_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (sol : ℕ → EuclideanSpace ℝ (Fin n)) (converged : ℕ → Bool)
    (pMin pMax : ℕ) (eps : ℝ) :
    raffSelectedSol F sol converged pMin pMax eps =
      sol (raffSelect (raffSimilarity F sol converged pMin pMax) pMin pMax eps) := by rfl

end VotingSystem

/-! ### 4. Section 4 Parametric Models and Relative Adjustment Error -/

section ModelsAndError

private lemma contDiff_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

/-- Linear regression model `φ(x, t) = x₀ t + x₁`. -/
def linearModel (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  x 0 * t + x 1

/-- Definitional formula for `linearModel`. -/
theorem linearModel_def :
    linearModel = fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦ x 0 * t + x 1 := by rfl

/-- Pointwise evaluation of `linearModel`. -/
@[simp, grind =]
theorem linearModel_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    linearModel x t = x 0 * t + x 1 := by rfl

/-- `linearModel` is `C¹` in the parameter vector `x` for every fixed `t`. -/
theorem contDiff_linearModel (t : ℝ) : ContDiff ℝ 1 (fun x ↦ linearModel x t) := by
  have hfn : (fun x ↦ linearModel x t) = fun x ↦ x 0 * t + x 1 := funext fun x ↦ rfl
  rw [hfn]
  exact ((contDiff_coord 0).mul contDiff_const).add (contDiff_coord 1)

/-- Cubic polynomial regression model `φ(x, t) = x₀ t³ + x₁ t² + x₂ t + x₃`. -/
def cubicModel (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : ℝ :=
  x 0 * t ^ 3 + x 1 * t ^ 2 + x 2 * t + x 3

/-- Definitional formula for `cubicModel`. -/
theorem cubicModel_def :
    cubicModel = fun (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) ↦
      x 0 * t ^ 3 + x 1 * t ^ 2 + x 2 * t + x 3 := by rfl

/-- Pointwise evaluation of `cubicModel`. -/
@[simp, grind =]
theorem cubicModel_apply (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    cubicModel x t = x 0 * t ^ 3 + x 1 * t ^ 2 + x 2 * t + x 3 := by rfl

/-- `cubicModel` is `C¹` in the parameter vector `x` for every fixed `t`. -/
theorem contDiff_cubicModel (t : ℝ) : ContDiff ℝ 1 (fun x ↦ cubicModel x t) := by
  have hfn : (fun x ↦ cubicModel x t) =
      fun x ↦ x 0 * t ^ 3 + x 1 * t ^ 2 + x 2 * t + x 3 := funext fun x ↦ rfl
  rw [hfn]
  exact ((((contDiff_coord 0).mul contDiff_const).add ((contDiff_coord 1).mul contDiff_const)).add
    ((contDiff_coord 2).mul contDiff_const)).add (contDiff_coord 3)

/-- Exponential regression model `φ(x, t) = x₀ + x₁ exp(-x₂ t)`. -/
noncomputable def expModel (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  x 0 + x 1 * Real.exp (-x 2 * t)

/-- Definitional formula for `expModel`. -/
theorem expModel_def :
    expModel = fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      x 0 + x 1 * Real.exp (-x 2 * t) := by rfl

/-- Pointwise evaluation of `expModel`. -/
@[simp, grind =]
theorem expModel_apply (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    expModel x t = x 0 + x 1 * Real.exp (-x 2 * t) := by rfl

/-- `expModel` is `C¹` in the parameter vector `x` for every fixed `t`. -/
theorem contDiff_expModel (t : ℝ) : ContDiff ℝ 1 (fun x ↦ expModel x t) := by
  have hfn : (fun x ↦ expModel x t) = fun x ↦ x 0 + x 1 * Real.exp (-x 2 * t) :=
    funext fun x ↦ rfl
  rw [hfn]
  exact (contDiff_coord 0).add
    ((contDiff_coord 1).mul ((contDiff_coord 2).neg.mul contDiff_const).exp)

/-- Four-parameter logistic regression model `φ(x, t) = x₀ + x₁ / (1 + exp(-x₂ t + x₃))`. -/
noncomputable def logisticModel (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : ℝ :=
  x 0 + x 1 / (1 + Real.exp (-x 2 * t + x 3))

/-- Definitional formula for `logisticModel`. -/
theorem logisticModel_def :
    logisticModel = fun (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) ↦
      x 0 + x 1 / (1 + Real.exp (-x 2 * t + x 3)) := by rfl

/-- Pointwise evaluation of `logisticModel`. -/
@[simp, grind =]
theorem logisticModel_apply (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    logisticModel x t = x 0 + x 1 / (1 + Real.exp (-x 2 * t + x 3)) := by rfl

/-- The denominator `1 + Real.exp (-x 2 * t + x 3)` of `logisticModel` never vanishes. -/
theorem one_add_exp_ne_zero (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    1 + Real.exp (-x 2 * t + x 3) ≠ 0 :=
  ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))

/-- `logisticModel` is `C¹` in the parameter vector `x` for every fixed `t`. -/
theorem contDiff_logisticModel (t : ℝ) : ContDiff ℝ 1 (fun x ↦ logisticModel x t) := by
  have hden : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦
      1 + Real.exp (-x 2 * t + x 3)) :=
    contDiff_const.add (((((contDiff_coord 2).neg.mul contDiff_const).add
      (contDiff_coord 3))).exp)
  have hfn : (fun x ↦ logisticModel x t) =
      fun x ↦ x 0 + x 1 / (1 + Real.exp (-x 2 * t + x 3)) := funext fun x ↦ rfl
  rw [hfn]
  exact (contDiff_coord 0).add ((contDiff_coord 1).div hden fun x ↦ one_add_exp_ne_zero x t)

/-- Circle-detection algebraic model `φ(x, t) = (t₀ - x₀)² + (t₁ - x₁)² - x₂²`. -/
def circleModel (x : EuclideanSpace ℝ (Fin 3)) (t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (t 0 - x 0) ^ 2 + (t 1 - x 1) ^ 2 - x 2 ^ 2

/-- Definitional formula for `circleModel`. -/
theorem circleModel_def :
    circleModel = fun (x : EuclideanSpace ℝ (Fin 3)) (t : EuclideanSpace ℝ (Fin 2)) ↦
      (t 0 - x 0) ^ 2 + (t 1 - x 1) ^ 2 - x 2 ^ 2 := by rfl

/-- Pointwise evaluation of `circleModel`. -/
@[simp, grind =]
theorem circleModel_apply (x : EuclideanSpace ℝ (Fin 3)) (t : EuclideanSpace ℝ (Fin 2)) :
    circleModel x t = (t 0 - x 0) ^ 2 + (t 1 - x 1) ^ 2 - x 2 ^ 2 := by rfl

/-- `circleModel` is `C¹` in the parameter vector `x` for every fixed point `t ∈ ℝ²`. -/
theorem contDiff_circleModel (t : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 1 (fun x ↦ circleModel x t) := by
  have hfn : (fun x ↦ circleModel x t) =
      fun x ↦ (t 0 - x 0) ^ 2 + (t 1 - x 1) ^ 2 - x 2 ^ 2 := funext fun x ↦ rfl
  rw [hfn]
  exact (((contDiff_const.sub (contDiff_coord 0)).pow 2).add
    ((contDiff_const.sub (contDiff_coord 1)).pow 2)).sub ((contDiff_coord 2).pow 2)

/-- Any `C¹` parametric model yields a `C¹` data-fitting residual map `modelResidual φ t y`. -/
theorem contDiff_modelResidual {m n r : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ∀ t, ContDiff ℝ 1 (fun x ↦ φ x t))
    (t : Fin r → EuclideanSpace ℝ (Fin m)) (y : Fin r → ℝ) :
    ContDiff ℝ 1 (modelResidual φ t y) := by
  let L : (Fin r → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have heq : modelResidual φ t y = fun x ↦ L fun i ↦ y i - φ x (t i) := by
    ext x i
    rw [modelResidual_apply]
    rfl
  rw [heq]
  exact L.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_const.sub (hφ (t i)))

section AdjustmentError

variable {α τ : Type*} {n r : ℕ}

/-- Adjustment error `A_{a, p} = √(∑_{i ∈ inliers} (φ(x, t_i) - y_i)²)` over non-outliers. -/
noncomputable def adjustmentError
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ i ∈ inliers, (φ x (t i) - y i) ^ 2)

/-- Definitional formula for `adjustmentError`. -/
theorem adjustmentError_def
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    adjustmentError φ t y inliers x =
      Real.sqrt (∑ i ∈ inliers, (φ x (t i) - y i) ^ 2) := by rfl

/-- `adjustmentError` is always nonnegative. -/
theorem adjustmentError_nonneg
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ adjustmentError φ t y inliers x :=
  Real.sqrt_nonneg _

/-- Minimum adjustment error across a finite set of algorithms `algs` (guarded by `0` when
`algs` is empty). -/
noncomputable def minAdjustmentError
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (algs : Finset α)
    (sol : α → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : algs.Nonempty then
    algs.inf' h fun i ↦ adjustmentError φ t y inliers (sol i)
  else
    0

/-- Definitional formula for `minAdjustmentError`. -/
theorem minAdjustmentError_def
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (algs : Finset α)
    (sol : α → EuclideanSpace ℝ (Fin n)) :
    minAdjustmentError φ t y inliers algs sol =
      if h : algs.Nonempty then
        algs.inf' h fun i ↦ adjustmentError φ t y inliers (sol i)
      else
        0 := by rfl

/-- `minAdjustmentError` is always nonnegative. -/
theorem minAdjustmentError_nonneg
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (algs : Finset α)
    (sol : α → EuclideanSpace ℝ (Fin n)) :
    0 ≤ minAdjustmentError φ t y inliers algs sol := by
  rw [minAdjustmentError_def]
  split_ifs with h
  · exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ adjustmentError_nonneg φ t y inliers (sol i)
  · exact le_rfl

/-- Every algorithm `a ∈ algs` has adjustment error at least `minAdjustmentError`. -/
theorem minAdjustmentError_le
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) {algs : Finset α}
    (sol : α → EuclideanSpace ℝ (Fin n)) {a : α} (ha : a ∈ algs) :
    minAdjustmentError φ t y inliers algs sol ≤
      adjustmentError φ t y inliers (sol a) := by
  rw [minAdjustmentError_def]
  have hne : algs.Nonempty := ⟨a, ha⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ ha

/-- Relative adjustment error `Ā_{a, p} = A_{a, p} / min_i A_{i, p}`. -/
noncomputable def relAdjustmentError
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (algs : Finset α)
    (sol : α → EuclideanSpace ℝ (Fin n)) (a : α) : ℝ :=
  adjustmentError φ t y inliers (sol a) / minAdjustmentError φ t y inliers algs sol

/-- Definitional formula for `relAdjustmentError`. -/
theorem relAdjustmentError_def
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (algs : Finset α)
    (sol : α → EuclideanSpace ℝ (Fin n)) (a : α) :
    relAdjustmentError φ t y inliers algs sol a =
      adjustmentError φ t y inliers (sol a) / minAdjustmentError φ t y inliers algs sol := by rfl

/-- `relAdjustmentError` is always nonnegative. -/
theorem relAdjustmentError_nonneg
    (φ : EuclideanSpace ℝ (Fin n) → τ → ℝ) (t : Fin r → τ) (y : Fin r → ℝ)
    (inliers : Finset (Fin r)) (algs : Finset α)
    (sol : α → EuclideanSpace ℝ (Fin n)) (a : α) :
    0 ≤ relAdjustmentError φ t y inliers algs sol a := by
  rw [relAdjustmentError_def]
  exact div_nonneg (adjustmentError_nonneg _ _ _ _ _) (minAdjustmentError_nonneg _ _ _ _ _ _)

/-- Whenever `0 < minAdjustmentError` and `a ∈ algs`, `1 ≤ relAdjustmentError`. -/
theorem one_le_relAdjustmentError
    {φ : EuclideanSpace ℝ (Fin n) → τ → ℝ} {t : Fin r → τ} {y : Fin r → ℝ}
    {inliers : Finset (Fin r)} {algs : Finset α}
    {sol : α → EuclideanSpace ℝ (Fin n)} {a : α} (ha : a ∈ algs)
    (hmin_pos : 0 < minAdjustmentError φ t y inliers algs sol) :
    1 ≤ relAdjustmentError φ t y inliers algs sol a := by
  rw [relAdjustmentError_def]
  exact (one_le_div hmin_pos).mpr (minAdjustmentError_le φ t y inliers sol ha)

end AdjustmentError

end ModelsAndError

/-! ### 5. Implementation Stopping Criterion and Weak Criticality -/

section StoppingCriterion

variable {n r : ℕ}

/-- Implementation stopping criterion for `LM-LOVO`: a point `x` is declared successful at
tolerance `eps` if `‖J_C(x)ᵀ F_C(x)‖₂ ≤ eps` for some minimal active subset
`C ∈ minimalSubsetFamily F p x`. -/
def IsLMLOVOSuccessful (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) (eps : ℝ) : Prop :=
  ∃ C ∈ minimalSubsetFamily F p x, ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ≤ eps

/-- Definitional unfolding of `IsLMLOVOSuccessful`. -/
theorem isLMLOVOSuccessful_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) (eps : ℝ) :
    IsLMLOVOSuccessful F p x eps =
      ∃ C ∈ minimalSubsetFamily F p x, ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ≤ eps := by
  rfl

/-- When `F` is differentiable at `x`, `IsLMLOVOSuccessful` is equivalent to the existence of a
minimal active subset `C ∈ minimalSubsetFamily F p x` with
`‖gradient (subsetResidualObj F C) x‖ ≤ eps`. -/
theorem isLMLOVOSuccessful_iff_gradient
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (eps : ℝ) :
    IsLMLOVOSuccessful F p x eps ↔
      ∃ C ∈ minimalSubsetFamily F p x, ‖gradient (subsetResidualObj F C) x‖ ≤ eps := by
  rw [isLMLOVOSuccessful_def]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  rw [gradient_subsetResidualObj hF C]

/-- Whenever the canonical `LM-LOVO` runner stops at iteration `k` with `p ≤ r` and `0 ≤ eps`,
the iterate `canonicalLMLOVOSeq ... k` satisfies `IsLMLOVOSuccessful` at tolerance `eps`. -/
theorem isLMLOVOSuccessful_of_canonicalLMLOVOStopped
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ} (hp : p ≤ r)
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lam₀ lamBar μ eps : ℝ} (heps : 0 ≤ eps) {k : ℕ}
    (hstop : canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k) :
    IsLMLOVOSuccessful F p (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k) eps := by
  rw [isLMLOVOSuccessful_def]
  refine ⟨canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k, ?_, ?_⟩
  · rw [canonicalLMLOVOIdx_def]
    exact canonicalSubset_mem F hp _
  · rcases (canonicalLMLOVOStopped_iff k).mp hstop with hlt | h0
    · exact hlt.le
    · have hg0 :
          WithLp.toLp 2 (lovoLMGrad F (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
            (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k)) = 0 := by
        rw [h0]
        rfl
      rw [hg0, norm_zero]
      exact heps

/-- Under `HasLipschitzGradLevelSet`, `p ≤ r`, and positive tolerance `0 < eps`, the canonical
`LM-LOVO` runner attains `IsLMLOVOSuccessful` in finitely many iterations. -/
theorem exists_isLMLOVOSuccessful_of_pos_tol
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lam₀ lamBar μ eps : ℝ}
    (hLip : HasLipschitzGradLevelSet F p x₀) (hp : p ≤ r)
    (hlamMin : 0 < lamMin) (hlam₀ : 0 < lam₀) (hlamBar : 1 < lamBar)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (heps : 0 < eps) :
    ∃ k : ℕ,
      IsLMLOVOSuccessful F p (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k) eps := by
  obtain ⟨k, hstop, _⟩ :=
    exists_canonicalLMLOVOStopped_of_pos_tol hLip hp hlamMin hlam₀ hlamBar hμ0 hμ1 heps
  exact ⟨k, isLMLOVOSuccessful_of_canonicalLMLOVOStopped hp heps.le hstop⟩

/-- Whenever `F` is differentiable at `x` and `eps ≤ 0`, any point satisfying
`IsLMLOVOSuccessful F p x eps` is weakly critical for `(F, p)`. -/
theorem isWeaklyCritical_of_isLMLOVOSuccessful
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) {eps : ℝ} (heps : eps ≤ 0)
    (hsuc : IsLMLOVOSuccessful F p x eps) :
    IsWeaklyCritical F p x := by
  rw [isLMLOVOSuccessful_iff_gradient hF] at hsuc
  obtain ⟨C, hC, hnorm⟩ := hsuc
  exact (isWeaklyCritical_iff F p x).mpr ⟨C, hC, norm_le_zero_iff.mp (hnorm.trans heps)⟩

/-- Whenever `F` is differentiable at `x` and `0 ≤ eps`, every weakly critical point satisfies
`IsLMLOVOSuccessful F p x eps`. -/
theorem isLMLOVOSuccessful_of_isWeaklyCritical
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x)
    (hcrit : IsWeaklyCritical F p x) {eps : ℝ} (heps : 0 ≤ eps) :
    IsLMLOVOSuccessful F p x eps := by
  rw [isWeaklyCritical_iff] at hcrit
  obtain ⟨C, hC, hgrad⟩ := hcrit
  refine (isLMLOVOSuccessful_iff_gradient hF eps).mpr ⟨C, hC, ?_⟩
  rwa [hgrad, norm_zero]

/-- At zero tolerance `eps = 0` and any point `x` where `F` is differentiable,
`IsLMLOVOSuccessful F p x 0` is equivalent to `IsWeaklyCritical F p x`. -/
theorem isLMLOVOSuccessful_zero_iff_isWeaklyCritical
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    IsLMLOVOSuccessful F p x 0 ↔ IsWeaklyCritical F p x :=
  ⟨fun hsuc ↦ isWeaklyCritical_of_isLMLOVOSuccessful hF le_rfl hsuc,
   fun hcrit ↦ isLMLOVOSuccessful_of_isWeaklyCritical hF hcrit le_rfl⟩

end StoppingCriterion

/-! ### 6. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on a `Fin 3`, `Fin 2` linear-regression dataset with one outlier
`(2, 10)` off the exact inlier line `y = t`: monotonicity elimination removes the non-global local
candidate at `p = 1`, `pMax = 3` survives second-pass preprocessing, `0 < raffAdaptiveTol < 4`,
and RAFF voting selects `p = 2` and recovers `(1, 0)` with zero inlier adjustment error. -/
theorem raff_voting_witness :
    ∃ (t : Fin 3 → EuclideanSpace ℝ (Fin 1)) (y : Fin 3 → ℝ)
      (sol : ℕ → EuclideanSpace ℝ (Fin 2)) (converged : ℕ → Bool),
      let F := modelResidual (fun x (s : EuclideanSpace ℝ (Fin 1)) ↦ linearModel x (s 0)) t y
      let M := raffSimilarity F sol converged 0 3
      let eps := raffAdaptiveTol M 0 3
      IsMinOn (lovoLeastSquaresObj F 0) Set.univ (sol 0) ∧
        IsMinOn (lovoLeastSquaresObj F 2) Set.univ (sol 2) ∧
        lovoLeastSquaresObj F 2 (sol 2) < lovoLeastSquaresObj F 1 (sol 1) ∧
        ¬ IsMinOn (lovoLeastSquaresObj F 1) Set.univ (sol 1) ∧
        raffElimFirstPass F sol converged 3 1 = true ∧
        raffSurviveFirst F sol converged 0 3 = {0, 2, 3} ∧
        raffElimPmax F sol converged 0 3 = false ∧
        (∀ q ∈ Finset.Icc 0 3,
          raffSurvives F sol converged 0 3 q = true ↔ q = 0 ∨ q = 2 ∨ q = 3) ∧
        0 < eps ∧ eps < 4 ∧
        raffSelect M 0 3 eps = 2 ∧
        raffSelectedSol F sol converged 0 3 eps = sol 2 ∧
        adjustmentError linearModel (fun i ↦ (t i) 0) y {0, 1} (sol 2) = 0 := by
  let t : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
  let y : Fin 3 → ℝ := ![0, 1, 10]
  let sol : ℕ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    if p = 1 then WithLp.toLp 2 ![0, 2]
    else if p = 3 then WithLp.toLp 2 ![5, 0]
    else WithLp.toLp 2 ![1, 0]
  let converged : ℕ → Bool := fun _ ↦ true
  let F := modelResidual (fun x (s : EuclideanSpace ℝ (Fin 1)) ↦ linearModel x (s 0)) t y
  let M := raffSimilarity F sol converged 0 3
  let eps := raffAdaptiveTol M 0 3
  refine ⟨t, y, sol, converged, ?_⟩
  have hS0 : ∀ x, lovoLeastSquaresObj F 0 x = 0 := fun x ↦ by
    rw [lovoLeastSquaresObj_def, Optimization.lovoObj_zero]
  have hmin0 : IsMinOn (lovoLeastSquaresObj F 0) Set.univ (sol 0) := by
    rw [isMinOn_iff]
    intro x _
    rw [hS0, hS0]
  have hS2_zero : lovoLeastSquaresObj F 2 (sol 2) = 0 := by
    rw [lovoLeastSquaresObj_eq_combLeastSquaresObj F (by decide : 2 ≤ 3),
      combLeastSquaresObj_def, Optimization.lovoCombObj_def, Optimization.lovoCombValue_def]
    simp only [Fintype.card_fin, show 2 ≤ 3 by decide, ↓reduceDIte]
    have hnonneg : 0 ≤ ((Finset.univ : Finset (Fin 3)).powersetCard 2).inf'
        (Finset.powersetCard_nonempty.mpr (by decide))
        (Optimization.subsetValueSum fun i ↦ residualSq F i (sol 2)) :=
      (Finset.le_inf'_iff _ _).mpr fun C _ ↦ by
        rw [Optimization.subsetValueSum_def]
        exact Finset.sum_nonneg fun i _ ↦ residualSq_nonneg F i (sol 2)
    have hle : ((Finset.univ : Finset (Fin 3)).powersetCard 2).inf'
        (Finset.powersetCard_nonempty.mpr (by decide))
        (Optimization.subsetValueSum fun i ↦ residualSq F i (sol 2)) ≤
        Optimization.subsetValueSum (fun i ↦ residualSq F i (sol 2)) {0, 1} :=
      Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩)
    have h01 : Optimization.subsetValueSum (fun i ↦ residualSq F i (sol 2)) {0, 1} = 0 := by
      rw [Optimization.subsetValueSum_def, Finset.sum_pair (by decide)]
      simp [F, sol, t, y, residualSq_apply, modelResidual_apply, linearModel_apply]
    exact le_antisymm (hle.trans_eq h01) hnonneg
  have hmin2 : IsMinOn (lovoLeastSquaresObj F 2) Set.univ (sol 2) := by
    rw [isMinOn_iff]
    intro x _
    rw [hS2_zero, lovoLeastSquaresObj_eq_combLeastSquaresObj F (by decide : 2 ≤ 3)]
    exact combLeastSquaresObj_nonneg F 2 x
  have hS1_eq : lovoLeastSquaresObj F 1 (sol 1) = 1 / 2 := by
    rw [lovoLeastSquaresObj_eq_combLeastSquaresObj F (by decide : 1 ≤ 3),
      combLeastSquaresObj_def, Optimization.lovoCombObj_def, Optimization.lovoCombValue_def]
    simp only [Fintype.card_fin, show 1 ≤ 3 by decide, ↓reduceDIte]
    have hge : (1 / 2 : ℝ) ≤ ((Finset.univ : Finset (Fin 3)).powersetCard 1).inf'
        (Finset.powersetCard_nonempty.mpr (by decide))
        (Optimization.subsetValueSum fun i ↦ residualSq F i (sol 1)) := by
      refine (Finset.le_inf'_iff _ _).mpr fun C hC ↦ ?_
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hC).2
      rw [Optimization.subsetValueSum_def, Finset.sum_singleton]
      fin_cases i <;>
        simp [F, sol, t, y, residualSq_apply, modelResidual_apply, linearModel_apply] <;>
        norm_num
    have hle : ((Finset.univ : Finset (Fin 3)).powersetCard 1).inf'
        (Finset.powersetCard_nonempty.mpr (by decide))
        (Optimization.subsetValueSum fun i ↦ residualSq F i (sol 1)) ≤
        Optimization.subsetValueSum (fun i ↦ residualSq F i (sol 1)) {1} :=
      Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩)
    have h1 : Optimization.subsetValueSum (fun i ↦ residualSq F i (sol 1)) {1} = 1 / 2 := by
      rw [Optimization.subsetValueSum_def, Finset.sum_singleton]
      simp [F, sol, t, y, residualSq_apply, modelResidual_apply, linearModel_apply]
      norm_num
    exact le_antisymm (hle.trans_eq h1) hge
  have hS3_eq : lovoLeastSquaresObj F 3 (sol 3) = 8 := by
    rw [lovoLeastSquaresObj_card, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [F, sol, t, y, modelResidual_apply, linearModel_apply]; norm_num
  have hlt21 : lovoLeastSquaresObj F 2 (sol 2) < lovoLeastSquaresObj F 1 (sol 1) := by
    rw [hS2_zero, hS1_eq]; norm_num
  have hnot1 : ¬ IsMinOn (lovoLeastSquaresObj F 1) Set.univ (sol 1) :=
    not_isMinOn_of_lovoLeastSquaresObj_gt (by decide : 1 ≤ 2) hlt21
  have helim1 : raffElimFirstPass F sol converged 3 1 = true :=
    (raffElimFirstPass_eq_true_iff _ _ _ _ _).mpr (Or.inr ⟨2, by decide, rfl, hlt21⟩)
  have hsurvFirst : raffSurviveFirst F sol converged 0 3 = {0, 2, 3} := by
    ext q
    simp only [mem_raffSurviveFirst_iff, Finset.mem_Icc, Finset.mem_Ioc,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq0, hq3⟩, _, hle⟩
      interval_cases q
      · simp
      · exact absurd (hle 2 (by decide) rfl) (not_le_of_gt hlt21)
      · simp
      · simp
    · rintro (rfl | rfl | rfl)
      · refine ⟨by decide, rfl, fun p hp _ ↦ ?_⟩
        rw [hS0, lovoLeastSquaresObj_eq_combLeastSquaresObj F (by omega)]
        exact combLeastSquaresObj_nonneg F p (sol p)
      · refine ⟨by decide, rfl, fun p hp _ ↦ ?_⟩
        have hp3 : p = 3 := by omega
        subst hp3; rw [hS2_zero, hS3_eq]; norm_num
      · refine ⟨by decide, rfl, fun p hp _ ↦ ?_⟩
        omega
  have helimPmax : raffElimPmax F sol converged 0 3 = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨_, _, _, hcard⟩ := (raffElimPmax_eq_true_iff _ _ _ _ _).mp htrue
    have herase : (raffSurviveFirst F sol converged 0 3).erase 3 = {0, 2} := by
      rw [hsurvFirst]; decide
    have hmem := raffBestBeforePmax_mem (F := F) (sol := sol) (converged := converged)
      (pMin := 0) (pMax := 3) (by rw [herase]; simp)
    rw [herase] at hmem
    have hsol_best : sol (raffBestBeforePmax F sol converged 0 3) = WithLp.toLp 2 ![1, 0] := by
      rcases Finset.mem_insert.mp hmem with h0 | h2
      · rw [h0]; simp [sol]
      · rw [Finset.mem_singleton.mp h2]; simp [sol]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
        |F (sol (raffBestBeforePmax F sol converged 0 3)) i| < |F (sol 3) i|) = {1} := by
      ext i
      rw [hsol_best]
      fin_cases i <;>
        simp [F, sol, t, y, modelResidual_apply, linearModel_apply] <;> norm_num
    rw [hfilt, Finset.card_singleton] at hcard
    norm_num at hcard
  have hsurv_iff : ∀ q ∈ Finset.Icc 0 3,
      raffSurvives F sol converged 0 3 q = true ↔ q = 0 ∨ q = 2 ∨ q = 3 := fun q _ ↦ by
    rw [raffSurvives_eq_true_iff, hsurvFirst, helimPmax]; simp
  have hsurv0 : raffSurvives F sol converged 0 3 0 = true :=
    (hsurv_iff 0 (by decide)).mpr (Or.inl rfl)
  have hsurv2 : raffSurvives F sol converged 0 3 2 = true :=
    (hsurv_iff 2 (by decide)).mpr (Or.inr (Or.inl rfl))
  have hsurv3 : raffSurvives F sol converged 0 3 3 = true :=
    (hsurv_iff 3 (by decide)).mpr (Or.inr (Or.inr rfl))
  have hnsurv1 : raffSurvives F sol converged 0 3 1 = false := by
    by_contra h
    rcases (hsurv_iff 1 (by decide)).mp (Bool.eq_true_of_not_eq_false h) with h1 | h1 | h1 <;>
      omega
  have htop1L : ∀ q, M 1 q = ⊤ := fun q ↦ by
    by_contra hne
    have hs := ((raffSimilarity_ne_top_iff F sol converged 0 3 1 q).mp hne).1
    rw [hnsurv1] at hs; cases hs
  have htop1R : ∀ p, M p 1 = ⊤ := fun p ↦ by
    by_contra hne
    have hs := ((raffSimilarity_ne_top_iff F sol converged 0 3 p 1).mp hne).2
    rw [hnsurv1] at hs; cases hs
  have hnorm02 : ‖sol 0 - sol 2‖ = 0 := by
    have heq : sol 0 = sol 2 := by simp [sol]
    rw [heq, sub_self, norm_zero]
  have hnorm03 : ‖sol 0 - sol 3‖ = 4 := by
    have hsq : ∑ i : Fin 2, ‖(sol 0 - sol 3) i‖ ^ 2 = 4 ^ 2 := by
      rw [Fin.sum_univ_two]; simp [sol]; norm_num
    rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_sq (by norm_num)]
  have hnorm23 : ‖sol 2 - sol 3‖ = 4 := by
    have heq : sol 0 = sol 2 := by simp [sol]
    rw [← heq, hnorm03]
  have hpairs : raffLowerTriPairs M 0 3 = {(2, 0), (3, 0), (3, 2)} := by
    ext ⟨a, b⟩
    rw [mem_raffLowerTriPairs_iff]
    simp only [M, raffSimilarity_ne_top_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hb0, hba, ha3, ha, hb⟩
      have ha' := (hsurv_iff a (Finset.mem_Icc.mpr ⟨hb0.trans hba.le, ha3⟩)).mp ha
      have hb' := (hsurv_iff b (Finset.mem_Icc.mpr ⟨hb0, hba.le.trans ha3⟩)).mp hb
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by decide, by decide, by decide, hsurv2, hsurv0⟩
      · exact ⟨by decide, by decide, by decide, hsurv3, hsurv0⟩
      · exact ⟨by decide, by decide, by decide, hsurv3, hsurv2⟩
  have heps_eq : eps = (8 / 3 : ℝ) / (1 + Real.sqrt 3) := by
    dsimp only [eps]
    rw [raffAdaptiveTol_def]
    have hne : (raffLowerTriPairs M 0 3).Nonempty := by rw [hpairs]; simp
    simp only [hne, ↓reduceDIte]
    have hM20 : WithTop.untopD 0 (M 2 0) = 0 := by
      dsimp only [M]; rw [raffSimilarity_of_survives hsurv2 hsurv0, norm_sub_rev, hnorm02]; rfl
    have hM30 : WithTop.untopD 0 (M 3 0) = 4 := by
      dsimp only [M]; rw [raffSimilarity_of_survives hsurv3 hsurv0, norm_sub_rev, hnorm03]; rfl
    have hM32 : WithTop.untopD 0 (M 3 2) = 4 := by
      dsimp only [M]; rw [raffSimilarity_of_survives hsurv3 hsurv2, norm_sub_rev, hnorm23]; rfl
    have hinf : (raffLowerTriPairs M 0 3).inf' hne (fun pq ↦ WithTop.untopD 0 (M pq.1 pq.2)) =
        0 := by
      have heq_set : (raffLowerTriPairs M 0 3).inf' hne
          (fun pq ↦ WithTop.untopD 0 (M pq.1 pq.2)) =
          ({(2, 0), (3, 0), (3, 2)} : Finset (ℕ × ℕ)).inf' (by simp)
            (fun pq ↦ WithTop.untopD 0 (M pq.1 pq.2)) := by
        congr 1
      rw [heq_set, Finset.inf'_insert (H := by simp), Finset.inf'_insert (H := by simp),
        Finset.inf'_singleton]
      dsimp only; rw [hM20, hM30, hM32]; norm_num
    have hsum : (∑ pq ∈ raffLowerTriPairs M 0 3, WithTop.untopD 0 (M pq.1 pq.2)) = 8 := by
      rw [hpairs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, hM20, hM30, hM32]; norm_num
    have hcard : (raffLowerTriPairs M 0 3).card = 3 := by rw [hpairs]; decide
    rw [hinf, hsum, hcard]; norm_num
  have heps_pos : 0 < eps := by rw [heps_eq]; positivity
  have heps_lt : eps < 4 := by
    rw [heps_eq]
    have hsqrt : 1 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hden : 2 ≤ 1 + Real.sqrt 3 := by linarith
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden).trans_lt (by norm_num)
  have hM02 : M 0 2 = (0 : ℝ) := by
    dsimp only [M]; rw [raffSimilarity_of_survives hsurv0 hsurv2, hnorm02]
  have hM20 : M 2 0 = (0 : ℝ) := by
    dsimp only [M]; rw [raffSimilarity_of_survives hsurv2 hsurv0, norm_sub_rev, hnorm02]
  have hM03 : M 0 3 = (4 : ℝ) := by
    dsimp only [M]; rw [raffSimilarity_of_survives hsurv0 hsurv3, hnorm03]
  have hM30 : M 3 0 = (4 : ℝ) := by
    dsimp only [M]; rw [raffSimilarity_of_survives hsurv3 hsurv0, norm_sub_rev, hnorm03]
  have hM23 : M 2 3 = (4 : ℝ) := by
    dsimp only [M]; rw [raffSimilarity_of_survives hsurv2 hsurv3, hnorm23]
  have hM32 : M 3 2 = (4 : ℝ) := by
    dsimp only [M]; rw [raffSimilarity_of_survives hsurv3 hsurv2, norm_sub_rev, hnorm23]
  have hM00 : M 0 0 = (0 : ℝ) := raffSimilarity_self_of_survives hsurv0
  have hM22 : M 2 2 = (0 : ℝ) := raffSimilarity_self_of_survives hsurv2
  have hM33 : M 3 3 = (0 : ℝ) := raffSimilarity_self_of_survives hsurv3
  have hC0 : raffVoteCount M 0 3 eps 0 = 2 := by
    rw [raffVoteCount_eq_card_of_subset M 0 3 eps 0 (S := {0, 2}) (by decide)]
    · decide
    · intro q hq; obtain ⟨_, hq3⟩ := Finset.mem_Icc.mp hq
      interval_cases q
      · rw [hM00, WithTop.coe_lt_coe]; simp [heps_pos]
      · rw [htop1R 0]; simp
      · rw [hM02, WithTop.coe_lt_coe]; simp [heps_pos]
      · rw [hM03, WithTop.coe_lt_coe]; simp [not_lt_of_gt heps_lt]
  have hC1 : raffVoteCount M 0 3 eps 1 = 0 := by
    rw [raffVoteCount_eq_card_of_subset M 0 3 eps 1 (S := ∅) (by decide)]
    · rfl
    · intro q _; rw [htop1L q]; simp
  have hC2 : raffVoteCount M 0 3 eps 2 = 2 := by
    rw [raffVoteCount_eq_card_of_subset M 0 3 eps 2 (S := {0, 2}) (by decide)]
    · decide
    · intro q hq; obtain ⟨_, hq3⟩ := Finset.mem_Icc.mp hq
      interval_cases q
      · rw [hM20, WithTop.coe_lt_coe]; simp [heps_pos]
      · rw [htop1R 2]; simp
      · rw [hM22, WithTop.coe_lt_coe]; simp [heps_pos]
      · rw [hM23, WithTop.coe_lt_coe]; simp [not_lt_of_gt heps_lt]
  have hC3 : raffVoteCount M 0 3 eps 3 = 1 := by
    rw [raffVoteCount_eq_card_of_subset M 0 3 eps 3 (S := {3}) (by decide)]
    · rfl
    · intro q hq; obtain ⟨_, hq3⟩ := Finset.mem_Icc.mp hq
      interval_cases q
      · rw [hM30, WithTop.coe_lt_coe]; simp [not_lt_of_gt heps_lt]
      · rw [htop1R 3]; simp
      · rw [hM32, WithTop.coe_lt_coe]; simp [not_lt_of_gt heps_lt]
      · rw [hM33, WithTop.coe_lt_coe]; simp [heps_pos]
  have hsel : raffSelect M 0 3 eps = 2 := by
    obtain ⟨hs_mem, hs_max, hs_tie⟩ := raffSelect_spec M (by decide : 0 ≤ 3) eps
    have hC_s_ge : 2 ≤ raffVoteCount M 0 3 eps (raffSelect M 0 3 eps) := by
      rw [← hC2]; exact hs_max 2 (by decide)
    obtain ⟨_, hs3⟩ := Finset.mem_Icc.mp hs_mem
    interval_cases h : raffSelect M 0 3 eps
    · exact absurd (hs_tie 2 (by decide) (by rw [hC0, hC2])) (by decide)
    · rw [hC1] at hC_s_ge; omega
    · rfl
    · rw [hC3] at hC_s_ge; omega
  have hsol_eq : raffSelectedSol F sol converged 0 3 eps = sol 2 := by
    rw [raffSelectedSol_def]; exact congrArg sol hsel
  have hadj : adjustmentError linearModel (fun i ↦ (t i) 0) y {0, 1} (sol 2) = 0 := by
    rw [adjustmentError_def, Finset.sum_pair (by decide)]
    simp [sol, t, y, linearModel_apply]
  exact ⟨hmin0, hmin2, hlt21, hnot1, helim1, hsurvFirst, helimPmax, hsurv_iff,
    heps_pos, heps_lt, hsel, hsol_eq, hadj⟩

end Witness

end Papers.arxiv_1911_13078
