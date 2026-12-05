module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Scott, Eric Mjolsness, "Novel
   diffusion-derived distance measures for graphs", arXiv:1909.04203 (v1),
   https://arxiv.org/abs/1909.04203. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_1909_04203.SpectralAssignment
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossing Uniqueness, Matching Agreement, and Frontier Optimization

Formalization of Lemma 2 (`lem:unique_soln`), Lemma 3 (`lem:mono_incr`), Lemma 4
(`GDWEC.tex:1120-1162`), Theorem 5 (`thm:matching_agreement`), Theorem 6 (`GDWEC.tex:1166-1170`),
and the `Merge-Soln` / frontier upper-bound invariants (Algorithms 1–2, `alg:linear_alg`,
`alg:exponential_alg`) from Section 4 (`GDWEC.tex:818-965`, `1067-1172`) of C. B. Scott and
E. Mjolsness, *Novel diffusion-derived distance measures for graphs* (`arXiv:1909.04203v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1909_04203.matchingQuadCoeff`, `Papers.arxiv_1909_04203.matchingCrossCoeff`,
  `Papers.arxiv_1909_04203.matchingLinearCost_sub_eq`,
  `Papers.arxiv_1909_04203.unique_positive_crossing`,
  `Papers.arxiv_1909_04203.matchingLinearCost_eq_iff_sq_eq`,
  `Papers.arxiv_1909_04203.matchingLinearCost_eq_iff_eq_sqrt`,
  `Papers.arxiv_1909_04203.eq_or_forall_matchingLinearCost_eq`.
* `Papers.arxiv_1909_04203.swap_cost_le_of_monotone`,
  `Papers.arxiv_1909_04203.swap_cost_lt_of_lt`,
  `Papers.arxiv_1909_04203.strictMono_of_optimal_of_strictMono`,
  `Papers.arxiv_1909_04203.exists_monotone_optimal_matching`.
* `Papers.arxiv_1909_04203.optimal_matching_eigenvalue_shift_le`,
  `Papers.arxiv_1909_04203.optimal_matching_eigenvalue_shift_le_midpoint`,
  `Papers.arxiv_1909_04203.optimal_matching_shift_le`,
  `Papers.arxiv_1909_04203.optimal_matching_shift_le_midpoint`,
  `Papers.arxiv_1909_04203.matching_agreement_of_interval`,
  `Papers.arxiv_1909_04203.exists_agreed_optimal_matching_of_interval`,
  `Papers.arxiv_1909_04203.lower_hull_interval_optimality`,
  `Papers.arxiv_1909_04203.lower_hull_dichotomy`.
* `Papers.arxiv_1909_04203.agreedIndices`,
  `Papers.arxiv_1909_04203.mergeSolnEmbedding`,
  `Papers.arxiv_1909_04203.subpermOfEmbedding_mergeSolnEmbedding`,
  `Papers.arxiv_1909_04203.mergeSoln_agreed_decomposition`,
  `Papers.arxiv_1909_04203.mergeSoln_optimal_of_subproblem_optimal`,
  `Papers.arxiv_1909_04203.lower_hull_interval_optimality_of_mergeSoln_eq`,
  `Papers.arxiv_1909_04203.linearFrontier_upper_bound`,
  `Papers.arxiv_1909_04203.exponentialSweep_upper_bound`.

## Source correspondence

* `GDWEC.tex:818-926`: `mergeSolnEmbedding`, `mergeSoln_agreed_decomposition`,
  `mergeSoln_optimal_of_subproblem_optimal`, `lower_hull_interval_optimality_of_mergeSoln_eq`,
  `linearFrontier_upper_bound`, `exponentialSweep_upper_bound`
  (Algorithms 1–2, `alg:linear_alg`, `alg:exponential_alg`).
* `GDWEC.tex:1067-1101`: `matchingLinearCost_sub_eq`, `unique_positive_crossing`,
  `matchingLinearCost_eq_iff_sq_eq`, `matchingLinearCost_eq_iff_eq_sqrt`
  (Lemma 2, `lem:unique_soln`).
* `GDWEC.tex:1103-1170`: `swap_cost_le_of_monotone`, `exists_monotone_optimal_matching`,
  `optimal_matching_shift_le`, `optimal_matching_shift_le_midpoint`,
  `matching_agreement_of_interval`, `lower_hull_interval_optimality`
  (Lemma 3 `lem:mono_incr`, Lemma 4, Theorem 5 `thm:matching_agreement`, Theorem 6).
-/

public section

namespace Papers.arxiv_1909_04203

/-! ### 4. Crossing Uniqueness and 2-Opt Monotonicity -/

section CrossingAndMonotonicity

variable {n₁ n₂ : ℕ}

/-- Quadratic target-eigenvalue sum `A(σ) = ∑_j (λ₂(σ(j)))^2` (`GDWEC.tex:1086-1096`). -/
def matchingQuadCoeff (lam₂ : Fin n₂ → ℝ) (σ : Fin n₁ ↪ Fin n₂) : ℝ :=
  ∑ j : Fin n₁, (lam₂ (σ j)) ^ 2

/-- Definitional unfolding of `matchingQuadCoeff`. -/
theorem matchingQuadCoeff_def (lam₂ : Fin n₂ → ℝ) (σ : Fin n₁ ↪ Fin n₂) :
    matchingQuadCoeff lam₂ σ = ∑ j : Fin n₁, (lam₂ (σ j)) ^ 2 := by
  unfold matchingQuadCoeff
  rfl

/-- Characterization of `matchingQuadCoeff`. -/
@[simp, grind =]
theorem matchingQuadCoeff_apply (lam₂ : Fin n₂ → ℝ) (σ : Fin n₁ ↪ Fin n₂) :
    matchingQuadCoeff lam₂ σ = ∑ j : Fin n₁, (lam₂ (σ j)) ^ 2 := by
  rw [matchingQuadCoeff_def]

/-- Cross-eigenvalue sum `C(σ) = ∑_j λ₁(j) λ₂(σ(j))` (`GDWEC.tex:1089-1096`). -/
def matchingCrossCoeff (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ) (σ : Fin n₁ ↪ Fin n₂) : ℝ :=
  ∑ j : Fin n₁, lam₁ j * lam₂ (σ j)

/-- Definitional unfolding of `matchingCrossCoeff`. -/
theorem matchingCrossCoeff_def (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) :
    matchingCrossCoeff lam₁ lam₂ σ = ∑ j : Fin n₁, lam₁ j * lam₂ (σ j) := by
  unfold matchingCrossCoeff
  rfl

/-- Characterization of `matchingCrossCoeff`. -/
@[simp, grind =]
theorem matchingCrossCoeff_apply (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) :
    matchingCrossCoeff lam₁ lam₂ σ = ∑ j : Fin n₁, lam₁ j * lam₂ (σ j) := by
  rw [matchingCrossCoeff_def]

/-- Rational-quadratic expansion of `matchingLinearCost` (`eqn:f_terms`, `GDWEC.tex:998-1002`). -/
theorem matchingLinearCost_eq_quad_decomp (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) {α : ℝ} (hα : α ≠ 0) :
    matchingLinearCost lam₁ lam₂ σ α =
      (1 / α ^ 2) * (∑ j : Fin n₁, (lam₁ j) ^ 2) +
        α ^ 2 * matchingQuadCoeff lam₂ σ - 2 * matchingCrossCoeff lam₁ lam₂ σ := by
  rw [matchingLinearCost_apply, matchingQuadCoeff_def, matchingCrossCoeff_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp
  ring

/-- Exact pairwise cost-difference identity `f_{σ₁}(α) - f_{σ₂}(α) = α^2 (A₁ - A₂) + 2 (C₂ - C₁)`
(`GDWEC.tex:1085-1096`). -/
theorem matchingLinearCost_sub_eq (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ₁ σ₂ : Fin n₁ ↪ Fin n₂) {α : ℝ} (hα : α ≠ 0) :
    matchingLinearCost lam₁ lam₂ σ₁ α - matchingLinearCost lam₁ lam₂ σ₂ α =
      α ^ 2 * (matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂) +
        2 * (matchingCrossCoeff lam₁ lam₂ σ₂ - matchingCrossCoeff lam₁ lam₂ σ₁) := by
  rw [matchingLinearCost_eq_quad_decomp lam₁ lam₂ σ₁ hα,
    matchingLinearCost_eq_quad_decomp lam₁ lam₂ σ₂ hα]
  ring

/-- **Crossing Lemma (`lem:unique_soln`, `GDWEC.tex:1067-1101`)**: when `A(σ₁) ≠ A(σ₂)`, the
cost curves `matchingLinearCost lam₁ lam₂ σ₁` and `matchingLinearCost lam₁ lam₂ σ₂` intersect at
at most one positive `α > 0`. -/
theorem unique_positive_crossing {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    (hA : matchingQuadCoeff lam₂ σ₁ ≠ matchingQuadCoeff lam₂ σ₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (heq₁ : matchingLinearCost lam₁ lam₂ σ₁ α₁ = matchingLinearCost lam₁ lam₂ σ₂ α₁)
    (heq₂ : matchingLinearCost lam₁ lam₂ σ₁ α₂ = matchingLinearCost lam₁ lam₂ σ₂ α₂) :
    α₁ = α₂ := by
  have hsub₁ := matchingLinearCost_sub_eq lam₁ lam₂ σ₁ σ₂ hα₁.ne'
  have hsub₂ := matchingLinearCost_sub_eq lam₁ lam₂ σ₁ σ₂ hα₂.ne'
  rw [heq₁, sub_self] at hsub₁
  rw [heq₂, sub_self] at hsub₂
  have hdiff : (α₁ ^ 2 - α₂ ^ 2) * (matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂) = 0 :=
    by linear_combination hsub₂ - hsub₁
  have hsq : α₁ ^ 2 = α₂ ^ 2 := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · exact (hA (sub_eq_zero.mp h2)).elim
  nlinarith

/-- Full crossing dichotomy: any two cost curves that agree at two distinct positive values of
`α` coincide identically for all `α : ℝ`. -/
theorem eq_or_forall_matchingLinearCost_eq {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (heq₁ : matchingLinearCost lam₁ lam₂ σ₁ α₁ = matchingLinearCost lam₁ lam₂ σ₂ α₁)
    (heq₂ : matchingLinearCost lam₁ lam₂ σ₁ α₂ = matchingLinearCost lam₁ lam₂ σ₂ α₂) :
    α₁ = α₂ ∨ ∀ α : ℝ, matchingLinearCost lam₁ lam₂ σ₁ α = matchingLinearCost lam₁ lam₂ σ₂ α := by
  by_cases hA : matchingQuadCoeff lam₂ σ₁ = matchingQuadCoeff lam₂ σ₂
  · right
    have hsub₁ := matchingLinearCost_sub_eq lam₁ lam₂ σ₁ σ₂ hα₁.ne'
    rw [heq₁, sub_self, hA, sub_self, mul_zero, zero_add] at hsub₁
    have hC : matchingCrossCoeff lam₁ lam₂ σ₂ = matchingCrossCoeff lam₁ lam₂ σ₁ := by linarith
    intro α
    by_cases hα : α = 0
    · subst hα; simp [matchingLinearCost_apply]
    · have hsub := matchingLinearCost_sub_eq lam₁ lam₂ σ₁ σ₂ hα
      rw [hA, hC, sub_self, sub_self, mul_zero, mul_zero, add_zero] at hsub
      exact sub_eq_zero.mp hsub
  · exact Or.inl (unique_positive_crossing hA hα₁ hα₂ heq₁ heq₂)

/-- Exact crossing equation (`lem:unique_soln`, `GDWEC.tex:1096-1100`): when `α ≠ 0` and
`A(σ₁) ≠ A(σ₂)`, `f_{σ₁}(α) = f_{σ₂}(α)` iff `α^2 = 2 (C₁ - C₂) / (A₁ - A₂)`. -/
theorem matchingLinearCost_eq_iff_sq_eq {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    (hA : matchingQuadCoeff lam₂ σ₁ ≠ matchingQuadCoeff lam₂ σ₂)
    {α : ℝ} (hα : α ≠ 0) :
    matchingLinearCost lam₁ lam₂ σ₁ α = matchingLinearCost lam₁ lam₂ σ₂ α ↔
      α ^ 2 = 2 * (matchingCrossCoeff lam₁ lam₂ σ₁ - matchingCrossCoeff lam₁ lam₂ σ₂) /
        (matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂) := by
  have hsub := matchingLinearCost_sub_eq lam₁ lam₂ σ₁ σ₂ hα
  have hdiff : matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂ ≠ 0 := sub_ne_zero.mpr hA
  rw [← sub_eq_zero, hsub]
  constructor
  · intro h
    have hmul : α ^ 2 * (matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂) =
        2 * (matchingCrossCoeff lam₁ lam₂ σ₁ - matchingCrossCoeff lam₁ lam₂ σ₂) := by
      linarith
    exact (eq_div_iff hdiff).mpr hmul
  · intro h
    have hmul : α ^ 2 * (matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂) =
        2 * (matchingCrossCoeff lam₁ lam₂ σ₁ - matchingCrossCoeff lam₁ lam₂ σ₂) :=
      (eq_div_iff hdiff).mp h
    linarith

/-- Positive crossing root (`lem:unique_soln`, `GDWEC.tex:1098`): when `α > 0`, `A(σ₁) ≠ A(σ₂)`,
and `0 < 2 (C₁ - C₂) / (A₁ - A₂)`, `f_{σ₁}(α) = f_{σ₂}(α)` iff
`α = √(2 (C₁ - C₂) / (A₁ - A₂))`. -/
theorem matchingLinearCost_eq_iff_eq_sqrt {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    (hA : matchingQuadCoeff lam₂ σ₁ ≠ matchingQuadCoeff lam₂ σ₂)
    {α : ℝ} (hα : 0 < α)
    (hratio : 0 < 2 * (matchingCrossCoeff lam₁ lam₂ σ₁ - matchingCrossCoeff lam₁ lam₂ σ₂) /
      (matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂)) :
    matchingLinearCost lam₁ lam₂ σ₁ α = matchingLinearCost lam₁ lam₂ σ₂ α ↔
      α = Real.sqrt (2 * (matchingCrossCoeff lam₁ lam₂ σ₁ - matchingCrossCoeff lam₁ lam₂ σ₂) /
        (matchingQuadCoeff lam₂ σ₁ - matchingQuadCoeff lam₂ σ₂)) := by
  rw [matchingLinearCost_eq_iff_sq_eq hA hα.ne']
  constructor
  · intro hsq
    rw [← hsq, Real.sqrt_sq hα.le]
  · intro heq
    rw [heq, Real.sq_sqrt hratio.le]

/-- Exact 2-opt swap cost identity for `α ≠ 0`. -/
theorem swap_cost_sub_eq (a₁ a₂ b₁ b₂ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    (((1 / α) * a₁ - α * b₂) ^ 2 + ((1 / α) * a₂ - α * b₁) ^ 2) -
      (((1 / α) * a₁ - α * b₁) ^ 2 + ((1 / α) * a₂ - α * b₂) ^ 2) =
      2 * (a₂ - a₁) * (b₂ - b₁) := by
  field_simp
  ring

/-- **2-Opt Uncrossing Inequality (`lem:mono_incr`, `GDWEC.tex:1109-1116`)**: for sorted
eigenvalues `Monotone lam₁` and `Monotone lam₂` and `α > 0`, uncrossing a pair `(j₁, i₂), (j₂, i₁)`
with `j₁ ≤ j₂` and `i₁ ≤ i₂` never increases the linear assignment cost. -/
theorem swap_cost_le_of_monotone {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₁ : Monotone lam₁) (h₂ : Monotone lam₂) {α : ℝ} (hα : 0 < α)
    {j₁ j₂ : Fin n₁} {i₁ i₂ : Fin n₂} (hj : j₁ ≤ j₂) (hi : i₁ ≤ i₂) :
    ((1 / α) * lam₁ j₁ - α * lam₂ i₁) ^ 2 + ((1 / α) * lam₁ j₂ - α * lam₂ i₂) ^ 2 ≤
      ((1 / α) * lam₁ j₁ - α * lam₂ i₂) ^ 2 + ((1 / α) * lam₁ j₂ - α * lam₂ i₁) ^ 2 := by
  have hsub := swap_cost_sub_eq (lam₁ j₁) (lam₁ j₂) (lam₂ i₁) (lam₂ i₂) hα.ne'
  have hprod : 0 ≤ 2 * (lam₁ j₂ - lam₁ j₁) * (lam₂ i₂ - lam₂ i₁) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (h₁ hj))) (sub_nonneg.mpr (h₂ hi))
  linarith

/-- Strict 2-opt uncrossing inequality when `lam₁ j₁ < lam₁ j₂`, `lam₂ i₁ < lam₂ i₂`, and
`0 < α` (`GDWEC.tex:1115`). -/
theorem swap_cost_lt_of_lt {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {α : ℝ} (hα : 0 < α) {j₁ j₂ : Fin n₁} {i₁ i₂ : Fin n₂}
    (hj : lam₁ j₁ < lam₁ j₂) (hi : lam₂ i₁ < lam₂ i₂) :
    ((1 / α) * lam₁ j₁ - α * lam₂ i₁) ^ 2 + ((1 / α) * lam₁ j₂ - α * lam₂ i₂) ^ 2 <
      ((1 / α) * lam₁ j₁ - α * lam₂ i₂) ^ 2 + ((1 / α) * lam₁ j₂ - α * lam₂ i₁) ^ 2 := by
  have hsub := swap_cost_sub_eq (lam₁ j₁) (lam₁ j₂) (lam₂ i₁) (lam₂ i₂) hα.ne'
  have hprod : 0 < 2 * (lam₁ j₂ - lam₁ j₁) * (lam₂ i₂ - lam₂ i₁) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hj)) (sub_pos.mpr hi)
  linarith

/-- **Strict Monotonicity of Optimal Matchings (`lem:mono_incr`, `GDWEC.tex:1109-1116`)**: when
both eigenvalue lists are strictly increasing and `α > 0`, every optimal matching is strictly
increasing. -/
theorem strictMono_of_optimal_of_strictMono {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₁ : StrictMono lam₁) (h₂ : StrictMono lam₂) {α : ℝ} (hα : 0 < α)
    {σ : Fin n₁ ↪ Fin n₂}
    (hopt : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ α ≤ matchingLinearCost lam₁ lam₂ τ α) :
    StrictMono σ := by
  intro j₁ j₂ hj
  by_contra hnot
  have hgt : σ j₂ < σ j₁ := lt_of_le_of_ne (not_lt.mp hnot) (σ.injective.ne hj.ne')
  let τ : Fin n₁ ↪ Fin n₂ := (Equiv.swap j₁ j₂).toEmbedding.trans σ
  have hle := hopt τ
  have hdiff : matchingLinearCost lam₁ lam₂ τ α < matchingLinearCost lam₁ lam₂ σ α := by
    rw [matchingLinearCost_apply, matchingLinearCost_apply]
    have hne : j₁ ≠ j₂ := hj.ne
    let rest := (Finset.univ.erase j₂).erase j₁
    have hj₁_mem : j₁ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hsum : ∀ f : Fin n₁ → ℝ, ∑ j : Fin n₁, f j = f j₁ + f j₂ + ∑ j ∈ rest, f j := fun f ↦ by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ j₂),
        ← Finset.add_sum_erase _ f hj₁_mem]
      ring
    rw [hsum, hsum]
    have hrest : ∑ j ∈ rest, ((1 / α) * lam₁ j - α * lam₂ (τ j)) ^ 2 =
        ∑ j ∈ rest, ((1 / α) * lam₁ j - α * lam₂ (σ j)) ^ 2 := by
      refine Finset.sum_congr rfl fun j hjmem ↦ ?_
      have hj₁' : j ≠ j₁ := (Finset.mem_erase.mp hjmem).1
      have hj₂' : j ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1
      simp [τ, Equiv.swap_apply_of_ne_of_ne hj₁' hj₂']
    have hpair : ((1 / α) * lam₁ j₁ - α * lam₂ (τ j₁)) ^ 2 +
        ((1 / α) * lam₁ j₂ - α * lam₂ (τ j₂)) ^ 2 <
        ((1 / α) * lam₁ j₁ - α * lam₂ (σ j₁)) ^ 2 +
        ((1 / α) * lam₁ j₂ - α * lam₂ (σ j₂)) ^ 2 := by
      simp only [τ, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact swap_cost_lt_of_lt hα (h₁ hj) (h₂ hgt)
    linarith
  linarith

/-- **Existence of a Strictly Monotone Optimal Matching (`lem:mono_incr`, `GDWEC.tex:1109-1116`)**:
for any sorted eigenvalue lists `Monotone lam₁`, `Monotone lam₂` (allowing multiplicities),
`n₁ ≤ n₂`, and `α > 0`, there exists a strictly monotone embedding `σ : Fin n₁ ↪ Fin n₂`
minimizing `matchingLinearCost lam₁ lam₂ · α` over all embeddings. -/
theorem exists_monotone_optimal_matching {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₁ : Monotone lam₁) (h₂ : Monotone lam₂) (hcard : n₁ ≤ n₂) {α : ℝ} (hα : 0 < α) :
    ∃ σ : Fin n₁ ↪ Fin n₂, StrictMono σ ∧
      ∀ τ : Fin n₁ ↪ Fin n₂,
        matchingLinearCost lam₁ lam₂ σ α ≤ matchingLinearCost lam₁ lam₂ τ α := by
  have hne : (Finset.univ : Finset (Fin n₁ ↪ Fin n₂)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb hcard⟩
  obtain ⟨σ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Fin n₁ ↪ Fin n₂ ↦ matchingLinearCost lam₁ lam₂ τ α) hne
  let π : Equiv.Perm (Fin n₁) := Tuple.sort σ₀
  let σ : Fin n₁ ↪ Fin n₂ := π.toEmbedding.trans σ₀
  have hmono_σ : Monotone σ := Tuple.monotone_sort σ₀
  have hstrict : StrictMono σ := hmono_σ.strictMono_of_injective σ.injective
  have hquad : matchingQuadCoeff lam₂ σ = matchingQuadCoeff lam₂ σ₀ := by
    rw [matchingQuadCoeff_def, matchingQuadCoeff_def]
    exact Equiv.sum_comp π fun j ↦ (lam₂ (σ₀ j)) ^ 2
  have hmonovary : Monovary lam₁ (fun j ↦ lam₂ (σ j)) := h₁.monovary (h₂.comp hmono_σ)
  have hcross : matchingCrossCoeff lam₁ lam₂ σ₀ ≤ matchingCrossCoeff lam₁ lam₂ σ := by
    rw [matchingCrossCoeff_def, matchingCrossCoeff_def]
    have hle := hmonovary.sum_mul_comp_perm_le_sum_mul (σ := π.symm)
    have hperm : ∑ i : Fin n₁, lam₁ i * lam₂ (σ (π.symm i)) =
        ∑ j : Fin n₁, lam₁ j * lam₂ (σ₀ j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [σ]
    linarith
  have hcost_le : matchingLinearCost lam₁ lam₂ σ α ≤ matchingLinearCost lam₁ lam₂ σ₀ α := by
    have hsub := matchingLinearCost_sub_eq lam₁ lam₂ σ σ₀ hα.ne'
    rw [hquad, sub_self, mul_zero, zero_add] at hsub
    linarith
  exact ⟨σ, hstrict, fun τ ↦ hcost_le.trans (hmin τ (Finset.mem_univ τ))⟩

end CrossingAndMonotonicity

/-! ### 5. Interval Shift, Matching Agreement, Lower Hull, and Algorithm Invariants -/

section IntervalShiftAndAlgorithm

variable {n₁ n₂ : ℕ}

private def infEmbedding {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    (h₁ : StrictMono σ₁) (h₂ : StrictMono σ₂) : Fin n₁ ↪ Fin n₂ := by
  have hsm : StrictMono (fun j : Fin n₁ ↦ min (σ₁ j) (σ₂ j)) := fun _ _ hab ↦
    lt_min (lt_of_le_of_lt (min_le_left _ _) (h₁ hab))
      (lt_of_le_of_lt (min_le_right _ _) (h₂ hab))
  exact ⟨fun j ↦ min (σ₁ j) (σ₂ j), hsm.injective⟩

private def supEmbedding {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    (h₁ : StrictMono σ₁) (h₂ : StrictMono σ₂) : Fin n₁ ↪ Fin n₂ := by
  have hsm : StrictMono (fun j : Fin n₁ ↦ max (σ₁ j) (σ₂ j)) := fun _ _ hab ↦
    max_lt (lt_of_lt_of_le (h₁ hab) (le_max_left _ _))
      (lt_of_lt_of_le (h₂ hab) (le_max_right _ _))
  exact ⟨fun j ↦ max (σ₁ j) (σ₂ j), hsm.injective⟩

private theorem strictMono_infEmbedding {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    (h₁ : StrictMono σ₁) (h₂ : StrictMono σ₂) :
    StrictMono (infEmbedding h₁ h₂) := fun _ _ hab ↦
  lt_min (lt_of_le_of_lt (min_le_left _ _) (h₁ hab))
    (lt_of_le_of_lt (min_le_right _ _) (h₂ hab))

private theorem strictMono_supEmbedding {σ₁ σ₂ : Fin n₁ ↪ Fin n₂}
    (h₁ : StrictMono σ₁) (h₂ : StrictMono σ₂) :
    StrictMono (supEmbedding h₁ h₂) := fun _ _ hab ↦
  max_lt (lt_of_lt_of_le (h₁ hab) (le_max_left _ _))
    (lt_of_lt_of_le (h₂ hab) (le_max_right _ _))

/-- Core backward-run identity (`GDWEC.tex:1129-1158`): for any two strictly monotone optimal
matchings `σ₁` (at `α₁`) and `σ₂` (at `α₂`) with `0 < α₁ < α₂`, `Monotone lam₂`, and
`∀ i, lam₂ i ≤ 0`, every backward index `σ₂ j < σ₁ j` forces tied eigenvalues
`lam₂ (σ₂ j) = lam₂ (σ₁ j)`. -/
private theorem eq_lam₂_of_lt_of_optimal_shift
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₂ : Monotone lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₂ : StrictMono σ₂)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      StrictMono τ → matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₂ : ∀ τ : Fin n₁ ↪ Fin n₂,
      StrictMono τ → matchingLinearCost lam₁ lam₂ σ₂ α₂ ≤ matchingLinearCost lam₁ lam₂ τ α₂)
    {j : Fin n₁} (hj : σ₂ j < σ₁ j) :
    lam₂ (σ₂ j) = lam₂ (σ₁ j) := by
  have hα₂ : 0 < α₂ := hα₁.trans hα
  let τ₁ := infEmbedding hsm₁ hsm₂
  let τ₂ := supEmbedding hsm₁ hsm₂
  have hsum_le :
      (matchingLinearCost lam₁ lam₂ σ₁ α₁ - matchingLinearCost lam₁ lam₂ τ₁ α₁) +
        (matchingLinearCost lam₁ lam₂ σ₂ α₂ - matchingLinearCost lam₁ lam₂ τ₂ α₂) ≤ 0 :=
    add_nonpos (sub_nonpos.mpr (hopt₁ τ₁ (strictMono_infEmbedding hsm₁ hsm₂)))
      (sub_nonpos.mpr (hopt₂ τ₂ (strictMono_supEmbedding hsm₁ hsm₂)))
  have hterm_eq : ∀ k : Fin n₁,
      (((1 / α₁) * lam₁ k - α₁ * lam₂ (σ₁ k)) ^ 2 -
        ((1 / α₁) * lam₁ k - α₁ * lam₂ (τ₁ k)) ^ 2) +
      (((1 / α₂) * lam₁ k - α₂ * lam₂ (σ₂ k)) ^ 2 -
        ((1 / α₂) * lam₁ k - α₂ * lam₂ (τ₂ k)) ^ 2) =
        if σ₂ k < σ₁ k then
          (α₂ ^ 2 - α₁ ^ 2) * ((lam₂ (σ₂ k)) ^ 2 - (lam₂ (σ₁ k)) ^ 2)
        else 0 := by
    intro k
    by_cases hk : σ₂ k < σ₁ k
    · have hmin : τ₁ k = σ₂ k := min_eq_right hk.le
      have hmax : τ₂ k = σ₁ k := max_eq_left hk.le
      rw [hmin, hmax, ite_eq_left_iff.mpr fun hne ↦ (hne hk).elim]
      have hne₁ : α₁ ≠ 0 := hα₁.ne'
      have hne₂ : α₂ ≠ 0 := hα₂.ne'
      field_simp
      ring
    · have hle : σ₁ k ≤ σ₂ k := not_lt.mp hk
      have hmin : τ₁ k = σ₁ k := min_eq_left hle
      have hmax : τ₂ k = σ₂ k := max_eq_right hle
      rw [hmin, hmax, ite_eq_right_iff.mpr fun hlt ↦ (hk hlt).elim]
      ring
  have hsum_id :
      (matchingLinearCost lam₁ lam₂ σ₁ α₁ - matchingLinearCost lam₁ lam₂ τ₁ α₁) +
        (matchingLinearCost lam₁ lam₂ σ₂ α₂ - matchingLinearCost lam₁ lam₂ τ₂ α₂) =
        ∑ k : Fin n₁,
          if σ₂ k < σ₁ k then
            (α₂ ^ 2 - α₁ ^ 2) * ((lam₂ (σ₂ k)) ^ 2 - (lam₂ (σ₁ k)) ^ 2)
          else 0 := by
    simp only [matchingLinearCost_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hterm_eq k
  rw [hsum_id] at hsum_le
  have hα_sq_pos : 0 < α₂ ^ 2 - α₁ ^ 2 := by nlinarith
  have hterm_nonneg : ∀ k : Fin n₁,
      0 ≤ (if σ₂ k < σ₁ k then
        (α₂ ^ 2 - α₁ ^ 2) * ((lam₂ (σ₂ k)) ^ 2 - (lam₂ (σ₁ k)) ^ 2) else 0) := by
    intro k
    split_ifs with hk
    · have hmono_k : lam₂ (σ₂ k) ≤ lam₂ (σ₁ k) := h₂ hk.le
      have hnp₁ : lam₂ (σ₁ k) ≤ 0 := hnonpos (σ₁ k)
      exact mul_nonneg hα_sq_pos.le (sub_nonneg.mpr (by nlinarith))
    · exact le_rfl
  have hzero_all : ∀ k ∈ (Finset.univ : Finset (Fin n₁)),
      (if σ₂ k < σ₁ k then
        (α₂ ^ 2 - α₁ ^ 2) * ((lam₂ (σ₂ k)) ^ 2 - (lam₂ (σ₁ k)) ^ 2) else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp
      (le_antisymm hsum_le (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k))
  have hj_zero := hzero_all j (Finset.mem_univ j)
  rw [ite_eq_left_iff.mpr fun hne ↦ (hne hj).elim] at hj_zero
  have hsq_eq : (lam₂ (σ₂ j)) ^ 2 = (lam₂ (σ₁ j)) ^ 2 := by
    rcases mul_eq_zero.mp hj_zero with h1 | h2 <;> linarith
  have hmono_j : lam₂ (σ₂ j) ≤ lam₂ (σ₁ j) := h₂ hj.le
  have hnp₁ : lam₂ (σ₁ j) ≤ 0 := hnonpos (σ₁ j)
  have hnp₂ : lam₂ (σ₂ j) ≤ 0 := hnonpos (σ₂ j)
  nlinarith

/-- **Eigenvalue Interval Shift Lemma (`GDWEC.tex:1120-1162`)**: for `Monotone lam₂`,
`∀ i, lam₂ i ≤ 0`, and `0 < α₁ < α₂`, any strictly monotone optimal matchings `σ₁` at `α₁` and
`σ₂` at `α₂` satisfy `lam₂ (σ₁ j) ≤ lam₂ (σ₂ j)` for every `j` (even when `lam₂` has repeated
eigenvalues). -/
theorem optimal_matching_eigenvalue_shift_le
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₂ : Monotone lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₂ : StrictMono σ₂)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₂ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₂ α₂ ≤ matchingLinearCost lam₁ lam₂ τ α₂)
    (j : Fin n₁) :
    lam₂ (σ₁ j) ≤ lam₂ (σ₂ j) := by
  by_cases hj : σ₁ j ≤ σ₂ j
  · exact h₂ hj
  · exact (eq_lam₂_of_lt_of_optimal_shift h₂ hnonpos hα₁ hα hsm₁ hsm₂
      (fun τ _ ↦ hopt₁ τ) (fun τ _ ↦ hopt₂ τ) (not_le.mp hj)).symm.le

/-- **Index Interval Shift Lemma (`GDWEC.tex:1120-1162`)**: when `StrictMono lam₂`,
`∀ i, lam₂ i ≤ 0`, and `0 < α₁ < α₂`, any strictly monotone optimal matchings `σ₁` at `α₁` and
`σ₂` at `α₂` satisfy `σ₁ j ≤ σ₂ j` for every `j`. -/
theorem optimal_matching_shift_le
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₂ : StrictMono lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₂ : StrictMono σ₂)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₂ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₂ α₂ ≤ matchingLinearCost lam₁ lam₂ τ α₂)
    (j : Fin n₁) :
    σ₁ j ≤ σ₂ j :=
  h₂.le_iff_le.mp
    (optimal_matching_eigenvalue_shift_le h₂.monotone hnonpos hα₁ hα hsm₁ hsm₂ hopt₁ hopt₂ j)

/-- **Eigenvalue Midpoint-Shift Lemma (`GDWEC.tex:1120-1162`)**: specialization of
`optimal_matching_eigenvalue_shift_le` to `α₁ = α_star - ε` and `α₂ = α_star + ε`
(`0 < ε < α_star`). -/
theorem optimal_matching_eigenvalue_shift_le_midpoint
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₂ : Monotone lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    {α_star ε : ℝ} (hε : 0 < ε) (hε_lt : ε < α_star)
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₂ : StrictMono σ₂)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ (α_star - ε) ≤
        matchingLinearCost lam₁ lam₂ τ (α_star - ε))
    (hopt₂ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₂ (α_star + ε) ≤
        matchingLinearCost lam₁ lam₂ τ (α_star + ε))
    (j : Fin n₁) :
    lam₂ (σ₁ j) ≤ lam₂ (σ₂ j) :=
  optimal_matching_eigenvalue_shift_le h₂ hnonpos (sub_pos.mpr hε_lt) (by linarith)
    hsm₁ hsm₂ hopt₁ hopt₂ j

/-- **Index Midpoint-Shift Lemma (`GDWEC.tex:1120-1162`)**: specialization of
`optimal_matching_shift_le` to `α₁ = α_star - ε` and `α₂ = α_star + ε` (`0 < ε < α_star`) when
`StrictMono lam₂`. -/
theorem optimal_matching_shift_le_midpoint
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₂ : StrictMono lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    {α_star ε : ℝ} (hε : 0 < ε) (hε_lt : ε < α_star)
    {σ₁ σ₂ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₂ : StrictMono σ₂)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ (α_star - ε) ≤
        matchingLinearCost lam₁ lam₂ τ (α_star - ε))
    (hopt₂ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₂ (α_star + ε) ≤
        matchingLinearCost lam₁ lam₂ τ (α_star + ε))
    (j : Fin n₁) :
    σ₁ j ≤ σ₂ j :=
  optimal_matching_shift_le h₂ hnonpos (sub_pos.mpr hε_lt) (by linarith)
    hsm₁ hsm₂ hopt₁ hopt₂ j

/-- **Matching Agreement Theorem (`thm:matching_agreement`, `GDWEC.tex:1103-1164`)**: on the
open interval `0 < α₁ < α < α₃` with `StrictMono lam₂` and `∀ i, lam₂ i ≤ 0`, every strictly
monotone optimal matching `σ` at `α` satisfies `σ₁ j ≤ σ j ≤ σ₃ j`, hence agrees with `σ₁` and
`σ₃` on every index where `σ₁ j = σ₃ j`. -/
theorem matching_agreement_of_interval
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₂ : StrictMono lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    {α₁ α α₃ : ℝ} (hα₁ : 0 < α₁) (h₁ : α₁ < α) (h₃ : α < α₃)
    {σ₁ σ σ₃ : Fin n₁ ↪ Fin n₂}
    (hsm₁ : StrictMono σ₁) (hsm : StrictMono σ) (hsm₃ : StrictMono σ₃)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ α ≤ matchingLinearCost lam₁ lam₂ τ α)
    (hopt₃ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α₃ ≤ matchingLinearCost lam₁ lam₂ τ α₃)
    {j : Fin n₁} (hagree : σ₁ j = σ₃ j) :
    σ j = σ₁ j := by
  have hleft := optimal_matching_shift_le h₂ hnonpos hα₁ h₁ hsm₁ hsm hopt₁ hopt j
  have hright := optimal_matching_shift_le h₂ hnonpos (hα₁.trans h₁) h₃ hsm hsm₃ hopt hopt₃ j
  exact le_antisymm (hright.trans hagree.symm.le) hleft

/-- **Unconditional Closed-Interval Matching Agreement (`GDWEC.tex:959`, `1103-1164`)**: for
arbitrary `Monotone lam₁`, `Monotone lam₂` (allowing repeated eigenvalues and endpoint ties),
`∀ i, lam₂ i ≤ 0`, `n₁ ≤ n₂`, and `0 < α₁ ≤ α ≤ α₃`, if `σ₁` and `σ₃` are strictly monotone
optimal matchings at `α₁` and `α₃`, there exists a strictly monotone optimal matching `σ` at `α`
agreeing with `σ₁` and `σ₃` whenever `σ₁ j = σ₃ j`. -/
theorem exists_agreed_optimal_matching_of_interval
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₁ : Monotone lam₁) (h₂ : Monotone lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    (hcard : n₁ ≤ n₂) {α₁ α α₃ : ℝ} (hα₁ : 0 < α₁) (hIcc : α ∈ Set.Icc α₁ α₃)
    {σ₁ σ₃ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₃ : StrictMono σ₃)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₃ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α₃ ≤ matchingLinearCost lam₁ lam₂ τ α₃) :
    ∃ σ : Fin n₁ ↪ Fin n₂, StrictMono σ ∧
      (∀ τ : Fin n₁ ↪ Fin n₂,
        matchingLinearCost lam₁ lam₂ σ α ≤ matchingLinearCost lam₁ lam₂ τ α) ∧
      (∀ j : Fin n₁, σ₁ j = σ₃ j → σ j = σ₁ j) := by
  rcases eq_or_lt_of_le hIcc.1 with rfl | hlt₁
  · exact ⟨σ₁, hsm₁, hopt₁, fun _ _ ↦ rfl⟩
  rcases eq_or_lt_of_le hIcc.2 with rfl | hlt₃
  · exact ⟨σ₃, hsm₃, hopt₃, fun _ hj ↦ hj.symm⟩
  have hα : 0 < α := hα₁.trans hlt₁
  obtain ⟨σ₀, hsm₀, hopt₀⟩ := exists_monotone_optimal_matching h₁ h₂ hcard hα
  let σ' := supEmbedding hsm₁ hsm₀
  have hsm' : StrictMono σ' := strictMono_supEmbedding hsm₁ hsm₀
  have hcost' : matchingLinearCost lam₁ lam₂ σ' α = matchingLinearCost lam₁ lam₂ σ₀ α := by
    rw [matchingLinearCost_apply, matchingLinearCost_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : σ₀ j < σ₁ j
    · have hmax : σ' j = σ₁ j := max_eq_left hj.le
      have heig := eq_lam₂_of_lt_of_optimal_shift h₂ hnonpos hα₁ hlt₁ hsm₁ hsm₀
        (fun τ _ ↦ hopt₁ τ) (fun τ _ ↦ hopt₀ τ) hj
      rw [hmax, heig]
    · have hmax : σ' j = σ₀ j := max_eq_right (not_lt.mp hj)
      rw [hmax]
  have hopt' : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ' α ≤ matchingLinearCost lam₁ lam₂ τ α := fun τ ↦ by
    rw [hcost']; exact hopt₀ τ
  let σ := infEmbedding hsm' hsm₃
  have hsm : StrictMono σ := strictMono_infEmbedding hsm' hsm₃
  have hcost : matchingLinearCost lam₁ lam₂ σ α = matchingLinearCost lam₁ lam₂ σ' α := by
    rw [matchingLinearCost_apply, matchingLinearCost_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : σ₃ j < σ' j
    · have hmin : σ j = σ₃ j := min_eq_right hj.le
      have heig := eq_lam₂_of_lt_of_optimal_shift h₂ hnonpos hα hlt₃ hsm' hsm₃
        (fun τ _ ↦ hopt' τ) (fun τ _ ↦ hopt₃ τ) hj
      rw [hmin, heig]
    · have hmin : σ j = σ' j := min_eq_left (not_lt.mp hj)
      rw [hmin]
  refine ⟨σ, hsm, fun τ ↦ by rw [hcost]; exact hopt' τ, fun j hj ↦ ?_⟩
  have hle₁ : σ₁ j ≤ σ j := le_min (le_max_left _ _) hj.le
  have hle₃ : σ j ≤ σ₃ j := min_le_right _ _
  exact le_antisymm (hle₃.trans hj.symm.le) hle₁

private theorem matchingLinearCost_le_of_subinterval
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {β₁ β β₂ : ℝ} (hβ₁ : 0 < β₁) (h₁ : β₁ ≤ β) (h₂ : β ≤ β₂)
    {σ τ : Fin n₁ ↪ Fin n₂}
    (hopt₁ : matchingLinearCost lam₁ lam₂ σ β₁ ≤ matchingLinearCost lam₁ lam₂ τ β₁)
    (hopt₂ : matchingLinearCost lam₁ lam₂ σ β₂ ≤ matchingLinearCost lam₁ lam₂ τ β₂) :
    matchingLinearCost lam₁ lam₂ σ β ≤ matchingLinearCost lam₁ lam₂ τ β := by
  have hβ : 0 < β := lt_of_lt_of_le hβ₁ h₁
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ h₂
  have hsub₁ := matchingLinearCost_sub_eq lam₁ lam₂ τ σ hβ₁.ne'
  have hsub := matchingLinearCost_sub_eq lam₁ lam₂ τ σ hβ.ne'
  have hsub₂ := matchingLinearCost_sub_eq lam₁ lam₂ τ σ hβ₂.ne'
  have hg₁ : 0 ≤ matchingLinearCost lam₁ lam₂ τ β₁ - matchingLinearCost lam₁ lam₂ σ β₁ :=
    sub_nonneg.mpr hopt₁
  have hg₂ : 0 ≤ matchingLinearCost lam₁ lam₂ τ β₂ - matchingLinearCost lam₁ lam₂ σ β₂ :=
    sub_nonneg.mpr hopt₂
  have hsq₁ : β₁ ^ 2 ≤ β ^ 2 := by nlinarith
  have hsq₂ : β ^ 2 ≤ β₂ ^ 2 := by nlinarith
  by_cases hA : 0 ≤ matchingQuadCoeff lam₂ τ - matchingQuadCoeff lam₂ σ
  · have hmono := mul_le_mul_of_nonneg_right hsq₁ hA
    linarith
  · have hmono := mul_le_mul_of_nonpos_right hsq₂ (le_of_lt (not_le.mp hA))
    linarith

/-- **Lower-Hull Interval Optimality (`GDWEC.tex:1166-1170`)**: if `0 < α₁ ≤ α₂`, `σ₁` is
optimal at `α₁`, `σ₃` is optimal at `α₃`, and both `σ₁` and `σ₃` are optimal at `α₂`, then
`min (f_{σ₁}(α)) (f_{σ₃}(α))` is globally optimal over all matchings `σ` for every
`α ∈ [α₁, α₃]`. -/
theorem lower_hull_interval_optimality
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {α₁ α₂ α₃ : ℝ} (hα₁ : 0 < α₁) (h₁₂ : α₁ ≤ α₂)
    {σ₁ σ₃ : Fin n₁ ↪ Fin n₂}
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₂_left : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₂ ≤ matchingLinearCost lam₁ lam₂ τ α₂)
    (hopt₂_right : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α₂ ≤ matchingLinearCost lam₁ lam₂ τ α₂)
    (hopt₃ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α₃ ≤ matchingLinearCost lam₁ lam₂ τ α₃)
    {α : ℝ} (hα : α ∈ Set.Icc α₁ α₃) (τ : Fin n₁ ↪ Fin n₂) :
    min (matchingLinearCost lam₁ lam₂ σ₁ α) (matchingLinearCost lam₁ lam₂ σ₃ α) ≤
      matchingLinearCost lam₁ lam₂ τ α := by
  by_cases hle : α ≤ α₂
  · exact (min_le_left _ _).trans
      (matchingLinearCost_le_of_subinterval hα₁ hα.1 hle (hopt₁ τ) (hopt₂_left τ))
  · exact (min_le_right _ _).trans
      (matchingLinearCost_le_of_subinterval (lt_of_lt_of_le hα₁ h₁₂)
        (le_of_lt (not_le.mp hle)) hα.2 (hopt₂_right τ) (hopt₃ τ))

/-- **Lower-Hull Dichotomy (`GDWEC.tex:1166-1170`)**: if `σ₁` is optimal at `α₁`, `σ₃` is
optimal at `α₃`, and `f_{σ₁}(α₂) = f_{σ₃}(α₂)` for `0 < α₁ ≤ α₂`, then either `σ₁, σ₃`
form the exact lower envelope over the entire interval `[α₁, α₃]` or some matching `σ₂` strictly
improves over both at `α₂`. -/
theorem lower_hull_dichotomy
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    {α₁ α₂ α₃ : ℝ} (hα₁ : 0 < α₁) (h₁₂ : α₁ ≤ α₂)
    {σ₁ σ₃ : Fin n₁ ↪ Fin n₂}
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₃ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α₃ ≤ matchingLinearCost lam₁ lam₂ τ α₃)
    (hmeet : matchingLinearCost lam₁ lam₂ σ₁ α₂ = matchingLinearCost lam₁ lam₂ σ₃ α₂) :
    (∀ α ∈ Set.Icc α₁ α₃, ∀ τ : Fin n₁ ↪ Fin n₂,
      min (matchingLinearCost lam₁ lam₂ σ₁ α) (matchingLinearCost lam₁ lam₂ σ₃ α) ≤
        matchingLinearCost lam₁ lam₂ τ α) ∨
      ∃ σ₂ : Fin n₁ ↪ Fin n₂,
        matchingLinearCost lam₁ lam₂ σ₂ α₂ < matchingLinearCost lam₁ lam₂ σ₁ α₂ := by
  by_cases hex : ∃ σ₂ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₂ α₂ < matchingLinearCost lam₁ lam₂ σ₁ α₂
  · exact Or.inr hex
  · push Not at hex
    have hopt₂_right : ∀ τ : Fin n₁ ↪ Fin n₂,
        matchingLinearCost lam₁ lam₂ σ₃ α₂ ≤ matchingLinearCost lam₁ lam₂ τ α₂ := fun τ ↦ by
      rw [← hmeet]; exact hex τ
    exact Or.inl fun α hα τ ↦
      lower_hull_interval_optimality hα₁ h₁₂ hopt₁ hex hopt₂_right hopt₃ hα τ

/-- Subset of source indices on which two matchings `σ₁, σ₂` agree (`GDWEC.tex:830`, `881`). -/
def agreedIndices (σ₁ σ₂ : Fin n₁ ↪ Fin n₂) : Finset (Fin n₁) :=
  Finset.univ.filter fun j ↦ σ₁ j = σ₂ j

/-- Definitional unfolding of `agreedIndices`. -/
theorem agreedIndices_def (σ₁ σ₂ : Fin n₁ ↪ Fin n₂) :
    agreedIndices σ₁ σ₂ = Finset.univ.filter fun j ↦ σ₁ j = σ₂ j := by
  unfold agreedIndices
  rfl

/-- Membership in `agreedIndices`. -/
@[simp, grind =]
theorem mem_agreedIndices {σ₁ σ₂ : Fin n₁ ↪ Fin n₂} {j : Fin n₁} :
    j ∈ agreedIndices σ₁ σ₂ ↔ σ₁ j = σ₂ j := by
  simp [agreedIndices_def]

/-- Full-size matching constructed by `Merge-Soln` (`alg:linear_alg` & `alg:exponential_alg`,
`GDWEC.tex:837`, `888`): retains `σ₁ j = σ₂ j` on agreed indices and applies the residual
sub-matching `σ_sub` on disagreed indices. -/
def mergeSolnEmbedding (σ₁ σ₂ : Fin n₁ ↪ Fin n₂)
    (σ_sub : {j : Fin n₁ // σ₁ j ≠ σ₂ j} ↪
      {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₂ k → σ₁ k ≠ i}) :
    Fin n₁ ↪ Fin n₂ where
  toFun j := if h : σ₁ j = σ₂ j then σ₁ j else (σ_sub ⟨j, h⟩).1
  inj' := by
    intro j₁ j₂ heq
    dsimp only at heq
    by_cases h₁ : σ₁ j₁ = σ₂ j₁ <;> by_cases h₂ : σ₁ j₂ = σ₂ j₂
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact σ₂.injective heq
    · simp only [h₁, ↓reduceDIte] at heq
      rw [dite_eq_right (fun h ↦ absurd h h₂)] at heq
      exact ((σ_sub ⟨j₂, h₂⟩).2 j₁ h₁ (h₁ ▸ heq)).elim
    · simp only [h₂, ↓reduceDIte] at heq
      rw [dite_eq_right (fun h ↦ absurd h h₁)] at heq
      exact ((σ_sub ⟨j₁, h₁⟩).2 j₂ h₂ (h₂ ▸ heq.symm)).elim
    · rw [dite_eq_right (fun h ↦ absurd h h₁), dite_eq_right (fun h ↦ absurd h h₂)] at heq
      exact congrArg Subtype.val (σ_sub.injective (Subtype.ext heq))

/-- Evaluation formula for `mergeSolnEmbedding`. -/
@[simp]
theorem mergeSolnEmbedding_apply (σ₁ σ₂ : Fin n₁ ↪ Fin n₂)
    (σ_sub : {j : Fin n₁ // σ₁ j ≠ σ₂ j} ↪
      {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₂ k → σ₁ k ≠ i})
    (j : Fin n₁) :
    mergeSolnEmbedding σ₁ σ₂ σ_sub j =
      if h : σ₁ j = σ₂ j then σ₁ j else (σ_sub ⟨j, h⟩).1 := by
  unfold mergeSolnEmbedding
  rfl

/-- Entrywise decomposition `M = M^{(1)} ∘ M^{(2)} + M_{\mathrm{sub}}` of `Merge-Soln`
(`GDWEC.tex:837`, `888`). -/
theorem subpermOfEmbedding_mergeSolnEmbedding (σ₁ σ₂ : Fin n₁ ↪ Fin n₂)
    (σ_sub : {j : Fin n₁ // σ₁ j ≠ σ₂ j} ↪
      {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₂ k → σ₁ k ≠ i})
    (i : Fin n₂) (j : Fin n₁) :
    subpermOfEmbedding (mergeSolnEmbedding σ₁ σ₂ σ_sub) i j =
      subpermOfEmbedding σ₁ i j * subpermOfEmbedding σ₂ i j +
        if h : σ₁ j ≠ σ₂ j then (if (σ_sub ⟨j, h⟩).1 = i then 1 else 0) else 0 := by
  rw [subpermOfEmbedding_apply, subpermOfEmbedding_apply, subpermOfEmbedding_apply,
    mergeSolnEmbedding_apply]
  by_cases hagree : σ₁ j = σ₂ j
  · simp [hagree]
  · simp only [hagree, ne_eq, not_false_eq_true, ↓reduceDIte]
    by_cases h1 : σ₁ j = i <;> by_cases h2 : σ₂ j = i
    · exact absurd (h1.trans h2.symm) hagree
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

/-- Additive decomposition of any LAP cost under `Merge-Soln` into the frozen agreed sum plus
the residual subproblem sum (`GDWEC.tex:830-839`, `880-890`). -/
theorem mergeSoln_agreed_decomposition (σ₁ σ₂ : Fin n₁ ↪ Fin n₂)
    (σ_sub : {j : Fin n₁ // σ₁ j ≠ σ₂ j} ↪
      {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₂ k → σ₁ k ≠ i})
    (c : Fin n₂ → Fin n₁ → ℝ) :
    ∑ j : Fin n₁, c (mergeSolnEmbedding σ₁ σ₂ σ_sub j) j =
      (∑ j ∈ agreedIndices σ₁ σ₂, c (σ₁ j) j) +
        ∑ j : {j : Fin n₁ // σ₁ j ≠ σ₂ j}, c (σ_sub j).1 j.1 := by
  rw [agreedIndices_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ σ₁ j = σ₂ j)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h : σ₁ j = σ₂ j := (Finset.mem_filter.mp hj).2
    rw [mergeSolnEmbedding_apply, dite_eq_left_iff.mpr fun hne ↦ (hne h).elim]
  · refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩) ?_
    intro j hj
    have hne : σ₁ j ≠ σ₂ j := (Finset.mem_filter.mp hj).2
    rw [mergeSolnEmbedding_apply]
    simp only [hne, ↓reduceDIte]

/-- **Subproblem Optimality of `Merge-Soln` (`alg:linear_alg`, `GDWEC.tex:829-840`, `959`)**:
for any `α ∈ [α₁, α₃]` (`0 < α₁`), if `σ₁` and `σ₃` are strictly monotone optimal matchings at
`α₁` and `α₃` (`Monotone lam₁`, `Monotone lam₂`, `∀ i, lam₂ i ≤ 0`, `n₁ ≤ n₂`), and `σ_sub`
solves the reduced LAP on disagreed indices at `α`, then `mergeSolnEmbedding σ₁ σ₃ σ_sub` is
globally optimal over all full-size matchings at `α`. -/
theorem mergeSoln_optimal_of_subproblem_optimal
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₁ : Monotone lam₁) (h₂ : Monotone lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    (hcard : n₁ ≤ n₂) {α₁ α α₃ : ℝ} (hα₁ : 0 < α₁) (hIcc : α ∈ Set.Icc α₁ α₃)
    {σ₁ σ₃ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₃ : StrictMono σ₃)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₃ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α₃ ≤ matchingLinearCost lam₁ lam₂ τ α₃)
    {σ_sub : {j : Fin n₁ // σ₁ j ≠ σ₃ j} ↪
      {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₃ k → σ₁ k ≠ i}}
    (hsub_opt : ∀ τ_sub :
        {j : Fin n₁ // σ₁ j ≠ σ₃ j} ↪ {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₃ k → σ₁ k ≠ i},
      ∑ j : {j : Fin n₁ // σ₁ j ≠ σ₃ j}, ((1 / α) * lam₁ j.1 - α * lam₂ (σ_sub j).1) ^ 2 ≤
        ∑ j : {j : Fin n₁ // σ₁ j ≠ σ₃ j}, ((1 / α) * lam₁ j.1 - α * lam₂ (τ_sub j).1) ^ 2)
    (τ : Fin n₁ ↪ Fin n₂) :
    matchingLinearCost lam₁ lam₂ (mergeSolnEmbedding σ₁ σ₃ σ_sub) α ≤
      matchingLinearCost lam₁ lam₂ τ α := by
  obtain ⟨σ_star, _, hopt_star, hagree_star⟩ :=
    exists_agreed_optimal_matching_of_interval h₁ h₂ hnonpos hcard hα₁ hIcc hsm₁ hsm₃ hopt₁ hopt₃
  let τ_sub : {j : Fin n₁ // σ₁ j ≠ σ₃ j} ↪
      {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₃ k → σ₁ k ≠ i} :=
    { toFun := fun j ↦ ⟨σ_star j.1, fun k hk heq ↦ by
        have hjk : k = j.1 := σ_star.injective ((hagree_star k hk).trans heq)
        exact j.2 (hjk ▸ hk)⟩
      inj' := fun _ _ h ↦ Subtype.ext (σ_star.injective (congrArg Subtype.val h)) }
  have hreconstruct : mergeSolnEmbedding σ₁ σ₃ τ_sub = σ_star := by
    refine DFunLike.ext _ _ fun j ↦ ?_
    rw [mergeSolnEmbedding_apply]
    split_ifs with hj
    · exact (hagree_star j hj).symm
    · rfl
  let c : Fin n₂ → Fin n₁ → ℝ := fun i j ↦ ((1 / α) * lam₁ j - α * lam₂ i) ^ 2
  have hle_star :
      matchingLinearCost lam₁ lam₂ (mergeSolnEmbedding σ₁ σ₃ σ_sub) α ≤
        matchingLinearCost lam₁ lam₂ σ_star α := by
    rw [← hreconstruct, matchingLinearCost_apply, matchingLinearCost_apply]
    have hd₁ := mergeSoln_agreed_decomposition σ₁ σ₃ σ_sub c
    have hd₂ := mergeSoln_agreed_decomposition σ₁ σ₃ τ_sub c
    dsimp [c] at hd₁ hd₂
    linarith [hsub_opt τ_sub]
  exact hle_star.trans (hopt_star τ)

/-- **Algorithm 1 Stopping-Criterion Interval Optimality (`alg:linear_alg`,
`GDWEC.tex:831-858`)**: if `σ₁` and `σ₃` are strictly monotone optimal matchings at `α₁` and
`α₃` intersecting at `α_star ∈ [α₁, α₃]`, and `mergeSolnEmbedding σ₁ σ₃ σ_sub` (built from an
optimal sub-matching `σ_sub` on disagreed indices at `α_star`) equals `σ₁` or `σ₃`, then
`min (f_{σ₁}(α)) (f_{σ₃}(α))` is globally optimal over all matchings for every `α ∈ [α₁, α₃]`. -/
theorem lower_hull_interval_optimality_of_mergeSoln_eq
    {lam₁ : Fin n₁ → ℝ} {lam₂ : Fin n₂ → ℝ}
    (h₁ : Monotone lam₁) (h₂ : Monotone lam₂) (hnonpos : ∀ i : Fin n₂, lam₂ i ≤ 0)
    (hcard : n₁ ≤ n₂) {α₁ α_star α₃ : ℝ} (hα₁ : 0 < α₁) (hIcc : α_star ∈ Set.Icc α₁ α₃)
    {σ₁ σ₃ : Fin n₁ ↪ Fin n₂} (hsm₁ : StrictMono σ₁) (hsm₃ : StrictMono σ₃)
    (hopt₁ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α₁ ≤ matchingLinearCost lam₁ lam₂ τ α₁)
    (hopt₃ : ∀ τ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α₃ ≤ matchingLinearCost lam₁ lam₂ τ α₃)
    (hmeet : matchingLinearCost lam₁ lam₂ σ₁ α_star = matchingLinearCost lam₁ lam₂ σ₃ α_star)
    {σ_sub : {j : Fin n₁ // σ₁ j ≠ σ₃ j} ↪
      {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₃ k → σ₁ k ≠ i}}
    (hsub_opt : ∀ τ_sub :
        {j : Fin n₁ // σ₁ j ≠ σ₃ j} ↪ {i : Fin n₂ // ∀ k : Fin n₁, σ₁ k = σ₃ k → σ₁ k ≠ i},
      ∑ j : {j : Fin n₁ // σ₁ j ≠ σ₃ j},
          ((1 / α_star) * lam₁ j.1 - α_star * lam₂ (σ_sub j).1) ^ 2 ≤
        ∑ j : {j : Fin n₁ // σ₁ j ≠ σ₃ j},
          ((1 / α_star) * lam₁ j.1 - α_star * lam₂ (τ_sub j).1) ^ 2)
    (hstop : mergeSolnEmbedding σ₁ σ₃ σ_sub = σ₁ ∨ mergeSolnEmbedding σ₁ σ₃ σ_sub = σ₃)
    {α : ℝ} (hα : α ∈ Set.Icc α₁ α₃) (τ : Fin n₁ ↪ Fin n₂) :
    min (matchingLinearCost lam₁ lam₂ σ₁ α) (matchingLinearCost lam₁ lam₂ σ₃ α) ≤
      matchingLinearCost lam₁ lam₂ τ α := by
  have hmerge_opt := mergeSoln_optimal_of_subproblem_optimal h₁ h₂ hnonpos hcard hα₁ hIcc
    hsm₁ hsm₃ hopt₁ hopt₃ hsub_opt
  have hopt₂_left : ∀ ρ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₁ α_star ≤ matchingLinearCost lam₁ lam₂ ρ α_star := by
    intro ρ
    rcases hstop with h | h
    · rw [← h]; exact hmerge_opt ρ
    · rw [hmeet, ← h]; exact hmerge_opt ρ
  have hopt₂_right : ∀ ρ : Fin n₁ ↪ Fin n₂,
      matchingLinearCost lam₁ lam₂ σ₃ α_star ≤ matchingLinearCost lam₁ lam₂ ρ α_star := by
    intro ρ
    rw [← hmeet]
    exact hopt₂_left ρ
  exact lower_hull_interval_optimality hα₁ hIcc.1 hopt₁ hopt₂_left hopt₂_right hopt₃ hα τ

/-- **Linear Frontier Upper Bound (`alg:linear_alg`, `GDWEC.tex:861-865`, `943`)**: for any
nonempty finite frontier `F` of `(matching, α)` pairs with `α > 0`, the minimum linear LAP cost
across `F` upper-bounds `linearDiffDistSq IsOrthoProlongation G₁ G₂`. -/
theorem linearFrontier_upper_bound {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {F : Finset ((Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) × ℝ)}
    (hF : F.Nonempty) (hpos : ∀ p ∈ F, 0 < p.2) :
    linearDiffDistSq IsOrthoProlongation G₁ G₂ ≤
      F.inf' hF (fun p ↦
        matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) p.1 p.2) := by
  refine (Finset.le_inf'_iff _ _).mpr fun p hp ↦ ?_
  have hα_le : linearDiffDistSq IsOrthoProlongation G₁ G₂ ≤
      linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ p.2 := by
    rw [linearDiffDistSq_def]
    refine csInf_le ⟨0, ?_⟩ ⟨p.2, hpos p hp, rfl⟩
    rintro _ ⟨α, _, rfl⟩
    rw [linearDiffDistAtAlpha_def]
    by_cases hne : {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ,
        IsOrthoProlongation P ∧ r = linearDiffObj G₁ G₂ α P}.Nonempty
    · exact le_csInf hne fun _ ⟨P, _, hr⟩ ↦ hr ▸ linearDiffObj_nonneg G₁ G₂ α P
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  exact hα_le.trans (linearDiffDistAtAlpha_le_matchingLinearCost G₁ G₂ p.1 p.2)

/-- **Exponential Sweep Upper Bound (`alg:exponential_alg`, `GDWEC.tex:911-923`, `963`)**: at
every diffusion time `t : ℝ`, for any nonempty finite frontier `F` of `(matching, α)` pairs with
`α > 0`, the minimum exponential LAP cost across `F` upper-bounds
`expDiffDistAtTime IsOrthoProlongation G₁ G₂ t`. -/
theorem exponentialSweep_upper_bound {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t : ℝ)
    {F : Finset ((Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) × ℝ)}
    (hF : F.Nonempty) (hpos : ∀ p ∈ F, 0 < p.2) :
    expDiffDistAtTime IsOrthoProlongation G₁ G₂ t ≤
      F.inf' hF (fun p ↦
        matchingExpCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) p.1 t p.2) := by
  refine (Finset.le_inf'_iff _ _).mpr fun p hp ↦ ?_
  have hstep1 : expDiffDistAtTime IsOrthoProlongation G₁ G₂ t ≤
      expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ t p.2 := by
    rw [expDiffDistAtTime_def]
    refine csInf_le ⟨0, ?_⟩ ⟨p.2, hpos p hp, rfl⟩
    rintro _ ⟨α, _, rfl⟩
    rw [expDiffDistAtTimeAlpha_def]
    by_cases hne : {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ,
        IsOrthoProlongation P ∧ r = expDiffObj G₁ G₂ t α P}.Nonempty
    · exact le_csInf hne fun _ ⟨P, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁ G₂ t α P
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  exact hstep1.trans (expDiffDistAtTimeAlpha_le_matchingExpCost G₁ G₂ p.1 t p.2)

end IntervalShiftAndAlgorithm

end Papers.arxiv_1909_04203
