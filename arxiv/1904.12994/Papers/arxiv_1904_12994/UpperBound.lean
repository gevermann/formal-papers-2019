module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan S. Ellenberg, Lalit Jain,
   "Convergence rates for ordinal embedding", arXiv:1904.12994 (arXiv:1904.12994v1),
   https://arxiv.org/abs/1904.12994v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1904_12994.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-Dimensional Ordinal Embedding Upper Bounds

This module proves the one-dimensional convergence rate upper bounds for ordinal embedding from
Ellenberg and Jain, *Convergence rates for ordinal embedding* (`arXiv:1904.12994v1`), formalized
under standard Lean axioms.

Given `n`-tuples `x, y : Fin n → ℝ` contained in `[0, 1]` that agree on all strict triplet
distance comparisons (`AreWeaklyIsotonic x y`) and satisfy
`Metric.hausdorffDist (Set.range x) (Set.Icc 0 1) ≤ α`, an iterative dyadic midpoint construction
shows that after normalizing `y` by an affine metric similarity `A : ℝ ≃ᵈ ℝ`, every point of `x`
lies within `O(α log(1 / α))` (and hence `O_ε(α ^ (1 - ε))` for every `ε > 0`) of its
corresponding point in `A ∘ y`.

## Main declarations

* `Papers.arxiv_1904_12994.dyadicErrorSeq`: the normalized dyadic midpoint error recurrence
  `a_0 = 0`, `a_1 = 2`, `a_{k+2} = (a_{k+1} + a_k) / 2 + 2`, together with step-difference bounds
  `1 ≤ a_{k+1} - a_k ≤ 2`, strict monotonicity, the linear bound `a_k ≤ 2 * k`, the exact closed
  form `4 / 3 * k + 4 / 9 * (1 - (-1 / 2) ^ k)`, and the `4 / 3` asymptotic limit.
* `Papers.arxiv_1904_12994.exists_similarity_dyadic_bound`: level-`k` dyadic midpoint mesh bound
  `|x i - A (y i)| < (dyadicErrorSeq k + 1) * α` whenever `0, 1 ∈ Set.range x` and
  `1 ≤ 2 ^ k * α`.
* `Papers.arxiv_1904_12994.proposition_th_interval`: sharp logarithmic upper bound
  `|x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2)` for `α ≤ 1` when `0, 1 ∈ Set.range x`.
* `Papers.arxiv_1904_12994.th_interval_counterexample`: concrete counterexample (`x = ![0, 1]`,
  `y = ![0, 1]`, `α = 3`) showing that the logarithmic bound cannot hold for unrestrictedly large
  `α` because `Real.logb 2 (1 / α) + 3 / 2` becomes negative.
* `Papers.arxiv_1904_12994.exists_similarity_logb_bound`: extension of the logarithmic upper
  bound to general nonempty configurations `x, y : Fin n → ℝ` in `[0, 1]` without assuming
  `0, 1 ∈ Set.range x`, proved by rescaling `[min x, max x]` onto `[0, 1]`.
* `Papers.arxiv_1904_12994.exists_similarity_maxDisplacement_le_rpow`,
  `Papers.arxiv_1904_12994.proposition_pr_intervalbound`: uniform `O_ε(α ^ (1 - ε))` upper bound
  on `maxDisplacement x (A ∘ y)` and `similarityDisplacement x y` for every `ε > 0`.

## Source correspondence

*  (lines 280–341): `dyadicErrorSeq`, `dyadicErrorSeq_le_two_mul`,
  `dyadicErrorSeq_closed_form`, `tendsto_dyadicErrorSeq_div`, `exists_similarity_dyadic_bound`,
  `proposition_th_interval`, `similarityDisplacement_lt_of_zero_mem_one_mem`,
  `th_interval_counterexample`, and `exists_similarity_logb_bound` (rescaling remark on line 284).
*  (lines 215–217): `exists_similarity_maxDisplacement_le_rpow` and
  `proposition_pr_intervalbound`.

## Formalization Notes

* In  (`arXiv:1904.12994v1`, line 280), the upper bound parameter `α` is
  tacitly restricted to the small-gap regime (such as `α ≤ 1`, the diameter of `[0, 1]`): for
  `α > 2 ^ (3 / 2)` (for example `α = 3`, formalized in `th_interval_counterexample` on
  `x = y = ![0, 1]`), `log_2 (1 / α) + 3 / 2 < 0`, making `2 * α * (log_2 (1 / α) + 3 / 2)`
  negative. Adding `(hα : α ≤ 1)` yields the exact statement in `proposition_th_interval`, while
  the asymptotic bound `proposition_pr_intervalbound` holds without extra hypotheses on `x` or `y`.
  In the proof text on line 337, `x_i - y_i ≤ -(a_k + 1) α` is a typographical sign-direction flip
  for `(1 - x_i) - (1 - y_i) ≤ (a_k + 1) α`, i.e. `y_i - x_i ≤ (a_k + 1) α`.
-/

public section

open scoped Topology

namespace Papers.arxiv_1904_12994

/-! ### 1. The dyadic midpoint error recurrence -/

section DyadicErrorSeq

/-- The sequence `a_0 = 0`, `a_1 = 2`, `a_{k+2} = (a_{k+1} + a_k) / 2 + 2` bounding the normalized
error of the `k`-th dyadic midpoint mesh on `[0, 1]`. -/
noncomputable def dyadicErrorSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 2
  | k + 2 => (dyadicErrorSeq (k + 1) + dyadicErrorSeq k) / 2 + 2

/-- Defining initial values and two-step recurrence for `dyadicErrorSeq`. -/
theorem dyadicErrorSeq_def :
    dyadicErrorSeq 0 = 0 ∧ dyadicErrorSeq 1 = 2 ∧
      ∀ k : ℕ, dyadicErrorSeq (k + 2) = (dyadicErrorSeq (k + 1) + dyadicErrorSeq k) / 2 + 2 := by
  exact ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem dyadicErrorSeq_zero : dyadicErrorSeq 0 = 0 := by rfl

@[simp, grind =]
theorem dyadicErrorSeq_one : dyadicErrorSeq 1 = 2 := by rfl

@[simp, grind =]
theorem dyadicErrorSeq_succ_succ (k : ℕ) :
    dyadicErrorSeq (k + 2) = (dyadicErrorSeq (k + 1) + dyadicErrorSeq k) / 2 + 2 := by rfl

/-- At dyadic level `2` (quarters `1 / 4` and `3 / 4`), the normalized error factor equals `3`. -/
theorem dyadicErrorSeq_two : dyadicErrorSeq 2 = 3 := by
  norm_num [dyadicErrorSeq_succ_succ]

/-- Every consecutive difference `dyadicErrorSeq (k + 1) - dyadicErrorSeq k` lies in `[1, 2]`. -/
theorem dyadicErrorSeq_sub_bounds (k : ℕ) :
    1 ≤ dyadicErrorSeq (k + 1) - dyadicErrorSeq k ∧
      dyadicErrorSeq (k + 1) - dyadicErrorSeq k ≤ 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hrec : dyadicErrorSeq (k + 2) - dyadicErrorSeq (k + 1) =
        2 - (dyadicErrorSeq (k + 1) - dyadicErrorSeq k) / 2 := by
      rw [dyadicErrorSeq_succ_succ]
      ring
    rw [hrec]
    exact ⟨by linarith [ih.2], by linarith [ih.1]⟩

/-- The dyadic error sequence is strictly increasing. -/
theorem dyadicErrorSeq_strictMono : StrictMono dyadicErrorSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [(dyadicErrorSeq_sub_bounds k).1]

/-- The dyadic error sequence is monotone nondecreasing. -/
theorem dyadicErrorSeq_mono : Monotone dyadicErrorSeq :=
  dyadicErrorSeq_strictMono.monotone

/-- Every term `dyadicErrorSeq k` is nonnegative. -/
theorem dyadicErrorSeq_nonneg (k : ℕ) : 0 ≤ dyadicErrorSeq k := by
  simpa using dyadicErrorSeq_mono (Nat.zero_le k)

/-- The dyadic error sequence satisfies the linear upper bound `dyadicErrorSeq k ≤ 2 * k` for all
`k : ℕ`. -/
theorem dyadicErrorSeq_le_two_mul (k : ℕ) : dyadicErrorSeq k ≤ 2 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (dyadicErrorSeq_sub_bounds k).2
    push_cast
    linarith

/-- Closed-form expression `dyadicErrorSeq k = 4 / 3 * k + 4 / 9 * (1 - (-1 / 2) ^ k)`. -/
theorem dyadicErrorSeq_closed_form (k : ℕ) :
    dyadicErrorSeq k = 4 / 3 * (k : ℝ) + 4 / 9 * (1 - (-1 / 2 : ℝ) ^ k) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more k ih0 ih1 =>
    rw [dyadicErrorSeq_succ_succ, ih0, ih1]
    push_cast
    ring

/-- The ratio `dyadicErrorSeq k / k` converges to `4 / 3` as `k → ∞`. -/
theorem tendsto_dyadicErrorSeq_div :
    Filter.Tendsto (fun k : ℕ ↦ dyadicErrorSeq k / (k : ℝ)) Filter.atTop (𝓝 (4 / 3)) := by
  rw [← tendsto_sub_nhds_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (8 / 9 : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (8 / 9 : ℝ)
  filter_upwards [(Metric.tendsto_nhds.mp hlim ε hε), Filter.eventually_ge_atTop 1] with k hk hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpow : |(-1 / 2 : ℝ) ^ k| ≤ 1 := by
    rw [abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hnum : |4 / 9 * (1 - (-1 / 2 : ℝ) ^ k)| ≤ 8 / 9 := by
    rw [abs_mul, show |(4 / 9 : ℝ)| = 4 / 9 by norm_num]
    have h1 : |1 - (-1 / 2 : ℝ) ^ k| ≤ 2 := by
      rcases abs_le.mp hpow with ⟨hlo, hhi⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hdiff : dyadicErrorSeq k / (k : ℝ) - 4 / 3 =
      (4 / 9 * (1 - (-1 / 2 : ℝ) ^ k)) / (k : ℝ) := by
    rw [dyadicErrorSeq_closed_form]
    field_simp
    ring
  rw [Real.dist_eq, sub_zero, hdiff, abs_div, abs_of_pos hk_pos]
  have hbound : |4 / 9 * (1 - (-1 / 2 : ℝ) ^ k)| / (k : ℝ) ≤ (8 / 9 : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_right hnum hk_pos.le
  have hk' : (8 / 9 : ℝ) / (k : ℝ) < ε := by
    simpa [Real.dist_eq, abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 8 / 9) hk_pos)] using hk
  exact hbound.trans_lt hk'

end DyadicErrorSeq

/-! ### 2. Iterative dyadic midpoint mesh and level-`k` error bound -/

section DyadicMidpointMesh

/-- When `x` lies in `[0, 1]` with `x i₀ = 0`, `x i₁ = 1` and `y` is weakly isotonic to `x` with
`y i₀ = 0`, `y i₁ = 1`, every `y i` also lies in `[0, 1]`. -/
private lemma mem_Icc_of_normalized {n : ℕ} {x y : Fin n → ℝ} {i₀ i₁ : Fin n}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hx0 : x i₀ = 0) (hx1 : x i₁ = 1)
    (hy0 : y i₀ = 0) (hy1 : y i₁ = 1) (hiso : AreWeaklyIsotonic x y) (i : Fin n) :
    y i ∈ Set.Icc (0 : ℝ) 1 := by
  have hxb : (x i₀ ≤ x i ∧ x i ≤ x i₁) ∨ (x i₁ ≤ x i ∧ x i ≤ x i₀) := by
    rw [hx0, hx1]
    exact Or.inl ⟨(hx i).1, (hx i).2⟩
  have hyb := (hiso.real_between_iff i₀ i₁ i).mp hxb
  rw [hy0, hy1] at hyb
  rcases hyb with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact ⟨h0, h1⟩
  · linarith

/-- Under endpoint normalization `x i₀ = y i₀ = 0` and `x i₁ = y i₁ = 1`, weak isotonicity
preserves and reflects non-strict order on `[0, 1]`. -/
private lemma le_iff_le_of_normalized {n : ℕ} {x y : Fin n → ℝ} {i₀ i₁ : Fin n}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hx0 : x i₀ = 0) (hx1 : x i₁ = 1)
    (hy0 : y i₀ = 0) (hy1 : y i₁ = 1) (hiso : AreWeaklyIsotonic x y) (a b : Fin n) :
    x a ≤ x b ↔ y a ≤ y b := by
  have hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_normalized hx hx0 hx1 hy0 hy1 hiso
  constructor
  · intro hab
    have hxb : (x i₀ ≤ x a ∧ x a ≤ x b) ∨ (x b ≤ x a ∧ x a ≤ x i₀) := by
      rw [hx0]
      exact Or.inl ⟨(hx a).1, hab⟩
    have hyb := (hiso.real_between_iff i₀ b a).mp hxb
    rw [hy0] at hyb
    rcases hyb with ⟨_, hle⟩ | ⟨hle, ha0⟩
    · exact hle
    · have hya0 : y a = 0 := le_antisymm ha0 (hy a).1
      linarith [(hy b).1]
  · intro hab
    have hyb : (y i₀ ≤ y a ∧ y a ≤ y b) ∨ (y b ≤ y a ∧ y a ≤ y i₀) := by
      rw [hy0]
      exact Or.inl ⟨(hy a).1, hab⟩
    have hxb := (hiso.real_between_iff i₀ b a).mpr hyb
    rw [hx0] at hxb
    rcases hxb with ⟨_, hle⟩ | ⟨hle, ha0⟩
    · exact hle
    · have hxa0 : x a = 0 := le_antisymm ha0 (hx a).1
      linarith [(hx b).1]

/-- Under endpoint normalization `x i₀ = y i₀ = 0` and `x i₁ = y i₁ = 1`, weak isotonicity
preserves and reflects strict order on `[0, 1]`. -/
private lemma lt_iff_lt_of_normalized {n : ℕ} {x y : Fin n → ℝ} {i₀ i₁ : Fin n}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hx0 : x i₀ = 0) (hx1 : x i₁ = 1)
    (hy0 : y i₀ = 0) (hy1 : y i₁ = 1) (hiso : AreWeaklyIsotonic x y) (a b : Fin n) :
    x a < x b ↔ y a < y b := by
  rw [← not_le, ← not_le, le_iff_le_of_normalized hx hx0 hx1 hy0 hy1 hiso b a]

/-- Chooses an index `j : Fin n` minimizing `x j` among `{ j | t < x j }` when nonempty, falling
back to the right-endpoint index `i₁` otherwise. -/
private noncomputable def nextAbove {n : ℕ} (x : Fin n → ℝ) (i₁ : Fin n) (t : ℝ) : Fin n := by
  classical
  exact if h : (Finset.univ.filter fun j : Fin n ↦ t < x j).Nonempty then
    (Finset.exists_min_image (Finset.univ.filter fun j : Fin n ↦ t < x j) x h).choose
  else
    i₁

private lemma lt_x_nextAbove {n : ℕ} {x : Fin n → ℝ} {i₁ : Fin n} (hx1 : x i₁ = 1) {t : ℝ}
    (ht : t < 1) : t < x (nextAbove x i₁ t) := by
  classical
  let S := Finset.univ.filter fun j : Fin n ↦ t < x j
  have hne : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by linarith⟩⟩
  rw [nextAbove, dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.mem_filter.mp (Finset.exists_min_image S x hne).choose_spec.1).2

private lemma x_nextAbove_le_of_lt {n : ℕ} {x : Fin n → ℝ} {i₁ : Fin n} {t : ℝ} {j : Fin n}
    (hj : t < x j) : x (nextAbove x i₁ t) ≤ x j := by
  classical
  let S := Finset.univ.filter fun k : Fin n ↦ t < x k
  have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hne : S.Nonempty := ⟨j, hmem⟩
  rw [nextAbove, dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.exists_min_image S x hne).choose_spec.2 j hmem

private lemma nextAbove_eq_of_one_le {n : ℕ} {x : Fin n → ℝ} {i₁ : Fin n}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 1 ≤ t) :
    nextAbove x i₁ t = i₁ := by
  classical
  let S := Finset.univ.filter fun j : Fin n ↦ t < x j
  have hnot : ¬ S.Nonempty := by
    rintro ⟨j, hj⟩
    have hlt : t < x j := (Finset.mem_filter.mp hj).2
    linarith [(hx j).2]
  rw [nextAbove, dite_eq_right_of_eq_false (eq_false hnot)]

/-- If every point of `[0, 1]` lies within `α > 0` of `Set.range x` and `x i₁ = 1`, then for every
`t ≥ 0` we have `x (nextAbove x i₁ t) ≤ t + 2 * α`. -/
private lemma x_nextAbove_le_add_two_mul {n : ℕ} {x : Fin n → ℝ} {i₁ : Fin n} {α : ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (hx1 : x i₁ = 1) (hα_pos : 0 < α)
    (hcov : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ j : Fin n, |z - x j| ≤ α) {t : ℝ} (ht0 : 0 ≤ t) :
    x (nextAbove x i₁ t) ≤ t + 2 * α := by
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [nextAbove_eq_of_one_le hx ht1, hx1]
    linarith
  · by_contra hgt
    push Not at hgt
    rcases le_or_gt 1 (t + α) with hta | hta
    · have hle1 : x (nextAbove x i₁ t) ≤ 1 := by
        simpa [hx1] using x_nextAbove_le_of_lt (i₁ := i₁) (show t < x i₁ by linarith)
      linarith
    · let δ : ℝ := min (1 - (t + α)) ((x (nextAbove x i₁ t) - (t + 2 * α)) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ 1 - (t + α) := min_le_left _ _
      have hδ2 : δ ≤ (x (nextAbove x i₁ t) - (t + 2 * α)) / 2 := min_le_right _ _
      obtain ⟨j, hj⟩ := hcov (t + α + δ) ⟨by linarith, by linarith⟩
      rcases abs_le.mp hj with ⟨hj_lo, hj_hi⟩
      have hmin : x (nextAbove x i₁ t) ≤ x j := x_nextAbove_le_of_lt (by linarith)
      linarith

/-- Recursive index `dyadicIdx x i₀ i₁ k m : Fin n` representing the `x`-configuration witness
associated with the dyadic point `m / 2 ^ k`. Even numerators inherit their index from level
`k - 1`, while odd numerators select `nextAbove` of the midpoint of their two dyadic neighbors. -/
private noncomputable def dyadicIdx {n : ℕ} (x : Fin n → ℝ) (i₀ i₁ : Fin n) : ℕ → ℕ → Fin n
  | 0, 0 => i₀
  | 0, _ + 1 => i₁
  | k + 1, m =>
    if m % 2 = 0 then
      dyadicIdx x i₀ i₁ k (m / 2)
    else
      nextAbove x i₁
        ((x (dyadicIdx x i₀ i₁ k (m / 2)) + x (dyadicIdx x i₀ i₁ k (m / 2 + 1))) / 2)

private lemma dyadicIdx_succ_of_even {n : ℕ} (x : Fin n → ℝ) (i₀ i₁ : Fin n) (k m : ℕ)
    (hpar : m % 2 = 0) :
    dyadicIdx x i₀ i₁ (k + 1) m = dyadicIdx x i₀ i₁ k (m / 2) := by
  rw [dyadicIdx]
  split_ifs
  rfl

private lemma dyadicIdx_succ_of_odd {n : ℕ} (x : Fin n → ℝ) (i₀ i₁ : Fin n) (k m : ℕ)
    (hpar : m % 2 ≠ 0) :
    dyadicIdx x i₀ i₁ (k + 1) m =
      nextAbove x i₁
        ((x (dyadicIdx x i₀ i₁ k (m / 2)) + x (dyadicIdx x i₀ i₁ k (m / 2 + 1))) / 2) := by
  rw [dyadicIdx]
  split_ifs with h
  · exact absurd h hpar
  · rfl

/-- Upper bound invariant `x (dyadicIdx x i₀ i₁ k m) ≤ m / 2 ^ k + dyadicErrorSeq k * α` for all
`m ≤ 2 ^ k`. -/
private lemma x_dyadicIdx_le {n : ℕ} {x : Fin n → ℝ} {i₀ i₁ : Fin n} {α : ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (hx0 : x i₀ = 0) (hx1 : x i₁ = 1) (hα_pos : 0 < α)
    (hcov : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ j : Fin n, |z - x j| ≤ α) :
    ∀ k : ℕ, ∀ m : ℕ, m ≤ 2 ^ k →
      x (dyadicIdx x i₀ i₁ k m) ≤ (m : ℝ) / (2 : ℝ) ^ k + dyadicErrorSeq k * α := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro m hm
    interval_cases m <;> simp [dyadicIdx, hx0, hx1]
  | one =>
    intro m hm
    interval_cases m
    · simp [dyadicIdx, hx0, hα_pos.le]
    · rw [dyadicIdx_succ_of_odd x i₀ i₁ 0 1 (by omega)]
      simpa [dyadicIdx, hx0, hx1] using
        x_nextAbove_le_add_two_mul hx hx1 hα_pos hcov (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    · simp [dyadicIdx, hx1, hα_pos.le]
  | more k ih0 ih1 =>
    intro m hm
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases hpar : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)).symm
      have hdiv_le : m / 2 ≤ 2 ^ (k + 1) := by omega
      have hprev := ih1 (m / 2) hdiv_le
      have hfrac : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 2) := by
        have hm_cast : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hm_eq
        rw [hm_cast, pow_succ]
        ring
      have hmono : dyadicErrorSeq (k + 1) * α ≤ dyadicErrorSeq (k + 2) * α :=
        mul_le_mul_of_nonneg_right (dyadicErrorSeq_mono (Nat.le_succ (k + 1))) hα_pos.le
      rw [dyadicIdx_succ_of_even x i₀ i₁ (k + 1) m hpar]
      linarith
    · let q : ℕ := m / 2
      have hm_eq : m = 2 * q + 1 := by omega
      have hq1_le : q + 1 ≤ 2 ^ (k + 1) := by omega
      let u := dyadicIdx x i₀ i₁ (k + 1) q
      let v := dyadicIdx x i₀ i₁ (k + 1) (q + 1)
      have heven : ∀ s : ℕ, s ≤ 2 ^ (k + 1) → s % 2 = 0 →
          x (dyadicIdx x i₀ i₁ (k + 1) s) ≤
            (s : ℝ) / (2 : ℝ) ^ (k + 1) + dyadicErrorSeq k * α := by
        intro s hs hs_par
        have hs_eq : s = 2 * (s / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs_par)).symm
        have hs0 := ih0 (s / 2) (by omega)
        have hs_cast : (s : ℝ) = 2 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast hs_eq
        have hfrac : ((s / 2 : ℕ) : ℝ) / (2 : ℝ) ^ k = (s : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [hs_cast, pow_succ]; ring
        simpa only [dyadicIdx_succ_of_even x i₀ i₁ k s hs_par, hfrac] using hs0
      have hsum : x u + x v ≤
          ((q : ℝ) + ((q + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (k + 1) +
            (dyadicErrorSeq (k + 1) + dyadicErrorSeq k) * α := by
        rw [add_div]
        by_cases hq_par : q % 2 = 0
        · linarith [heven q (by omega) hq_par, ih1 (q + 1) hq1_le]
        · linarith [ih1 q (by omega), heven (q + 1) hq1_le (by omega)]
      have hw := x_nextAbove_le_add_two_mul hx hx1 hα_pos hcov
        (show 0 ≤ (x u + x v) / 2 by linarith [(hx u).1, (hx v).1])
      have hm_cast : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm_eq
      have hq1_cast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
      have hmid_frac : ((q : ℝ) + ((q + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (k + 1) / 2 =
          (m : ℝ) / (2 : ℝ) ^ (k + 2) := by
        rw [hm_cast, hq1_cast, pow_succ]; ring
      rw [dyadicIdx_succ_of_odd x i₀ i₁ (k + 1) m hpar, dyadicErrorSeq_succ_succ]
      change x (nextAbove x i₁ ((x u + x v) / 2)) ≤ _
      have hmid_bound : (x u + x v) / 2 ≤
          (m : ℝ) / (2 : ℝ) ^ (k + 2) + (dyadicErrorSeq (k + 1) + dyadicErrorSeq k) / 2 * α := by
        rw [← hmid_frac]; linarith
      linarith

/-- Lower bound invariant `m / 2 ^ k ≤ y (dyadicIdx x i₀ i₁ k m)` for all `m ≤ 2 ^ k` under
endpoint normalization. -/
private lemma le_y_dyadicIdx {n : ℕ} {x y : Fin n → ℝ} {i₀ i₁ : Fin n}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (hx0 : x i₀ = 0) (hx1 : x i₁ = 1)
    (hy0 : y i₀ = 0) (hy1 : y i₁ = 1) (hiso : AreWeaklyIsotonic x y) :
    ∀ k : ℕ, ∀ m : ℕ, m ≤ 2 ^ k → (m : ℝ) / (2 : ℝ) ^ k ≤ y (dyadicIdx x i₀ i₁ k m) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    interval_cases m <;> simp [dyadicIdx, hy0, hy1]
  | succ k ih =>
    intro m hm
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases hpar : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)).symm
      have hdiv_le : m / 2 ≤ 2 ^ k := by omega
      have hprev := ih (m / 2) hdiv_le
      have hfrac : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ k = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
        have hm_cast : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hm_eq
        rw [hm_cast, pow_succ]
        ring
      simpa only [dyadicIdx_succ_of_even x i₀ i₁ k m hpar, hfrac] using hprev
    · let q : ℕ := m / 2
      have hm_eq : m = 2 * q + 1 := by omega
      have hq_le : q ≤ 2 ^ k := by omega
      have hq1_le : q + 1 ≤ 2 ^ k := by omega
      let u := dyadicIdx x i₀ i₁ k q
      let v := dyadicIdx x i₀ i₁ k (q + 1)
      have hu : (q : ℝ) / (2 : ℝ) ^ k ≤ y u := ih q hq_le
      have hv : ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ y v := ih (q + 1) hq1_le
      have hm_cast : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm_eq
      have hq1_cast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
      have havg : (m : ℝ) / (2 : ℝ) ^ (k + 1) =
          ((q : ℝ) / (2 : ℝ) ^ k + ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) / 2 := by
        rw [hm_cast, hq1_cast, pow_succ]
        ring
      let t : ℝ := (x u + x v) / 2
      rw [dyadicIdx_succ_of_odd x i₀ i₁ k m hpar]
      change (m : ℝ) / (2 : ℝ) ^ (k + 1) ≤ y (nextAbove x i₁ t)
      rcases le_or_gt 1 t with ht1 | ht1
      · rw [nextAbove_eq_of_one_le hx ht1, hy1]
        have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hm
        exact (div_le_one (by positivity)).mpr hm_le
      · have hlt_w : (x u + x v) / 2 < x (nextAbove x i₁ t) := lt_x_nextAbove hx1 ht1
        rcases lt_or_ge (x u) (x v) with huv | hvu
        · have hy_uv : y u < y v :=
            (lt_iff_lt_of_normalized hx hx0 hx1 hy0 hy1 hiso u v).mp huv
          have hy_mid : (y u + y v) / 2 < y (nextAbove x i₁ t) :=
            (hiso.midpoint_lt_iff huv hy_uv (nextAbove x i₁ t)).mp hlt_w
          linarith
        · have hxv_lt : x v < x (nextAbove x i₁ t) := by linarith
          have hyv_lt : y v < y (nextAbove x i₁ t) :=
            (lt_iff_lt_of_normalized hx hx0 hx1 hy0 hy1 hiso v (nextAbove x i₁ t)).mp hxv_lt
          have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hq_lt_q1 : (q : ℝ) / (2 : ℝ) ^ k ≤ ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
            rw [hq1_cast]
            exact div_le_div_of_nonneg_right (by linarith) hpos_pow.le
          linarith

/-- One-sided normalized bound: if `x, y : Fin n → ℝ` are normalized at `i₀, i₁` (`0` and `1`),
`Metric.hausdorffDist (Set.range x) (Set.Icc 0 1) ≤ α`, and `1 ≤ 2 ^ k * α`, then
`x i - y i < (dyadicErrorSeq k + 1) * α` for every `i : Fin n`. -/
private lemma sub_lt_dyadicErrorSeq_of_normalized {n : ℕ} {x y : Fin n → ℝ} {i₀ i₁ : Fin n}
    {α : ℝ} (k : ℕ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (hx0 : x i₀ = 0) (hx1 : x i₁ = 1)
    (hy0 : y i₀ = 0) (hy1 : y i₁ = 1)
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α)
    (hk : 1 ≤ (2 : ℝ) ^ k * α) (hiso : AreWeaklyIsotonic x y) (i : Fin n) :
    x i - y i < (dyadicErrorSeq k + 1) * α := by
  have hn : 0 < n := Fin.pos i₀
  have hα_pos : 0 < α := pos_of_hausdorffDist_range_Icc_le hn hx hH
  have hcov := (hausdorffDist_range_Icc_le_iff hn hx).mp hH
  have hak_nonneg : 0 ≤ dyadicErrorSeq k := dyadicErrorSeq_nonneg k
  rcases le_or_gt (x i) ((dyadicErrorSeq k + 1) * α) with hsmall | hlarge
  · rcases eq_or_lt_of_le (hx i).1 with hxi0 | hxi_pos
    · have hxeq : x i = x i₀ := by rw [← hxi0, hx0]
      have hyi0 : y i = 0 := by rw [(hiso.eq_iff_eq i i₀).mp hxeq, hy0]
      rw [← hxi0, hyi0, sub_zero]
      positivity
    · have hxi_gt : x i₀ < x i := by rw [hx0]; exact hxi_pos
      have hyi_pos : 0 < y i := by
        rw [← hy0]
        exact (lt_iff_lt_of_normalized hx hx0 hx1 hy0 hy1 hiso i₀ i).mp hxi_gt
      linarith
  · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let L : ℝ := (2 : ℝ) ^ k * (x i - (dyadicErrorSeq k + 1) * α)
    have hL_pos : 0 < L := mul_pos hpow_pos (by linarith)
    let M : ℕ := Nat.ceil L
    have hL_le : L ≤ (M : ℝ) := Nat.le_ceil L
    have hM_lt : (M : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    have hM_lo : x i - (dyadicErrorSeq k + 1) * α ≤ (M : ℝ) / (2 : ℝ) ^ k :=
      (le_div_iff₀ hpow_pos).mpr (by simpa only [L, mul_comm] using hL_le)
    have hM_hi_mul : (M : ℝ) < (2 : ℝ) ^ k * (x i - dyadicErrorSeq k * α) := by
      calc (M : ℝ) < L + 1 := hM_lt
        _ ≤ L + (2 : ℝ) ^ k * α := by linarith
        _ = (2 : ℝ) ^ k * (x i - dyadicErrorSeq k * α) := by simp only [L]; ring
    have hM_hi : (M : ℝ) / (2 : ℝ) ^ k + dyadicErrorSeq k * α < x i := by
      have hdiv : (M : ℝ) / (2 : ℝ) ^ k < x i - dyadicErrorSeq k * α :=
        (div_lt_iff₀ hpow_pos).mpr (by simpa only [mul_comm] using hM_hi_mul)
      linarith
    have hM_le_pow : M ≤ 2 ^ k := by
      have hlt_pow : (M : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
        have hxi1 : x i - dyadicErrorSeq k * α ≤ 1 := by
          linarith [(hx i).2, mul_nonneg hak_nonneg hα_pos.le]
        calc (M : ℝ) < (2 : ℝ) ^ k * (x i - dyadicErrorSeq k * α) := hM_hi_mul
          _ ≤ (2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hxi1 hpow_pos.le
          _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
      exact (Nat.cast_lt.mp hlt_pow).le
    let j := dyadicIdx x i₀ i₁ k M
    have hxj_le : x j ≤ (M : ℝ) / (2 : ℝ) ^ k + dyadicErrorSeq k * α :=
      x_dyadicIdx_le hx hx0 hx1 hα_pos hcov k M hM_le_pow
    have hyj_ge : (M : ℝ) / (2 : ℝ) ^ k ≤ y j :=
      le_y_dyadicIdx hx hx0 hx1 hy0 hy1 hiso k M hM_le_pow
    have hxj_lt : x j < x i := hxj_le.trans_lt hM_hi
    have hyj_lt : y j < y i :=
      (lt_iff_lt_of_normalized hx hx0 hx1 hy0 hy1 hiso j i).mp hxj_lt
    linarith

/-- Two-sided normalized bound proved by applying `sub_lt_dyadicErrorSeq_of_normalized` to `(x, y)`
and to the reflected pair `(1 - x, 1 - y)`. -/
private lemma abs_sub_lt_dyadicErrorSeq_of_normalized {n : ℕ} {x y : Fin n → ℝ} {i₀ i₁ : Fin n}
    {α : ℝ} (k : ℕ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (hx0 : x i₀ = 0) (hx1 : x i₁ = 1)
    (hy0 : y i₀ = 0) (hy1 : y i₁ = 1)
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α)
    (hk : 1 ≤ (2 : ℝ) ^ k * α) (hiso : AreWeaklyIsotonic x y) (i : Fin n) :
    |x i - y i| < (dyadicErrorSeq k + 1) * α := by
  have h1 : x i - y i < (dyadicErrorSeq k + 1) * α :=
    sub_lt_dyadicErrorSeq_of_normalized k hx hx0 hx1 hy0 hy1 hH hk hiso i
  let R : ℝ ≃ᵈ ℝ := affineSimilarity (-1) 1 (by norm_num)
  have hRx : ∀ j, (R ∘ x) j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    simp only [Function.comp_apply, R, affineSimilarity_apply]
    exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
  have hRx0 : (R ∘ x) i₁ = 0 := by
    simp [R, hx1]
  have hRx1 : (R ∘ x) i₀ = 1 := by
    simp [R, hx0]
  have hRy0 : (R ∘ y) i₁ = 0 := by
    simp [R, hy1]
  have hRy1 : (R ∘ y) i₀ = 1 := by
    simp [R, hy0]
  have hn : 0 < n := Fin.pos i₀
  have hcov := (hausdorffDist_range_Icc_le_iff hn hx).mp hH
  have hRH : Metric.hausdorffDist (Set.range (R ∘ x)) (Set.Icc (0 : ℝ) 1) ≤ α := by
    refine (hausdorffDist_range_Icc_le_iff hn hRx).mpr fun t ht ↦ ?_
    obtain ⟨j, hj⟩ := hcov (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨j, ?_⟩
    have heq : t - (R ∘ x) j = -((1 - t) - x j) := by
      simp only [Function.comp_apply, R, affineSimilarity_apply]
      ring
    rw [heq, abs_neg]
    exact hj
  have hRiso : AreWeaklyIsotonic (R ∘ x) (R ∘ y) :=
    (areWeaklyIsotonic_dilationEquiv_comp_left x (R ∘ y) R).mpr
      ((areWeaklyIsotonic_dilationEquiv_comp_right x y R).mpr hiso)
  have h2 : (R ∘ x) i - (R ∘ y) i < (dyadicErrorSeq k + 1) * α :=
    sub_lt_dyadicErrorSeq_of_normalized k hRx hRx0 hRx1 hRy0 hRy1 hRH hk hRiso i
  have h2' : -(dyadicErrorSeq k + 1) * α < x i - y i := by
    simp only [Function.comp_apply, R, affineSimilarity_apply] at h2
    linarith
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- If `x : Fin n → ℝ` lies in `[0, 1]`, contains `0` and `1`, has Hausdorff distance at most `α`
from `[0, 1]`, and `y : Fin n → ℝ` is weakly isotonic to `x`, then for every `k : ℕ` satisfying
`1 ≤ 2 ^ k * α` there exists a similarity `A : ℝ ≃ᵈ ℝ` such that
`|x i - A (y i)| < (dyadicErrorSeq k + 1) * α` for all `i`. -/
theorem exists_similarity_dyadic_bound {n : ℕ} {x y : Fin n → ℝ} {α : ℝ} (k : ℕ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (h0 : ∃ i, x i = 0) (h1 : ∃ i, x i = 1)
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α)
    (hk : 1 ≤ (2 : ℝ) ^ k * α) (hiso : AreWeaklyIsotonic x y) :
    ∃ A : ℝ ≃ᵈ ℝ, ∀ i : Fin n, |x i - A (y i)| < (dyadicErrorSeq k + 1) * α := by
  obtain ⟨i₀, hx0⟩ := h0
  obtain ⟨i₁, hx1⟩ := h1
  have hne_x : x i₀ ≠ x i₁ := by rw [hx0, hx1]; norm_num
  have hne_y : y i₀ ≠ y i₁ := fun heq ↦ hne_x ((hiso.eq_iff_eq i₀ i₁).mpr heq)
  have hdiff_ne : y i₁ - y i₀ ≠ 0 := sub_ne_zero.mpr hne_y.symm
  let A : ℝ ≃ᵈ ℝ :=
    affineSimilarity (y i₁ - y i₀)⁻¹ (-y i₀ * (y i₁ - y i₀)⁻¹) (inv_ne_zero hdiff_ne)
  have hy0 : (A ∘ y) i₀ = 0 := by
    simp only [Function.comp_apply, A, affineSimilarity_apply]
    ring
  have hy1 : (A ∘ y) i₁ = 1 := by
    simp only [Function.comp_apply, A, affineSimilarity_apply]
    field_simp
    ring
  have hisoA : AreWeaklyIsotonic x (A ∘ y) :=
    (areWeaklyIsotonic_dilationEquiv_comp_right x y A).mpr hiso
  refine ⟨A, fun i ↦ ?_⟩
  exact abs_sub_lt_dyadicErrorSeq_of_normalized k hx hx0 hx1 hy0 hy1 hH hk hisoA i

end DyadicMidpointMesh

/-! ### 3. Sharp logarithmic upper bound on `[0, 1]` and large-`α` counterexample -/

section IntervalLogBound

/-- When `1 / 3 < α ≤ 1`, the identity similarity `DilationEquiv.refl ℝ` already satisfies
`|x i - A (y i)| ≤ 1 < 3 * α ≤ 2 * α * (Real.logb 2 (1 / α) + 3 / 2)` for any `x, y` in `[0, 1]`. -/
private lemma refl_similarity_logb_bound {n : ℕ} {x y : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hthird : 1 / 3 < α) (hα : α ≤ 1) :
    ∃ A : ℝ ≃ᵈ ℝ, ∀ i : Fin n, |x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2) := by
  have hα_pos : 0 < α := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 / α) :=
    Real.logb_nonneg one_lt_two (one_le_one_div hα_pos hα)
  refine ⟨DilationEquiv.refl ℝ, fun i ↦ ?_⟩
  have hdist_le : |x i - (DilationEquiv.refl ℝ) (y i)| ≤ 1 := by
    change |x i - y i| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
  exact hdist_le.trans_lt (by nlinarith)

/-- If `x : Fin n → ℝ` is contained in `[0, 1]`, attains both `0` and `1`, and has Hausdorff
distance at most `α ≤ 1` from `[0, 1]`, and `y : Fin n → ℝ` is a configuration in `[0, 1]` weakly
isotonic to `x`, then there exists a metric similarity `A : ℝ ≃ᵈ ℝ` such that
`|x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2)` for every `i : Fin n`. -/
theorem proposition_th_interval {n : ℕ} {x y : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (h0 : ∃ i, x i = 0) (h1 : ∃ i, x i = 1)
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (hiso : AreWeaklyIsotonic x y)
    (hα : α ≤ 1) :
    ∃ A : ℝ ≃ᵈ ℝ, ∀ i : Fin n, |x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2) := by
  by_cases hthird : 1 / 3 < α
  · exact refl_similarity_logb_bound hx hy hthird hα
  · push Not at hthird
    obtain ⟨i₀, hx0⟩ := h0
    have hα_pos : 0 < α := pos_of_hausdorffDist_range_Icc_le (Fin.pos i₀) hx hH
    let r : ℝ := Real.logb 2 (1 / α)
    have hlog_nonneg : 0 ≤ r := Real.logb_nonneg one_lt_two (one_le_one_div hα_pos hα)
    let k : ℕ := Nat.ceil r
    have hk_lt : (k : ℝ) < r + 1 := Nat.ceil_lt_add_one hlog_nonneg
    have hpow_ge : 1 / α ≤ (2 : ℝ) ^ k := by
      calc 1 / α = (2 : ℝ) ^ r :=
            (Real.rpow_logb zero_lt_two (by norm_num) (one_div_pos.mpr hα_pos)).symm
        _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil r)
        _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
    obtain ⟨A, hA⟩ :=
      exists_similarity_dyadic_bound k hx ⟨i₀, hx0⟩ h1 hH ((div_le_iff₀ hα_pos).mp hpow_ge) hiso
    refine ⟨A, fun i ↦ (hA i).trans_le ?_⟩
    have hak : dyadicErrorSeq k ≤ 2 * (k : ℝ) := dyadicErrorSeq_le_two_mul k
    nlinarith

/-- Similarity-displacement form of `proposition_th_interval`: under the same hypotheses,
`similarityDisplacement x y < 2 * α * (Real.logb 2 (1 / α) + 3 / 2)`. -/
theorem similarityDisplacement_lt_of_zero_mem_one_mem {n : ℕ} {x y : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (h0 : ∃ i, x i = 0) (h1 : ∃ i, x i = 1)
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (hiso : AreWeaklyIsotonic x y)
    (hα : α ≤ 1) :
    similarityDisplacement x y < 2 * α * (Real.logb 2 (1 / α) + 3 / 2) := by
  obtain ⟨i₀, hx0⟩ := h0
  have hn : 0 < n := Fin.pos i₀
  obtain ⟨A, hA⟩ := proposition_th_interval hx ⟨i₀, hx0⟩ h1 hH hy hiso hα
  have hmax : maxDisplacement x (A ∘ y) < 2 * α * (Real.logb 2 (1 / α) + 3 / 2) :=
    (maxDisplacement_lt_iff hn).mpr fun i ↦ by
      simpa only [Real.dist_eq, Function.comp_apply] using hA i
  exact (similarityDisplacement_le_maxDisplacement x y A).trans_lt hmax

/-- Concrete counterexample showing that an upper bound on `α` (such as `α ≤ 1`) is required in
`proposition_th_interval`: for `x = ![0, 1]`, `y = ![0, 1]`, and `α = 3`, all configuration and
Hausdorff-distance hypotheses hold, yet `2 * α * (Real.logb 2 (1 / α) + 3 / 2) < 0`, so no
similarity `A : ℝ ≃ᵈ ℝ` can satisfy `|x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2)`. -/
theorem th_interval_counterexample :
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![0, 1]
    let α : ℝ := 3
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ i, x i = 0) ∧
      (∃ i, x i = 1) ∧
      Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ∧
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      AreWeaklyIsotonic x y ∧
      ¬ ∃ A : ℝ ≃ᵈ ℝ, ∀ i : Fin 2, |x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2) := by
  dsimp only
  have hx : ∀ i : Fin 2, (![(0 : ℝ), 1] i) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp
  have hH : Metric.hausdorffDist (Set.range ![(0 : ℝ), 1]) (Set.Icc (0 : ℝ) 1) ≤ 3 := by
    refine (hausdorffDist_range_Icc_le_iff (by omega) hx).mpr fun t ht ↦ ⟨0, ?_⟩
    simp only [Matrix.cons_val_zero, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  refine ⟨hx, ⟨0, rfl⟩, ⟨1, rfl⟩, hH, hx, AreWeaklyIsotonic.refl _, ?_⟩
  rintro ⟨A, hA⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h89
  norm_num at h89
  have hlogb_neg : Real.logb 2 (1 / 3) + 3 / 2 < 0 := by
    rw [← Real.log_div_log, one_div, Real.log_inv, neg_div]
    have hdiv : 3 / 2 < Real.log 3 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]; linarith
    linarith
  linarith [hA 0, abs_nonneg (![(0 : ℝ), 1] 0 - A (![(0 : ℝ), 1] 0))]

/-- General logarithmic upper bound on `[0, 1]` without assuming `0, 1 ∈ Set.range x`: for any
`0 < n`, `x, y : Fin n → ℝ` in `[0, 1]` with `Metric.hausdorffDist (Set.range x) (Set.Icc 0 1) ≤ α`,
`α ≤ 1`, and `AreWeaklyIsotonic x y`, there exists `A : ℝ ≃ᵈ ℝ` such that
`|x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2)` for all `i : Fin n`. -/
theorem exists_similarity_logb_bound {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ} {α : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α)
    (hiso : AreWeaklyIsotonic x y) (hα : α ≤ 1) :
    ∃ A : ℝ ≃ᵈ ℝ, ∀ i : Fin n, |x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2) := by
  by_cases hthird : 1 / 3 < α
  · exact refl_similarity_logb_bound hx hy hthird hα
  · push Not at hthird
    have hα_pos : 0 < α := pos_of_hausdorffDist_range_Icc_le hn hx hH
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    obtain ⟨i₁, -, hi₁_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    let m : ℝ := x i₀
    let M : ℝ := x i₁
    have hm_le : ∀ i : Fin n, m ≤ x i := fun i ↦ hi₀_min i (Finset.mem_univ i)
    have hle_M : ∀ i : Fin n, x i ≤ M := fun i ↦ hi₁_max i (Finset.mem_univ i)
    have hcov := (hausdorffDist_range_Icc_le_iff hn hx).mp hH
    obtain ⟨j₀, hj₀⟩ := hcov 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨j₁, hj₁⟩ := hcov 1 ⟨zero_le_one, le_rfl⟩
    have hm_le_α : m ≤ α := (hm_le j₀).trans (by linarith [(abs_le.mp hj₀).1])
    have hM_ge : 1 - α ≤ M := (by linarith [(abs_le.mp hj₁).2] : 1 - α ≤ x j₁).trans (hle_M j₁)
    let d : ℝ := M - m
    have hd_pos : 0 < d := by linarith
    have hd_le_one : d ≤ 1 := by linarith [(hx i₀).1, (hx i₁).2]
    let B : ℝ ≃ᵈ ℝ := affineSimilarity d⁻¹ (-m * d⁻¹) (inv_ne_zero hd_pos.ne')
    let x' : Fin n → ℝ := B ∘ x
    have hx' : ∀ i : Fin n, x' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      have hval : x' i = (x i - m) / d := by
        simp only [x', Function.comp_apply, B, affineSimilarity_apply]; ring
      rw [hval]
      exact ⟨div_nonneg (sub_nonneg.mpr (hm_le i)) hd_pos.le,
        (div_le_one hd_pos).mpr (by linarith [hle_M i])⟩
    have h0' : ∃ i : Fin n, x' i = 0 := ⟨i₀, by
      simp only [x', Function.comp_apply, B, affineSimilarity_apply, m]; ring⟩
    have h1' : ∃ i : Fin n, x' i = 1 := ⟨i₁, by
      simp only [x', Function.comp_apply, B, affineSimilarity_apply]
      have hnum : d⁻¹ * x i₁ + -m * d⁻¹ = d / d := by simp only [M, d]; ring
      rw [hnum, div_self hd_pos.ne']⟩
    let α' : ℝ := α / d
    have hH' : Metric.hausdorffDist (Set.range x') (Set.Icc (0 : ℝ) 1) ≤ α' := by
      refine (hausdorffDist_range_Icc_le_iff hn hx').mpr fun t ht ↦ ?_
      let s : ℝ := d * t + m
      have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [ht.1, (hx i₀).1],
        by have := (hx i₁).2; nlinarith [ht.2]⟩
      obtain ⟨j, hj⟩ := hcov s hs
      refine ⟨j, ?_⟩
      have hdiff : t - x' j = (s - x j) / d := by
        simp only [x', Function.comp_apply, B, affineSimilarity_apply, s]; field_simp; ring
      rw [hdiff, abs_div, abs_of_pos hd_pos]
      exact div_le_div_of_nonneg_right hj hd_pos.le
    have hiso' : AreWeaklyIsotonic x' y :=
      (areWeaklyIsotonic_dilationEquiv_comp_left x y B).mpr hiso
    obtain ⟨A', hA'⟩ :=
      proposition_th_interval hx' h0' h1' hH' hy hiso' ((div_le_one hd_pos).mpr (by linarith))
    refine ⟨A'.trans B.symm, fun i ↦ ?_⟩
    have hpull : x i - (A'.trans B.symm) (y i) = d * (x' i - A' (y i)) := by
      change x i - B.symm (A' (y i)) = d * (B (x i) - A' (y i))
      simp only [B, affineSimilarity_apply, affineSimilarity_symm_apply]; field_simp; ring
    have hmul_lt : d * |x' i - A' (y i)| < 2 * α * (Real.logb 2 (1 / α') + 3 / 2) := by
      have hraw := mul_lt_mul_of_pos_left (hA' i) hd_pos
      have hrhs : d * (2 * α' * (Real.logb 2 (1 / α') + 3 / 2)) =
          2 * α * (Real.logb 2 (1 / α') + 3 / 2) := by simp only [α']; field_simp
      rwa [hrhs] at hraw
    have hlog_mono : Real.logb 2 (1 / α') ≤ Real.logb 2 (1 / α) := by
      rw [show 1 / α' = d / α by simp only [α', one_div_div]]
      exact Real.logb_le_logb_of_le one_lt_two (div_pos hd_pos hα_pos)
        (div_le_div_of_nonneg_right hd_le_one hα_pos.le)
    rw [hpull, abs_mul, abs_of_pos hd_pos]
    exact hmul_lt.trans_le (by nlinarith)

end IntervalLogBound

/-! ### 4. Uniform `O_ε(α ^ (1 - ε))` upper bound -/

section AsymptoticUpperBound

/-- Elementary calculus-free bound `2 * α * (Real.logb 2 (1 / α) + 3 / 2) ≤ C_ε * α ^ (1 - ε)`
for all `0 < α ≤ 1` and `0 < ε`, with explicit constant `C_ε = 2 / (ε * Real.log 2) + 3`. -/
private lemma two_mul_logb_bound_le_rpow {ε α : ℝ} (hε : 0 < ε) (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    2 * α * (Real.logb 2 (1 / α) + 3 / 2) ≤
      (2 / (ε * Real.log 2) + 3) * α ^ (1 - ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha_eps_pos : 0 < α ^ ε := Real.rpow_pos_of_pos hα_pos ε
  have ha_one_sub_nonneg : 0 ≤ α ^ (1 - ε) := Real.rpow_nonneg hα_pos.le (1 - ε)
  have ha_split : α = α ^ ε * α ^ (1 - ε) := by
    rw [← Real.rpow_add hα_pos, add_sub_cancel, Real.rpow_one]
  have ha_eps_le_one : α ^ ε ≤ 1 := Real.rpow_le_one hα_pos.le hα_le hε.le
  have hlog_bound : α ^ ε * Real.log (1 / α) ≤ 1 / ε := by
    have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα_pos
    have hu_pos : 0 < (1 / α) ^ ε := Real.rpow_pos_of_pos hinv_pos ε
    have hlog_le : Real.log ((1 / α) ^ ε) ≤ (1 / α) ^ ε := by
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    rw [Real.log_rpow hinv_pos, one_div, Real.inv_rpow hα_pos.le] at hlog_le
    have hmul : α ^ ε * (ε * Real.log α⁻¹) ≤ 1 := by
      calc α ^ ε * (ε * Real.log α⁻¹)
          ≤ α ^ ε * (α ^ ε)⁻¹ := mul_le_mul_of_nonneg_left hlog_le ha_eps_pos.le
        _ = 1 := mul_inv_cancel₀ ha_eps_pos.ne'
    rw [one_div, le_div_iff₀ hε]
    linarith
  have hlogb_bound : α ^ ε * Real.logb 2 (1 / α) ≤ 1 / (ε * Real.log 2) := by
    rw [← Real.log_div_log, ← mul_div_assoc, div_le_div_iff₀ hlog2_pos (mul_pos hε hlog2_pos)]
    have hmul := mul_le_mul_of_nonneg_right hlog_bound (mul_pos hε hlog2_pos).le
    have hrhs : 1 / ε * (ε * Real.log 2) = Real.log 2 := by field_simp
    nlinarith
  have hfactor : 2 * α * (Real.logb 2 (1 / α) + 3 / 2) =
      (2 * (α ^ ε * Real.logb 2 (1 / α)) + 3 * α ^ ε) * α ^ (1 - ε) := by
    calc 2 * α * (Real.logb 2 (1 / α) + 3 / 2)
        = 2 * (α ^ ε * α ^ (1 - ε)) * (Real.logb 2 (1 / α) + 3 / 2) := by rw [← ha_split]
      _ = (2 * (α ^ ε * Real.logb 2 (1 / α)) + 3 * α ^ ε) * α ^ (1 - ε) := by ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_right ?_ ha_one_sub_nonneg
  have h2 : 2 / (ε * Real.log 2) = 2 * (1 / (ε * Real.log 2)) := by ring
  linarith

/-- For every `ε > 0`, there exist constants `C > 0` and `α₀ > 0` depending only on `ε` such that
for any `n`-tuples `x, y : Fin n → ℝ` contained in `[0, 1]` with
`Metric.hausdorffDist (Set.range x) (Set.Icc 0 1) ≤ α ≤ α₀` and `AreWeaklyIsotonic x y`, there
exists a similarity `A : ℝ ≃ᵈ ℝ` satisfying `maxDisplacement x (A ∘ y) ≤ C * α ^ (1 - ε)`. -/
theorem exists_similarity_maxDisplacement_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ α₀ > (0 : ℝ),
      ∀ {n : ℕ} {x y : Fin n → ℝ} {α : ℝ},
        (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
        Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α →
        α ≤ α₀ → AreWeaklyIsotonic x y →
        ∃ A : ℝ ≃ᵈ ℝ, maxDisplacement x (A ∘ y) ≤ C * α ^ (1 - ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 2 / (ε * Real.log 2) + 3
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, 1, zero_lt_one, ?_⟩
  intro n x y α hx hy hH hα hiso
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨DilationEquiv.refl ℝ, ?_⟩
    rw [maxDisplacement_zero]
    have hα_nonneg : 0 ≤ α := Metric.hausdorffDist_nonneg.trans hH
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg hα_nonneg (1 - ε))
  · have hα_pos : 0 < α := pos_of_hausdorffDist_range_Icc_le hn hx hH
    obtain ⟨A, hA⟩ := exists_similarity_logb_bound hn hx hy hH hiso hα
    refine ⟨A, ?_⟩
    have hmax : maxDisplacement x (A ∘ y) ≤ 2 * α * (Real.logb 2 (1 / α) + 3 / 2) :=
      (maxDisplacement_le_iff hn).mpr fun i ↦ by
        simpa only [Real.dist_eq, Function.comp_apply] using (hA i).le
    exact hmax.trans (two_mul_logb_bound_le_rpow hε hα_pos hα)

/-- Uniform `O_ε(α ^ (1 - ε))` convergence rate for one-dimensional ordinal embedding: for every
`ε > 0`, there exist `C > 0` and `α₀ > 0` depending only on `ε` such that every weakly isotonic
pair `x, y : Fin n → ℝ` in `[0, 1]` with
`Metric.hausdorffDist (Set.range x) (Set.Icc 0 1) ≤ α ≤ α₀` satisfies
`similarityDisplacement x y ≤ C * α ^ (1 - ε)`. -/
theorem proposition_pr_intervalbound (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ α₀ > (0 : ℝ),
      ∀ {n : ℕ} {x y : Fin n → ℝ} {α : ℝ},
        (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
        Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α →
        α ≤ α₀ → AreWeaklyIsotonic x y →
        similarityDisplacement x y ≤ C * α ^ (1 - ε) := by
  obtain ⟨C, hC_pos, α₀, hα₀_pos, H⟩ := exists_similarity_maxDisplacement_le_rpow ε hε
  refine ⟨C, hC_pos, α₀, hα₀_pos, ?_⟩
  intro n x y α hx hy hH hα hiso
  obtain ⟨A, hA⟩ := H hx hy hH hα hiso
  exact (similarityDisplacement_le_maxDisplacement x y A).trans hA

end AsymptoticUpperBound

end Papers.arxiv_1904_12994
