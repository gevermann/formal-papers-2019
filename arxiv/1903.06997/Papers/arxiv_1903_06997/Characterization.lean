module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Grossack, "Extensions of Abelian
   Automata Groups", arXiv:1903.06997, https://arxiv.org/abs/1903.06997. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_06997.LimitingObject

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refutation of Theorem 3 and Exact Location Characterizations

This module formalizes Section 3 (*Characterizing Automata*, `main.tex:750-808`) of Chris Grossack,
*Extensions of Abelian Automata Groups* (`arXiv:1903.06997`).

As stated in `main.tex:760-763`, **Theorem 3** claims that every nontrivial abelian automaton `A`
can be located at `e₁` in `p⁻¹ · G` for some odd polynomial `p`. That universal claim is false: in
the cycle equation `p₁(A) v_f = p₂(A) e` (`main.tex:786`), inverting `p₂(A)` over `ℚ` can produce
non-integral entries when the cycle visits more than one odd state. We construct an explicit
10-state finite, invertible, nontrivial, abelian, strongly connected, minimal automaton
`counterexampleAutomaton` (`A_{3, 31} ⊆ C((1/2), 31)`) and prove unconditionally that it cannot be
anchored (nor located) at `e₁` in `C(A', e')` for any dimension `m' ≥ 1`, any half-integral
companion matrix `A'`, and any odd residuation vector `e'`.

We then prove the exact sound characterization theorems governing Section 3:
* exact unit criterion (`locatedAt_e1_iff_exists_unit`),
* exact divisibility criterion (`embeds_in_fracExt_iff_dvd`, `main.tex:804-807`), and
* single-odd-cycle sufficient condition (`anchoredAt_e1_of_single_odd_cycle`), which explains why
  the author's cycle inversion works integrally for `A_2^3` (`main.tex:838-846`).

## Main definitions

* `Papers.arxiv_1903_06997.halfCompanionOneHalf`: the rank-1 contracting companion matrix
  `A = (1/2)` with `χ(x) = x - 1/2` and `χ*(x) = x - 2`.
* `Papers.arxiv_1903_06997.counterexampleAutomaton`: the 10-state finite, strongly connected,
  minimal abelian automaton `A_{3, 31} ⊆ C((1/2), 31)`.

## Main results

* `Papers.arxiv_1903_06997.theorem_three_counterexample` and
  `Papers.arxiv_1903_06997.theorem_three_counterexample_universal`: unconditional refutation of
  Theorem 3 (`main.tex:760-763`) under all standing and local hypotheses, across all dimensions,
  matrices, and odd residuation vectors.
* `Papers.arxiv_1903_06997.counterexample_nonvacuous`: joint non-vacuity witness confirming all
  standing hypotheses on `counterexampleAutomaton`.
* `Papers.arxiv_1903_06997.locatedAt_e1_iff_exists_unit`: a strongly connected automaton located
  at `v₀ ∈ C(A, e₀)` can be located at `e₁ ∈ p⁻¹ · G` iff its state set contains a unit of
  `ℤ[x] / (χ*)`.
* `Papers.arxiv_1903_06997.embeds_in_fracExt_iff_dvd`: divisibility characterization
  `G(M) ≤ G(q⁻¹ · G) ↔ p ∣ q` for automata located at `e₁ ∈ p⁻¹ · G` (`main.tex:804-807`).
* `Papers.arxiv_1903_06997.anchoredAt_e1_of_single_odd_cycle`: any odd state with a cycle
  passing only through even intermediate states anchors its residuation closure at `e₁` in
  `(±(1 - x^k))⁻¹ · G`.
-/

public section

namespace Papers.arxiv_1903_06997

open Polynomial

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-! ### The rank-1 contracting companion matrix `A = (1/2)` -/

private theorem chiPoly_oneHalf_eq :
    chiPoly (![-1] : Fin 1 → ℤ) = X - C (1 / 2 : ℚ) := by
  rw [chiPoly_eq]
  rw [Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Fin.val_zero, pow_zero, mul_one, pow_one, Int.cast_neg,
    Int.cast_one]
  rw [map_neg, map_one]
  ring

private theorem irreducible_chi_oneHalf : Irreducible (chiPoly (![-1] : Fin 1 → ℤ)) := by
  rw [chiPoly_oneHalf_eq]
  set p : ℚ[X] := X - C (1 / 2 : ℚ)
  have hp_deg : p.natDegree = 1 := by
    rw [show p = X + C (-(1 / 2 : ℚ)) by simp [p, sub_eq_add_neg],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega
  have hp_ne : p ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_nu : ¬ IsUnit p := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hp_nu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hp_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hp_ne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
  by_cases ha : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree ha0).trans (by rw [ha]; rfl))
  · right
    have hb : b.natDegree = 0 := by omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree hb0).trans (by rw [hb]; rfl))

/-- The rank-1 contracting companion matrix `A = (1/2)` with `χ(x) = x - 1/2` and
`χ*(x) = x - 2`. -/
noncomputable def halfCompanionOneHalf : HalfIntCompanion 1 where
  g := ![-1]
  g0_sq := by decide
  irreducible_chi := irreducible_chi_oneHalf

theorem halfCompanionOneHalf_halfMul (v : Fin 1 → ℤ) :
    halfCompanionOneHalf.halfMul v = ![v 0 / 2] := by
  ext i
  fin_cases i
  rw [halfCompanionOneHalf.halfMul_apply]
  simp [halfCompanionOneHalf]

/-! ### The 10-state counterexample `A_{3, 31} ⊆ C((1/2), 31)` -/

/-- The 10 state vectors of `A_{3, 31} ⊆ C((1/2), 31)`. -/
def counterexampleVec : Fin 10 → (Fin 1 → ℤ)
  | ⟨0, _⟩ => ![3]
  | ⟨1, _⟩ => ![-14]
  | ⟨2, _⟩ => ![-7]
  | ⟨3, _⟩ => ![-19]
  | ⟨4, _⟩ => ![-25]
  | ⟨5, _⟩ => ![-28]
  | ⟨6, _⟩ => ![17]
  | ⟨7, _⟩ => ![24]
  | ⟨8, _⟩ => ![12]
  | ⟨9, _⟩ => ![6]

/-- The 10-state finite, invertible, strongly connected, minimal abelian automaton `A_{3, 31}`
providing an unconditional counterexample to Theorem 3 (`main.tex:760-763`). -/
def counterexampleAutomaton : MealyAutomaton (Fin 10) where
  trans
    | ⟨0, _⟩, ⟨0, _⟩ => (⟨1, by omega⟩, 1)
    | ⟨0, _⟩, ⟨1, _⟩ => (⟨6, by omega⟩, 0)
    | ⟨1, _⟩, a => (⟨2, by omega⟩, a)
    | ⟨2, _⟩, ⟨0, _⟩ => (⟨3, by omega⟩, 1)
    | ⟨2, _⟩, ⟨1, _⟩ => (⟨8, by omega⟩, 0)
    | ⟨3, _⟩, ⟨0, _⟩ => (⟨4, by omega⟩, 1)
    | ⟨3, _⟩, ⟨1, _⟩ => (⟨9, by omega⟩, 0)
    | ⟨4, _⟩, ⟨0, _⟩ => (⟨5, by omega⟩, 1)
    | ⟨4, _⟩, ⟨1, _⟩ => (⟨0, by omega⟩, 0)
    | ⟨5, _⟩, a => (⟨1, by omega⟩, a)
    | ⟨6, _⟩, ⟨0, _⟩ => (⟨2, by omega⟩, 1)
    | ⟨6, _⟩, ⟨1, _⟩ => (⟨7, by omega⟩, 0)
    | ⟨7, _⟩, a => (⟨8, by omega⟩, a)
    | ⟨8, _⟩, a => (⟨9, by omega⟩, a)
    | ⟨9, _⟩, a => (⟨0, by omega⟩, a)

theorem counterexampleAutomaton_isInvertible : counterexampleAutomaton.IsInvertible := by
  rw [MealyAutomaton.isInvertible_iff]
  intro s
  refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
  · dsimp only at h
    rw [MealyAutomaton.out_eq, MealyAutomaton.out_eq] at h
    fin_cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      simp_all [counterexampleAutomaton]
  · fin_cases s <;> rcases fin2_eq_zero_or_one b with rfl | rfl
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨0, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩
    · exact ⟨1, by dsimp only; rw [MealyAutomaton.out_eq]; rfl⟩

/-- Explicit Mealy embedding `counterexampleAutomaton → C((1/2), 31)`. -/
noncomputable def counterexampleEmbed :
    MealyHom counterexampleAutomaton (completeAutomaton halfCompanionOneHalf ![31]) where
  toFun := counterexampleVec
  map_res a s := by
    rw [MealyAutomaton.res_eq]
    fin_cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl
    · rw [completeAutomaton_res_zero_odd halfCompanionOneHalf ![31] _ ⟨1, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_odd halfCompanionOneHalf ![31] _ ⟨1, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_even halfCompanionOneHalf ![31] _ ⟨-7, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_even halfCompanionOneHalf ![31] _ ⟨-7, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_odd halfCompanionOneHalf ![31] _ ⟨-4, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_odd halfCompanionOneHalf ![31] _ ⟨-4, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_odd halfCompanionOneHalf ![31] _ ⟨-10, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_odd halfCompanionOneHalf ![31] _ ⟨-10, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_odd halfCompanionOneHalf ![31] _ ⟨-13, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_odd halfCompanionOneHalf ![31] _ ⟨-13, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_even halfCompanionOneHalf ![31] _ ⟨-14, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_even halfCompanionOneHalf ![31] _ ⟨-14, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_odd halfCompanionOneHalf ![31] _ ⟨8, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_odd halfCompanionOneHalf ![31] _ ⟨8, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_even halfCompanionOneHalf ![31] _ ⟨12, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_even halfCompanionOneHalf ![31] _ ⟨12, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_even halfCompanionOneHalf ![31] _ ⟨6, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_even halfCompanionOneHalf ![31] _ ⟨6, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_zero_even halfCompanionOneHalf ![31] _ ⟨3, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
    · rw [completeAutomaton_res_one_even halfCompanionOneHalf ![31] _ ⟨3, by decide⟩,
        halfCompanionOneHalf_halfMul]; ext i; fin_cases i; decide
  map_out a s := by
    rw [MealyAutomaton.out_eq]
    fin_cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨1, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨1, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨-7, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨-7, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨-4, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨-4, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨-10, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨-10, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨-13, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨-13, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨-14, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨-14, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨8, by decide⟩]; rfl
    · rw [completeAutomaton_out_odd halfCompanionOneHalf ![31] _ ⟨8, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨12, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨12, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨6, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨6, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨3, by decide⟩]; rfl
    · rw [completeAutomaton_out_even halfCompanionOneHalf ![31] _ ⟨3, by decide⟩]; rfl

theorem counterexampleAutomaton_eval_eq (s : Fin 10) :
    counterexampleAutomaton.eval counterexampleAutomaton_isInvertible s =
      completeEval halfCompanionOneHalf ![31] (counterexampleVec s) := by
  rw [← completeAutomaton_eval_eq]
  exact (counterexampleEmbed.eval_eq counterexampleAutomaton_isInvertible
    (completeAutomaton_isInvertible halfCompanionOneHalf ![31]) s).symm

/-- `counterexampleAutomaton` is minimal/reduced: all 10 states compute distinct tree
automorphisms. -/
theorem counterexampleAutomaton_eval_injective :
    Function.Injective (counterexampleAutomaton.eval counterexampleAutomaton_isInvertible) := by
  intro s t h
  rw [counterexampleAutomaton_eval_eq s, counterexampleAutomaton_eval_eq t] at h
  have hv := completeEval_injective halfCompanionOneHalf ⟨15, by decide⟩ h
  have h0 := congrFun hv 0
  fin_cases s <;> fin_cases t <;> first | rfl | (simp [counterexampleVec] at h0)

/-- `counterexampleAutomaton` is strongly connected: every state reaches every other state. -/
theorem counterexampleAutomaton_isStronglyConnected :
    counterexampleAutomaton.IsStronglyConnected := by
  rw [MealyAutomaton.isStronglyConnected_iff]
  have hstep : ∀ (x y : Fin 10) (a : Fin 2),
      counterexampleAutomaton.res a x = y → counterexampleAutomaton.Reachable x y := by
    intro x y a h; have hr := counterexampleAutomaton.reachable_step a x; rwa [h] at hr
  have e01 : counterexampleAutomaton.Reachable 0 1 :=
    hstep 0 1 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e12 : counterexampleAutomaton.Reachable 1 2 :=
    hstep 1 2 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e23 : counterexampleAutomaton.Reachable 2 3 :=
    hstep 2 3 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e34 : counterexampleAutomaton.Reachable 3 4 :=
    hstep 3 4 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e45 : counterexampleAutomaton.Reachable 4 5 :=
    hstep 4 5 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e40 : counterexampleAutomaton.Reachable 4 0 :=
    hstep 4 0 1 (by rw [MealyAutomaton.res_eq]; rfl)
  have e51 : counterexampleAutomaton.Reachable 5 1 :=
    hstep 5 1 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e06 : counterexampleAutomaton.Reachable 0 6 :=
    hstep 0 6 1 (by rw [MealyAutomaton.res_eq]; rfl)
  have e67 : counterexampleAutomaton.Reachable 6 7 :=
    hstep 6 7 1 (by rw [MealyAutomaton.res_eq]; rfl)
  have e78 : counterexampleAutomaton.Reachable 7 8 :=
    hstep 7 8 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e89 : counterexampleAutomaton.Reachable 8 9 :=
    hstep 8 9 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have e90 : counterexampleAutomaton.Reachable 9 0 :=
    hstep 9 0 0 (by rw [MealyAutomaton.res_eq]; rfl)
  have from0 : ∀ t : Fin 10, counterexampleAutomaton.Reachable 0 t := by
    intro t
    fin_cases t
    · exact counterexampleAutomaton.reachable_refl 0
    · exact e01
    · exact counterexampleAutomaton.reachable_trans e01 e12
    · exact counterexampleAutomaton.reachable_trans
        (counterexampleAutomaton.reachable_trans e01 e12) e23
    · exact counterexampleAutomaton.reachable_trans
        (counterexampleAutomaton.reachable_trans
          (counterexampleAutomaton.reachable_trans e01 e12) e23) e34
    · exact counterexampleAutomaton.reachable_trans
        (counterexampleAutomaton.reachable_trans
          (counterexampleAutomaton.reachable_trans
            (counterexampleAutomaton.reachable_trans e01 e12) e23) e34) e45
    · exact e06
    · exact counterexampleAutomaton.reachable_trans e06 e67
    · exact counterexampleAutomaton.reachable_trans
        (counterexampleAutomaton.reachable_trans e06 e67) e78
    · exact counterexampleAutomaton.reachable_trans
        (counterexampleAutomaton.reachable_trans
          (counterexampleAutomaton.reachable_trans e06 e67) e78) e89
  have to0 : ∀ s : Fin 10, counterexampleAutomaton.Reachable s 0 := by
    intro s
    fin_cases s
    · exact counterexampleAutomaton.reachable_refl 0
    · exact counterexampleAutomaton.reachable_trans e12
        (counterexampleAutomaton.reachable_trans e23
          (counterexampleAutomaton.reachable_trans e34 e40))
    · exact counterexampleAutomaton.reachable_trans e23
        (counterexampleAutomaton.reachable_trans e34 e40)
    · exact counterexampleAutomaton.reachable_trans e34 e40
    · exact e40
    · exact counterexampleAutomaton.reachable_trans e51
        (counterexampleAutomaton.reachable_trans e12
          (counterexampleAutomaton.reachable_trans e23
            (counterexampleAutomaton.reachable_trans e34 e40)))
    · exact counterexampleAutomaton.reachable_trans e67
        (counterexampleAutomaton.reachable_trans e78
          (counterexampleAutomaton.reachable_trans e89 e90))
    · exact counterexampleAutomaton.reachable_trans e78
        (counterexampleAutomaton.reachable_trans e89 e90)
    · exact counterexampleAutomaton.reachable_trans e89 e90
    · exact e90
  exact fun s t ↦ counterexampleAutomaton.reachable_trans (to0 s) (from0 t)

/-- `counterexampleAutomaton` is located at `![3] ∈ C((1/2), 31)`, and in particular generates
the full complete group `G(C((1/2), 31)) ≅ ℤ`. -/
theorem counterexampleAutomaton_located_at_3 :
    AutomatonLocatedAt counterexampleAutomaton counterexampleAutomaton_isInvertible
      halfCompanionOneHalf ![31] ![3] := by
  have he : Odd ((![31] : Fin 1 → ℤ) 0) := ⟨15, by decide⟩
  rw [automatonLocatedAt_iff]
  constructor
  · refine le_antisymm ?_ ?_
    · rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
      rintro _ ⟨s, rfl⟩
      rw [counterexampleAutomaton_eval_eq s]
      exact completeEval_mem_group halfCompanionOneHalf ![31] (counterexampleVec s)
    · rw [MealyAutomaton.group_eq_closure, Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      rw [completeAutomaton_eval_eq]
      have h3 : completeEval halfCompanionOneHalf ![31] ![3] ∈
          counterexampleAutomaton.group counterexampleAutomaton_isInvertible := by
        rw [← show counterexampleVec 0 = ![3] from rfl, ← counterexampleAutomaton_eval_eq 0]
        exact counterexampleAutomaton.eval_mem_group counterexampleAutomaton_isInvertible 0
      have h17 : completeEval halfCompanionOneHalf ![31] ![17] ∈
          counterexampleAutomaton.group counterexampleAutomaton_isInvertible := by
        rw [← show counterexampleVec 6 = ![17] from rfl, ← counterexampleAutomaton_eval_eq 6]
        exact counterexampleAutomaton.eval_mem_group counterexampleAutomaton_isInvertible 6
      have hzpow : ∀ (k : ℤ) (w : Fin 1 → ℤ),
          completeEval halfCompanionOneHalf ![31] w ∈
            counterexampleAutomaton.group counterexampleAutomaton_isInvertible →
          completeEval halfCompanionOneHalf ![31] (k • w) ∈
            counterexampleAutomaton.group counterexampleAutomaton_isInvertible := by
        intro k w hw
        have hhom := map_zsmul (completeEvalHom halfCompanionOneHalf he) k w
        simp only [completeEvalHom_apply] at hhom
        have heq : completeEval halfCompanionOneHalf ![31] (k • w) =
            (completeEval halfCompanionOneHalf ![31] w) ^ k :=
          congrArg Additive.toMul hhom
        rw [heq]
        exact (counterexampleAutomaton.group counterexampleAutomaton_isInvertible).zpow_mem hw k
      have h1 : completeEval halfCompanionOneHalf ![31] ![1] ∈
          counterexampleAutomaton.group counterexampleAutomaton_isInvertible := by
        have hcomb : (![1] : Fin 1 → ℤ) = (6 : ℤ) • ![3] - ![17] := by
          ext i; fin_cases i; decide
        rw [hcomb, completeEval_sub halfCompanionOneHalf he]
        exact (counterexampleAutomaton.group counterexampleAutomaton_isInvertible).mul_mem
          (hzpow 6 ![3] h3)
          ((counterexampleAutomaton.group counterexampleAutomaton_isInvertible).inv_mem h17)
      have hv : v = v 0 • ![1] := by ext i; fin_cases i; simp
      rw [hv]
      exact hzpow (v 0) ![1] h1
  · have hcl : (completeAutomaton halfCompanionOneHalf ![31]).resClosure ![3] =
        Set.range counterexampleVec := by
      ext v
      rw [MealyAutomaton.mem_resClosure_iff]
      constructor
      · intro h
        refine (completeAutomaton halfCompanionOneHalf ![31]).reachable_induction
          (P := fun x ↦ x ∈ Set.range counterexampleVec) ⟨0, rfl⟩ ?_ h
        rintro t ⟨s, rfl⟩ a
        refine ⟨counterexampleAutomaton.res a s, ?_⟩
        exact counterexampleEmbed.map_res a s
      · rintro ⟨s, rfl⟩
        have hreach0 : counterexampleAutomaton.Reachable 0 s :=
          (MealyAutomaton.isStronglyConnected_iff _).mp
            counterexampleAutomaton_isStronglyConnected 0 s
        refine counterexampleAutomaton.reachable_induction
          (P := fun t ↦ (completeAutomaton halfCompanionOneHalf ![31]).Reachable
            ![3] (counterexampleVec t))
          ((completeAutomaton halfCompanionOneHalf ![31]).reachable_refl _) ?_ hreach0
        intro t ht a
        have hmap : counterexampleVec (counterexampleAutomaton.res a t) =
            (completeAutomaton halfCompanionOneHalf ![31]).res a (counterexampleVec t) :=
          counterexampleEmbed.map_res a t
        rw [hmap]
        exact (completeAutomaton halfCompanionOneHalf ![31]).reachable_trans ht
          ((completeAutomaton halfCompanionOneHalf ![31]).reachable_step a _)
    rw [hcl]
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨counterexampleVec s, ⟨s, rfl⟩, (counterexampleAutomaton_eval_eq s).symm⟩
    · rintro ⟨v, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, counterexampleAutomaton_eval_eq s⟩

theorem counterexampleAutomaton_isAbelian :
    counterexampleAutomaton.IsAbelian counterexampleAutomaton_isInvertible := by
  have he : Odd ((![31] : Fin 1 → ℤ) 0) := ⟨15, by decide⟩
  rw [MealyAutomaton.isAbelian_iff,
    ((automatonLocatedAt_iff _ _ _ _ _).mp counterexampleAutomaton_located_at_3).1]
  exact (MealyAutomaton.isAbelian_iff _ _).mp
    (completeAutomaton_isAbelian halfCompanionOneHalf he)

theorem counterexampleAutomaton_nontrivial :
    ¬ counterexampleAutomaton.IsTrivial counterexampleAutomaton_isInvertible := by
  intro htriv
  rw [MealyAutomaton.isTrivial_iff,
    ((automatonLocatedAt_iff _ _ _ _ _).mp counterexampleAutomaton_located_at_3).1] at htriv
  have he : Odd ((![31] : Fin 1 → ℤ) 0) := ⟨15, by decide⟩
  have hmem : delta halfCompanionOneHalf ∈
      (completeAutomaton halfCompanionOneHalf ![31]).group
        (completeAutomaton_isInvertible halfCompanionOneHalf ![31]) := by
    rw [← delta_located_at_e halfCompanionOneHalf he]
    exact completeEval_mem_group halfCompanionOneHalf ![31] ![31]
  rw [htriv] at hmem
  exact delta_ne_one halfCompanionOneHalf hmem

/-! ### Unconditional refutation of Theorem 3 (`main.tex:760-763`) -/

private theorem counterexample_not_anchored_oneHalf (e' : Fin 1 → ℤ) (he' : Odd (e' 0)) :
    ¬ AutomatonAnchoredAt counterexampleAutomaton halfCompanionOneHalf e' (stdBasisOne 1) := by
  rw [automatonAnchoredAt_iff]
  rintro ⟨φ, s, hs⟩
  have he31 : Odd ((![31] : Fin 1 → ℤ) 0) := ⟨15, by decide⟩
  have heval_eq : completeEval halfCompanionOneHalf ![31] (counterexampleVec s) =
      completeEval halfCompanionOneHalf e' (stdBasisOne 1) := by
    rw [← counterexampleAutomaton_eval_eq s, ← hs, ← completeAutomaton_eval_eq]
    exact (φ.eval_eq counterexampleAutomaton_isInvertible
      (completeAutomaton_isInvertible halfCompanionOneHalf e') s).symm
  let p31 : halfCompanionOneHalf.QuotRing := halfCompanionOneHalf.vecEquivQuot ![31]
  let pk : halfCompanionOneHalf.QuotRing := halfCompanionOneHalf.vecEquivQuot e'
  have hp31 : p31 ∈ oddSubmonoid halfCompanionOneHalf :=
    (mem_oddSubmonoid_iff _ _).mpr ((halfCompanionOneHalf.odd_zero_iff_ev0Mod2_eq_one _).mp he31)
  have hpk : pk ∈ oddSubmonoid halfCompanionOneHalf :=
    (mem_oddSubmonoid_iff _ _).mpr ((halfCompanionOneHalf.odd_zero_iff_ev0Mod2_eq_one _).mp he')
  have hpq : p31 * pk ∈ oddSubmonoid halfCompanionOneHalf :=
    (oddSubmonoid halfCompanionOneHalf).mul_mem hp31 hpk
  have hsymm31 : halfCompanionOneHalf.vecEquivQuot.symm p31 = ![31] :=
    halfCompanionOneHalf.vecEquivQuot.symm_apply_apply _
  have hsymmk : halfCompanionOneHalf.vecEquivQuot.symm pk = e' :=
    halfCompanionOneHalf.vecEquivQuot.symm_apply_apply _
  have hlhs := completeEval_qmul halfCompanionOneHalf hp31 hpq (mul_comm pk p31)
    (counterexampleVec s)
  have hrhs := completeEval_qmul halfCompanionOneHalf hpk hpq rfl (stdBasisOne 1)
  rw [hsymm31] at hlhs
  rw [hsymmk] at hrhs
  have hcomb : completeEval halfCompanionOneHalf (halfCompanionOneHalf.vecEquivQuot.symm (p31 * pk))
      (halfCompanionOneHalf.qmul pk (counterexampleVec s)) =
      completeEval halfCompanionOneHalf (halfCompanionOneHalf.vecEquivQuot.symm (p31 * pk))
        (halfCompanionOneHalf.qmul p31 (stdBasisOne 1)) := by
    rw [hlhs, hrhs, heval_eq]
  have hveq := completeEval_injective halfCompanionOneHalf
    (odd_vec_of_mem_oddSubmonoid halfCompanionOneHalf hpq) hcomb
  have hqeq : pk * halfCompanionOneHalf.vecEquivQuot (counterexampleVec s) = p31 := by
    have := congrArg halfCompanionOneHalf.vecEquivQuot hveq
    simpa only [HalfIntCompanion.vecEquivQuot_qmul, HalfIntCompanion.vecEquivQuot_e1, mul_one]
      using this
  have hvec_q : ∀ v : Fin 1 → ℤ,
      halfCompanionOneHalf.vecEquivQuot v = (v 0 : halfCompanionOneHalf.QuotRing) := by
    intro v
    rw [halfCompanionOneHalf.vecEquivQuot_apply, Fin.sum_univ_one]
    simp [zsmul_eq_mul]
  have hqmul_int : (e' 0 * counterexampleVec s 0 : ℤ) = 31 := by
    have h1 : halfCompanionOneHalf.vecEquivQuot ![e' 0 * counterexampleVec s 0] =
        halfCompanionOneHalf.vecEquivQuot ![31] := by
      rw [hvec_q, hvec_q]
      change ((e' 0 * counterexampleVec s 0 : ℤ) : halfCompanionOneHalf.QuotRing) =
        ((31 : ℤ) : halfCompanionOneHalf.QuotRing)
      rw [Int.cast_mul, ← hvec_q e', ← hvec_q (counterexampleVec s), hqeq]
      exact hvec_q ![31]
    have h2 := congrFun (halfCompanionOneHalf.vecEquivQuot.injective h1) 0
    simpa using h2
  have hdvd : counterexampleVec s 0 ∣ 31 := ⟨e' 0, by linarith⟩
  fin_cases s <;> simp [counterexampleVec] at hdvd

/-- **Universal Refutation of Theorem 3** (`main.tex:760-763`): across EVERY dimension `m' ≥ 1`,
EVERY half-integral companion matrix `A' : HalfIntCompanion m'`, and EVERY odd residuation vector
`e' : Fin m' → ℤ`, the finite, invertible, nontrivial, abelian, strongly connected, minimal
automaton `counterexampleAutomaton` CANNOT be anchored at `e₁ ∈ C(A', e')`. -/
theorem theorem_three_counterexample_universal (m' : ℕ) [NeZero m'] (A' : HalfIntCompanion m')
    (e' : Fin m' → ℤ) (he' : Odd (e' 0)) :
    ¬ AutomatonAnchoredAt counterexampleAutomaton A' e' (stdBasisOne m') := by
  intro hanch
  obtain ⟨φ, s, hs⟩ := (automatonAnchoredAt_iff _ _ _ _).mp hanch
  have h0_eval : counterexampleAutomaton.eval counterexampleAutomaton_isInvertible 0 =
      completeEval A' e' (φ 0) := by
    rw [← completeAutomaton_eval_eq]
    exact (φ.eval_eq counterexampleAutomaton_isInvertible
      (completeAutomaton_isInvertible A' e') 0).symm
  have h0_eval31 : counterexampleAutomaton.eval counterexampleAutomaton_isInvertible 0 =
      completeEval halfCompanionOneHalf ![31] ![3] :=
    counterexampleAutomaton_eval_eq 0
  have hφ0_odd : Odd ((φ 0) 0) := by
    rw [← completeEval_isOdd_eq_true A' e', ← h0_eval, h0_eval31,
      completeEval_isOdd_eq_true]
    exact ⟨1, by decide⟩
  have hgamma_eq : gamma A' = gamma halfCompanionOneHalf := by
    rw [← gamma_eq_res_one_mul_res_zero_inv A' he' hφ0_odd, ← h0_eval, h0_eval31,
      gamma_eq_res_one_mul_res_zero_inv halfCompanionOneHalf ⟨15, by decide⟩ ⟨1, by decide⟩]
  have hgamma_half_eq_delta : gamma halfCompanionOneHalf = delta halfCompanionOneHalf := by
    rw [gamma_eq_completeEval halfCompanionOneHalf (stdBasisOne_odd 1),
      halfCompanionOneHalf_halfMul]
    have h1 : (![((2 : ℕ) • stdBasisOne 1) 0 / 2] : Fin 1 → ℤ) = stdBasisOne 1 := by
      ext i; fin_cases i; simp
    rw [h1]
    exact delta_located_at_e halfCompanionOneHalf (stdBasisOne_odd 1)
  let vγ : Fin m' → ℤ := A'.halfMul (2 • stdBasisOne m')
  have hgammaA'_eval : gamma A' = completeEval A' (stdBasisOne m') vγ :=
    gamma_eq_completeEval A' (stdBasisOne_odd m')
  have hvγ_odd : Odd (vγ 0) := by
    rw [← completeEval_isOdd_eq_true A' (stdBasisOne m'), ← hgammaA'_eval, hgamma_eq,
      hgamma_half_eq_delta, delta_isOdd]
  have hvγ_res0 : (completeAutomaton A' (stdBasisOne m')).res 0 vγ = 0 := by
    apply completeEval_injective A' (stdBasisOne_odd m')
    rw [← completeEval_res, ← hgammaA'_eval, hgamma_eq, hgamma_half_eq_delta, delta_res_zero,
      completeEval_zero]
  rw [completeAutomaton_res_zero_odd A' (stdBasisOne m') vγ hvγ_odd] at hvγ_res0
  have hvγ_eq_e1 : vγ = stdBasisOne m' := by
    have hsub := congrArg A'.invMatrix.mulVec hvγ_res0
    rw [A'.invMatrix_mulVec_halfMul (hvγ_odd.sub_odd (stdBasisOne_odd m')),
      Matrix.mulVec_zero] at hsub
    exact sub_eq_zero.mp hsub
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero (NeZero.ne m')
  have hlast := congrFun hvγ_eq_e1 ⟨m' - 1, by omega⟩
  have hvγ_last : vγ ⟨m' - 1, by omega⟩ = -A'.g 0 := by
    unfold vγ
    rw [A'.halfMul_apply]
    have h0 : ((2 : ℕ) • stdBasisOne m') 0 = 2 := by simp
    have hnot : ¬ (m' - 1 + 1 < m') := by omega
    have hsub : (⟨m' - 1 - (m' - 1), by omega⟩ : Fin m') = 0 := by ext; dsimp; omega
    rw [h0, show (2 : ℤ) / 2 = 1 by decide, mul_one, dite_eq_right hnot, add_zero, hsub]
  rw [hvγ_last] at hlast
  have hm'_eq_one : m' = 1 := by
    by_contra hne
    have hidx_ne : (⟨m' - 1, by omega⟩ : Fin m') ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hrhs : stdBasisOne m' ⟨m' - 1, by omega⟩ = 0 := stdBasisOne_apply_of_ne hidx_ne
    rw [hrhs] at hlast
    exact A'.g0_ne_zero (by linarith)
  subst hm'_eq_one
  have hg0 : A'.g 0 = -1 := by
    have h1 : stdBasisOne 1 ⟨0, by omega⟩ = 1 := stdBasisOne_zero 1
    simp only [Nat.sub_self, h1] at hlast
    linarith
  have hA'_eq : A' = halfCompanionOneHalf := by
    ext i
    fin_cases i
    exact hg0
  subst hA'_eq
  exact counterexample_not_anchored_oneHalf e' he' hanch

/-- **Refutation of Theorem 3** (`main.tex:760-763`) in the exact polynomial-denominator phrasing
of the paper: for no polynomial `p ∈ ℤ[X]` with odd constant term can `counterexampleAutomaton` be
anchored (or located) at `e₁ ∈ p⁻¹ · G`. -/
theorem theorem_three_counterexample :
    ¬ ∃ (p : ℤ[X]), Odd (p.coeff 0) ∧
      AutomatonAnchoredAt counterexampleAutomaton halfCompanionOneHalf
        (halfCompanionOneHalf.vecEquivQuot.symm
          (AdjoinRoot.mk halfCompanionOneHalf.invCharPoly p))
        (stdBasisOne 1) := by
  rintro ⟨p, hp, hanch⟩
  have hp' : AdjoinRoot.mk halfCompanionOneHalf.invCharPoly p ∈
      oddSubmonoid halfCompanionOneHalf :=
    (mem_oddSubmonoid_mk_iff halfCompanionOneHalf p).mpr hp
  exact theorem_three_counterexample_universal 1 halfCompanionOneHalf _
    (odd_vec_of_mem_oddSubmonoid halfCompanionOneHalf hp') hanch

/-- Corollary: `counterexampleAutomaton` cannot be located at `e₁ ∈ p⁻¹ · G` for any odd
polynomial `p ∈ ℤ[X]`. -/
theorem theorem_three_counterexample_located :
    ¬ ∃ (p : ℤ[X]), Odd (p.coeff 0) ∧
      AutomatonLocatedAt counterexampleAutomaton counterexampleAutomaton_isInvertible
        halfCompanionOneHalf
        (halfCompanionOneHalf.vecEquivQuot.symm
          (AdjoinRoot.mk halfCompanionOneHalf.invCharPoly p))
        (stdBasisOne 1) := by
  rintro ⟨p, hp, hloc⟩
  have hp' : AdjoinRoot.mk halfCompanionOneHalf.invCharPoly p ∈
      oddSubmonoid halfCompanionOneHalf :=
    (mem_oddSubmonoid_mk_iff halfCompanionOneHalf p).mpr hp
  exact theorem_three_counterexample
    ⟨p, hp, hloc.anchoredAt (odd_vec_of_mem_oddSubmonoid halfCompanionOneHalf hp')⟩

/-- Joint non-vacuity witness for the standing and local hypotheses of Theorem 3 together with
its universal refutation. -/
theorem counterexample_nonvacuous :
    Fintype.card (Fin 10) = 10 ∧
    counterexampleAutomaton.IsInvertible ∧
    ¬ counterexampleAutomaton.IsTrivial counterexampleAutomaton_isInvertible ∧
    counterexampleAutomaton.IsAbelian counterexampleAutomaton_isInvertible ∧
    counterexampleAutomaton.IsStronglyConnected ∧
    Function.Injective (counterexampleAutomaton.eval counterexampleAutomaton_isInvertible) ∧
    AutomatonLocatedAt counterexampleAutomaton counterexampleAutomaton_isInvertible
      halfCompanionOneHalf ![31] ![3] ∧
    (∀ (m' : ℕ) [NeZero m'] (A' : HalfIntCompanion m') (e' : Fin m' → ℤ), Odd (e' 0) →
      ¬ AutomatonAnchoredAt counterexampleAutomaton A' e' (stdBasisOne m')) :=
  ⟨Fintype.card_fin 10, counterexampleAutomaton_isInvertible, counterexampleAutomaton_nontrivial,
    counterexampleAutomaton_isAbelian, counterexampleAutomaton_isStronglyConnected,
    counterexampleAutomaton_eval_injective, counterexampleAutomaton_located_at_3,
    fun m' _ A' e' he' ↦ theorem_three_counterexample_universal m' A' e' he'⟩

/-! ### Exact sound characterization theorems for Section 3 -/

variable {m : ℕ} [NeZero m]

/-- Necessary divisibility condition for anchoring at `e₁`: if an invertible automaton `M` embeds
into `C(A, e₀)` via `ψ` and can be anchored at `e₁ ∈ C(A, e₁')` (for odd `e₀, e₁'`), then some
state image `ψ s` divides `e₀` in `ℤ[x] / (χ*)`. -/
theorem anchoredAt_e1_implies_dvd {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (A : HalfIntCompanion m) {e₀ e₁' : Fin m → ℤ} (he₀ : Odd (e₀ 0)) (he₁' : Odd (e₁' 0))
    (ψ : MealyHom M (completeAutomaton A e₀))
    (hanch : AutomatonAnchoredAt M A e₁' (stdBasisOne m)) :
    ∃ s : S, A.vecEquivQuot (ψ s) ∣ A.vecEquivQuot e₀ := by
  obtain ⟨φ, s, hs⟩ := (automatonAnchoredAt_iff _ _ _ _).mp hanch
  have heval : completeEval A e₀ (ψ s) = completeEval A e₁' (stdBasisOne m) := by
    rw [← completeAutomaton_eval_eq, ← completeAutomaton_eval_eq, ← hs]
    exact (ψ.eval_eq hM (completeAutomaton_isInvertible A e₀) s).trans
      (φ.eval_eq hM (completeAutomaton_isInvertible A e₁') s).symm
  let p₀ : A.QuotRing := A.vecEquivQuot e₀
  let p₁ : A.QuotRing := A.vecEquivQuot e₁'
  have hp₀ : p₀ ∈ oddSubmonoid A :=
    (mem_oddSubmonoid_iff A p₀).mpr ((A.odd_zero_iff_ev0Mod2_eq_one e₀).mp he₀)
  have hp₁ : p₁ ∈ oddSubmonoid A :=
    (mem_oddSubmonoid_iff A p₁).mpr ((A.odd_zero_iff_ev0Mod2_eq_one e₁').mp he₁')
  have hpq : p₀ * p₁ ∈ oddSubmonoid A := (oddSubmonoid A).mul_mem hp₀ hp₁
  have h1 := completeEval_qmul A hp₀ hpq (mul_comm p₁ p₀) (ψ s)
  have h2 := completeEval_qmul A hp₁ hpq rfl (stdBasisOne m)
  rw [LinearEquiv.symm_apply_apply] at h1 h2
  have hcomb : completeEval A (A.vecEquivQuot.symm (p₀ * p₁)) (A.qmul p₁ (ψ s)) =
      completeEval A (A.vecEquivQuot.symm (p₀ * p₁)) (A.qmul p₀ (stdBasisOne m)) := by
    rw [h1, h2, heval]
  have hveq := completeEval_injective A (odd_vec_of_mem_oddSubmonoid A hpq) hcomb
  have hqeq : p₁ * A.vecEquivQuot (ψ s) = p₀ := by
    have := congrArg A.vecEquivQuot hveq
    simpa only [HalfIntCompanion.vecEquivQuot_qmul, HalfIntCompanion.vecEquivQuot_e1, mul_one]
      using this
  exact ⟨s, ⟨p₁, by rw [mul_comm, hqeq]⟩⟩

/-- **Exact Unit Criterion** (sharp replacement for Theorem 3): a strongly connected invertible
automaton `M` located at `v₀ ∈ C(A, e₀)` (with `e₀` odd) can be located at `e₁ ∈ p⁻¹ · G` for some
odd polynomial `p ∈ ℤ[X]` if and only if its residuation closure `A_{v₀} ⊆ C(A, e₀)` contains a
vector whose class in `ℤ[x] / (χ*)` is a unit. -/
theorem locatedAt_e1_iff_exists_unit {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (hsc : M.IsStronglyConnected) (A : HalfIntCompanion m) {e₀ v₀ : Fin m → ℤ} (he₀ : Odd (e₀ 0))
    (hloc : AutomatonLocatedAt M hM A e₀ v₀) :
    (∃ p : ℤ[X], Odd (p.coeff 0) ∧
      AutomatonLocatedAt M hM A (A.vecEquivQuot.symm (AdjoinRoot.mk A.invCharPoly p))
        (stdBasisOne m)) ↔
    (∃ u ∈ (completeAutomaton A e₀).resClosure v₀, IsUnit (A.vecEquivQuot u)) := by
  constructor
  · rintro ⟨p, hp, hloc'⟩
    have hp' : AdjoinRoot.mk A.invCharPoly p ∈ oddSubmonoid A :=
      (mem_oddSubmonoid_mk_iff A p).mpr hp
    let e₁' := A.vecEquivQuot.symm (AdjoinRoot.mk A.invCharPoly p)
    have he₁' : Odd (e₁' 0) := odd_vec_of_mem_oddSubmonoid A hp'
    have hmem_range : completeEval A e₁' (stdBasisOne m) ∈ Set.range (M.eval hM) := by
      rw [((automatonLocatedAt_iff _ _ _ _ _).mp hloc').2]
      exact ⟨stdBasisOne m, (completeAutomaton A e₁').mem_resClosure_self _, rfl⟩
    rw [((automatonLocatedAt_iff _ _ _ _ _).mp hloc).2] at hmem_range
    obtain ⟨u, hu_cl, hu_eval⟩ := hmem_range
    let p₀ : A.QuotRing := A.vecEquivQuot e₀
    let p₁ : A.QuotRing := AdjoinRoot.mk A.invCharPoly p
    have hp₀ : p₀ ∈ oddSubmonoid A :=
      (mem_oddSubmonoid_iff A p₀).mpr ((A.odd_zero_iff_ev0Mod2_eq_one e₀).mp he₀)
    have hpq : p₀ * p₁ ∈ oddSubmonoid A := (oddSubmonoid A).mul_mem hp₀ hp'
    have hq1 := completeEval_qmul A hp₀ hpq (mul_comm p₁ p₀) u
    have hq2 := completeEval_qmul A hp' hpq rfl (stdBasisOne m)
    rw [LinearEquiv.symm_apply_apply] at hq1
    have hcomb : completeEval A (A.vecEquivQuot.symm (p₀ * p₁)) (A.qmul p₁ u) =
        completeEval A (A.vecEquivQuot.symm (p₀ * p₁)) (A.qmul p₀ (stdBasisOne m)) := by
      rw [hq1, hq2, hu_eval]
    have hveq := completeEval_injective A (odd_vec_of_mem_oddSubmonoid A hpq) hcomb
    have hmul_u : p₁ * A.vecEquivQuot u = p₀ := by
      have := congrArg A.vecEquivQuot hveq
      simpa only [HalfIntCompanion.vecEquivQuot_qmul, HalfIntCompanion.vecEquivQuot_e1, mul_one]
        using this
    have hge_eq : (completeAutomaton A e₀).group (completeAutomaton_isInvertible A e₀) =
        (completeAutomaton A e₁').group (completeAutomaton_isInvertible A e₁') :=
      ((automatonLocatedAt_iff _ _ _ _ _).mp hloc).1.symm.trans
        ((automatonLocatedAt_iff _ _ _ _ _).mp hloc').1
    have he1_in : completeEval A e₀ (stdBasisOne m) ∈ Set.range (completeEval A e₁') := by
      rw [← completeAutomaton_group_eq_range A he₁', ← hge_eq]
      exact completeEval_mem_group A e₀ (stdBasisOne m)
    obtain ⟨w, hw⟩ := he1_in
    have hq3 := completeEval_qmul A hp₀ hpq (mul_comm p₁ p₀) (stdBasisOne m)
    have hq4 := completeEval_qmul A hp' hpq rfl w
    rw [LinearEquiv.symm_apply_apply] at hq3
    have hcomb2 : completeEval A (A.vecEquivQuot.symm (p₀ * p₁)) (A.qmul p₀ w) =
        completeEval A (A.vecEquivQuot.symm (p₀ * p₁)) (A.qmul p₁ (stdBasisOne m)) := by
      rw [hq4, hq3, hw]
    have hveq2 := completeEval_injective A (odd_vec_of_mem_oddSubmonoid A hpq) hcomb2
    have hmul_w : p₀ * A.vecEquivQuot w = p₁ := by
      have := congrArg A.vecEquivQuot hveq2
      simpa only [HalfIntCompanion.vecEquivQuot_qmul, HalfIntCompanion.vecEquivQuot_e1, mul_one]
        using this
    have hprod : p₀ * (A.vecEquivQuot w * A.vecEquivQuot u) = p₀ * 1 := by
      rw [← mul_assoc, hmul_w, hmul_u, mul_one]
    have hwu : A.vecEquivQuot w * A.vecEquivQuot u = 1 :=
      mul_left_cancel₀ (oddSubmonoid_ne_zero A hp₀) hprod
    exact ⟨u, hu_cl, ⟨⟨A.vecEquivQuot u, A.vecEquivQuot w,
      mul_comm (A.vecEquivQuot w) (A.vecEquivQuot u) ▸ hwu, hwu⟩, rfl⟩⟩
  · rintro ⟨u, hu_cl, hu_unit⟩
    let r : A.QuotRing := (hu_unit.unit⁻¹ : A.QuotRingˣ)
    have hr_mul : r * A.vecEquivQuot u = 1 :=
      (congrArg (r * ·) hu_unit.unit_spec.symm).trans hu_unit.unit.inv_val
    have hr_mul' : A.vecEquivQuot u * r = 1 := mul_comm r _ ▸ hr_mul
    have hr_odd : r ∈ oddSubmonoid A := by
      rw [mem_oddSubmonoid_iff]
      have h1 : A.ev0Mod2 r * A.ev0Mod2 (A.vecEquivQuot u) = 1 := by
        rw [← map_mul, hr_mul, map_one]
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hz2 (A.ev0Mod2 r) with h0 | h1'
      · rw [h0, zero_mul] at h1; exact absurd h1 (by decide)
      · exact h1'
    let p₀ : A.QuotRing := A.vecEquivQuot e₀
    have hp₀ : p₀ ∈ oddSubmonoid A :=
      (mem_oddSubmonoid_iff A p₀).mpr ((A.odd_zero_iff_ev0Mod2_eq_one e₀).mp he₀)
    let p₁ : A.QuotRing := r * p₀
    have hp₁ : p₁ ∈ oddSubmonoid A := (oddSubmonoid A).mul_mem hr_odd hp₀
    obtain ⟨p, hp_mk⟩ := AdjoinRoot.mk_surjective (g := A.invCharPoly) p₁
    have hp_odd : Odd (p.coeff 0) := (mem_oddSubmonoid_mk_iff A p).mp (hp_mk ▸ hp₁)
    refine ⟨p, hp_odd, ?_⟩
    rw [hp_mk, automatonLocatedAt_iff]
    let e₁' := A.vecEquivQuot.symm p₁
    have hmul_inv : A.vecEquivQuot u * p₁ = p₀ := by
      change A.vecEquivQuot u * (r * p₀) = p₀
      rw [← mul_assoc, hr_mul', one_mul]
    have hgrp_eq : (completeAutomaton A e₀).group (completeAutomaton_isInvertible A e₀) =
        (completeAutomaton A e₁').group (completeAutomaton_isInvertible A e₁') := by
      have hle1 := fracExtQ_group_le A hp₀ hp₁ rfl
      have hle2 := fracExtQ_group_le A hp₁ hp₀ hmul_inv
      have hsymm : A.vecEquivQuot.symm p₀ = e₀ := A.vecEquivQuot.symm_apply_apply e₀
      rw [fracExtQ_group_eq, fracExtQ_group_eq, hsymm] at hle1 hle2
      exact le_antisymm hle1 hle2
    have hv₀_reaches_u_and_back : (completeAutomaton A e₀).resClosure v₀ =
        (completeAutomaton A e₀).resClosure u := by
      have hu_in_range : completeEval A e₀ u ∈ Set.range (M.eval hM) := by
        rw [((automatonLocatedAt_iff _ _ _ _ _).mp hloc).2]
        exact ⟨u, hu_cl, rfl⟩
      have hv₀_in_range : completeEval A e₀ v₀ ∈ Set.range (M.eval hM) := by
        rw [((automatonLocatedAt_iff _ _ _ _ _).mp hloc).2]
        exact ⟨v₀, (completeAutomaton A e₀).mem_resClosure_self v₀, rfl⟩
      obtain ⟨su, hsu⟩ := hu_in_range
      obtain ⟨sv, hsv⟩ := hv₀_in_range
      obtain ⟨ψ, _, _⟩ := (automatonAnchoredAt_iff _ _ _ _).mp (hloc.anchoredAt he₀)
      have hψ_eval : ∀ s : S, completeEval A e₀ (ψ s) = M.eval hM s := fun s ↦ by
        rw [← completeAutomaton_eval_eq]
        exact ψ.eval_eq hM (completeAutomaton_isInvertible A e₀) s
      have hψsu : ψ su = u := completeEval_injective A he₀ ((hψ_eval su).trans hsu)
      have hψsv : ψ sv = v₀ := completeEval_injective A he₀ ((hψ_eval sv).trans hsv)
      have hreach_uv : (completeAutomaton A e₀).Reachable u v₀ := by
        rw [← hψsu, ← hψsv]
        have hMreach : M.Reachable su sv := (MealyAutomaton.isStronglyConnected_iff _).mp hsc su sv
        refine M.reachable_induction
          (P := fun t ↦ (completeAutomaton A e₀).Reachable (ψ su) (ψ t))
          ((completeAutomaton A e₀).reachable_refl _) ?_ hMreach
        intro t ht a
        have hψres : ψ (M.res a t) = (completeAutomaton A e₀).res a (ψ t) := ψ.map_res a t
        rw [hψres]
        exact (completeAutomaton A e₀).reachable_trans ht
          ((completeAutomaton A e₀).reachable_step a (ψ t))
      ext w
      rw [MealyAutomaton.mem_resClosure_iff, MealyAutomaton.mem_resClosure_iff]
      exact ⟨fun h ↦ (completeAutomaton A e₀).reachable_trans hreach_uv h,
        fun h ↦ (completeAutomaton A e₀).reachable_trans
          ((MealyAutomaton.mem_resClosure_iff _ _ _).mp hu_cl) h⟩
    have hqmul_u : A.qmul r u = stdBasisOne m := by
      apply A.vecEquivQuot.injective
      rw [A.vecEquivQuot_qmul, A.vecEquivQuot_e1, hr_mul]
    have hcl_img : completeEval A e₀ '' (completeAutomaton A e₀).resClosure u =
        completeEval A e₁' '' (completeAutomaton A e₁').resClosure (stdBasisOne m) := by
      have hφ_res : ∀ a w, A.qmul r ((completeAutomaton A e₀).res a w) =
          (completeAutomaton A e₁').res a (A.qmul r w) := by
        intro a w
        have h := (phiMealyHom A hp₀ hp₁ rfl).map_res a w
        have hsymm : A.vecEquivQuot.symm p₀ = e₀ := A.vecEquivQuot.symm_apply_apply e₀
        change phiMealyHom A hp₀ hp₁ rfl ((fracExtQ A p₀).res a w) =
          (fracExtQ A p₁).res a (phiMealyHom A hp₀ hp₁ rfl w) at h
        rw [phiMealyHom_apply, phiMealyHom_apply, fracExtQ_eq, fracExtQ_eq, hsymm] at h
        exact h
      have hφinv_res : ∀ a w, A.qmul (A.vecEquivQuot u) ((completeAutomaton A e₁').res a w) =
          (completeAutomaton A e₀).res a (A.qmul (A.vecEquivQuot u) w) := by
        intro a w
        have h := (phiMealyHom A hp₁ hp₀ hmul_inv).map_res a w
        have hsymm : A.vecEquivQuot.symm p₀ = e₀ := A.vecEquivQuot.symm_apply_apply e₀
        change phiMealyHom A hp₁ hp₀ hmul_inv ((fracExtQ A p₁).res a w) =
          (fracExtQ A p₀).res a (phiMealyHom A hp₁ hp₀ hmul_inv w) at h
        rw [phiMealyHom_apply, phiMealyHom_apply, fracExtQ_eq, fracExtQ_eq, hsymm] at h
        exact h
      ext g
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨A.qmul r w, ?_, ?_⟩
        · rw [MealyAutomaton.mem_resClosure_iff] at hw ⊢
          refine (completeAutomaton A e₀).reachable_induction
            (P := fun x ↦ (completeAutomaton A e₁').Reachable (stdBasisOne m) (A.qmul r x))
            (by rw [hqmul_u]; exact (completeAutomaton A e₁').reachable_refl _) ?_ hw
          intro t ht a
          rw [hφ_res a t]
          exact (completeAutomaton A e₁').reachable_trans ht
            ((completeAutomaton A e₁').reachable_step a _)
        · have h := completeEval_qmul A hp₀ hp₁ rfl w
          rw [LinearEquiv.symm_apply_apply] at h
          exact h
      · rintro ⟨w, hw, rfl⟩
        refine ⟨A.qmul (A.vecEquivQuot u) w, ?_, ?_⟩
        · rw [MealyAutomaton.mem_resClosure_iff] at hw ⊢
          have hu_e1 : A.qmul (A.vecEquivQuot u) (stdBasisOne m) = u := by
            rw [A.qmul_e1, LinearEquiv.symm_apply_apply]
          refine (completeAutomaton A e₁').reachable_induction
            (P := fun x ↦ (completeAutomaton A e₀).Reachable u (A.qmul (A.vecEquivQuot u) x))
            (by rw [hu_e1]; exact (completeAutomaton A e₀).reachable_refl _) ?_ hw
          intro t ht a
          rw [hφinv_res a t]
          exact (completeAutomaton A e₀).reachable_trans ht
            ((completeAutomaton A e₀).reachable_step a _)
        · have h := completeEval_qmul A hp₁ hp₀ hmul_inv w
          rw [LinearEquiv.symm_apply_apply] at h
          exact h
    refine ⟨((automatonLocatedAt_iff _ _ _ _ _).mp hloc).1.trans hgrp_eq, ?_⟩
    rw [((automatonLocatedAt_iff _ _ _ _ _).mp hloc).2, hv₀_reaches_u_and_back, hcl_img]

/-- **Divisibility Characterization** (`main.tex:804-807`): if an automaton `M` is located at
`e₁ ∈ p⁻¹ · G` (`p ∈ oddSubmonoid A`), then for any `q ∈ oddSubmonoid A`,
`G(M) ≤ G(q⁻¹ · G)` if and only if `p ∣ q` in `ℤ[x] / (χ*)`, and whenever `r * p = q`, `M` is
anchored at `r · e₁ ∈ q⁻¹ · G`. -/
theorem embeds_in_fracExt_iff_dvd {S : Type*} (M : MealyAutomaton S) (hM : M.IsInvertible)
    (A : HalfIntCompanion m) (p q : oddSubmonoid A)
    (hloc : AutomatonLocatedAt M hM A (A.vecEquivQuot.symm p.1) (stdBasisOne m)) :
    (M.group hM ≤ (fracExtQ A q.1).group (fracExtQ_isInvertible A q.1) ↔ p.1 ∣ q.1) ∧
    (∀ r : A.QuotRing, r * p.1 = q.1 →
      AutomatonAnchoredAt M A (A.vecEquivQuot.symm q.1) (A.vecEquivQuot.symm r)) := by
  have hgrp : M.group hM = (fracExtQ A p.1).group (fracExtQ_isInvertible A p.1) := by
    rw [fracExtQ_group_eq]
    exact ((automatonLocatedAt_iff _ _ _ _ _).mp hloc).1
  constructor
  · constructor
    · intro hle
      rw [hgrp, fracExtQ_group_eq, fracExtQ_group_eq] at hle
      have hmem : completeEval A (A.vecEquivQuot.symm p.1) (stdBasisOne m) ∈
          Set.range (completeEval A (A.vecEquivQuot.symm q.1)) := by
        rw [← completeAutomaton_group_eq_range A (odd_vec_of_mem_oddSubmonoid A q.2)]
        exact hle (completeEval_mem_group A (A.vecEquivQuot.symm p.1) (stdBasisOne m))
      obtain ⟨w, hw⟩ := hmem
      have hpq : p.1 * q.1 ∈ oddSubmonoid A := (oddSubmonoid A).mul_mem p.2 q.2
      have h1 := completeEval_qmul A p.2 hpq (mul_comm q.1 p.1) (stdBasisOne m)
      have h2 := completeEval_qmul A q.2 hpq rfl w
      have hcomb : completeEval A (A.vecEquivQuot.symm (p.1 * q.1)) (A.qmul p.1 w) =
          completeEval A (A.vecEquivQuot.symm (p.1 * q.1)) (A.qmul q.1 (stdBasisOne m)) := by
        rw [h2, h1, hw]
      have hveq := completeEval_injective A (odd_vec_of_mem_oddSubmonoid A hpq) hcomb
      have hqeq : p.1 * A.vecEquivQuot w = q.1 := by
        have := congrArg A.vecEquivQuot hveq
        simpa only [HalfIntCompanion.vecEquivQuot_qmul, HalfIntCompanion.vecEquivQuot_e1, mul_one]
          using this
      exact ⟨A.vecEquivQuot w, hqeq.symm⟩
    · rintro ⟨r, hr⟩
      rw [hgrp]
      exact fracExtQ_group_le A p.2 q.2 (by rw [mul_comm, ← hr])
  · intro r hrp
    obtain ⟨φ, s, hs⟩ :=
      (automatonAnchoredAt_iff _ _ _ _).mp (hloc.anchoredAt (odd_vec_of_mem_oddSubmonoid A p.2))
    rw [automatonAnchoredAt_iff]
    let ψ : MealyHom M (completeAutomaton A (A.vecEquivQuot.symm q.1)) :=
      { toFun := fun t ↦ A.qmul r (φ t)
        map_res := fun a t ↦ by
          have h1 := (phiMealyHom A p.2 q.2 hrp).map_res a (φ t)
          change phiMealyHom A p.2 q.2 hrp ((fracExtQ A p.1).res a (φ t)) =
            (fracExtQ A q.1).res a (phiMealyHom A p.2 q.2 hrp (φ t)) at h1
          rw [phiMealyHom_apply, phiMealyHom_apply, fracExtQ_eq, fracExtQ_eq] at h1
          have hφres : φ (M.res a t) =
              (completeAutomaton A (A.vecEquivQuot.symm p.1)).res a (φ t) :=
            φ.map_res a t
          rw [← h1, ← hφres]
        map_out := fun a t ↦ by
          have h1 := (phiMealyHom A p.2 q.2 hrp).map_out a (φ t)
          change (fracExtQ A p.1).out a (φ t) =
            (fracExtQ A q.1).out a (phiMealyHom A p.2 q.2 hrp (φ t)) at h1
          rw [phiMealyHom_apply, fracExtQ_eq, fracExtQ_eq] at h1
          have hφout : M.out a t = (completeAutomaton A (A.vecEquivQuot.symm p.1)).out a (φ t) :=
            φ.map_out a t
          rw [← h1, ← hφout] }
    refine ⟨ψ, s, ?_⟩
    change A.qmul r (φ s) = A.vecEquivQuot.symm r
    rw [hs, A.qmul_e1]

/-- **Single-Odd-Cycle Sufficient Condition** (explaining why Section 3.1 succeeds for `A_2^3`,
`main.tex:838-846`): if an odd state `v₀ ∈ C(A, e₀)` returns to itself after one odd residual step
(`a : Fin 2`) followed by `k` even states (`A.invMatrix ^ (k + 1) * v₀ = v₀ - e₀` for `a = 0`, or
`v₀ + e₀` for `a = 1`), then the residuation closure `A_{v₀}` IS anchored at `e₁` in
`(1 - x^{k+1})⁻¹ · G` (resp. `(x^{k+1} - 1)⁻¹ · G`). -/
theorem anchoredAt_e1_of_single_odd_cycle (A : HalfIntCompanion m) {e₀ v₀ : Fin m → ℤ}
    (he₀ : Odd (e₀ 0)) (hv₀ : Odd (v₀ 0)) (a : Fin 2) (k : ℕ)
    (hcycle : (A.invMatrix ^ (k + 1)).mulVec v₀ = if a = 0 then v₀ - e₀ else v₀ + e₀) :
    let qPoly : ℤ[X] := if a = 0 then 1 - X ^ (k + 1) else X ^ (k + 1) - 1
    Odd (qPoly.coeff 0) ∧
      AutomatonAnchoredAt (resClosureAutomaton A e₀ v₀) A
        (A.vecEquivQuot.symm (AdjoinRoot.mk A.invCharPoly qPoly)) (stdBasisOne m) := by
  intro qPoly
  have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hqPoly_odd : Odd (qPoly.coeff 0) := by
    unfold qPoly
    split_ifs
    · rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl, Polynomial.coeff_X_pow,
        ite_eq_right hk_ne.symm, sub_zero]
      exact ⟨0, by ring⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hk_ne.symm,
        Polynomial.coeff_one, ite_eq_left rfl, zero_sub]
      exact ⟨-1, by ring⟩
  refine ⟨hqPoly_odd, ?_⟩
  let q' : A.QuotRing := AdjoinRoot.mk A.invCharPoly qPoly
  have hq'_mem : q' ∈ oddSubmonoid A := (mem_oddSubmonoid_mk_iff A qPoly).mpr hqPoly_odd
  let p₀ : A.QuotRing := A.vecEquivQuot e₀
  have hp₀ : p₀ ∈ oddSubmonoid A :=
    (mem_oddSubmonoid_iff A p₀).mpr ((A.odd_zero_iff_ev0Mod2_eq_one e₀).mp he₀)
  have hpow_vec : ∀ n : ℕ, A.vecEquivQuot ((A.invMatrix ^ n).mulVec v₀) =
      A.quotX ^ n * A.vecEquivQuot v₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, A.vecEquivQuot_invMatrix_mulVec, ih, pow_succ',
        mul_assoc]
  have hmul : A.vecEquivQuot v₀ * q' = p₀ := by
    have hq_eq := congrArg A.vecEquivQuot hcycle
    rw [hpow_vec (k + 1)] at hq_eq
    unfold q' qPoly
    split_ifs at hq_eq ⊢
    · rw [map_sub] at hq_eq
      rw [map_sub, map_one, map_pow]
      change A.vecEquivQuot v₀ * (1 - A.quotX ^ (k + 1)) = p₀
      linear_combination -hq_eq
    · rw [map_add] at hq_eq
      rw [map_sub, map_pow, map_one]
      change A.vecEquivQuot v₀ * (A.quotX ^ (k + 1) - 1) = p₀
      linear_combination hq_eq
  have hv₀_odd_mem : A.vecEquivQuot v₀ ∈ oddSubmonoid A :=
    (mem_oddSubmonoid_iff A _).mpr ((A.odd_zero_iff_ev0Mod2_eq_one v₀).mp hv₀)
  have hcl_subset : ∀ w ∈ (completeAutomaton A e₀).resClosure v₀,
      ∃ u : Fin m → ℤ, A.qmul (A.vecEquivQuot v₀) u = w := by
    intro w hw
    rw [MealyAutomaton.mem_resClosure_iff] at hw
    refine (completeAutomaton A e₀).reachable_induction
      (P := fun x ↦ ∃ u : Fin m → ℤ, A.qmul (A.vecEquivQuot v₀) u = x)
      ⟨stdBasisOne m, by rw [A.qmul_e1, LinearEquiv.symm_apply_apply]⟩ ?_ hw
    rintro t ⟨u, rfl⟩ b
    refine ⟨(completeAutomaton A (A.vecEquivQuot.symm q')).res b u, ?_⟩
    have hhom := (phiMealyHom A hq'_mem hp₀ hmul).map_res b u
    have hsymm : A.vecEquivQuot.symm p₀ = e₀ := A.vecEquivQuot.symm_apply_apply e₀
    change phiMealyHom A hq'_mem hp₀ hmul ((fracExtQ A q').res b u) =
      (fracExtQ A p₀).res b (phiMealyHom A hq'_mem hp₀ hmul u) at hhom
    rw [phiMealyHom_apply, phiMealyHom_apply, fracExtQ_eq, fracExtQ_eq, hsymm] at hhom
    exact hhom
  classical
  let f : ((completeAutomaton A e₀).resClosure v₀) → (Fin m → ℤ) :=
    fun s ↦ (hcl_subset s.1 s.2).choose
  have hf : ∀ s : (completeAutomaton A e₀).resClosure v₀,
      A.qmul (A.vecEquivQuot v₀) (f s) = s.1 := fun s ↦ (hcl_subset s.1 s.2).choose_spec
  have hvinj : Function.Injective (A.qmul (A.vecEquivQuot v₀)) := fun x y h ↦
    phiHom_injective A (oddSubmonoid_ne_zero A hv₀_odd_mem) (by simpa [phiHom_apply] using h)
  let hφ : MealyHom (resClosureAutomaton A e₀ v₀) (completeAutomaton A (A.vecEquivQuot.symm q')) :=
    { toFun := f
      map_res := fun b s ↦ by
        apply hvinj
        have hhom := (phiMealyHom A hq'_mem hp₀ hmul).map_res b (f s)
        have hsymm : A.vecEquivQuot.symm p₀ = e₀ := A.vecEquivQuot.symm_apply_apply e₀
        change phiMealyHom A hq'_mem hp₀ hmul ((fracExtQ A q').res b (f s)) =
          (fracExtQ A p₀).res b (phiMealyHom A hq'_mem hp₀ hmul (f s)) at hhom
        rw [phiMealyHom_apply, phiMealyHom_apply, fracExtQ_eq, fracExtQ_eq, hsymm, hf s] at hhom
        have hres_val : ((resClosureAutomaton A e₀ v₀).res b s).1 =
            (completeAutomaton A e₀).res b s.1 := by
          apply completeEval_injective A he₀
          rw [← resClosureAutomaton_eval A e₀ v₀ ((resClosureAutomaton A e₀ v₀).res b s),
            ← MealyAutomaton.eval_res, resClosureAutomaton_eval, completeEval_res]
        rw [hf ((resClosureAutomaton A e₀ v₀).res b s), hres_val, ← hhom]
      map_out := fun b s ↦ by
        have hhom := (phiMealyHom A hq'_mem hp₀ hmul).map_out b (f s)
        have hsymm : A.vecEquivQuot.symm p₀ = e₀ := A.vecEquivQuot.symm_apply_apply e₀
        change (fracExtQ A q').out b (f s) =
          (fracExtQ A p₀).out b (phiMealyHom A hq'_mem hp₀ hmul (f s)) at hhom
        rw [phiMealyHom_apply, fracExtQ_eq, fracExtQ_eq, hsymm, hf s] at hhom
        rw [hhom]
        rw [(resClosureAutomaton A e₀ v₀).out_eq_flipIf (resClosureAutomaton_isInvertible A e₀ v₀)
            s b,
          (completeAutomaton A e₀).out_eq_flipIf (completeAutomaton_isInvertible A e₀) s.1 b]
        have hodd : (resClosureAutomaton A e₀ v₀).stateIsOdd s =
            (completeAutomaton A e₀).stateIsOdd s.1 := by
          rw [← MealyAutomaton.eval_isOdd (resClosureAutomaton A e₀ v₀)
              (resClosureAutomaton_isInvertible A e₀ v₀) s,
            resClosureAutomaton_eval, ← completeAutomaton_eval_eq, MealyAutomaton.eval_isOdd]
        rw [hodd] }
  rw [automatonAnchoredAt_iff]
  refine ⟨hφ, ⟨v₀, (completeAutomaton A e₀).mem_resClosure_self v₀⟩, ?_⟩
  apply hvinj
  change A.qmul (A.vecEquivQuot v₀) (f ⟨v₀, _⟩) = A.qmul (A.vecEquivQuot v₀) (stdBasisOne m)
  rw [hf, A.qmul_e1, LinearEquiv.symm_apply_apply]

end Papers.arxiv_1903_06997
