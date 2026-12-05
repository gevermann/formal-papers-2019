module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sumsets in the Complex Roots of Unity

This module formalizes the complex-analytic case of additive decompositions of the set of
$d$-th roots of unity $Z_d = \{z \in \mathbb{C} \mid z^d = 1\}$. Two translates of the complex
unit circle intersect in at most two points, and no three equally spaced collinear points lie on
the unit circle. Consequently, any sumset $A + B$ of two nontrivial subsets of $\mathbb{C}$
contained in the unit circle satisfies $|A| = |B| = 2$ and $|A + B| = 4$. Combined with the
explicit fourth-roots witness
$\{(1 + i)/2, -(1 + i)/2\} + \{(1 - i)/2, -(1 - i)/2\} = Z_4$, this yields the complete
characterization for $d \ge 1$: a non-trivial sumset decomposition $A + B = Z_d$ exists over
$\mathbb{C}$ if and only if $d = 4$.

## Main declarations

All declarations below reside inside `namespace Papers.arxiv_1905_09134`:

- `Complex.exists_two_eq_of_norm_eq_one_and_norm_add_eq_one`: any nonzero complex number is a
  difference of two points on the unit circle in at most two ways.
- `Complex.ncard_norm_eq_one_and_norm_add_eq_one_le_two`: cardinality bound
  `Set.ncard {v : ℂ | ‖v‖ = 1 ∧ ‖v + w‖ = 1} ≤ 2` for `w ≠ 0`.
- `Complex.not_three_collinear_on_unitCircle`: no three equally spaced collinear points
  `x`, `x + δ`, `x + 2 * δ` with `δ ≠ 0` lie on the complex unit circle.
- `Complex.ncard_sumset_eq_four_of_subset_unitCircle`: any sumset `A + B` of nontrivial subsets
  `A, B ⊆ ℂ` contained in the unit circle has `Set.ncard (A + B) = 4`.
- `Complex.sumset_eq_rootsOfUnity_four`: explicit identity
  `{(1 + I) / 2, -(1 + I) / 2} + {(1 - I) / 2, -(1 - I) / 2} = {z : ℂ | z ^ 4 = 1}`.
- `Complex.exists_sumset_eq_rootsOfUnity_four`: existence of a non-trivial sumset decomposition
  of the fourth roots of unity over `ℂ`.
- `Complex.exists_sumset_eq_rootsOfUnity_iff`: for `1 ≤ d`, a non-trivial sumset decomposition
  `A + B = {z : ℂ | z ^ d = 1}` over `ℂ` exists if and only if `d = 4`.
- `Complex.not_sumset_eq_rootsOfUnity_of_four_lt`: for `4 < d`, no nontrivial sets `A, B : Set ℂ`
  satisfy `A + B = {z : ℂ | z ^ d = 1}`.
- `Complex.not_finset_sumset_eq_rootsOfUnity_of_four_lt`: `Finset ℂ` formulation of the `4 < d`
  non-existence theorem.

## Source correspondence

Corresponds to Brandon Hanson and Giorgis Petridis,
*Refined Estimates Concerning Sumsets Contained in the Roots of Unity* (arXiv:1905.09134v3),
`main.tex` lines 150–159:
- Theorem 1.1 (lines 150–157): `Complex.not_sumset_eq_rootsOfUnity_of_four_lt` and
  `Complex.not_finset_sumset_eq_rootsOfUnity_of_four_lt`, via the circle-intersection bound
  `Complex.exists_two_eq_of_norm_eq_one_and_norm_add_eq_one` and
  `Complex.ncard_norm_eq_one_and_norm_add_eq_one_le_two`.
- Remark (lines 158–159): `Complex.sumset_eq_rootsOfUnity_four`,
  `Complex.exists_sumset_eq_rootsOfUnity_four`, and the full characterization for `1 ≤ d` in
  `Complex.exists_sumset_eq_rootsOfUnity_iff` (excluding `d ∈ {1, 2, 3}` via
  `Complex.not_three_collinear_on_unitCircle`).
-/

public section

namespace Papers.arxiv_1905_09134

namespace Complex

open _root_.Complex
open scoped Pointwise

private lemma unitCircle_quadratic {v w : ℂ} (hv : ‖v‖ = 1) (hvw : ‖v + w‖ = 1) :
    starRingEnd ℂ w * v ^ 2 + w * starRingEnd ℂ w * v + w = 0 := by
  have hv1 : v * starRingEnd ℂ v = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hv]
    norm_num
  have hvw1 : (v + w) * starRingEnd ℂ (v + w) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hvw]
    norm_num
  rw [map_add] at hvw1
  linear_combination v * hvw1 - (v + w) * hv1

/-- Any nonzero complex number `w` admits at most two points `v` on the unit circle such that
`v + w` also lies on the unit circle. -/
theorem exists_two_eq_of_norm_eq_one_and_norm_add_eq_one {w : ℂ} (hw : w ≠ 0) :
    ∃ v₁ v₂ : ℂ, ∀ v : ℂ, ‖v‖ = 1 → ‖v + w‖ = 1 → v = v₁ ∨ v = v₂ := by
  by_cases h : ∃ v₁ : ℂ, ‖v₁‖ = 1 ∧ ‖v₁ + w‖ = 1
  · obtain ⟨v₁, hv₁, hv₁w⟩ := h
    refine ⟨v₁, -(v₁ + w), fun v hv hvw ↦ ?_⟩
    have hq₁ := unitCircle_quadratic hv₁ hv₁w
    have hq := unitCircle_quadratic hv hvw
    have hprod : starRingEnd ℂ w * (v - v₁) * (v + v₁ + w) = 0 := by
      linear_combination hq - hq₁
    have hw' : starRingEnd ℂ w ≠ 0 := by simpa using hw
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | hsub
      · exact absurd h0 hw'
      · exact Or.inl (sub_eq_zero.mp hsub)
    · exact Or.inr (eq_neg_of_add_eq_zero_left (by linear_combination h2))
  · exact ⟨0, 0, fun v hv hvw ↦ absurd ⟨v, hv, hvw⟩ h⟩

/-- For any nonzero complex number `w`, the intersection of the unit circle with its translate by
`-w` has cardinality at most `2`. -/
theorem ncard_norm_eq_one_and_norm_add_eq_one_le_two {w : ℂ} (hw : w ≠ 0) :
    Set.ncard {v : ℂ | ‖v‖ = 1 ∧ ‖v + w‖ = 1} ≤ 2 := by
  obtain ⟨v₁, v₂, hv⟩ := exists_two_eq_of_norm_eq_one_and_norm_add_eq_one hw
  have hsub : {v : ℂ | ‖v‖ = 1 ∧ ‖v + w‖ = 1} ⊆ ({v₁, v₂} : Set ℂ) := by
    intro v ⟨h1, h2⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv v h1 h2
  calc
    Set.ncard {v : ℂ | ‖v‖ = 1 ∧ ‖v + w‖ = 1} ≤ Set.ncard ({v₁, v₂} : Set ℂ) :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({v₂} : Set ℂ).ncard + 1 := Set.ncard_insert_le v₁ {v₂}
    _ = 2 := by simp

/-- No three equally spaced collinear points `x`, `x + δ`, `x + 2 * δ` with `δ ≠ 0` can all lie
on the complex unit circle. -/
theorem not_three_collinear_on_unitCircle {x δ : ℂ} (hδ : δ ≠ 0) :
    ¬ (‖x‖ = 1 ∧ ‖x + δ‖ = 1 ∧ ‖x + 2 * δ‖ = 1) := by
  rintro ⟨h0, h1, h2⟩
  have hn0 : normSq x = 1 := by rw [normSq_eq_norm_sq, h0]; norm_num
  have hn1 : normSq (x + δ) = 1 := by rw [normSq_eq_norm_sq, h1]; norm_num
  have hn2 : normSq (x + 2 * δ) = 1 := by rw [normSq_eq_norm_sq, h2]; norm_num
  have hpar : normSq x + normSq (x + 2 * δ) = 2 * normSq (x + δ) + 2 * normSq δ := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, re_ofNat, im_ofNat]
    ring
  have hns : normSq δ = 0 := by linarith
  exact hδ (normSq_eq_zero.mp hns)

private lemma exists_pair_eq_of_sumset_unitCircle {A B : Set ℂ}
    (hA : A.Nontrivial) (hB : B.Nontrivial) (hAB : ∀ z ∈ A + B, ‖z‖ = 1) :
    ∃ b₁ b₂ : ℂ, b₁ ≠ b₂ ∧ B = {b₁, b₂} := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hneA⟩ := hA
  obtain ⟨b₁, hb₁, b₂, hb₂, hneB⟩ := hB
  have hw : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr hneA.symm
  obtain ⟨v₁, v₂, hv⟩ := exists_two_eq_of_norm_eq_one_and_norm_add_eq_one hw
  have hmem : ∀ b ∈ B, b = v₁ - a₁ ∨ b = v₂ - a₁ := by
    intro b hb
    have h1 : ‖a₁ + b‖ = 1 := hAB _ (Set.add_mem_add ha₁ hb)
    have h2 : ‖a₁ + b + (a₂ - a₁)‖ = 1 := by
      have heq : a₁ + b + (a₂ - a₁) = a₂ + b := by ring
      rw [heq]
      exact hAB _ (Set.add_mem_add ha₂ hb)
    rcases hv (a₁ + b) h1 h2 with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  refine ⟨b₁, b₂, hneB, ?_⟩
  ext b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hb
    rcases hmem b₁ hb₁ with h₁ | h₁ <;> rcases hmem b₂ hb₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hneB
    · rcases hmem b hb with h | h
      · exact Or.inl (h.trans h₁.symm)
      · exact Or.inr (h.trans h₂.symm)
    · rcases hmem b hb with h | h
      · exact Or.inr (h.trans h₂.symm)
      · exact Or.inl (h.trans h₁.symm)
    · exact absurd (h₁.trans h₂.symm) hneB
  · rintro (rfl | rfl)
    · exact hb₁
    · exact hb₂

/-- Any sumset `A + B` of two nontrivial subsets of `ℂ` contained in the unit circle has
cardinality exactly `4`. -/
theorem ncard_sumset_eq_four_of_subset_unitCircle {A B : Set ℂ}
    (hA : A.Nontrivial) (hB : B.Nontrivial) (hAB : ∀ z ∈ A + B, ‖z‖ = 1) :
    (A + B).ncard = 4 := by
  obtain ⟨b₁, b₂, hneB, rfl⟩ := exists_pair_eq_of_sumset_unitCircle hA hB hAB
  obtain ⟨a₁, a₂, hneA, rfl⟩ :=
    exists_pair_eq_of_sumset_unitCircle hB hA (by rwa [add_comm])
  have hsum : ({a₁, a₂} : Set ℂ) + {b₁, b₂} = {a₁ + b₁, a₁ + b₂, a₂ + b₁, a₂ + b₂} := by
    ext z
    simp only [Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨a₁, Or.inl rfl, b₁, Or.inl rfl, rfl⟩
      · exact ⟨a₁, Or.inl rfl, b₂, Or.inr rfl, rfl⟩
      · exact ⟨a₂, Or.inr rfl, b₁, Or.inl rfl, rfl⟩
      · exact ⟨a₂, Or.inr rfl, b₂, Or.inr rfl, rfl⟩
  have hn11 : ‖a₁ + b₁‖ = 1 := hAB _ (by rw [hsum]; simp)
  have hn12 : ‖a₁ + b₂‖ = 1 := hAB _ (by rw [hsum]; simp)
  have hn21 : ‖a₂ + b₁‖ = 1 := hAB _ (by rw [hsum]; simp)
  have hn22 : ‖a₂ + b₂‖ = 1 := hAB _ (by rw [hsum]; simp)
  have h12 : a₁ + b₁ ≠ a₁ + b₂ := fun h ↦ hneB (add_left_cancel h)
  have h13 : a₁ + b₁ ≠ a₂ + b₁ := fun h ↦ hneA (add_right_cancel h)
  have h24 : a₁ + b₂ ≠ a₂ + b₂ := fun h ↦ hneA (add_right_cancel h)
  have h34 : a₂ + b₁ ≠ a₂ + b₂ := fun h ↦ hneB (add_left_cancel h)
  have h14 : a₁ + b₁ ≠ a₂ + b₂ := by
    intro heq
    refine not_three_collinear_on_unitCircle (x := a₁ + b₂) (δ := a₂ - a₁)
      (sub_ne_zero.mpr hneA.symm) ⟨hn12, ?_, ?_⟩
    · have : a₁ + b₂ + (a₂ - a₁) = a₂ + b₂ := by ring
      rwa [this]
    · have : a₁ + b₂ + 2 * (a₂ - a₁) = a₂ + b₁ := by linear_combination -heq
      rwa [this]
  have h23 : a₁ + b₂ ≠ a₂ + b₁ := by
    intro heq
    refine not_three_collinear_on_unitCircle (x := a₁ + b₁) (δ := a₂ - a₁)
      (sub_ne_zero.mpr hneA.symm) ⟨hn11, ?_, ?_⟩
    · have : a₁ + b₁ + (a₂ - a₁) = a₂ + b₁ := by ring
      rwa [this]
    · have : a₁ + b₁ + 2 * (a₂ - a₁) = a₂ + b₂ := by linear_combination -heq
      rwa [this]
  rw [hsum]
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14])]
  rw [Set.ncard_insert_of_notMem (by simp [h23, h24])]
  rw [Set.ncard_insert_of_notMem (by simp [h34])]
  rw [Set.ncard_singleton]

private lemma ncard_rootsOfUnity_eq {d : ℕ} (hd : 1 ≤ d) :
    Set.ncard {z : ℂ | z ^ d = 1} = d := by
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩
  let ζ : ℂ := exp (2 * Real.pi * I / d)
  have hζ : IsPrimitiveRoot ζ d := isPrimitiveRoot_exp d hd0
  have hrange : Set.range (fun k : Fin d ↦ ζ ^ (k : ℕ)) = {z : ℂ | z ^ d = 1} := by
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro hz
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact ⟨⟨i, hi⟩, rfl⟩
  have hinj : Function.Injective (fun k : Fin d ↦ ζ ^ (k : ℕ)) := fun i j hij ↦
    Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Explicit sumset decomposition of the complex fourth roots of unity:
`{(1 + I) / 2, -(1 + I) / 2} + {(1 - I) / 2, -(1 - I) / 2} = {z : ℂ | z ^ 4 = 1}`. -/
theorem sumset_eq_rootsOfUnity_four :
    ({(1 + I) / 2, -(1 + I) / 2} : Set ℂ) + {(1 - I) / 2, -(1 - I) / 2} =
      {z : ℂ | z ^ 4 = 1} := by
  ext z
  simp only [Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;>
      ring_nf <;> simp
  · intro hz
    have hfac : (z - 1) * (z + 1) * (z - I) * (z + I) = 0 := by
      calc
        (z - 1) * (z + 1) * (z - I) * (z + I) = (z ^ 2 - 1) * (z ^ 2 - I ^ 2) := by ring
        _ = z ^ 4 - 1 := by rw [I_sq]; ring
        _ = 0 := sub_eq_zero.mpr hz
    simp only [mul_eq_zero] at hfac
    rcases hfac with ((h1 | h2) | h3) | h4
    · refine ⟨(1 + I) / 2, Or.inl rfl, (1 - I) / 2, Or.inl rfl, ?_⟩
      linear_combination -h1
    · refine ⟨-(1 + I) / 2, Or.inr rfl, -(1 - I) / 2, Or.inr rfl, ?_⟩
      linear_combination -h2
    · refine ⟨(1 + I) / 2, Or.inl rfl, -(1 - I) / 2, Or.inr rfl, ?_⟩
      linear_combination -h3
    · refine ⟨-(1 + I) / 2, Or.inr rfl, (1 - I) / 2, Or.inl rfl, ?_⟩
      linear_combination -h4

/-- The fourth roots of unity in `ℂ` admit a non-trivial sumset decomposition, witnessed by
`A = {(1 + I) / 2, -(1 + I) / 2}` and `B = {(1 - I) / 2, -(1 - I) / 2}`. -/
theorem exists_sumset_eq_rootsOfUnity_four :
    ∃ A B : Set ℂ, A.Nontrivial ∧ B.Nontrivial ∧ A + B = {z : ℂ | z ^ 4 = 1} := by
  refine ⟨{(1 + I) / 2, -(1 + I) / 2}, {(1 - I) / 2, -(1 - I) / 2}, ?_, ?_,
    sumset_eq_rootsOfUnity_four⟩
  · refine ⟨(1 + I) / 2, Set.mem_insert _ _, -(1 + I) / 2,
      Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  · refine ⟨(1 - I) / 2, Set.mem_insert _ _, -(1 - I) / 2,
      Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre

/-- For every natural number `d ≥ 1`, the set `{z : ℂ | z ^ d = 1}` of complex `d`-th roots of
unity admits a decomposition `A + B = {z : ℂ | z ^ d = 1}` with nontrivial subsets `A, B ⊆ ℂ` if
and only if `d = 4`. -/
theorem exists_sumset_eq_rootsOfUnity_iff {d : ℕ} (hd : 1 ≤ d) :
    (∃ A B : Set ℂ, A.Nontrivial ∧ B.Nontrivial ∧ A + B = {z : ℂ | z ^ d = 1}) ↔ d = 4 := by
  constructor
  · rintro ⟨A, B, hA, hB, hAB⟩
    have hunit : ∀ z ∈ A + B, ‖z‖ = 1 := by
      intro z hz
      rw [hAB] at hz
      exact norm_eq_one_of_pow_eq_one hz (by omega)
    have h4 : (A + B).ncard = 4 := ncard_sumset_eq_four_of_subset_unitCircle hA hB hunit
    rw [hAB, ncard_rootsOfUnity_eq hd] at h4
    exact h4
  · rintro rfl
    exact exists_sumset_eq_rootsOfUnity_four

/-- For every natural number `d > 4`, there do not exist nontrivial subsets `A, B ⊆ ℂ` whose sumset
`A + B` equals the set `{z : ℂ | z ^ d = 1}` of complex `d`-th roots of unity. -/
theorem not_sumset_eq_rootsOfUnity_of_four_lt {d : ℕ} (hd : 4 < d) :
    ¬ ∃ A B : Set ℂ, A.Nontrivial ∧ B.Nontrivial ∧ A + B = {z : ℂ | z ^ d = 1} := by
  intro h
  have hd4 : d = 4 := (exists_sumset_eq_rootsOfUnity_iff (by omega)).mp h
  omega

/-- For every natural number `d > 4`, there do not exist finite sets `A, B : Finset ℂ` of
cardinality at least `2` whose pointwise sumset `A + B` equals the set `{z : ℂ | z ^ d = 1}` of
complex `d`-th roots of unity. -/
theorem not_finset_sumset_eq_rootsOfUnity_of_four_lt [DecidableEq ℂ] {d : ℕ} (hd : 4 < d) :
    ¬ ∃ A B : Finset ℂ, 2 ≤ A.card ∧ 2 ≤ B.card ∧
      ((A + B : Finset ℂ) : Set ℂ) = {z : ℂ | z ^ d = 1} := by
  rintro ⟨A, B, hA, hB, hAB⟩
  refine not_sumset_eq_rootsOfUnity_of_four_lt hd ⟨(A : Set ℂ), (B : Set ℂ), ?_, ?_, ?_⟩
  · exact Finset.one_lt_card.mp (by omega)
  · exact Finset.one_lt_card.mp (by omega)
  · rwa [← Finset.coe_add]

end Complex

end Papers.arxiv_1905_09134
