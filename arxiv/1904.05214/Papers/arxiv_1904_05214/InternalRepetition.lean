module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Gadgil, "Homogeneous length
   functions on Groups: Intertwined computer & human proofs", arXiv:1904.05214 (v1),
   https://arxiv.org/abs/1904.05214. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Papers.arxiv_1904_05214.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Group

/-!
# Homogeneous Length Functions and the Internal Repetition Trick

Formalization of Section 2 of Siddhartha Gadgil, *"Homogeneous length functions on Groups:
Intertwined computer & human proofs"* (`arXiv:1904.05214v1`).

## Main declarations

- `Papers.arxiv_1904_05214.rainbow_le`, `Papers.arxiv_1904_05214.rainbow_le_of_isConj`:
  Tao's abstraction of the internal repetition trick.
- `Papers.arxiv_1904_05214.fritzF`, `Papers.arxiv_1904_05214.fritz_le`:
  Fritz's commutator walk function and one-step averaging inequality.
- `Papers.arxiv_1904_05214.fritzF_le_binomial_avg`,
  `Papers.arxiv_1904_05214.sum_choose_sub_half_sq_eq`,
  `Papers.arxiv_1904_05214.sum_choose_abs_sub_le`,
  `Papers.arxiv_1904_05214.fritzF_zero_le_sqrt`:
  iterated random walk bound, binomial variance/Cauchy–Schwarz estimate, and $O(\sqrt{n})$ bound.
- `Papers.arxiv_1904_05214.commutator_eq_zero`, `Papers.arxiv_1904_05214.commAB_eq_zero`,
  `Papers.arxiv_1904_05214.not_isGroupNorm_of_isConjInvariant_of_isHomogeneous`,
  `Papers.arxiv_1904_05214.not_existsHomogConjInvLength`:
  vanishing of commutators and nonexistence of homogeneous, conjugacy-invariant length functions
  on `FreeGroup (Fin 2)`.

## Source correspondence

- `main.tex:171-173` (Conjecture 2.1): `commAB_eq_zero`.
- `main.tex:196-201` (Lemma 2.2): `rainbow_le`, `rainbow_le_of_isConj`.
- `main.tex:205-207` (Lemma 2.3): `fritzF`, `fritz_le`.
- `main.tex:210-215` (Theorem 2.4 and random-walk proof): `fritzF_le_binomial_avg`,
  `fritzF_le`, `sum_choose_abs_sub_le`, `fritzF_zero_le_sqrt`, `commutator_eq_zero`,
  `commAB_eq_zero`, `not_isGroupNorm_of_isConjInvariant_of_isHomogeneous`,
  `not_existsHomogConjInvLength`.
-/

public section

namespace Papers.arxiv_1904_05214

open scoped commutatorElement

section RainbowLemma

private theorem rainbow_prod_le {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) {u x' d : G} (hux : u * x' = d) (n : ℕ) :
    ℓ (u ^ n * x' ^ n) ≤ (n : ℝ) * ℓ d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep :
        u ^ (n + 1) * x' ^ (n + 1) = (u ^ n * x' ^ n) * ((x' ^ n)⁻¹ * d * x' ^ n) := by
      calc
        u ^ (n + 1) * x' ^ (n + 1) = u ^ n * (u * x') * x' ^ n := by
          rw [pow_succ, pow_succ']; group
        _ = u ^ n * d * x' ^ n := by rw [hux]
        _ = (u ^ n * x' ^ n) * ((x' ^ n)⁻¹ * d * x' ^ n) := by group
    calc
      ℓ (u ^ (n + 1) * x' ^ (n + 1))
        = ℓ ((u ^ n * x' ^ n) * ((x' ^ n)⁻¹ * d * x' ^ n)) := by rw [hstep]
      _ ≤ ℓ (u ^ n * x' ^ n) + ℓ ((x' ^ n)⁻¹ * d * x' ^ n) := map_mul_le_add ℓ _ _
      _ = ℓ (u ^ n * x' ^ n) + ℓ d := by rw [hconj.map_inv_mul_mul]
      _ ≤ (n : ℝ) * ℓ d + ℓ d := add_le_add ih le_rfl
      _ = ((n + 1 : ℕ) : ℝ) * ℓ d := by push_cast; ring

/-- Internal repetition bound: if `x` is conjugate to both `w * y` and `z * w⁻¹` under a
homogeneous, conjugacy-invariant pseudo-length `ℓ`, then `ℓ x ≤ (ℓ y + ℓ z) / 2`. -/
theorem rainbow_le {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ)
    {x y z w s t : G} (hs : x = s * (w * y) * s⁻¹) (ht : x = t * (z * w⁻¹) * t⁻¹) :
    ℓ x ≤ (ℓ y + ℓ z) / 2 := by
  let x' : G := s⁻¹ * x * s
  let a : G := s⁻¹ * t
  let u : G := (z * y) * x'⁻¹
  have hx' : x' = w * y := by dsimp [x']; rw [hs]; group
  have hax' : a⁻¹ * x' * a = z * w⁻¹ := by
    calc
      a⁻¹ * x' * a = t⁻¹ * x * t := by dsimp [a, x']; group
      _ = z * w⁻¹ := by rw [ht]; group
  have hu : a⁻¹ * x' * a = u := by
    calc
      a⁻¹ * x' * a = (a⁻¹ * x' * a) * x' * x'⁻¹ := by group
      _ = ((z * w⁻¹) * (w * y)) * x'⁻¹ := by rw [hax', hx']
      _ = u := by dsimp [u]; group
  have hconj_pow : ∀ n : ℕ, a⁻¹ * x' ^ n * a = u ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a⁻¹ * x' ^ (n + 1) * a = (a⁻¹ * x' ^ n * a) * (a⁻¹ * x' * a) := by
          rw [pow_succ]; group
        _ = u ^ n * u := by rw [ih, hu]
        _ = u ^ (n + 1) := (pow_succ u n).symm
  have hux : u * x' = z * y := by dsimp [u]; group
  have hℓx' : ℓ x' = ℓ x := hconj.map_inv_mul_mul x s
  have hzy : ℓ (z * y) ≤ ℓ y + ℓ z := by simpa [add_comm] using map_mul_le_add ℓ z y
  have hbound : ∀ n : ℕ, 2 * (n : ℝ) * ℓ x ≤ 2 * ℓ a + (n : ℝ) * (ℓ y + ℓ z) := by
    intro n
    have hpow : x' ^ (2 * n) = (a * (u ^ n * x' ^ n)) * ((x' ^ n)⁻¹ * a⁻¹ * x' ^ n) := by
      calc
        x' ^ (2 * n) = x' ^ n * x' ^ n := by rw [two_mul, pow_add]
        _ = (a * ((a⁻¹ * x' ^ n * a) * x' ^ n)) * ((x' ^ n)⁻¹ * a⁻¹ * x' ^ n) := by group
        _ = (a * (u ^ n * x' ^ n)) * ((x' ^ n)⁻¹ * a⁻¹ * x' ^ n) := by rw [hconj_pow n]
    have hmul_le : ℓ (u ^ n * x' ^ n) ≤ (n : ℝ) * (ℓ y + ℓ z) :=
      (rainbow_prod_le hconj hux n).trans (mul_le_mul_of_nonneg_left hzy (Nat.cast_nonneg n))
    calc
      2 * (n : ℝ) * ℓ x = ((2 * n : ℕ) : ℝ) * ℓ x' := by rw [hℓx']; push_cast; ring
      _ = ℓ (x' ^ (2 * n)) := (hhom.map_pow x' (2 * n)).symm
      _ = ℓ ((a * (u ^ n * x' ^ n)) * ((x' ^ n)⁻¹ * a⁻¹ * x' ^ n)) := by rw [hpow]
      _ ≤ ℓ (a * (u ^ n * x' ^ n)) + ℓ ((x' ^ n)⁻¹ * a⁻¹ * x' ^ n) := map_mul_le_add ℓ _ _
      _ = ℓ (a * (u ^ n * x' ^ n)) + ℓ a⁻¹ := by rw [hconj.map_inv_mul_mul]
      _ ≤ (ℓ a + ℓ (u ^ n * x' ^ n)) + ℓ a := by
        rw [map_inv_eq_map]; exact add_le_add (map_mul_le_add ℓ _ _) le_rfl
      _ = 2 * ℓ a + ℓ (u ^ n * x' ^ n) := by ring
      _ ≤ 2 * ℓ a + (n : ℝ) * (ℓ y + ℓ z) := add_le_add le_rfl hmul_le
  by_contra hnot
  have hgt : (ℓ y + ℓ z) / 2 < ℓ x := lt_of_not_ge hnot
  have hδ : 0 < 2 * ℓ x - (ℓ y + ℓ z) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ℓ a / (2 * ℓ x - (ℓ y + ℓ z)))
  have hn1 : 2 * ℓ a < (n : ℝ) * (2 * ℓ x - (ℓ y + ℓ z)) := (div_lt_iff₀ hδ).mp hn
  have hn2 := hbound n
  linarith

/-- Conjugacy-relation formulation of the internal repetition bound: if `x` is conjugate to both
`w * y` and `z * w⁻¹` under a homogeneous, conjugacy-invariant pseudo-length `ℓ`, then
`ℓ x ≤ (ℓ y + ℓ z) / 2`. -/
theorem rainbow_le_of_isConj {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ)
    {x y z w : G} (hxy : IsConj (w * y) x) (hxz : IsConj (z * w⁻¹) x) :
    ℓ x ≤ (ℓ y + ℓ z) / 2 := by
  obtain ⟨s, hs⟩ := isConj_iff.mp hxy
  obtain ⟨t, ht⟩ := isConj_iff.mp hxz
  exact rainbow_le hconj hhom hs.symm ht.symm

end RainbowLemma

section FritzLemma

/-- Two-parameter length function `fritzF ℓ x y m k = ℓ (x ^ m * ⁅x, y⁆ ^ k)` measuring
powers of `x` and the commutator `⁅x, y⁆`. -/
def fritzF {G : Type*} [Group G] (ℓ : GroupSeminorm G) (x y : G) (m k : ℤ) : ℝ :=
  ℓ (x ^ m * ⁅x, y⁆ ^ k)

/-- Definitional unfolding of `fritzF`. -/
theorem fritzF_def {G : Type*} [Group G] (ℓ : GroupSeminorm G) (x y : G) :
    fritzF ℓ x y = fun m k ↦ ℓ (x ^ m * ⁅x, y⁆ ^ k) := by
  rfl

/-- Evaluation lemma for `fritzF`. -/
@[simp]
theorem fritzF_apply {G : Type*} [Group G] (ℓ : GroupSeminorm G) (x y : G) (m k : ℤ) :
    fritzF ℓ x y m k = ℓ (x ^ m * ⁅x, y⁆ ^ k) := by
  rfl

/-- `fritzF` takes nonnegative values. -/
theorem fritzF_nonneg {G : Type*} [Group G] (ℓ : GroupSeminorm G) (x y : G) (m k : ℤ) :
    0 ≤ fritzF ℓ x y m k := by
  rw [fritzF_apply]
  exact apply_nonneg ℓ _

/-- For `m = 0` and nonnegative `n : ℕ`, homogeneity evaluates `fritzF ℓ x y 0 n` to
`n * ℓ ⁅x, y⁆`. -/
theorem fritzF_zero_nat {G : Type*} [Group G] {ℓ : GroupSeminorm G} (hhom : IsHomogeneous ℓ)
    (x y : G) (n : ℕ) : fritzF ℓ x y 0 n = (n : ℝ) * ℓ ⁅x, y⁆ := by
  rw [fritzF_apply, zpow_zero, one_mul, zpow_natCast, hhom.map_pow]

/-- One-step averaging inequality for `fritzF`: under a homogeneous, conjugacy-invariant
pseudo-length `ℓ`, `fritzF ℓ x y m k` is at most the average of `fritzF ℓ x y (m - 1) k` and
`fritzF ℓ x y (m + 1) (k - 1)`. -/
theorem fritz_le {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ) (x y : G) (m k : ℤ) :
    fritzF ℓ x y m k ≤ (fritzF ℓ x y (m - 1) k + fritzF ℓ x y (m + 1) (k - 1)) / 2 := by
  let c : G := ⁅x, y⁆
  let y' : G := x ^ (m - 1) * c ^ k
  let z' : G := y⁻¹ * c ^ (k - 1) * x ^ (m + 1) * y
  let t : G := c ^ (-(k - 1)) * y
  have hs : x ^ m * c ^ k = 1 * (x * y') * 1⁻¹ := by
    have hxm : x ^ m = x * x ^ (m - 1) := by
      rw [← zpow_one_add, show 1 + (m - 1) = m by ring]
    simp only [y', one_mul, inv_one, mul_one, ← mul_assoc, ← hxm]
  have ht : x ^ m * c ^ k = t * (z' * x⁻¹) * t⁻¹ := by
    have hxm1 : x ^ (m + 1) = x ^ m * x := zpow_add_one x m
    have hck : c * c ^ (k - 1) = c ^ k := by
      rw [← zpow_one_add, show 1 + (k - 1) = k by ring]
    symm
    calc
      t * (z' * x⁻¹) * t⁻¹
        = (c ^ (-(k - 1)) * y) * (y⁻¹ * c ^ (k - 1) * x ^ (m + 1) * y * x⁻¹) *
            (y⁻¹ * (c ^ (-(k - 1)))⁻¹) := by dsimp [t, z']; group
      _ = (c ^ (-(k - 1)) * c ^ (k - 1)) * x ^ (m + 1) * y * x⁻¹ * y⁻¹ * c ^ (k - 1) := by
          rw [← zpow_neg, neg_neg]; simp only [mul_assoc, mul_inv_cancel_left]
      _ = x ^ m * (x * y * x⁻¹ * y⁻¹) * c ^ (k - 1) := by
          rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul, hxm1]; simp only [mul_assoc]
      _ = x ^ m * (c * c ^ (k - 1)) := by simp only [c, commutatorElement_def, mul_assoc]
      _ = x ^ m * c ^ k := by rw [hck]
  have hrain := rainbow_le hconj hhom hs ht
  have hz' : ℓ z' = ℓ (x ^ (m + 1) * c ^ (k - 1)) := by
    rw [show z' = y⁻¹ * (c ^ (k - 1) * x ^ (m + 1)) * y by simp only [z', mul_assoc],
      hconj.map_inv_mul_mul, hconj.map_mul_comm]
  simpa only [fritzF_apply, y', hz', c] using hrain

end FritzLemma

section RandomWalkAndMoments

/-- Iterated `t`-step random walk bound: `fritzF ℓ x y m k` is at most the `2⁻ᵗ`-weighted
binomial average after `t` steps from `(m, k)`. -/
theorem fritzF_le_binomial_avg {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ)
    (x y : G) (m k : ℤ) (t : ℕ) :
    fritzF ℓ x y m k ≤
      (2 : ℝ)⁻¹ ^ t * ∑ j ∈ Finset.range (t + 1),
        (Nat.choose t j : ℝ) * fritzF ℓ x y (m + 2 * (j : ℤ) - t) (k - j) := by
  induction t generalizing m k with
  | zero => simp
  | succ t ih =>
    let g : ℕ → ℝ := fun j ↦
      fritzF ℓ x y (m + 2 * (j : ℤ) - ((t + 1 : ℕ) : ℤ)) (k - (j : ℤ))
    have hstep1 : fritzF ℓ x y (m - 1) k ≤
        (2 : ℝ)⁻¹ ^ t * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g j := by
      convert ih (m - 1) k using 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g]; congr 2; omega
    have hstep2 : fritzF ℓ x y (m + 1) (k - 1) ≤
        (2 : ℝ)⁻¹ ^ t * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g (j + 1) := by
      convert ih (m + 1) (k - 1) using 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g]; congr 2 <;> omega
    have hpascal :
        ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g j +
            ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g (j + 1) =
          ∑ j ∈ Finset.range (t + 2), (Nat.choose (t + 1) j : ℝ) * g j := by
      have hsplit1 :
          ∑ j ∈ Finset.range (t + 2), (Nat.choose (t + 1) j : ℝ) * g j =
            (Nat.choose (t + 1) 0 : ℝ) * g 0 +
              ∑ j ∈ Finset.range (t + 1), (Nat.choose (t + 1) (j + 1) : ℝ) * g (j + 1) := by
        rw [Finset.sum_range_succ', add_comm]
      have hsplit2 :
          ∑ j ∈ Finset.range (t + 2), (Nat.choose t j : ℝ) * g j =
            (Nat.choose t 0 : ℝ) * g 0 +
              ∑ j ∈ Finset.range (t + 1), (Nat.choose t (j + 1) : ℝ) * g (j + 1) := by
        rw [Finset.sum_range_succ', add_comm]
      have hdrop :
          ∑ j ∈ Finset.range (t + 2), (Nat.choose t j : ℝ) * g j =
            ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g j := by
        rw [Finset.sum_range_succ, Nat.choose_succ_self]; simp
      have hsum_add :
          ∑ j ∈ Finset.range (t + 1), (Nat.choose (t + 1) (j + 1) : ℝ) * g (j + 1) =
            ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g (j + 1) +
              ∑ j ∈ Finset.range (t + 1), (Nat.choose t (j + 1) : ℝ) * g (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
      rw [hsplit1, hsum_add, Nat.choose_zero_right, ← hdrop, hsplit2, Nat.choose_zero_right]
      ring
    calc
      fritzF ℓ x y m k
        ≤ (fritzF ℓ x y (m - 1) k + fritzF ℓ x y (m + 1) (k - 1)) / 2 :=
          fritz_le hconj hhom x y m k
      _ ≤ ((2 : ℝ)⁻¹ ^ t * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g j +
            (2 : ℝ)⁻¹ ^ t * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * g (j + 1)) /
          2 := by linarith
      _ = (2 : ℝ)⁻¹ ^ (t + 1) *
            ∑ j ∈ Finset.range (t + 2), (Nat.choose (t + 1) j : ℝ) * g j := by
        rw [← hpascal, pow_succ']; ring

/-- For any conjugacy-invariant pseudo-length `ℓ`, `ℓ ⁅x, y⁆ ≤ 2 * ℓ y`. -/
theorem commutator_le_two_mul {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (x y : G) :
    ℓ ⁅x, y⁆ ≤ 2 * ℓ y := by
  calc
    ℓ ⁅x, y⁆ = ℓ ((x * y * x⁻¹) * y⁻¹) := by simp only [commutatorElement_def, mul_assoc]
    _ ≤ ℓ (x * y * x⁻¹) + ℓ y⁻¹ := map_mul_le_add ℓ _ _
    _ = ℓ y + ℓ y := by rw [hconj.map_conj, map_inv_eq_map]
    _ = 2 * ℓ y := by ring

/-- Linear upper bound on `fritzF`: `fritzF ℓ x y m k ≤ |m| * ℓ x + 2 * |k| * ℓ y`. -/
theorem fritzF_le {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ) (x y : G) (m k : ℤ) :
    fritzF ℓ x y m k ≤ |(m : ℝ)| * ℓ x + 2 * |(k : ℝ)| * ℓ y := by
  have h1 : ℓ (x ^ m) = |(m : ℝ)| * ℓ x := hhom.map_zpow x m
  have h2 : ℓ (⁅x, y⁆ ^ k) ≤ 2 * |(k : ℝ)| * ℓ y := by
    calc
      ℓ (⁅x, y⁆ ^ k) = |(k : ℝ)| * ℓ ⁅x, y⁆ := hhom.map_zpow ⁅x, y⁆ k
      _ ≤ |(k : ℝ)| * (2 * ℓ y) :=
        mul_le_mul_of_nonneg_left (commutator_le_two_mul hconj x y) (abs_nonneg _)
      _ = 2 * |(k : ℝ)| * ℓ y := by ring
  calc
    fritzF ℓ x y m k = ℓ (x ^ m * ⁅x, y⁆ ^ k) := fritzF_apply ℓ x y m k
    _ ≤ ℓ (x ^ m) + ℓ (⁅x, y⁆ ^ k) := map_mul_le_add ℓ _ _
    _ ≤ |(m : ℝ)| * ℓ x + 2 * |(k : ℝ)| * ℓ y := add_le_add h1.le h2

/-- Normalized linear upper bound on `fritzF` on `FreeGroup (Fin 2)` generators. -/
theorem fritzF_le_of_isNormalized {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ)
    (hnorm : IsNormalized ℓ) (m k : ℤ) :
    fritzF ℓ genA genB m k ≤ |(m : ℝ)| + 2 * |(k : ℝ)| := by
  have hlin := fritzF_le hconj hhom genA genB m k
  have hA : |(m : ℝ)| * ℓ genA ≤ |(m : ℝ)| * 1 :=
    mul_le_mul_of_nonneg_left hnorm.apply_genA_le (abs_nonneg _)
  have hB : 2 * |(k : ℝ)| * ℓ genB ≤ 2 * |(k : ℝ)| * 1 :=
    mul_le_mul_of_nonneg_left hnorm.apply_genB_le (by positivity)
  linarith

private theorem sum_choose_real_eq (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) = (2 : ℝ) ^ t := by
  exact_mod_cast Nat.sum_range_choose t

private theorem two_mul_sum_choose_mul_eq (t : ℕ) :
    2 * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ) = (t : ℝ) * (2 : ℝ) ^ t := by
  have hreal : ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ) =
      (t : ℝ) * (2 : ℝ) ^ (t - 1) := by
    have h1 : ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ) =
        ((∑ j ∈ Finset.range (t + 1), j * Nat.choose t j : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [h1, Nat.sum_range_mul_choose t]; push_cast; rfl
  rw [hreal]
  cases t with
  | zero => simp
  | succ m => simp only [Nat.add_one_sub_one]; rw [pow_succ']; ring

private theorem four_mul_sum_choose_mul_sq_eq (t : ℕ) :
    4 * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ) ^ 2 =
      (t : ℝ) * ((t : ℝ) + 1) * (2 : ℝ) ^ t := by
  cases t with
  | zero => simp
  | succ m =>
    have hsplit :
        ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) * (j : ℝ) ^ 2 =
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_range_succ' _ (m + 1)]; simp
    have hterm : ∀ j : ℕ,
        (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2 =
          ((m : ℝ) + 1) * ((Nat.choose m j : ℝ) * (j : ℝ) + (Nat.choose m j : ℝ)) := by
      intro j
      have hc : ((m + 1 : ℝ) * (Nat.choose m j : ℝ)) =
          (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m j
      calc
        (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2
          = ((Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1)) * ((j : ℝ) + 1) := by ring
        _ = ((m : ℝ) + 1) * (Nat.choose m j : ℝ) * ((j : ℝ) + 1) := by rw [← hc]
        _ = ((m : ℝ) + 1) * ((Nat.choose m j : ℝ) * (j : ℝ) + (Nat.choose m j : ℝ)) := by ring
    have hsum :
        ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2 =
          ((m : ℝ) + 1) *
            (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (j : ℝ) +
              ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    calc
      4 * ∑ j ∈ Finset.range (m + 1 + 1), (Nat.choose (m + 1) j : ℝ) * (j : ℝ) ^ 2
        = 4 * (((m : ℝ) + 1) *
            (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (j : ℝ) +
              ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ))) := by rw [hsplit, hsum]
      _ = 2 * ((m : ℝ) + 1) *
            (2 * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (j : ℝ)) +
            4 * ((m : ℝ) + 1) * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) := by ring
      _ = 2 * ((m : ℝ) + 1) * ((m : ℝ) * (2 : ℝ) ^ m) +
            4 * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
          rw [two_mul_sum_choose_mul_eq m, sum_choose_real_eq m]
      _ = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (m + 1) := by
          push_cast; rw [pow_succ]; ring

/-- Binomial variance identity:
`∑ j ∈ range (t + 1), choose t j * (j - t / 2) ^ 2 = t * 2 ^ t / 4`. -/
theorem sum_choose_sub_half_sq_eq (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * ((j : ℝ) - (t : ℝ) / 2) ^ 2 =
      (t : ℝ) * (2 : ℝ) ^ t / 4 := by
  have hexp :
      ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * ((j : ℝ) - (t : ℝ) / 2) ^ 2 =
        ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ) ^ 2 -
          (t : ℝ) * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ) +
          ((t : ℝ) ^ 2 / 4) * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) := by
    have hpoint : ∀ j : ℕ,
        (Nat.choose t j : ℝ) * ((j : ℝ) - (t : ℝ) / 2) ^ 2 =
          (Nat.choose t j : ℝ) * (j : ℝ) ^ 2 -
            (t : ℝ) * ((Nat.choose t j : ℝ) * (j : ℝ)) +
            ((t : ℝ) ^ 2 / 4) * (Nat.choose t j : ℝ) := fun j ↦ by ring
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  calc
    ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * ((j : ℝ) - (t : ℝ) / 2) ^ 2
      = (4 * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ) ^ 2 -
          2 * (t : ℝ) * (2 * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ) * (j : ℝ)) +
          (t : ℝ) ^ 2 * ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℝ)) / 4 := by
        rw [hexp]; ring
    _ = ((t : ℝ) * ((t : ℝ) + 1) * (2 : ℝ) ^ t -
          2 * (t : ℝ) * ((t : ℝ) * (2 : ℝ) ^ t) + (t : ℝ) ^ 2 * (2 : ℝ) ^ t) / 4 := by
        rw [four_mul_sum_choose_mul_sq_eq t, two_mul_sum_choose_mul_eq t, sum_choose_real_eq t]
    _ = (t : ℝ) * (2 : ℝ) ^ t / 4 := by ring

/-- Cauchy–Schwarz / Chebyshev estimate for the centered binomial first absolute moment:
`∑ j ∈ range (2 * n + 1), choose (2 * n) j * |j - n| ≤ 2 ^ (2 * n) * √(n / 2)`. -/
theorem sum_choose_abs_sub_le (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * |(j : ℝ) - n| ≤
      (2 : ℝ) ^ (2 * n) * Real.sqrt ((n : ℝ) / 2) := by
  let s : Finset ℕ := Finset.range (2 * n + 1)
  let f : ℕ → ℝ := fun j ↦ Real.sqrt (Nat.choose (2 * n) j : ℝ)
  let g : ℕ → ℝ := fun j ↦ Real.sqrt (Nat.choose (2 * n) j : ℝ) * |(j : ℝ) - n|
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hfg : ∑ j ∈ s, f j * g j = ∑ j ∈ s, (Nat.choose (2 * n) j : ℝ) * |(j : ℝ) - n| := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      f j * g j = (Real.sqrt (Nat.choose (2 * n) j : ℝ) *
          Real.sqrt (Nat.choose (2 * n) j : ℝ)) * |(j : ℝ) - n| := by simp only [f, g, mul_assoc]
      _ = (Nat.choose (2 * n) j : ℝ) * |(j : ℝ) - n| := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hf2 : ∑ j ∈ s, f j ^ 2 = (2 : ℝ) ^ (2 * n) := by
    rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Nat.cast_nonneg (Nat.choose (2 * n) j))]
    exact sum_choose_real_eq (2 * n)
  have hg2 : ∑ j ∈ s, g j ^ 2 = (2 : ℝ) ^ (2 * n) * ((n : ℝ) / 2) := by
    have hsq :
        ∑ j ∈ s, g j ^ 2 =
          ∑ j ∈ s, (Nat.choose (2 * n) j : ℝ) * ((j : ℝ) - ((2 * n : ℕ) : ℝ) / 2) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : (Real.sqrt (Nat.choose (2 * n) j : ℝ)) ^ 2 = (Nat.choose (2 * n) j : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      calc
        g j ^ 2 = (Real.sqrt (Nat.choose (2 * n) j : ℝ)) ^ 2 * |(j : ℝ) - n| ^ 2 := by
          simp only [g, mul_pow]
        _ = (Nat.choose (2 * n) j : ℝ) * ((j : ℝ) - n) ^ 2 := by rw [hc, sq_abs]
        _ = (Nat.choose (2 * n) j : ℝ) * ((j : ℝ) - ((2 * n : ℕ) : ℝ) / 2) ^ 2 := by
          push_cast; ring
    rw [hsq, sum_choose_sub_half_sq_eq (2 * n)]; push_cast; ring
  rw [hfg, hf2, hg2] at hcs
  have hrhs :
      (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (2 * n) * ((n : ℝ) / 2)) =
        ((2 : ℝ) ^ (2 * n) * Real.sqrt ((n : ℝ) / 2)) ^ 2 := by
    have hsq : Real.sqrt ((n : ℝ) / 2) ^ 2 = (n : ℝ) / 2 := Real.sq_sqrt (by positivity)
    calc
      (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (2 * n) * ((n : ℝ) / 2))
        = ((2 : ℝ) ^ (2 * n)) ^ 2 * Real.sqrt ((n : ℝ) / 2) ^ 2 := by rw [hsq]; ring
      _ = ((2 : ℝ) ^ (2 * n) * Real.sqrt ((n : ℝ) / 2)) ^ 2 := by ring
  rw [hrhs] at hcs
  exact le_of_sq_le_sq hcs (by positivity)

end RandomWalkAndMoments

section MainTheorem

/-- Sublinear $O(\sqrt{n})$ upper bound on `fritzF ℓ x y 0 n` from the `2n`-step random walk
and binomial first-moment bound. -/
theorem fritzF_zero_le_sqrt {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ) (x y : G) (n : ℕ) :
    fritzF ℓ x y 0 n ≤ (2 * Real.sqrt 2 * max (ℓ x) (ℓ y)) * Real.sqrt n := by
  let M : ℝ := max (ℓ x) (ℓ y)
  have hwalk := fritzF_le_binomial_avg hconj hhom x y 0 n (2 * n)
  have hterm : ∀ j ∈ Finset.range (2 * n + 1),
      (Nat.choose (2 * n) j : ℝ) * fritzF ℓ x y (0 + 2 * (j : ℤ) - ↑(2 * n)) ((n : ℤ) - j) ≤
        (Nat.choose (2 * n) j : ℝ) * (4 * M * |(j : ℝ) - n|) := by
    intro j _
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    let m' : ℤ := 0 + 2 * (j : ℤ) - ↑(2 * n)
    let k' : ℤ := (n : ℤ) - j
    have hlin := fritzF_le hconj hhom x y m' k'
    have hfst : |(m' : ℝ)| = 2 * |(j : ℝ) - n| := by
      dsimp [m']; push_cast
      rw [show (0 : ℝ) + 2 * (j : ℝ) - 2 * (n : ℝ) = 2 * ((j : ℝ) - n) by ring, abs_mul]; simp
    have hsnd : |(k' : ℝ)| = |(j : ℝ) - n| := by
      dsimp [k']; push_cast; exact abs_sub_comm _ _
    have hcomb : |(m' : ℝ)| * ℓ x + 2 * |(k' : ℝ)| * ℓ y ≤ 4 * M * |(j : ℝ) - n| := by
      rw [hfst, hsnd]
      have h1 : 2 * |(j : ℝ) - n| * ℓ x ≤ 2 * |(j : ℝ) - n| * M :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have h2 : 2 * |(j : ℝ) - n| * ℓ y ≤ 2 * |(j : ℝ) - n| * M :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      linarith
    exact hlin.trans hcomb
  have hsum :
      ∑ j ∈ Finset.range (2 * n + 1),
          (Nat.choose (2 * n) j : ℝ) *
            fritzF ℓ x y (0 + 2 * (j : ℤ) - ↑(2 * n)) ((n : ℤ) - j) ≤
        (4 * M) * ((2 : ℝ) ^ (2 * n) * Real.sqrt ((n : ℝ) / 2)) := by
    calc
      ∑ j ∈ Finset.range (2 * n + 1),
          (Nat.choose (2 * n) j : ℝ) *
            fritzF ℓ x y (0 + 2 * (j : ℤ) - ↑(2 * n)) ((n : ℤ) - j)
        ≤ ∑ j ∈ Finset.range (2 * n + 1),
            (Nat.choose (2 * n) j : ℝ) * (4 * M * |(j : ℝ) - n|) := Finset.sum_le_sum hterm
      _ = (4 * M) * ∑ j ∈ Finset.range (2 * n + 1),
            (Nat.choose (2 * n) j : ℝ) * |(j : ℝ) - n| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ (4 * M) * ((2 : ℝ) ^ (2 * n) * Real.sqrt ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (sum_choose_abs_sub_le n)
            (mul_nonneg (by norm_num) (le_trans (apply_nonneg ℓ x) (le_max_left _ _)))
  have hcancel : (2 : ℝ)⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) = 1 := by
    rw [← mul_pow]; norm_num
  have hsqrt : 4 * Real.sqrt ((n : ℝ) / 2) = 2 * Real.sqrt 2 * Real.sqrt n := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      4 * (Real.sqrt n / Real.sqrt 2)
        = (2 * (Real.sqrt 2 * Real.sqrt 2)) * (Real.sqrt n / Real.sqrt 2) := by rw [hsq]; ring
      _ = 2 * Real.sqrt 2 * Real.sqrt n := by field_simp [h2]
  calc
    fritzF ℓ x y 0 n
      ≤ (2 : ℝ)⁻¹ ^ (2 * n) * ((4 * M) * ((2 : ℝ) ^ (2 * n) * Real.sqrt ((n : ℝ) / 2))) :=
        hwalk.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = ((2 : ℝ)⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n)) * (4 * M * Real.sqrt ((n : ℝ) / 2)) := by ring
    _ = M * (4 * Real.sqrt ((n : ℝ) / 2)) := by rw [hcancel, one_mul]; ring
    _ = (2 * Real.sqrt 2 * M) * Real.sqrt n := by rw [hsqrt]; ring

/-- Normalized $O(\sqrt{n})$ bound for `fritzF ℓ genA genB 0 n` on `FreeGroup (Fin 2)`. -/
theorem fritzF_zero_le_sqrt_of_isNormalized {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ)
    (hnorm : IsNormalized ℓ) (n : ℕ) :
    fritzF ℓ genA genB 0 n ≤ 2 * Real.sqrt 2 * Real.sqrt n := by
  have hle := fritzF_zero_le_sqrt hconj hhom genA genB n
  have hmax : max (ℓ genA) (ℓ genB) ≤ 1 := max_le hnorm.apply_genA_le hnorm.apply_genB_le
  have hmul :
      (2 * Real.sqrt 2 * max (ℓ genA) (ℓ genB)) * Real.sqrt n ≤
        (2 * Real.sqrt 2 * 1) * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity))
      (Real.sqrt_nonneg _)
  linarith [hle, hmul]

/-- Every homogeneous, conjugacy-invariant pseudo-length on any group vanishes on all
commutators `⁅x, y⁆`. -/
theorem commutator_eq_zero {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ) (x y : G) :
    ℓ ⁅x, y⁆ = 0 := by
  by_contra hne
  have hpos : 0 < ℓ ⁅x, y⁆ := lt_of_le_of_ne (apply_nonneg ℓ _) (Ne.symm hne)
  let C : ℝ := 2 * Real.sqrt 2 * max (ℓ x) (ℓ y)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (C / ℓ ⁅x, y⁆))
  have hm_pos : (0 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hCm : C < (m : ℝ) * ℓ ⁅x, y⁆ :=
    (div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  have hsqrt_le := fritzF_zero_le_sqrt hconj hhom x y (m ^ 2)
  rw [fritzF_zero_nat hhom x y (m ^ 2)] at hsqrt_le
  have hsqrt_m : Real.sqrt ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) := by
    push_cast; exact Real.sqrt_sq hm_pos.le
  have hcast : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) := by push_cast; ring
  rw [hsqrt_m, hcast] at hsqrt_le
  have hle_C : (m : ℝ) * ℓ ⁅x, y⁆ ≤ C := by nlinarith [hm_pos]
  linarith

/-- Any homogeneous, conjugacy-invariant pseudo-length on `FreeGroup (Fin 2)` vanishes on the
commutator `commAB`. -/
theorem commAB_eq_zero (ℓ : GroupSeminorm (FreeGroup (Fin 2)))
    (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ) : ℓ commAB = 0 := by
  rw [commAB_def]; exact commutator_eq_zero hconj hhom genA genB

/-- The commutator `commAB = ⁅genA, genB⁆` in `FreeGroup (Fin 2)` is nontrivial. -/
theorem commAB_ne_one : commAB ≠ 1 := by
  intro h; have hw := congrArg FreeGroup.toWord h; simp at hw

/-- Any group admitting a homogeneous, conjugacy-invariant length function is abelian. -/
theorem mul_comm_of_isConjInvariant_of_isHomogeneous {G : Type*} [Group G] (ℓ : GroupNorm G)
    (hconj : ℓ.toGroupSeminorm.IsConjInvariant) (hhom : IsHomogeneous ℓ.toGroupSeminorm)
    (x y : G) : x * y = y * x := by
  have hzero : ℓ ⁅x, y⁆ = 0 := commutator_eq_zero hconj hhom x y
  exact commutatorElement_eq_one_iff_mul_comm.mp ((map_eq_zero_iff_eq_one ℓ).mp hzero)

/-- No length function on `FreeGroup (Fin 2)` can be both conjugacy invariant and
homogeneous. -/
theorem not_isGroupNorm_of_isConjInvariant_of_isHomogeneous
    (ℓ : GroupNorm (FreeGroup (Fin 2))) :
    ¬ (ℓ.toGroupSeminorm.IsConjInvariant ∧ IsHomogeneous ℓ.toGroupSeminorm) := by
  rintro ⟨hconj, hhom⟩
  have hzero : ℓ commAB = 0 := commAB_eq_zero ℓ.toGroupSeminorm hconj hhom
  exact commAB_ne_one ((map_eq_zero_iff_eq_one ℓ).mp hzero)

/-- Negative answer to the main question: there exists no homogeneous, conjugacy-invariant
length function on `FreeGroup (Fin 2)`. -/
theorem not_existsHomogConjInvLength : ¬ ExistsHomogConjInvLength := by
  rw [existsHomogConjInvLength_iff]
  rintro ⟨ℓ, hconj, hhom⟩
  exact not_isGroupNorm_of_isConjInvariant_of_isHomogeneous ℓ ⟨hconj, hhom⟩

end MainTheorem

end Papers.arxiv_1904_05214
