module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Constructive proof of
   Herschfeld's Convergence Theorem", arXiv:1907.02700 (submitted 2019-07-05, revised
   2020-05-22), https://arxiv.org/abs/1907.02700. Original paper copyright (c) 2019 Ran Gutin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ContinuedComposition

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Transfinite Radicals and Sufficiency for Constructive Herschfeld Convergence

Sections 5 and 6 of Ran Gutin, *Constructive proof of Herschfeld's Convergence Theorem*
(`arXiv:1907.02700`, revised `2020-05-22`):

1. **Ordinal index carrier and Iverson combinators**: `OmegaIdx = WithTop ℕ+`, cutoffs
   `kapCutoff` and `kapCutoffOmega`, splicing `kapSplice`, masking
   `kapMaskAfter`, and dyadic-root embedding `ordinaryToKap`.
2. **Transfinite radical operator `kap`**: approximants `kapApprox`, convergence
   predicate `KapConverges`, limit `kap`, cutoff/mask stabilization, and agreement with
   `Real.nestedSqrt` on `ordinaryToKap`.
3. **Algebraic and order laws**: concave cutoff difference `kap_kapCutoff_sub_le`,
   monotonicity, homogeneity, coordinate lower bounds, golden-ratio evaluations, splice recursion
   `kap_kapSplice_eq`, and shift rule `kap_kapCutoff_eq_kapCutoffOmega`.
4. **Sufficiency of tail suprema and truncation bounds**: convergence from tail suprema
   (`kapConverges_of_tail_isLUB`, `kapConverges_of_nat_tail_isLUB`,
   `kapConverges_of_bddAbove`), lower bounds (`le_kap_of_isLUB`, `le_kap_of_isLUB_range_pnat`,
   `kap_kapCutoff_le_kap`), and golden-ratio upper/error bounds
   (`kap_le_kap_kapCutoff_mul_goldenRatio`, `kap_sub_kapCutoff_le`).

## Main declarations

* `OmegaIdx`, `kapCutoff`, `kapCutoff_def`, `kapCutoff_of_lt`,
  `kapCutoff_self`, `kapCutoff_of_gt`, `kapCutoff_top`, `kapCutoff_nonneg`,
  `kapCutoffOmega`, `kapCutoffOmega_def`, `kapCutoffOmega_of_lt`,
  `kapCutoffOmega_coe_of_le`, `kapCutoffOmega_top`, `kapCutoffOmega_nonneg`
* `kapSplice`, `kapSplice_def`, `kapSplice_top`, `kapSplice_coe_of_lt`,
  `kapSplice_coe_of_le`, `kapSplice_one`, `kapSplice_nonneg`, `kapMaskAfter`,
  `kapMaskAfter_def`, `kapMaskAfter_top`, `kapMaskAfter_coe_of_le`,
  `kapMaskAfter_coe_of_gt`, `kapMaskAfter_eq_kapCutoffOmega`, `ordinaryToKap`,
  `ordinaryToKap_def`, `ordinaryToKap_top`, `ordinaryToKap_coe`,
  `ordinaryToKap_nonneg`
* `kapApprox`, `kapApprox_def`, `kapApprox_zero`, `kapApprox_one`,
  `kapApprox_two`, `kapApprox_nonneg`, `KapConverges`, `kapConverges_iff`,
  `kap`, `kap_def`, `KapConverges.tendsto`, `tendsto_kapApprox_iff`,
  `kap_nonneg`, `kapApprox_kapCutoffOmega_eq_of_le`, `kapConverges_kapCutoffOmega`,
  `kap_kapCutoffOmega_eq`, `kapApprox_kapCutoff_eq_of_le`, `kapConverges_kapCutoff`,
  `kap_kapCutoff_eq`, `kapConverges_kapMaskAfter`, `kap_kapMaskAfter_eq_kapApprox`,
  `kapApprox_ordinaryToKap`, `kapConverges_ordinaryToKap_iff`,
  `tendsto_nestedSqrt_iff_kap`
* `kap_kapCutoff_sub_le`, `kap_kapCutoff_mono`, `kap_kapCutoff_strictMono`,
  `kapApprox_mono`, `kap_mono`, `kapApprox_const_mul`, `kap_const_mul`,
  `le_kapApprox_top`, `le_kapApprox_coe`, `le_kap`, `kapApprox_const_one`,
  `kapConverges_const_one`, `kap_const_one`, `kapConverges_const`, `kap_const`,
  `kapConverges_const_two`, `kap_const_two`, `kapApprox_kapSplice_add`,
  `kap_kapSplice_eq`, `lemma_six_five_unrepaired_counterexample`,
  `kap_kapCutoff_eq_kapCutoffOmega`
* `kapTailSet`, `kapTailSet_def`, `mem_kapTailSet_iff`,
  `apply_mem_kapTailSet`, `isLUB_kapTailSet_const`, `kapConverges_of_tail_isLUB`,
  `kapConverges_of_nat_tail_isLUB`, `kapConverges_of_bddAbove`, `le_kap_of_isLUB`,
  `le_kap_of_isLUB_range_pnat`, `kap_kapCutoff_le_kap`, `kap_le_kap_kapCutoff_mul_goldenRatio`,
  `kap_sub_kapCutoff_le`, `lemma_eight_unrepaired_counterexample`

## Source correspondence

Read against `constructive-herschfeld.tex` (`arXiv:1907.02700`, revised `2020-05-22`):

* Section 5 (lines 270–310): `OmegaIdx`, `kapCutoff`,
  `kapCutoff_def`, `kapCutoff_of_lt`, `kapCutoff_self`, `kapCutoff_of_gt`,
  `kapCutoff_top`, `kapCutoff_nonneg`, `kapCutoffOmega`, `kapCutoffOmega_def`,
  `kapCutoffOmega_of_lt`, `kapCutoffOmega_coe_of_le`, `kapCutoffOmega_top`,
  `kapCutoffOmega_nonneg`, `kapSplice`, `kapSplice_def`, `kapSplice_top`,
  `kapSplice_coe_of_lt`, `kapSplice_coe_of_le`, `kapSplice_one`,
  `kapSplice_nonneg`, `kapMaskAfter`, `kapMaskAfter_def`, `kapMaskAfter_top`,
  `kapMaskAfter_coe_of_le`, `kapMaskAfter_coe_of_gt`,
  `kapMaskAfter_eq_kapCutoffOmega`, `ordinaryToKap`, `ordinaryToKap_def`,
  `ordinaryToKap_top`, `ordinaryToKap_coe`, `ordinaryToKap_nonneg`,
  `kapApprox`, `kapApprox_def`, `kapApprox_zero`, `kapApprox_one`,
  `kapApprox_two`, `kapApprox_nonneg`, `KapConverges`, `kapConverges_iff`,
  `kap`, `kap_def`, `KapConverges.tendsto`, `tendsto_kapApprox_iff`,
  `kap_nonneg`, `kapApprox_kapCutoffOmega_eq_of_le`, `kapConverges_kapCutoffOmega`,
  `kap_kapCutoffOmega_eq`, `kapApprox_kapCutoff_eq_of_le`, `kapConverges_kapCutoff`,
  `kap_kapCutoff_eq`, `kapConverges_kapMaskAfter`, `kap_kapMaskAfter_eq_kapApprox`,
  `kapApprox_ordinaryToKap`, `kapConverges_ordinaryToKap_iff`,
  `tendsto_nestedSqrt_iff_kap`, `kapConverges_const_two`, `kap_const_two`.
* Lemma 5 (line 335): `kap_kapCutoff_sub_le`, `kap_kapCutoff_mono`,
  `kap_kapCutoff_strictMono`.
* Lemma 6 (lines 355–373): Item 1 (`kapApprox_mono`, `kap_mono`),
  Item 2 (`kapApprox_const_mul`, `kap_const_mul`), Item 3 (`le_kapApprox_top`,
  `le_kapApprox_coe`, `le_kap`), Item 4 (`kapApprox_const_one`,
  `kapConverges_const_one`, `kap_const_one`, `kapConverges_const`,
  `kap_const`), Item 5 (`kapApprox_kapSplice_add`, `kap_kapSplice_eq`,
  `lemma_six_five_unrepaired_counterexample`), Item 6 (`kap_kapCutoff_eq_kapCutoffOmega`).
* Lemma 7 (line 387): `le_kap_of_isLUB`, `le_kap_of_isLUB_range_pnat`.
* Corollary 7.1 (line 401): `kapTailSet`, `kapTailSet_def`,
  `mem_kapTailSet_iff`, `apply_mem_kapTailSet`, `isLUB_kapTailSet_const`,
  `kap_kapCutoff_le_kap`.
* Lemma 8 (line 417): `kap_le_kap_kapCutoff_mul_goldenRatio`,
  `kap_sub_kapCutoff_le`, `lemma_eight_unrepaired_counterexample`.
* Theorem 1 (line 438): `kapConverges_of_tail_isLUB`,
  `kapConverges_of_nat_tail_isLUB`, `kapConverges_of_bddAbove`.

## Formalization notes

In `constructive-herschfeld.tex` (`arXiv:1907.02700`), the 1-based dyadic exponent in Lemma 6(5)
(line 369) and in Lemma 8 (line 417) is written with `2 ^ n` and `2 ^ (-n)` rather than
`2 ^ (n - 1)` and `2 ^ -(n - 1)`. Because index `i = n` sits under `n - 1` outer square roots
(matching Section 2, line 132, where `n = 1` gives `M_1 φ`), the printed exponent `2 ^ (-n)`
underestimates the constant-`1` radical at every `n ≥ 1`, as witnessed by
`lemma_six_five_unrepaired_counterexample` and `lemma_eight_unrepaired_counterexample`. The sharp
statements with `2 ^ (n - 1)` and `2 ^ -(n - 1)` are proved in `kap_kapSplice_eq`,
`kap_le_kap_kapCutoff_mul_goldenRatio`, and `kap_sub_kapCutoff_le`.
-/

public section

namespace Papers.arxiv_1907_02700

open Filter Set Topology Real


/-! ### 1. Ordinal index carrier and Iverson-bracket sequence combinators -/

/-- Ordinal index type `WithTop ℕ+` representing `1, 2, 3, ...` together with `ω = ⊤`. -/
abbrev OmegaIdx : Type := WithTop ℕ+

/-- Finite-index Iverson cutoff `α_i [i < n] + x [i = n]`: agrees with `α` strictly below `n`,
takes value `x` at `(n : OmegaIdx)`, and vanishes strictly above `n` (including at `ω = ⊤`). -/
def kapCutoff (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) (i : OmegaIdx) : ℝ :=
  if i < (n : OmegaIdx) then α i else if i = (n : OmegaIdx) then x else 0
theorem kapCutoff_def (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) (i : OmegaIdx) :
    kapCutoff α n x i =
      if i < (n : OmegaIdx) then α i else if i = (n : OmegaIdx) then x else 0 := by rfl
@[simp, grind =] theorem kapCutoff_of_lt (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) {i : OmegaIdx}
    (hi : i < (n : OmegaIdx)) : kapCutoff α n x i = α i := by
  simp only [kapCutoff_def, hi, ↓reduceIte]
@[simp, grind =] theorem kapCutoff_self (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) :
    kapCutoff α n x (n : OmegaIdx) = x := by simp only [kapCutoff_def, lt_irrefl, ↓reduceIte]
@[simp, grind =] theorem kapCutoff_of_gt (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) {i : OmegaIdx}
    (hi : (n : OmegaIdx) < i) : kapCutoff α n x i = 0 := by
  simp only [kapCutoff_def, lt_asymm hi, hi.ne', ↓reduceIte]
@[grind =] theorem kapCutoff_top (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) : kapCutoff α n x ⊤ = 0 :=
  kapCutoff_of_gt α n x (WithTop.coe_lt_top n)

/-- Pointwise nonnegativity of `kapCutoff α n x` when `α` is nonnegative below `n` and
`0 ≤ x`. -/
theorem kapCutoff_nonneg {α : OmegaIdx → ℝ} {n : ℕ+}
    (hα : ∀ i < (n : OmegaIdx), 0 ≤ α i) {x : ℝ} (hx : 0 ≤ x) (i : OmegaIdx) :
    0 ≤ kapCutoff α n x i := by
  rcases lt_trichotomy i (n : OmegaIdx) with hlt | rfl | hgt
  · rw [kapCutoff_of_lt _ _ _ hlt]; exact hα i hlt
  · rw [kapCutoff_self]; exact hx
  · rw [kapCutoff_of_gt _ _ _ hgt]

/-- Transfinite-endpoint Iverson cutoff `α_i [i < n] + x [i = ω]`: agrees with `α` strictly below
`n`, vanishes on finite indices `k ≥ n`, and takes value `x` at `ω = ⊤`. -/
def kapCutoffOmega (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) (i : OmegaIdx) : ℝ :=
  if i < (n : OmegaIdx) then α i else if i = ⊤ then x else 0
theorem kapCutoffOmega_def (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) (i : OmegaIdx) :
    kapCutoffOmega α n x i =
      if i < (n : OmegaIdx) then α i else if i = ⊤ then x else 0 := by rfl
@[simp, grind =] theorem kapCutoffOmega_of_lt (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) {i : OmegaIdx}
    (hi : i < (n : OmegaIdx)) : kapCutoffOmega α n x i = α i := by
  simp only [kapCutoffOmega_def, hi, ↓reduceIte]
@[simp, grind =] theorem kapCutoffOmega_coe_of_le (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) {k : ℕ+}
    (hk : n ≤ k) : kapCutoffOmega α n x (k : OmegaIdx) = 0 := by
  simp only [kapCutoffOmega_def, not_lt.mpr (WithTop.coe_le_coe.mpr hk), WithTop.coe_ne_top,
    ↓reduceIte]
@[simp, grind =] theorem kapCutoffOmega_top (α : OmegaIdx → ℝ) (n : ℕ+) (x : ℝ) :
    kapCutoffOmega α n x ⊤ = x := by
  simp only [kapCutoffOmega_def, not_lt_of_gt (WithTop.coe_lt_top n), ↓reduceIte]

/-- Pointwise nonnegativity of `kapCutoffOmega α n x` when `α` is nonnegative below `n` and
`0 ≤ x`. -/
theorem kapCutoffOmega_nonneg {α : OmegaIdx → ℝ} {n : ℕ+}
    (hα : ∀ i < (n : OmegaIdx), 0 ≤ α i) {x : ℝ} (hx : 0 ≤ x) (i : OmegaIdx) :
    0 ≤ kapCutoffOmega α n x i := by
  cases i using WithTop.recTopCoe with
  | top => rw [kapCutoffOmega_top]; exact hx
  | coe k =>
    rcases lt_or_ge k n with hlt | hle
    · rw [kapCutoffOmega_of_lt _ _ _ (WithTop.coe_lt_coe.mpr hlt)]
      exact hα k (WithTop.coe_lt_coe.mpr hlt)
    · rw [kapCutoffOmega_coe_of_le _ _ _ hle]

/-- Suffix-splice combinator `α_i [i < n] + β_{i - n + 1} [i ≥ n]`, keeping `α` strictly below `n`
and shifting `β` to start at index `n` while preserving `β ⊤` at `ω = ⊤`. -/
def kapSplice (α β : OmegaIdx → ℝ) (n : ℕ+) (i : OmegaIdx) : ℝ :=
  match i with
  | ⊤ => β ⊤
  | (k : ℕ+) => if k < n then α k else β (WithTop.some ⟨k.val - n.val + 1, by omega⟩)
theorem kapSplice_def (α β : OmegaIdx → ℝ) (n : ℕ+) (i : OmegaIdx) :
    kapSplice α β n i =
      match i with
      | ⊤ => β ⊤
      | (k : ℕ+) =>
        if k < n then α k else β (WithTop.some ⟨k.val - n.val + 1, by omega⟩) := by rfl
@[simp, grind =] theorem kapSplice_top (α β : OmegaIdx → ℝ) (n : ℕ+) :
    kapSplice α β n ⊤ = β ⊤ := by rfl
@[simp, grind =] theorem kapSplice_coe_of_lt (α β : OmegaIdx → ℝ) (n : ℕ+) {k : ℕ+} (hk : k < n) :
    kapSplice α β n (k : OmegaIdx) = α k := by simp only [kapSplice_def, hk, ↓reduceIte]
@[simp, grind =] theorem kapSplice_coe_of_le (α β : OmegaIdx → ℝ) (n : ℕ+) {k : ℕ+} (hk : n ≤ k) :
    kapSplice α β n (k : OmegaIdx) = β (WithTop.some ⟨k.val - n.val + 1, by omega⟩) := by
  simp only [kapSplice_def, not_lt.mpr hk, ↓reduceIte]

/-- Splicing at `n = 1` discards `α` completely and returns `β`. -/
theorem kapSplice_one (α β : OmegaIdx → ℝ) : kapSplice α β 1 = β := by
  ext i; cases i using WithTop.recTopCoe with
  | top => rfl
  | coe k =>
    rw [kapSplice_coe_of_le α β 1 one_le]; congr 2; exact Subtype.ext (Nat.sub_add_cancel k.2)

/-- Pointwise nonnegativity of `kapSplice α β n` when `α` is nonnegative below `n` and `β` is
nonnegative everywhere. -/
theorem kapSplice_nonneg {α β : OmegaIdx → ℝ} {n : ℕ+}
    (hα : ∀ i < (n : OmegaIdx), 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (i : OmegaIdx) :
    0 ≤ kapSplice α β n i := by
  cases i using WithTop.recTopCoe with
  | top => rw [kapSplice_top]; exact hβ ⊤
  | coe k =>
    rcases lt_or_ge k n with hlt | hle
    · rw [kapSplice_coe_of_lt _ _ _ hlt]; exact hα k (WithTop.coe_lt_coe.mpr hlt)
    · rw [kapSplice_coe_of_le _ _ _ hle]; exact hβ _

/-- Finite-window mask `α_i (1 - [m < i < ω])`: retains `α k` for `1 ≤ k ≤ m`, zeroes finite
indices `k > m`, and preserves `α ⊤` at `ω = ⊤`. -/
def kapMaskAfter (α : OmegaIdx → ℝ) (m : ℕ) (i : OmegaIdx) : ℝ :=
  match i with
  | ⊤ => α ⊤
  | (k : ℕ+) => if k.val ≤ m then α k else 0
theorem kapMaskAfter_def (α : OmegaIdx → ℝ) (m : ℕ) (i : OmegaIdx) :
    kapMaskAfter α m i =
      match i with
      | ⊤ => α ⊤
      | (k : ℕ+) => if k.val ≤ m then α k else 0 := by rfl
@[simp, grind =] theorem kapMaskAfter_top (α : OmegaIdx → ℝ) (m : ℕ) :
    kapMaskAfter α m ⊤ = α ⊤ := by rfl
@[simp, grind =] theorem kapMaskAfter_coe_of_le (α : OmegaIdx → ℝ) (m : ℕ) {k : ℕ+}
    (hk : k.val ≤ m) : kapMaskAfter α m (k : OmegaIdx) = α k := by
  simp only [kapMaskAfter_def, hk, ↓reduceIte]
@[simp, grind =] theorem kapMaskAfter_coe_of_gt (α : OmegaIdx → ℝ) (m : ℕ) {k : ℕ+}
    (hk : m < k.val) : kapMaskAfter α m (k : OmegaIdx) = 0 := by
  simp only [kapMaskAfter_def, not_le.mpr hk, ↓reduceIte]

/-- `kapMaskAfter α m` coincides with `kapCutoffOmega α ⟨m + 1, _⟩ (α ⊤)`. -/
theorem kapMaskAfter_eq_kapCutoffOmega (α : OmegaIdx → ℝ) (m : ℕ) :
    kapMaskAfter α m = kapCutoffOmega α ⟨m + 1, Nat.succ_pos m⟩ (α ⊤) := by
  let p : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  change kapMaskAfter α m = kapCutoffOmega α p (α ⊤)
  ext i; cases i using WithTop.recTopCoe with
  | top => rw [kapMaskAfter_top, kapCutoffOmega_top]
  | coe k =>
    rcases le_or_gt k.val m with hle | hgt
    · rw [kapMaskAfter_coe_of_le _ _ hle,
        kapCutoffOmega_of_lt _ _ _ (WithTop.coe_lt_coe.mpr (show k < p from Nat.lt_succ_of_le hle))]
    · rw [kapMaskAfter_coe_of_gt _ _ hgt, kapCutoffOmega_coe_of_le _ _ _ (show p ≤ k from hgt)]

/-- Dyadic-root embedding of an ordinary sequence `a : ℕ+ → ℝ` into `OmegaIdx → ℝ`, mapping finite
index `k` to `(a k) ^ (2 ^ (-k))` and `ω = ⊤` to `0`. -/
noncomputable def ordinaryToKap (a : ℕ+ → ℝ) (i : OmegaIdx) : ℝ :=
  match i with
  | ⊤ => 0
  | (k : ℕ+) => (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))
theorem ordinaryToKap_def (a : ℕ+ → ℝ) (i : OmegaIdx) :
    ordinaryToKap a i =
      match i with
      | ⊤ => 0
      | (k : ℕ+) => (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ))) := by rfl
@[simp, grind =] theorem ordinaryToKap_top (a : ℕ+ → ℝ) : ordinaryToKap a ⊤ = 0 := by rfl
@[simp, grind =] theorem ordinaryToKap_coe (a : ℕ+ → ℝ) (k : ℕ+) :
    ordinaryToKap a (k : OmegaIdx) = (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ))) := by rfl

/-- Pointwise nonnegativity of `ordinaryToKap a` for any nonnegative sequence `a`. -/
theorem ordinaryToKap_nonneg {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) (i : OmegaIdx) :
    0 ≤ ordinaryToKap a i := by
  cases i using WithTop.recTopCoe with
  | top => rw [ordinaryToKap_top]
  | coe k => rw [ordinaryToKap_coe]; exact Real.rpow_nonneg (ha k) _

/-! ### 2. The transfinite radical operator `kap` -/

private abbrev omegaSucc (k : ℕ) : OmegaIdx := WithTop.some ⟨k + 1, Nat.succ_pos k⟩

/-- Depth-`m` finite approximant `√(α_1^{2^1} + √(α_2^{2^2} + ... + √(α_m^{2^m} + α_ω^{2^m})))` of
the transfinite radical `kap α`. -/
noncomputable def kapApprox (α : OmegaIdx → ℝ) (m : ℕ) : ℝ :=
  continuedComp Real.sqrt
    (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1))) m ((α ⊤) ^ (2 ^ m))

theorem kapApprox_def (α : OmegaIdx → ℝ) (m : ℕ) :
    kapApprox α m = continuedComp Real.sqrt
      (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1))) m
      ((α ⊤) ^ (2 ^ m)) := by rfl
@[simp, grind =] theorem kapApprox_zero (α : OmegaIdx → ℝ) : kapApprox α 0 = α ⊤ := by
  rw [kapApprox_def, continuedComp_zero, pow_zero, pow_one]

/-- Depth-`1` evaluation `kapApprox α 1 = √((α (1 : ℕ+)) ^ 2 + (α ⊤) ^ 2)`. -/
theorem kapApprox_one (α : OmegaIdx → ℝ) : kapApprox α 1 = √((α (1 : ℕ+)) ^ 2 + (α ⊤) ^ 2) := by
  rw [kapApprox_def, continuedComp_one]; rfl

/-- Depth-`2` evaluation `kapApprox α 2 = √((α (1 : ℕ+)) ^ 2 + √((α (2 : ℕ+)) ^ 4 + (α ⊤) ^ 4))`. -/
theorem kapApprox_two (α : OmegaIdx → ℝ) :
    kapApprox α 2 = √((α (1 : ℕ+)) ^ 2 + √((α (2 : ℕ+)) ^ 4 + (α ⊤) ^ 4)) := by
  rw [kapApprox_def, continuedComp_succ, continuedComp_one]; rfl

/-- `kapApprox α m` is nonnegative at every depth `m` whenever `0 ≤ α ⊤`. -/
theorem kapApprox_nonneg {α : OmegaIdx → ℝ} (hα : 0 ≤ α ⊤) (m : ℕ) : 0 ≤ kapApprox α m := by
  cases m with
  | zero => simpa using hα
  | succ _ => rw [kapApprox_def, continuedComp_succ]; exact Real.sqrt_nonneg _

/-- Convergence predicate for the transfinite radical approximant sequence `kapApprox α`. -/
def KapConverges (α : OmegaIdx → ℝ) : Prop := ∃ L : ℝ, Tendsto (kapApprox α) atTop (𝓝 L)
@[simp, grind =] theorem kapConverges_iff (α : OmegaIdx → ℝ) :
    KapConverges α ↔ ∃ L : ℝ, Tendsto (kapApprox α) atTop (𝓝 L) := by rfl

/-- Value of the transfinite radical `𝒦_i (α_i)`, defined as the limit of `kapApprox α`. -/
noncomputable def kap (α : OmegaIdx → ℝ) : ℝ := limUnder atTop (kapApprox α)
theorem kap_def (α : OmegaIdx → ℝ) : kap α = limUnder atTop (kapApprox α) := by rfl

/-- When `KapConverges α` holds, `kapApprox α` converges to `kap α`. -/
theorem KapConverges.tendsto {α : OmegaIdx → ℝ} (hc : KapConverges α) :
    Tendsto (kapApprox α) atTop (𝓝 (kap α)) := by
  obtain ⟨_, hL⟩ := hc; rwa [kap_def, hL.limUnder_eq]

/-- `kapApprox α` converges to `L` iff `KapConverges α` and `kap α = L`. -/
theorem tendsto_kapApprox_iff {α : OmegaIdx → ℝ} {L : ℝ} :
    Tendsto (kapApprox α) atTop (𝓝 L) ↔ KapConverges α ∧ kap α = L :=
  ⟨fun h ↦ ⟨⟨L, h⟩, by rw [kap_def, h.limUnder_eq]⟩, fun ⟨hc, hL⟩ ↦ hL ▸ hc.tendsto⟩

/-- Nonnegativity of `kap α` for any convergent nonnegative sequence `α`. -/
theorem kap_nonneg {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (hc : KapConverges α) : 0 ≤ kap α :=
  ge_of_tendsto' hc.tendsto (kapApprox_nonneg (hα ⊤))

private lemma mapsTo_sqrt_Ici_local : Set.MapsTo Real.sqrt (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  fun _ _ ↦ Real.sqrt_nonneg _
private lemma monotoneOn_sqrt_Ici_local : MonotoneOn Real.sqrt (Set.Ici (0 : ℝ)) :=
  fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy
private lemma strictMonoOn_sqrt_Ici_local : StrictMonoOn Real.sqrt (Set.Ici (0 : ℝ)) :=
  fun _ hx _ _ hxy ↦ Real.sqrt_lt_sqrt hx hxy
private lemma pnat_succ_lt_of_lt_sub_one {n : ℕ+} {k : ℕ} (hk : k < n.val - 1) :
    (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) < n := by change k + 1 < n.val; have := n.2; omega
private lemma le_pnat_sub_one_add_succ (n : ℕ+) (k : ℕ) :
    n ≤ (⟨(n.val - 1) + k + 1, Nat.succ_pos _⟩ : ℕ+) := by
  change n.val ≤ (n.val - 1) + k + 1; have := n.2; omega

private lemma continuedComp_sqrt_zero_pow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    continuedComp Real.sqrt (fun _ ↦ 0) d (x ^ (2 ^ d)) = x := by
  induction d generalizing x with
  | zero => rw [continuedComp_zero, pow_zero, pow_one]
  | succ d ih =>
    rw [continuedComp_succ, zero_add, show x ^ (2 ^ (d + 1)) = (x ^ 2) ^ (2 ^ d) by
      rw [pow_succ', pow_mul], ih (sq_nonneg x), Real.sqrt_sq hx]

private lemma continuousOn_continuedComp_sqrt {a : ℕ → ℝ} {d : ℕ} (ha : ∀ k < d, 0 ≤ a k) :
    ContinuousOn (continuedComp Real.sqrt a d) (Set.Ici (0 : ℝ)) := by
  induction d generalizing a with
  | zero =>
    rw [show continuedComp Real.sqrt a 0 = id by ext; exact continuedComp_zero _ _ _]
    exact continuousOn_id
  | succ d ih =>
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_lt_succ d)
    have ha' : ∀ k < d, 0 ≤ a (k + 1) := fun k hk ↦ ha (k + 1) (Nat.succ_lt_succ hk)
    rw [show continuedComp Real.sqrt a (d + 1) =
        fun x ↦ √(a 0 + continuedComp Real.sqrt (fun k ↦ a (k + 1)) d x) by
      ext; exact continuedComp_succ _ _ _ _]
    exact (Real.continuous_sqrt.continuousOn (s := Set.Ici (0 : ℝ))).comp
      (s := Set.Ici (0 : ℝ)) (continuousOn_const.add (ih ha'))
      fun _ hx ↦ add_nonneg ha0 (continuedComp_nonneg mapsTo_sqrt_Ici_local ha' hx)

private lemma rpow_neg_two_pow_pow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (x ^ ((2 : ℝ) ^ (-(d : ℤ)))) ^ (2 ^ d) = x := by
  rw [← Real.rpow_natCast _ (2 ^ d), ← Real.rpow_mul hx, show (2 : ℝ) ^ (-(d : ℤ)) *
    ((2 ^ d : ℕ) : ℝ) = 1 by rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) d,
      ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero], Real.rpow_one]

/-- Exact stabilization of `kapApprox (kapCutoffOmega α n x)` at depth `m ≥ n.val - 1`
when `0 ≤ x`. -/
theorem kapApprox_kapCutoffOmega_eq_of_le (α : OmegaIdx → ℝ) (n : ℕ+) {x : ℝ} (hx : 0 ≤ x)
    {m : ℕ} (hm : n.val - 1 ≤ m) :
    kapApprox (kapCutoffOmega α n x) m =
      continuedComp Real.sqrt
        (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1)))
        (n.val - 1) (x ^ (2 ^ (n.val - 1))) := by
  let d := n.val - 1
  let r := m - d
  rw [kapApprox_def, kapCutoffOmega_top, (Nat.add_sub_of_le hm).symm, continuedComp_add]
  have houter : continuedComp Real.sqrt (fun k ↦ (kapCutoffOmega α n x (omegaSucc k)) ^
      (2 ^ (k + 1))) d = continuedComp Real.sqrt (fun k ↦ (α (omegaSucc k)) ^ (2 ^ (k + 1))) d := by
    ext y; refine continuedComp_congr fun k hk ↦ ?_
    rw [kapCutoffOmega_of_lt _ _ _ (WithTop.coe_lt_coe.mpr (pnat_succ_lt_of_lt_sub_one hk))]
  rw [houter]; congr 1
  have hinner : continuedComp Real.sqrt (fun k ↦ (kapCutoffOmega α n x (omegaSucc (d + k))) ^
      (2 ^ (d + k + 1))) r (x ^ (2 ^ (d + r))) =
      continuedComp Real.sqrt (fun _ ↦ 0) r ((x ^ (2 ^ d)) ^ (2 ^ r)) := by
    rw [show x ^ (2 ^ (d + r)) = (x ^ (2 ^ d)) ^ (2 ^ r) by rw [pow_add, pow_mul]]
    refine continuedComp_congr fun k _ ↦ ?_
    rw [kapCutoffOmega_coe_of_le _ _ _ (le_pnat_sub_one_add_succ n k),
      zero_pow (pow_ne_zero _ two_ne_zero)]
  rw [hinner, continuedComp_sqrt_zero_pow (pow_nonneg hx _) r]

/-- `kapCutoffOmega α n x` converges unconditionally for every `α`, `n`, and `x ≥ 0`. -/
theorem kapConverges_kapCutoffOmega (α : OmegaIdx → ℝ) (n : ℕ+) {x : ℝ} (hx : 0 ≤ x) :
    KapConverges (kapCutoffOmega α n x) :=
  ⟨_, tendsto_atTop_of_eventually_const fun _ (hm : n.val - 1 ≤ _) ↦
    kapApprox_kapCutoffOmega_eq_of_le α n hx hm⟩

/-- Closed-form evaluation of `kap (kapCutoffOmega α n x)` for `x ≥ 0`. -/
theorem kap_kapCutoffOmega_eq (α : OmegaIdx → ℝ) (n : ℕ+) {x : ℝ} (hx : 0 ≤ x) :
    kap (kapCutoffOmega α n x) =
      continuedComp Real.sqrt
        (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1)))
        (n.val - 1) (x ^ (2 ^ (n.val - 1))) :=
  (tendsto_kapApprox_iff.mp (tendsto_atTop_of_eventually_const fun _ (hm : n.val - 1 ≤ _) ↦
    kapApprox_kapCutoffOmega_eq_of_le α n hx hm)).2

/-- Exact stabilization of `kapApprox (kapCutoff α n x)` at depth `m ≥ n.val` when
`0 ≤ x`. -/
theorem kapApprox_kapCutoff_eq_of_le (α : OmegaIdx → ℝ) (n : ℕ+) {x : ℝ} (hx : 0 ≤ x)
    {m : ℕ} (hm : n.val ≤ m) :
    kapApprox (kapCutoff α n x) m = continuedComp Real.sqrt
      (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1)))
      (n.val - 1) (x ^ (2 ^ (n.val - 1))) := by
  let d := n.val - 1; let r := m - n.val
  have hmd : m = d + (r + 1) := by dsimp only [d, r]; have hn : 1 ≤ n.val := n.2; omega
  rw [kapApprox_def, kapCutoff_top, zero_pow (pow_ne_zero _ two_ne_zero), hmd, continuedComp_add]
  have houter : continuedComp Real.sqrt (fun k ↦ (kapCutoff α n x (omegaSucc k)) ^ (2 ^ (k + 1)))
      d = continuedComp Real.sqrt (fun k ↦ (α (omegaSucc k)) ^ (2 ^ (k + 1))) d := by
    ext y; refine continuedComp_congr fun k hk ↦ ?_
    rw [kapCutoff_of_lt _ _ _ (WithTop.coe_lt_coe.mpr (pnat_succ_lt_of_lt_sub_one hk))]
  rw [houter]; congr 1; rw [continuedComp_succ]
  have hhead : kapCutoff α n x (omegaSucc (d + 0)) = x := by
    have heq : (⟨d + 0 + 1, Nat.succ_pos _⟩ : ℕ+) = n := by
      apply Subtype.ext; change d + 0 + 1 = n.val; dsimp only [d]; have hn : 1 ≤ n.val := n.2; omega
    simpa only [omegaSucc, heq] using kapCutoff_self α n x
  have htail : continuedComp Real.sqrt
      (fun k ↦ (kapCutoff α n x (omegaSucc (d + (k + 1)))) ^ (2 ^ (d + (k + 1) + 1))) r 0 = 0 := by
    rw [continuedComp_congr (b := fun _ ↦ 0) fun k _ ↦ by
      have hgt : n < (⟨d + (k + 1) + 1, Nat.succ_pos _⟩ : ℕ+) := by
        change n.val < d + (k + 1) + 1; dsimp only [d]; have hn : 1 ≤ n.val := n.2; omega
      rw [kapCutoff_of_gt _ _ _ (WithTop.coe_lt_coe.mpr hgt), zero_pow (pow_ne_zero _ two_ne_zero)]]
    simpa only [zero_pow (pow_ne_zero _ two_ne_zero)] using continuedComp_sqrt_zero_pow le_rfl r
  rw [hhead, htail, add_zero, show x ^ (2 ^ (d + 0 + 1)) = (x ^ (2 ^ d)) ^ 2 by
    rw [show d + 0 + 1 = d + 1 by omega, pow_succ, pow_mul], Real.sqrt_sq (pow_nonneg hx _)]

/-- `kapCutoff α n x` converges unconditionally for every `α`, `n`, and `x ≥ 0`. -/
theorem kapConverges_kapCutoff (α : OmegaIdx → ℝ) (n : ℕ+) {x : ℝ} (hx : 0 ≤ x) :
    KapConverges (kapCutoff α n x) :=
  ⟨_, tendsto_atTop_of_eventually_const fun _ (hm : n.val ≤ _) ↦
    kapApprox_kapCutoff_eq_of_le α n hx hm⟩

/-- Closed-form evaluation of `kap (kapCutoff α n x)` for `x ≥ 0`. -/
theorem kap_kapCutoff_eq (α : OmegaIdx → ℝ) (n : ℕ+) {x : ℝ} (hx : 0 ≤ x) :
    kap (kapCutoff α n x) = continuedComp Real.sqrt
      (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1)))
      (n.val - 1) (x ^ (2 ^ (n.val - 1))) :=
  (tendsto_kapApprox_iff.mp (tendsto_atTop_of_eventually_const fun _ (hm : n.val ≤ _) ↦
    kapApprox_kapCutoff_eq_of_le α n hx hm)).2

/-- Unconditional convergence of `kapMaskAfter α m` whenever `0 ≤ α ⊤`. -/
theorem kapConverges_kapMaskAfter {α : OmegaIdx → ℝ} (hα : 0 ≤ α ⊤) (m : ℕ) :
    KapConverges (kapMaskAfter α m) := by
  rw [kapMaskAfter_eq_kapCutoffOmega]
  exact kapConverges_kapCutoffOmega α ⟨m + 1, Nat.succ_pos m⟩ hα

/-- Iverson representation `kap (kapMaskAfter α m) = kapApprox α m` when `0 ≤ α ⊤`. -/
theorem kap_kapMaskAfter_eq_kapApprox {α : OmegaIdx → ℝ} (hα : 0 ≤ α ⊤) (m : ℕ) :
    kap (kapMaskAfter α m) = kapApprox α m := by
  rw [kapMaskAfter_eq_kapCutoffOmega, kap_kapCutoffOmega_eq α ⟨m + 1, Nat.succ_pos m⟩ hα]; rfl

/-- Exact agreement between `kapApprox (ordinaryToKap a)` and `Real.nestedSqrt` for any
nonnegative sequence `a : ℕ+ → ℝ`. -/
theorem kapApprox_ordinaryToKap {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) (m : ℕ) :
    kapApprox (ordinaryToKap a) m =
      nestedSqrt (fun k ↦ a ⟨k + 1, Nat.succ_pos k⟩) (fun _ ↦ 1) m 0 := by
  rw [kapApprox_def, ordinaryToKap_top, zero_pow (pow_ne_zero m two_ne_zero),
    ← continuedComp_sqrt_eq_nestedSqrt]
  refine continuedComp_congr fun k _ ↦ ?_
  rw [ordinaryToKap_coe a ⟨k + 1, Nat.succ_pos k⟩]
  exact rpow_neg_two_pow_pow (ha ⟨k + 1, Nat.succ_pos k⟩) (k + 1)

/-- `ordinaryToKap a` converges under `kap` if and only if the ordinary nested radical
`fun m ↦ Real.nestedSqrt (fun k ↦ a ⟨k + 1, _⟩) (fun _ ↦ 1) m 0` converges. -/
theorem kapConverges_ordinaryToKap_iff {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    KapConverges (ordinaryToKap a) ↔
      ∃ L : ℝ, Tendsto (fun m ↦ nestedSqrt (fun k ↦ a ⟨k + 1, Nat.succ_pos k⟩) (fun _ ↦ 1) m 0)
        atTop (𝓝 L) := by
  simp only [kapConverges_iff, funext (kapApprox_ordinaryToKap ha)]

/-- Equivalence between convergence of `Real.nestedSqrt` to `L` and convergence of
`ordinaryToKap a` with `kap (ordinaryToKap a) = L`. -/
theorem tendsto_nestedSqrt_iff_kap {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) {L : ℝ} :
    Tendsto (fun m ↦ nestedSqrt (fun k ↦ a ⟨k + 1, Nat.succ_pos k⟩) (fun _ ↦ 1) m 0)
        atTop (𝓝 L) ↔
      KapConverges (ordinaryToKap a) ∧ kap (ordinaryToKap a) = L := by
  rw [← funext (kapApprox_ordinaryToKap ha), tendsto_kapApprox_iff]

/-! ### 3. Concave difference bound and structural properties of `kap` -/

/-- Concave cutoff difference bound: for any sequence `α` nonnegative below `I : ℕ+` and any
`0 ≤ l ≤ u`, replacing `l` by `u` at index `I` increases `kap` by at most `u - l`. -/
theorem kap_kapCutoff_sub_le {α : OmegaIdx → ℝ} {I : ℕ+}
    (hα : ∀ i < (I : OmegaIdx), 0 ≤ α i) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    kap (kapCutoff α I u) - kap (kapCutoff α I l) ≤ u - l := by
  have hu : 0 ≤ u := hl.trans hlu
  rw [kap_kapCutoff_eq α I hu, kap_kapCutoff_eq α I hl]
  let d := I.val - 1
  have hb_nn : ∀ k < d, 0 ≤ (α (omegaSucc k)) ^ (2 ^ (k + 1)) :=
    fun k hk ↦ pow_nonneg (hα _ (WithTop.coe_lt_coe.mpr (pnat_succ_lt_of_lt_sub_one hk))) _
  have hdiff := continuedComp_sub_le_continuedComp_sub strictConcaveOn_sqrt.concaveOn
    monotoneOn_sqrt_Ici_local mapsTo_sqrt_Ici_local (a := fun _ ↦ 0)
    (b := fun k ↦ (α (omegaSucc k)) ^ (2 ^ (k + 1))) (n := d)
    (fun _ _ ↦ le_rfl) hb_nn (pow_nonneg hl (2 ^ d)) (pow_le_pow_left₀ hl hlu (2 ^ d))
  rwa [continuedComp_sqrt_zero_pow hu d, continuedComp_sqrt_zero_pow hl d] at hdiff

/-- Monotonicity of `kap (kapCutoff α n ·)` on `[0, ∞)` when `α` is nonnegative below
`n`. -/
theorem kap_kapCutoff_mono {α : OmegaIdx → ℝ} {n : ℕ+}
    (hα : ∀ i < (n : OmegaIdx), 0 ≤ α i) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    kap (kapCutoff α n x) ≤ kap (kapCutoff α n y) := by
  rw [kap_kapCutoff_eq α n hx, kap_kapCutoff_eq α n (hx.trans hxy)]
  exact continuedComp_mono_right monotoneOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
    (fun k hk ↦ pow_nonneg (hα _ (WithTop.coe_lt_coe.mpr (pnat_succ_lt_of_lt_sub_one hk))) _)
    (pow_nonneg hx _) (pow_le_pow_left₀ hx hxy _)

/-- Strict monotonicity of `kap (kapCutoff α n ·)` on `[0, ∞)` when `α` is nonnegative
below `n`. -/
theorem kap_kapCutoff_strictMono {α : OmegaIdx → ℝ} {n : ℕ+}
    (hα : ∀ i < (n : OmegaIdx), 0 ≤ α i) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    kap (kapCutoff α n x) < kap (kapCutoff α n y) := by
  rw [kap_kapCutoff_eq α n hx, kap_kapCutoff_eq α n (hx.trans hxy.le)]
  exact continuedComp_strictMono_right strictMonoOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
    (fun k hk ↦ pow_nonneg (hα _ (WithTop.coe_lt_coe.mpr (pnat_succ_lt_of_lt_sub_one hk))) _)
    (pow_nonneg hx _) (pow_lt_pow_left₀ hxy hx (pow_ne_zero _ two_ne_zero))

/-- Pointwise order `0 ≤ α i ≤ β i` implies `kapApprox α m ≤ kapApprox β m` at every depth `m`. -/
theorem kapApprox_mono {α β : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (hαβ : ∀ i, α i ≤ β i) (m : ℕ) :
    kapApprox α m ≤ kapApprox β m := by
  rw [kapApprox_def, kapApprox_def]
  exact continuedComp_mono monotoneOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
    (fun _ _ ↦ pow_nonneg (hα _) _) (fun _ _ ↦ pow_le_pow_left₀ (hα _) (hαβ _) _)
    (pow_nonneg (hα ⊤) _) (pow_le_pow_left₀ (hα ⊤) (hαβ ⊤) _)

/-- Monotonicity of `kap` across convergent nonnegative transfinite sequences. -/
theorem kap_mono {α β : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (hαβ : ∀ i, α i ≤ β i)
    (hcα : KapConverges α) (hcβ : KapConverges β) : kap α ≤ kap β :=
  le_of_tendsto_of_tendsto hcα.tendsto hcβ.tendsto (Eventually.of_forall (kapApprox_mono hα hαβ))

/-- Positive homogeneity of `kapApprox` at every depth `m` for `0 ≤ C` and `0 ≤ α i`. -/
theorem kapApprox_const_mul {C : ℝ} (hC : 0 ≤ C) {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (m : ℕ) :
    kapApprox (fun i ↦ C * α i) m = C * kapApprox α m := by
  rw [kapApprox_def, kapApprox_def, mul_pow]
  have hcongr : continuedComp Real.sqrt (fun k ↦ (C * α (omegaSucc k)) ^ (2 ^ (k + 1))) m
      (C ^ (2 ^ m) * (α ⊤) ^ (2 ^ m)) = continuedComp Real.sqrt
      (fun k ↦ C ^ (2 ^ (k + 1)) * (α (omegaSucc k)) ^ (2 ^ (k + 1))) m
      (C ^ (2 ^ m) * (α ⊤) ^ (2 ^ m)) := continuedComp_congr fun _ _ ↦ mul_pow _ _ _
  rw [hcongr]
  exact continuedComp_sqrt_mul hC (fun _ _ ↦ pow_nonneg (hα _) _) (pow_nonneg (hα ⊤) _)

/-- Nonnegative constant scaling preserves `KapConverges` and scales `kap` by `C`. -/
theorem kap_const_mul {C : ℝ} (hC : 0 ≤ C) {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hc : KapConverges α) :
    KapConverges (fun i ↦ C * α i) ∧ kap (fun i ↦ C * α i) = C * kap α :=
  tendsto_kapApprox_iff.mp
    ((hc.tendsto.const_mul C).congr fun m ↦ (kapApprox_const_mul hC hα m).symm)

/-- Lower bound `α ⊤ ≤ kapApprox α m` at every depth `m` for nonnegative `α`. -/
theorem le_kapApprox_top {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (m : ℕ) :
    α ⊤ ≤ kapApprox α m := by
  rw [kapApprox_def]; conv_lhs => rw [← continuedComp_sqrt_zero_pow (hα ⊤) m]
  exact continuedComp_mono monotoneOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ pow_nonneg (hα _) _) (pow_nonneg (hα ⊤) _) le_rfl

/-- Lower bound `α k ≤ kapApprox α m` whenever `k.val ≤ m` and `α` is nonnegative. -/
theorem le_kapApprox_coe {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) {k : ℕ+} {m : ℕ}
    (hkm : k.val ≤ m) : α k ≤ kapApprox α m := by
  have hdom : ∀ i : OmegaIdx, kapCutoff (fun _ ↦ 0) k (α k) i ≤ α i := fun i ↦ by
    rcases lt_trichotomy i (k : OmegaIdx) with hlt | rfl | hgt
    · rw [kapCutoff_of_lt _ _ _ hlt]; exact hα i
    · rw [kapCutoff_self]
    · rw [kapCutoff_of_gt _ _ _ hgt]; exact hα i
  have heval : kapApprox (kapCutoff (fun _ ↦ 0) k (α k)) m = α k := by
    rw [kapApprox_kapCutoff_eq_of_le (fun _ ↦ 0) k (hα k) hkm,
      show (fun j : ℕ ↦ (0 : ℝ) ^ (2 ^ (j + 1))) = fun _ ↦ 0 by
        ext; exact zero_pow (pow_ne_zero _ two_ne_zero),
      continuedComp_sqrt_zero_pow (hα k) (k.val - 1)]
  calc α k = kapApprox (kapCutoff (fun _ ↦ 0) k (α k)) m := heval.symm
    _ ≤ kapApprox α m := kapApprox_mono (kapCutoff_nonneg (fun _ _ ↦ le_rfl) (hα k)) hdom m

/-- Every coordinate `α i` is bounded above by `kap α` when `α` is nonnegative and convergent.
-/
theorem le_kap {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (hc : KapConverges α) (i : OmegaIdx) :
    α i ≤ kap α := by
  cases i using WithTop.recTopCoe with
  | top => exact ge_of_tendsto' hc.tendsto (le_kapApprox_top hα)
  | coe k =>
    exact ge_of_tendsto hc.tendsto
      ((eventually_ge_atTop k.val).mono fun _ hm ↦ le_kapApprox_coe hα hm)

/-- Depth-`m` approximant of the constant-`1` transfinite radical. -/
theorem kapApprox_const_one (m : ℕ) :
    kapApprox (fun _ ↦ 1) m = continuedComp Real.sqrt (fun _ ↦ 1) m 1 := by
  rw [kapApprox_def, one_pow]; exact continuedComp_congr fun _ _ ↦ one_pow _

/-- The constant-`1` transfinite radical converges. -/
theorem kapConverges_const_one : KapConverges (fun _ ↦ 1) :=
  ⟨Real.goldenRatio,
    (tendsto_continuedComp_sqrt_const_one zero_le_one).congr fun m ↦ (kapApprox_const_one m).symm⟩

/-- Evaluation `kap (fun _ ↦ 1) = Real.goldenRatio`. -/
theorem kap_const_one : kap (fun _ ↦ 1) = Real.goldenRatio :=
  (tendsto_kapApprox_iff.mp ((tendsto_continuedComp_sqrt_const_one zero_le_one).congr fun m ↦
    (kapApprox_const_one m).symm)).2

/-- For every `c ≥ 0`, `fun _ ↦ c` converges and `kap (fun _ ↦ c) = c * Real.goldenRatio`. -/
theorem kapConverges_const {c : ℝ} (hc : 0 ≤ c) : KapConverges (fun _ ↦ c) := by
  simpa only [mul_one] using (kap_const_mul hc (fun _ ↦ zero_le_one) kapConverges_const_one).1
/-- Evaluation `kap (fun _ ↦ c) = c * Real.goldenRatio` for `c ≥ 0`. -/
theorem kap_const {c : ℝ} (hc : 0 ≤ c) : kap (fun _ ↦ c) = c * Real.goldenRatio := by
  simpa only [mul_one, kap_const_one] using
    (kap_const_mul hc (fun _ ↦ zero_le_one) kapConverges_const_one).2
/-- Convergence of the constant-`2` transfinite radical `𝒦_i (2)`. -/
theorem kapConverges_const_two : KapConverges (fun _ ↦ 2) := kapConverges_const zero_le_two
/-- Evaluation `kap (fun _ ↦ 2) = 2 * Real.goldenRatio`. -/
theorem kap_const_two : kap (fun _ ↦ 2) = 2 * Real.goldenRatio := kap_const zero_le_two

/-- Algebraic decomposition of `kapApprox (kapSplice α β n)` at depth `(n.val - 1) + m`
into `n.val - 1` outer radical steps of `α` applied to `kapApprox` of
`j ↦ (β j) ^ (2 ^ (n.val - 1))` at depth `m`. -/
theorem kapApprox_kapSplice_add (α β : OmegaIdx → ℝ) (n : ℕ+) (m : ℕ) :
    kapApprox (kapSplice α β n) ((n.val - 1) + m) =
      continuedComp Real.sqrt
        (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1)))
        (n.val - 1) (kapApprox (fun j ↦ (β j) ^ (2 ^ (n.val - 1))) m) := by
  let d := n.val - 1
  rw [kapApprox_def, kapSplice_top, continuedComp_add]
  have houter : continuedComp Real.sqrt (fun k ↦ (kapSplice α β n (omegaSucc k)) ^ (2 ^ (k + 1)))
      d = continuedComp Real.sqrt (fun k ↦ (α (omegaSucc k)) ^ (2 ^ (k + 1))) d := by
    ext y; refine continuedComp_congr fun k hk ↦ ?_
    exact congrArg (· ^ (2 ^ (k + 1))) (kapSplice_coe_of_lt _ _ _ (pnat_succ_lt_of_lt_sub_one hk))
  rw [houter]; congr 1
  rw [kapApprox_def, show (β ⊤) ^ (2 ^ (d + m)) = ((β ⊤) ^ (2 ^ d)) ^ (2 ^ m) by
    rw [pow_add, pow_mul]]
  refine continuedComp_congr fun k _ ↦ ?_
  have hβ_eq : kapSplice α β n (omegaSucc ((n.val - 1) + k)) = β (omegaSucc k) := by
    refine (kapSplice_coe_of_le α β n (le_pnat_sub_one_add_succ n k)).trans ?_
    congr 2; apply Subtype.ext; change ((n.val - 1) + k + 1) - n.val + 1 = k + 1
    have hn : 1 ≤ n.val := n.2; omega
  rw [hβ_eq, show (n.val - 1) + k + 1 = d + (k + 1) by omega, pow_add, pow_mul]

/-- Recursion rule for `kapSplice`: when `α` is nonnegative below `n`, `β` is nonnegative, and
`j ↦ (β j) ^ (2 ^ (n.val - 1))` converges, `kap (kapSplice α β n)` converges to the `n`-cutoff at
`(kap (fun j ↦ (β j) ^ (2 ^ (n.val - 1)))) ^ (2 ^ -(n.val - 1))`. -/
theorem kap_kapSplice_eq {α β : OmegaIdx → ℝ} (n : ℕ+)
    (hα0 : ∀ i < (n : OmegaIdx), 0 ≤ α i) (hβ0 : ∀ j, 0 ≤ β j)
    (hβ : KapConverges (fun j ↦ (β j) ^ (2 ^ (n.val - 1)))) :
    KapConverges (kapSplice α β n) ∧ kap (kapSplice α β n) =
      kap (kapCutoff α n ((kap (fun j ↦ (β j) ^ (2 ^ (n.val - 1)))) ^
        ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))))) := by
  let d := n.val - 1; let γ : OmegaIdx → ℝ := fun j ↦ (β j) ^ (2 ^ d)
  have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ pow_nonneg (hβ0 j) _
  have hL0 : 0 ≤ kap γ := kap_nonneg hγ0 hβ
  let a_α : ℕ → ℝ := fun k ↦ (α (omegaSucc k)) ^ (2 ^ (k + 1))
  have hcont := continuousOn_continuedComp_sqrt (a := a_α) (d := d) fun k hk ↦
    pow_nonneg (hα0 _ (WithTop.coe_lt_coe.mpr (pnat_succ_lt_of_lt_sub_one hk))) _
  have hcomp := (hcont.continuousWithinAt hL0).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ.tendsto
      (Eventually.of_forall (kapApprox_nonneg (hγ0 ⊤))))
  have htend : Tendsto (kapApprox (kapSplice α β n)) atTop
      (𝓝 (continuedComp Real.sqrt a_α d (kap γ))) :=
    (tendsto_add_atTop_iff_nat d).mp (hcomp.congr fun m ↦ by
      rw [Nat.add_comm m d, kapApprox_kapSplice_add α β n m]; rfl)
  rw [kap_kapCutoff_eq α n (Real.rpow_nonneg hL0 _), rpow_neg_two_pow_pow hL0 d]
  exact tendsto_kapApprox_iff.mp htend

private lemma kapCutoff_const_one_unrepaired_lt_goldenRatio (n : ℕ+) :
    kap (kapCutoff (fun _ ↦ 1) n (Real.goldenRatio ^ ((2 : ℝ) ^ (-(n.val : ℤ))))) <
      Real.goldenRatio := by
  let y : ℝ := Real.goldenRatio ^ ((2 : ℝ) ^ (-(n.val : ℤ)))
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [kap_kapCutoff_eq (fun _ ↦ 1) n (Real.rpow_nonneg hφ_pos.le _),
    show (fun k : ℕ ↦ (1 : ℝ) ^ (2 ^ (k + 1))) = fun _ ↦ 1 by ext; exact one_pow _]
  have hy_pow : y ^ (2 ^ (n.val - 1)) = √Real.goldenRatio := by
    dsimp only [y]
    rw [← Real.rpow_natCast _ (2 ^ (n.val - 1)), ← Real.rpow_mul hφ_pos.le, Real.sqrt_eq_rpow]
    congr 1; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) (n.val - 1),
      ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      show -(n.val : ℤ) + ((n.val - 1 : ℕ) : ℤ) = -1 by have hn : 1 ≤ n.val := n.2; omega]; norm_num
  have hsqrt_lt : √Real.goldenRatio < Real.goldenRatio := by
    conv_rhs => rw [← Real.sqrt_sq hφ_pos.le]
    exact Real.sqrt_lt_sqrt hφ_pos.le (by nlinarith [Real.one_lt_goldenRatio])
  rw [hy_pow]; conv_rhs => rw [← continuedComp_sqrt_const_one_goldenRatio (n.val - 1)]
  exact continuedComp_strictMono_right strictMonoOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
    (fun _ _ ↦ zero_le_one) (Real.sqrt_nonneg _) hsqrt_lt

/-- Counterexample to the unshifted exponent `2 ^ n` / `2 ^ (-n)` in the printed recursion rule:
for `α = fun _ ↦ 1`, `β = fun _ ↦ 1`, and every `n : ℕ+`, the unshifted formula is strictly
smaller than `kap (kapSplice α β n) = Real.goldenRatio`. -/
theorem lemma_six_five_unrepaired_counterexample (n : ℕ+) :
    kap (kapCutoff (fun _ ↦ 1) n
      ((kap (fun _ : OmegaIdx ↦ (1 : ℝ) ^ (2 ^ n.val))) ^ ((2 : ℝ) ^ (-(n.val : ℤ))))) <
      kap (kapSplice (fun _ ↦ 1) (fun _ ↦ 1) n) := by
  have hsplice : kapSplice (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) n = fun _ ↦ 1 := by
    ext i; cases i using WithTop.recTopCoe with
    | top => rfl
    | coe k =>
      rcases lt_or_ge k n with hlt | hle
      · exact kapSplice_coe_of_lt _ _ _ hlt
      · exact kapSplice_coe_of_le _ _ _ hle
  rw [hsplice, show (fun _ : OmegaIdx ↦ (1 : ℝ) ^ (2 ^ n.val)) = fun _ ↦ 1 by ext; exact one_pow _,
    kap_const_one]
  exact kapCutoff_const_one_unrepaired_lt_goldenRatio n

/-- Shift rule for `kap`: moving a nonnegative terminal weight `x` from finite index `n` to
the transfinite index `ω = ⊤` leaves `kap` unchanged. -/
theorem kap_kapCutoff_eq_kapCutoffOmega {α : OmegaIdx → ℝ} (n : ℕ+)
    (hα0 : ∀ i < (n : OmegaIdx), 0 ≤ α i) {x : ℝ} (hx : 0 ≤ x) :
    kap (kapCutoff α n x) = kap (kapCutoffOmega α n x) := by
  let β : OmegaIdx → ℝ := kapCutoffOmega (fun _ ↦ 0) 1 x
  have hsplice : kapSplice α β n = kapCutoffOmega α n x := by
    ext i; cases i using WithTop.recTopCoe with
    | top => simp [β]
    | coe k =>
      rcases lt_or_ge k n with hlt | hle
      · rw [kapSplice_coe_of_lt _ _ _ hlt,
          kapCutoffOmega_of_lt _ _ _ (WithTop.coe_lt_coe.mpr hlt)]
      · rw [kapSplice_coe_of_le _ _ _ hle, kapCutoffOmega_coe_of_le _ _ _ hle]
        exact kapCutoffOmega_coe_of_le (fun _ ↦ 0) 1 x one_le
  let d := n.val - 1
  have hβ_pow : (fun j ↦ (β j) ^ (2 ^ d)) = kapCutoffOmega (fun _ ↦ 0) 1 (x ^ (2 ^ d)) := by
    ext j; cases j using WithTop.recTopCoe with
    | top => simp [β]
    | coe _ =>
      simp only [β, kapCutoffOmega_coe_of_le _ 1 _ one_le, zero_pow (pow_ne_zero _ two_ne_zero)]
  have hconv : KapConverges (fun j ↦ (β j) ^ (2 ^ d)) := by
    rw [hβ_pow]; exact kapConverges_kapCutoffOmega (fun _ ↦ 0) 1 (pow_nonneg hx _)
  have hrec := (kap_kapSplice_eq n hα0 (kapCutoffOmega_nonneg (fun _ _ ↦ le_rfl) hx) hconv).2
  have hkap_pow : kap (fun j ↦ (β j) ^ (2 ^ d)) = x ^ (2 ^ d) := by
    rw [hβ_pow, kap_kapCutoffOmega_eq (fun _ ↦ 0) 1 (pow_nonneg hx _)]; simp [continuedComp_zero]
  have hrpow : (x ^ (2 ^ d)) ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))) = x := by
    rw [← Real.rpow_natCast x (2 ^ d), ← Real.rpow_mul hx, show ((2 ^ d : ℕ) : ℝ) *
      (2 : ℝ) ^ (-(d : ℤ)) = 1 by rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) d,
        ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero], Real.rpow_one]
  rw [hsplice, hkap_pow, hrpow] at hrec; exact hrec.symm

/-! ### 4. Sufficiency of tail suprema and constructive truncation bounds -/

/-- Set of tail values `{α i | n ≤ i}` at ordinal indices `i ≥ (n : OmegaIdx)` (including `ω = ⊤`).
-/
def kapTailSet (α : OmegaIdx → ℝ) (n : ℕ+) : Set ℝ :=
  {x | ∃ i : OmegaIdx, (n : OmegaIdx) ≤ i ∧ x = α i}
theorem kapTailSet_def (α : OmegaIdx → ℝ) (n : ℕ+) :
    kapTailSet α n = {x | ∃ i : OmegaIdx, (n : OmegaIdx) ≤ i ∧ x = α i} := by rfl
@[simp, grind =] theorem mem_kapTailSet_iff {α : OmegaIdx → ℝ} {n : ℕ+} {x : ℝ} :
    x ∈ kapTailSet α n ↔ ∃ i : OmegaIdx, (n : OmegaIdx) ≤ i ∧ x = α i := by
  rw [kapTailSet_def, Set.mem_ofPred_eq]

/-- Every coordinate `α i` with `(n : OmegaIdx) ≤ i` belongs to `kapTailSet α n`. -/
theorem apply_mem_kapTailSet (α : OmegaIdx → ℝ) {n : ℕ+} {i : OmegaIdx}
    (hi : (n : OmegaIdx) ≤ i) : α i ∈ kapTailSet α n := mem_kapTailSet_iff.mpr ⟨i, hi, rfl⟩

/-- The tail value set of `fun _ ↦ c` has least upper bound `c` at every cutoff `n : ℕ+`. -/
theorem isLUB_kapTailSet_const (c : ℝ) (n : ℕ+) : IsLUB (kapTailSet (fun _ ↦ c) n) c := by
  rw [show kapTailSet (fun _ ↦ c) n = {c} by
    ext x; simp only [mem_kapTailSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨n, le_rfl, hx⟩⟩]
  exact isLUB_singleton

private def kapShift (α : OmegaIdx → ℝ) (n : ℕ+) (i : OmegaIdx) : ℝ :=
  match i with
  | ⊤ => α ⊤
  | (j : ℕ+) => α (WithTop.some ⟨j.val + n.val - 1, by
      have hj : 1 ≤ j.val := j.2; have hn : 1 ≤ n.val := n.2; omega⟩)

private lemma kapSplice_kapShift (α : OmegaIdx → ℝ) (n : ℕ+) :
    kapSplice α (kapShift α n) n = α := by
  ext i; cases i using WithTop.recTopCoe with
  | top => rfl
  | coe k =>
    rcases lt_or_ge k n with hlt | hle
    · exact kapSplice_coe_of_lt _ _ _ hlt
    · rw [kapSplice_coe_of_le _ _ _ hle]; dsimp only [kapShift]; congr 2; apply Subtype.ext
      change (k.val - n.val + 1) + n.val - 1 = k.val; have hle' : n.val ≤ k.val := hle; omega

private lemma kapApprox_le_kapCutoff_mul_goldenRatio {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    {n : ℕ+} {B : ℝ} (hB : ∀ i : OmegaIdx, (n : OmegaIdx) ≤ i → α i ≤ B)
    {m : ℕ} (hm : n.val - 1 ≤ m) :
    kapApprox α m ≤ kap (kapCutoff α n
      (B * Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))))) := by
  have hB0 : 0 ≤ B := (hα0 n).trans (hB n le_rfl)
  let d := n.val - 1
  let r := m - d
  have hdom : ∀ i : OmegaIdx, α i ≤ kapSplice α (fun _ ↦ B) n i := fun i ↦ by
    cases i using WithTop.recTopCoe with
    | top => exact hB ⊤ le_top
    | coe k =>
      rcases lt_or_ge k n with hlt | hle
      · rw [kapSplice_coe_of_lt _ _ _ hlt]
      · rw [kapSplice_coe_of_le _ _ _ hle]; exact hB k (WithTop.coe_le_coe.mpr hle)
  have hstep1 : kapApprox α m ≤ kapApprox (kapSplice α (fun _ ↦ B) n) m :=
    kapApprox_mono hα0 hdom m
  conv_rhs at hstep1 => rw [(Nat.add_sub_of_le hm).symm]
  rw [kapApprox_kapSplice_add] at hstep1
  have hconst_r :
      kapApprox (fun _ : OmegaIdx ↦ B ^ (2 ^ d)) r ≤ B ^ (2 ^ d) * Real.goldenRatio := by
    have hmul := kapApprox_const_mul (pow_nonneg hB0 _) (α := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (C := B ^ (2 ^ d)) r
    simp only [mul_one] at hmul; rw [hmul, kapApprox_const_one]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB0 _)
    calc continuedComp Real.sqrt (fun _ ↦ 1) r 1
        ≤ continuedComp Real.sqrt (fun _ ↦ 1) r Real.goldenRatio :=
          continuedComp_mono_right monotoneOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
            (fun _ _ ↦ zero_le_one) zero_le_one Real.one_lt_goldenRatio.le
      _ = Real.goldenRatio := continuedComp_sqrt_const_one_goldenRatio r
  let u : ℝ := B * Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ)))
  rw [kap_kapCutoff_eq α n (mul_nonneg hB0 (Real.rpow_nonneg Real.goldenRatio_pos.le _)),
    show u ^ (2 ^ d) = B ^ (2 ^ d) * Real.goldenRatio by
      dsimp only [u]; rw [mul_pow, rpow_neg_two_pow_pow Real.goldenRatio_pos.le d]]
  exact hstep1.trans (continuedComp_mono_right monotoneOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
    (fun _ _ ↦ pow_nonneg (hα0 _) _) (kapApprox_nonneg (pow_nonneg hB0 _) r) hconst_r)

private lemma exists_kapCutoff_sub_le_kapApprox {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    {n : ℕ+} {B : ℝ} (hB : IsLUB (kapTailSet α n) B) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, n.val ≤ N ∧ ∀ m ≥ N, kap (kapCutoff α n B) - ε ≤ kapApprox α m := by
  have hB0 : 0 ≤ B := (hα0 n).trans (hB.1 (apply_mem_kapTailSet α le_rfl))
  have hex : ∃ x ∈ kapTailSet α n, B - ε < x := by by_contra! hle; linarith [hB.2 hle]
  obtain ⟨_, hmemb, hlt⟩ := hex
  obtain ⟨i₀, hi₀, rfl⟩ := mem_kapTailSet_iff.mp hmemb
  let l : ℝ := max (B - ε) 0; let d := n.val - 1
  have hl0 : 0 ≤ l := le_max_right _ _
  have hl_i₀ : l ≤ α i₀ := max_le hlt.le (hα0 i₀)
  have hsub_le : kap (kapCutoff α n B) - kap (kapCutoff α n l) ≤ ε :=
    (kap_kapCutoff_sub_le (fun i _ ↦ hα0 i) hl0 (max_le (by linarith) hB0)).trans
      (by dsimp only [l]; linarith [le_max_left (B - ε) 0])
  let γ : OmegaIdx → ℝ := fun j ↦ (kapShift α n j) ^ (2 ^ d)
  have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ by
    cases j using WithTop.recTopCoe <;> exact pow_nonneg (hα0 _) _
  have h_outer : ∀ {m : ℕ} (hm : d ≤ m), l ^ (2 ^ d) ≤ kapApprox γ (m - d) →
      kap (kapCutoff α n l) ≤ kapApprox α m := fun {m} hm hγ_le ↦ by
    conv_rhs => rw [← kapSplice_kapShift α n, (Nat.add_sub_of_le hm).symm]
    rw [kapApprox_kapSplice_add, kap_kapCutoff_eq α n hl0]
    exact continuedComp_mono_right monotoneOn_sqrt_Ici_local mapsTo_sqrt_Ici_local
      (fun _ _ ↦ pow_nonneg (hα0 _) _) (pow_nonneg hl0 _) hγ_le
  cases i₀ using WithTop.recTopCoe with
  | top =>
    refine ⟨n.val, le_rfl, fun m hm ↦ ?_⟩
    linarith [h_outer (show d ≤ m by dsimp only [d]; omega)
      ((pow_le_pow_left₀ hl0 hl_i₀ _).trans (le_kapApprox_top hγ0 (m - d)))]
  | coe k₀ =>
    have hnk : n ≤ k₀ := WithTop.coe_le_coe.mp hi₀
    have hnk_val : n.val ≤ k₀.val := hnk
    let j₀ : ℕ+ := ⟨k₀.val - n.val + 1, by omega⟩
    have hshift_eq : kapShift α n j₀ = α k₀ := by
      dsimp only [kapShift]; congr 2; apply Subtype.ext
      change (k₀.val - n.val + 1) + n.val - 1 = k₀.val; omega
    refine ⟨k₀.val, hnk_val, fun m hm ↦ ?_⟩
    have hj_le : j₀.val ≤ m - d := by
      change k₀.val - n.val + 1 ≤ m - (n.val - 1); have hn : 1 ≤ n.val := n.2; omega
    have hγ_le : l ^ (2 ^ d) ≤ kapApprox γ (m - d) :=
      calc l ^ (2 ^ d) ≤ (α k₀) ^ (2 ^ d) := pow_le_pow_left₀ hl0 hl_i₀ _
        _ = γ j₀ := by dsimp only [γ]; rw [hshift_eq]
        _ ≤ kapApprox γ (m - d) := le_kapApprox_coe hγ0 hj_le
    linarith [h_outer (show d ≤ m by dsimp only [d]; omega) hγ_le]

private lemma tendsto_goldenRatio_dyadic_sub_one :
    Tendsto (fun d : ℕ ↦ Real.goldenRatio ^ ((2 : ℝ) ^ (-(d : ℤ))) - 1) atTop (𝓝 0) := by
  have hexp : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (-(d : ℤ))) atTop (𝓝 0) := by
    rw [show (fun d : ℕ ↦ (2 : ℝ) ^ (-(d : ℤ))) = fun d : ℕ ↦ ((2 : ℝ)⁻¹) ^ d by
      ext d; rw [inv_pow, zpow_neg, zpow_natCast]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont_rpow : Continuous (fun t : ℝ ↦ Real.goldenRatio ^ t) := by
    rw [show (fun t : ℝ ↦ Real.goldenRatio ^ t) =
        fun t : ℝ ↦ Real.exp (Real.log Real.goldenRatio * t) by
      ext t; exact Real.rpow_def_of_pos Real.goldenRatio_pos t]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hrpow := hcont_rpow.continuousAt.tendsto.comp hexp
  rw [Function.comp_def, Real.rpow_zero] at hrpow
  simpa only [sub_self] using hrpow.sub_const (1 : ℝ)

/-- Sufficiency of explicit tail suprema for transfinite radical convergence: if `0 ≤ α i` for all
`i` and every tail `kapTailSet α n` admits a least upper bound `M n`, then `kap α`
converges. -/
theorem kapConverges_of_tail_isLUB {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    {M : ℕ+ → ℝ} (hM : ∀ n : ℕ+, IsLUB (kapTailSet α n) (M n)) :
    KapConverges α := by
  have hM0 : ∀ n : ℕ+, 0 ≤ M n := fun n ↦ (hα0 n).trans ((hM n).1 (apply_mem_kapTailSet α le_rfl))
  have hM_le_one : ∀ n : ℕ+, M n ≤ M 1 := fun n ↦ (hM n).mono (hM 1) fun _ hx ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_kapTailSet_iff.mp hx
    exact apply_mem_kapTailSet α ((WithTop.coe_le_coe.mpr one_le).trans hi)
  have herr_lim : Tendsto
      (fun d : ℕ ↦ M 1 * (Real.goldenRatio ^ ((2 : ℝ) ^ (-(d : ℤ))) - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_goldenRatio_dyadic_sub_one.const_mul (M 1)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
  have hδ3 : 0 < δ / 3 := by linarith
  obtain ⟨d, hd⟩ := (herr_lim.eventually (gt_mem_nhds hδ3)).exists
  let n : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
  have hnd : n.val - 1 = d := rfl
  have hφ_ge : 1 ≤ Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))) :=
    Real.one_le_rpow Real.one_lt_goldenRatio.le (by positivity)
  have herr_n : M n * (Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))) - 1) < δ / 3 := by
    rw [hnd] at hφ_ge ⊢
    exact (mul_le_mul_of_nonneg_right (hM_le_one n) (sub_nonneg.mpr hφ_ge)).trans_lt hd
  obtain ⟨N, hNn, hlow⟩ := exists_kapCutoff_sub_le_kapApprox hα0 (hM n) hδ3
  refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  have hbound : ∀ m ≥ N, kap (kapCutoff α n (M n)) - δ / 3 ≤ kapApprox α m ∧
      kapApprox α m ≤ kap (kapCutoff α n (M n)) + δ / 3 := fun m hm ↦ by
    refine ⟨hlow m hm, ?_⟩
    have hup := kapApprox_le_kapCutoff_mul_goldenRatio hα0
      (fun i hi ↦ (hM n).1 (apply_mem_kapTailSet α hi)) (by omega : n.val - 1 ≤ m)
    have hdiff := kap_kapCutoff_sub_le (α := α) (I := n) (fun i _ ↦ hα0 i) (hM0 n)
      (le_mul_of_one_le_right (hM0 n) hφ_ge)
    linarith
  obtain ⟨hl₁, hu₁⟩ := hbound m₁ hm₁
  obtain ⟨hl₂, hu₂⟩ := hbound m₂ hm₂
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Sufficiency of finite-index tail suprema: if `0 ≤ α i` for all `i` and every finite-index tail
`{α k | k ≥ n}` (`k : ℕ+`) has a least upper bound `M n`, then `kap α` converges. -/
theorem kapConverges_of_nat_tail_isLUB {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    {M : ℕ+ → ℝ} (hM : ∀ n : ℕ+, IsLUB {x | ∃ k : ℕ+, n ≤ k ∧ x = α k} (M n)) :
    KapConverges α := by
  refine kapConverges_of_tail_isLUB hα0 (M := fun n ↦ max (M n) (α ⊤)) fun n ↦ ?_
  have hunion : kapTailSet α n = {x | ∃ k : ℕ+, n ≤ k ∧ x = α k} ∪ {α ⊤} := by
    ext x; simp only [mem_kapTailSet_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, ?_⟩
    · cases i using WithTop.recTopCoe with
      | top => exact Or.inr hx
      | coe k => exact Or.inl ⟨k, WithTop.coe_le_coe.mp hi, hx⟩
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, WithTop.coe_le_coe.mpr hk, rfl⟩
      · exact ⟨⊤, le_top, rfl⟩
  rw [hunion]; exact (hM n).union isLUB_singleton

/-- Classical boundedness corollary: every bounded-above nonnegative transfinite sequence
`α : OmegaIdx → ℝ` converges under `kap`. -/
theorem kapConverges_of_bddAbove {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    (hbdd : BddAbove (Set.range α)) : KapConverges α := by
  refine kapConverges_of_tail_isLUB hα0 (M := fun n ↦ sSup (kapTailSet α n)) fun n ↦ ?_
  refine isLUB_csSup ⟨α n, apply_mem_kapTailSet α le_rfl⟩ (hbdd.mono fun _ hx ↦ ?_)
  obtain ⟨i, _, rfl⟩ := mem_kapTailSet_iff.mp hx; exact ⟨i, rfl⟩

/-- Global supremum lower bound: if `0 ≤ α i` for all `i` and `M` is the least upper bound of
`Set.range α`, then `M ≤ kap α`. -/
theorem le_kap_of_isLUB {α : OmegaIdx → ℝ} {M : ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hM : IsLUB (Set.range α) M) : M ≤ kap α := by
  have hc : KapConverges α := kapConverges_of_bddAbove hα0 ⟨M, hM.1⟩
  exact hM.2 (by rintro _ ⟨i, rfl⟩; exact le_kap hα0 hc i)

/-- Finite-index supremum lower bound: if `0 ≤ α i` for all `i : OmegaIdx` and `M` is
the least upper bound of `{α k | k : ℕ+}`, then `M ≤ kap α`. -/
theorem le_kap_of_isLUB_range_pnat {α : OmegaIdx → ℝ} {M : ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (hM : IsLUB {x | ∃ k : ℕ+, x = α k} M) : M ≤ kap α := by
  have hbdd : BddAbove (Set.range α) := by
    refine ⟨max M (α ⊤), ?_⟩
    rintro _ ⟨i, rfl⟩
    cases i using WithTop.recTopCoe with
    | top => exact le_max_right _ _
    | coe k => exact (hM.1 ⟨k, rfl⟩).trans (le_max_left _ _)
  have hc : KapConverges α := kapConverges_of_bddAbove hα0 hbdd
  exact hM.2 (by rintro _ ⟨k, rfl⟩; exact le_kap hα0 hc k)

/-- Depth-`n` constructive lower bound: if `0 ≤ α i` for all `i` and `M n` is the least upper bound
of `kapTailSet α n` for each `n : ℕ+`, then `kap (kapCutoff α n (M n)) ≤ kap α`. -/
theorem kap_kapCutoff_le_kap {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    {M : ℕ+ → ℝ} (hM : ∀ n : ℕ+, IsLUB (kapTailSet α n) (M n)) (n : ℕ+) :
    kap (kapCutoff α n (M n)) ≤ kap α := by
  have hc : KapConverges α := kapConverges_of_tail_isLUB hα0 hM
  by_contra! hlt
  obtain ⟨N, _, hlow⟩ := exists_kapCutoff_sub_le_kapApprox hα0 (hM n)
    (show 0 < (kap (kapCutoff α n (M n)) - kap α) / 2 by linarith)
  linarith [ge_of_tendsto hc.tendsto ((eventually_ge_atTop N).mono hlow)]

/-- Depth-`n` constructive upper bound: if `0 ≤ α i` for all `i` and `M n` is the least upper bound
of `kapTailSet α n` for each `n : ℕ+`, then `kap α` is bounded above by the `n`-cutoff
evaluated at `M n * Real.goldenRatio ^ (2 ^ -(n.val - 1))`. -/
theorem kap_le_kap_kapCutoff_mul_goldenRatio {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    {M : ℕ+ → ℝ} (hM : ∀ n : ℕ+, IsLUB (kapTailSet α n) (M n)) (n : ℕ+) :
    kap α ≤ kap (kapCutoff α n
      (M n * Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))))) := by
  have hc : KapConverges α := kapConverges_of_tail_isLUB hα0 hM
  exact le_of_tendsto hc.tendsto ((eventually_ge_atTop (n.val - 1)).mono fun _ hm ↦
    kapApprox_le_kapCutoff_mul_goldenRatio hα0
      (fun i hi ↦ (hM n).1 (apply_mem_kapTailSet α hi)) hm)

/-- Quantitative truncation error estimate at depth `n`: under tail suprema `M n`, the lower
approximation `kap (kapCutoff α n (M n))` underestimates `kap α` by at most
`M n * (Real.goldenRatio ^ (2 ^ -(n.val - 1)) - 1)`. -/
theorem kap_sub_kapCutoff_le {α : OmegaIdx → ℝ} (hα0 : ∀ i, 0 ≤ α i)
    {M : ℕ+ → ℝ} (hM : ∀ n : ℕ+, IsLUB (kapTailSet α n) (M n)) (n : ℕ+) :
    0 ≤ kap α - kap (kapCutoff α n (M n)) ∧ kap α - kap (kapCutoff α n (M n)) ≤
      M n * (Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))) - 1) := by
  refine ⟨sub_nonneg.mpr (kap_kapCutoff_le_kap hα0 hM n), ?_⟩
  have hM0 : 0 ≤ M n := (hα0 n).trans ((hM n).1 (apply_mem_kapTailSet α le_rfl))
  have hφ_ge : 1 ≤ Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))) :=
    Real.one_le_rpow Real.one_lt_goldenRatio.le (by positivity)
  linarith [kap_le_kap_kapCutoff_mul_goldenRatio hα0 hM n,
    kap_kapCutoff_sub_le (α := α) (I := n) (fun i _ ↦ hα0 i) hM0 (le_mul_of_one_le_right hM0 hφ_ge)]

/-- Counterexample to the unshifted exponent `2 ^ (-n)` in the printed upper-bound lemma: for
`α = fun _ ↦ 1` (with tail suprema `M n = 1`), the unshifted value is strictly below `kap α`. -/
theorem lemma_eight_unrepaired_counterexample (n : ℕ+) :
    IsLUB (kapTailSet (fun _ ↦ (1 : ℝ)) n) 1 ∧
      kap (kapCutoff (fun _ ↦ 1) n (1 * Real.goldenRatio ^ ((2 : ℝ) ^ (-(n.val : ℤ))))) <
        kap (fun _ ↦ 1) := by
  refine ⟨isLUB_kapTailSet_const 1 n, ?_⟩
  rw [one_mul, kap_const_one]; exact kapCutoff_const_one_unrepaired_lt_goldenRatio n

end Papers.arxiv_1907_02700

end
