module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gargate, Michael Gargate, "Involutions
   on Incidence Algebras of Finite Posets", arXiv:1907.06805v1, https://arxiv.org/abs/1907.06805.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.IncidenceInvolution
public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_1907_06805.Posets

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Involutions on Incidence Algebras of Star Posets and Section 2–3 Examples

Formalization of Section 2 preliminaries (chain incidence algebra isomorphisms, matrix form of the
four-element bipartite poset, upper-triangular subalgebra embedding of arbitrary finite posets, and
Slowik's upper-triangular involution characterization and count), Section 3 fiber decompositions and
concrete examples (`UT_2(K)`, the four-element two-branch poset, the four-element bipartite poset,
and odd-length ordinal-sum chain block matrices), and the closed-form involution enumeration
theorems for two-branch and arbitrary finite star posets.

## Main declarations

- **Star-branch polynomial**: `starBranchPoly`, `starBranchPoly_def`, `starBranchPoly_zero`,
  `starBranchPoly_one`, `starBranchPoly_two`.
- **Section 2 chain, matrix-embedding, and Slowik theorems**: `example_chain_ringEquiv`,
  `example_chain_unitsMulEquiv`, `example_bipartite22_matrix_form`,
  `remark_finite_poset_embed_UT`, `remark_finite_poset_embed_UT_range`, `slowik_char_UT`,
  `slowik_char_UT_group`, `slowik_count_UT`, `slowik_count_UT_group`,
  `slowikInvolutionCount_succ_eq_two_mul_starBranchPoly`.
- **Fiber decomposition and Section 3 examples**: `prop_dependent_entry`,
  `prop_dependent_entry_unique`, `prop_independent_fiber`, `prop_independent_fiber_card`,
  `prop_ut_dependent_entry`, `prop_ut_dependent_entry_unique`, `prop_ut_independent_fiber`,
  `prop_ut_independent_fiber_card`, `example_ut2_fiber_same`, `example_ut2_fiber_opp`,
  `example_ut2_involutions`, `example_twoBranch21_matrix_form`, `example_twoBranch21_fiber`,
  `example_bipartite22_fiber`, `example_bipartite22_fiber_const`, `example_bipartite22_fiber_opp`,
  `example_bipartite22_fiber_mixed`, `example_bipartite22_total`,
  `example_odd_chain_block_involutions`, `example_odd_chain_block_involutions_UT`.
- **Star poset involution enumeration**: `twoBranchPoset_involutions_card`,
  `starPoset_involutions_card_prod`, `starPoset_involutions_card`.

## Source correspondence

- `involutionsfiniteposet.tex` (`arXiv:1907.06805v1`):
  - `starBranchPoly`, `starBranchPoly_def`, `starBranchPoly_zero`, `starBranchPoly_one`,
    `starBranchPoly_two`: Star-branch polynomial `P(m)` in Theorems 1.1 and 1.2 and
    Table 2 (`m = 1, 2`).
  - `example_chain_ringEquiv`, `example_chain_unitsMulEquiv`: Section 2 Example 2.1 (chain).
  - `example_bipartite22_matrix_form`: Section 2 Example 2.2 matrix realization.
  - `remark_finite_poset_embed_UT`, `remark_finite_poset_embed_UT_range`: Section 2 Remark 1
    (upper-triangular embedding and shape characterization for finite posets).
  - `slowik_char_UT`, `slowik_char_UT_group`, `slowik_count_UT`, `slowik_count_UT_group`,
    `slowikInvolutionCount_succ_eq_two_mul_starBranchPoly`: Section 2 Theorems 2.3 and 2.4
    (Slowik's upper-triangular involution characterization and count).
  - `prop_dependent_entry`, `prop_dependent_entry_unique`, `prop_independent_fiber`,
    `prop_independent_fiber_card`, `prop_ut_dependent_entry`, `prop_ut_dependent_entry_unique`,
    `prop_ut_independent_fiber`, `prop_ut_independent_fiber_card`: Section 3 Proposition 3.1.
  - `example_ut2_fiber_same`, `example_ut2_fiber_opp`, `example_ut2_involutions`: Section 3
    Example 3.2 (`UT_2(K)`).
  - `example_twoBranch21_matrix_form`, `example_twoBranch21_fiber`: Section 3 Example 3.3
    (four-element two-branch poset).
  - `example_bipartite22_fiber`, `example_bipartite22_total`: Section 3 Example 3.4
    (four-element bipartite poset) and Table 1.
  - `example_odd_chain_block_involutions`, `example_odd_chain_block_involutions_UT`: Section 3
    Example 3.5 (odd-length block upper-triangular matrices).
  - `twoBranchPoset_involutions_card`: Theorem 1.1 (with repaired parity condition `2 ∣ m - p`).
  - `starPoset_involutions_card_prod`, `starPoset_involutions_card`: Theorem 1.2.

## Formalization notes

1. **Theorem 1.1 divisibility condition**: The statement in `arXiv:1907.06805v1` writes
   `2 ∣ n - p` under the summation `1 ≤ p ≤ m`, whereas the branch diagonal has length `m` (as
   used in the proof and in Theorem 1.2). Whenever `n` and `m` have opposite parity, `2 ∣ n - p`
   selects `p` with opposite parity to `m`, producing non-integer binomial arguments and exponents
   (e.g., at `n = 1, m = 2, p = 1`: `(m - p)/2 = 1/2`, `(m + p)/2 = 3/2`, and
   `(m^2 - p^2)/4 = 3/4`), so the printed expression is mathematically ill-formed. Over `𝔽_3`
   (`q = 3`) at `n = 1, m = 2`, the exact involution count in `I(TwoBranchPoset 1 2, 𝔽_3)` is
   `224`, whereas evaluating the printed expression under Lean's truncating `Nat.div` yields `176`
   under integer divisibility `(2 : ℤ) ∣ 1 - p` and `256` under truncated natural-number
   subtraction `2 ∣ (1 - p : ℕ)` (`erratum_t1_counterexample_zmod3`). Replacing `2 ∣ n - p` with
   `2 ∣ m - p` yields `twoBranchPoset_involutions_card`.
2. **Example 3.4 / Table 1 on `Bipartite22Poset`**: Table 1 lists only 6 of the 16 diagonal sign
   assignments `d_A × d_D` (and duplicates `(1, -1) × (1, 1)` on row 5 instead of
   `(1, -1) × (-1, -1)`), omitting the two opposite-block diagonals `(1, 1) × (-1, -1)` and
   `(-1, -1) × (1, 1)` of fiber size `q ^ 4` and the eight remaining mixed diagonals of fiber size
   `q ^ 2`, giving `4 * q ^ 2 + 2` instead of `2 * q ^ 4 + 12 * q ^ 2 + 2`
   (`example_bipartite22_total`, witnessed over `𝔽_3` by `erratum_table1_counterexample_zmod3`
   where `272 ≠ 38`).
3. **Example 3.5 (odd-length block matrices)**: The second summation subscript prints `a` odd
   instead of `b` odd, though the surrounding text and cases `(iii)`–`(iv)` specify `b` odd.
   At `n = 1, m = 3, a = 1`, filtering by `Odd a` spuriously admits the even index `b = 2`,
   yielding non-integer terms `(m - b)/2 = 1/2`, `(m^2 - b^2)/4 = 5/4`, and
   `(n * m ± a * b)/2 = 5/2, 1/2`, so the printed expression is mathematically ill-formed; under
   Lean's truncating `Nat.div` at `q = 3`, it evaluates to `764` rather than the exact count `704`
   (`erratum_odd_chain_block_counterexample_zmod3`). `example_odd_chain_block_involutions` filters
   the inner sum by `Odd b`.
-/

@[expose] public section

namespace Papers.arxiv_1907_06805

open scoped IncidenceInvolution

/-! ### 1. Star-Branch Polynomial `P(m)` -/

/-- The star-branch generating polynomial `P(m)` evaluated at `q`, counting involution extensions
along a chain branch of length `m` for a fixed root sign. -/
def starBranchPoly (m q : ℕ) : ℕ :=
  (∑ p ∈ (Finset.Icc 1 m).filter (fun p ↦ 2 ∣ m - p),
    Nat.choose m ((m - p) / 2) * q ^ ((m ^ 2 - p ^ 2) / 4) *
      (q ^ ((m + p) / 2) + q ^ ((m - p) / 2))) +
  if 2 ∣ m then Nat.choose m (m / 2) * q ^ (m ^ 2 / 4) * q ^ (m / 2) else 0

/-- Definitional unfolding of `starBranchPoly`. -/
theorem starBranchPoly_def (m q : ℕ) :
    starBranchPoly m q =
      (∑ p ∈ (Finset.Icc 1 m).filter (fun p ↦ 2 ∣ m - p),
        Nat.choose m ((m - p) / 2) * q ^ ((m ^ 2 - p ^ 2) / 4) *
          (q ^ ((m + p) / 2) + q ^ ((m - p) / 2))) +
      if 2 ∣ m then Nat.choose m (m / 2) * q ^ (m ^ 2 / 4) * q ^ (m / 2) else 0 := rfl

/-- At `m = 0`, `starBranchPoly 0 q = 1`. -/
@[simp]
theorem starBranchPoly_zero (q : ℕ) : starBranchPoly 0 q = 1 := by
  rw [starBranchPoly_def]
  simp

/-- At `m = 1`, `starBranchPoly 1 q = q + 1`. -/
theorem starBranchPoly_one (q : ℕ) : starBranchPoly 1 q = q + 1 := by
  have hset : (Finset.Icc 1 1).filter (fun p ↦ 2 ∣ 1 - p) = {1} := by decide
  have hndvd : ¬ (2 ∣ 1) := by decide
  rw [starBranchPoly_def, hset, ite_eq_right hndvd]
  simp

/-- At `m = 2`, `starBranchPoly 2 q = 3 * q ^ 2 + 1`. -/
theorem starBranchPoly_two (q : ℕ) : starBranchPoly 2 q = 3 * q ^ 2 + 1 := by
  have hset : (Finset.Icc 1 2).filter (fun p ↦ 2 ∣ 2 - p) = {2} := by decide
  have hdvd : 2 ∣ 2 := by decide
  rw [starBranchPoly_def, hset, ite_eq_left hdvd]
  simp
  ring

/-! ### 2. Section 2 Chain, Matrix-Embedding, and Slowik Theorems -/

/-- Section 2 chain example: canonical ring isomorphism between `IncidenceAlgebra R (Fin n)` and
`Matrix.upperTriangularSubring (Fin n) R`. -/
def example_chain_ringEquiv (n : ℕ) (R : Type*) [Ring R] :
    IncidenceAlgebra R (Fin n) ≃+* Matrix.upperTriangularSubring (Fin n) R :=
  IncidenceAlgebra.chainRingEquiv n R

/-- Section 2 chain group example: canonical group isomorphism between
`(IncidenceAlgebra R (Fin n))ˣ` and `TauCeti.upperTriangularGroup (Fin n) R`. -/
def example_chain_unitsMulEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (IncidenceAlgebra R (Fin n))ˣ ≃* TauCeti.upperTriangularGroup (Fin n) R :=
  IncidenceAlgebra.chainUnitsMulEquiv n R

private def linearExtToUpperTriangularRingHom {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃ Fin N) (he : Monotone e) (R : Type*) [Ring R] :
    IncidenceAlgebra R α →+* Matrix.upperTriangularSubring (Fin N) R where
  toFun f :=
    ⟨Matrix.of fun i j ↦ f (e.symm i) (e.symm j),
      Matrix.mem_upperTriangularSubring.mpr fun i j hji ↦
        f.eq_zero_of_not_le' fun h ↦ by
          have hij : i ≤ j := by
            simpa using he h
          exact (not_le.mpr hji) hij⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  map_mul' f g := by
    apply Subtype.ext
    ext i j
    change (∑ x ∈ Finset.Icc (e.symm i) (e.symm j), f (e.symm i) x * g x (e.symm j)) =
      ∑ k : Fin N, f (e.symm i) (e.symm k) * g (e.symm k) (e.symm j)
    have himg : (∑ x ∈ Finset.Icc (e.symm i) (e.symm j),
          f (e.symm i) x * g x (e.symm j)) =
        ∑ k ∈ Finset.image e (Finset.Icc (e.symm i) (e.symm j)),
          f (e.symm i) (e.symm k) * g (e.symm k) (e.symm j) := by
      rw [Finset.sum_image (g := ⇑e) (fun _ _ _ _ h ↦ e.injective h)]
      simp
    rw [himg]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hnot : ¬ (e.symm i ≤ e.symm k ∧ e.symm k ≤ e.symm j) := by
      intro h
      have hmem := Finset.mem_image_of_mem e (Finset.mem_Icc.mpr h)
      rw [e.apply_symm_apply] at hmem
      exact hk hmem
    rcases not_and_or.mp hnot with hik | hkj
    · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hik f, zero_mul]
    · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hkj g, mul_zero]
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma linearExtToUpperTriangularRingHom_apply {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃ Fin N) (he : Monotone e) (R : Type*) [Ring R]
    (f : IncidenceAlgebra R α) (i j : Fin N) :
    (linearExtToUpperTriangularRingHom e he R f : Matrix (Fin N) (Fin N) R) i j =
      f (e.symm i) (e.symm j) := rfl

private lemma linearExtToUpperTriangularRingHom_injective {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃ Fin N) (he : Monotone e) (R : Type*) [Ring R] :
    Function.Injective (linearExtToUpperTriangularRingHom e he R) := by
  intro f g hfg
  ext a b _
  have h : (linearExtToUpperTriangularRingHom e he R f : Matrix (Fin N) (Fin N) R) (e a) (e b) =
      (linearExtToUpperTriangularRingHom e he R g : Matrix (Fin N) (Fin N) R) (e a) (e b) :=
    congrFun (congrFun (congrArg Subtype.val hfg) (e a)) (e b)
  simpa [linearExtToUpperTriangularRingHom_apply] using h

private lemma bipartite22_equivFin4_monotone : Monotone Bipartite22Poset.equivFin4 := by
  intro a b hab
  cases a <;> cases b <;> revert hab <;> decide

/-- Section 2 Example on `Bipartite22Poset`: explicit matrix characterization of
`IncidenceAlgebra R Bipartite22Poset` inside `Matrix.upperTriangularSubring (Fin 4) R` via the
linear extension `x₁ ↦ 0, x₂ ↦ 1, x₃ ↦ 2, x₄ ↦ 3`, showing that an upper-triangular `4 × 4`
matrix lies in the image if and only if its `(0, 1)` and `(2, 3)` entries vanish. -/
theorem example_bipartite22_matrix_form (R : Type*) [Ring R] :
    ∃ φ : IncidenceAlgebra R Bipartite22Poset →+* Matrix.upperTriangularSubring (Fin 4) R,
      Function.Injective φ ∧
      ∀ M : Matrix.upperTriangularSubring (Fin 4) R,
        (∃ f, φ f = M) ↔
          (M : Matrix (Fin 4) (Fin 4) R) 0 1 = 0 ∧
            (M : Matrix (Fin 4) (Fin 4) R) 2 3 = 0 := by
  let φ := linearExtToUpperTriangularRingHom
    Bipartite22Poset.equivFin4 bipartite22_equivFin4_monotone R
  refine ⟨φ, linearExtToUpperTriangularRingHom_injective _ _ R, fun M ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [φ, linearExtToUpperTriangularRingHom_apply]
      exact f.eq_zero_of_not_le' (by decide)
    · simp only [φ, linearExtToUpperTriangularRingHom_apply]
      exact f.eq_zero_of_not_le' (by decide)
  · rintro ⟨h01, h23⟩
    refine ⟨⟨fun a b ↦ (M : Matrix (Fin 4) (Fin 4) R)
        (Bipartite22Poset.equivFin4 a) (Bipartite22Poset.equivFin4 b),
      fun a b hab ↦ ?_⟩, ?_⟩
    · have hUT : ∀ i j : Fin 4, j < i → (M : Matrix (Fin 4) (Fin 4) R) i j = 0 :=
        Matrix.mem_upperTriangularSubring.mp M.2
      cases a <;> cases b
      all_goals first
        | exact absurd (by decide : _ ≤ _) hab
        | exact h01
        | exact h23
        | exact hUT _ _ (by decide)
    · apply Subtype.ext
      ext i j
      simp [φ, linearExtToUpperTriangularRingHom_apply]

/-- Section 2 Remark 1: for any finite poset `α` and unital ring `R`, choosing a linear extension
yields an injective unital ring homomorphism embedding `IncidenceAlgebra R α` into
`Matrix.upperTriangularSubring (Fin (Fintype.card α)) R`. -/
theorem remark_finite_poset_embed_UT (α : Type*) [Fintype α] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] (R : Type*) [Ring R] :
    ∃ φ : IncidenceAlgebra R α →+* Matrix.upperTriangularSubring (Fin (Fintype.card α)) R,
      Function.Injective φ := by
  let : Fintype (LinearExtension α) := ‹Fintype α›
  let eLin : LinearExtension α ≃o Fin (Fintype.card α) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl).symm
  let e : α ≃ Fin (Fintype.card α) :=
    { toFun := fun a ↦ eLin (toLinearExtension a)
      invFun := fun i ↦ (eLin.symm i : LinearExtension α)
      left_inv := fun a ↦ eLin.symm_apply_apply (toLinearExtension a)
      right_inv := fun i ↦ eLin.apply_symm_apply i }
  have hmono : Monotone e := fun a b hab ↦ eLin.monotone (toLinearExtension.monotone hab)
  exact ⟨linearExtToUpperTriangularRingHom e hmono R,
    linearExtToUpperTriangularRingHom_injective e hmono R⟩

/-- Shape characterization for Section 2 Remark 1: for any linear extension `e : α ≃ Fin N`
(`Monotone e`), the injective unital ring homomorphism
`φ : IncidenceAlgebra R α →+* Matrix.upperTriangularSubring (Fin N) R` has image equal to the
subring of upper-triangular matrices vanishing at all `(i, j)` with `¬ e.symm i ≤ e.symm j`. -/
theorem remark_finite_poset_embed_UT_range {α : Type*} {N : ℕ}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (e : α ≃ Fin N) (he : Monotone e) (R : Type*) [Ring R] :
    ∃ φ : IncidenceAlgebra R α →+* Matrix.upperTriangularSubring (Fin N) R,
      Function.Injective φ ∧
      ∀ M : Matrix.upperTriangularSubring (Fin N) R,
        (∃ f, φ f = M) ↔
          ∀ i j : Fin N, ¬ e.symm i ≤ e.symm j →
            (M : Matrix (Fin N) (Fin N) R) i j = 0 := by
  let φ := linearExtToUpperTriangularRingHom e he R
  refine ⟨φ, linearExtToUpperTriangularRingHom_injective e he R, fun M ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨f, rfl⟩ i j hij
    rw [linearExtToUpperTriangularRingHom_apply]
    exact f.eq_zero_of_not_le' hij
  · intro hshape
    refine ⟨⟨fun a b ↦ (M : Matrix (Fin N) (Fin N) R) (e a) (e b), fun a b hab ↦ ?_⟩, ?_⟩
    · have hnot : ¬ e.symm (e a) ≤ e.symm (e b) := by simpa using hab
      exact hshape (e a) (e b) hnot
    · apply Subtype.ext
      ext i j
      simp [φ, linearExtToUpperTriangularRingHom_apply]

/-- Entrywise characterization of involutions (`g ^ 2 = 1`) in
`Matrix.upperTriangularSubring (Fin n) K` over a field `K` with `(2 : K) ≠ 0`: every diagonal entry
lies in `{1, -1}`, off-diagonal entries between opposite diagonal signs are arbitrary, and
off-diagonal entries `i < j` with equal diagonal signs satisfy the strict-interval recurrence. -/
theorem slowik_char_UT {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (g : Matrix.upperTriangularSubring (Fin n) K) :
    g ^ 2 = 1 ↔
      (∀ i, (g : Matrix (Fin n) (Fin n) K) i i = 1 ∨
        (g : Matrix (Fin n) (Fin n) K) i i = -1) ∧
      ∀ i j, i < j →
        (g : Matrix (Fin n) (Fin n) K) i i = (g : Matrix (Fin n) (Fin n) K) j j →
        (g : Matrix (Fin n) (Fin n) K) i j =
          -(2 * (g : Matrix (Fin n) (Fin n) K) i i)⁻¹ *
            ∑ k ∈ Finset.Ioo i j,
              (g : Matrix (Fin n) (Fin n) K) i k * (g : Matrix (Fin n) (Fin n) K) k j :=
  Matrix.upperTriangular_sq_eq_one_iff h2 g

/-- Entrywise characterization of involutions (`g ^ 2 = 1`) in the upper-triangular group
`TauCeti.upperTriangularGroup (Fin n) K` over a field `K` with `(2 : K) ≠ 0`. -/
theorem slowik_char_UT_group {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (g : TauCeti.upperTriangularGroup (Fin n) K) :
    g ^ 2 = 1 ↔
      (∀ i, (g : GL (Fin n) K) i i = 1 ∨ (g : GL (Fin n) K) i i = -1) ∧
      ∀ i j, i < j →
        (g : GL (Fin n) K) i i = (g : GL (Fin n) K) j j →
        (g : GL (Fin n) K) i j =
          -(2 * (g : GL (Fin n) K) i i)⁻¹ *
            ∑ k ∈ Finset.Ioo i j, (g : GL (Fin n) K) i k * (g : GL (Fin n) K) k j := by
  let M : Matrix.upperTriangularSubring (Fin n) K :=
    ⟨((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K),
      Matrix.mem_upperTriangularSubring.mpr (TauCeti.UpperTriangularGroup.mem_iff.mp g.2)⟩
  have hsq : g ^ 2 = 1 ↔ M ^ 2 = 1 := by
    rw [Subtype.ext_iff, Units.ext_iff, Subtype.ext_iff]
    rfl
  exact hsq.trans (slowik_char_UT h2 M)

/-- Slowik's closed-form count of involutions in `Matrix.upperTriangularSubring (Fin n) K` over a
finite field `K` with `(2 : K) ≠ 0`. -/
theorem slowik_count_UT {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Fintype.card {g : Matrix.upperTriangularSubring (Fin n) K // g ^ 2 = 1} =
      Matrix.slowikInvolutionCount n (Fintype.card K) :=
  Matrix.card_upperTriangular_sq_eq_one n K h2

/-- Slowik's closed-form count of involutions in `TauCeti.upperTriangularGroup (Fin n) K` over a
finite field `K` with `(2 : K) ≠ 0`. -/
theorem slowik_count_UT_group {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Fintype.card {g : TauCeti.upperTriangularGroup (Fin n) K // g ^ 2 = 1} =
      Matrix.slowikInvolutionCount n (Fintype.card K) :=
  Matrix.card_upperTriangularGroup_sq_eq_one n K h2

private lemma oppositeSignPairs_eq_posetOppPairs (α : Type*) [Fintype α] [Preorder α]
    [DecidableLT α] (d : α → Bool) :
    IncidenceAlgebra.oppositeSignPairs α d = posetOppPairs α d := by
  rw [IncidenceAlgebra.oppositeSignPairs_def, posetOppPairs_def]

private def branchOppCount (m : ℕ) (b : Bool) (d : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ d i = false).card *
    (m - (Finset.univ.filter fun i : Fin m ↦ d i = false).card) +
  if b = false then m - (Finset.univ.filter fun i : Fin m ↦ d i = false).card
  else (Finset.univ.filter fun i : Fin m ↦ d i = false).card

private lemma sum_pow_branchOppCount (m : ℕ) (b : Bool) (q : ℕ) :
    (∑ d : Fin m → Bool, q ^ branchOppCount m b d) = starBranchPoly m q := by
  simpa [branchOppCount, starBranchPoly_def] using sum_starBranch_pow_eq m b q

private lemma slowikInvolutionCount_eq_sum_posetOppPairs (n q : ℕ) :
    Matrix.slowikInvolutionCount n q =
      ∑ d : Fin n → Bool, q ^ (posetOppPairs (Fin n) d).card := by
  symm
  simp_rw [card_posetOppPairs_fin]
  rw [Nat.sum_bool_weight_eq_parity_sum n (fun k ↦ q ^ (k * (n - k))),
    Matrix.slowikInvolutionCount_def]
  congr 1
  · by_cases hn : Even n
    · have hdvd : 2 ∣ n := even_iff_two_dvd.mp hn
      rw [ite_eq_left hn, ite_eq_left hn, half_mul_sub_half hdvd]
    · rw [ite_eq_right hn, ite_eq_right hn, zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpIcc, heven⟩ := Finset.mem_filter.mp hp
    have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
    have hdvd : 2 ∣ n - p := even_iff_two_dvd.mp heven
    have hsub1 : n - (n - p) / 2 = (n + p) / 2 := by omega
    have hsub2 : n - (n + p) / 2 = (n - p) / 2 := by omega
    have hquad1 : ((n - p) / 2) * ((n + p) / 2) = (n ^ 2 - p ^ 2) / 4 :=
      mul_sub_eq_sq_sub_sq_div_four hpn hdvd
    have hquad2 : ((n + p) / 2) * ((n - p) / 2) = (n ^ 2 - p ^ 2) / 4 := by
      rw [mul_comm]
      exact hquad1
    rw [hsub1, hsub2, hquad1, hquad2]
    ring

/-- Relation between Slowik's upper-triangular involution count at dimension `m + 1` and the
star-branch polynomial `starBranchPoly m q`:
`slowikInvolutionCount (m + 1) q = 2 * starBranchPoly m q`. -/
theorem slowikInvolutionCount_succ_eq_two_mul_starBranchPoly (m q : ℕ) :
    Matrix.slowikInvolutionCount (m + 1) q = 2 * starBranchPoly m q := by
  rw [slowikInvolutionCount_eq_sum_posetOppPairs]
  let e1 : (StarPoset (fun _ : Fin 1 ↦ m) → Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun d i ↦ d ((starPosetOneOrderIso m).symm i)
      invFun := fun d x ↦ d (starPosetOneOrderIso m x)
      left_inv := fun d ↦ by funext x; simp
      right_inv := fun d ↦ by funext i; simp }
  have h1 :
      (∑ d : StarPoset (fun _ : Fin 1 ↦ m) → Bool,
        q ^ (posetOppPairs (StarPoset (fun _ : Fin 1 ↦ m)) d).card) =
      ∑ d : Fin (m + 1) → Bool, q ^ (posetOppPairs (Fin (m + 1)) d).card := by
    refine Fintype.sum_equiv e1 _ _ fun d ↦ ?_
    have hd : d = (e1 d) ∘ starPosetOneOrderIso m := by
      funext x
      simp [e1]
    conv_lhs => rw [hd]
    rw [card_posetOppPairs_orderIso (starPosetOneOrderIso m) (e1 d)]
  rw [← h1]
  let e2 : (StarPoset (fun _ : Fin 1 ↦ m) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun d ↦ (d .root, fun i ↦ d (.branch 0 i))
      invFun := fun p x ↦ match x with
        | .root => p.1
        | .branch _ i => p.2 i
      left_inv := fun d ↦ by
        funext x
        rcases x with _ | ⟨k, i⟩
        · rfl
        · rw [Fin.eq_zero k]
      right_inv := fun ⟨b, f⟩ ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e2 _
    (fun p ↦ q ^ branchOppCount m p.1 p.2)
    (fun d ↦ by
      rw [card_posetOppPairs_starPoset, Fin.sum_univ_one]
      rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, sum_pow_branchOppCount, sum_pow_branchOppCount,
    two_mul]

/-! ### 3. Section 3 Fiber Proposition and Examples -/

/-- Dependent off-diagonal formula on `IncidenceAlgebra K α` when `(2 : K) ≠ 0`: if `g ^ 2 = 1`,
`x < y`, and `g x x = g y y`, then `g x y` is determined by the intermediate interval
`Finset.Ioo x y`. -/
theorem prop_dependent_entry {K α : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    {g : IncidenceAlgebra K α} (hg : g ^ 2 = 1) {x y : α} (hxy : x < y)
    (hdiag : g x x = g y y) :
    g x y = -(2 * g x x)⁻¹ * ∑ z ∈ Finset.Ioo x y, g x z * g z y :=
  ((IncidenceAlgebra.sq_eq_one_iff h2 g).mp hg).2 x y hxy hdiag

/-- Uniqueness of dependent off-diagonal entries: two involutions agreeing on `(x, x)` and on all
intermediate entries `(x, z)` and `(z, y)` for `z ∈ Finset.Ioo x y` agree at `(x, y)` whenever
`g₁ x x = g₁ y y` and `g₂ x x = g₂ y y`. -/
theorem prop_dependent_entry_unique {K α : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    {g₁ g₂ : IncidenceAlgebra K α} (hg₁ : g₁ ^ 2 = 1) (hg₂ : g₂ ^ 2 = 1)
    {x y : α} (hxy : x < y) (hdiag₁ : g₁ x x = g₁ y y) (hdiag₂ : g₂ x x = g₂ y y)
    (hxx : g₁ x x = g₂ x x)
    (hrowcol : ∀ z ∈ Finset.Ioo x y, g₁ x z = g₂ x z ∧ g₁ z y = g₂ z y) :
    g₁ x y = g₂ x y := by
  rw [prop_dependent_entry h2 hg₁ hxy hdiag₁, prop_dependent_entry h2 hg₂ hxy hdiag₂, hxx]
  congr 1
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨hxz, hzy⟩ := hrowcol z hz
  rw [hxz, hzy]

/-- Explicit bijection between the involution fiber over a diagonal sign assignment `d : α → Bool`
and arbitrary `K`-valuations on `IncidenceAlgebra.oppositeSignPairs α d`. -/
noncomputable def prop_independent_fiber (K α : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (d : α → Bool) :
    {g : IncidenceAlgebra K α // g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} ≃
      (IncidenceAlgebra.oppositeSignPairs α d → K) :=
  IncidenceAlgebra.involutionFiberEquiv K α h2 d

/-- Exact cardinality of the involution fiber over `d : α → Bool` when `K` is finite with
`(2 : K) ≠ 0`. -/
theorem prop_independent_fiber_card (K α : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) [Fintype α] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (d : α → Bool) :
    Fintype.card {g : IncidenceAlgebra K α //
      g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} =
      (Fintype.card K) ^ (IncidenceAlgebra.oppositeSignPairs α d).card :=
  IncidenceAlgebra.card_involution_fiber K α h2 d

/-- Dependent off-diagonal entry formula on `Matrix.upperTriangularSubring (Fin n) K` when
`(2 : K) ≠ 0`: if `g ^ 2 = 1`, `i < j`, and `g i i = g j j`, then `g i j` is determined by
entries in row `i` and column `j` over `Finset.Ioo i j`. -/
theorem prop_ut_dependent_entry {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {g : Matrix.upperTriangularSubring (Fin n) K} (hg : g ^ 2 = 1) {i j : Fin n} (hij : i < j)
    (hdiag : (g : Matrix (Fin n) (Fin n) K) i i = (g : Matrix (Fin n) (Fin n) K) j j) :
    (g : Matrix (Fin n) (Fin n) K) i j =
      -(2 * (g : Matrix (Fin n) (Fin n) K) i i)⁻¹ *
        ∑ k ∈ Finset.Ioo i j,
          (g : Matrix (Fin n) (Fin n) K) i k * (g : Matrix (Fin n) (Fin n) K) k j :=
  ((Matrix.upperTriangular_sq_eq_one_iff h2 g).mp hg).2 i j hij hdiag

/-- Uniqueness of dependent off-diagonal entries in `Matrix.upperTriangularSubring (Fin n) K`. -/
theorem prop_ut_dependent_entry_unique {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {g₁ g₂ : Matrix.upperTriangularSubring (Fin n) K} (hg₁ : g₁ ^ 2 = 1) (hg₂ : g₂ ^ 2 = 1)
    {i j : Fin n} (hij : i < j)
    (hdiag₁ : (g₁ : Matrix (Fin n) (Fin n) K) i i = (g₁ : Matrix (Fin n) (Fin n) K) j j)
    (hdiag₂ : (g₂ : Matrix (Fin n) (Fin n) K) i i = (g₂ : Matrix (Fin n) (Fin n) K) j j)
    (hii : (g₁ : Matrix (Fin n) (Fin n) K) i i = (g₂ : Matrix (Fin n) (Fin n) K) i i)
    (hrowcol : ∀ k ∈ Finset.Ioo i j,
      (g₁ : Matrix (Fin n) (Fin n) K) i k = (g₂ : Matrix (Fin n) (Fin n) K) i k ∧
      (g₁ : Matrix (Fin n) (Fin n) K) k j = (g₂ : Matrix (Fin n) (Fin n) K) k j) :
    (g₁ : Matrix (Fin n) (Fin n) K) i j = (g₂ : Matrix (Fin n) (Fin n) K) i j := by
  rw [prop_ut_dependent_entry h2 hg₁ hij hdiag₁,
    prop_ut_dependent_entry h2 hg₂ hij hdiag₂, hii]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hik, hkj⟩ := hrowcol k hk
  rw [hik, hkj]

/-- Explicit bijection between involutions in `Matrix.upperTriangularSubring (Fin n) K` with
diagonal `d : Fin n → Bool` and arbitrary `K`-valuations on opposite-sign upper-triangular pairs
`(i, j)` (`i < j` and `d i ≠ d j`). -/
noncomputable def prop_ut_independent_fiber (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (d : Fin n → Bool) :
    {M : Matrix.upperTriangularSubring (Fin n) K //
      M ^ 2 = 1 ∧ ∀ i, (M : Matrix (Fin n) (Fin n) K) i i = IncidenceAlgebra.signDiag K d i} ≃
      (IncidenceAlgebra.oppositeSignPairs (Fin n) d → K) :=
  let utEquiv :
      {g : IncidenceAlgebra K (Fin n) //
        g ^ 2 = 1 ∧ ∀ i, g i i = IncidenceAlgebra.signDiag K d i} ≃
      {M : Matrix.upperTriangularSubring (Fin n) K //
        M ^ 2 = 1 ∧
          ∀ i, (M : Matrix (Fin n) (Fin n) K) i i = IncidenceAlgebra.signDiag K d i} :=
    { toFun := fun g ↦ ⟨IncidenceAlgebra.chainRingEquiv n K g.1,
        by rw [← map_pow, g.2.1, map_one],
        fun i ↦ by simpa using g.2.2 i⟩
      invFun := fun M ↦ ⟨(IncidenceAlgebra.chainRingEquiv n K).symm M.1,
        by rw [← map_pow, M.2.1, map_one],
        fun i ↦ by simpa using M.2.2 i⟩
      left_inv := fun g ↦
        Subtype.ext ((IncidenceAlgebra.chainRingEquiv n K).symm_apply_apply g.1)
      right_inv := fun M ↦
        Subtype.ext ((IncidenceAlgebra.chainRingEquiv n K).apply_symm_apply M.1) }
  utEquiv.symm.trans (IncidenceAlgebra.involutionFiberEquiv K (Fin n) h2 d)

/-- Exact cardinality of the involution fiber in `Matrix.upperTriangularSubring (Fin n) K` over
`d : Fin n → Bool` when `K` is finite with `(2 : K) ≠ 0`. -/
theorem prop_ut_independent_fiber_card (n : ℕ) (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] (h2 : (2 : K) ≠ 0) (d : Fin n → Bool) :
    Fintype.card {M : Matrix.upperTriangularSubring (Fin n) K //
      M ^ 2 = 1 ∧ ∀ i, (M : Matrix (Fin n) (Fin n) K) i i = IncidenceAlgebra.signDiag K d i} =
      (Fintype.card K) ^ (IncidenceAlgebra.oppositeSignPairs (Fin n) d).card := by
  rw [Fintype.card_congr (prop_ut_independent_fiber n K h2 d), Fintype.card_fun, Fintype.card_coe]

private lemma neg_one_ne_one_of_two_ne_zero {K : Type*} [Ring K] (h2 : (2 : K) ≠ 0) :
    (-1 : K) ≠ 1 := by
  intro h
  have h0 : (-1 : K) + 1 = 0 := neg_add_cancel 1
  rw [h, one_add_one_eq_two] at h0
  exact h2 h0

private def ut2FiberEquiv {K : Type*} [Field K] (d : Fin 2 → Bool) :
    {g : IncidenceAlgebra K (Fin 2) //
      g ^ 2 = 1 ∧ ∀ i, g i i = IncidenceAlgebra.signDiag K d i} ≃
    {M : Matrix.upperTriangularSubring (Fin 2) K //
      M ^ 2 = 1 ∧ M.1 0 0 = IncidenceAlgebra.signDiag K d 0 ∧
        M.1 1 1 = IncidenceAlgebra.signDiag K d 1} where
  toFun g := ⟨IncidenceAlgebra.chainRingEquiv 2 K g.1,
    by rw [← map_pow, g.2.1, map_one],
    by simpa using g.2.2 0,
    by simpa using g.2.2 1⟩
  invFun M := ⟨(IncidenceAlgebra.chainRingEquiv 2 K).symm M.1,
    by rw [← map_pow, M.2.1, map_one],
    fun i ↦ by fin_cases i <;> simp [M.2.2.1, M.2.2.2]⟩
  left_inv g := Subtype.ext ((IncidenceAlgebra.chainRingEquiv 2 K).symm_apply_apply g.1)
  right_inv M := Subtype.ext ((IncidenceAlgebra.chainRingEquiv 2 K).apply_symm_apply M.1)

/-- Section 3 `UT_2(K)` same-sign diagonal fiber: for `s ∈ {1, -1}`, there is a unique involution
in `Matrix.upperTriangularSubring (Fin 2) K` with diagonal `(s, s)`. -/
theorem example_ut2_fiber_same {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {s : K} (hs : s = 1 ∨ s = -1) :
    Fintype.card {M : Matrix.upperTriangularSubring (Fin 2) K //
      M ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) K) 0 0 = s ∧
        (M : Matrix (Fin 2) (Fin 2) K) 1 1 = s} = 1 := by
  let b : Bool := decide (s = 1)
  let d : Fin 2 → Bool := fun _ ↦ b
  have hsd : ∀ i : Fin 2, IncidenceAlgebra.signDiag K d i = s := by
    intro i
    rcases hs with rfl | rfl
    · simp [d, b]
    · simp [d, b, neg_one_ne_one_of_two_ne_zero h2]
  have hopp : IncidenceAlgebra.oppositeSignPairs (Fin 2) d = ∅ := by
    ext ⟨i, j⟩
    simp [d]
  have hcongr :
      {M : Matrix.upperTriangularSubring (Fin 2) K //
        M ^ 2 = 1 ∧ M.1 0 0 = IncidenceAlgebra.signDiag K d 0 ∧
          M.1 1 1 = IncidenceAlgebra.signDiag K d 1} ≃
      {M : Matrix.upperTriangularSubring (Fin 2) K //
        M ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) K) 0 0 = s ∧
          (M : Matrix (Fin 2) (Fin 2) K) 1 1 = s} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp only [hsd]
  refine (Fintype.card_congr ((ut2FiberEquiv d).trans hcongr)).symm.trans ?_
  rw [Fintype.card_congr (IncidenceAlgebra.involutionFiberEquiv K (Fin 2) h2 d), Fintype.card_fun,
    Fintype.card_coe, hopp, Finset.card_empty, pow_zero]

/-- Section 3 `UT_2(K)` opposite-sign diagonal fiber: for `s ∈ {1, -1}`, there are
`Fintype.card K` involutions in `Matrix.upperTriangularSubring (Fin 2) K` with diagonal `(s, -s)`.
-/
theorem example_ut2_fiber_opp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {s : K} (hs : s = 1 ∨ s = -1) :
    Fintype.card {M : Matrix.upperTriangularSubring (Fin 2) K //
      M ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) K) 0 0 = s ∧
        (M : Matrix (Fin 2) (Fin 2) K) 1 1 = -s} = Fintype.card K := by
  let b : Bool := decide (s = 1)
  let d : Fin 2 → Bool := ![b, !b]
  have hs0 : IncidenceAlgebra.signDiag K d 0 = s := by
    rcases hs with rfl | rfl
    · simp [d, b]
    · simp [d, b, neg_one_ne_one_of_two_ne_zero h2]
  have hs1 : IncidenceAlgebra.signDiag K d 1 = -s := by
    rcases hs with rfl | rfl
    · simp [d, b]
    · simp [d, b, neg_one_ne_one_of_two_ne_zero h2]
  have hopp : IncidenceAlgebra.oppositeSignPairs (Fin 2) d = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [d]
  have hcongr :
      {M : Matrix.upperTriangularSubring (Fin 2) K //
        M ^ 2 = 1 ∧ M.1 0 0 = IncidenceAlgebra.signDiag K d 0 ∧
          M.1 1 1 = IncidenceAlgebra.signDiag K d 1} ≃
      {M : Matrix.upperTriangularSubring (Fin 2) K //
        M ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) K) 0 0 = s ∧
          (M : Matrix (Fin 2) (Fin 2) K) 1 1 = -s} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp only [hs0, hs1]
  refine (Fintype.card_congr ((ut2FiberEquiv d).trans hcongr)).symm.trans ?_
  rw [Fintype.card_congr (IncidenceAlgebra.involutionFiberEquiv K (Fin 2) h2 d), Fintype.card_fun,
    Fintype.card_coe, hopp, Finset.card_singleton, pow_one]

/-- Section 3 `UT_2(K)` total involution count: `2 + 2 * Fintype.card K`. -/
theorem example_ut2_involutions {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    Fintype.card {M : Matrix.upperTriangularSubring (Fin 2) K // M ^ 2 = 1} =
      2 + 2 * Fintype.card K := by
  rw [slowik_count_UT h2 2,
    show (2 : ℕ) = 1 + 1 from rfl,
    slowikInvolutionCount_succ_eq_two_mul_starBranchPoly 1,
    starBranchPoly_one]
  ring

private def twoBranch21EquivFin4 : TwoBranchPoset 2 1 ≃ Fin 4 where
  toFun
    | .root => 0
    | .branch ⟨0, _⟩ ⟨0, _⟩ => 1
    | .branch ⟨0, _⟩ ⟨1, _⟩ => 2
    | .branch ⟨1, _⟩ ⟨0, _⟩ => 3
  invFun
    | ⟨0, _⟩ => twoBranchRoot
    | ⟨1, _⟩ => twoBranchLeft 0
    | ⟨2, _⟩ => twoBranchLeft 1
    | ⟨3, _⟩ => twoBranchRight 0
  left_inv x := by
    rcases x with _ | ⟨k, i⟩
    · rfl
    · fin_cases k <;> fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k <;> [rfl; rfl; rfl; rfl; omega]

private lemma twoBranch21EquivFin4_monotone : Monotone twoBranch21EquivFin4 := by
  intro a b hab
  rcases a with _ | ⟨k, i⟩ <;> rcases b with _ | ⟨k', j⟩
  · simp [twoBranch21EquivFin4]
  · fin_cases k' <;> fin_cases j <;> simp [twoBranch21EquivFin4]
  · exact False.elim (StarPoset.not_branch_le_root k i hab)
  · rcases hab with ⟨rfl, hij⟩
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [twoBranch21EquivFin4]

/-- Section 3 four-element two-branch poset matrix form: embedding
`IncidenceAlgebra R (TwoBranchPoset 2 1)` into `Matrix.upperTriangularSubring (Fin 4) R` via the
linear extension `x₀ ↦ 0, x₁ ↦ 1, x₂ ↦ 2, x₃ ↦ 3`, an upper-triangular `4 × 4` matrix lies in
the image if and only if its `(1, 3)` and `(2, 3)` entries vanish. -/
theorem example_twoBranch21_matrix_form (R : Type*) [Ring R] :
    ∃ φ : IncidenceAlgebra R (TwoBranchPoset 2 1) →+* Matrix.upperTriangularSubring (Fin 4) R,
      Function.Injective φ ∧
      ∀ M : Matrix.upperTriangularSubring (Fin 4) R,
        (∃ f, φ f = M) ↔
          (M : Matrix (Fin 4) (Fin 4) R) 1 3 = 0 ∧
            (M : Matrix (Fin 4) (Fin 4) R) 2 3 = 0 := by
  let φ := linearExtToUpperTriangularRingHom
    twoBranch21EquivFin4 twoBranch21EquivFin4_monotone R
  refine ⟨φ, linearExtToUpperTriangularRingHom_injective _ _ R, fun M ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    refine ⟨f.eq_zero_of_not_le' ?_, f.eq_zero_of_not_le' ?_⟩
    · change ¬ twoBranchLeft (m := 1) 0 ≤ twoBranchRight 0
      exact not_twoBranchLeft_le_twoBranchRight 0 0
    · change ¬ twoBranchLeft (m := 1) 1 ≤ twoBranchRight 0
      exact not_twoBranchLeft_le_twoBranchRight 1 0
  · rintro ⟨h13, h23⟩
    refine ⟨⟨fun a b ↦ (M : Matrix (Fin 4) (Fin 4) R)
        (twoBranch21EquivFin4 a) (twoBranch21EquivFin4 b), fun a b hab ↦ ?_⟩, ?_⟩
    · have hUT : ∀ i j : Fin 4, j < i → (M : Matrix (Fin 4) (Fin 4) R) i j = 0 :=
        Matrix.mem_upperTriangularSubring.mp M.2
      obtain ⟨ia, rfl⟩ := twoBranch21EquivFin4.symm.surjective a
      obtain ⟨ib, rfl⟩ := twoBranch21EquivFin4.symm.surjective b
      fin_cases ia <;> fin_cases ib <;> simp only [Equiv.apply_symm_apply]
      all_goals first
        | exact absurd (by decide : _ ≤ _) hab
        | exact h13
        | exact h23
        | exact hUT _ _ (by decide)
    · apply Subtype.ext
      ext i j
      simp [φ, linearExtToUpperTriangularRingHom_apply]

/-- Canonical Boolean diagonal `(1, 1, -1, -1)` on `TwoBranchPoset 2 1`. -/
def twoBranch21Diag : TwoBranchPoset 2 1 → Bool
  | .root => true
  | .branch ⟨0, _⟩ ⟨0, _⟩ => true
  | .branch ⟨0, _⟩ ⟨1, _⟩ => false
  | .branch ⟨1, _⟩ _ => false

/-- Section 3 four-element two-branch poset example: for `TwoBranchPoset 2 1` with diagonal
`(1, 1, -1, -1)`, the involution fiber has cardinality `(Fintype.card K) ^ 3`. -/
theorem example_twoBranch21_fiber {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (d : TwoBranchPoset 2 1 → Bool)
    (hd0 : d twoBranchRoot = true) (hd1 : d (twoBranchLeft 0) = true)
    (hd2 : d (twoBranchLeft 1) = false) (hd3 : d (twoBranchRight 0) = false) :
    Fintype.card {g : IncidenceAlgebra K (TwoBranchPoset 2 1) //
      g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} = (Fintype.card K) ^ 3 := by
  rw [IncidenceAlgebra.card_involution_fiber K (TwoBranchPoset 2 1) h2 d,
    oppositeSignPairs_eq_posetOppPairs, card_posetOppPairs_twoBranchPoset]
  have hL : (Finset.univ.filter fun i : Fin 2 ↦ d (twoBranchLeft i) = false) = {1} := by
    ext i
    fin_cases i <;> simp [hd1, hd2]
  have hR : (Finset.univ.filter fun j : Fin 1 ↦ d (twoBranchRight j) = false) = {0} := by
    ext j
    fin_cases j
    simp [hd3]
  rw [hL, hR, hd0]
  norm_num

/-- Section 3 four-element bipartite poset fiber formula: for any diagonal sign assignment
`d : Bipartite22Poset → Bool`, the involution fiber has cardinality `1` when all four signs agree,
`(Fintype.card K) ^ 4` when the two minimal elements share one sign and the two maximal elements
share the opposite sign, and `(Fintype.card K) ^ 2` on all remaining twelve mixed diagonals. -/
theorem example_bipartite22_fiber {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (d : Bipartite22Poset → Bool) :
    Fintype.card {g : IncidenceAlgebra K Bipartite22Poset //
      g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} =
      if d .x1 = d .x2 ∧ d .x3 = d .x4 then
        if d .x1 = d .x3 then 1 else (Fintype.card K) ^ 4
      else (Fintype.card K) ^ 2 := by
  rw [IncidenceAlgebra.card_involution_fiber K Bipartite22Poset h2 d,
    oppositeSignPairs_eq_posetOppPairs, card_posetOppPairs_bipartite22Poset]
  cases h1 : d .x1 <;> cases h2' : d .x2 <;> cases h3 : d .x3 <;> cases h4 : d .x4 <;> simp

/-- Specialization of `example_bipartite22_fiber` to constant diagonals `(1, 1)/(1, 1)` and
`(-1, -1)/(-1, -1)`. -/
theorem example_bipartite22_fiber_const {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (d : Bipartite22Poset → Bool) (b : Bool)
    (h1 : d .x1 = b) (h2' : d .x2 = b) (h3 : d .x3 = b) (h4 : d .x4 = b) :
    Fintype.card {g : IncidenceAlgebra K Bipartite22Poset //
      g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} = 1 := by
  rw [example_bipartite22_fiber h2 d]
  simp [h1, h2', h3, h4]

/-- Specialization of `example_bipartite22_fiber` to opposite-block diagonals `(1, 1)/(-1, -1)`
and `(-1, -1)/(1, 1)`. -/
theorem example_bipartite22_fiber_opp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (d : Bipartite22Poset → Bool) (b : Bool)
    (h1 : d .x1 = b) (h2' : d .x2 = b) (h3 : d .x3 = !b) (h4 : d .x4 = !b) :
    Fintype.card {g : IncidenceAlgebra K Bipartite22Poset //
      g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} = (Fintype.card K) ^ 4 := by
  rw [example_bipartite22_fiber h2 d]
  cases b <;> simp [h1, h2', h3, h4]

/-- Specialization of `example_bipartite22_fiber` to all twelve mixed diagonals (including
`(1, -1)/(1, 1)`, `(-1, 1)/(1, 1)`, `(1, -1)/(-1, -1)`, and `(-1, 1)/(-1, -1)`). -/
theorem example_bipartite22_fiber_mixed {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (d : Bipartite22Poset → Bool)
    (hmix : d .x1 ≠ d .x2 ∨ d .x3 ≠ d .x4) :
    Fintype.card {g : IncidenceAlgebra K Bipartite22Poset //
      g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} = (Fintype.card K) ^ 2 := by
  rw [example_bipartite22_fiber h2 d]
  rcases hmix with h12 | h34
  · simp [h12]
  · simp [h34]

/-- Section 3 four-element bipartite poset total involution count:
`2 * q ^ 4 + 12 * q ^ 2 + 2` where `q = Fintype.card K`. -/
theorem example_bipartite22_total {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    Fintype.card {g : IncidenceAlgebra K Bipartite22Poset // g ^ 2 = 1} =
      2 * (Fintype.card K) ^ 4 + 12 * (Fintype.card K) ^ 2 + 2 := by
  rw [IncidenceAlgebra.card_involution_eq_sum_bool K Bipartite22Poset h2]
  let e : (Bipartite22Poset → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun d ↦ (d .x1, d .x2, d .x3, d .x4)
      invFun := fun t x ↦ match x with
        | .x1 => t.1 | .x2 => t.2.1 | .x3 => t.2.2.1 | .x4 => t.2.2.2
      left_inv := fun d ↦ by funext x; cases x <;> rfl
      right_inv := fun ⟨b1, b2, b3, b4⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _
    (fun t ↦ (Fintype.card K) ^
      ((if t.1 ≠ t.2.2.1 then 1 else 0) + (if t.1 ≠ t.2.2.2 then 1 else 0) +
       (if t.2.1 ≠ t.2.2.1 then 1 else 0) + (if t.2.1 ≠ t.2.2.2 then 1 else 0)))
    (fun d ↦ by
      rw [oppositeSignPairs_eq_posetOppPairs, card_posetOppPairs_bipartite22Poset]
      rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ne_eq, Bool.true_eq_false,
    Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
    add_zero, zero_add, pow_zero]
  ring

private def orderIsoIncidenceRingEquiv {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [PartialOrder β] [LocallyFiniteOrder β] (e : α ≃o β) (R : Type*) [Ring R] :
    IncidenceAlgebra R α ≃+* IncidenceAlgebra R β where
  toFun f :=
    ⟨fun b₁ b₂ ↦ f (e.symm b₁) (e.symm b₂), fun b₁ b₂ h ↦
      f.eq_zero_of_not_le' fun h' ↦ h (e.symm.le_iff_le.mp h')⟩
  invFun g :=
    ⟨fun a₁ a₂ ↦ g (e a₁) (e a₂), fun a₁ a₂ h ↦
      g.eq_zero_of_not_le' fun h' ↦ h (e.le_iff_le.mp h')⟩
  left_inv f := by
    ext a₁ a₂ _
    simp
  right_inv g := by
    ext b₁ b₂ _
    simp
  map_mul' f g := by
    ext b₁ b₂ _
    have hL : (f * g) (e.symm b₁) (e.symm b₂) =
        ∑ x ∈ Finset.Icc (e.symm b₁) (e.symm b₂), f (e.symm b₁) x * g x (e.symm b₂) :=
      IncidenceAlgebra.mul_apply f g (e.symm b₁) (e.symm b₂)
    change (f * g) (e.symm b₁) (e.symm b₂) =
      ∑ y ∈ Finset.Icc b₁ b₂, f (e.symm b₁) (e.symm y) * g (e.symm y) (e.symm b₂)
    rw [hL]
    symm
    refine Finset.sum_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_Icc] at hy ⊢
      exact ⟨e.symm.monotone hy.1, e.symm.monotone hy.2⟩
    · intro y₁ _ y₂ _ h
      exact e.symm.injective h
    · intro x hx
      rw [Finset.mem_Icc] at hx
      exact ⟨e x, Finset.mem_Icc.mpr ⟨by simpa using e.monotone hx.1,
        by simpa using e.monotone hx.2⟩, e.symm_apply_apply x⟩
    · intro _ _
      rfl
  map_add' _ _ := rfl

private lemma filter_icc_sub_even_eq_odd (n : ℕ) (hn : Odd n) :
    (Finset.Icc 1 n).filter (fun p ↦ 2 ∣ n - p) = (Finset.Icc 1 n).filter Odd := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp1, hpn⟩, ⟨k, hk⟩⟩
    rcases hn with ⟨m, rfl⟩
    refine ⟨⟨hp1, hpn⟩, ⟨m - k, by omega⟩⟩
  · rintro ⟨⟨hp1, hpn⟩, ⟨k, rfl⟩⟩
    rcases hn with ⟨m, rfl⟩
    refine ⟨⟨hp1, hpn⟩, ⟨m - k, by omega⟩⟩

/-- Section 3 odd-length block matrix example on `OrdinalSumChain n m`: for odd `n` and `m`,
counts all involutions in `IncidenceAlgebra K (OrdinalSumChain n m)`. -/
theorem example_odd_chain_block_involutions {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    Fintype.card {g : IncidenceAlgebra K (OrdinalSumChain n m) // g ^ 2 = 1} =
      2 * ∑ a ∈ (Finset.Icc 1 n).filter Odd,
        ∑ b ∈ (Finset.Icc 1 m).filter Odd,
          Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
            (Fintype.card K) ^ ((n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4) *
            ((Fintype.card K) ^ ((n * m + a * b) / 2) +
              (Fintype.card K) ^ ((n * m - a * b) / 2)) := by
  let q := Fintype.card K
  change Fintype.card {g : IncidenceAlgebra K (OrdinalSumChain n m) // g ^ 2 = 1} =
    2 * ∑ a ∈ (Finset.Icc 1 n).filter Odd,
      ∑ b ∈ (Finset.Icc 1 m).filter Odd,
        Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
          q ^ ((n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4) *
          (q ^ ((n * m + a * b) / 2) + q ^ ((n * m - a * b) / 2))
  rw [IncidenceAlgebra.card_involution_eq_sum_bool K (OrdinalSumChain n m) h2]
  let e : (OrdinalSumChain n m → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) :=
    { toFun := fun d ↦ (fun i ↦ d (.lower i), fun j ↦ d (.upper j))
      invFun := fun p x ↦ match x with
        | .lower i => p.1 i
        | .upper j => p.2 j
      left_inv := fun d ↦ by funext x; cases x <;> rfl
      right_inv := fun ⟨d₁, d₂⟩ ↦ rfl }
  let w : ℕ → ℕ → ℕ := fun j k ↦ q ^ (j * (n - j) + k * (m - k) + (j * (m - k) + (n - j) * k))
  rw [Fintype.sum_equiv e _
    (fun p ↦ w (Finset.univ.filter fun i : Fin n ↦ p.1 i = false).card
      (Finset.univ.filter fun j : Fin m ↦ p.2 j = false).card)
    (fun d ↦ by
      rw [oppositeSignPairs_eq_posetOppPairs, card_posetOppPairs_ordinalSumChain]
      rfl)]
  rw [Fintype.sum_prod_type]
  have hndvd_n : ¬ (2 ∣ n) := by rcases hn with ⟨r, rfl⟩; omega
  have hndvd_m : ¬ (2 ∣ m) := by rcases hm with ⟨r, rfl⟩; omega
  have hinner : ∀ j : ℕ,
      (∑ d₂ : Fin m → Bool,
        w j (Finset.univ.filter fun l : Fin m ↦ d₂ l = false).card) =
      ∑ b ∈ (Finset.Icc 1 m).filter Odd,
        Nat.choose m ((m - b) / 2) * (w j ((m - b) / 2) + w j ((m + b) / 2)) := by
    intro j
    rw [sum_fin_bool_eq_parity m (w j), ite_eq_right hndvd_m, add_zero,
      filter_icc_sub_even_eq_odd m hm]
    simp only [smul_eq_mul]
  simp_rw [hinner]
  rw [sum_fin_bool_eq_parity n
    (fun j ↦ ∑ b ∈ (Finset.Icc 1 m).filter Odd,
      Nat.choose m ((m - b) / 2) * (w j ((m - b) / 2) + w j ((m + b) / 2))),
    ite_eq_right hndvd_n, add_zero, filter_icc_sub_even_eq_odd n hn]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp_rw [mul_add, Finset.mul_sum]
  obtain ⟨haIcc, haOdd⟩ := Finset.mem_filter.mp ha
  have han : a ≤ n := (Finset.mem_Icc.mp haIcc).2
  have hda : 2 ∣ n - a := by
    rcases hn with ⟨r, rfl⟩
    rcases haOdd with ⟨s, rfl⟩
    exact ⟨r - s, by omega⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨hbIcc, hbOdd⟩ := Finset.mem_filter.mp hb
  have hbm : b ≤ m := (Finset.mem_Icc.mp hbIcc).2
  have hdb : 2 ∣ m - b := by
    rcases hm with ⟨r, rfl⟩
    rcases hbOdd with ⟨s, rfl⟩
    exact ⟨r - s, by omega⟩
  have hna1 : n - (n - a) / 2 = (n + a) / 2 := by omega
  have hna2 : n - (n + a) / 2 = (n - a) / 2 := by omega
  have hmb1 : m - (m - b) / 2 = (m + b) / 2 := by omega
  have hmb2 : m - (m + b) / 2 = (m - b) / 2 := by omega
  have hqa1 : ((n - a) / 2) * ((n + a) / 2) = (n ^ 2 - a ^ 2) / 4 :=
    mul_sub_eq_sq_sub_sq_div_four han hda
  have hqa2 : ((n + a) / 2) * ((n - a) / 2) = (n ^ 2 - a ^ 2) / 4 := by
    rw [mul_comm]
    exact hqa1
  have hqb1 : ((m - b) / 2) * ((m + b) / 2) = (m ^ 2 - b ^ 2) / 4 :=
    mul_sub_eq_sq_sub_sq_div_four hbm hdb
  have hqb2 : ((m + b) / 2) * ((m - b) / 2) = (m ^ 2 - b ^ 2) / 4 := by
    rw [mul_comm]
    exact hqb1
  have hcopp1 : ((n - a) / 2) * ((m + b) / 2) + ((n + a) / 2) * ((m - b) / 2) =
      (n * m - a * b) / 2 := cross_opp_eq_mul_sub_div_two han hbm hda hdb
  have hcopp2 : ((n + a) / 2) * ((m - b) / 2) + ((n - a) / 2) * ((m + b) / 2) =
      (n * m - a * b) / 2 := by
    rw [add_comm]
    exact hcopp1
  have hcsame1 : ((n - a) / 2) * ((m - b) / 2) + ((n + a) / 2) * ((m + b) / 2) =
      (n * m + a * b) / 2 := cross_same_eq_mul_add_div_two han hbm hda hdb
  have hcsame2 : ((n + a) / 2) * ((m + b) / 2) + ((n - a) / 2) * ((m - b) / 2) =
      (n * m + a * b) / 2 := by
    rw [add_comm]
    exact hcsame1
  have hw11 : w ((n - a) / 2) ((m - b) / 2) =
      q ^ ((n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4 + (n * m - a * b) / 2) := by
    dsimp [w]
    rw [hna1, hmb1, hqa1, hqb1, hcopp1]
  have hw12 : w ((n - a) / 2) ((m + b) / 2) =
      q ^ ((n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4 + (n * m + a * b) / 2) := by
    dsimp [w]
    rw [hna1, hmb2, hqa1, hqb2, hcsame1]
  have hw21 : w ((n + a) / 2) ((m - b) / 2) =
      q ^ ((n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4 + (n * m + a * b) / 2) := by
    dsimp [w]
    rw [hna2, hmb1, hqa2, hqb1, hcsame2]
  have hw22 : w ((n + a) / 2) ((m + b) / 2) =
      q ^ ((n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4 + (n * m - a * b) / 2) := by
    dsimp [w]
    rw [hna2, hmb2, hqa2, hqb2, hcopp2]
  rw [hw11, hw12, hw21, hw22]
  simp only [pow_add]
  ring

/-- Upper-triangular matrix version of `example_odd_chain_block_involutions` in
`Matrix.upperTriangularSubring (Fin (n + m)) K`. -/
theorem example_odd_chain_block_involutions_UT {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (h2 : (2 : K) ≠ 0) {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    Fintype.card {M : Matrix.upperTriangularSubring (Fin (n + m)) K // M ^ 2 = 1} =
      2 * ∑ a ∈ (Finset.Icc 1 n).filter Odd,
        ∑ b ∈ (Finset.Icc 1 m).filter Odd,
          Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
            (Fintype.card K) ^ ((n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4) *
            ((Fintype.card K) ^ ((n * m + a * b) / 2) +
              (Fintype.card K) ^ ((n * m - a * b) / 2)) := by
  let φ : IncidenceAlgebra K (OrdinalSumChain n m) ≃+*
      Matrix.upperTriangularSubring (Fin (n + m)) K :=
    (orderIsoIncidenceRingEquiv (ordinalSumChainOrderIso n m) K).trans
      (IncidenceAlgebra.chainRingEquiv (n + m) K)
  let e : {g : IncidenceAlgebra K (OrdinalSumChain n m) // g ^ 2 = 1} ≃
      {M : Matrix.upperTriangularSubring (Fin (n + m)) K // M ^ 2 = 1} :=
    { toFun := fun g ↦ ⟨φ g.1, by rw [← map_pow, g.2, map_one]⟩
      invFun := fun M ↦ ⟨φ.symm M.1, by rw [← map_pow, M.2, map_one]⟩
      left_inv := fun g ↦ Subtype.ext (φ.symm_apply_apply g.1)
      right_inv := fun M ↦ Subtype.ext (φ.apply_symm_apply M.1) }
  rw [← Fintype.card_congr e]
  exact example_odd_chain_block_involutions h2 hn hm

/-! ### 4. Main Star Poset Involution Theorems -/

/-- Product formula for the number of involutions in `IncidenceAlgebra K (StarPoset m)` over any
finite field `K` with `(2 : K) ≠ 0`. -/
theorem starPoset_involutions_card_prod {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {s : ℕ} (m : Fin s → ℕ) :
    Fintype.card {g : IncidenceAlgebra K (StarPoset m) // g ^ 2 = 1} =
      2 * ∏ k : Fin s, starBranchPoly (m k) (Fintype.card K) := by
  let q := Fintype.card K
  change Fintype.card {g : IncidenceAlgebra K (StarPoset m) // g ^ 2 = 1} =
    2 * ∏ k : Fin s, starBranchPoly (m k) q
  rw [IncidenceAlgebra.card_involution_eq_sum_bool K (StarPoset m) h2]
  let e : (StarPoset m → Bool) ≃ Bool × (∀ k : Fin s, Fin (m k) → Bool) :=
    { toFun := fun d ↦ (d .root, fun k i ↦ d (.branch k i))
      invFun := fun p x ↦ match x with
        | .root => p.1
        | .branch k i => p.2 k i
      left_inv := fun d ↦ by funext x; cases x <;> rfl
      right_inv := fun ⟨b, f⟩ ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e _
    (fun p ↦ ∏ k : Fin s, q ^ branchOppCount (m k) p.1 (p.2 k))
    (fun d ↦ by
      rw [oppositeSignPairs_eq_posetOppPairs, card_posetOppPairs_starPoset,
        Finset.prod_pow_eq_pow_sum]
      rfl)]
  rw [Fintype.sum_prod_type]
  have hbranch : ∀ b : Bool,
      (∑ f : (∀ k : Fin s, Fin (m k) → Bool),
        ∏ k : Fin s, q ^ branchOppCount (m k) b (f k)) =
      ∏ k : Fin s, starBranchPoly (m k) q := by
    intro b
    rw [← Fintype.prod_sum (fun k (d : Fin (m k) → Bool) ↦ q ^ branchOppCount (m k) b d)]
    refine Finset.prod_congr rfl fun k _ ↦ sum_pow_branchOppCount (m k) b q
  simp_rw [hbranch, Fintype.sum_bool, two_mul]

/-- Closed-form involution count in `IncidenceAlgebra K (StarPoset m)` when `0 < s`, factoring out
Slowik's upper-triangular involution count on the first branch `m 0 + 1`. -/
theorem starPoset_involutions_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {s : ℕ} (hs : 0 < s) (m : Fin s → ℕ) :
    Fintype.card {g : IncidenceAlgebra K (StarPoset m) // g ^ 2 = 1} =
      Matrix.slowikInvolutionCount (m ⟨0, hs⟩ + 1) (Fintype.card K) *
        ∏ k ∈ Finset.univ.erase ⟨0, hs⟩, starBranchPoly (m k) (Fintype.card K) := by
  rw [starPoset_involutions_card_prod h2 m,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ starBranchPoly (m k) (Fintype.card K))
      (Finset.mem_univ ⟨0, hs⟩),
    ← mul_assoc, ← slowikInvolutionCount_succ_eq_two_mul_starBranchPoly]

/-- Closed-form involution count for the two-branch star poset `TwoBranchPoset n m` over any
finite field `K` with `(2 : K) ≠ 0` (repaired parity condition `2 ∣ m - p`). -/
theorem twoBranchPoset_involutions_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n m : ℕ) :
    Fintype.card {g : IncidenceAlgebra K (TwoBranchPoset n m) // g ^ 2 = 1} =
      Matrix.slowikInvolutionCount (n + 1) (Fintype.card K) *
        starBranchPoly m (Fintype.card K) := by
  have h := starPoset_involutions_card h2 (by decide : 0 < 2) ![n, m]
  have herase : (Finset.univ : Finset (Fin 2)).erase ⟨0, by decide⟩ = {⟨1, by decide⟩} := by
    decide
  rw [herase, Finset.prod_singleton] at h
  exact h

/-! ### 5. Concrete Verification and Discrepancy Counterexample Witnesses -/

/-- Exact involution count `224` for `TwoBranchPoset 1 2` over `𝔽_3` (`q = 3`). Because the
printed `2 ∣ n - p` filter selects `p = 1` with non-integer terms `(2 - 1)/2 = 1/2`,
`(2 + 1)/2 = 3/2`, and `(2^2 - 1^2)/4 = 3/4`, the printed formula is mathematically ill-formed;
evaluating it via Lean's truncating `Nat.div` gives `176` under integer divisibility
`(2 : ℤ) ∣ 1 - p` and `256` under truncated natural-number subtraction `2 ∣ (1 - p : ℕ)`. -/
theorem erratum_t1_counterexample_zmod3 :
    Fintype.card {g : IncidenceAlgebra (ZMod 3) (TwoBranchPoset 1 2) // g ^ 2 = 1} = 224 ∧
      Matrix.slowikInvolutionCount (1 + 1) 3 *
        ((∑ p ∈ (Finset.Icc 1 2).filter (fun p : ℕ ↦ (2 : ℤ) ∣ (1 : ℤ) - (p : ℤ)),
          Nat.choose 2 ((2 - p) / 2) * 3 ^ ((2 ^ 2 - p ^ 2) / 4) *
            (3 ^ ((2 + p) / 2) + 3 ^ ((2 - p) / 2))) +
          Nat.choose 2 (2 / 2) * 3 ^ (2 ^ 2 / 4) * 3 ^ (2 / 2)) = 176 ∧
      Matrix.slowikInvolutionCount (1 + 1) 3 *
        ((∑ p ∈ (Finset.Icc 1 2).filter (fun p : ℕ ↦ 2 ∣ 1 - p),
          Nat.choose 2 ((2 - p) / 2) * 3 ^ ((2 ^ 2 - p ^ 2) / 4) *
            (3 ^ ((2 + p) / 2) + 3 ^ ((2 - p) / 2))) +
          Nat.choose 2 (2 / 2) * 3 ^ (2 ^ 2 / 4) * 3 ^ (2 / 2)) = 256 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, by decide, by decide⟩
  rw [twoBranchPoset_involutions_card h2 1 2, ZMod.card 3]
  decide

/-- Exact involution count `272` for `Bipartite22Poset` over `𝔽_3` (`q = 3`), contrasting with
`4 * 3 ^ 2 + 2 = 38`. -/
theorem erratum_table1_counterexample_zmod3 :
    Fintype.card {g : IncidenceAlgebra (ZMod 3) Bipartite22Poset // g ^ 2 = 1} = 272 ∧
      4 * 3 ^ 2 + 2 = 38 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, by decide⟩
  rw [example_bipartite22_total h2, ZMod.card 3]
  decide

/-- Exact involution count `704` for `UT_4(𝔽_3)` (`n = 1`, `m = 3`, `q = 3`). Replacing `Odd b`
with `Odd a` in the second summation of Example 3.5 spuriously admits `b = 2`, whose printed terms
`(3 - 2)/2 = 1/2`, `(3^2 - 2^2)/4 = 5/4`, and `(3 ± 2)/2 = 5/2, 1/2` are non-integers; evaluating
that printed expression via Lean's truncating `Nat.div` yields `764`. -/
theorem erratum_odd_chain_block_counterexample_zmod3 :
    Fintype.card {M : Matrix.upperTriangularSubring (Fin (1 + 3)) (ZMod 3) // M ^ 2 = 1} = 704 ∧
      (2 * ∑ a ∈ (Finset.Icc 1 1).filter Odd,
        ∑ b ∈ (Finset.Icc 1 3).filter (fun _ ↦ Odd a),
          Nat.choose 1 ((1 - a) / 2) * Nat.choose 3 ((3 - b) / 2) *
            3 ^ ((1 ^ 2 - a ^ 2) / 4 + (3 ^ 2 - b ^ 2) / 4) *
            (3 ^ ((1 * 3 + a * b) / 2) + 3 ^ ((1 * 3 - a * b) / 2))) = 764 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, by decide⟩
  rw [example_odd_chain_block_involutions_UT h2 (by decide) (by decide), ZMod.card 3]
  decide

end Papers.arxiv_1907_06805
