module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, "Novel Approach to
   Infinite Products Using Multiplicative Modulus Function", arXiv:1912.03410 (v1),
   https://arxiv.org/abs/1912.03410v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1912_03410.ConvergenceTests
public import Papers.arxiv_1912_03410.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multiplicative Matrix Actions and Power Products

This module formalizes Sections 6 and 7 of C. Ganesa Moorthy, *Novel Approach to Infinite
Products Using Multiplicative Modulus Function* (`arXiv:1912.03410v1`):

- Multiplicative action `A * x` of a real `m × n` matrix `A` on positive vectors `x ∈ (0, ∞)^n`,
  together with all five algebraic identities relating matrix addition, matrix multiplication,
  and coordinatewise vector multiplication.
- Infinite-matrix Toeplitz-type multiplicative summability theorem for double sequences
  `(a_{m,n})` with uniformly bounded row sums and columns tending to `0`.
- Formal power products `∏_{n=0}^∞ a_n^{x^n}`, convergence on `[-1, 1)` under the Abel
  `m`-absolute condition and for strictly increasing sequences tending to `1`, and `n`-th root
  asymptotics for Cauchy products of convergent infinite products.

## Main declarations

- `Papers.arxiv_1912_03410.mulMatrixAction`,
  `Papers.arxiv_1912_03410.posMulMatrixAction`: multiplicative action of real matrices on
  vectors in `(0, ∞)^n`.
- `Papers.arxiv_1912_03410.mulMatrixAction_mul`,
  `Papers.arxiv_1912_03410.mulMatrixAction_mulMatrix`,
  `Papers.arxiv_1912_03410.add_mulMatrixAction_mulMatrix`,
  `Papers.arxiv_1912_03410.add_mulMatrixAction`,
  `Papers.arxiv_1912_03410.mulMatrixAction_add`: the five multiplicative matrix identities.
- `Papers.arxiv_1912_03410.tendsto_toeplitz_prod_one`,
  `Papers.arxiv_1912_03410.tendsto_toeplitz_prod_div`: Toeplitz-type multiplicative matrix
  summability theorems.
- `Papers.arxiv_1912_03410.powerProdTerm`: `n`-th term `a_n^{x^n}` of a formal power product.
- `Papers.arxiv_1912_03410.seqMultipliable_powerProd_of_mAbs`,
  `Papers.arxiv_1912_03410.seqMultipliable_powerProd_of_strictMono`: convergence of power
  products on `[-1, 1)`.
- `Papers.arxiv_1912_03410.cauchyProdTerm`, `Papers.arxiv_1912_03410.cauchy_prod_roots`:
  Cauchy product factors and `n`-th root limits `A_n^{1/n} → 1`, `B_n^{1/n} → 1`,
  `C_n^{1/n} → A * B`, and `c_n^{1/n} → 1`.

## Source correspondence

- `main.tex`, Section 6 (multiplicative matrix equations and
  Proposition 6.1) and Section 7 (Definition 7.1, Theorem 7.3, Corollary 7.4, Theorem 7.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1912_03410

open Filter Finset
open scoped Topology

/-! ### Section 6: Matrices and Multiplicability -/

/-- Multiplicative action `(A * x)_i = ∏_{j} x_j^{A_{i,j}}` of a real `m × n` matrix `A` on
`x : Fin n → ℝ`. -/
@[expose] noncomputable def mulMatrixAction {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∏ j : Fin n, x j ^ A i j

lemma mulMatrixAction_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) :
    mulMatrixAction A x i = ∏ j : Fin n, x j ^ A i j :=
  rfl

lemma mulMatrixAction_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : ∀ j, 0 < x j) (i : Fin m) :
    0 < mulMatrixAction A x i :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx j) (A i j)

/-- Multiplicative action of a real `m × n` matrix `A` on the positive orthant
`{x : Fin n → ℝ // ∀ j, 0 < x j}`. -/
@[expose] noncomputable def posMulMatrixAction {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : {x : Fin n → ℝ // ∀ j, 0 < x j}) :
    {y : Fin m → ℝ // ∀ i, 0 < y i} :=
  ⟨mulMatrixAction A x.1, mulMatrixAction_pos A x.2⟩

@[simp]
lemma posMulMatrixAction_coe {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : {x : Fin n → ℝ // ∀ j, 0 < x j}) :
    (posMulMatrixAction A x).1 = mulMatrixAction A x.1 :=
  rfl

/-- `A * (x · y) = (A * x) · (A * y)` for nonnegative vectors `x, y`. -/
theorem mulMatrixAction_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {x y : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    mulMatrixAction A (fun j ↦ x j * y j) =
      fun i ↦ mulMatrixAction A x i * mulMatrixAction A y i := by
  ext i
  simp only [mulMatrixAction_def, Real.mul_rpow (hx _) (hy _), Finset.prod_mul_distrib]

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [ih hs0, Real.mul_rpow ha0 (Finset.prod_nonneg hs0)]

/-- `B * (A * x) = (B * A) * x` for positive vectors `x`. -/
theorem mulMatrixAction_mulMatrix {k m n : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    mulMatrixAction B (mulMatrixAction A x) = mulMatrixAction (B * A) x := by
  ext i
  simp only [mulMatrixAction_def, Matrix.mul_apply]
  calc ∏ r : Fin m, (∏ j : Fin n, x j ^ A r j) ^ B i r
      = ∏ r : Fin m, ∏ j : Fin n, (x j ^ A r j) ^ B i r := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [finset_prod_rpow_of_nonneg _ fun j _ ↦ Real.rpow_nonneg (hx j).le _]
    _ = ∏ r : Fin m, ∏ j : Fin n, x j ^ (B i r * A r j) := by
        refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.rpow_mul (hx j).le, mul_comm]
    _ = ∏ j : Fin n, ∏ r : Fin m, x j ^ (B i r * A r j) := Finset.prod_comm
    _ = ∏ j : Fin n, x j ^ (∑ r : Fin m, B i r * A r j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.rpow_sum_of_pos (hx j)]

/-- `(C + B) * y = (C * y) · (B * y)` for positive vectors `y`. -/
theorem add_mulMatrixAction {k m : ℕ} (C B : Matrix (Fin k) (Fin m) ℝ) {y : Fin m → ℝ}
    (hy : ∀ r, 0 < y r) :
    mulMatrixAction (C + B) y = fun i ↦ mulMatrixAction C y i * mulMatrixAction B y i := by
  ext i
  simp only [mulMatrixAction_def, Matrix.add_apply, Real.rpow_add (hy _), Finset.prod_mul_distrib]

/-- `(C + B) * (A * x) = (C * (A * x)) · (B * (A * x))` for positive vectors `x`. -/
theorem add_mulMatrixAction_mulMatrix {k m n : ℕ} (C B : Matrix (Fin k) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    mulMatrixAction (C + B) (mulMatrixAction A x) =
      fun i ↦ mulMatrixAction C (mulMatrixAction A x) i *
        mulMatrixAction B (mulMatrixAction A x) i :=
  add_mulMatrixAction C B (mulMatrixAction_pos A hx)

/-- `A * ((D + E) * z) = (A * (D * z)) · (A * (E * z))` for positive vectors `z`. -/
theorem mulMatrixAction_add {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D E : Matrix (Fin n) (Fin k) ℝ) {z : Fin k → ℝ} (hz : ∀ l, 0 < z l) :
    mulMatrixAction A (mulMatrixAction (D + E) z) =
      fun i ↦ mulMatrixAction A (mulMatrixAction D z) i *
        mulMatrixAction A (mulMatrixAction E z) i := by
  rw [add_mulMatrixAction D E hz]
  exact mulMatrixAction_mul A
    (fun r ↦ (mulMatrixAction_pos D hz r).le)
    (fun r ↦ (mulMatrixAction_pos E hz r).le)

lemma posMulMatrixAction_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : {x : Fin n → ℝ // ∀ j, 0 < x j}) :
    posMulMatrixAction A ⟨fun j ↦ x.1 j * y.1 j, fun j ↦ mul_pos (x.2 j) (y.2 j)⟩ =
      ⟨fun i ↦ (posMulMatrixAction A x).1 i * (posMulMatrixAction A y).1 i,
        fun i ↦ mul_pos ((posMulMatrixAction A x).2 i) ((posMulMatrixAction A y).2 i)⟩ :=
  Subtype.ext (mulMatrixAction_mul A (fun j ↦ (x.2 j).le) (fun j ↦ (y.2 j).le))

lemma posMulMatrixAction_mulMatrix {k m n : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : {x : Fin n → ℝ // ∀ j, 0 < x j}) :
    posMulMatrixAction B (posMulMatrixAction A x) = posMulMatrixAction (B * A) x :=
  Subtype.ext (mulMatrixAction_mulMatrix B A x.2)

lemma add_posMulMatrixAction {k m : ℕ} (C B : Matrix (Fin k) (Fin m) ℝ)
    (y : {y : Fin m → ℝ // ∀ r, 0 < y r}) :
    posMulMatrixAction (C + B) y =
      ⟨fun i ↦ (posMulMatrixAction C y).1 i * (posMulMatrixAction B y).1 i,
        fun i ↦ mul_pos ((posMulMatrixAction C y).2 i) ((posMulMatrixAction B y).2 i)⟩ :=
  Subtype.ext (add_mulMatrixAction C B y.2)

lemma add_posMulMatrixAction_mulMatrix {k m n : ℕ} (C B : Matrix (Fin k) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : {x : Fin n → ℝ // ∀ j, 0 < x j}) :
    posMulMatrixAction (C + B) (posMulMatrixAction A x) =
      ⟨fun i ↦ (posMulMatrixAction C (posMulMatrixAction A x)).1 i *
          (posMulMatrixAction B (posMulMatrixAction A x)).1 i,
        fun i ↦ mul_pos ((posMulMatrixAction C (posMulMatrixAction A x)).2 i)
          ((posMulMatrixAction B (posMulMatrixAction A x)).2 i)⟩ :=
  Subtype.ext (add_mulMatrixAction_mulMatrix C B A x.2)

lemma posMulMatrixAction_add {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D E : Matrix (Fin n) (Fin k) ℝ) (z : {z : Fin k → ℝ // ∀ l, 0 < z l}) :
    posMulMatrixAction A (posMulMatrixAction (D + E) z) =
      ⟨fun i ↦ (posMulMatrixAction A (posMulMatrixAction D z)).1 i *
          (posMulMatrixAction A (posMulMatrixAction E z)).1 i,
        fun i ↦ mul_pos ((posMulMatrixAction A (posMulMatrixAction D z)).2 i)
          ((posMulMatrixAction A (posMulMatrixAction E z)).2 i)⟩ :=
  Subtype.ext (mulMatrixAction_add A D E z.2)

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih hs0 hsg) (Finset.prod_nonneg hs0) (le_trans ha0 hag)

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun m ↦ ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma summable_row_of_sum_range_le {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) {M : ℝ}
    (ha_sum : ∀ n, ∑ k ∈ Finset.range (n + 1), a k ≤ M) :
    Summable a := by
  refine summable_of_sum_range_le (c := M) (fun n ↦ (ha_pos n).le) fun n ↦ ?_
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact le_trans (ha_pos 0).le (by simpa using ha_sum 0)
  | succ n =>
    exact ha_sum n

private lemma mulModulus_bdd_of_tendsto_one {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n)
    (hx_lim : Tendsto x atTop (𝓝 1)) :
    ∃ B, 1 ≤ B ∧ ∀ n, mulModulus (x n) ≤ B := by
  have hm_lim : Tendsto (fun n ↦ mulModulus (x n)) atTop (𝓝 1) :=
    (tendsto_mulModulus_one_iff hx_pos).mpr hx_lim
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hm_lim 1 zero_lt_one
  let B : ℝ := max 2
    (Finset.sup' (Finset.range (k₀ + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩ (fun i ↦ mulModulus (x i)))
  refine ⟨B, le_trans (by norm_num) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n ≤ k₀
  · exact le_trans (Finset.le_sup' (fun j ↦ mulModulus (x j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
  · push Not at hn
    have h1 := hk₀ n hn.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_le_mulModulus (hx_pos n)))] at h1
    exact le_trans (by linarith) (le_max_left _ _)

/-- For each row `m` of a positive double sequence with bounded row sums and any positive
sequence `x_n → 1`, the infinite product `∏_{n=0}^∞ x_n^{a_{m,n}}` converges sequentially. -/
theorem seqMultipliable_toeplitz_row {a : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {M : ℝ}
    (ha_pos : ∀ m n, 0 < a m n) (ha_sum : ∀ m n, ∑ k ∈ Finset.range (n + 1), a m k ≤ M)
    (hx_pos : ∀ n, 0 < x n) (hx_lim : Tendsto x atTop (𝓝 1)) (m : ℕ) :
    SeqMultipliable (fun n ↦ x n ^ a m n) := by
  obtain ⟨B, hB1, hB⟩ := mulModulus_bdd_of_tendsto_one hx_pos hx_lim
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hrow_sum : Summable (a m) := summable_row_of_sum_range_le (ha_pos m) (ha_sum m)
  have hrow_lim := hrow_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hrow_lim
  rw [hasSeqProd_iff_cauchy (fun n ↦ Real.rpow_pos_of_pos (hx_pos n) (a m n))]
  intro ε hε
  have hcont : ContinuousAt (fun y : ℝ ↦ B ^ y) 0 :=
    (Real.continuous_const_rpow hB_pos.ne').continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (min (1 / 2) (ε / 2))
    (lt_min (by norm_num) (half_pos hε))
  obtain ⟨n₀, hn₀⟩ := hrow_lim (δ / 2) (half_pos hδ_pos)
  refine ⟨n₀, fun k l hk hkl ↦ ?_⟩
  let S : ℝ := ∑ s ∈ Finset.Icc k l, a m s
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun s _ ↦ ha_pos m s) ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkl⟩⟩
  have hS_lt : S < δ := by
    have hsub : Finset.Icc k l ⊆ Finset.Ico k (l + 1) := by
      intro s hs; simp only [Finset.mem_Icc, Finset.mem_Ico] at hs ⊢; omega
    have hsplit : Finset.range (l + 1) = Finset.range k ∪ Finset.Ico k (l + 1) := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k (l + 1)) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2; omega
    have h1 := hn₀ (l + 1) (by omega)
    have h2 := hn₀ k hk
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ (ha_pos m s).le
    rw [hsplit, Finset.sum_union hdisj] at h1
    linarith
  have hm_le : mulModulus (∏ s ∈ Finset.Icc k l, x s ^ a m s) ≤ B ^ S := by
    calc mulModulus (∏ s ∈ Finset.Icc k l, x s ^ a m s)
        ≤ ∏ s ∈ Finset.Icc k l, mulModulus (x s ^ a m s) :=
          mulModulus_prod_le _ fun s _ ↦ Real.rpow_pos_of_pos (hx_pos s) _
      _ = ∏ s ∈ Finset.Icc k l, mulModulus (x s) ^ a m s := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [mulModulus_rpow (hx_pos s), abs_of_pos (ha_pos m s)]
      _ ≤ ∏ s ∈ Finset.Icc k l, B ^ a m s :=
          finset_prod_le_prod_of_nonneg _
            (fun s _ ↦ Real.rpow_nonneg (mulModulus_pos (hx_pos s)).le _)
            (fun s _ ↦ Real.rpow_le_rpow (mulModulus_pos (hx_pos s)).le (hB s) (ha_pos m s).le)
      _ = B ^ S := by
          rw [← Real.rpow_sum_of_pos hB_pos]
  have hB_ge : 1 ≤ B ^ S := Real.one_le_rpow hB1 hS_pos.le
  have hB_lt : B ^ S < 1 + min (1 / 2) (ε / 2) := by
    have h1 := hδ (x := S) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hS_pos]
      exact hS_lt)
    rw [Real.dist_eq, Real.rpow_zero, abs_of_nonneg (sub_nonneg.mpr hB_ge)] at h1
    linarith
  have hprod_pos : 0 < ∏ s ∈ Finset.Icc k l, x s ^ a m s :=
    Finset.prod_pos fun s _ ↦ Real.rpow_pos_of_pos (hx_pos s) _
  have hupp : ∏ s ∈ Finset.Icc k l, x s ^ a m s ≤ B ^ S :=
    le_trans (le_mulModulus _) hm_le
  have hlow : (B ^ S)⁻¹ ≤ ∏ s ∈ Finset.Icc k l, x s ^ a m s :=
    le_trans (inv_anti₀ (mulModulus_pos hprod_pos) hm_le) (inv_mulModulus_le hprod_pos)
  have hm1 : min (1 / 2) (ε / 2) ≤ 1 / 2 := min_le_left _ _
  have hm2 : min (1 / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
  rw [abs_lt]
  refine ⟨?_, by linarith⟩
  have hinv_gt : 1 - ε < (B ^ S)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (lt_of_lt_of_le zero_lt_one hB_ge)]
    nlinarith
  linarith

private lemma seqProd_eq_partialProd_mul_tail {f : ℕ → ℝ} (hf : SeqMultipliable f) (n₀ : ℕ) :
    seqProd f = partialProd f n₀ * seqProd (fun n ↦ f (n + n₀ + 1)) := by
  have hfp := hf.hasSeqProd
  have hshift_eq : ∀ N, partialProd f (N + n₀ + 1) =
      partialProd f n₀ * partialProd (fun n ↦ f (n + n₀ + 1)) N := by
    intro N
    induction N with
    | zero =>
      simp [partialProd_succ]
    | succ N ih =>
      have heq : (N + 1) + n₀ + 1 = (N + n₀ + 1) + 1 := by omega
      have heq2 : N + n₀ + 1 + 1 = N + 1 + n₀ + 1 := by omega
      simp only [heq]
      rw [partialProd_succ, ih, partialProd_succ, mul_assoc, heq2]
  have htail_lim : Tendsto (fun N ↦ partialProd (fun n ↦ f (n + n₀ + 1)) N) atTop
      (𝓝 (seqProd f / partialProd f n₀)) := by
    have hlim1 : Tendsto (fun N ↦ partialProd f (N + n₀ + 1)) atTop (𝓝 (seqProd f)) :=
      hfp.tendsto.comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun k ↦ ⟨k, by omega⟩)
    have hlim2 : Tendsto (fun N ↦ partialProd f (N + n₀ + 1) / partialProd f n₀) atTop
        (𝓝 (seqProd f / partialProd f n₀)) :=
      hlim1.div_const _
    refine hlim2.congr fun N ↦ ?_
    rw [hshift_eq N,
      mul_div_cancel_left₀ _ (partialProd_ne_zero (fun k ↦ (hfp.pos_terms k).ne') n₀)]
  have htail_has : HasSeqProd (fun n ↦ f (n + n₀ + 1)) (seqProd f / partialProd f n₀) :=
    ⟨fun n ↦ hfp.pos_terms _, div_pos hfp.pos_limit (partialProd_pos hfp.pos_terms n₀), htail_lim⟩
  rw [htail_has.seqProd_eq,
    mul_div_cancel₀ _ (partialProd_ne_zero (fun k ↦ (hfp.pos_terms k).ne') n₀)]

/-- Toeplitz-type multiplicative matrix summability theorem: if `(a_{m,n})` is a positive double
sequence with uniformly bounded row sums `∑_{n=0}^N a_{m,n} ≤ M` and columns `a_{m,n} → 0` as
`m → ∞`, then `lim_{m → ∞} ∏_{n=0}^∞ x_n^{a_{m,n}} = 1` for every positive sequence `x_n → 1`. -/
theorem tendsto_toeplitz_prod_one {a : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {M : ℝ}
    (ha_pos : ∀ m n, 0 < a m n) (hM : 0 < M)
    (ha_sum : ∀ m n, ∑ k ∈ Finset.range (n + 1), a m k ≤ M)
    (ha_lim : ∀ n, Tendsto (fun m ↦ a m n) atTop (𝓝 0))
    (hx_pos : ∀ n, 0 < x n) (hx_lim : Tendsto x atTop (𝓝 1)) :
    Tendsto (fun m ↦ seqProd (fun n ↦ x n ^ a m n)) atTop (𝓝 1) := by
  have hm_lim : Tendsto (fun n ↦ mulModulus (x n)) atTop (𝓝 1) :=
    (tendsto_mulModulus_one_iff hx_pos).mpr hx_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hbase_gt : 1 < (1 + δ) ^ (1 / (2 * M)) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hm_lim ((1 + δ) ^ (1 / (2 * M)) - 1) (by linarith)
  have hx_tail : ∀ k, n₀ + 1 ≤ k → mulModulus (x k) ≤ (1 + δ) ^ (1 / (2 * M)) := by
    intro k hk
    have h1 := hn₀ k (by omega)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_le_mulModulus (hx_pos k)))] at h1
    linarith
  have htail_bound : ∀ m,
      ((1 + δ) ^ (1 / (2 : ℝ)))⁻¹ ≤ seqProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) ∧
      seqProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) ≤ (1 + δ) ^ (1 / (2 : ℝ)) := by
    intro m
    have hrow := seqMultipliable_toeplitz_row ha_pos ha_sum hx_pos hx_lim m
    have htail_has : HasSeqProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1))
        (seqProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1))) := by
      have hfp := hrow.hasSeqProd
      have hshift_eq : ∀ N, partialProd (fun n ↦ x n ^ a m n) (N + n₀ + 1) =
          partialProd (fun n ↦ x n ^ a m n) n₀ *
            partialProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) N := by
        intro N
        induction N with
        | zero => simp [partialProd_succ]
        | succ N ih =>
          have heq : (N + 1) + n₀ + 1 = (N + n₀ + 1) + 1 := by omega
          have heq2 : N + n₀ + 1 + 1 = N + 1 + n₀ + 1 := by omega
          simp only [heq]
          rw [partialProd_succ, ih, partialProd_succ, mul_assoc, heq2]
      have hlim1 : Tendsto (fun N ↦ partialProd (fun n ↦ x n ^ a m n) (N + n₀ + 1)) atTop
          (𝓝 (seqProd (fun n ↦ x n ^ a m n))) :=
        hfp.tendsto.comp
          (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun k ↦ ⟨k, by omega⟩)
      have hlim2 : Tendsto
          (fun N ↦ partialProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) N) atTop
          (𝓝 (seqProd (fun n ↦ x n ^ a m n) / partialProd (fun n ↦ x n ^ a m n) n₀)) := by
        refine (hlim1.div_const _).congr fun N ↦ ?_
        rw [hshift_eq N, mul_div_cancel_left₀ _
          (partialProd_ne_zero (fun k ↦ (hfp.pos_terms k).ne') n₀)]
      have hhas1 : HasSeqProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1))
          (seqProd (fun n ↦ x n ^ a m n) / partialProd (fun n ↦ x n ^ a m n) n₀) :=
        ⟨fun n ↦ hfp.pos_terms _, div_pos hfp.pos_limit (partialProd_pos hfp.pos_terms n₀), hlim2⟩
      rwa [hhas1.seqProd_eq]
    have hpart_le : ∀ N,
        partialProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) N ≤ (1 + δ) ^ (1 / (2 : ℝ)) := by
      intro N
      let S : ℝ := ∑ j ∈ Finset.range (N + 1), a m (j + n₀ + 1)
      have hS_pos : 0 < S :=
        Finset.sum_pos (fun j _ ↦ ha_pos m _) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      have hS_le : S ≤ M := by
        have hsub : Finset.image (fun j ↦ j + n₀ + 1) (Finset.range (N + 1)) ⊆
            Finset.range (N + n₀ + 2) := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj ⊢
          omega
        have hsum_img :
            S = ∑ s ∈ Finset.image (fun j ↦ j + n₀ + 1) (Finset.range (N + 1)), a m s := by
          rw [Finset.sum_image]
          intro i _ j _ hij
          dsimp at hij
          omega
        rw [hsum_img]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ (ha_pos m s).le)
          (ha_sum m (N + n₀ + 1))
      calc partialProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) N
          ≤ ∏ j ∈ Finset.range (N + 1), mulModulus (x (j + n₀ + 1) ^ a m (j + n₀ + 1)) :=
            prod_le_prod_mulModulus _ fun j _ ↦ Real.rpow_pos_of_pos (hx_pos _) _
        _ = ∏ j ∈ Finset.range (N + 1), mulModulus (x (j + n₀ + 1)) ^ a m (j + n₀ + 1) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [mulModulus_rpow (hx_pos _), abs_of_pos (ha_pos m _)]
        _ ≤ ∏ j ∈ Finset.range (N + 1), ((1 + δ) ^ (1 / (2 * M))) ^ a m (j + n₀ + 1) :=
            finset_prod_le_prod_of_nonneg _
              (fun j _ ↦ Real.rpow_nonneg (mulModulus_pos (hx_pos _)).le _)
              (fun j _ ↦ Real.rpow_le_rpow (mulModulus_pos (hx_pos _)).le
                (hx_tail _ (by omega)) (ha_pos m _).le)
        _ = ((1 + δ) ^ (1 / (2 * M))) ^ S := by
            rw [← Real.rpow_sum_of_pos (lt_trans zero_lt_one hbase_gt)]
        _ ≤ ((1 + δ) ^ (1 / (2 * M))) ^ M :=
            Real.rpow_le_rpow_of_exponent_le hbase_gt.le hS_le
        _ = (1 + δ) ^ (1 / (2 : ℝ)) := by
            rw [← Real.rpow_mul (by positivity)]
            congr 1
            field_simp [hM.ne']
    have hpart_ge : ∀ N, ((1 + δ) ^ (1 / (2 : ℝ)))⁻¹ ≤
        partialProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) N := by
      intro N
      let S : ℝ := ∑ j ∈ Finset.range (N + 1), a m (j + n₀ + 1)
      have hS_pos : 0 < S :=
        Finset.sum_pos (fun j _ ↦ ha_pos m _) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      have hS_le : S ≤ M := by
        have hsub : Finset.image (fun j ↦ j + n₀ + 1) (Finset.range (N + 1)) ⊆
            Finset.range (N + n₀ + 2) := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj ⊢
          omega
        have hsum_img :
            S = ∑ s ∈ Finset.image (fun j ↦ j + n₀ + 1) (Finset.range (N + 1)), a m s := by
          rw [Finset.sum_image]
          intro i _ j _ hij
          dsimp at hij
          omega
        rw [hsum_img]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ (ha_pos m s).le)
          (ha_sum m (N + n₀ + 1))
      have hm_le : ∏ j ∈ Finset.range (N + 1), mulModulus (x (j + n₀ + 1) ^ a m (j + n₀ + 1)) ≤
          (1 + δ) ^ (1 / (2 : ℝ)) := by
        calc ∏ j ∈ Finset.range (N + 1), mulModulus (x (j + n₀ + 1) ^ a m (j + n₀ + 1))
            = ∏ j ∈ Finset.range (N + 1), mulModulus (x (j + n₀ + 1)) ^ a m (j + n₀ + 1) := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [mulModulus_rpow (hx_pos _), abs_of_pos (ha_pos m _)]
          _ ≤ ∏ j ∈ Finset.range (N + 1), ((1 + δ) ^ (1 / (2 * M))) ^ a m (j + n₀ + 1) :=
              finset_prod_le_prod_of_nonneg _
                (fun j _ ↦ Real.rpow_nonneg (mulModulus_pos (hx_pos _)).le _)
                (fun j _ ↦ Real.rpow_le_rpow (mulModulus_pos (hx_pos _)).le
                  (hx_tail _ (by omega)) (ha_pos m _).le)
          _ = ((1 + δ) ^ (1 / (2 * M))) ^ S := by
              rw [← Real.rpow_sum_of_pos (lt_trans zero_lt_one hbase_gt)]
          _ ≤ ((1 + δ) ^ (1 / (2 * M))) ^ M :=
              Real.rpow_le_rpow_of_exponent_le hbase_gt.le hS_le
          _ = (1 + δ) ^ (1 / (2 : ℝ)) := by
              rw [← Real.rpow_mul (by positivity)]
              congr 1
              field_simp [hM.ne']
      have hpos_m : 0 < ∏ j ∈ Finset.range (N + 1),
          mulModulus (x (j + n₀ + 1) ^ a m (j + n₀ + 1)) :=
        Finset.prod_pos fun j _ ↦ mulModulus_pos (Real.rpow_pos_of_pos (hx_pos _) _)
      exact le_trans (inv_anti₀ hpos_m hm_le)
        (inv_prod_mulModulus_le _ fun j _ ↦ Real.rpow_pos_of_pos (hx_pos _) _)
    exact ⟨ge_of_tendsto' htail_has.tendsto hpart_ge, le_of_tendsto' htail_has.tendsto hpart_le⟩
  have hhead_lim : Tendsto (fun m ↦ ∏ k ∈ Finset.range (n₀ + 1), x k ^ a m k) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m ↦ ∏ k ∈ Finset.range (n₀ + 1), x k ^ a m k) atTop
        (𝓝 (∏ k ∈ Finset.range (n₀ + 1), x k ^ (0 : ℝ))) := by
      refine tendsto_finset_prod_real _ fun k _ ↦ ?_
      have hcont : ContinuousAt (fun y : ℝ ↦ x k ^ y) 0 :=
        (Real.continuous_const_rpow (hx_pos k).ne').continuousAt
      exact hcont.tendsto.comp (ha_lim k)
    simpa only [Real.rpow_zero, Finset.prod_const_one] using h1
  have hhalf_gt : 1 < (1 + δ) ^ (1 / (2 : ℝ)) :=
    Real.one_lt_rpow (by linarith) (by norm_num)
  have hhalf_inv_lt : ((1 + δ) ^ (1 / (2 : ℝ)))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hhalf_gt
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hhead_lim
    (min (1 - ((1 + δ) ^ (1 / (2 : ℝ)))⁻¹) ((1 + δ) ^ (1 / (2 : ℝ)) - 1))
    (lt_min (sub_pos.mpr hhalf_inv_lt) (sub_pos.mpr hhalf_gt))
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hrow := seqMultipliable_toeplitz_row ha_pos ha_sum hx_pos hx_lim m
  have hdecomp := seqProd_eq_partialProd_mul_tail hrow n₀
  have hhead_dist := hm₀ m hm
  rw [Real.dist_eq, abs_lt] at hhead_dist
  have hmin1 := min_le_left (1 - ((1 + δ) ^ (1 / (2 : ℝ)))⁻¹) ((1 + δ) ^ (1 / (2 : ℝ)) - 1)
  have hmin2 := min_le_right (1 - ((1 + δ) ^ (1 / (2 : ℝ)))⁻¹) ((1 + δ) ^ (1 / (2 : ℝ)) - 1)
  have hhead_low : ((1 + δ) ^ (1 / (2 : ℝ)))⁻¹ ≤ partialProd (fun n ↦ x n ^ a m n) n₀ := by
    rw [partialProd_def]; linarith
  have hhead_upp : partialProd (fun n ↦ x n ^ a m n) n₀ ≤ (1 + δ) ^ (1 / (2 : ℝ)) := by
    rw [partialProd_def]; linarith
  obtain ⟨htail_low, htail_upp⟩ := htail_bound m
  have hhalf_sq : (1 + δ) ^ (1 / (2 : ℝ)) * (1 + δ) ^ (1 / (2 : ℝ)) = 1 + δ := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have htail_nonneg : 0 ≤ seqProd (fun n ↦ x (n + n₀ + 1) ^ a m (n + n₀ + 1)) :=
    le_trans (inv_nonneg.mpr (by positivity)) htail_low
  have hprod_upp : seqProd (fun n ↦ x n ^ a m n) ≤ 1 + δ := by
    rw [hdecomp, ← hhalf_sq]
    exact mul_le_mul hhead_upp htail_upp htail_nonneg (by positivity)
  have hprod_low : (1 + δ)⁻¹ ≤ seqProd (fun n ↦ x n ^ a m n) := by
    rw [hdecomp, ← hhalf_sq, mul_inv]
    exact mul_le_mul hhead_low htail_low (inv_nonneg.mpr (by positivity))
      (partialProd_pos (fun k ↦ Real.rpow_pos_of_pos (hx_pos k) _) n₀).le
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  have hinv_gt : 1 - ε < (1 + δ)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Toeplitz-type multiplicative matrix summability theorem for sequences `x_n → p > 0`:
`lim_{m → ∞} ∏_{n=0}^∞ (x_n / p)^{a_{m,n}} = 1`. -/
theorem tendsto_toeplitz_prod_div {a : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {M p : ℝ}
    (ha_pos : ∀ m n, 0 < a m n) (hM : 0 < M)
    (ha_sum : ∀ m n, ∑ k ∈ Finset.range (n + 1), a m k ≤ M)
    (ha_lim : ∀ n, Tendsto (fun m ↦ a m n) atTop (𝓝 0))
    (hp : 0 < p) (hx_pos : ∀ n, 0 < x n) (hx_lim : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun m ↦ seqProd (fun n ↦ (x n / p) ^ a m n)) atTop (𝓝 1) := by
  have hdiv_lim : Tendsto (fun n ↦ x n / p) atTop (𝓝 1) := by
    simpa [div_self hp.ne'] using hx_lim.div_const p
  exact tendsto_toeplitz_prod_one ha_pos hM ha_sum ha_lim (fun n ↦ div_pos (hx_pos n) hp) hdiv_lim

/-! ### Section 7: Power Products -/

/-- The `n`-th factor `a_n^{x^n}` of a formal power product `∏_{n=0}^∞ a_n^{x^n}`. -/
@[expose] noncomputable def powerProdTerm (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  a n ^ (x ^ n)

lemma powerProdTerm_def (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    powerProdTerm a x n = a n ^ (x ^ n) :=
  rfl

@[simp]
lemma powerProdTerm_zero (a : ℕ → ℝ) (x : ℝ) :
    powerProdTerm a x 0 = a 0 := by
  simp [powerProdTerm]

lemma powerProdTerm_pos {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (x : ℝ) (n : ℕ) :
    0 < powerProdTerm a x n :=
  Real.rpow_pos_of_pos (ha n) _

private lemma neg_one_pow_Icc_bdd (n m : ℕ) (hmn : n ≤ m) :
    |∑ k ∈ Finset.Icc n m, (-1 : ℝ) ^ k| ≤ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hval : ∀ d : ℕ, ∑ k ∈ Finset.Icc n (n + d), (-1 : ℝ) ^ k =
      if Even d then (-1 : ℝ) ^ n else 0 := by
    intro d
    induction d with
    | zero =>
      simp
    | succ d ih =>
      have hIcc : Finset.Icc n (n + (d + 1)) = insert (n + (d + 1)) (Finset.Icc n (n + d)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + (d + 1) ∉ Finset.Icc n (n + d) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      rcases Nat.even_or_odd d with hd | hd
      · have hnot_even : ¬ Even (d + 1) := by
          rcases hd with ⟨r, rfl⟩; rintro ⟨s, hs⟩; omega
        simp only [hd, ↓reduceIte, hnot_even]
        have hpow : (-1 : ℝ) ^ (n + (d + 1)) = -((-1 : ℝ) ^ n) := by
          rcases hd with ⟨r, rfl⟩
          have heq : n + (r + r + 1) = n + (2 * r + 1) := by omega
          rw [heq, pow_add, pow_add, pow_mul]
          norm_num
        linarith
      · have heven_succ : Even (d + 1) := by
          rcases hd with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
        have hnot_even : ¬ Even d := by
          rcases hd with ⟨r, rfl⟩; rintro ⟨s, hs⟩; omega
        simp only [hnot_even, ↓reduceIte, heven_succ, add_zero]
        rcases hd with ⟨r, rfl⟩
        have heq : n + (2 * r + 1 + 1) = n + 2 * (r + 1) := by omega
        rw [heq, pow_add, pow_mul]
        norm_num
  rw [hval d]
  split_ifs <;> simp

/-- Convergence of power products on `[-1, 1)` under the Abel `m`-absolute condition: if
`(b_n)` is positive with `b_n → 1` and `∏_{n=0}^∞ (b_n / b_{n+1})` converges `m`-absolutely,
then `∏_{n=0}^∞ b_n^{x^n}` converges sequentially for every `x ∈ [-1, 1)`. -/
theorem seqMultipliable_powerProd_of_mAbs {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hmabs : MAbsMultipliable (fun n ↦ b n / b (n + 1)))
    (hb_lim : Tendsto b atTop (𝓝 1)) {x : ℝ} (hx : x ∈ Set.Ico (-1 : ℝ) 1) :
    SeqMultipliable (powerProdTerm b x) := by
  refine abel_summation_by_parts_prod hb hmabs hb_lim ?_
  by_cases hx_neg1 : x = -1
  · subst hx_neg1
    exact ⟨1, fun n m hmn ↦ neg_one_pow_Icc_bdd n m hmn⟩
  · have hx_gt : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hx_neg1)
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨hx_gt, hx.2⟩
    have hden_pos : 0 < 1 - |x| := sub_pos.mpr hx_abs
    refine ⟨1 / (1 - |x|), fun n m hmn ↦ ?_⟩
    have hsub : Finset.Icc n m ⊆ Finset.range (m + 1) := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    have hgeom : (1 - |x|) * ∑ k ∈ Finset.range (m + 1), |x| ^ k ≤ 1 := by
      rw [mul_comm, geom_sum_mul_neg]
      linarith [pow_nonneg (abs_nonneg x) (m + 1)]
    calc |∑ k ∈ Finset.Icc n m, x ^ k|
        ≤ ∑ k ∈ Finset.Icc n m, |x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Icc n m, |x| ^ k := by simp only [abs_pow]
      _ ≤ ∑ k ∈ Finset.range (m + 1), |x| ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ pow_nonneg (abs_nonneg x) k
      _ ≤ 1 / (1 - |x|) := by
          rw [le_div_iff₀ hden_pos, mul_comm]
          exact hgeom

/-- Convergence of power products on `[-1, 1)` for strictly increasing sequences: if `(b_n)` is
a strictly increasing sequence of positive reals converging to `1`, then `∏_{n=0}^∞ b_n^{x^n}`
converges sequentially for every `x ∈ [-1, 1)`. -/
theorem seqMultipliable_powerProd_of_strictMono {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_mono : StrictMono b) (hb_lim : Tendsto b atTop (𝓝 1))
    {x : ℝ} (hx : x ∈ Set.Ico (-1 : ℝ) 1) :
    SeqMultipliable (powerProdTerm b x) := by
  have hmabs : MAbsMultipliable (fun n ↦ b n / b (n + 1)) := by
    refine ⟨fun n ↦ div_pos (hb_pos n) (hb_pos (n + 1)), ?_⟩
    have hterm_eq : ∀ n, mulModulus (b n / b (n + 1)) = b (n + 1) / b n := by
      intro n
      have hlt : b n / b (n + 1) ≤ 1 :=
        (div_le_one (hb_pos (n + 1))).mpr (hb_mono (Nat.lt_succ_self n)).le
      rw [mulModulus_eq_of_le_one (div_pos (hb_pos n) (hb_pos (n + 1))) hlt, inv_div]
    have hpart_eq : ∀ N, partialProd (fun n ↦ mulModulus (b n / b (n + 1))) N =
        b (N + 1) / b 0 := by
      intro N
      induction N with
      | zero =>
        simp [hterm_eq]
      | succ N ih =>
        rw [partialProd_succ, ih, hterm_eq, mul_comm,
          div_mul_div_cancel₀ (hb_pos (N + 1)).ne']
    refine ⟨1 / b 0, fun n ↦ mulModulus_pos (div_pos (hb_pos n) (hb_pos (n + 1))),
      div_pos zero_lt_one (hb_pos 0), ?_⟩
    have hshift : Tendsto (fun N ↦ b (N + 1)) atTop (𝓝 1) :=
      hb_lim.comp (tendsto_add_atTop_nat 1)
    exact (hshift.div_const (b 0)).congr fun N ↦ (hpart_eq N).symm
  exact seqMultipliable_powerProd_of_mAbs hb_pos hmabs hb_lim hx

/-- The `n`-th Cauchy product factor `c_n = ∏_{k=0}^n a_k b_{n - k}` of two sequences `a`
and `b`. -/
@[expose] def cauchyProdTerm (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), a k * b (n - k)

lemma cauchyProdTerm_def (a b : ℕ → ℝ) (n : ℕ) :
    cauchyProdTerm a b n = ∏ k ∈ Finset.range (n + 1), a k * b (n - k) :=
  rfl

lemma cauchyProdTerm_eq_partialProd_mul (a b : ℕ → ℝ) (n : ℕ) :
    cauchyProdTerm a b n = partialProd a n * partialProd b n := by
  rw [cauchyProdTerm_def, Finset.prod_mul_distrib, partialProd_def, partialProd_def]
  congr 1
  have hrefl := Finset.prod_range_reflect b (n + 1)
  simpa only [Nat.add_sub_cancel] using hrefl

lemma partialProd_cauchyProdTerm (a b : ℕ → ℝ) (n : ℕ) :
    partialProd (cauchyProdTerm a b) n =
      partialProd (partialProd a) n * partialProd (partialProd b) n := by
  rw [partialProd_def (a := cauchyProdTerm a b), partialProd_def (a := partialProd a),
    partialProd_def (a := partialProd b)]
  simp_rw [cauchyProdTerm_eq_partialProd_mul, Finset.prod_mul_distrib]

private lemma tendsto_rpow_inv_nat_one {x : ℕ → ℝ} {L : ℝ} (hx_pos : ∀ n, 0 < x n)
    (hL : 0 < L) (hlim : Tendsto x atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ x n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (L / 2) (half_pos hL)
  have hlow_ev : ∀ᶠ n : ℕ in atTop, (L / 2) ^ (1 / (n : ℝ)) ≤ x n ^ (1 / (n : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, abs_lt] at h1
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hupp_ev : ∀ᶠ n : ℕ in atTop, x n ^ (1 / (n : ℝ)) ≤ (L + L / 2) ^ (1 / (n : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, abs_lt] at h1
    exact Real.rpow_le_rpow (hx_pos n).le (by linarith) (by positivity)
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto (fun n : ℕ ↦ (L / 2) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (L / 2) ^ y) 0 :=
      (Real.continuous_const_rpow (by positivity : L / 2 ≠ 0)).continuousAt
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hinv_tendsto
  have hupp_lim : Tendsto (fun n : ℕ ↦ (L + L / 2) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (L + L / 2) ^ y) 0 :=
      (Real.continuous_const_rpow (by positivity : L + L / 2 ≠ 0)).continuousAt
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hinv_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim hlow_ev hupp_ev

/-- `n`-th root asymptotics for Cauchy products: if `∏_{n=0}^∞ a_n` and `∏_{n=0}^∞ b_n`
converge sequentially to `A` and `B` with partial products `A_n`, `B_n` and Cauchy product
factors `c_n = ∏_{k=0}^n a_k b_{n-k}` with partial products `C_n = ∏_{k=0}^n c_k`, then
`A_n^{1/n} → 1`, `B_n^{1/n} → 1`, `C_n^{1/n} → A * B`, and `c_n^{1/n} → 1`. -/
theorem cauchy_prod_roots {a b : ℕ → ℝ} {A B : ℝ} (ha : HasSeqProd a A) (hb : HasSeqProd b B) :
    Tendsto (fun n ↦ partialProd a n ^ (1 / (n : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ partialProd b n ^ (1 / (n : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ partialProd (cauchyProdTerm a b) n ^ (1 / (n : ℝ))) atTop (𝓝 (A * B)) ∧
    Tendsto (fun n ↦ cauchyProdTerm a b n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hA_root := tendsto_rpow_inv_nat_one (partialProd_pos ha.pos_terms) ha.pos_limit ha.tendsto
  have hB_root := tendsto_rpow_inv_nat_one (partialProd_pos hb.pos_terms) hb.pos_limit hb.tendsto
  have hc_lim : Tendsto (cauchyProdTerm a b) atTop (𝓝 (A * B)) := by
    have heq : cauchyProdTerm a b = fun n ↦ partialProd a n * partialProd b n :=
      funext (cauchyProdTerm_eq_partialProd_mul a b)
    rw [heq]
    exact ha.tendsto.mul hb.tendsto
  have hc_pos : ∀ n, 0 < cauchyProdTerm a b n := by
    intro n
    rw [cauchyProdTerm_eq_partialProd_mul]
    exact mul_pos (partialProd_pos ha.pos_terms n) (partialProd_pos hb.pos_terms n)
  have hc_root := tendsto_rpow_inv_nat_one hc_pos (mul_pos ha.pos_limit hb.pos_limit) hc_lim
  have hC_succ : Tendsto (fun n ↦ partialProd (cauchyProdTerm a b) n ^ (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (A * B)) := by
    have hmul := ha.mul hb
    have hgeom := tendsto_geom_mean_partialProd hmul
    refine hgeom.congr fun n ↦ ?_
    congr 1
    simp_rw [partialProd_mul]
    rw [partialProd_cauchyProdTerm, Finset.prod_mul_distrib, ← partialProd_def,
      ← partialProd_def]
  have hratio_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hadd
    refine Tendsto.congr' ?_ hadd
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hC_root : Tendsto (fun n ↦ partialProd (cauchyProdTerm a b) n ^ (1 / (n : ℝ)))
      atTop (𝓝 (A * B)) := by
    have hpair := hC_succ.rpow hratio_lim
      (Or.inl (mul_ne_zero ha.pos_limit.ne' hb.pos_limit.ne'))
    rw [Real.rpow_one] at hpair
    refine Tendsto.congr' ?_ hpair
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hC_nn : 0 ≤ partialProd (cauchyProdTerm a b) n :=
      (partialProd_pos hc_pos n).le
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← Real.rpow_mul hC_nn]
    congr 1
    field_simp [hn_ne, hn1_ne]
  exact ⟨hA_root, hB_root, hC_root, hc_root⟩

end Papers.arxiv_1912_03410
end
