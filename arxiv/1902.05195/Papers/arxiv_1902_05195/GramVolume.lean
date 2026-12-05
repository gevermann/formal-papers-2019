module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Do Duc, Bernhard Schmidt, "Unique
   Differences in Symmetric Subsets of $\mathbb{F}_p$", arXiv:1902.05195 (v1),
   https://arxiv.org/abs/1902.05195. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Gram Determinant and Volume Inequalities

This module formalizes the Gram-determinant formula via orthogonal distances to preceding row
spans, the Hadamard-type row-norm upper bound, Fischer/volume submultiplicativity for stacked
row blocks, and row-reindexing / column-padding invariance properties.

## Main declarations

- `Papers.arxiv_1902_05195.det_mul_transpose_eq_prod_infDist_sq`:
  $\det(AA^T) = \prod_j d(r_j, \mathrm{span}\{r_i : i < j\})^2$ for every real $m \times n$
  matrix $A$.
- `Papers.arxiv_1902_05195.det_mul_transpose_nonneg`: nonnegativity of $\det(AA^T)$.
- `Papers.arxiv_1902_05195.det_mul_transpose_le_prod_sq_norm`:
  $\det(AA^T) \le \prod_j \|r_j\|^2$.
- `Papers.arxiv_1902_05195.det_mul_transpose_reindex_left`: invariance of $\det(AA^T)$ under
  row reindexing.
- `Papers.arxiv_1902_05195.det_mul_transpose_submatrix_cols_eq`: invariance of $\det(AA^T)$
  when restricting to columns containing the support of all rows.
- `Papers.arxiv_1902_05195.stackRows`: vertical concatenation of two `Fin`-indexed matrices.
- `Papers.arxiv_1902_05195.det_mul_transpose_stackRows_le` and
  `Papers.arxiv_1902_05195.det_mul_transpose_fromRows_le`:
  $\det(CC^T) \le \det(AA^T)\det(BB^T)$ for vertically stacked matrices $A$ and $B$.
- `Papers.arxiv_1902_05195.det_mul_transpose_blocks_le` and
  `Papers.arxiv_1902_05195.det_mul_transpose_le_prod_blocks`: multi-block volume inequality
  $\det(CC^T) \le \prod_{i=1}^k \det(A_i A_i^T)$.

## Source correspondence

Corresponds to Section 2 (Preliminaries: Result 2.1, Result 2.2, and Corollary 2.3) of
`arXiv:1902.05195v1`. Note that Result 2.1 is proved here without the hypothesis $m \le n$, as
the identity holds identically for all $m, n \in \mathbb{N}$ and is applied without dimension
restriction in Result 2.2.
-/

public section

namespace Papers.arxiv_1902_05195

open scoped Matrix

/-! ### Gram-Schmidt distance identity and Gram determinant formula -/

private lemma infDist_span_Iio_eq_norm_gramSchmidt {m n : ℕ}
    (r : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    Metric.infDist (r j)
      (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
        ∃ i : Fin m, i < j ∧ x = r i} : Set (EuclideanSpace ℝ (Fin n))) =
      ‖InnerProductSpace.gramSchmidt ℝ r j‖ := by
  set u := InnerProductSpace.gramSchmidt ℝ r
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∃ i : Fin m, i < j ∧ x = r i}
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ S
  have hS : S = r '' Set.Iio j := by
    ext x
    simp [S, Set.mem_Iio, eq_comm]
  have hW_eq : W = Submodule.span ℝ (u '' Set.Iio j) := by
    rw [show W = Submodule.span ℝ (r '' Set.Iio j) by simp [W, hS]]
    exact (InnerProductSpace.span_gramSchmidt_Iio ℝ r j).symm
  have hdiff : r j - u j ∈ W := by
    rw [hW_eq]
    have hsub : r j - u j =
        ∑ i ∈ Finset.Iio j, (inner ℝ (u i) (r j) / ‖u i‖ ^ 2) • u i := by
      rw [sub_eq_iff_eq_add']
      exact InnerProductSpace.gramSchmidt_def'' ℝ r j
    rw [hsub]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩
  have hortho : ∀ w ∈ W, inner ℝ (u j) w = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro x ⟨i, hij, rfl⟩
      exact InnerProductSpace.gramSchmidt_inv_triangular ℝ r hij
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx
      rw [inner_smul_right, hx, mul_zero]
  apply le_antisymm
  · calc Metric.infDist (r j) (W : Set (EuclideanSpace ℝ (Fin n)))
        ≤ dist (r j) (r j - u j) := Metric.infDist_le_dist_of_mem hdiff
      _ = ‖r j - (r j - u j)‖ := dist_eq_norm _ _
      _ = ‖u j‖ := by rw [sub_sub_cancel]
  · rw [Metric.le_infDist ⟨0, W.zero_mem⟩]
    intro w hw
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    set v : EuclideanSpace ℝ (Fin n) := (r j - u j) - w
    have hv : v ∈ W := W.sub_mem hdiff hw
    have hdecomp : r j - w = u j + v := by
      simp only [v]
      abel
    rw [hdecomp, norm_add_sq_real, hortho v hv]
    nlinarith [sq_nonneg ‖v‖]

/-- The determinant of the Gram matrix `A * Aᵀ` equals the product of the squared Euclidean
distances from each row of `A` to the linear span of the preceding rows. -/
theorem det_mul_transpose_eq_prod_infDist_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).det = ∏ j : Fin m,
      (Metric.infDist (WithLp.toLp 2 (A j))
        (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin m, i < j ∧ x = WithLp.toLp 2 (A i)} :
          Set (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
  let r : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (A i)
  let u : Fin m → EuclideanSpace ℝ (Fin n) := InnerProductSpace.gramSchmidt ℝ r
  let T : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦
    if i = j then 1 else if i < j then inner ℝ (u i) (r j) / ‖u i‖ ^ 2 else 0
  let U : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i k ↦ (u i).ofLp k
  have hTU : A = T * U := by
    ext j k
    rw [Matrix.mul_apply]
    have hgs := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp k)
      (InnerProductSpace.gramSchmidt_def'' ℝ r j)
    have hsum : ∑ i : Fin m, T j i * U i k =
        (u j).ofLp k + ∑ i ∈ Finset.Iio j, (inner ℝ (u i) (r j) / ‖u i‖ ^ 2) * (u i).ofLp k := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert j (Finset.Iio j)))]
      · rw [Finset.sum_insert Finset.notMem_Iio_self]
        have hdiag : T j j * U j k = (u j).ofLp k := by simp [T, U]
        rw [hdiag]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i < j := Finset.mem_Iio.mp hi
        simp [T, U, hij, hij.ne]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_Iio, not_or] at hi
        simp [T, hi.1, hi.2]
    rw [hsum]
    simpa [r, u] using hgs
  have hUU : U * Uᵀ = Matrix.diagonal (fun j ↦ ‖u j‖ ^ 2) := by
    ext i j
    rw [Matrix.mul_apply]
    have hinner : ∑ k : Fin n, U i k * Uᵀ k j = inner ℝ (u i) (u j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [U, dotProduct, mul_comm]
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact InnerProductSpace.gramSchmidt_orthogonal ℝ r hij
  have hT_lower : T.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [T, hlt.ne', hlt.not_gt]
  have hT_det : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T hT_lower]
    simp [T]
  calc (A * Aᵀ).det
      = ((T * U) * (T * U)ᵀ).det := by rw [hTU]
    _ = (T * (U * Uᵀ) * Tᵀ).det := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = T.det * (U * Uᵀ).det * Tᵀ.det := by
        rw [Matrix.det_mul, Matrix.det_mul]
    _ = (U * Uᵀ).det := by
        rw [Matrix.det_transpose, hT_det, one_mul, mul_one]
    _ = ∏ j : Fin m, ‖u j‖ ^ 2 := by
        rw [hUU, Matrix.det_diagonal]
    _ = ∏ j : Fin m,
          (Metric.infDist (r j)
            (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
              ∃ i : Fin m, i < j ∧ x = r i} : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [infDist_span_Iio_eq_norm_gramSchmidt r j]

/-- The Gram determinant `det (A * Aᵀ)` of any real matrix `A` is nonnegative. -/
theorem det_mul_transpose_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ (A * Aᵀ).det := by
  rw [det_mul_transpose_eq_prod_infDist_sq]
  exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- The Gram determinant `det (A * Aᵀ)` is bounded above by the product of the squared Euclidean
norms of the rows of `A`. -/
theorem det_mul_transpose_le_prod_sq_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).det ≤ ∏ j : Fin m, (∑ k : Fin n, A j k ^ 2) := by
  rw [det_mul_transpose_eq_prod_infDist_sq]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
      ∃ i : Fin m, i < j ∧ x = WithLp.toLp 2 (A i)}
  have hle : Metric.infDist (WithLp.toLp 2 (A j)) (W : Set (EuclideanSpace ℝ (Fin n))) ≤
      ‖WithLp.toLp 2 (A j)‖ := by
    calc Metric.infDist (WithLp.toLp 2 (A j)) (W : Set (EuclideanSpace ℝ (Fin n)))
        ≤ dist (WithLp.toLp 2 (A j)) 0 := Metric.infDist_le_dist_of_mem W.zero_mem
      _ = ‖WithLp.toLp 2 (A j)‖ := dist_zero_right _
  calc Metric.infDist (WithLp.toLp 2 (A j)) (W : Set (EuclideanSpace ℝ (Fin n))) ^ 2
      ≤ ‖WithLp.toLp 2 (A j)‖ ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hle 2
    _ = ∑ k : Fin n, A j k ^ 2 := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (A j))

/-! ### Row-reindexing and column-restriction invariance -/

/-- Reindexing the rows of a real matrix `A` via an equivalence preserves `det (A * Aᵀ)`. -/
theorem det_mul_transpose_reindex_left {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {n : ℕ} (e : ι ≃ κ) (A : Matrix κ (Fin n) ℝ) :
    (A.submatrix e id * (A.submatrix e id)ᵀ).det = (A * Aᵀ).det := by
  have hmul : A.submatrix e id * (A.submatrix e id)ᵀ = (A * Aᵀ).submatrix e e := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, Matrix.det_submatrix_equiv_self]

/-- Restricting the columns of `A` along an embedding `κ : Fin d ↪ Fin m` preserves `det (A * Aᵀ)`
whenever all entries outside `Set.range κ` vanish. -/
theorem det_mul_transpose_submatrix_cols_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m d : ℕ} (A : Matrix ι (Fin m) ℝ) (κ : Fin d ↪ Fin m)
    (hzero : ∀ i : ι, ∀ j : Fin m, j ∉ Set.range κ → A i j = 0) :
    (A.submatrix id κ * (A.submatrix id κ)ᵀ).det = (A * Aᵀ).det := by
  have hmul : A.submatrix id κ * (A.submatrix id κ)ᵀ = A * Aᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    rw [← Finset.sum_image (f := fun c ↦ A i c * A j c) (g := κ)
      (fun a _ b _ hab ↦ κ.injective hab)]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    have hc' : c ∉ Set.range κ := by
      rintro ⟨r, rfl⟩
      exact hc (Finset.mem_image_of_mem κ (Finset.mem_univ r))
    rw [hzero i c hc', zero_mul]
  rw [hmul]

/-! ### Volume inequalities for vertically stacked matrices -/

/-- Vertical concatenation of a `Fin u × Fin n` matrix and a `Fin w × Fin n` matrix into a
`Fin (u + w) × Fin n` matrix. -/
def stackRows {u w n : ℕ} {R : Type*}
    (A : Matrix (Fin u) (Fin n) R) (B : Matrix (Fin w) (Fin n) R) :
    Matrix (Fin (u + w)) (Fin n) R :=
  (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id

theorem stackRows_def {u w n : ℕ} {R : Type*}
    (A : Matrix (Fin u) (Fin n) R) (B : Matrix (Fin w) (Fin n) R) :
    stackRows A B = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id := by
  rfl

@[simp]
theorem stackRows_castAdd {u w n : ℕ} {R : Type*}
    (A : Matrix (Fin u) (Fin n) R) (B : Matrix (Fin w) (Fin n) R) (i : Fin u) (j : Fin n) :
    stackRows A B (Fin.castAdd w i) j = A i j := by
  rw [stackRows_def]
  simp

@[simp]
theorem stackRows_natAdd {u w n : ℕ} {R : Type*}
    (A : Matrix (Fin u) (Fin n) R) (B : Matrix (Fin w) (Fin n) R) (i : Fin w) (j : Fin n) :
    stackRows A B (Fin.natAdd u i) j = B i j := by
  rw [stackRows_def]
  simp

/-- Vertical stacking of two `Fin`-indexed real matrices satisfies the volume inequality
`det (C * Cᵀ) ≤ det (A * Aᵀ) * det (B * Bᵀ)`. -/
theorem det_mul_transpose_stackRows_le {u w n : ℕ}
    (A : Matrix (Fin u) (Fin n) ℝ) (B : Matrix (Fin w) (Fin n) ℝ) :
    (stackRows A B * (stackRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  let C : Matrix (Fin (u + w)) (Fin n) ℝ := stackRows A B
  rw [det_mul_transpose_eq_prod_infDist_sq C, Fin.prod_univ_add]
  have hfirst :
      (∏ j : Fin u,
        (Metric.infDist (WithLp.toLp 2 (C (Fin.castAdd w j)))
          (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
            ∃ i : Fin (u + w), i < Fin.castAdd w j ∧ x = WithLp.toLp 2 (C i)} :
            Set (EuclideanSpace ℝ (Fin n)))) ^ 2) = (A * Aᵀ).det := by
    rw [det_mul_transpose_eq_prod_infDist_sq A]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hrow : C (Fin.castAdd w j) = A j := by
      ext k
      exact stackRows_castAdd A B j k
    have hset :
        {x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin (u + w), i < Fin.castAdd w j ∧ x = WithLp.toLp 2 (C i)} =
        {x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin u, i < j ∧ x = WithLp.toLp 2 (A i)} := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hlt : i.val < j.val := hi
        refine ⟨⟨i.val, lt_trans hlt j.isLt⟩, hlt, ?_⟩
        congr 1
        have hi_eq : C i = C (Fin.castAdd w ⟨i.val, lt_trans hlt j.isLt⟩) :=
          congrArg C (Fin.ext rfl)
        rw [hi_eq]
        ext k
        exact stackRows_castAdd A B ⟨i.val, lt_trans hlt j.isLt⟩ k
      · rintro ⟨i, hi, rfl⟩
        refine ⟨Fin.castAdd w i, hi, ?_⟩
        congr 1
        ext k
        exact (stackRows_castAdd A B i k).symm
    rw [hrow, hset]
  have hsecond :
      (∏ j : Fin w,
        (Metric.infDist (WithLp.toLp 2 (C (Fin.natAdd u j)))
          (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
            ∃ i : Fin (u + w), i < Fin.natAdd u j ∧ x = WithLp.toLp 2 (C i)} :
            Set (EuclideanSpace ℝ (Fin n)))) ^ 2) ≤ (B * Bᵀ).det := by
    rw [det_mul_transpose_eq_prod_infDist_sq B]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
    have hrow : C (Fin.natAdd u j) = B j := by
      ext k
      exact stackRows_natAdd A B j k
    have hsub :
        ({x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin w, i < j ∧ x = WithLp.toLp 2 (B i)}) ⊆
        ({x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin (u + w), i < Fin.natAdd u j ∧ x = WithLp.toLp 2 (C i)}) := by
      rintro x ⟨i, hi, rfl⟩
      refine ⟨Fin.natAdd u i, Nat.add_lt_add_left hi u, ?_⟩
      congr 1
      ext k
      exact (stackRows_natAdd A B i k).symm
    have hspan :
        (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin w, i < j ∧ x = WithLp.toLp 2 (B i)} : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin (u + w), i < Fin.natAdd u j ∧ x = WithLp.toLp 2 (C i)} :
          Set (EuclideanSpace ℝ (Fin n))) :=
      Submodule.span_mono hsub
    have hne :
        (Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin w, i < j ∧ x = WithLp.toLp 2 (B i)} :
          Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
      ⟨0, Submodule.zero_mem _⟩
    rw [hrow]
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_infDist_of_subset hspan hne) 2
  rw [hfirst]
  exact mul_le_mul_of_nonneg_left hsecond (det_mul_transpose_nonneg A)

/-- Vertical stacking of two real matrices via `Matrix.fromRows` satisfies the volume inequality
`det (fromRows A B * (fromRows A B)ᵀ) ≤ det (A * Aᵀ) * det (B * Bᵀ)`. -/
theorem det_mul_transpose_fromRows_le {u w n : ℕ}
    (A : Matrix (Fin u) (Fin n) ℝ) (B : Matrix (Fin w) (Fin n) ℝ) :
    (Matrix.fromRows A B * (Matrix.fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rw [← det_mul_transpose_reindex_left finSumFinEquiv.symm (Matrix.fromRows A B), ← stackRows_def]
  exact det_mul_transpose_stackRows_le A B

private def sigmaFinSuccEquiv {k : ℕ} (u : Fin (k + 1) → ℕ) :
    ((i : Fin (k + 1)) × Fin (u i)) ≃
      ((i : Fin k) × Fin (u i.castSucc)) ⊕ Fin (u (Fin.last k)) where
  toFun p := Fin.lastCases (motive := fun i ↦ Fin (u i) →
      ((i : Fin k) × Fin (u i.castSucc)) ⊕ Fin (u (Fin.last k)))
    (fun r ↦ Sum.inr r) (fun j r ↦ Sum.inl ⟨j, r⟩) p.1 p.2
  invFun := Sum.elim (fun p ↦ ⟨p.1.castSucc, p.2⟩) (fun r ↦ ⟨Fin.last k, r⟩)
  left_inv p := by
    rcases p with ⟨i, r⟩
    revert r
    refine Fin.lastCases ?_ ?_ i
    · intro r
      simp
    · intro j r
      simp
  right_inv q := by
    rcases q with ⟨j, r⟩ | r <;> simp

/-- Vertical concatenation of `k` row blocks satisfies the volume inequality
`det (C * Cᵀ) ≤ ∏ i, det (A i * (A i)ᵀ)`. -/
theorem det_mul_transpose_blocks_le {k n : ℕ} {u : Fin k → ℕ}
    (A : (i : Fin k) → Matrix (Fin (u i)) (Fin n) ℝ) :
    let C : Matrix ((i : Fin k) × Fin (u i)) (Fin n) ℝ := Matrix.of fun p j ↦ A p.1 p.2 j
    (C * Cᵀ).det ≤ ∏ i : Fin k, (A i * (A i)ᵀ).det := by
  induction k with
  | zero =>
    dsimp only
    simp [Matrix.det_isEmpty]
  | succ k ih =>
    dsimp only
    set C : Matrix ((i : Fin (k + 1)) × Fin (u i)) (Fin n) ℝ := Matrix.of fun p j ↦ A p.1 p.2 j
    let ιPrev := (i : Fin k) × Fin (u i.castSucc)
    let Cprev : Matrix ιPrev (Fin n) ℝ := Matrix.of fun p j ↦ A p.1.castSucc p.2 j
    let ePrev : ιPrev ≃ Fin (Fintype.card ιPrev) := Fintype.equivFin ιPrev
    let CprevFin : Matrix (Fin (Fintype.card ιPrev)) (Fin n) ℝ := Cprev.submatrix ePrev.symm id
    let e : ((i : Fin (k + 1)) × Fin (u i)) ≃
        Fin (Fintype.card ιPrev) ⊕ Fin (u (Fin.last k)) :=
      (sigmaFinSuccEquiv u).trans (ePrev.sumCongr (Equiv.refl _))
    have hC_eq : C = (Matrix.fromRows CprevFin (A (Fin.last k))).submatrix e id := by
      ext ⟨i, r⟩ c
      revert r
      refine Fin.lastCases ?_ ?_ i
      · intro r
        simp [C, e, sigmaFinSuccEquiv]
      · intro j r
        simp [C, e, CprevFin, Cprev, sigmaFinSuccEquiv]
    have hstep1 : (C * Cᵀ).det ≤
        (CprevFin * CprevFinᵀ).det * (A (Fin.last k) * (A (Fin.last k))ᵀ).det := by
      rw [hC_eq, det_mul_transpose_reindex_left e]
      exact det_mul_transpose_fromRows_le CprevFin (A (Fin.last k))
    have hprev_eq : (CprevFin * CprevFinᵀ).det = (Cprev * Cprevᵀ).det :=
      det_mul_transpose_reindex_left ePrev.symm Cprev
    have hih : (Cprev * Cprevᵀ).det ≤ ∏ i : Fin k, (A i.castSucc * (A i.castSucc)ᵀ).det :=
      ih (fun i ↦ A i.castSucc)
    rw [Fin.prod_univ_castSucc]
    calc (C * Cᵀ).det
        ≤ (CprevFin * CprevFinᵀ).det * (A (Fin.last k) * (A (Fin.last k))ᵀ).det := hstep1
      _ = (Cprev * Cprevᵀ).det * (A (Fin.last k) * (A (Fin.last k))ᵀ).det := by rw [hprev_eq]
      _ ≤ (∏ i : Fin k, (A i.castSucc * (A i.castSucc)ᵀ).det) *
            (A (Fin.last k) * (A (Fin.last k))ᵀ).det :=
          mul_le_mul_of_nonneg_right hih (det_mul_transpose_nonneg (A (Fin.last k)))

/-- Partitioning the rows of `B : Matrix ι (Fin n) ℝ` into `k` blocks of sizes `u i` via an
equivalence `e : ι ≃ (i : Fin k) × Fin (u i)` bounds `det (B * Bᵀ)` above by the product of
the Gram determinants of the individual blocks. -/
theorem det_mul_transpose_le_prod_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k n : ℕ} {u : Fin k → ℕ} (e : ι ≃ (i : Fin k) × Fin (u i))
    (B : Matrix ι (Fin n) ℝ) :
    (B * Bᵀ).det ≤
      ∏ i : Fin k,
        (B.submatrix (fun r : Fin (u i) ↦ e.symm ⟨i, r⟩) id *
          (B.submatrix (fun r : Fin (u i) ↦ e.symm ⟨i, r⟩) id)ᵀ).det := by
  let A : (i : Fin k) → Matrix (Fin (u i)) (Fin n) ℝ :=
    fun i ↦ B.submatrix (fun r : Fin (u i) ↦ e.symm ⟨i, r⟩) id
  have hsub : B.submatrix e.symm id = Matrix.of fun p j ↦ A p.1 p.2 j := by
    ext ⟨i, r⟩ j
    rfl
  rw [← det_mul_transpose_reindex_left e.symm B, hsub]
  exact det_mul_transpose_blocks_le A

end Papers.arxiv_1902_05195
