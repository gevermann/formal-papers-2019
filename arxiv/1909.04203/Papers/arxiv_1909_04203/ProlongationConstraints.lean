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

public import Papers.arxiv_1909_04203.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Diffusion-Derived Distance Measures for Graphs: Prolongation Constraints

Frobenius norm contraction bounds, orthogonal projector identities, compactness of the Stiefel
prolongation set, and power-law sparsity transitivity for C. B. Scott and E. Mjolsness,
*Novel diffusion-derived distance measures for graphs* (`arXiv:1909.04203v1`, `GDWEC.tex`), built
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Frobenius norm & orthogonal projector identities (`GDWEC.tex:514-538`):
  `frobenius_norm_sq_eq_trace_transpose_mul`, `frobenius_norm_transpose`,
  `orthoProjector_symm_idem`, `frobenius_norm_sq_mul_left_of_isOrthoProlongation`,
  `frobenius_norm_mul_left_le_of_isOrthoProlongation`,
  `frobenius_norm_sq_eq_add_mul_sub_projector_of_isOrthoProlongation`,
  `frobenius_norm_sq_mul_right_of_isOrthoProlongation`,
  `frobenius_norm_mul_right_le_of_isOrthoProlongation`.
* Existence, symmetry, and compactness (`GDWEC.tex:381`, `461`, `936`):
  `exists_isOrthoProlongation_of_card_le`, `isOrthoProlongation_transpose_iff_of_card_eq`,
  `isCompact_isOrthoProlongation`.
* Sparsity transitivity & feasibility (`GDWEC.tex:445-452`, `490`):
  `entrySupportDegree_mul_le_of_forall_le`, `isSparseProlongation_mul`,
  `isTransitiveConstraint_isSparseProlongation`, `isSparseProlongation_one`,
  `not_isSparseProlongation_of_one_lt_card`, `exists_isSparseProlongation_of_two_le_rpow`,
  `isSparseProlongation_transpose_iff_of_card_eq`.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_1909_04203

/-! ### 1. Frobenius Norm Contraction, Compactness, and Sparsity (`GDWEC.tex:514-538`) -/

section ProlongationNormBounds

/-- The squared Frobenius norm of a real matrix `M` equals `trace (Mᵀ * M)`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul
    {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = (M.transpose * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Matrix transposition preserves the Frobenius norm. -/
theorem frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M.transpose‖ = ‖M‖ := by
  have hsq : ‖M.transpose‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.transpose_apply]
    exact Finset.sum_comm
  nlinarith [norm_nonneg M.transpose, norm_nonneg M]

private theorem orthoProjector_transpose {V₁ V₂ : Type*} [Fintype V₁] (P : Matrix V₂ V₁ ℝ) :
    (P * P.transpose).transpose = P * P.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry and idempotence of the orthogonal projector `P * Pᵀ` when `Pᵀ * P = 1`
(`GDWEC.tex:521`). -/
theorem orthoProjector_symm_idem {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) :
    (P * P.transpose).transpose = P * P.transpose ∧
      (P * P.transpose) * (P * P.transpose) = P * P.transpose := by
  refine ⟨orthoProjector_transpose P, ?_⟩
  rw [isOrthoProlongation_iff] at hP
  calc (P * P.transpose) * (P * P.transpose)
      = P * (P.transpose * P) * P.transpose := by simp only [Matrix.mul_assoc]
    _ = P * (1 : Matrix V₁ V₁ ℝ) * P.transpose := by rw [hP]
    _ = P * P.transpose := by rw [Matrix.mul_one]

/-- Left multiplication by a column-orthonormal prolongation matrix preserves the squared
Frobenius norm (`GDWEC.tex:515`, `520`). -/
theorem frobenius_norm_sq_mul_left_of_isOrthoProlongation
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix V₁ V₃ ℝ) :
    ‖P * M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [isOrthoProlongation_iff] at hP
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
  calc ((P * M).transpose * (P * M)).trace
      = (M.transpose * (P.transpose * P) * M).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (M.transpose * (1 : Matrix V₁ V₁ ℝ) * M).trace := by rw [hP]
    _ = (M.transpose * M).trace := by rw [Matrix.mul_one]

/-- Left multiplication by a column-orthonormal prolongation matrix does not increase the
Frobenius norm (`GDWEC.tex:515`). -/
theorem frobenius_norm_mul_left_le_of_isOrthoProlongation
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix V₁ V₃ ℝ) :
    ‖P * M‖ ≤ ‖M‖ := by
  have hsq := frobenius_norm_sq_mul_left_of_isOrthoProlongation hP M
  nlinarith [norm_nonneg (P * M), norm_nonneg M]

/-- Pythagorean decomposition of `‖M‖_F^2` along the orthogonal projector `P * Pᵀ` and its
complement `1 - P * Pᵀ` (`GDWEC.tex:530-535`). -/
theorem frobenius_norm_sq_eq_add_mul_sub_projector_of_isOrthoProlongation
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix V₃ V₂ ℝ) :
    ‖M‖ ^ 2 = ‖M * P‖ ^ 2 + ‖M * (1 - P * P.transpose)‖ ^ 2 := by
  let proj : Matrix V₂ V₂ ℝ := P * P.transpose
  have hproj_t : proj.transpose = proj := orthoProjector_transpose P
  have hproj_2 : proj * proj = proj := (orthoProjector_symm_idem hP).2
  have hQ_t : (1 - proj).transpose = 1 - proj := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hproj_t]
  have hQ_idem : (1 - proj) * (1 - proj) = 1 - proj := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, hproj_2, sub_self, sub_zero]
  have hMP : ‖M * P‖ ^ 2 = (M.transpose * M * proj).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]
    calc ((M * P).transpose * (M * P)).trace
        = (P.transpose * (M.transpose * M * P)).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((M.transpose * M * P) * P.transpose).trace := Matrix.trace_mul_comm _ _
      _ = (M.transpose * M * proj).trace := by simp only [proj, Matrix.mul_assoc]
  have hMQ : ‖M * (1 - proj)‖ ^ 2 = (M.transpose * M * (1 - proj)).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]
    calc ((M * (1 - proj)).transpose * (M * (1 - proj))).trace
        = ((1 - proj) * (M.transpose * M * (1 - proj))).trace := by
            rw [Matrix.transpose_mul, hQ_t]; simp only [Matrix.mul_assoc]
      _ = ((M.transpose * M * (1 - proj)) * (1 - proj)).trace := Matrix.trace_mul_comm _ _
      _ = (M.transpose * M * ((1 - proj) * (1 - proj))).trace := by simp only [Matrix.mul_assoc]
      _ = (M.transpose * M * (1 - proj)).trace := by rw [hQ_idem]
  change ‖M‖ ^ 2 = ‖M * P‖ ^ 2 + ‖M * (1 - proj)‖ ^ 2
  rw [frobenius_norm_sq_eq_trace_transpose_mul, hMP, hMQ, ← Matrix.trace_add,
    ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- Right multiplication by a column-orthonormal prolongation matrix does not increase the
squared Frobenius norm (`GDWEC.tex:515`, `530-536`). -/
theorem frobenius_norm_sq_mul_right_of_isOrthoProlongation
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix V₃ V₂ ℝ) :
    ‖M * P‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  classical
  have hdecomp := frobenius_norm_sq_eq_add_mul_sub_projector_of_isOrthoProlongation hP M
  linarith [sq_nonneg ‖M * (1 - P * P.transpose)‖]

/-- Right multiplication by a column-orthonormal prolongation matrix does not increase the
Frobenius norm (`GDWEC.tex:515`). -/
theorem frobenius_norm_mul_right_le_of_isOrthoProlongation
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix V₃ V₂ ℝ) :
    ‖M * P‖ ≤ ‖M‖ := by
  have hsq := frobenius_norm_sq_mul_right_of_isOrthoProlongation hP M
  nlinarith [norm_nonneg (M * P), norm_nonneg M]

private theorem isOrthoProlongation_reindex_standardEmbedding
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (e₁ : V₁ ≃ Fin (Fintype.card V₁)) (e₂ : V₂ ≃ Fin (Fintype.card V₂))
    (h : Fintype.card V₁ ≤ Fintype.card V₂) :
    IsOrthoProlongation (Matrix.of fun i j ↦ standardEmbeddingProlongation h (e₂ i) (e₁ j)) := by
  let P₀ := standardEmbeddingProlongation h
  have hP₀ : P₀.transpose * P₀ = 1 :=
    isOrthoProlongation_iff.mp (isOrthoProlongation_standardEmbedding h)
  rw [isOrthoProlongation_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ i : V₂, P₀ (e₂ i) (e₁ j₁) * P₀ (e₂ i) (e₁ j₂)) =
      ∑ i' : Fin (Fintype.card V₂), P₀ i' (e₁ j₁) * P₀ i' (e₁ j₂) :=
    Equiv.sum_comp e₂ fun i' ↦ P₀ i' (e₁ j₁) * P₀ i' (e₁ j₂)
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hsum]
  have hentry := congrFun (congrFun hP₀ (e₁ j₁)) (e₁ j₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simp only [Matrix.transpose_apply] at hentry
  simp only [hentry, e₁.injective.eq_iff]

/-- Whenever `|V₁| ≤ |V₂|`, there exists a column-orthonormal prolongation matrix
`P : Matrix V₂ V₁ ℝ` (`GDWEC.tex:381`, `461`). -/
theorem exists_isOrthoProlongation_of_card_le
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (h : Fintype.card V₁ ≤ Fintype.card V₂) :
    ∃ P : Matrix V₂ V₁ ℝ, IsOrthoProlongation P := by
  classical
  exact ⟨_, isOrthoProlongation_reindex_standardEmbedding
    (Fintype.equivFin V₁) (Fintype.equivFin V₂) h⟩

/-- On equal-cardinality vertex types, `IsOrthoProlongation` is invariant under matrix
transposition (`Pᵀ * P = 1 ↔ P * Pᵀ = 1`). -/
theorem isOrthoProlongation_transpose_iff_of_card_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (hcard : Fintype.card V₁ = Fintype.card V₂) (P : Matrix V₂ V₁ ℝ) :
    IsOrthoProlongation P ↔ IsOrthoProlongation P.transpose := by
  rw [isOrthoProlongation_iff, isOrthoProlongation_iff, Matrix.transpose_transpose]
  exact Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)

/-- The set `{P : Matrix V₂ V₁ ℝ | IsOrthoProlongation P}` of column-orthonormal prolongation
matrices coincides with `Matrix.stiefelMatrixSet V₂ V₁` and is therefore compact
(`GDWEC.tex:936`). -/
theorem isCompact_isOrthoProlongation
    (V₁ V₂ : Type*) [Finite V₁] [Fintype V₂] [DecidableEq V₁] :
    IsCompact {P : Matrix V₂ V₁ ℝ | IsOrthoProlongation P} := by
  rw [show {P : Matrix V₂ V₁ ℝ | IsOrthoProlongation P} = Matrix.stiefelMatrixSet V₂ V₁ from
    Set.ext fun _ ↦ isOrthoProlongation_iff_mem_stiefelMatrixSet]
  exact Matrix.isCompact_stiefelMatrixSet V₂ V₁

private theorem card_row_ne_zero_le_entrySupportDegree
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (M : Matrix V₂ V₁ ℝ) (a : V₂) (b : V₁) :
    (Finset.univ.filter fun l : V₁ ↦ M a l ≠ 0).card ≤ entrySupportDegree M a b := by
  classical
  rw [entrySupportDegree_def, ← Finset.card_image_of_injective
    (s := Finset.univ.filter fun l : V₁ ↦ M a l ≠ 0) (f := fun l : V₁ ↦ (a, l))
    (fun _ _ h ↦ (Prod.mk.inj h).2)]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2, Or.inl rfl⟩

private theorem card_col_ne_zero_le_entrySupportDegree
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (M : Matrix V₂ V₁ ℝ) (a : V₂) (b : V₁) :
    (Finset.univ.filter fun k : V₂ ↦ M k b ≠ 0).card ≤ entrySupportDegree M a b := by
  classical
  rw [entrySupportDegree_def, ← Finset.card_image_of_injective
    (s := Finset.univ.filter fun k : V₂ ↦ M k b ≠ 0) (f := fun k : V₂ ↦ (k, b))
    (fun _ _ h ↦ (Prod.mk.inj h).1)]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2, Or.inr rfl⟩

private theorem exists_mul_ne_zero_of_apply_ne_zero
    {V₁ V₂ V₃ : Type*} [Fintype V₂] (A : Matrix V₃ V₂ ℝ) (B : Matrix V₂ V₁ ℝ)
    {k : V₃} {l : V₁} (h : (A * B) k l ≠ 0) :
    ∃ m : V₂, A k m ≠ 0 ∧ B m l ≠ 0 := by
  rw [Matrix.mul_apply] at h
  by_contra hall
  push Not at hall
  exact h (Finset.sum_eq_zero fun m _ ↦
    if h1 : A k m = 0 then by simp [h1] else by simp [hall m h1])

private theorem card_biUnion_image_le {α β γ : Type*} [DecidableEq γ]
    (s : Finset α) (f : α → Finset β) (g : α → β → γ) {M : ℕ}
    (hM : ∀ a ∈ s, (f a).card ≤ M) :
    (s.biUnion fun a ↦ (f a).image (g a)).card ≤ s.card * M :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun a ha ↦
    Finset.card_image_le.trans (hM a ha)).trans (by simp))

/-- Submultiplicativity of maximum entrywise support degree under matrix multiplication
(`GDWEC.tex:447-449`): `max_{i,j} degree_{i,j}(P₃₂ * P₂₁) ≤
(max_{a,b} degree_{a,b}(P₃₂)) * (max_{c,d} degree_{c,d}(P₂₁))`. -/
theorem entrySupportDegree_mul_le_of_forall_le {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype V₃] {P₃₂ : Matrix V₃ V₂ ℝ} {P₂₁ : Matrix V₂ V₁ ℝ} {M₁ M₂ : ℕ}
    (hM₁ : ∀ a b, entrySupportDegree P₃₂ a b ≤ M₁)
    (hM₂ : ∀ c d, entrySupportDegree P₂₁ c d ≤ M₂) (i : V₃) (j : V₁) :
    entrySupportDegree (P₃₂ * P₂₁) i j ≤ M₁ * M₂ := by
  classical
  rw [entrySupportDegree_def]
  let S := Finset.univ.filter fun p : V₃ × V₁ ↦
    (P₃₂ * P₂₁) p.1 p.2 ≠ 0 ∧ (p.1 = i ∨ p.2 = j)
  suffices hScard : S.card ≤ M₁ * M₂ by simpa [S] using hScard
  by_cases hV₂ : IsEmpty V₂
  · have hS0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ (Finset.mem_filter.mp hp).2.1
        (by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun m _ ↦ (hV₂.false m).elim))
    omega
  obtain ⟨m₀⟩ := not_isEmpty_iff.mp hV₂
  let R_i := Finset.univ.filter fun m : V₂ ↦ P₃₂ i m ≠ 0
  let C_j := Finset.univ.filter fun m : V₂ ↦ P₂₁ m j ≠ 0
  have hr_le : R_i.card ≤ M₁ := (card_row_ne_zero_le_entrySupportDegree P₃₂ i m₀).trans (hM₁ i m₀)
  have hc_le : C_j.card ≤ M₂ := (card_col_ne_zero_le_entrySupportDegree P₂₁ m₀ j).trans (hM₂ m₀ j)
  have hS_row_le : (S.filter fun p : V₃ × V₁ ↦ p.1 = i).card ≤ R_i.card * M₂ := by
    refine (Finset.card_le_card fun p hp ↦ ?_).trans (card_biUnion_image_le R_i
      (fun m ↦ Finset.univ.filter fun l : V₁ ↦ P₂₁ m l ≠ 0) (fun _ l ↦ (i, l)) fun m _ ↦
      (card_row_ne_zero_le_entrySupportDegree P₂₁ m j).trans (hM₂ m j))
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpi⟩
    obtain ⟨m, hm1, hm2⟩ :=
      exists_mul_ne_zero_of_apply_ne_zero P₃₂ P₂₁ (Finset.mem_filter.mp hpS).2.1
    rw [hpi] at hm1
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩,
      Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2⟩,
        by ext <;> simp [hpi]⟩⟩
  have hcol_bound : ∀ m : V₂,
      (Finset.univ.filter fun k : V₃ ↦ P₃₂ k m ≠ 0 ∧ k ≠ i).card ≤ M₁ - R_i.card := fun m ↦ by
    let F := Finset.univ.filter fun k : V₃ ↦ P₃₂ k m ≠ 0 ∧ k ≠ i
    have hdisj : Disjoint (R_i.image fun m' : V₂ ↦ (i, m')) (F.image fun k : V₃ ↦ (k, m)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨k, hk, heq⟩
        exact (Finset.mem_filter.mp hk).2.2 (Prod.mk.inj heq).1
    have hsum_le : (R_i.image fun m' : V₂ ↦ (i, m')).card + (F.image fun k : V₃ ↦ (k, m)).card ≤
        M₁ := by
      rw [← Finset.card_union_of_disjoint hdisj]
      refine (Finset.card_le_card fun x hx ↦ ?_).trans
        (by simpa [entrySupportDegree_def] using hM₁ i m)
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨_, hm', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm').2, Or.inl rfl⟩
      · rcases Finset.mem_image.mp hx2 with ⟨_, hk, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1, Or.inr rfl⟩
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)] at hsum_le
    exact Nat.le_sub_of_add_le' hsum_le
  have hS_col_le : (S.filter fun p : V₃ × V₁ ↦ ¬ p.1 = i).card ≤ C_j.card * (M₁ - R_i.card) := by
    refine (Finset.card_le_card fun p hp ↦ ?_).trans (card_biUnion_image_le C_j
      (fun m ↦ Finset.univ.filter fun k : V₃ ↦ P₃₂ k m ≠ 0 ∧ k ≠ i) (fun _ k ↦ (k, j))
      fun m _ ↦ hcol_bound m)
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp_not_i⟩
    have hpS' := (Finset.mem_filter.mp hpS).2
    have hp_j : p.2 = j := hpS'.2.resolve_left hp_not_i
    obtain ⟨m, hm1, hm2⟩ := exists_mul_ne_zero_of_apply_ne_zero P₃₂ P₂₁ hpS'.1
    rw [hp_j] at hm2
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2⟩,
      Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hp_not_i⟩,
        by ext <;> simp [hp_j]⟩⟩
  calc S.card
      = (S.filter fun p : V₃ × V₁ ↦ p.1 = i).card +
          (S.filter fun p : V₃ × V₁ ↦ ¬ p.1 = i).card :=
        (Finset.card_filter_add_card_filter_not (fun p : V₃ × V₁ ↦ p.1 = i)).symm
    _ ≤ R_i.card * M₂ + C_j.card * (M₁ - R_i.card) := Nat.add_le_add hS_row_le hS_col_le
    _ ≤ R_i.card * M₂ + M₂ * (M₁ - R_i.card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hc_le) _
    _ = M₁ * M₂ := by zify [hr_le]; ring

/-- `IsSparseProlongation s` is a transitive constraint whenever all vertex sets are nonempty
(`GDWEC.tex:445-452`). -/
theorem isSparseProlongation_mul (s : ℝ)
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [Nonempty V₁] [Nonempty V₂] [Nonempty V₃] [DecidableEq V₁] [DecidableEq V₂]
    {P₃₂ : Matrix V₃ V₂ ℝ} {P₂₁ : Matrix V₂ V₁ ℝ}
    (h₃₂ : IsSparseProlongation s P₃₂) (h₂₁ : IsSparseProlongation s P₂₁) :
    IsSparseProlongation s (P₃₂ * P₂₁) := by
  rw [isSparseProlongation_iff s] at h₃₂ h₂₁ ⊢
  refine ⟨h₃₂.1.mul h₂₁.1, fun i j ↦ ?_⟩
  let n₁ : ℝ := Fintype.card V₁
  let n₂ : ℝ := Fintype.card V₂
  let n₃ : ℝ := Fintype.card V₃
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hn₃ : 0 < n₃ := Nat.cast_pos.mpr Fintype.card_pos
  let f₁ : V₃ × V₂ → ℕ := fun p ↦ entrySupportDegree P₃₂ p.1 p.2
  let f₂ : V₂ × V₁ → ℕ := fun p ↦ entrySupportDegree P₂₁ p.1 p.2
  let M₁ : ℕ := Finset.univ.sup f₁
  let M₂ : ℕ := Finset.univ.sup f₂
  have hdeg_le : entrySupportDegree (P₃₂ * P₂₁) i j ≤ M₁ * M₂ :=
    entrySupportDegree_mul_le_of_forall_le
      (fun a b ↦ Finset.le_sup (f := f₁) (Finset.mem_univ (a, b)))
      (fun c d ↦ Finset.le_sup (f := f₂) (Finset.mem_univ (c, d))) i j
  obtain ⟨⟨a, b⟩, _, hab⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f₁
  obtain ⟨⟨c, d⟩, _, hcd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f₂
  have hM₁_le : (M₁ : ℝ) ≤ (n₃ / n₂) ^ s := by simpa [M₁, f₁, hab] using h₃₂.2 a b
  have hM₂_le : (M₂ : ℝ) ≤ (n₂ / n₁) ^ s := by simpa [M₂, f₂, hcd] using h₂₁.2 c d
  have hprod_rpow : (n₃ / n₂) ^ s * (n₂ / n₁) ^ s = (n₃ / n₁) ^ s := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  calc (entrySupportDegree (P₃₂ * P₂₁) i j : ℝ)
      ≤ ((M₁ * M₂ : ℕ) : ℝ) := Nat.cast_le.mpr hdeg_le
    _ = (M₁ : ℝ) * (M₂ : ℝ) := Nat.cast_mul M₁ M₂
    _ ≤ (n₃ / n₂) ^ s * (n₂ / n₁) ^ s :=
        mul_le_mul hM₁_le hM₂_le (Nat.cast_nonneg _) (by positivity)
    _ = (n₃ / n₁) ^ s := hprod_rpow

private theorem nonempty_of_isOrthoProlongation {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    [Nonempty V₁] {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) : Nonempty V₂ := by
  by_contra hV₂_empty
  rw [not_nonempty_iff] at hV₂_empty
  obtain ⟨x⟩ := ‹Nonempty V₁›
  have hxx := congrFun (congrFun (isOrthoProlongation_iff.mp hP) x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hxx
  have hzero : (∑ i : V₂, P.transpose x i * P i x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hV₂_empty.false i |>.elim
  linarith

/-- `IsSparseProlongation s` is a transitive constraint across all finite vertex types
(`GDWEC.tex:445-452`). -/
theorem isTransitiveConstraint_isSparseProlongation (s : ℝ) :
    IsTransitiveConstraint (fun P ↦ IsSparseProlongation s P) := by
  rw [isTransitiveConstraint_iff]
  intro V₁ V₂ V₃ _ _ _ _ _ _ P₃₂ P₂₁ h₃₂ h₂₁
  by_cases hV₁ : IsEmpty V₁
  · rw [isSparseProlongation_iff s] at h₃₂ h₂₁ ⊢
    exact ⟨h₃₂.1.mul h₂₁.1, fun _ j ↦ hV₁.false j |>.elim⟩
  · have hne₁ : Nonempty V₁ := not_isEmpty_iff.mp hV₁
    have hne₂ : Nonempty V₂ :=
      nonempty_of_isOrthoProlongation ((isSparseProlongation_iff s).mp h₂₁).1
    have hne₃ : Nonempty V₃ :=
      nonempty_of_isOrthoProlongation ((isSparseProlongation_iff s).mp h₃₂).1
    exact isSparseProlongation_mul s h₃₂ h₂₁

/-- On a subsingleton vertex type (`|V| ≤ 1`), the identity matrix `(1 : Matrix V V ℝ)` satisfies
`IsSparseProlongation s` for every `s : ℝ`. -/
theorem isSparseProlongation_one
    (s : ℝ) (V : Type*) [Fintype V] [DecidableEq V] [Subsingleton V] :
    IsSparseProlongation s (1 : Matrix V V ℝ) := by
  classical
  rw [isSparseProlongation_iff s]
  refine ⟨isOrthoProlongation_one V, fun i j ↦ ?_⟩
  obtain rfl := Subsingleton.elim i j
  have hdeg1 : entrySupportDegree (1 : Matrix V V ℝ) i i ≤ 1 := by
    rw [entrySupportDegree_def]
    exact Finset.card_le_one.mpr fun p₁ _ p₂ _ ↦ Subsingleton.elim p₁ p₂
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [div_self hV_ne, Real.one_rpow]
  exact_mod_cast hdeg1

/-- On any vertex type with `1 < Fintype.card V`, every column-orthonormal square matrix
`P : Matrix V V ℝ` has at least two nonzero entries in some row-column union `(i, j)`, so
`IsSparseProlongation s P` fails for every `s : ℝ`. -/
theorem not_isSparseProlongation_of_one_lt_card
    {V : Type*} [Fintype V] [DecidableEq V] (hcard : 1 < Fintype.card V)
    (s : ℝ) (P : Matrix V V ℝ) : ¬ IsSparseProlongation s P := by
  classical
  rw [isSparseProlongation_iff s, isOrthoProlongation_iff]
  rintro ⟨hP_ortho, hP_sparse⟩
  obtain ⟨j₁, j₂, hj_ne⟩ := Fintype.one_lt_card_iff.mp hcard
  have hex_col : ∀ j : V, ∃ i : V, P i j ≠ 0 := fun j ↦ by
    by_contra hall; push Not at hall
    have h1 := congrFun (congrFun hP_ortho j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : (∑ i : V, P.transpose j i * P i j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    linarith
  obtain ⟨i₁, hi₁⟩ := hex_col j₁
  obtain ⟨i₂, hi₂⟩ := hex_col j₂
  have hdeg2 : 2 ≤ entrySupportDegree P i₁ j₂ := by
    rw [entrySupportDegree_def]
    have hpair : ({(i₁, j₁), (i₂, j₂)} : Finset (V × V)).card = 2 :=
      Finset.card_pair fun heq ↦ hj_ne (Prod.mk.inj heq).2
    refine hpair ▸ Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁, Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂, Or.inr rfl⟩
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle := hP_sparse i₁ j₂
  rw [div_self hV_ne, Real.one_rpow] at hle
  have h2 : (2 : ℝ) ≤ (entrySupportDegree P i₁ j₂ : ℝ) := by exact_mod_cast hdeg2
  linarith

/-- Whenever `|V₁| ≤ |V₂|` and `2 ≤ (|V₂| / |V₁|) ^ s`, the zero-padded isometric embedding
provides a witness satisfying `IsSparseProlongation s`. -/
theorem exists_isSparseProlongation_of_two_le_rpow
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (s : ℝ) (hcard : Fintype.card V₁ ≤ Fintype.card V₂)
    (hpow : (2 : ℝ) ≤ ((Fintype.card V₂ : ℝ) / (Fintype.card V₁ : ℝ)) ^ s) :
    ∃ P : Matrix V₂ V₁ ℝ, IsSparseProlongation s P := by
  classical
  let e₁ := Fintype.equivFin V₁
  let e₂ := Fintype.equivFin V₂
  let P : Matrix V₂ V₁ ℝ := Matrix.of fun i j ↦ standardEmbeddingProlongation hcard (e₂ i) (e₁ j)
  refine ⟨P, (isSparseProlongation_iff s).mpr
    ⟨isOrthoProlongation_reindex_standardEmbedding e₁ e₂ hcard, fun i j ↦ ?_⟩⟩
  have hdeg : entrySupportDegree P i j ≤ 2 := by
    rw [entrySupportDegree_def]
    let A₁ := (Finset.univ.filter fun l : V₁ ↦ (e₂ i : ℕ) = (e₁ l : ℕ)).image fun l ↦ (i, l)
    let A₂ := (Finset.univ.filter fun k : V₂ ↦ (e₂ k : ℕ) = (e₁ j : ℕ)).image fun k ↦ (k, j)
    have hsub : (Finset.univ.filter fun p : V₂ × V₁ ↦ P p.1 p.2 ≠ 0 ∧ (p.1 = i ∨ p.2 = j)) ⊆
        A₁ ∪ A₂ := fun p hp ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hne, hrc⟩
      simp only [P, Matrix.of_apply, standardEmbeddingProlongation_apply] at hne
      have heq : (e₂ p.1 : ℕ) = (e₁ p.2 : ℕ) := by
        by_contra hneq; exact hne (ite_eq_right_iff.mpr fun h ↦ (hneq h).elim)
      rcases hrc with rfl | rfl
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩)
    have hA₁ : A₁.card ≤ 1 := Finset.card_image_le.trans (Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
      e₁.injective (Fin.ext ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)))
    have hA₂ : A₂.card ≤ 1 := Finset.card_image_le.trans (Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
      e₂.injective (Fin.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le A₁ A₂).trans (Nat.add_le_add hA₁ hA₂))
  exact le_trans (by exact_mod_cast hdeg) hpow

/-- On equal-cardinality vertex types, `IsSparseProlongation s` is invariant under matrix
transposition. -/
theorem isSparseProlongation_transpose_iff_of_card_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (s : ℝ) (hcard : Fintype.card V₁ = Fintype.card V₂) (P : Matrix V₂ V₁ ℝ) :
    IsSparseProlongation s P ↔ IsSparseProlongation s P.transpose := by
  have hdeg_symm : ∀ (M : Matrix V₂ V₁ ℝ) (i : V₂) (j : V₁),
      entrySupportDegree M.transpose j i = entrySupportDegree M i j := fun M i j ↦ by
    rw [entrySupportDegree_def, entrySupportDegree_def]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ let ⟨hne, hrc⟩ := (Finset.mem_filter.mp hp).2
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hrc.symm⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun p hp ↦ let ⟨hne, hrc⟩ := (Finset.mem_filter.mp hp).2
        ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hrc.symm⟩, rfl⟩)
  rw [isSparseProlongation_iff s, isSparseProlongation_iff s,
    isOrthoProlongation_transpose_iff_of_card_eq hcard P]
  refine and_congr_right fun _ ↦ ?_
  rw [hcard]
  exact ⟨fun h j i ↦ (hdeg_symm P i j).symm ▸ h i j, fun h i j ↦ hdeg_symm P i j ▸ h j i⟩

end ProlongationNormBounds

end Papers.arxiv_1909_04203
