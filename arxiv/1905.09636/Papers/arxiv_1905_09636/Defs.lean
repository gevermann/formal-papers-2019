module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Column Bases, Basic Solutions, and Gauss-Reduced Tableaux

This module formalizes the foundational objects of Section 1 and Section 2 of
R. Grothmann, *A Simple Rule to find a Basic Feasible Solution* (`arXiv:1905.09636v1`):

1. **Standard-form LP predicates (`IsPrimalFeasible`, `IsPrimalOptimal`)**: primal feasibility
   $Ax = b, x \ge 0$ and primal optimality $\min \{c^\top x : Ax = b, x \ge 0\}$.
2. **Column bases (`ColumnBase`)**: strictly increasing tuples $j_0 < \dots < j_{m-1}$ of
   column indices (`Fin m ↪o Fin n`) whose corresponding $m \times m$ column submatrix $A_J$ is
   nonsingular (`IsUnit (A.submatrix id J.toEmb).det`).
3. **Gauss-reduced tableau (`tildeA`, `tildeB`)**: the reduced system
   $\tilde{A} = A_J^{-1} A$, $\tilde{b} = A_J^{-1} b$, equivalence
   $Ax = b \iff \tilde{A}x = \tilde{b}$, and $\tilde{A}_{i, J(k)} = \delta_{i, k}$.
4. **Basic solutions (`basicSolution`)**: the vector $x \in K^n$ with $x_{J(i)} = \tilde{b}_i$ and
   $x_j = 0$ for $j \notin \mathrm{range}(J)$, satisfying $Ax = b$, together with equivalence
   between primal feasibility and nonnegativity of $\tilde{b}$.
5. **Existence from full row rank (`exists_columnBase_of_rank_eq`)** and **extended Phase-I
   problem (PE)** (`extendedMatrix`, `extendedCost`, `feasible_iff_extended_optimal_zero`).

## Main declarations

- `Papers.arxiv_1905_09636.IsPrimalFeasible`, `Papers.arxiv_1905_09636.IsPrimalOptimal`.
- `Papers.arxiv_1905_09636.ColumnBase`: sorted column base of `A : Matrix (Fin m) (Fin n) K`.
- `Papers.arxiv_1905_09636.baseSubmatrix`, `Papers.arxiv_1905_09636.tildeA`,
  `Papers.arxiv_1905_09636.tildeB`, `Papers.arxiv_1905_09636.basicSolution`.
- `Papers.arxiv_1905_09636.mulVec_basicSolution`,
  `Papers.arxiv_1905_09636.isPrimalFeasible_basicSolution_iff`,
  `Papers.arxiv_1905_09636.mulVec_eq_iff_tildeA_mulVec_eq`,
  `Papers.arxiv_1905_09636.exists_columnBase_of_rank_eq`,
  `Papers.arxiv_1905_09636.feasible_iff_extended_optimal_zero`.

## Source correspondence

Source `main.tex` (`arXiv:1905.09636v1`):
- Section 1 (lines 33–73): standard-form LP `(P)`, column base `J`, basic solution
  `x_J = A_J⁻¹ b`, `x_j = 0` for `j ∉ J`, feasibility check `x ≥ 0`, and extended problem `(PE)`.
- Section 2 (lines 92–99, 117–120): Gauss-reduced tableau `\tilde{A} = A_J⁻¹ A`,
  `\tilde{b} = A_J⁻¹ b`, `x_J = \tilde{b}`, unit columns in `\tilde{A}`, and equivalence
  `Ax = b ↔ \tilde{A}x = \tilde{b}`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1905_09636

/-! ### Standard-form LP feasibility and optimality -/

section StandardFormLP

variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a standard-form LP: `A *ᵥ x = b` and `0 ≤ x j` for all `j`. -/
@[expose] def IsPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  A *ᵥ x = b ∧ ∀ j, 0 ≤ x j

lemma isPrimalFeasible_iff {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsPrimalFeasible A b x ↔ A *ᵥ x = b ∧ ∀ j, 0 ≤ x j := .rfl

/-- A primal feasible vector satisfies the equality constraints `A *ᵥ x = b`. -/
theorem IsPrimalFeasible.mulVec_eq {A : Matrix m n R} {b : m → R} {x : n → R}
    (hx : IsPrimalFeasible A b x) : A *ᵥ x = b := hx.1

/-- Every coordinate of a primal feasible vector is nonnegative. -/
theorem IsPrimalFeasible.nonneg {A : Matrix m n R} {b : m → R} {x : n → R}
    (hx : IsPrimalFeasible A b x) (j : n) : 0 ≤ x j := hx.2 j

/-- Primal optimality for a standard-form LP: `x` is primal feasible and minimizes `c ⬝ᵥ x`. -/
@[expose] def IsPrimalOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) : Prop :=
  IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isPrimalOptimal_iff {A : Matrix m n R} {b : m → R} {c x : n → R} :
    IsPrimalOptimal A b c x ↔
      IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- A primal optimal vector is primal feasible. -/
theorem IsPrimalOptimal.isPrimalFeasible {A : Matrix m n R} {b : m → R} {c x : n → R}
    (hx : IsPrimalOptimal A b c x) : IsPrimalFeasible A b x := hx.1

/-- A primal optimal vector minimizes `c ⬝ᵥ x` over all primal feasible vectors. -/
theorem IsPrimalOptimal.le_dotProduct {A : Matrix m n R} {b : m → R} {c x x' : n → R}
    (hx : IsPrimalOptimal A b c x) (hx' : IsPrimalFeasible A b x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' :=
  hx.2 x' hx'

end StandardFormLP

/-! ### Column bases and basic submatrices -/

section ColumnBaseDefs

variable {m n : ℕ} {K : Type*} [CommRing K]

/-- A sorted column base of an `m × n` matrix `A`: a strictly increasing tuple
`j₀ < j₁ < ⋯ < j_{m-1}` of column indices (`Fin m ↪o Fin n`) such that the `m × m`
submatrix `A.submatrix id toEmb` is invertible (`IsUnit det`). -/
@[ext]
structure ColumnBase (A : Matrix (Fin m) (Fin n) K) where
  /-- The strictly increasing selection of `m` column indices in `Fin n`. -/
  toEmb : Fin m ↪o Fin n
  /-- Nonsingularity of the selected `m × m` column submatrix. -/
  isUnit_det : IsUnit (A.submatrix id toEmb).det

/-- The `m × m` submatrix of `A` formed by the columns in a column base `J`. -/
def baseSubmatrix {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    Matrix (Fin m) (Fin m) K :=
  A.submatrix id J.toEmb

lemma baseSubmatrix_def {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    baseSubmatrix J = A.submatrix id J.toEmb := by rfl

@[simp, grind =]
lemma baseSubmatrix_apply {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) (i k : Fin m) :
    baseSubmatrix J i k = A i (J.toEmb k) := by rfl

/-- The basis submatrix `baseSubmatrix J` is invertible in the matrix ring. -/
theorem isUnit_baseSubmatrix {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    IsUnit (baseSubmatrix J) :=
  (Matrix.isUnit_iff_isUnit_det (baseSubmatrix J)).2 J.isUnit_det

/-- The finset of column indices selected by a column base `J`. -/
def ColumnBase.support {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) : Finset (Fin n) :=
  Finset.univ.image J.toEmb

lemma ColumnBase.support_def {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    J.support = Finset.univ.image J.toEmb := by rfl

@[simp]
lemma ColumnBase.mem_support_iff {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) {j : Fin n} :
    j ∈ J.support ↔ j ∈ Set.range J.toEmb := by
  simp [ColumnBase.support_def]

@[simp]
lemma ColumnBase.card_support {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    J.support.card = m := by
  rw [ColumnBase.support_def, Finset.card_image_of_injective _ J.toEmb.injective,
    Finset.card_univ, Fintype.card_fin]

theorem ColumnBase.support_injective {A : Matrix (Fin m) (Fin n) K} :
    Function.Injective (ColumnBase.support (A := A)) := by
  intro J₁ J₂ hsupp
  ext k
  have h1 : J₁.toEmb = J₁.support.orderEmbOfFin J₁.card_support :=
    Finset.orderEmbOfFin_unique' J₁.card_support (fun i ↦ by simp)
  have h2 : J₂.toEmb = J₂.support.orderEmbOfFin J₂.card_support :=
    Finset.orderEmbOfFin_unique' J₂.card_support (fun i ↦ by simp)
  rw [h1, h2]
  simp only [hsupp]

noncomputable instance instFintypeColumnBase {A : Matrix (Fin m) (Fin n) K} :
    Fintype (ColumnBase A) :=
  Fintype.ofInjective ColumnBase.support ColumnBase.support_injective

end ColumnBaseDefs

/-! ### Gauss-reduced tableau and basic solutions -/

section Tableau

variable {m n : ℕ} {K : Type*} [Field K]

/-- Left inverse of `baseSubmatrix J` multiplied with `baseSubmatrix J` is the identity. -/
@[simp]
theorem inv_baseSubmatrix_mul {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    (baseSubmatrix J)⁻¹ * baseSubmatrix J = 1 :=
  Matrix.nonsing_inv_mul _ J.isUnit_det

/-- Right inverse of `baseSubmatrix J` multiplied with `baseSubmatrix J` is the identity. -/
@[simp]
theorem mul_inv_baseSubmatrix {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    baseSubmatrix J * (baseSubmatrix J)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ J.isUnit_det

/-- The Gauss-reduced constraint matrix `Ã = A_J⁻¹ * A` associated with a column base `J`. -/
noncomputable def tildeA (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) :
    Matrix (Fin m) (Fin n) K :=
  (baseSubmatrix J)⁻¹ * A

lemma tildeA_def (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) :
    tildeA A J = (baseSubmatrix J)⁻¹ * A := by rfl

/-- The Gauss-reduced right-hand side `b̃ = A_J⁻¹ *ᵥ b` associated with a column base `J`. -/
noncomputable def tildeB (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A) :
    Fin m → K :=
  (baseSubmatrix J)⁻¹ *ᵥ b

lemma tildeB_def (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A) :
    tildeB A b J = (baseSubmatrix J)⁻¹ *ᵥ b := by rfl

/-- Multiplying `tildeA A J` on the left by `baseSubmatrix J` recovers `A`. -/
@[simp]
theorem baseSubmatrix_mul_tildeA (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) :
    baseSubmatrix J * tildeA A J = A := by
  rw [tildeA_def, ← Matrix.mul_assoc, mul_inv_baseSubmatrix, Matrix.one_mul]

/-- Multiplying `tildeB A b J` on the left by `baseSubmatrix J` recovers `b`. -/
@[simp]
theorem baseSubmatrix_mulVec_tildeB (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) :
    baseSubmatrix J *ᵥ tildeB A b J = b := by
  rw [tildeB_def, Matrix.mulVec_mulVec, mul_inv_baseSubmatrix, Matrix.one_mulVec]

/-- In the Gauss-reduced matrix `tildeA A J`, the columns indexed by `J.toEmb k` form the
identity matrix `I_m` in order (`(tildeA A J) i (J.toEmb k) = if i = k then 1 else 0`). -/
@[simp]
theorem tildeA_apply_base (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i k : Fin m) :
    tildeA A J i (J.toEmb k) = if i = k then 1 else 0 := by
  have hsub : (tildeA A J).submatrix id J.toEmb = 1 := by
    ext r c
    simp only [tildeA_def, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact congr_fun (congr_fun (inv_baseSubmatrix_mul J) r) c
  have h := congr_fun (congr_fun hsub i) k
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h
  exact h

/-- Equivalence of linear systems `A *ᵥ x = b ↔ tildeA A J *ᵥ x = tildeB A b J`. -/
theorem mulVec_eq_iff_tildeA_mulVec_eq (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) (x : Fin n → K) :
    A *ᵥ x = b ↔ tildeA A J *ᵥ x = tildeB A b J := by
  constructor
  · intro h
    rw [tildeA_def, tildeB_def, ← Matrix.mulVec_mulVec, h]
  · intro h
    calc A *ᵥ x = (baseSubmatrix J * tildeA A J) *ᵥ x := by rw [baseSubmatrix_mul_tildeA]
      _ = baseSubmatrix J *ᵥ (tildeA A J *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = baseSubmatrix J *ᵥ tildeB A b J := by rw [h]
      _ = b := baseSubmatrix_mulVec_tildeB A b J

/-- The basic solution `x ∈ K^n` associated with a column base `J`:
`x (J.toEmb i) = tildeB A b J i` on basic coordinates and `x j = 0` for `j ∉ Set.range J.toEmb`. -/
noncomputable def basicSolution (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) : Fin n → K :=
  fun j ↦ if hj : j ∈ Set.range J.toEmb then tildeB A b J (Classical.choose hj) else 0

lemma basicSolution_def (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A) :
    basicSolution A b J =
      fun j ↦ if hj : j ∈ Set.range J.toEmb then tildeB A b J (Classical.choose hj) else 0 := by
  rfl

@[simp]
lemma basicSolution_apply_base (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) (i : Fin m) :
    basicSolution A b J (J.toEmb i) = tildeB A b J i := by
  have hi : J.toEmb i ∈ Set.range J.toEmb := ⟨i, rfl⟩
  simp only [basicSolution_def, hi, ↓reduceDIte]
  congr 1
  exact J.toEmb.injective (Classical.choose_spec hi)

@[simp]
lemma basicSolution_apply_of_notMem_range (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) {j : Fin n} (hj : j ∉ Set.range J.toEmb) :
    basicSolution A b J j = 0 := by
  simp only [basicSolution_def, hj, ↓reduceDIte]

/-- Every basic solution satisfies the equality constraint `A *ᵥ (basicSolution A b J) = b`. -/
theorem mulVec_basicSolution (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) :
    A *ᵥ basicSolution A b J = b := by
  rw [mulVec_eq_iff_tildeA_mulVec_eq A b J]
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ J.support →
      tildeA A J i j * basicSolution A b J j = 0 := by
    intro j _ hj
    rw [J.mem_support_iff] at hj
    rw [basicSolution_apply_of_notMem_range A b J hj, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ J.support) hzero]
  rw [ColumnBase.support_def, Finset.sum_image (fun a _ b _ hab ↦ J.toEmb.injective hab)]
  simp only [tildeA_apply_base, basicSolution_apply_base, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- A basic solution is primal feasible (`IsPrimalFeasible`) if and only if
all coordinates of `tildeB A b J` are nonnegative. -/
theorem isPrimalFeasible_basicSolution_iff [LinearOrder K]
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A) :
    IsPrimalFeasible A b (basicSolution A b J) ↔
      ∀ i : Fin m, 0 ≤ tildeB A b J i := by
  rw [isPrimalFeasible_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨mulVec_basicSolution A b J, fun j ↦ ?_⟩⟩
  · simpa only [basicSolution_apply_base] using h.2 (J.toEmb i)
  · by_cases hj : j ∈ Set.range J.toEmb
    · obtain ⟨i, rfl⟩ := hj
      rw [basicSolution_apply_base]
      exact h i
    · rw [basicSolution_apply_of_notMem_range A b J hj]

end Tableau

/-! ### Existence of a column base from full row rank -/

section FullRowRank

variable {m n : ℕ} {K : Type*} [Field K]

/-- A square matrix `M : Matrix (Fin m) (Fin m) K` over a field with linearly independent columns
has `IsUnit M.det`. -/
theorem isUnit_det_of_linearIndependent_cols {M : Matrix (Fin m) (Fin m) K}
    (hli : LinearIndependent K M.col) :
    IsUnit M.det := by
  have hrank : M.rank = Fintype.card (Fin m) := by
    rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span.mp hli,
      Set.finrank]
  have hsurj : M.mulVec.Surjective := (Matrix.mulVec_surjective_iff_rank_eq_card).2 hrank
  choose colB hcolB using fun j : Fin m ↦ hsurj (Pi.single j 1)
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ colB j i
  have hMB : M * B = 1 := by
    ext i j
    have hj := congr_fun (hcolB j) i
    simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj
  have hdet : M.det * B.det = 1 := by
    rw [← Matrix.det_mul, hMB, Matrix.det_one]
  exact IsUnit.of_mul_eq_one B.det hdet

/-- If an `m × n` matrix `A` over a field has full row rank `A.rank = m`, then `A` admits at
least one sorted column base `ColumnBase A`. -/
theorem exists_columnBase_of_rank_eq (A : Matrix (Fin m) (Fin n) K) (hrank : A.rank = m) :
    Nonempty (ColumnBase A) := by
  classical
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' K A.col
  have hfin_κ : Finite κ := Finite.of_injective a ha_inj
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_κ : Fintype.card κ = m := by
    have hsp : Module.finrank K (Submodule.span K (Set.range (A.col ∘ a))) = Fintype.card κ := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp ha_li, Set.finrank]
    rw [ha_span, ← A.rank_eq_finrank_span_cols, hrank] at hsp
    exact hsp.symm
  let s : Finset (Fin n) := Finset.univ.image a
  have hs_card : s.card = m := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, hcard_κ]
  let J : Fin m ↪o Fin n := s.orderEmbOfFin hs_card
  have hJ_li : LinearIndependent K (A.col ∘ J) := by
    have hmem : ∀ i : Fin m, J i ∈ s := fun i ↦ Finset.orderEmbOfFin_mem s hs_card i
    choose f hf using fun i ↦ Finset.mem_image.mp (hmem i)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfeq
      apply J.injective
      rw [← (hf i₁).2, ← (hf i₂).2, hfeq]
    have hcomp : A.col ∘ J = (A.col ∘ a) ∘ f := by
      ext i r
      simp [(hf i).2]
    rw [hcomp]
    exact ha_li.comp f hf_inj
  have hcol : (A.submatrix id J).col = A.col ∘ J := by
    ext i r
    rfl
  exact ⟨⟨J, isUnit_det_of_linearIndependent_cols (hcol ▸ hJ_li)⟩⟩

end FullRowRank

/-! ### Extended Phase-I problem (PE) from Section 1 -/

section ExtendedPhaseOne

variable {m n : ℕ} {K : Type*} [Field K]

/-- Combine `x : Fin n → K` and `t : Fin m → K` into a single vector `Fin (n + m) → K`
via `finSumFinEquiv`. -/
def appendVec (x : Fin n → K) (t : Fin m → K) : Fin (n + m) → K :=
  Sum.elim x t ∘ finSumFinEquiv.symm

omit [Field K] in
@[simp]
lemma appendVec_castAdd (x : Fin n → K) (t : Fin m → K) (j : Fin n) :
    appendVec x t (Fin.castAdd m j) = x j := by
  simp [appendVec]

omit [Field K] in
@[simp]
lemma appendVec_natAdd (x : Fin n → K) (t : Fin m → K) (i : Fin m) :
    appendVec x t (Fin.natAdd n i) = t i := by
  simp [appendVec]

/-- The constraint matrix `[A | I_m] : Matrix (Fin m) (Fin (n + m)) K` of the extended
Phase-I problem `(PE)`. -/
def extendedMatrix (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin (n + m)) K :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm j with
    | .inl c => A i c
    | .inr r => if i = r then 1 else 0

/-- The objective vector `(0, 1) : Fin (n + m) → K` minimizing `∑ i, t i` in `(PE)`. -/
def extendedCost (m n : ℕ) (K : Type*) [Zero K] [One K] : Fin (n + m) → K :=
  appendVec (fun _ ↦ 0) (fun _ ↦ 1)

@[simp]
lemma extendedMatrix_mulVec_appendVec (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K)
    (t : Fin m → K) :
    extendedMatrix A *ᵥ appendVec x t = A *ᵥ x + t := by
  ext i
  simp only [extendedMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [appendVec]

@[simp]
lemma extendedCost_dotProduct_appendVec (x : Fin n → K) (t : Fin m → K) :
    extendedCost m n K ⬝ᵥ appendVec x t = ∑ i : Fin m, t i := by
  simp only [extendedCost, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [appendVec]

/-- The initial slack column base `J_slack i = Fin.natAdd n i` of `(PE)`, whose submatrix
is the identity matrix `1 : Matrix (Fin m) (Fin m) K`. -/
def slackColumnBase (A : Matrix (Fin m) (Fin n) K) : ColumnBase (extendedMatrix A) where
  toEmb := OrderEmbedding.ofStrictMono (Fin.natAdd n) (fun _ _ h ↦ Nat.add_lt_add_left h n)
  isUnit_det := by
    have hsub : (extendedMatrix A).submatrix id
        (OrderEmbedding.ofStrictMono (Fin.natAdd n) (fun _ _ h ↦ Nat.add_lt_add_left h n)) =
        1 := by
      ext i r
      have hsymm : finSumFinEquiv.symm (Fin.natAdd n r) = Sum.inr r :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      simp only [Matrix.submatrix_apply, id_eq, extendedMatrix, Matrix.of_apply, Matrix.one_apply]
      change (match finSumFinEquiv.symm (Fin.natAdd n r) with
        | .inl c => A i c
        | .inr s => if i = s then 1 else 0) = if i = r then 1 else 0
      rw [hsymm]
    rw [hsub, Matrix.det_one]
    exact isUnit_one

/-- When `0 ≤ b`, `(x, t) = (0, b)` is primal feasible for the extended Phase-I problem `(PE)`. -/
theorem extended_initial_primalFeasible [LinearOrder K]
    (A : Matrix (Fin m) (Fin n) K) {b : Fin m → K} (hb : ∀ i, 0 ≤ b i) :
    IsPrimalFeasible (extendedMatrix A) b (appendVec 0 b) := by
  rw [isPrimalFeasible_iff]
  refine ⟨by simp, fun j ↦ ?_⟩
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl c => simp
  | inr i => simpa using hb i

/-- Proposition from Section 1 (`arXiv:1905.09636v1`, lines 70–71): `(P)` has a primal feasible
point if and only if `(PE)` has an optimal solution with minimal value `0`. -/
theorem feasible_iff_extended_optimal_zero [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∃ x : Fin n → K, IsPrimalFeasible A b x) ↔
      ∃ z : Fin (n + m) → K,
        IsPrimalOptimal (extendedMatrix A) b (extendedCost m n K) z ∧
          extendedCost m n K ⬝ᵥ z = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨appendVec x 0, ?_, by simp⟩
    rw [isPrimalOptimal_iff]
    refine ⟨⟨by simp [hx.mulVec_eq], fun j ↦ ?_⟩, fun z' hz' ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
      cases s with
      | inl c => simpa using hx.nonneg c
      | inr i => simp
    · let x' : Fin n → K := fun c ↦ z' (Fin.castAdd m c)
      let t' : Fin m → K := fun i ↦ z' (Fin.natAdd n i)
      have hz'_eq : z' = appendVec x' t' := by
        ext j
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
        cases s <;> simp [x', t']
      calc extendedCost m n K ⬝ᵥ appendVec x 0
          = 0 := by simp
        _ ≤ ∑ i : Fin m, t' i :=
            Finset.sum_nonneg (fun i _ ↦ hz'.nonneg (Fin.natAdd n i))
        _ = extendedCost m n K ⬝ᵥ z' := by
            rw [hz'_eq, extendedCost_dotProduct_appendVec]
  · rintro ⟨z, hz_opt, hz_zero⟩
    have hz_feas := hz_opt.isPrimalFeasible
    let x' : Fin n → K := fun c ↦ z (Fin.castAdd m c)
    let t' : Fin m → K := fun i ↦ z (Fin.natAdd n i)
    have hz_eq : z = appendVec x' t' := by
      ext j
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
      cases s <;> simp [x', t']
    rw [hz_eq, extendedCost_dotProduct_appendVec] at hz_zero
    have ht_zero : ∀ i : Fin m, t' i = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ t' i :=
        fun i _ ↦ hz_feas.nonneg (Fin.natAdd n i)
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz_zero i (Finset.mem_univ i)
    refine ⟨x', ?_⟩
    rw [isPrimalFeasible_iff]
    refine ⟨?_, fun c ↦ hz_feas.nonneg (Fin.castAdd m c)⟩
    have hmul := hz_feas.mulVec_eq
    rw [hz_eq, extendedMatrix_mulVec_appendVec] at hmul
    have ht_eq : t' = 0 := funext ht_zero
    simpa [ht_eq] using hmul

/-- The basic solution of `(PE)` corresponding to the slack column base `slackColumnBase A` is
`(x, t) = (0, b)`. -/
theorem basicSolution_extendedMatrix_slack (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    basicSolution (extendedMatrix A) b (slackColumnBase A) = appendVec 0 b := by
  have hsub : baseSubmatrix (slackColumnBase A) = 1 := by
    ext i r
    have hsymm : finSumFinEquiv.symm (Fin.natAdd n r) = Sum.inr r :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [baseSubmatrix_apply, slackColumnBase, extendedMatrix, Matrix.of_apply,
      Matrix.one_apply]
    change (match finSumFinEquiv.symm (Fin.natAdd n r) with
      | .inl c => A i c
      | .inr s => if i = s then 1 else 0) = if i = r then 1 else 0
    rw [hsymm]
  have htb : tildeB (extendedMatrix A) b (slackColumnBase A) = b := by
    simp [tildeB_def, hsub]
  ext j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl c =>
    have hnot : finSumFinEquiv (Sum.inl c) ∉ Set.range (slackColumnBase A).toEmb := by
      rintro ⟨i, hi⟩
      have hval : n + i.val = c.val := congrArg Fin.val hi
      omega
    rw [basicSolution_apply_of_notMem_range _ _ _ hnot]
    simp [appendVec]
  | inr i =>
    have heq : finSumFinEquiv (Sum.inr i) = (slackColumnBase A).toEmb i := rfl
    rw [heq, basicSolution_apply_base, htb, ← heq]
    simp [appendVec]

/-- Multiplying equations by `±1` (`arXiv:1905.09636v1`, line 66): for any right-hand side `b`,
there is a `{±1}` diagonal scaling making `b ≥ 0` while preserving primal feasibility. -/
theorem exists_signFlip_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    ∃ σ : Fin m → K,
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ i, 0 ≤ (Matrix.diagonal σ *ᵥ b) i) ∧
      (∀ x : Fin n → K,
        IsPrimalFeasible (Matrix.diagonal σ * A) (Matrix.diagonal σ *ᵥ b) x ↔
          IsPrimalFeasible A b x) := by
  classical
  let σ : Fin m → K := fun i ↦ if 0 ≤ b i then 1 else -1
  refine ⟨σ, fun i ↦ by dsimp [σ]; split_ifs <;> simp, fun i ↦ ?_, fun x ↦ ?_⟩
  · simp only [Matrix.mulVec_diagonal, σ]
    split_ifs with hb
    · simpa using hb
    · push Not at hb
      linarith
  · simp only [isPrimalFeasible_iff, and_congr_left_iff]
    intro _
    rw [← Matrix.mulVec_mulVec]
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Matrix.mulVec_diagonal, σ] at hi
      split_ifs at hi with hb
      · simpa using hi
      · linear_combination -hi
    · intro h
      rw [h]

end ExtendedPhaseOne

end Papers.arxiv_1905_09636
