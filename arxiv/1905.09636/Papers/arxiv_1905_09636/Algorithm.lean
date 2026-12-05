module

public import Papers.arxiv_1905_09636.Defs

/-!
# Grothmann's Phase-I Simplex Pivot Rule

This module formalizes the three-step pivot rule of Section 2 of R. Grothmann,
*A Simple Rule to find a Basic Feasible Solution* (`arXiv:1905.09636v1`):

1. **Row selection (`pivotRow`)**: given a non-feasible column base `J`, select the minimal
   row index `i : Fin m` with `tildeB A b J i < 0`.
2. **Column selection (`pivotCol`) and infeasibility certificate**: in row `i` of `tildeA A J`,
   select the minimal column index `j : Fin n` with `tildeA A J i j < 0`; if no such `j` exists,
   conclude that the linear system `A *ᵥ x = b, x ≥ 0` has no feasible solution
   (`infeasible_of_no_pivotCol`).
3. **Basis exchange (`exchangeColumnBase`)**: replace `J.toEmb i` with `j` and re-sort the
   column indices to obtain a valid new `ColumnBase A`.
4. **Deterministic transition and iteration (`step`, `runSteps`)**: package one pivot iteration
   and `k`-step iteration with soundness guarantees upon termination.

## Main declarations

- `Papers.arxiv_1905_09636.negBasicRows`, `Papers.arxiv_1905_09636.pivotRow`,
  `Papers.arxiv_1905_09636.negPivotCols`, `Papers.arxiv_1905_09636.pivotCol`.
- `Papers.arxiv_1905_09636.infeasible_of_no_pivotCol`.
- `Papers.arxiv_1905_09636.exchangeColumnBase`.
- `Papers.arxiv_1905_09636.StepOutcome`, `Papers.arxiv_1905_09636.step`,
  `Papers.arxiv_1905_09636.runSteps`.

## Source correspondence

Source `main.tex` (`arXiv:1905.09636v1`):
- Section 2 (lines 101–127): Steps 1–3 of the pivot algorithm, infeasibility deduction when Step 2
  fails (lines 115–125), and iteration until `x ≥ 0` or infeasibility is detected.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1905_09636

/-! ### Step 1 and Step 2: Pivot row and entering column selection -/

section PivotSelection

variable {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The finset of row indices `i : Fin m` where the basic variable `tildeB A b J i` is strictly
negative. -/
noncomputable def negBasicRows (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ tildeB A b J i < 0)

omit [IsStrictOrderedRing K] in
lemma negBasicRows_def (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A) :
    negBasicRows A b J = Finset.univ.filter (fun i ↦ tildeB A b J i < 0) := by rfl

omit [IsStrictOrderedRing K] in
@[simp]
lemma mem_negBasicRows_iff {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K} {J : ColumnBase A}
    {i : Fin m} :
    i ∈ negBasicRows A b J ↔ tildeB A b J i < 0 := by
  simp [negBasicRows_def]

omit [IsStrictOrderedRing K] in
/-- `negBasicRows A b J` is empty if and only if `basicSolution A b J` is primal feasible. -/
theorem negBasicRows_eq_empty_iff_isPrimalFeasible (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (J : ColumnBase A) :
    negBasicRows A b J = ∅ ↔ IsPrimalFeasible A b (basicSolution A b J) := by
  rw [isPrimalFeasible_basicSolution_iff, Finset.eq_empty_iff_forall_notMem]
  simp [not_lt]

/-- Step 1 of the algorithm: the minimal row index `i : Fin m` with `tildeB A b J i < 0`. -/
noncomputable def pivotRow (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A)
    (hr : (negBasicRows A b J).Nonempty) : Fin m :=
  (negBasicRows A b J).min' hr

omit [IsStrictOrderedRing K] in
lemma pivotRow_def (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A)
    (hr : (negBasicRows A b J).Nonempty) :
    pivotRow A b J hr = (negBasicRows A b J).min' hr := by rfl

omit [IsStrictOrderedRing K] in
/-- The chosen pivot row satisfies `tildeB A b J (pivotRow A b J hr) < 0`. -/
theorem pivotRow_tildeB_neg (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A)
    (hr : (negBasicRows A b J).Nonempty) :
    tildeB A b J (pivotRow A b J hr) < 0 :=
  (mem_negBasicRows_iff).1 ((negBasicRows A b J).min'_mem hr)

omit [IsStrictOrderedRing K] in
/-- Minimality of `pivotRow`: any row `i` with `tildeB A b J i < 0` satisfies `pivotRow ≤ i`. -/
theorem pivotRow_le {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K} {J : ColumnBase A}
    (hr : (negBasicRows A b J).Nonempty) {i : Fin m} (hi : tildeB A b J i < 0) :
    pivotRow A b J hr ≤ i :=
  Finset.min'_le _ i (mem_negBasicRows_iff.2 hi)

omit [IsStrictOrderedRing K] in
/-- Every row `i` strictly preceding `pivotRow` has `0 ≤ tildeB A b J i`. -/
theorem tildeB_nonneg_of_lt_pivotRow {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} (hr : (negBasicRows A b J).Nonempty) {i : Fin m}
    (hi : i < pivotRow A b J hr) :
    0 ≤ tildeB A b J i := by
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt hi (pivotRow_le hr hlt)

/-- The finset of column indices `j : Fin n` with `tildeA A J i j < 0` in row `i`. -/
noncomputable def negPivotCols (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A)
    (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ tildeA A J i j < 0)

omit [IsStrictOrderedRing K] in
lemma negPivotCols_def (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i : Fin m) :
    negPivotCols A J i = Finset.univ.filter (fun j ↦ tildeA A J i j < 0) := by rfl

omit [IsStrictOrderedRing K] in
@[simp]
lemma mem_negPivotCols_iff {A : Matrix (Fin m) (Fin n) K} {J : ColumnBase A} {i : Fin m}
    {j : Fin n} :
    j ∈ negPivotCols A J i ↔ tildeA A J i j < 0 := by
  simp [negPivotCols_def]

/-- Infeasibility certificate when Step 2 fails (`arXiv:1905.09636v1`, lines 115–125): if row `i`
has `tildeB A b J i < 0` and every entry of row `i` of `tildeA A J` is nonnegative, then
`A *ᵥ x = b, x ≥ 0` has no primal feasible solution. -/
theorem infeasible_of_no_pivotCol {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} {i : Fin m} (hb : tildeB A b J i < 0)
    (hrow : ¬ (negPivotCols A J i).Nonempty) :
    ¬ ∃ x : Fin n → K, IsPrimalFeasible A b x := by
  rintro ⟨x, hx⟩
  have hmul : tildeA A J *ᵥ x = tildeB A b J :=
    (mulVec_eq_iff_tildeA_mulVec_eq A b J x).1 hx.mulVec_eq
  have hi_eq : (tildeA A J *ᵥ x) i = tildeB A b J i := congr_fun hmul i
  have hnonneg_row : ∀ j : Fin n, 0 ≤ tildeA A J i j := by
    intro j
    by_contra hlt
    push Not at hlt
    exact hrow ⟨j, mem_negPivotCols_iff.2 hlt⟩
  have hsum_nonneg : 0 ≤ (tildeA A J *ᵥ x) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg (fun j _ ↦ mul_nonneg (hnonneg_row j) (hx.nonneg j))
  linarith

/-- Step 2 of the algorithm: the minimal column index `j : Fin n` with `tildeA A J i j < 0`. -/
noncomputable def pivotCol (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i : Fin m)
    (hc : (negPivotCols A J i).Nonempty) : Fin n :=
  (negPivotCols A J i).min' hc

omit [IsStrictOrderedRing K] in
lemma pivotCol_def (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i : Fin m)
    (hc : (negPivotCols A J i).Nonempty) :
    pivotCol A J i hc = (negPivotCols A J i).min' hc := by rfl

omit [IsStrictOrderedRing K] in
/-- The chosen entering column satisfies `tildeA A J i (pivotCol A J i hc) < 0`. -/
theorem pivotCol_tildeA_neg (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i : Fin m)
    (hc : (negPivotCols A J i).Nonempty) :
    tildeA A J i (pivotCol A J i hc) < 0 :=
  (mem_negPivotCols_iff).1 ((negPivotCols A J i).min'_mem hc)

omit [IsStrictOrderedRing K] in
/-- Minimality of `pivotCol`: any column `j` with `tildeA A J i j < 0` satisfies `pivotCol ≤ j`. -/
theorem pivotCol_le {A : Matrix (Fin m) (Fin n) K} {J : ColumnBase A} {i : Fin m}
    (hc : (negPivotCols A J i).Nonempty) {j : Fin n} (hj : tildeA A J i j < 0) :
    pivotCol A J i hc ≤ j :=
  Finset.min'_le _ j (mem_negPivotCols_iff.2 hj)

omit [IsStrictOrderedRing K] in
/-- Every column `j` strictly preceding `pivotCol` has `0 ≤ tildeA A J i j`. -/
theorem tildeA_nonneg_of_lt_pivotCol {A : Matrix (Fin m) (Fin n) K} {J : ColumnBase A} {i : Fin m}
    (hc : (negPivotCols A J i).Nonempty) {j : Fin n} (hj : j < pivotCol A J i hc) :
    0 ≤ tildeA A J i j := by
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt hj (pivotCol_le hc hlt)

/-- Any column `j` with `tildeA A J i j < 0` cannot already belong to the basis `J`. -/
theorem notMem_range_of_tildeA_neg {A : Matrix (Fin m) (Fin n) K} {J : ColumnBase A} {i : Fin m}
    {j : Fin n} (hij : tildeA A J i j < 0) :
    j ∉ Set.range J.toEmb := by
  rintro ⟨k, rfl⟩
  rw [tildeA_apply_base] at hij
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte] at hij
    exact not_lt_of_ge zero_le_one hij
  · simp only [hik, ↓reduceIte] at hij
    exact lt_irrefl 0 hij

end PivotSelection

/-! ### Step 3: Basis exchange and preservation of nonsingularity -/

section BasisExchange

variable {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Unsorted replacement of the `i`-th basic column of `J` by `j`. -/
def unsortedExchange {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) (i : Fin m)
    (j : Fin n) : Fin m → Fin n :=
  Function.update J.toEmb i j

lemma unsortedExchange_injective {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) (i : Fin m)
    {j : Fin n} (hij : tildeA A J i j < 0) :
    Function.Injective (unsortedExchange J i j) := by
  have hj : j ∉ Set.range J.toEmb := notMem_range_of_tildeA_neg hij
  intro a b hab
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact ha.trans hb.symm
  · subst ha
    simp only [unsortedExchange, Function.update_self, Function.update_of_ne hb] at hab
    exact False.elim (hj ⟨b, hab.symm⟩)
  · subst hb
    simp only [unsortedExchange, Function.update_self, Function.update_of_ne ha] at hab
    exact False.elim (hj ⟨a, hab⟩)
  · simp only [unsortedExchange, Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact J.toEmb.injective hab

/-- The finset of columns after exchanging `J.toEmb i` for `j`. -/
def exchangeSupport {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) (i : Fin m)
    (j : Fin n) : Finset (Fin n) :=
  Finset.univ.image (unsortedExchange J i j)

theorem card_exchangeSupport {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) (i : Fin m)
    {j : Fin n} (hij : tildeA A J i j < 0) :
    (exchangeSupport J i j).card = m := by
  rw [exchangeSupport, Finset.card_image_of_injective _ (unsortedExchange_injective J i hij),
    Finset.card_univ, Fintype.card_fin]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem exchangeSupport_eq_insert_erase {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A)
    (i : Fin m) (j : Fin n) :
    exchangeSupport J i j = insert j (J.support.erase (J.toEmb i)) := by
  ext c
  simp only [exchangeSupport, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_erase, ColumnBase.mem_support_iff, Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk
      left
      simp [unsortedExchange]
    · right
      refine ⟨?_, k, ?_⟩
      · simp [unsortedExchange, hk, J.toEmb.injective.ne hk]
      · simp [unsortedExchange, hk]
  · rintro (rfl | ⟨hne, k, rfl⟩)
    · exact ⟨i, by simp [unsortedExchange]⟩
    · have hk : k ≠ i := fun h ↦ hne (congrArg J.toEmb h)
      exact ⟨k, by simp [unsortedExchange, hk]⟩

private theorem isUnit_det_unsortedExchange {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A)
    (i : Fin m) {j : Fin n} (hij : tildeA A J i j < 0) :
    IsUnit (A.submatrix id (unsortedExchange J i j)).det := by
  let M : Matrix (Fin m) (Fin m) K :=
    (baseSubmatrix J)⁻¹ * A.submatrix id (unsortedExchange J i j)
  have hM_entry : ∀ r k : Fin m, M r k = tildeA A J r (unsortedExchange J i j k) := by
    intro r k
    simp [M, tildeA_def, Matrix.mul_apply]
  have hM_li : LinearIndependent K M.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hci : c i = 0 := by
      have h0 : (∑ k : Fin m, c k • M.col k) i = 0 := congr_fun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, hM_entry] at h0
      have hsum : ∑ k : Fin m, c k * tildeA A J i (unsortedExchange J i j k) =
          c i * tildeA A J i j := by
        rw [Finset.sum_eq_single i]
        · simp [unsortedExchange]
        · intro k _ hk
          simp [unsortedExchange, hk, Ne.symm hk]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i))
      rw [hsum] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_lt hij)
    intro r
    by_cases hri : r = i
    · exact hri ▸ hci
    · have h0 : (∑ k : Fin m, c k • M.col k) r = 0 := congr_fun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, hM_entry] at h0
      have hsum : ∑ k : Fin m, c k * tildeA A J r (unsortedExchange J i j k) = c r := by
        rw [Finset.sum_eq_single r]
        · simp [unsortedExchange, hri]
        · intro k _ hkr
          by_cases hki : k = i
          · subst hki
            simp [hci]
          · simp [unsortedExchange, hki, Ne.symm hkr]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ r))
      rwa [hsum] at h0
  have hM_unit : IsUnit M.det := isUnit_det_of_linearIndependent_cols hM_li
  have hdet_mul : M.det = (baseSubmatrix J)⁻¹.det * (A.submatrix id (unsortedExchange J i j)).det :=
    Matrix.det_mul _ _
  rw [hdet_mul] at hM_unit
  exact isUnit_of_mul_isUnit_right hM_unit

/-- Step 3 of the algorithm: replace column `J.toEmb i` with `j` (where `tildeA A J i j < 0`)
and re-sort the columns in increasing order to form the next `ColumnBase A`. -/
def exchangeColumnBase (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i : Fin m)
    (j : Fin n) (hij : tildeA A J i j < 0) : ColumnBase A where
  toEmb := (exchangeSupport J i j).orderEmbOfFin (card_exchangeSupport J i hij)
  isUnit_det := by
    let s := exchangeSupport J i j
    have hs : s.card = m := card_exchangeSupport J i hij
    let e_sorted : Fin m ≃ s := (s.orderIsoOfFin hs).toEquiv
    let e_unsorted : Fin m ≃ s :=
      Equiv.ofBijective
        (fun k ↦ ⟨unsortedExchange J i j k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        ⟨fun a b h ↦ unsortedExchange_injective J i hij (Subtype.mk.inj h),
         fun ⟨x, hx⟩ ↦ by
           obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
           exact ⟨k, rfl⟩⟩
    let σ : Equiv.Perm (Fin m) := e_unsorted.trans e_sorted.symm
    have hcomp : unsortedExchange J i j = s.orderEmbOfFin hs ∘ σ := by
      ext k
      have h1 : (e_sorted (σ k)).1 = (e_unsorted k).1 :=
        congrArg Subtype.val (e_sorted.apply_symm_apply (e_unsorted k))
      have h2 : (e_unsorted k).1 = unsortedExchange J i j k :=
        congrArg Subtype.val (Equiv.ofBijective_apply _ _ k)
      have h3 : (e_sorted (σ k)).1 = s.orderEmbOfFin hs (σ k) := rfl
      exact congrArg Fin.val (h2.symm.trans (h1.symm.trans h3))
    have hsub : A.submatrix id (unsortedExchange J i j) =
        (A.submatrix id (s.orderEmbOfFin hs)).submatrix id σ := by
      ext r k
      simp [hcomp]
    have hdet_perm : (A.submatrix id (unsortedExchange J i j)).det =
        (Equiv.Perm.sign σ : K) * (A.submatrix id (s.orderEmbOfFin hs)).det := by
      rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose]
    have hunit_unsorted := isUnit_det_unsortedExchange J i hij
    rw [hdet_perm] at hunit_unsorted
    exact isUnit_of_mul_isUnit_right hunit_unsorted

@[simp]
theorem exchangeColumnBase_support (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i : Fin m)
    (j : Fin n) (hij : tildeA A J i j < 0) :
    (exchangeColumnBase A J i j hij).support = insert j (J.support.erase (J.toEmb i)) := by
  rw [ColumnBase.support_def, exchangeColumnBase, Finset.image_orderEmbOfFin_univ,
    exchangeSupport_eq_insert_erase]

theorem exchangeColumnBase_range (A : Matrix (Fin m) (Fin n) K) (J : ColumnBase A) (i : Fin m)
    (j : Fin n) (hij : tildeA A J i j < 0) :
    Set.range (exchangeColumnBase A J i j hij).toEmb =
      insert j (Set.range J.toEmb \ {J.toEmb i}) := by
  ext c
  rw [← ColumnBase.mem_support_iff, exchangeColumnBase_support]
  simp [and_comm]

end BasisExchange

/-! ### Deterministic step and multi-step execution -/

section Execution

variable {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Outcome of one iteration of Grothmann's Phase-I Simplex algorithm. -/
inductive StepOutcome (A : Matrix (Fin m) (Fin n) K) where
  /-- Terminated with a basic feasible solution `x`. -/
  | feasible (x : Fin n → K)
  /-- Terminated in Step 2 with an infeasibility certificate (`A *ᵥ x = b, x ≥ 0` infeasible). -/
  | infeasible
  /-- Performed one pivot exchange to reach a new column base `J'`. -/
  | next (J' : ColumnBase A)

/-- One iteration of Grothmann's Phase-I Simplex algorithm starting from column base `J`. -/
noncomputable def step (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J : ColumnBase A) : StepOutcome A :=
  if hr : (negBasicRows A b J).Nonempty then
    let i := pivotRow A b J hr
    if hc : (negPivotCols A J i).Nonempty then
      .next (exchangeColumnBase A J i (pivotCol A J i hc) (pivotCol_tildeA_neg A J i hc))
    else
      .infeasible
  else
    .feasible (basicSolution A b J)

/-- When `negBasicRows` and `negPivotCols` are nonempty, `step` transitions to `.next`. -/
theorem step_eq_next_of_nonempty {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} (hr : (negBasicRows A b J).Nonempty)
    (hc : (negPivotCols A J (pivotRow A b J hr)).Nonempty) :
    step A b J = .next (exchangeColumnBase A J (pivotRow A b J hr)
      (pivotCol A J (pivotRow A b J hr) hc)
      (pivotCol_tildeA_neg A J (pivotRow A b J hr) hc)) := by
  unfold step
  rw [dite_eq_left hr]
  dsimp only
  rw [dite_eq_left hc]

/-- When `negBasicRows` is nonempty and `negPivotCols` is empty, `step` returns `.infeasible`. -/
theorem step_eq_infeasible_of_empty {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} (hr : (negBasicRows A b J).Nonempty)
    (hc : ¬ (negPivotCols A J (pivotRow A b J hr)).Nonempty) :
    step A b J = .infeasible := by
  unfold step
  rw [dite_eq_left hr]
  dsimp only
  rw [dite_eq_right hc]

/-- When `negBasicRows` is empty, `step` returns `.feasible (basicSolution A b J)`. -/
theorem step_eq_feasible_of_empty {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} (hr : ¬ (negBasicRows A b J).Nonempty) :
    step A b J = .feasible (basicSolution A b J) := by
  unfold step
  rw [dite_eq_right hr]

/-- When `step A b J = .feasible x`, `x` is primal feasible for `(A, b)`. -/
theorem step_feasible_isPrimalFeasible {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} {x : Fin n → K} (h : step A b J = .feasible x) :
    IsPrimalFeasible A b x := by
  unfold step at h
  by_cases hr : (negBasicRows A b J).Nonempty
  · simp only [hr, ↓reduceDIte] at h
    by_cases hc : (negPivotCols A J (pivotRow A b J hr)).Nonempty
    · simp only [hc, ↓reduceDIte] at h
      cases h
    · simp only [hc, ↓reduceDIte] at h
      cases h
  · simp only [hr, ↓reduceDIte] at h
    cases h
    rw [← negBasicRows_eq_empty_iff_isPrimalFeasible]
    exact Finset.not_nonempty_iff_eq_empty.mp hr

/-- When `step A b J = .infeasible`, no primal feasible vector `x` exists for `(A, b)`. -/
theorem step_infeasible_not_exists_isPrimalFeasible {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} (h : step A b J = .infeasible) :
    ¬ ∃ x : Fin n → K, IsPrimalFeasible A b x := by
  unfold step at h
  by_cases hr : (negBasicRows A b J).Nonempty
  · simp only [hr, ↓reduceDIte] at h
    by_cases hc : (negPivotCols A J (pivotRow A b J hr)).Nonempty
    · simp only [hc, ↓reduceDIte] at h
      cases h
    · exact infeasible_of_no_pivotCol (pivotRow_tildeB_neg A b J hr) hc
  · simp only [hr, ↓reduceDIte] at h
    cases h

/-- Characterization of a non-terminating transition `step A b J = .next J'`. -/
theorem step_eq_next_iff {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J J' : ColumnBase A} :
    step A b J = .next J' ↔
      ∃ (hr : (negBasicRows A b J).Nonempty)
        (hc : (negPivotCols A J (pivotRow A b J hr)).Nonempty),
        J' = exchangeColumnBase A J (pivotRow A b J hr)
          (pivotCol A J (pivotRow A b J hr) hc)
          (pivotCol_tildeA_neg A J (pivotRow A b J hr) hc) := by
  unfold step
  by_cases hr : (negBasicRows A b J).Nonempty
  · by_cases hc : (negPivotCols A J (pivotRow A b J hr)).Nonempty
    · have hlhs : (if hr : (negBasicRows A b J).Nonempty then
          let i := pivotRow A b J hr
          if hc : (negPivotCols A J i).Nonempty then
            StepOutcome.next (exchangeColumnBase A J i (pivotCol A J i hc)
              (pivotCol_tildeA_neg A J i hc))
          else StepOutcome.infeasible
        else StepOutcome.feasible (basicSolution A b J)) =
          StepOutcome.next (exchangeColumnBase A J (pivotRow A b J hr)
            (pivotCol A J (pivotRow A b J hr) hc)
            (pivotCol_tildeA_neg A J (pivotRow A b J hr) hc)) := by
        simp only [hr, hc, ↓reduceDIte]
      rw [hlhs, StepOutcome.next.injEq]
      exact ⟨fun h ↦ ⟨hr, hc, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
    · simp [hr, hc]
  · simp [hr]

/-- Execute `k + 1` iterations of Grothmann's Phase-I algorithm starting from column base `J`. -/
noncomputable def runSteps (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    ColumnBase A → ℕ → StepOutcome A
  | J, 0 => step A b J
  | J, k + 1 =>
    match step A b J with
    | .feasible x => .feasible x
    | .infeasible => .infeasible
    | .next J' => runSteps A b J' k

@[simp]
theorem runSteps_zero (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A) :
    runSteps A b J 0 = step A b J := by rfl

@[simp]
theorem runSteps_succ (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (J : ColumnBase A)
    (k : ℕ) :
    runSteps A b J (k + 1) =
      match step A b J with
      | .feasible x => .feasible x
      | .infeasible => .infeasible
      | .next J' => runSteps A b J' k := by rfl

/-- If `runSteps A b J k = .feasible x`, then `x` is primal feasible for `(A, b)`. -/
theorem runSteps_feasible_isPrimalFeasible {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J : ColumnBase A} {k : ℕ} {x : Fin n → K} (h : runSteps A b J k = .feasible x) :
    IsPrimalFeasible A b x := by
  induction k generalizing J with
  | zero => exact step_feasible_isPrimalFeasible h
  | succ k ih =>
    simp only [runSteps] at h
    cases hstep : step A b J with
    | feasible x₀ =>
      rw [hstep] at h
      cases h
      exact step_feasible_isPrimalFeasible hstep
    | infeasible =>
      rw [hstep] at h
      cases h
    | next J' =>
      rw [hstep] at h
      exact ih h

/-- If `runSteps A b J k = .infeasible`, then `(A, b)` has no primal feasible solution. -/
theorem runSteps_infeasible_not_exists_isPrimalFeasible {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {J : ColumnBase A} {k : ℕ} (h : runSteps A b J k = .infeasible) :
    ¬ ∃ x : Fin n → K, IsPrimalFeasible A b x := by
  induction k generalizing J with
  | zero => exact step_infeasible_not_exists_isPrimalFeasible h
  | succ k ih =>
    simp only [runSteps] at h
    cases hstep : step A b J with
    | feasible x₀ =>
      rw [hstep] at h
      cases h
    | infeasible =>
      rw [hstep] at h
      exact step_infeasible_not_exists_isPrimalFeasible hstep
    | next J' =>
      rw [hstep] at h
      exact ih h

end Execution

end Papers.arxiv_1905_09636
