module

public import Papers.arxiv_1905_09636.Termination

/-!
# Unsorted-Basis Variant of Grothmann's Phase-I Simplex Rule

This module formalizes the final remark of Section 2 of R. Grothmann,
*A Simple Rule to find a Basic Feasible Solution* (`arXiv:1905.09636v1`, lines 203–213):

1. **Unsorted column bases (`UnsortedColumnBase`)**: injective tuples `B : Fin m → Fin n`
   (without requiring increasing order) whose submatrix `A.submatrix id B` is nonsingular,
   related to `B.sort : ColumnBase A` via a sorting permutation `B.sortPerm : Equiv.Perm (Fin m)`.
2. **Unsorted pivot rule (`unsortedStep`, `unsortedRunSteps`)**: choose a row `i` with
   `unsortedTildeB A b B i < 0` minimizing the basic column index `B.toFun i`, then the minimal
   column `j` with `unsortedTildeA A B i j < 0`, and replace `B.toFun i` by `j` in slot `i`.
3. **Equivalence and termination (`unsortedStep_comm_sort`,
   `unsorted_grothmann_phase1_terminates`)**: sorting commutes with every pivot transition, so
   the unsorted algorithm terminates in at most `Fintype.card (ColumnBase A)` steps.

## Main declarations

- `Papers.arxiv_1905_09636.UnsortedColumnBase`,
  `Papers.arxiv_1905_09636.UnsortedColumnBase.sort`,
  `Papers.arxiv_1905_09636.UnsortedColumnBase.sortPerm`.
- `Papers.arxiv_1905_09636.unsortedStep`, `Papers.arxiv_1905_09636.unsortedRunSteps`,
  `Papers.arxiv_1905_09636.unsorted_grothmann_phase1_terminates`.

## Source correspondence

Source `main.tex` (`arXiv:1905.09636v1`):
- Section 2, final remark (lines 203–213): running the algorithm when Gaussian elimination
  does not sort the basis columns.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1905_09636

/-! ### Unsorted column bases and sorting permutation -/

section UnsortedBasis

variable {m n : ℕ} {K : Type*} [CommRing K]

/-- An unsorted column base of an `m × n` matrix `A`: an injective tuple `toFun : Fin m → Fin n`
whose `m × m` column submatrix `A.submatrix id toFun` is nonsingular. -/
@[ext]
structure UnsortedColumnBase (A : Matrix (Fin m) (Fin n) K) where
  /-- The injective selection of `m` column indices in `Fin n`. -/
  toFun : Fin m → Fin n
  /-- Distinct basis slots hold distinct column indices. -/
  injective : Function.Injective toFun
  /-- Nonsingularity of the selected `m × m` column submatrix. -/
  isUnit_det : IsUnit (A.submatrix id toFun).det

/-- The `m × m` submatrix of `A` formed by an unsorted column base `B`. -/
def unsortedBaseSubmatrix {A : Matrix (Fin m) (Fin n) K} (B : UnsortedColumnBase A) :
    Matrix (Fin m) (Fin m) K :=
  A.submatrix id B.toFun

/-- The finset of column indices in an unsorted column base `B`. -/
def UnsortedColumnBase.support {A : Matrix (Fin m) (Fin n) K} (B : UnsortedColumnBase A) :
    Finset (Fin n) :=
  Finset.univ.image B.toFun

@[simp]
lemma UnsortedColumnBase.mem_support_iff {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) {j : Fin n} :
    j ∈ B.support ↔ j ∈ Set.range B.toFun := by
  simp [UnsortedColumnBase.support]

@[simp]
lemma UnsortedColumnBase.card_support {A : Matrix (Fin m) (Fin n) K} (B : UnsortedColumnBase A) :
    B.support.card = m := by
  rw [UnsortedColumnBase.support, Finset.card_image_of_injective _ B.injective,
    Finset.card_univ, Fintype.card_fin]

/-- The permutation `σ : Equiv.Perm (Fin m)` sorting `B.toFun` into increasing order:
`B.support.orderEmbOfFin B.card_support k = B.toFun (σ k)`. -/
noncomputable def UnsortedColumnBase.sortPerm {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) : Equiv.Perm (Fin m) :=
  let e_sorted : Fin m ≃ B.support := (B.support.orderIsoOfFin B.card_support).toEquiv
  let e_unsorted : Fin m ≃ B.support :=
    Equiv.ofBijective
      (fun k ↦ ⟨B.toFun k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun a b h ↦ B.injective (Subtype.mk.inj h),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨k, rfl⟩⟩
  e_sorted.trans e_unsorted.symm

lemma UnsortedColumnBase.toFun_sortPerm {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) (k : Fin m) :
    B.toFun (B.sortPerm k) = B.support.orderEmbOfFin B.card_support k := by
  let e_sorted : Fin m ≃ B.support := (B.support.orderIsoOfFin B.card_support).toEquiv
  let e_unsorted : Fin m ≃ B.support :=
    Equiv.ofBijective
      (fun k ↦ ⟨B.toFun k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun a b h ↦ B.injective (Subtype.mk.inj h),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨k, rfl⟩⟩
  exact congrArg Subtype.val (e_unsorted.apply_symm_apply (e_sorted k))

/-- Sort an unsorted column base `B` into a canonical increasing `ColumnBase A`. -/
noncomputable def UnsortedColumnBase.sort {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) : ColumnBase A where
  toEmb := B.support.orderEmbOfFin B.card_support
  isUnit_det := by
    have hsub : A.submatrix id (B.support.orderEmbOfFin B.card_support) =
        (A.submatrix id B.toFun).submatrix id B.sortPerm := by
      ext r k
      simp [B.toFun_sortPerm]
    rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
    exact (Units.map (Int.castRingHom K) (Equiv.Perm.sign B.sortPerm)).isUnit.mul B.isUnit_det

@[simp]
lemma UnsortedColumnBase.sort_toEmb_apply {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) (k : Fin m) :
    B.sort.toEmb k = B.toFun (B.sortPerm k) :=
  (B.toFun_sortPerm k).symm

@[simp]
lemma UnsortedColumnBase.sort_support {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) :
    B.sort.support = B.support := by
  rw [ColumnBase.support_def, UnsortedColumnBase.sort, Finset.image_orderEmbOfFin_univ]

/-- Embed a sorted `ColumnBase A` as an `UnsortedColumnBase A`. -/
def ColumnBase.toUnsorted {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    UnsortedColumnBase A where
  toFun := J.toEmb
  injective := J.toEmb.injective
  isUnit_det := J.isUnit_det

@[simp]
theorem ColumnBase.toUnsorted_sort {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) :
    J.toUnsorted.sort = J := by
  apply ColumnBase.support_injective
  rw [UnsortedColumnBase.sort_support, ColumnBase.toUnsorted, UnsortedColumnBase.support,
    ColumnBase.support_def]

end UnsortedBasis

/-! ### Unsorted tableau, pivot rule, and commutation with sorting -/

section UnsortedAlgorithm

variable {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Gauss-reduced matrix `A_B⁻¹ * A` for an unsorted column base `B`. -/
noncomputable def unsortedTildeA (A : Matrix (Fin m) (Fin n) K) (B : UnsortedColumnBase A) :
    Matrix (Fin m) (Fin n) K :=
  (unsortedBaseSubmatrix B)⁻¹ * A

/-- Gauss-reduced right-hand side `A_B⁻¹ *ᵥ b` for an unsorted column base `B`. -/
noncomputable def unsortedTildeB (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) : Fin m → K :=
  (unsortedBaseSubmatrix B)⁻¹ *ᵥ b

/-- Basic solution associated with an unsorted column base `B`. -/
noncomputable def unsortedBasicSolution (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) : Fin n → K :=
  fun j ↦ if hj : j ∈ Set.range B.toFun then unsortedTildeB A b B (Classical.choose hj) else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma inv_unsortedBaseSubmatrix_submatrix {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) :
    (unsortedBaseSubmatrix B)⁻¹.submatrix B.sortPerm id = (baseSubmatrix B.sort)⁻¹ := by
  have hmul : baseSubmatrix B.sort * ((unsortedBaseSubmatrix B)⁻¹.submatrix B.sortPerm id) = 1 := by
    ext r c
    simp only [baseSubmatrix_apply, UnsortedColumnBase.sort_toEmb_apply, Matrix.mul_apply,
      Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp B.sortPerm (fun l ↦ A r (B.toFun l) * (unsortedBaseSubmatrix B)⁻¹ l c)]
    have hinv : unsortedBaseSubmatrix B * (unsortedBaseSubmatrix B)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ B.isUnit_det
    exact congr_fun (congr_fun hinv r) c
  calc (unsortedBaseSubmatrix B)⁻¹.submatrix B.sortPerm id
      = 1 * ((unsortedBaseSubmatrix B)⁻¹.submatrix B.sortPerm id) := by rw [Matrix.one_mul]
    _ = ((baseSubmatrix B.sort)⁻¹ * baseSubmatrix B.sort) *
          ((unsortedBaseSubmatrix B)⁻¹.submatrix B.sortPerm id) := by
        rw [inv_baseSubmatrix_mul]
    _ = (baseSubmatrix B.sort)⁻¹ *
          (baseSubmatrix B.sort * ((unsortedBaseSubmatrix B)⁻¹.submatrix B.sortPerm id)) := by
        rw [Matrix.mul_assoc]
    _ = (baseSubmatrix B.sort)⁻¹ := by rw [hmul, Matrix.mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Row `(B.sortPerm k)` of `unsortedTildeA A B` equals row `k` of `tildeA A B.sort`. -/
theorem unsortedTildeA_apply_sortPerm (A : Matrix (Fin m) (Fin n) K) (B : UnsortedColumnBase A)
    (k : Fin m) (j : Fin n) :
    unsortedTildeA A B (B.sortPerm k) j = tildeA A B.sort k j := by
  have h := congr_fun (congr_fun (inv_unsortedBaseSubmatrix_submatrix B) k)
  simp only [unsortedTildeA, tildeA_def, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h ⊢
  simp [h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Coordinate `(B.sortPerm k)` of `unsortedTildeB A b B` equals coordinate `k` of
`tildeB A b B.sort`. -/
theorem unsortedTildeB_apply_sortPerm (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) (k : Fin m) :
    unsortedTildeB A b B (B.sortPerm k) = tildeB A b B.sort k := by
  have h := congr_fun (congr_fun (inv_unsortedBaseSubmatrix_submatrix B) k)
  simp only [unsortedTildeB, tildeB_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    id_eq] at h ⊢
  simp [h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The basic solution of an unsorted column base `B` coincides with `basicSolution A b B.sort`. -/
theorem unsortedBasicSolution_eq_basicSolution (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) :
    unsortedBasicSolution A b B = basicSolution A b B.sort := by
  ext j
  have hrange : Set.range B.toFun = Set.range B.sort.toEmb := by
    ext c
    rw [← ColumnBase.mem_support_iff, B.sort_support, UnsortedColumnBase.support]
    simp
  by_cases hj : j ∈ Set.range B.sort.toEmb
  · obtain ⟨k, rfl⟩ := hj
    have hjB : B.sort.toEmb k ∈ Set.range B.toFun := hrange.symm ▸ ⟨k, rfl⟩
    rw [basicSolution_apply_base, unsortedBasicSolution, dite_eq_left hjB]
    have hidx : Classical.choose hjB = B.sortPerm k := by
      apply B.injective
      rw [Classical.choose_spec hjB, B.sort_toEmb_apply]
    rw [hidx, unsortedTildeB_apply_sortPerm]
  · have hjB : j ∉ Set.range B.toFun := hrange.symm ▸ hj
    rw [basicSolution_apply_of_notMem_range A b B.sort hj, unsortedBasicSolution,
      dite_eq_right hjB]

/-- Finset of rows `i : Fin m` with `unsortedTildeB A b B i < 0`. -/
noncomputable def unsortedNegBasicRows (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ unsortedTildeB A b B i < 0)

/-- Finset of columns `j : Fin n` with `unsortedTildeA A B i j < 0`. -/
noncomputable def unsortedNegPivotCols (A : Matrix (Fin m) (Fin n) K) (B : UnsortedColumnBase A)
    (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ unsortedTildeA A B i j < 0)

/-- Outcome of one step of the unsorted-basis variant. -/
inductive UnsortedStepOutcome (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) where
  /-- Terminated with a basic feasible solution `x`. -/
  | feasible (x : Fin n → K)
  /-- Terminated with an infeasibility certificate. -/
  | infeasible
  /-- Performed one unsorted basis exchange to reach `B'`. -/
  | next (B' : UnsortedColumnBase A)

private lemma unsortedExchange_toFun_injective {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) (i : Fin m) {j : Fin n} (hij : unsortedTildeA A B i j < 0) :
    Function.Injective (Function.update B.toFun i j) := by
  have hj_not : j ∉ Set.range B.toFun := by
    rintro ⟨r, hr_eq⟩
    obtain ⟨k, hk⟩ := B.sortPerm.surjective i
    have hk_neg : tildeA A B.sort k j < 0 := by
      rw [← unsortedTildeA_apply_sortPerm, hk]
      exact hij
    have hmem : j ∈ Set.range B.sort.toEmb := by
      refine ⟨B.sortPerm.symm r, ?_⟩
      rw [B.sort_toEmb_apply, Equiv.apply_symm_apply, hr_eq]
    exact notMem_range_of_tildeA_neg hk_neg hmem
  intro a b hab
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact ha.trans hb.symm
  · subst ha
    simp only [Function.update_self, Function.update_of_ne hb] at hab
    exact False.elim (hj_not ⟨b, hab.symm⟩)
  · subst hb
    simp only [Function.update_self, Function.update_of_ne ha] at hab
    exact False.elim (hj_not ⟨a, hab⟩)
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact B.injective hab

private lemma isUnit_det_unsortedExchange_toFun {A : Matrix (Fin m) (Fin n) K}
    (B : UnsortedColumnBase A) (i : Fin m) {j : Fin n} (hij : unsortedTildeA A B i j < 0) :
    IsUnit (A.submatrix id (Function.update B.toFun i j)).det := by
  obtain ⟨k, hk⟩ := B.sortPerm.surjective i
  have hk_neg : tildeA A B.sort k j < 0 := by
    rw [← unsortedTildeA_apply_sortPerm, hk]
    exact hij
  have hsupp : Finset.univ.image (Function.update B.toFun i j) = exchangeSupport B.sort k j := by
    ext c
    rw [exchangeSupport_eq_insert_erase]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, UnsortedColumnBase.sort_support,
      UnsortedColumnBase.support, B.sort_toEmb_apply, hk]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hri : r = i
      · subst hri; left; simp
      · right
        refine ⟨?_, r, ?_⟩
        · simp [hri, B.injective.ne hri]
        · simp [hri]
    · rintro (rfl | ⟨hne, r, rfl⟩)
      · exact ⟨i, by simp⟩
      · have hri : r ≠ i := fun h ↦ hne (congrArg B.toFun h)
        exact ⟨r, by simp [hri]⟩
  have hcard : (Finset.univ.image (Function.update B.toFun i j)).card = m := by
    rw [hsupp, card_exchangeSupport B.sort k hk_neg]
  let s := Finset.univ.image (Function.update B.toFun i j)
  let e_sorted : Fin m ≃ s := (s.orderIsoOfFin hcard).toEquiv
  let e_unsorted : Fin m ≃ s :=
    Equiv.ofBijective
      (fun r ↦ ⟨Function.update B.toFun i j r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      ⟨fun a b h ↦ unsortedExchange_toFun_injective B i hij (Subtype.mk.inj h),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨r, rfl⟩⟩
  let σ : Equiv.Perm (Fin m) := e_unsorted.trans e_sorted.symm
  have hcomp : Function.update B.toFun i j = s.orderEmbOfFin hcard ∘ σ := by
    ext r
    have h1 : (e_sorted (σ r)).1 = (e_unsorted r).1 :=
      congrArg Subtype.val (e_sorted.apply_symm_apply (e_unsorted r))
    exact congrArg Fin.val h1.symm
  have hsub : A.submatrix id (Function.update B.toFun i j) =
      (A.submatrix id (s.orderEmbOfFin hcard)).submatrix id σ := by
    ext r c
    simp [hcomp]
  have hunit_sorted : IsUnit (A.submatrix id (s.orderEmbOfFin hcard)).det := by
    have hemb : s.orderEmbOfFin hcard = (exchangeColumnBase A B.sort k j hk_neg).toEmb := by
      symm
      apply Finset.orderEmbOfFin_unique'
      intro r
      dsimp only [s]
      rw [hsupp, exchangeSupport_eq_insert_erase, ← exchangeColumnBase_support A B.sort k j hk_neg]
      exact (ColumnBase.mem_support_iff _).2 ⟨r, rfl⟩
    rw [hemb]
    exact (exchangeColumnBase A B.sort k j hk_neg).isUnit_det
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose]
  exact (Units.map (Int.castRingHom K) (Equiv.Perm.sign σ)).isUnit.mul hunit_sorted

/-- Unsorted pivot step (`arXiv:1905.09636v1`, lines 203–213): choose the row `i` with
`unsortedTildeB A b B i < 0` whose basic column index `B.toFun i` is minimal, then the minimal
column `j` with `unsortedTildeA A B i j < 0`, and replace `B.toFun i` by `j` in slot `i`. -/
noncomputable def unsortedStep (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) : UnsortedStepOutcome A b :=
  if hr : (unsortedNegBasicRows A b B).Nonempty then
    let cols := (unsortedNegBasicRows A b B).image B.toFun
    have hcols : cols.Nonempty := hr.image B.toFun
    let cmin := cols.min' hcols
    have hcmin_mem : cmin ∈ cols := Finset.min'_mem cols hcols
    let i := Classical.choose (Finset.mem_image.mp hcmin_mem)
    if hc : (unsortedNegPivotCols A B i).Nonempty then
      let j := (unsortedNegPivotCols A B i).min' hc
      have hj_neg : unsortedTildeA A B i j < 0 :=
        (Finset.mem_filter.mp ((unsortedNegPivotCols A B i).min'_mem hc)).2
      .next
        { toFun := Function.update B.toFun i j
          injective := unsortedExchange_toFun_injective B i hj_neg
          isUnit_det := isUnit_det_unsortedExchange_toFun B i hj_neg }
    else
      .infeasible
  else
    .feasible (unsortedBasicSolution A b B)

/-- Commutation of `unsortedStep` with `UnsortedColumnBase.sort`: sorting the unsorted basis
maps `unsortedStep A b B` identically onto `step A b B.sort`. -/
theorem unsortedStep_comm_sort (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) :
    (match unsortedStep A b B with
     | .feasible x => StepOutcome.feasible x
     | .infeasible => StepOutcome.infeasible
     | .next B' => StepOutcome.next B'.sort) = step A b B.sort := by
  have hr_iff : (unsortedNegBasicRows A b B).Nonempty ↔ (negBasicRows A b B.sort).Nonempty := by
    simp only [unsortedNegBasicRows, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_negBasicRows_iff]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := B.sortPerm.surjective i
      rw [unsortedTildeB_apply_sortPerm] at hi
      exact ⟨k, hi⟩
    · rintro ⟨k, hk⟩
      exact ⟨B.sortPerm k, by rwa [unsortedTildeB_apply_sortPerm]⟩
  unfold unsortedStep
  by_cases hr : (unsortedNegBasicRows A b B).Nonempty
  · have hr' : (negBasicRows A b B.sort).Nonempty := hr_iff.1 hr
    rw [dite_eq_left hr]
    dsimp only
    let cols := (unsortedNegBasicRows A b B).image B.toFun
    have hcols : cols.Nonempty := hr.image B.toFun
    let i := Classical.choose (Finset.mem_image.mp (Finset.min'_mem cols hcols))
    have hi_spec := Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem cols hcols))
    have hi_neg : unsortedTildeB A b B i < 0 := (Finset.mem_filter.mp hi_spec.1).2
    have hi_min : ∀ i' : Fin m, unsortedTildeB A b B i' < 0 → B.toFun i ≤ B.toFun i' := by
      intro i' hi'
      rw [hi_spec.2]
      exact Finset.min'_le cols (B.toFun i')
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩))
    have hi_eq : i = B.sortPerm (pivotRow A b B.sort hr') := by
      obtain ⟨k, hk⟩ := B.sortPerm.surjective i
      rw [← hk] at hi_min ⊢
      congr 1
      apply le_antisymm
      · rw [← B.sort.toEmb.le_iff_le, B.sort_toEmb_apply]
        have hpr_neg : unsortedTildeB A b B (B.sortPerm (pivotRow A b B.sort hr')) < 0 := by
          rw [unsortedTildeB_apply_sortPerm]
          exact pivotRow_tildeB_neg A b B.sort hr'
        simpa [B.sort_toEmb_apply] using hi_min _ hpr_neg
      · apply pivotRow_le hr'
        rwa [← unsortedTildeB_apply_sortPerm, hk]
    have hcols_eq :
        unsortedNegPivotCols A B i = negPivotCols A B.sort (pivotRow A b B.sort hr') := by
      ext j
      simp only [unsortedNegPivotCols, mem_negPivotCols_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, hi_eq, unsortedTildeA_apply_sortPerm]
    by_cases hc : (unsortedNegPivotCols A B i).Nonempty
    · have hc' : (negPivotCols A B.sort (pivotRow A b B.sort hr')).Nonempty := hcols_eq ▸ hc
      rw [dite_eq_left hc, step_eq_next_of_nonempty hr' hc']
      dsimp only
      congr 1
      apply ColumnBase.support_injective
      rw [UnsortedColumnBase.sort_support, exchangeColumnBase_support]
      have hj_eq : (unsortedNegPivotCols A B i).min' hc =
          pivotCol A B.sort (pivotRow A b B.sort hr') hc' := by
        simp only [pivotCol_def, hcols_eq]
      rw [← hj_eq]
      ext c
      simp only [UnsortedColumnBase.support, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase, UnsortedColumnBase.sort_support,
        B.sort_toEmb_apply, ← hi_eq]
      change (∃ r : Fin m,
        Function.update B.toFun i ((unsortedNegPivotCols A B i).min' hc) r = c) ↔
        c = (unsortedNegPivotCols A B i).min' hc ∨ c ≠ B.toFun i ∧ ∃ r : Fin m, B.toFun r = c
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hri : r = i
        · subst hri; left; simp
        · right
          refine ⟨?_, r, ?_⟩
          · simp [hri, B.injective.ne hri]
          · simp [hri]
      · rintro (rfl | ⟨hne, r, rfl⟩)
        · exact ⟨i, by simp⟩
        · have hri : r ≠ i := fun h ↦ hne (congrArg B.toFun h)
          exact ⟨r, by simp [hri]⟩
    · have hc' : ¬ (negPivotCols A B.sort (pivotRow A b B.sort hr')).Nonempty := hcols_eq ▸ hc
      rw [dite_eq_right hc, step_eq_infeasible_of_empty hr' hc']
  · have hr' : ¬ (negBasicRows A b B.sort).Nonempty := fun h ↦ hr (hr_iff.2 h)
    rw [dite_eq_right hr, step_eq_feasible_of_empty hr', unsortedBasicSolution_eq_basicSolution]

/-- Execute `k + 1` steps of the unsorted-basis variant starting from `B`. -/
noncomputable def unsortedRunSteps (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    UnsortedColumnBase A → ℕ → UnsortedStepOutcome A b
  | B, 0 => unsortedStep A b B
  | B, k + 1 =>
    match unsortedStep A b B with
    | .feasible x => .feasible x
    | .infeasible => .infeasible
    | .next B' => unsortedRunSteps A b B' k

theorem unsortedRunSteps_comm_sort (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B : UnsortedColumnBase A) (k : ℕ) :
    (match unsortedRunSteps A b B k with
     | .feasible x => StepOutcome.feasible x
     | .infeasible => StepOutcome.infeasible
     | .next B' => StepOutcome.next B'.sort) = runSteps A b B.sort k := by
  induction k generalizing B with
  | zero =>
    simp only [unsortedRunSteps, runSteps_zero]
    exact unsortedStep_comm_sort A b B
  | succ k ih =>
    simp only [unsortedRunSteps, runSteps_succ]
    have hstep := unsortedStep_comm_sort A b B
    cases h1 : unsortedStep A b B with
    | feasible x =>
      rw [h1] at hstep
      rw [← hstep]
    | infeasible =>
      rw [h1] at hstep
      rw [← hstep]
    | next B' =>
      rw [h1] at hstep
      rw [← hstep]
      exact ih B'

/-- Finite termination of the unsorted-basis variant (`arXiv:1905.09636v1`, lines 203–213):
starting from any `UnsortedColumnBase A`, `unsortedRunSteps` terminates in at most
`Fintype.card (ColumnBase A)` steps with either a basic feasible solution or an infeasibility
certificate. -/
theorem unsorted_grothmann_phase1_terminates (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (B₀ : UnsortedColumnBase A) :
    ∃ k ≤ Fintype.card (ColumnBase A),
      (∃ x : Fin n → K, unsortedRunSteps A b B₀ k = .feasible x ∧
        IsPrimalFeasible A b x) ∨
      (unsortedRunSteps A b B₀ k = .infeasible ∧
        ¬ ∃ x : Fin n → K, IsPrimalFeasible A b x) := by
  obtain ⟨k, hk, hres⟩ := grothmann_phase1_terminates A b B₀.sort
  refine ⟨k, hk, ?_⟩
  have hcomm := unsortedRunSteps_comm_sort A b B₀ k
  rcases hres with ⟨x, hx_eq, hx_feas⟩ | ⟨hinf_eq, hnot_feas⟩
  · left
    cases hrun : unsortedRunSteps A b B₀ k with
    | feasible y =>
      rw [hrun] at hcomm
      rw [hx_eq] at hcomm
      cases hcomm
      exact ⟨x, rfl, hx_feas⟩
    | infeasible =>
      rw [hrun, hx_eq] at hcomm
      cases hcomm
    | next B' =>
      rw [hrun, hx_eq] at hcomm
      cases hcomm
  · right
    cases hrun : unsortedRunSteps A b B₀ k with
    | feasible y =>
      rw [hrun, hinf_eq] at hcomm
      cases hcomm
    | infeasible =>
      exact ⟨rfl, hnot_feas⟩
    | next B' =>
      rw [hrun, hinf_eq] at hcomm
      cases hcomm

end UnsortedAlgorithm

end Papers.arxiv_1905_09636
