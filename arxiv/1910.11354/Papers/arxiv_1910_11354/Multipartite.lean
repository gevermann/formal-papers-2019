module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Coladangelo, Debbie Leung, "Additive
   entanglemement measures cannot be more than asymptotically continuous", arXiv:1910.11354
   (v1), https://arxiv.org/abs/1910.11354v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_11354.Defs

/-!
# Multipartite Partitions, Partywise Cyclic Permutations, and Entanglement Measures

This module formalizes `m`-party tensor partitions, tensor products and powers of partitions,
partywise cyclic permutation unitaries `U_π`, and `m`-party entanglement measures with their
additivity, cyclic permutation invariance, local unitary invariance, non-constancy, and continuity
predicates from Andrea Coladangelo and Debbie Leung, *Additive entanglemement measures cannot be
more than asymptotically continuous* (`arXiv:1910.11354v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_11354.PartyPartition`, `Papers.arxiv_1910_11354.MultipartiteState`:
  `m`-party tensor decomposition `R = R_1 ⊗ ⋯ ⊗ R_m` of `ℂ^d` and density matrices on `R`.
* `Papers.arxiv_1910_11354.PartyPartition.tensor`,
  `Papers.arxiv_1910_11354.MultipartiteState.tensor`,
  `Papers.arxiv_1910_11354.PartyPartition.pow`:
  tensor products and `n`-fold powers of `m`-party partitions and states.
* `Papers.arxiv_1910_11354.singlePartyCyclicUnitary`,
  `Papers.arxiv_1910_11354.partyLocalCyclicUnitary`,
  `Papers.arxiv_1910_11354.partyCyclicPermUnitary`: partywise cyclic permutation unitary `U_π`
  acting as a local unitary across the `m` parties.
* `Papers.arxiv_1910_11354.EntanglementMeasure`,
  `Papers.arxiv_1910_11354.IsEntanglementAdditive`,
  `Papers.arxiv_1910_11354.IsCyclicPermInvariant`,
  `Papers.arxiv_1910_11354.IsLocalUnitaryInvariant`,
  `Papers.arxiv_1910_11354.IsLocalUnitaryInvariant.isCyclicPermInvariant`,
  `Papers.arxiv_1910_11354.IsEntanglementNonConstant`,
  `Papers.arxiv_1910_11354.IsEntanglementAsymptoticallyContinuous`,
  `Papers.arxiv_1910_11354.IsEntanglementMoreThanAsymptoticallyContinuous`.

## Source correspondence

* `main.tex:296-336`: `PartyPartition`, `MultipartiteState`,
  `PartyPartition.tensor`, `PartyPartition.pow`, `partyCyclicPermUnitary`, `EntanglementMeasure`,
  `IsEntanglementAdditive`, `IsCyclicPermInvariant`, `IsEntanglementNonConstant`,
  `IsEntanglementAsymptoticallyContinuous`, `IsEntanglementMoreThanAsymptoticallyContinuous`.
* `main.tex:341-342`: `IsLocalUnitaryInvariant`,
  `IsLocalUnitaryInvariant.isCyclicPermInvariant`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1910_11354

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Multipartite partitions, tensor products, and tensor powers -/

/-- An `m`-party partition `R = R_1 ⊗ R_2 ⊗ ⋯ ⊗ R_m` of `ℂ^d` (`main.tex:296-298`), specified by
the local Hilbert-space dimensions `dims : Fin m → ℕ` (`d_1, ..., d_m`) of the `m` parties. Its
total dimension is `R.totalDim = ∏ j : Fin m, R.dims j`. -/
@[ext]
structure PartyPartition (m : ℕ) where
  /-- Local dimension `d_j` of the `j`-th party `R_j = ℂ^{d_j}`. -/
  dims : Fin m → ℕ

/-- Basis index type `∀ j : Fin m, Fin (R.dims j)` of an `m`-party partition
`R = R_1 ⊗ ⋯ ⊗ R_m`. -/
abbrev PartyPartition.Idx {m : ℕ} (R : PartyPartition m) : Type :=
  ∀ j : Fin m, Fin (R.dims j)

/-- Total Hilbert-space dimension `d = ∏ j : Fin m, d_j` of an `m`-party partition `R`. -/
def PartyPartition.totalDim {m : ℕ} (R : PartyPartition m) : ℕ :=
  ∏ j : Fin m, R.dims j

theorem PartyPartition.totalDim_def {m : ℕ} (R : PartyPartition m) :
    R.totalDim = ∏ j : Fin m, R.dims j := by
  rfl

theorem PartyPartition.card_idx {m : ℕ} (R : PartyPartition m) :
    Fintype.card R.Idx = R.totalDim := by
  simp [PartyPartition.Idx, PartyPartition.totalDim]

/-- A density matrix `ρ` on an `m`-party partition `R = R_1 ⊗ ⋯ ⊗ R_m`. -/
abbrev MultipartiteState {m : ℕ} (R : PartyPartition m) : Type :=
  {ρ : Matrix R.Idx R.Idx ℂ // ρ.IsDensityMatrix}

/-- Any two multipartite states on a partition `R` with `R.totalDim = 1` coincide. -/
theorem MultipartiteState.eq_of_totalDim_one {m : ℕ} {R : PartyPartition m}
    (h1 : R.totalDim = 1) (μ ν : MultipartiteState R) : μ = ν := by
  have hsub : Subsingleton R.Idx := Fintype.card_le_one_iff_subsingleton.mp <| by
    rw [R.card_idx, h1]
  have hne : Nonempty R.Idx := μ.2.nonempty
  obtain ⟨x₀⟩ := hne
  apply Subtype.ext
  ext x y
  rw [Subsingleton.elim x x₀, Subsingleton.elim y x₀]
  have htr1 := μ.2.trace
  have htr2 := ν.2.trace
  rw [Matrix.trace, Finset.sum_eq_single x₀
    (fun z _ hz ↦ absurd (Subsingleton.elim z x₀) hz) (by simp)] at htr1 htr2
  exact htr1.trans htr2.symm

/-- Tensor product `R ⊗ T = (R_1 ⊗ T_1) ⊗ ⋯ ⊗ (R_m ⊗ T_m)` of two `m`-party partitions `R` and `T`
(`main.tex:300-304`). -/
@[expose]
def PartyPartition.tensor {m : ℕ} (R T : PartyPartition m) : PartyPartition m where
  dims j := R.dims j * T.dims j

@[simp]
theorem PartyPartition.tensor_dims {m : ℕ} (R T : PartyPartition m) (j : Fin m) :
    (R.tensor T).dims j = R.dims j * T.dims j :=
  rfl

@[simp]
theorem PartyPartition.tensor_totalDim {m : ℕ} (R T : PartyPartition m) :
    (R.tensor T).totalDim = R.totalDim * T.totalDim := by
  simp [PartyPartition.totalDim, Finset.prod_mul_distrib]

/-- Canonical partywise basis equivalence `(R.Idx × T.Idx) ≃ (R.tensor T).Idx` regrouping
`(R_1 ⊗ ⋯ ⊗ R_m) ⊗ (T_1 ⊗ ⋯ ⊗ T_m)` into `(R_1 ⊗ T_1) ⊗ ⋯ ⊗ (R_m ⊗ T_m)`. -/
def PartyPartition.tensorIdxEquiv {m : ℕ} (R T : PartyPartition m) :
    (R.Idx × T.Idx) ≃ (R.tensor T).Idx where
  toFun pq j := finProdFinEquiv (pq.1 j, pq.2 j)
  invFun x := (fun j ↦ (finProdFinEquiv.symm (x j)).1, fun j ↦ (finProdFinEquiv.symm (x j)).2)
  left_inv pq := by
    ext j <;> simp
  right_inv x := by
    funext j
    exact finProdFinEquiv.apply_symm_apply (x j)

@[simp]
theorem PartyPartition.tensorIdxEquiv_apply {m : ℕ} (R T : PartyPartition m)
    (pq : R.Idx × T.Idx) (j : Fin m) :
    R.tensorIdxEquiv T pq j = finProdFinEquiv (pq.1 j, pq.2 j) := by
  rfl

@[simp]
theorem PartyPartition.tensorIdxEquiv_symm_apply {m : ℕ} (R T : PartyPartition m)
    (x : (R.tensor T).Idx) :
    (R.tensorIdxEquiv T).symm x =
      (fun j ↦ (finProdFinEquiv.symm (x j)).1, fun j ↦ (finProdFinEquiv.symm (x j)).2) := by
  rfl

/-- Tensor product `ρ ⊗ σ` of an `m`-party state `ρ` on `R` and an `m`-party state `σ` on `T`,
evaluated as a state on the `m`-party partition `R ⊗ T = (R_1 ⊗ T_1) ⊗ ⋯ ⊗ (R_m ⊗ T_m)`
(`main.tex:315-317`). -/
def MultipartiteState.tensor {m : ℕ} {R T : PartyPartition m}
    (ρ : MultipartiteState R) (σ : MultipartiteState T) :
    MultipartiteState (R.tensor T) :=
  ⟨(ρ.1 ⊗ₖ σ.1).submatrix (R.tensorIdxEquiv T).symm (R.tensorIdxEquiv T).symm,
    (isDensityMatrix_submatrix_equiv _).mpr (isDensityMatrix_kronecker ρ.2 σ.2)⟩

@[simp]
theorem MultipartiteState.coe_tensor {m : ℕ} {R T : PartyPartition m}
    (ρ : MultipartiteState R) (σ : MultipartiteState T) :
    (ρ.tensor σ).1 =
      (ρ.1 ⊗ₖ σ.1).submatrix (R.tensorIdxEquiv T).symm (R.tensorIdxEquiv T).symm := by
  rfl

/-- `n`-fold tensor power `R^{(1)} ⊗ ⋯ ⊗ R^{(n)}` of an `m`-party partition `R`
(`main.tex:306-310`), whose `j`-th party has Hilbert space `(R_j)^{\otimes n}` of dimension
`natFoldPow (R.dims j) n = (R.dims j)^n`. By left-to-right folding, `R.pow (n + 1)` is
definitionally `R.tensor (R.pow n)`. -/
@[expose]
def PartyPartition.pow {m : ℕ} (R : PartyPartition m) : ℕ → PartyPartition m
  | 0 => ⟨fun _ ↦ 1⟩
  | n + 1 => R.tensor (R.pow n)

@[simp]
theorem PartyPartition.pow_zero_dims {m : ℕ} (R : PartyPartition m) (j : Fin m) :
    (R.pow 0).dims j = 1 :=
  rfl

@[simp]
theorem PartyPartition.pow_succ {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    R.pow (n + 1) = R.tensor (R.pow n) :=
  rfl

theorem PartyPartition.pow_dims_eq_pow {m : ℕ} (R : PartyPartition m) (n : ℕ) (j : Fin m) :
    (R.pow n).dims j = (R.dims j) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ']

@[simp]
theorem PartyPartition.pow_totalDim {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    (R.pow n).totalDim = R.totalDim ^ n := by
  induction n with
  | zero => simp [PartyPartition.totalDim]
  | succ n ih => simp [ih, pow_succ']

theorem PartyPartition.pow_dims {m : ℕ} (R : PartyPartition m) (n : ℕ) (j : Fin m) :
    (R.pow n).dims j = natFoldPow (R.dims j) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Canonical partywise equivalence `(Fin n → R.Idx) ≃ (R.pow n).Idx` identifying `n` copies
`R^{(1)} ⊗ ⋯ ⊗ R^{(n)}` of an `m`-party partition `R` with `R.pow n` by grouping the `n` copies
of each party `j` via `finPowEquiv (R.dims j) n`. -/
def PartyPartition.powIdxEquiv {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    (Fin n → R.Idx) ≃ (R.pow n).Idx where
  toFun x j := ((finPowEquiv (R.dims j) n).trans (finCongr (R.pow_dims n j).symm)) (fun k ↦ x k j)
  invFun y k j := ((finPowEquiv (R.dims j) n).trans (finCongr (R.pow_dims n j).symm)).symm (y j) k
  left_inv x := by
    funext k j
    exact congr_fun (((finPowEquiv (R.dims j) n).trans
      (finCongr (R.pow_dims n j).symm)).symm_apply_apply (fun k' ↦ x k' j)) k
  right_inv y := by
    funext j
    exact ((finPowEquiv (R.dims j) n).trans
      (finCongr (R.pow_dims n j).symm)).apply_symm_apply (y j)

@[simp]
theorem PartyPartition.powIdxEquiv_apply {m : ℕ} (R : PartyPartition m) (n : ℕ)
    (x : Fin n → R.Idx) (j : Fin m) :
    R.powIdxEquiv n x j =
      ((finPowEquiv (R.dims j) n).trans (finCongr (R.pow_dims n j).symm)) (fun k ↦ x k j) := by
  rfl

@[simp]
theorem PartyPartition.powIdxEquiv_symm_apply {m : ℕ} (R : PartyPartition m) (n : ℕ)
    (y : (R.pow n).Idx) (k : Fin n) (j : Fin m) :
    (R.powIdxEquiv n).symm y k j =
      ((finPowEquiv (R.dims j) n).trans (finCongr (R.pow_dims n j).symm)).symm (y j) k := by
  rfl

/-! ### 2. Partywise cyclic permutation unitaries -/

/-- Single-party cyclic permutation unitary cycling the `n` copies `R^{(1)}_j, ..., R^{(n)}_j` of a
`d`-dimensional register according to `i ↦ i + 1 (mod n)`, transported to `Fin (natFoldPow d n)`
via `finPowEquiv d n`. -/
def singlePartyCyclicUnitary (d n : ℕ) :
    Matrix (Fin (natFoldPow d n)) (Fin (natFoldPow d n)) ℂ :=
  (registerPermUnitary (fun _ : Fin n ↦ d) (finCyclicPerm n)).submatrix
    (finPowEquiv d n).symm (finPowEquiv d n).symm

theorem singlePartyCyclicUnitary_def (d n : ℕ) :
    singlePartyCyclicUnitary d n =
      (registerPermUnitary (fun _ : Fin n ↦ d) (finCyclicPerm n)).submatrix
        (finPowEquiv d n).symm (finPowEquiv d n).symm := by
  rfl

theorem singlePartyCyclicUnitary_mem_unitaryGroup (d n : ℕ) :
    singlePartyCyclicUnitary d n ∈ unitaryGroup (Fin (natFoldPow d n)) ℂ := by
  rw [singlePartyCyclicUnitary_def, submatrix_equiv_mem_unitary]
  exact registerPermUnitary_const_mem_unitaryGroup (finCyclicPerm n)

/-- Single-party cyclic permutation unitary on party `j` of `R.pow n`. -/
def partyLocalCyclicUnitary {m : ℕ} (R : PartyPartition m) (n : ℕ) (j : Fin m) :
    Matrix (Fin ((R.pow n).dims j)) (Fin ((R.pow n).dims j)) ℂ :=
  (singlePartyCyclicUnitary (R.dims j) n).submatrix
    (finCongr (R.pow_dims n j)) (finCongr (R.pow_dims n j))

theorem partyLocalCyclicUnitary_def {m : ℕ} (R : PartyPartition m) (n : ℕ) (j : Fin m) :
    partyLocalCyclicUnitary R n j =
      (singlePartyCyclicUnitary (R.dims j) n).submatrix
        (finCongr (R.pow_dims n j)) (finCongr (R.pow_dims n j)) := by
  rfl

theorem partyLocalCyclicUnitary_mem_unitaryGroup {m : ℕ} (R : PartyPartition m) (n : ℕ)
    (j : Fin m) :
    partyLocalCyclicUnitary R n j ∈ unitaryGroup (Fin ((R.pow n).dims j)) ℂ := by
  rw [partyLocalCyclicUnitary_def, submatrix_equiv_mem_unitary]
  exact singlePartyCyclicUnitary_mem_unitaryGroup (R.dims j) n

/-- **Multipartite cyclic permutation unitary** `U_π` on `R^{(1)} ⊗ ⋯ ⊗ R^{(n)}`
(`main.tex:306-310`), formed by composing (taking the `m`-party tensor product `piKronecker` of)
the cyclic permutation unitary `partyLocalCyclicUnitary R n j` on each party `j`. -/
def partyCyclicPermUnitary {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    Matrix (R.pow n).Idx (R.pow n).Idx ℂ :=
  piKronecker (fun j : Fin m ↦ partyLocalCyclicUnitary R n j)

theorem partyCyclicPermUnitary_def {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    partyCyclicPermUnitary R n =
      piKronecker (fun j : Fin m ↦ partyLocalCyclicUnitary R n j) := by
  rfl

theorem partyCyclicPermUnitary_mem_unitaryGroup {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    partyCyclicPermUnitary R n ∈ unitaryGroup (R.pow n).Idx ℂ :=
  piKronecker_mem_unitaryGroup fun j ↦ partyLocalCyclicUnitary_mem_unitaryGroup R n j

@[simp]
theorem partyCyclicPermUnitary_conjTranspose_mul_self {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    (partyCyclicPermUnitary R n)ᴴ * partyCyclicPermUnitary R n = 1 := by
  have h := mem_unitaryGroup_iff'.mp (partyCyclicPermUnitary_mem_unitaryGroup R n)
  rwa [star_eq_conjTranspose] at h

/-- Action of `partyCyclicPermUnitary R n` on a density matrix `ρ` on `R.pow n`. -/
def MultipartiteState.cyclicConj {m : ℕ} {R : PartyPartition m} {n : ℕ}
    (ρ : MultipartiteState (R.pow n)) : MultipartiteState (R.pow n) :=
  ⟨partyCyclicPermUnitary R n * ρ.1 * (partyCyclicPermUnitary R n)ᴴ,
    ρ.2.conj_of_conjTranspose_mul_self (partyCyclicPermUnitary_conjTranspose_mul_self R n)⟩

@[simp]
theorem MultipartiteState.coe_cyclicConj {m : ℕ} {R : PartyPartition m} {n : ℕ}
    (ρ : MultipartiteState (R.pow n)) :
    ρ.cyclicConj.1 = partyCyclicPermUnitary R n * ρ.1 * (partyCyclicPermUnitary R n)ᴴ := by
  rfl

/-! ### 3. Entanglement measures and invariance/continuity predicates -/

/-- **Entanglement measure on `m`-party states** (`main.tex:313-314`): a non-negative quantity `f`
defined on density matrices across all `m`-party partitions `R` of `ℂ^d` for all `d`. -/
structure EntanglementMeasure (m : ℕ) where
  /-- Evaluation of the entanglement measure on a state `ρ` of an `m`-party partition `R`. -/
  eval : ∀ {R : PartyPartition m}, MultipartiteState R → ℝ
  /-- Every value `f(ρ)` is non-negative (`ℝ₊`). -/
  eval_nonneg : ∀ {R : PartyPartition m} (ρ : MultipartiteState R), 0 ≤ eval ρ

instance {m : ℕ} :
    CoeFun (EntanglementMeasure m)
      (fun _ ↦ ∀ {R : PartyPartition m}, MultipartiteState R → ℝ) where
  coe f := f.eval

@[simp]
theorem EntanglementMeasure.coe_mk {m : ℕ}
    (eval : ∀ {R : PartyPartition m}, MultipartiteState R → ℝ)
    (hnonneg : ∀ {R : PartyPartition m} (ρ : MultipartiteState R), 0 ≤ eval ρ)
    {R : PartyPartition m} (ρ : MultipartiteState R) :
    (EntanglementMeasure.mk eval hnonneg) ρ = eval ρ := by
  rfl

/-- **Additivity of an `m`-party entanglement measure** (`main.tex:314-317`): for any `m`-party
partitions `R, T` and any states `ρ` on `R` and `σ` on `T`, `f(ρ ⊗ σ) = f(ρ) + f(σ)` where `ρ ⊗ σ`
is evaluated with respect to `R ⊗ T = (R_1 ⊗ T_1) ⊗ ⋯ ⊗ (R_m ⊗ T_m)`. -/
def IsEntanglementAdditive {m : ℕ} (f : EntanglementMeasure m) : Prop :=
  ∀ {R T : PartyPartition m} (ρ : MultipartiteState R) (σ : MultipartiteState T),
    f (ρ.tensor σ) = f ρ + f σ

theorem isEntanglementAdditive_iff {m : ℕ} {f : EntanglementMeasure m} :
    IsEntanglementAdditive f ↔
      ∀ {R T : PartyPartition m} (ρ : MultipartiteState R) (σ : MultipartiteState T),
        f (ρ.tensor σ) = f ρ + f σ :=
  Iff.rfl

/-- **Invariance under cyclic permutation** of an `m`-party entanglement measure
(`main.tex:317-320`): for any `m`-party partition `R`, any `n : ℕ`, and any state `ρ` on
`R^{(1)} ⊗ ⋯ ⊗ R^{(n)}` (`R.pow n`), `f(U_π ρ U_π†) = f(ρ)`. -/
def IsCyclicPermInvariant {m : ℕ} (f : EntanglementMeasure m) : Prop :=
  ∀ {R : PartyPartition m} {n : ℕ} (ρ : MultipartiteState (R.pow n)),
    f ρ.cyclicConj = f ρ

theorem isCyclicPermInvariant_iff {m : ℕ} {f : EntanglementMeasure m} :
    IsCyclicPermInvariant f ↔
      ∀ {R : PartyPartition m} {n : ℕ} (ρ : MultipartiteState (R.pow n)),
        f ρ.cyclicConj = f ρ :=
  Iff.rfl

/-- **Invariance under local unitaries** (`main.tex:341-342`): for any `m`-party partition `R`,
any family of local unitaries `U_j ∈ U(R_j)`, and any state `ρ` on `R`,
`f((U_1 ⊗ ⋯ ⊗ U_m) ρ (U_1 ⊗ ⋯ ⊗ U_m)†) = f(ρ)`. -/
def IsLocalUnitaryInvariant {m : ℕ} (f : EntanglementMeasure m) : Prop :=
  ∀ {R : PartyPartition m} (U : ∀ j : Fin m, unitaryGroup (Fin (R.dims j)) ℂ)
    (ρ : MultipartiteState R),
    f ⟨piKronecker (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)) * ρ.1 *
        (piKronecker (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)))ᴴ,
      ρ.2.conj_of_conjTranspose_mul_self (by
        have hmem := piKronecker_mem_unitaryGroup (fun j ↦ (U j).2)
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hmem)⟩ = f ρ

theorem isLocalUnitaryInvariant_iff {m : ℕ} {f : EntanglementMeasure m} :
    IsLocalUnitaryInvariant f ↔
      ∀ {R : PartyPartition m} (U : ∀ j : Fin m, unitaryGroup (Fin (R.dims j)) ℂ)
        (ρ : MultipartiteState R),
        f ⟨piKronecker (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)) * ρ.1 *
            (piKronecker (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)))ᴴ,
          ρ.2.conj_of_conjTranspose_mul_self (by
            have hmem := piKronecker_mem_unitaryGroup (fun j ↦ (U j).2)
            simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hmem)⟩ = f ρ :=
  Iff.rfl

/-- Local unitary invariance implies cyclic permutation invariance (`main.tex:341-342`), because
the multipartite cyclic permutation `partyCyclicPermUnitary R n` is the `m`-party tensor product
`piKronecker` of the single-party cyclic permutation unitaries on each party. -/
theorem IsLocalUnitaryInvariant.isCyclicPermInvariant {m : ℕ} {f : EntanglementMeasure m}
    (hlu : IsLocalUnitaryInvariant f) : IsCyclicPermInvariant f := by
  rw [isCyclicPermInvariant_iff]
  intro R n ρ
  exact hlu (fun j ↦ ⟨partyLocalCyclicUnitary R n j,
    partyLocalCyclicUnitary_mem_unitaryGroup R n j⟩) ρ

/-- **Non-constancy** of an `m`-party entanglement measure (`main.tex:331`): there exist an
`m`-party partition `R` and states `ρ, σ` on `R` such that `|f(ρ) - f(σ)| > 0`. -/
def IsEntanglementNonConstant {m : ℕ} (f : EntanglementMeasure m) : Prop :=
  ∃ (R : PartyPartition m) (ρ σ : MultipartiteState R), 0 < |f ρ - f σ|

theorem isEntanglementNonConstant_iff {m : ℕ} {f : EntanglementMeasure m} :
    IsEntanglementNonConstant f ↔
      ∃ (R : PartyPartition m) (ρ σ : MultipartiteState R), 0 < |f ρ - f σ| :=
  Iff.rfl

/-- Any witnessing partition `R` for `IsEntanglementNonConstant f` automatically satisfies
`2 ≤ R.totalDim`. -/
theorem two_le_totalDim_of_eval_ne {m : ℕ} {f : EntanglementMeasure m} {R : PartyPartition m}
    {ρ σ : MultipartiteState R} (hne : 0 < |f ρ - f σ|) : 2 ≤ R.totalDim := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < R.totalDim := by
    rw [← R.card_idx]
    exact Fintype.card_pos_iff.mpr ρ.2.nonempty
  have h1 : R.totalDim = 1 := by omega
  have hEq := MultipartiteState.eq_of_totalDim_one h1 ρ σ
  subst hEq
  simp at hne

/-- **Asymptotic continuity** of an `m`-party entanglement measure (`main.tex:123-132`,
`main.tex:313-314`): there exist `K : ℝ` and `η : ℝ → ℝ` vanishing at `0⁺` such that for every
`m`-party partition `R` (of total dimension `d = R.totalDim`) and all states `μ, ν` on `R`,
`|f(μ) - f(ν)| ≤ K ‖μ - ν‖₁ log d + η(‖μ - ν‖₁)`. -/
def IsEntanglementAsymptoticallyContinuous {m : ℕ} (f : EntanglementMeasure m) : Prop :=
  ∃ (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
    ∀ {R : PartyPartition m} (μ ν : MultipartiteState R),
      |f μ - f ν| ≤
        K * (μ.1 - ν.1).traceNorm * Real.log R.totalDim + η (μ.1 - ν.1).traceNorm

theorem isEntanglementAsymptoticallyContinuous_iff {m : ℕ} {f : EntanglementMeasure m} :
    IsEntanglementAsymptoticallyContinuous f ↔
      ∃ (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
        ∀ {R : PartyPartition m} (μ ν : MultipartiteState R),
          |f μ - f ν| ≤
            K * (μ.1 - ν.1).traceNorm * Real.log R.totalDim + η (μ.1 - ν.1).traceNorm :=
  Iff.rfl

/-- **"More than asymptotic" continuity** of an `m`-party entanglement measure: there exist `α <
1`, `K : ℝ`, and `η : ℝ → ℝ`
vanishing at `0⁺` such that for every `m`-party partition `R` (of total dimension `d = R.totalDim`)
and all states `μ, ν` on `R`, `|f(μ) - f(ν)| ≤ K ‖μ - ν‖₁ (log d)^α + η(‖μ - ν‖₁)`. -/
def IsEntanglementMoreThanAsymptoticallyContinuous {m : ℕ} (f : EntanglementMeasure m) : Prop :=
  ∃ (α : ℝ) (_ : α < 1) (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
    ∀ {R : PartyPartition m} (μ ν : MultipartiteState R),
      |f μ - f ν| ≤
        K * (μ.1 - ν.1).traceNorm * (Real.log R.totalDim) ^ α + η (μ.1 - ν.1).traceNorm

theorem isEntanglementMoreThanAsymptoticallyContinuous_iff {m : ℕ} {f : EntanglementMeasure m} :
    IsEntanglementMoreThanAsymptoticallyContinuous f ↔
      ∃ (α : ℝ) (_ : α < 1) (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
        ∀ {R : PartyPartition m} (μ ν : MultipartiteState R),
          |f μ - f ν| ≤
            K * (μ.1 - ν.1).traceNorm * (Real.log R.totalDim) ^ α + η (μ.1 - ν.1).traceNorm :=
  Iff.rfl

end Papers.arxiv_1910_11354
