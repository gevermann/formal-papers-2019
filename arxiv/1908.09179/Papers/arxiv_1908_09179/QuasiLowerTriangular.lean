module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Quasi-Lower-Triangular Matrices of Finite or Countably Infinite Dimension

This module formalizes Section 2.3 of Darij Grinberg, *Commutators, matrices and an identity of
Copeland* (`arXiv:1908.09179v1`): finite and countably infinite matrices indexed by `MatrixDim m`
for `m : ℕ∞`, where `MatrixDim m = {i : ℕ // (i : ℕ∞) < m}`, together with canonical equivalences
to `Fin n` (for `m = n`) and `ℕ` (for `m = ⊤`), the tameness predicates `IsKLowerTriangular` and
`IsQuasiLowerTriangular`, multiplication via `finsum`, and the associative unital ring
`QuasiLowerTriangular m R`.

## Main declarations

* `Papers.arxiv_1908_09179.MatrixDim`, `Papers.arxiv_1908_09179.MatrixDim.equivFin`,
  `Papers.arxiv_1908_09179.MatrixDim.equivNat`: unified index type `{i : ℕ // (i : ℕ∞) < m}` for
  dimensions `m : ℕ∞`, with canonical equivalences `MatrixDim (n : ℕ∞) ≃ Fin n` and
  `MatrixDim ⊤ ≃ ℕ`.
* `Papers.arxiv_1908_09179.IsKLowerTriangular`, `Papers.arxiv_1908_09179.isKLowerTriangular_def`,
  `Papers.arxiv_1908_09179.isKLowerTriangular_iff`: a `MatrixDim u × MatrixDim v` matrix $A$ is
  $k$-lower-triangular ($k \in \mathbb{Z}$) if $A_{i, j} = 0$ whenever $i < j + k$ (Definition 2.1).
* `Papers.arxiv_1908_09179.IsQuasiLowerTriangular`,
  `Papers.arxiv_1908_09179.isQuasiLowerTriangular_def`,
  `Papers.arxiv_1908_09179.isQuasiLowerTriangular_iff`: existence of $k \in \mathbb{Z}$ such that
  $A$ is $k$-lower-triangular (Definition 2.2).
* `Papers.arxiv_1908_09179.isKLowerTriangular_of_finite_cols`,
  `Papers.arxiv_1908_09179.isQuasiLowerTriangular_of_finite_cols` (Proposition 2.3, with sharp
  parameter $1 - \ell$), `Papers.arxiv_1908_09179.isQuasiLowerTriangular_of_finite_support`
  (Proposition 2.4).
* `Papers.arxiv_1908_09179.qltMul`, `Papers.arxiv_1908_09179.qltMul_apply`,
  `Papers.arxiv_1908_09179.qltMul_eq_mul_fin`,
  `Papers.arxiv_1908_09179.IsKLowerTriangular.mul_summand_finite_support`,
  `Papers.arxiv_1908_09179.isKLowerTriangular_qltMul`,
  `Papers.arxiv_1908_09179.isQuasiLowerTriangular_qltMul` (Proposition 2.5),
  `Papers.arxiv_1908_09179.qltMul_assoc` (Proposition 2.6).
* `Papers.arxiv_1908_09179.QuasiLowerTriangular`,
  `Papers.arxiv_1908_09179.QuasiLowerTriangular.instRing`,
  `Papers.arxiv_1908_09179.QuasiLowerTriangular.ringEquivMatrixFin`: the associative unital ring
  of square quasi-lower-triangular matrices over any associative unital ring `R`, and its canonical
  ring isomorphism with `Matrix (Fin n) (Fin n) R` for finite `m = (n : ℕ)`.

## Source correspondence

Corresponds to Darij Grinberg, *Commutators, matrices and an identity of Copeland*
(`arXiv:1908.09179v1`), Section 2.3:
* Definition 2.1: `Papers.arxiv_1908_09179.IsKLowerTriangular`.
* Definition 2.2: `Papers.arxiv_1908_09179.IsQuasiLowerTriangular`.
* Proposition 2.3: `Papers.arxiv_1908_09179.isQuasiLowerTriangular_of_finite_cols`,
  `Papers.arxiv_1908_09179.isKLowerTriangular_of_finite_cols` (sharp shift `1 - ℓ`; see
  `README.md`).
* Proposition 2.4: `Papers.arxiv_1908_09179.isQuasiLowerTriangular_of_finite_support`.
* Proposition 2.5: `Papers.arxiv_1908_09179.IsKLowerTriangular.mul_summand_finite_support`,
  `Papers.arxiv_1908_09179.isKLowerTriangular_qltMul`,
  `Papers.arxiv_1908_09179.isQuasiLowerTriangular_qltMul`.
* Proposition 2.6: `Papers.arxiv_1908_09179.qltMul_assoc`,
  `Papers.arxiv_1908_09179.QuasiLowerTriangular.instRing`.
-/

public section

namespace Papers.arxiv_1908_09179

/-! ### 1. Unified finite or countably infinite index type -/

/-- The index type `{0, 1, ..., m - 1}` of size `m : ℕ∞`: natural numbers `i` satisfying
`(i : ℕ∞) < m`. Canonically equivalent to `Fin n` when `m = (n : ℕ)` and to `ℕ` when `m = ⊤`. -/
abbrev MatrixDim (m : ℕ∞) : Type := {i : ℕ // (i : ℕ∞) < m}

namespace MatrixDim

/-- Construct an index in `MatrixDim m` from `i : ℕ` with `(i : ℕ∞) < m`. -/
@[expose]
def mk {m : ℕ∞} (i : ℕ) (hi : (i : ℕ∞) < m) : MatrixDim m := ⟨i, hi⟩

/-- Definitional unfolding lemma for `MatrixDim.mk`. -/
theorem mk_def {m : ℕ∞} (i : ℕ) (hi : (i : ℕ∞) < m) : mk i hi = ⟨i, hi⟩ := rfl

@[simp, grind =]
theorem val_mk {m : ℕ∞} (i : ℕ) (hi : (i : ℕ∞) < m) : (mk i hi).val = i := rfl

@[simp, grind =]
theorem mk_val {m : ℕ∞} (i : MatrixDim m) : mk i.val i.2 = i := rfl

/-- Every index `i : MatrixDim m` satisfies `(i.val : ℕ∞) < m`. -/
theorem val_lt {m : ℕ∞} (i : MatrixDim m) : (i.val : ℕ∞) < m := i.2

/-- Every index `i : MatrixDim (n : ℕ∞)` satisfies `i.val < n`. -/
theorem val_lt_nat {n : ℕ} (i : MatrixDim (n : ℕ∞)) : i.val < n :=
  ENat.natCast_lt_natCast.mp i.2

/-- Construct an index in `MatrixDim ⊤` from any `i : ℕ`. -/
@[expose]
def ofNat (i : ℕ) : MatrixDim ⊤ := ⟨i, WithTop.coe_lt_top i⟩

@[simp, grind =]
theorem val_ofNat (i : ℕ) : (ofNat i).val = i := rfl

/-- Canonical equivalence `MatrixDim (n : ℕ∞) ≃ Fin n`. -/
@[expose]
def equivFin (n : ℕ) : MatrixDim (n : ℕ∞) ≃ Fin n where
  toFun i := ⟨i.val, ENat.natCast_lt_natCast.mp i.2⟩
  invFun i := ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivFin_apply_val (n : ℕ) (i : MatrixDim (n : ℕ∞)) :
    (equivFin n i).val = i.val := by
  rfl

@[simp, grind =]
theorem equivFin_symm_apply_val (n : ℕ) (i : Fin n) :
    ((equivFin n).symm i).val = i.val := by
  rfl

/-- Canonical equivalence `MatrixDim ⊤ ≃ ℕ`. -/
@[expose]
def equivNat : MatrixDim ⊤ ≃ ℕ where
  toFun i := i.val
  invFun i := ofNat i
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivNat_apply (i : MatrixDim ⊤) : equivNat i = i.val := rfl

@[simp, grind =]
theorem equivNat_symm_apply (i : ℕ) : equivNat.symm i = ofNat i := rfl

/-- Unique inhabitant of `MatrixDim (1 : ℕ∞)`. -/
@[expose]
def zeroOne : MatrixDim (1 : ℕ∞) := ⟨0, by norm_cast⟩

@[simp, grind =]
theorem val_zeroOne : zeroOne.val = 0 := rfl

/-- Given a bound `N : ℕ`, the finite set of indices in `MatrixDim m` with `val < N`. -/
@[expose]
def finsetLt (m : ℕ∞) (N : ℕ) : Finset (MatrixDim m) :=
  (Finset.range N).biUnion fun k ↦
    if hk : (k : ℕ∞) < m then {⟨k, hk⟩} else ∅

@[simp, grind =]
theorem mem_finsetLt_iff {m : ℕ∞} {N : ℕ} {i : MatrixDim m} :
    i ∈ finsetLt m N ↔ i.val < N := by
  simp only [finsetLt, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨k, hkN, hmem⟩
    split_ifs at hmem with hkm
    · rw [Finset.mem_singleton] at hmem
      rw [hmem]
      exact hkN
    · simp at hmem
  · intro hi
    refine ⟨i.val, hi, ?_⟩
    simp [i.2]

end MatrixDim

/-- Finite type instance on `MatrixDim (n : ℕ∞)` induced by `MatrixDim.equivFin n`. -/
scoped instance instFintypeMatrixDimCoe (n : ℕ) : Fintype (MatrixDim (n : ℕ∞)) :=
  Fintype.ofEquiv (Fin n) (MatrixDim.equivFin n).symm

/-- Uniqueness instance for `MatrixDim (1 : ℕ∞)`, with default `MatrixDim.zeroOne`. -/
scoped instance instUniqueMatrixDimOne : Unique (MatrixDim (1 : ℕ∞)) where
  default := MatrixDim.zeroOne
  uniq i := Subtype.ext (Nat.lt_one_iff.mp (MatrixDim.val_lt_nat i))

/-! ### 2. $k$-lower-triangular and quasi-lower-triangular matrices -/

section Predicates

variable {u v : ℕ∞} {R : Type*} [Zero R]

/-- A `Matrix (MatrixDim u) (MatrixDim v) R` is `k`-lower-triangular (`k : ℤ`) if `A i j = 0`
whenever `(i.val : ℤ) < (j.val : ℤ) + k`. -/
@[expose]
def IsKLowerTriangular (k : ℤ) (A : Matrix (MatrixDim u) (MatrixDim v) R) : Prop :=
  ∀ i j, (i.val : ℤ) < (j.val : ℤ) + k → A i j = 0

/-- Definitional unfolding lemma for `IsKLowerTriangular`. -/
theorem isKLowerTriangular_def (k : ℤ) (A : Matrix (MatrixDim u) (MatrixDim v) R) :
    IsKLowerTriangular k A = ∀ i j, (i.val : ℤ) < (j.val : ℤ) + k → A i j = 0 := rfl

@[grind =]
theorem isKLowerTriangular_iff {k : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R} :
    IsKLowerTriangular k A ↔ ∀ i j, (i.val : ℤ) < (j.val : ℤ) + k → A i j = 0 := Iff.rfl

/-- A matrix `A : Matrix (MatrixDim u) (MatrixDim v) R` is quasi-lower-triangular if there exists
`k : ℤ` such that `A` is `k`-lower-triangular. -/
@[expose]
def IsQuasiLowerTriangular (A : Matrix (MatrixDim u) (MatrixDim v) R) : Prop :=
  ∃ k : ℤ, IsKLowerTriangular k A

/-- Definitional unfolding lemma for `IsQuasiLowerTriangular`. -/
theorem isQuasiLowerTriangular_def (A : Matrix (MatrixDim u) (MatrixDim v) R) :
    IsQuasiLowerTriangular A = ∃ k : ℤ, IsKLowerTriangular k A := rfl

@[grind =]
theorem isQuasiLowerTriangular_iff {A : Matrix (MatrixDim u) (MatrixDim v) R} :
    IsQuasiLowerTriangular A ↔ ∃ k : ℤ, IsKLowerTriangular k A := Iff.rfl

/-- Monotonicity of `IsKLowerTriangular` in the shift parameter `k`: if `k' ≤ k`, then any
`k`-lower-triangular matrix is also `k'`-lower-triangular. -/
theorem IsKLowerTriangular.mono {k k' : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (h : IsKLowerTriangular k A) (hk : k' ≤ k) : IsKLowerTriangular k' A :=
  fun i j hij ↦ h i j (lt_of_lt_of_le hij (by omega))

/-- The zero matrix is `k`-lower-triangular for every `k : ℤ`. -/
theorem isKLowerTriangular_zero (k : ℤ) :
    IsKLowerTriangular k (0 : Matrix (MatrixDim u) (MatrixDim v) R) :=
  fun _ _ _ ↦ rfl

/-- The zero matrix is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_zero :
    IsQuasiLowerTriangular (0 : Matrix (MatrixDim u) (MatrixDim v) R) :=
  ⟨0, isKLowerTriangular_zero 0⟩

/-- Every `u × ℓ` matrix with finite column count `ℓ : ℕ` is `(1 - (ℓ : ℤ))`-lower-triangular. -/
theorem isKLowerTriangular_of_finite_cols (ℓ : ℕ)
    (A : Matrix (MatrixDim u) (MatrixDim (ℓ : ℕ∞)) R) :
    IsKLowerTriangular (1 - (ℓ : ℤ)) A := by
  intro i j hij
  have hj : j.val < ℓ := MatrixDim.val_lt_nat j
  omega

/-- Every `u × ℓ` matrix with finite column count `ℓ : ℕ` is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_of_finite_cols (ℓ : ℕ)
    (A : Matrix (MatrixDim u) (MatrixDim (ℓ : ℕ∞)) R) :
    IsQuasiLowerTriangular A :=
  ⟨1 - (ℓ : ℤ), isKLowerTriangular_of_finite_cols ℓ A⟩

/-- Every matrix (finite or infinite) with finitely many nonzero entries is
quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_of_finite_support
    {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hfin : {p : MatrixDim u × MatrixDim v | A p.1 p.2 ≠ 0}.Finite) :
    IsQuasiLowerTriangular A := by
  classical
  let s : Finset (MatrixDim u × MatrixDim v) := hfin.toFinset
  let M : ℕ := s.sup fun p ↦ p.2.val + 1
  refine ⟨-(M : ℤ), fun i j hij ↦ ?_⟩
  by_contra hne
  have hmem : (i, j) ∈ s := hfin.mem_toFinset.mpr hne
  have hle : j.val + 1 ≤ M :=
    Finset.le_sup (f := fun p : MatrixDim u × MatrixDim v ↦ p.2.val + 1) hmem
  omega

/-- Every `k`-lower-triangular matrix has bounded nonzero column indices in each row `i`:
if `A i j ≠ 0`, then `(j.val : ℤ) ≤ (i.val : ℤ) - k`. -/
theorem IsKLowerTriangular.col_bound {k : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsKLowerTriangular k A) {i : MatrixDim u} {j : MatrixDim v} (hne : A i j ≠ 0) :
    (j.val : ℤ) ≤ (i.val : ℤ) - k := by
  by_contra h
  exact hne (hA i j (by omega))

/-- Every `k`-lower-triangular matrix has finitely many nonzero entries in each row `i`. -/
theorem IsKLowerTriangular.finite_row_support {k : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsKLowerTriangular k A) (i : MatrixDim u) :
    {j : MatrixDim v | A i j ≠ 0}.Finite := by
  let N : ℕ := Int.toNat ((i.val : ℤ) - k) + 1
  refine (MatrixDim.finsetLt v N).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe, MatrixDim.mem_finsetLt_iff]
  have hle := hA.col_bound hj
  omega

/-- Every quasi-lower-triangular matrix has finitely many nonzero entries in each row `i`. -/
theorem IsQuasiLowerTriangular.finite_row_support {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsQuasiLowerTriangular A) (i : MatrixDim u) :
    {j : MatrixDim v | A i j ≠ 0}.Finite := by
  obtain ⟨k, hk⟩ := hA
  exact hk.finite_row_support i

end Predicates

section AddGroupClosure

variable {u v : ℕ∞} {R : Type*} [Ring R]

/-- The identity matrix on `MatrixDim u` is `0`-lower-triangular. -/
theorem isKLowerTriangular_one :
    IsKLowerTriangular 0 (1 : Matrix (MatrixDim u) (MatrixDim u) R) := by
  intro i j hij
  have hne : i ≠ j := fun h ↦ by subst h; omega
  exact Matrix.one_apply_ne hne

/-- The identity matrix on `MatrixDim u` is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_one :
    IsQuasiLowerTriangular (1 : Matrix (MatrixDim u) (MatrixDim u) R) :=
  ⟨0, isKLowerTriangular_one⟩

/-- The sum of a `k`-lower-triangular and an `ℓ`-lower-triangular matrix is
`min k ℓ`-lower-triangular. -/
theorem IsKLowerTriangular.add {k ℓ : ℤ} {A B : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsKLowerTriangular k A) (hB : IsKLowerTriangular ℓ B) :
    IsKLowerTriangular (min k ℓ) (A + B) := by
  intro i j hij
  rw [Matrix.add_apply, hA i j (lt_of_lt_of_le hij (by omega)),
    hB i j (lt_of_lt_of_le hij (by omega)), add_zero]

/-- The sum of two quasi-lower-triangular matrices is quasi-lower-triangular. -/
theorem IsQuasiLowerTriangular.add {A B : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsQuasiLowerTriangular A) (hB : IsQuasiLowerTriangular B) :
    IsQuasiLowerTriangular (A + B) := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨ℓ, hℓ⟩ := hB
  exact ⟨min k ℓ, hk.add hℓ⟩

/-- Negation preserves `k`-lower-triangularity. -/
theorem IsKLowerTriangular.neg {k : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsKLowerTriangular k A) : IsKLowerTriangular k (-A) := by
  intro i j hij
  rw [Matrix.neg_apply, hA i j hij, neg_zero]

/-- Negation preserves quasi-lower-triangularity. -/
theorem IsQuasiLowerTriangular.neg {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsQuasiLowerTriangular A) : IsQuasiLowerTriangular (-A) := by
  obtain ⟨k, hk⟩ := hA
  exact ⟨k, hk.neg⟩

/-- Subtraction preserves quasi-lower-triangularity. -/
theorem IsQuasiLowerTriangular.sub {A B : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsQuasiLowerTriangular A) (hB : IsQuasiLowerTriangular B) :
    IsQuasiLowerTriangular (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Scalar multiplication by `ℕ` preserves `k`-lower-triangularity. -/
theorem IsKLowerTriangular.nsmul {k : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsKLowerTriangular k A) (n : ℕ) : IsKLowerTriangular k (n • A) := by
  intro i j hij
  rw [Matrix.smul_apply, hA i j hij, smul_zero]

/-- Scalar multiplication by `ℤ` preserves `k`-lower-triangularity. -/
theorem IsKLowerTriangular.zsmul {k : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsKLowerTriangular k A) (n : ℤ) : IsKLowerTriangular k (n • A) := by
  intro i j hij
  rw [Matrix.smul_apply, hA i j hij, smul_zero]

end AddGroupClosure

/-! ### 3. Multiplication and associativity of quasi-lower-triangular matrices -/

section Multiplication

variable {u v w x : ℕ∞} {R : Type*} [Ring R]

/-- Matrix product for finite or countably infinite matrices over `R`, defined entrywise via
`finsum`: `(qltMul A B) i k = ∑ᶠ j, A i j * B j k`. Whenever `A` is quasi-lower-triangular,
the sum has finite support and agrees with the standard finite matrix product when `v` is
finite. -/
@[expose]
noncomputable def qltMul (A : Matrix (MatrixDim u) (MatrixDim v) R)
    (B : Matrix (MatrixDim v) (MatrixDim w) R) :
    Matrix (MatrixDim u) (MatrixDim w) R :=
  Matrix.of fun i k ↦ ∑ᶠ j : MatrixDim v, A i j * B j k

/-- Definitional unfolding lemma for `qltMul`. -/
theorem qltMul_def (A : Matrix (MatrixDim u) (MatrixDim v) R)
    (B : Matrix (MatrixDim v) (MatrixDim w) R) :
    qltMul A B = Matrix.of fun i k ↦ ∑ᶠ j : MatrixDim v, A i j * B j k := rfl

@[simp, grind =]
theorem qltMul_apply (A : Matrix (MatrixDim u) (MatrixDim v) R)
    (B : Matrix (MatrixDim v) (MatrixDim w) R) (i : MatrixDim u) (k : MatrixDim w) :
    qltMul A B i k = ∑ᶠ j : MatrixDim v, A i j * B j k := rfl

/-- When the inner dimension `v = (n : ℕ)` is finite, `qltMul A B` equals the standard Mathlib
matrix product `A * B`. -/
theorem qltMul_eq_mul_fin {n : ℕ} (A : Matrix (MatrixDim u) (MatrixDim (n : ℕ∞)) R)
    (B : Matrix (MatrixDim (n : ℕ∞)) (MatrixDim w) R) :
    qltMul A B = A * B := by
  ext i k
  rw [qltMul_apply, Matrix.mul_apply]
  exact finsum_eq_sum_of_fintype _

/-- Evaluation of `(qltMul A B) i k` as a finite sum over any finset `s` containing the row
support of row `i` of `A`. -/
theorem qltMul_apply_eq_sum_finset {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (B : Matrix (MatrixDim v) (MatrixDim w) R) (i : MatrixDim u) (k : MatrixDim w)
    {s : Finset (MatrixDim v)} (hs : ∀ j : MatrixDim v, A i j ≠ 0 → j ∈ s) :
    qltMul A B i k = ∑ j ∈ s, A i j * B j k := by
  rw [qltMul_apply, finsum_eq_sum_of_support_subset]
  intro j hj
  exact hs j fun h0 ↦ hj (by simp [h0])

/-- For a `k`-lower-triangular matrix `A`, the `(i, r)` entry of `qltMul A B` is computed by a
finite sum over `MatrixDim.finsetLt v (Int.toNat (i.val - k) + 1)`. -/
theorem qltMul_apply_eq_sum_finsetLt {k : ℤ} {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsKLowerTriangular k A) (B : Matrix (MatrixDim v) (MatrixDim w) R)
    (i : MatrixDim u) (r : MatrixDim w) :
    qltMul A B i r =
      ∑ j ∈ MatrixDim.finsetLt v (Int.toNat ((i.val : ℤ) - k) + 1), A i j * B j r := by
  refine qltMul_apply_eq_sum_finset B i r fun j hj ↦ ?_
  rw [MatrixDim.mem_finsetLt_iff]
  have hle := hA.col_bound hj
  omega

/-- For a `k`-lower-triangular matrix `A`, the support of `j ↦ A i j * B j r` is finite for every
`i` and `r`. -/
theorem IsKLowerTriangular.mul_summand_finite_support {k : ℤ}
    {A : Matrix (MatrixDim u) (MatrixDim v) R} (hA : IsKLowerTriangular k A)
    (B : Matrix (MatrixDim v) (MatrixDim w) R) (i : MatrixDim u) (r : MatrixDim w) :
    (Function.support fun j : MatrixDim v ↦ A i j * B j r).Finite :=
  (hA.finite_row_support i).subset fun _ hj h0 ↦ hj (by simp [h0])

/-- If `A` is `k`-lower-triangular and `B` is `ℓ`-lower-triangular, then `qltMul A B` is
`(k + ℓ)`-lower-triangular. -/
theorem isKLowerTriangular_qltMul {k ℓ : ℤ}
    {A : Matrix (MatrixDim u) (MatrixDim v) R}
    {B : Matrix (MatrixDim v) (MatrixDim w) R}
    (hA : IsKLowerTriangular k A) (hB : IsKLowerTriangular ℓ B) :
    IsKLowerTriangular (k + ℓ) (qltMul A B) := by
  intro i r hir
  rw [qltMul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
  by_cases h1 : (i.val : ℤ) < (j.val : ℤ) + k
  · rw [hA i j h1, zero_mul]
  · rw [hB j r (by omega), mul_zero]

/-- The product of two quasi-lower-triangular matrices is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_qltMul
    {A : Matrix (MatrixDim u) (MatrixDim v) R}
    {B : Matrix (MatrixDim v) (MatrixDim w) R}
    (hA : IsQuasiLowerTriangular A) (hB : IsQuasiLowerTriangular B) :
    IsQuasiLowerTriangular (qltMul A B) := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨ℓ, hℓ⟩ := hB
  exact ⟨k + ℓ, isKLowerTriangular_qltMul hk hℓ⟩

/-- Multiplication of quasi-lower-triangular matrices is associative: if `A` and `B` are
quasi-lower-triangular (and `C` is any `w × x` matrix, in particular any quasi-lower-triangular
`C`), then `qltMul (qltMul A B) C = qltMul A (qltMul B C)`. -/
theorem qltMul_assoc
    {A : Matrix (MatrixDim u) (MatrixDim v) R}
    {B : Matrix (MatrixDim v) (MatrixDim w) R}
    (hA : IsQuasiLowerTriangular A) (hB : IsQuasiLowerTriangular B)
    (C : Matrix (MatrixDim w) (MatrixDim x) R) :
    qltMul (qltMul A B) C = qltMul A (qltMul B C) := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨ℓ, hℓ⟩ := hB
  ext i p
  let N₁ : ℕ := Int.toNat ((i.val : ℤ) - k) + 1
  let N₂ : ℕ := Int.toNat ((N₁ : ℤ) - ℓ) + Int.toNat ((i.val : ℤ) - (k + ℓ)) + 1
  have hLHS : qltMul (qltMul A B) C i p =
      ∑ r ∈ MatrixDim.finsetLt w N₂, qltMul A B i r * C r p := by
    refine qltMul_apply_eq_sum_finset C i p fun r hr ↦ ?_
    rw [MatrixDim.mem_finsetLt_iff]
    have hle := (isKLowerTriangular_qltMul hk hℓ).col_bound hr
    omega
  have hRHS : qltMul A (qltMul B C) i p =
      ∑ j ∈ MatrixDim.finsetLt v N₁, A i j * qltMul B C j p :=
    qltMul_apply_eq_sum_finsetLt hk (qltMul B C) i p
  rw [hLHS, hRHS]
  have hAB : ∀ r ∈ MatrixDim.finsetLt w N₂,
      qltMul A B i r = ∑ j ∈ MatrixDim.finsetLt v N₁, A i j * B j r :=
    fun r _ ↦ qltMul_apply_eq_sum_finsetLt hk B i r
  have hBC : ∀ j ∈ MatrixDim.finsetLt v N₁,
      qltMul B C j p = ∑ r ∈ MatrixDim.finsetLt w N₂, B j r * C r p := by
    intro j hj
    refine qltMul_apply_eq_sum_finset C j p fun r hr ↦ ?_
    rw [MatrixDim.mem_finsetLt_iff] at hj ⊢
    have hle := hℓ.col_bound hr
    omega
  calc
    ∑ r ∈ MatrixDim.finsetLt w N₂, qltMul A B i r * C r p
        = ∑ r ∈ MatrixDim.finsetLt w N₂,
            (∑ j ∈ MatrixDim.finsetLt v N₁, A i j * B j r) * C r p := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [hAB r hr]
    _ = ∑ r ∈ MatrixDim.finsetLt w N₂,
          ∑ j ∈ MatrixDim.finsetLt v N₁, A i j * (B j r * C r p) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    _ = ∑ j ∈ MatrixDim.finsetLt v N₁,
          ∑ r ∈ MatrixDim.finsetLt w N₂, A i j * (B j r * C r p) := Finset.sum_comm
    _ = ∑ j ∈ MatrixDim.finsetLt v N₁,
          A i j * (∑ r ∈ MatrixDim.finsetLt w N₂, B j r * C r p) := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j ∈ MatrixDim.finsetLt v N₁, A i j * qltMul B C j p := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hBC j hj]

/-- Left multiplication by `0` gives `0`. -/
@[simp]
theorem zero_qltMul (B : Matrix (MatrixDim v) (MatrixDim w) R) :
    qltMul (0 : Matrix (MatrixDim u) (MatrixDim v) R) B = 0 := by
  ext i k
  simp [qltMul_apply]

/-- Right multiplication by `0` gives `0`. -/
@[simp]
theorem qltMul_zero (A : Matrix (MatrixDim u) (MatrixDim v) R) :
    qltMul A (0 : Matrix (MatrixDim v) (MatrixDim w) R) = 0 := by
  ext i k
  simp [qltMul_apply]

/-- Left multiplication by the identity matrix `1` is the identity. -/
@[simp]
theorem one_qltMul (B : Matrix (MatrixDim u) (MatrixDim v) R) :
    qltMul (1 : Matrix (MatrixDim u) (MatrixDim u) R) B = B := by
  ext i k
  rw [qltMul_apply, finsum_eq_single _ i]
  · simp
  · intro j hji
    rw [Matrix.one_apply_ne (Ne.symm hji), zero_mul]

/-- Right multiplication by the identity matrix `1` is the identity. -/
@[simp]
theorem qltMul_one (A : Matrix (MatrixDim u) (MatrixDim v) R) :
    qltMul A (1 : Matrix (MatrixDim v) (MatrixDim v) R) = A := by
  ext i k
  rw [qltMul_apply, finsum_eq_single _ k]
  · simp
  · intro j hjk
    rw [Matrix.one_apply_ne hjk, mul_zero]

/-- Left distributivity of `qltMul` over addition when `A` is quasi-lower-triangular. -/
theorem qltMul_add {A : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsQuasiLowerTriangular A) (B C : Matrix (MatrixDim v) (MatrixDim w) R) :
    qltMul A (B + C) = qltMul A B + qltMul A C := by
  obtain ⟨k, hk⟩ := hA
  ext i r
  rw [Matrix.add_apply, qltMul_apply_eq_sum_finsetLt hk, qltMul_apply_eq_sum_finsetLt hk,
    qltMul_apply_eq_sum_finsetLt hk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.add_apply, mul_add]

/-- Right distributivity of `qltMul` over addition when `A` and `B` are quasi-lower-triangular. -/
theorem add_qltMul {A B : Matrix (MatrixDim u) (MatrixDim v) R}
    (hA : IsQuasiLowerTriangular A) (hB : IsQuasiLowerTriangular B)
    (C : Matrix (MatrixDim v) (MatrixDim w) R) :
    qltMul (A + B) C = qltMul A C + qltMul B C := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨ℓ, hℓ⟩ := hB
  let m := min k ℓ
  have hAm : IsKLowerTriangular m A := hk.mono (min_le_left k ℓ)
  have hBm : IsKLowerTriangular m B := hℓ.mono (min_le_right k ℓ)
  have hABm : IsKLowerTriangular m (A + B) := hk.add hℓ
  ext i r
  rw [Matrix.add_apply, qltMul_apply_eq_sum_finsetLt hABm, qltMul_apply_eq_sum_finsetLt hAm,
    qltMul_apply_eq_sum_finsetLt hBm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.add_apply, add_mul]

end Multiplication

/-! ### 4. The ring of square quasi-lower-triangular matrices -/

/-- The type of square quasi-lower-triangular `MatrixDim m × MatrixDim m` matrices over `R`. -/
@[expose]
def QuasiLowerTriangular (m : ℕ∞) (R : Type*) [Zero R] : Type _ :=
  {A : Matrix (MatrixDim m) (MatrixDim m) R // IsQuasiLowerTriangular A}

namespace QuasiLowerTriangular

section Basic

variable {m : ℕ∞} {R : Type*} [Ring R]

/-- Function-like entry evaluation coercion for `QuasiLowerTriangular m R`. -/
instance instFunLike : FunLike (QuasiLowerTriangular m R) (MatrixDim m) (MatrixDim m → R) where
  coe A := A.1
  coe_injective := Subtype.val_injective

/-- The underlying `Matrix (MatrixDim m) (MatrixDim m) R` of a quasi-lower-triangular matrix. -/
@[expose]
def toMatrix (A : QuasiLowerTriangular m R) : Matrix (MatrixDim m) (MatrixDim m) R := A.1

/-- Definitional unfolding lemma for `QuasiLowerTriangular.toMatrix`. -/
theorem toMatrix_def (A : QuasiLowerTriangular m R) : A.toMatrix = A.1 := rfl

@[simp, grind =]
theorem toMatrix_apply (A : QuasiLowerTriangular m R) (i j : MatrixDim m) :
    A.toMatrix i j = A i j := rfl

/-- The underlying matrix of `A : QuasiLowerTriangular m R` is quasi-lower-triangular. -/
theorem toMatrix_isQuasiLowerTriangular (A : QuasiLowerTriangular m R) :
    IsQuasiLowerTriangular A.toMatrix := A.2

/-- The underlying-matrix map `QuasiLowerTriangular.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (m := m) (R := R)) :=
  Subtype.val_injective

/-- Construct a `QuasiLowerTriangular m R` from a matrix and its quasi-lower-triangularity proof.
-/
@[expose]
def ofMatrix (A : Matrix (MatrixDim m) (MatrixDim m) R) (hA : IsQuasiLowerTriangular A) :
    QuasiLowerTriangular m R := ⟨A, hA⟩

@[simp, grind =]
theorem ofMatrix_apply (A : Matrix (MatrixDim m) (MatrixDim m) R) (hA : IsQuasiLowerTriangular A)
    (i j : MatrixDim m) : ofMatrix A hA i j = A i j := rfl

@[simp, grind =]
theorem toMatrix_ofMatrix (A : Matrix (MatrixDim m) (MatrixDim m) R)
    (hA : IsQuasiLowerTriangular A) : (ofMatrix A hA).toMatrix = A := rfl

/-- Entrywise extensionality for `QuasiLowerTriangular m R`. -/
@[ext]
theorem ext {A B : QuasiLowerTriangular m R} (h : ∀ i j, A i j = B i j) : A = B :=
  Subtype.ext (Matrix.ext h)

/-- Zero element of `QuasiLowerTriangular m R`. -/
instance instZero : Zero (QuasiLowerTriangular m R) := ⟨⟨0, isQuasiLowerTriangular_zero⟩⟩

@[simp, grind =]
theorem toMatrix_zero : (0 : QuasiLowerTriangular m R).toMatrix = 0 := rfl

@[simp]
theorem zero_apply (i j : MatrixDim m) : (0 : QuasiLowerTriangular m R) i j = 0 := rfl

/-- Identity matrix in `QuasiLowerTriangular m R`. -/
instance instOne : One (QuasiLowerTriangular m R) := ⟨⟨1, isQuasiLowerTriangular_one⟩⟩

@[simp, grind =]
theorem toMatrix_one : (1 : QuasiLowerTriangular m R).toMatrix = 1 := rfl

@[simp]
theorem one_apply (i j : MatrixDim m) :
    (1 : QuasiLowerTriangular m R) i j = (1 : Matrix (MatrixDim m) (MatrixDim m) R) i j := rfl

/-- Entrywise addition on `QuasiLowerTriangular m R`. -/
instance instAdd : Add (QuasiLowerTriangular m R) :=
  ⟨fun A B ↦ ⟨A.1 + B.1, A.2.add B.2⟩⟩

@[simp, grind =]
theorem toMatrix_add (A B : QuasiLowerTriangular m R) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl

@[simp, grind =]
theorem add_apply (A B : QuasiLowerTriangular m R) (i j : MatrixDim m) :
    (A + B) i j = A i j + B i j := rfl

/-- Entrywise negation on `QuasiLowerTriangular m R`. -/
instance instNeg : Neg (QuasiLowerTriangular m R) := ⟨fun A ↦ ⟨-A.1, A.2.neg⟩⟩

@[simp, grind =]
theorem toMatrix_neg (A : QuasiLowerTriangular m R) : (-A).toMatrix = -A.toMatrix := rfl

@[simp, grind =]
theorem neg_apply (A : QuasiLowerTriangular m R) (i j : MatrixDim m) : (-A) i j = -A i j := rfl

/-- Entrywise subtraction on `QuasiLowerTriangular m R`. -/
instance instSub : Sub (QuasiLowerTriangular m R) :=
  ⟨fun A B ↦ ⟨A.1 - B.1, A.2.sub B.2⟩⟩

@[simp, grind =]
theorem toMatrix_sub (A B : QuasiLowerTriangular m R) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl

@[simp, grind =]
theorem sub_apply (A B : QuasiLowerTriangular m R) (i j : MatrixDim m) :
    (A - B) i j = A i j - B i j := rfl

/-- Natural scalar multiplication on `QuasiLowerTriangular m R`. -/
instance instSMulNat : SMul ℕ (QuasiLowerTriangular m R) :=
  ⟨fun n A ↦ ⟨n • A.1, let ⟨k, hk⟩ := A.2; ⟨k, hk.nsmul n⟩⟩⟩

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (A : QuasiLowerTriangular m R) (i j : MatrixDim m) :
    (n • A) i j = n • A i j := rfl

/-- Integer scalar multiplication on `QuasiLowerTriangular m R`. -/
instance instSMulInt : SMul ℤ (QuasiLowerTriangular m R) :=
  ⟨fun n A ↦ ⟨n • A.1, let ⟨k, hk⟩ := A.2; ⟨k, hk.zsmul n⟩⟩⟩

@[simp, grind =]
theorem zsmul_apply (n : ℤ) (A : QuasiLowerTriangular m R) (i j : MatrixDim m) :
    (n • A) i j = n • A i j := rfl

/-- Matrix multiplication on `QuasiLowerTriangular m R` via `qltMul`. -/
noncomputable instance instMul : Mul (QuasiLowerTriangular m R) :=
  ⟨fun A B ↦ ⟨qltMul A.1 B.1, isQuasiLowerTriangular_qltMul A.2 B.2⟩⟩

@[simp, grind =]
theorem toMatrix_mul (A B : QuasiLowerTriangular m R) :
    (A * B).toMatrix = qltMul A.toMatrix B.toMatrix := rfl

@[simp, grind =]
theorem mul_apply (A B : QuasiLowerTriangular m R) (i j : MatrixDim m) :
    (A * B) i j = ∑ᶠ k : MatrixDim m, A i k * B k j := rfl

/-- Additive commutative group structure on `QuasiLowerTriangular m R`. -/
instance instAddCommGroup : AddCommGroup (QuasiLowerTriangular m R) :=
  toMatrix_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Associative unital ring structure on `QuasiLowerTriangular m R`. -/
noncomputable instance instRing : Ring (QuasiLowerTriangular m R) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  zero_mul A := toMatrix_injective (zero_qltMul A.toMatrix)
  mul_zero A := toMatrix_injective (qltMul_zero A.toMatrix)
  mul_assoc A B C := toMatrix_injective (qltMul_assoc A.2 B.2 C.toMatrix)
  one_mul A := toMatrix_injective (one_qltMul A.toMatrix)
  mul_one A := toMatrix_injective (qltMul_one A.toMatrix)
  left_distrib A B C := toMatrix_injective (qltMul_add A.2 B.toMatrix C.toMatrix)
  right_distrib A B C := toMatrix_injective (add_qltMul A.2 B.2 C.toMatrix)

/-- Powers of a square quasi-lower-triangular matrix `A : QuasiLowerTriangular m R` satisfy
`(A ^ (n + 1)).toMatrix = qltMul A.toMatrix (A ^ n).toMatrix`. -/
theorem toMatrix_pow_succ' (A : QuasiLowerTriangular m R) (n : ℕ) :
    (A ^ (n + 1)).toMatrix = qltMul A.toMatrix (A ^ n).toMatrix := by
  rw [pow_succ', toMatrix_mul]

/-- When `m = (n : ℕ)` is finite, `QuasiLowerTriangular (n : ℕ∞) R` is canonically ring-isomorphic
to `Matrix (Fin n) (Fin n) R` via `Matrix.reindex`. -/
@[expose]
noncomputable def ringEquivMatrixFin (n : ℕ) :
    QuasiLowerTriangular (n : ℕ∞) R ≃+* Matrix (Fin n) (Fin n) R where
  toFun A := Matrix.reindex (MatrixDim.equivFin n) (MatrixDim.equivFin n) A.toMatrix
  invFun A := ofMatrix
    (Matrix.reindex (MatrixDim.equivFin n).symm (MatrixDim.equivFin n).symm A)
    (isQuasiLowerTriangular_of_finite_cols n _)
  left_inv A := by
    ext i j
    simp
  right_inv A := by
    ext i j
    simp
  map_mul' A B := by
    rw [toMatrix_mul, qltMul_eq_mul_fin]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (MatrixDim.equivFin n) _ _ fun k ↦ ?_
    simp
  map_add' _ _ := by
    ext i j
    rfl

@[simp, grind =]
theorem ringEquivMatrixFin_apply (n : ℕ) (A : QuasiLowerTriangular (n : ℕ∞) R) (i j : Fin n) :
    ringEquivMatrixFin n A i j =
      A ((MatrixDim.equivFin n).symm i) ((MatrixDim.equivFin n).symm j) := by
  rfl

@[simp, grind =]
theorem ringEquivMatrixFin_symm_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i j : MatrixDim (n : ℕ∞)) :
    (ringEquivMatrixFin n).symm A i j = A (MatrixDim.equivFin n i) (MatrixDim.equivFin n j) := by
  rfl

end Basic

end QuasiLowerTriangular

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness: the infinite superdiagonal shift matrix over `ℤ` is
`(-1)`-lower-triangular (hence quasi-lower-triangular) but not `0`-lower-triangular. -/
theorem exists_isQuasiLowerTriangular_not_lower_nat_int :
    ∃ A : Matrix (MatrixDim ⊤) (MatrixDim ⊤) ℤ,
      IsKLowerTriangular (-1) A ∧ IsQuasiLowerTriangular A ∧ ¬ IsKLowerTriangular 0 A := by
  let S : Matrix (MatrixDim ⊤) (MatrixDim ⊤) ℤ :=
    Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0
  have hS : IsKLowerTriangular (-1) S := by
    intro i j hij
    simp only [S, Matrix.of_apply, ite_eq_right_iff]
    omega
  refine ⟨S, hS, ⟨-1, hS⟩, ?_⟩
  intro h0
  have h := h0 (MatrixDim.ofNat 0) (MatrixDim.ofNat 1) (by simp)
  simp [S] at h

/-- Non-tautology witness: the all-ones `∞ × ∞` matrix over `ℤ` is not quasi-lower-triangular. -/
theorem exists_not_isQuasiLowerTriangular_nat_int :
    ∃ A : Matrix (MatrixDim ⊤) (MatrixDim ⊤) ℤ, ¬ IsQuasiLowerTriangular A := by
  refine ⟨Matrix.of fun _ _ ↦ (1 : ℤ), fun ⟨k, hk⟩ ↦ ?_⟩
  let j : ℕ := Int.toNat (-k) + 1
  have h := hk (MatrixDim.ofNat 0) (MatrixDim.ofNat j) (by simp [j]; omega)
  simp at h

/-- Non-vacuity witness: `QuasiLowerTriangular ⊤ ℤ` is a nontrivial noncommutative ring. -/
theorem exists_nontrivial_quasiLowerTriangular_top_int :
    ∃ A B : QuasiLowerTriangular ⊤ ℤ, A * B ≠ B * A := by
  let S : QuasiLowerTriangular ⊤ ℤ :=
    QuasiLowerTriangular.ofMatrix (Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0)
      ⟨-1, fun i j hij ↦ by
        simp only [Matrix.of_apply, ite_eq_right_iff]
        omega⟩
  let D : QuasiLowerTriangular ⊤ ℤ :=
    QuasiLowerTriangular.ofMatrix (Matrix.of fun i j ↦ if i.val = j.val then (i.val : ℤ) else 0)
      ⟨0, fun i j hij ↦ by
        simp only [Matrix.of_apply, ite_eq_right_iff]
        omega⟩
  refine ⟨S, D, fun h ↦ ?_⟩
  have h01 := congrArg (fun M : QuasiLowerTriangular ⊤ ℤ ↦
    M (MatrixDim.ofNat 0) (MatrixDim.ofNat 1)) h
  have hSD : (S * D) (MatrixDim.ofNat 0) (MatrixDim.ofNat 1) = 1 := by
    rw [QuasiLowerTriangular.mul_apply, finsum_eq_single _ (MatrixDim.ofNat 1)]
    · have hS01 : S (MatrixDim.ofNat 0) (MatrixDim.ofNat 1) = 1 := rfl
      have hD11 : D (MatrixDim.ofNat 1) (MatrixDim.ofNat 1) = 1 := rfl
      rw [hS01, hD11, one_mul]
    · intro k hk
      have hk1 : k.val ≠ 1 := fun hval ↦ hk (Subtype.ext hval)
      have hS0k : S (MatrixDim.ofNat 0) k = 0 := by
        change (if k.val = 0 + 1 then (1 : ℤ) else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hk1
      rw [hS0k, zero_mul]
  have hDS : (D * S) (MatrixDim.ofNat 0) (MatrixDim.ofNat 1) = 0 := by
    rw [QuasiLowerTriangular.mul_apply, finsum_eq_zero_of_forall_eq_zero]
    intro k
    have hD0k : D (MatrixDim.ofNat 0) k = 0 := by
      change (if 0 = k.val then ((0 : ℕ) : ℤ) else 0) = 0
      by_cases hk : 0 = k.val <;> simp [hk]
    rw [hD0k, zero_mul]
  rw [hSD, hDS] at h01
  exact one_ne_zero h01

end Witnesses

end Papers.arxiv_1908_09179
