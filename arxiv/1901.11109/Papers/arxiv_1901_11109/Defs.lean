module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard

import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.Order.Hom.PowersetCard

/-!
# Double Sylvester Matrix and Bordered Submatrices

This module formalizes the basic combinatorial and matrix constructions from Sections 1–2 of
Darij Grinberg, *A double Sylvester determinant*, `arXiv:1901.11109v3`
(DOI `10.26493/1855-3974.2248.d3f`, `CC0 1.0`: `https://creativecommons.org/publicdomain/zero/1.0/`,
`bisyl.tex`):

1. **Appending the last index (`appendLast`)**: For `K : Set.powersetCard (Fin n) k`,
   `appendLast K : Set.powersetCard (Fin (n + 1)) (k + 1)` adjoins `Fin.last n` to `K` embedded via
   `Fin.castSuccEmb`, modeling $K+ = K \cup \{n+1\} \subseteq [n+1]$. We provide membership lemmas,
   the increasing enumeration formulas (`orderEmbOfFin_appendLast_castSucc`,
   `orderEmbOfFin_appendLast_last`), the bundled bijection `appendLastEquiv`, and the sum
   reindexing identity `sum_filter_last_mem`.
2. **Ordered submatrices (`submatrixCard`)**: Given linearly ordered index types `ι` and `κ` and
   fixed-cardinality subsets `I : Set.powersetCard ι p` and `J : Set.powersetCard κ q`,
   `submatrixCard A I J` extracts the `p × q` submatrix indexed in increasing order, modeling
   $\mathrm{sub}_I^J A$. We provide transposition, entrywise mapping, diagonal scaling, last-row
   vanishing expansion (`det_submatrixCard_appendLast_eq_mul_of_last_row_eq_zero`), and
   column-elimination invariance (`det_submatrixCard_appendLast_updateCol_sub`,
   `det_submatrixCard_appendLast_clearLastRow`).
3. **The double Sylvester matrix (`doubleSylvester`)**: For square `(n + 1) × (n + 1)` matrices `A`
   and `B` over a commutative ring `R`, `doubleSylvester k A B` is the matrix indexed by
   `Set.powersetCard (Fin n) k` with `(I, J)` entry
   `det (submatrixCard A (appendLast I) (appendLast J))` times
   `det (submatrixCard B (appendLast I) (appendLast J))`, modeling $W_{A, B}$, together with
   symmetry, transposition, ring-map functoriality, and the `k = 0` vanishing lemma when
   `B (Fin.last n) (Fin.last n) = 0`.

## Main declarations

* `Papers.arxiv_1901_11109.appendLast`, `Papers.arxiv_1901_11109.appendLast_def`,
  `Papers.arxiv_1901_11109.val_appendLast`, `Papers.arxiv_1901_11109.last_mem_appendLast`,
  `Papers.arxiv_1901_11109.castSucc_mem_appendLast_iff`,
  `Papers.arxiv_1901_11109.appendLast_injective`, `Papers.arxiv_1901_11109.appendLast_inj`,
  `Papers.arxiv_1901_11109.orderEmbOfFin_appendLast_castSucc`,
  `Papers.arxiv_1901_11109.orderEmbOfFin_appendLast_last`,
  `Papers.arxiv_1901_11109.prod_appendLast`, `Papers.arxiv_1901_11109.sum_appendLast`,
  `Papers.arxiv_1901_11109.appendLastEquiv`, `Papers.arxiv_1901_11109.appendLastEquiv_apply`,
  `Papers.arxiv_1901_11109.appendLastEquiv_symm_apply`,
  `Papers.arxiv_1901_11109.mem_appendLastEquiv_symm_iff`,
  `Papers.arxiv_1901_11109.sum_filter_last_mem`.
* `Papers.arxiv_1901_11109.submatrixCard`, `Papers.arxiv_1901_11109.submatrixCard_def`,
  `Papers.arxiv_1901_11109.submatrixCard_apply`,
  `Papers.arxiv_1901_11109.submatrixCard_transpose`,
  `Papers.arxiv_1901_11109.map_submatrixCard`, `Papers.arxiv_1901_11109.mapMatrix_submatrixCard`,
  `Papers.arxiv_1901_11109.det_submatrixCard_transpose`,
  `Papers.arxiv_1901_11109.submatrixCard_appendLast_castSucc_castSucc`,
  `Papers.arxiv_1901_11109.submatrixCard_appendLast_castSucc_last`,
  `Papers.arxiv_1901_11109.submatrixCard_appendLast_last_castSucc`,
  `Papers.arxiv_1901_11109.submatrixCard_appendLast_last_last`,
  `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_eq_mul_of_last_row_eq_zero`,
  `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_eq_zero_of_notMem`,
  `Papers.arxiv_1901_11109.det_submatrixCard_mul_diagonal`,
  `Papers.arxiv_1901_11109.det_submatrixCard_mul_diagonal_right`,
  `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_diagonal_mul`,
  `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_diagonal_mul_of_last_eq_one`,
  `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_clearLastRow`,
  `Papers.arxiv_1901_11109.det_submatrixCard_appendLast_updateCol_sub`.
* `Papers.arxiv_1901_11109.doubleSylvester`, `Papers.arxiv_1901_11109.doubleSylvester_def`,
  `Papers.arxiv_1901_11109.doubleSylvester_apply`, `Papers.arxiv_1901_11109.doubleSylvester_comm`,
  `Papers.arxiv_1901_11109.doubleSylvester_transpose`,
  `Papers.arxiv_1901_11109.map_doubleSylvester`,
  `Papers.arxiv_1901_11109.mapMatrix_doubleSylvester`,
  `Papers.arxiv_1901_11109.det_doubleSylvester_comm`,
  `Papers.arxiv_1901_11109.det_doubleSylvester_zero_eq_zero`.

## Source correspondence

All references are to `bisyl.tex` (`arXiv:1901.11109v3`):

* Section 1 (lines 169–171) and Section 2 (lines 238–240): `appendLast`, `appendLastEquiv`.
* Section 1 (lines 171–175) and Section 2 (lines 255–267): `submatrixCard`.
* Section 1 (lines 195–203) and Section 2 (lines 276–281): `doubleSylvester`.
-/

@[expose] public section

namespace Papers.arxiv_1901_11109

section AppendLast

/-- Adjoin `Fin.last n` to a `k`-subset `K` of `Fin n`, embedded into `Fin (n + 1)` via
`Fin.castSuccEmb`. Models $K+ = K \cup \{n + 1\}$. -/
def appendLast {n k : ℕ} (K : Set.powersetCard (Fin n) k) :
    Set.powersetCard (Fin (n + 1)) (k + 1) :=
  ⟨insert (Fin.last n) (K.1.map Fin.castSuccEmb), by
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem, Finset.card_map, K.2]
    simp [Fin.castSucc_ne_last]⟩

/-- Definitional equation for `appendLast`. -/
theorem appendLast_def {n k : ℕ} (K : Set.powersetCard (Fin n) k) :
    (appendLast K : Finset (Fin (n + 1))) = insert (Fin.last n) (K.1.map Fin.castSuccEmb) :=
  rfl

/-- The underlying `Finset` of `appendLast K` inserts `Fin.last n` into `K` mapped by
`Fin.castSuccEmb`. -/
@[simp, grind =]
theorem val_appendLast {n k : ℕ} (K : Set.powersetCard (Fin n) k) :
    (appendLast K).1 = insert (Fin.last n) (K.1.map Fin.castSuccEmb) :=
  rfl

/-- `Fin.last n` belongs to `appendLast K`. -/
@[simp]
theorem last_mem_appendLast {n k : ℕ} (K : Set.powersetCard (Fin n) k) :
    Fin.last n ∈ appendLast K := by
  change Fin.last n ∈ (appendLast K).1
  simp

/-- A `castSucc` index belongs to `appendLast K` if and only if its preimage belongs to `K`. -/
@[simp, grind =]
theorem castSucc_mem_appendLast_iff {n k : ℕ} (K : Set.powersetCard (Fin n) k) (i : Fin n) :
    i.castSucc ∈ appendLast K ↔ i ∈ K := by
  change i.castSucc ∈ (appendLast K).1 ↔ i ∈ K.1
  simp

/-- `appendLast` is injective. -/
theorem appendLast_injective {n k : ℕ} : Function.Injective (appendLast (n := n) (k := k)) := by
  intro K L hKL
  apply SetLike.ext
  intro i
  rw [← castSucc_mem_appendLast_iff K i, ← castSucc_mem_appendLast_iff L i, hKL]

/-- Two subsets are equal after `appendLast` if and only if they were already equal. -/
@[simp]
theorem appendLast_inj {n k : ℕ} {K L : Set.powersetCard (Fin n) k} :
    appendLast K = appendLast L ↔ K = L :=
  appendLast_injective.eq_iff

private theorem orderEmbOfFin_appendLast_eq_snoc {n k : ℕ} (K : Set.powersetCard (Fin n) k) :
    Fin.snoc (α := fun _ ↦ Fin (n + 1)) (Fin.castSucc ∘ (K.1.orderEmbOfFin K.2)) (Fin.last n) =
      (appendLast K).1.orderEmbOfFin (appendLast K).2 := by
  refine Finset.orderEmbOfFin_unique (appendLast K).2 (fun x ↦ ?_) (fun a b hab ↦ ?_)
  · induction x using Fin.lastCases with
    | cast i =>
      rw [Fin.snoc_castSucc, Function.comp_apply]
      exact (castSucc_mem_appendLast_iff K _).2 (Finset.orderEmbOfFin_mem K.1 K.2 i)
    | last =>
      rw [Fin.snoc_last]
      exact last_mem_appendLast K
  · induction b using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast i =>
        rw [Fin.snoc_castSucc, Function.comp_apply]
        exact Fin.castSucc_lt_last _
    | cast j =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply,
          Fin.castSucc_lt_castSucc_iff]
        exact (K.1.orderEmbOfFin K.2).strictMono (Fin.castSucc_lt_castSucc_iff.1 hab)

/-- The increasing enumeration of `appendLast K` agrees with `Fin.castSucc` applied to the
increasing enumeration of `K` on the first `k` positions. -/
@[simp↓]
theorem orderEmbOfFin_appendLast_castSucc {n k : ℕ} (K : Set.powersetCard (Fin n) k) (i : Fin k) :
    (appendLast K).1.orderEmbOfFin (appendLast K).2 i.castSucc =
      (K.1.orderEmbOfFin K.2 i).castSucc := by
  rw [← orderEmbOfFin_appendLast_eq_snoc K, Fin.snoc_castSucc, Function.comp_apply]

/-- The increasing enumeration of `appendLast K` sends the final position `Fin.last k` to
`Fin.last n`. -/
@[simp↓]
theorem orderEmbOfFin_appendLast_last {n k : ℕ} (K : Set.powersetCard (Fin n) k) :
    (appendLast K).1.orderEmbOfFin (appendLast K).2 (Fin.last k) = Fin.last n := by
  rw [← orderEmbOfFin_appendLast_eq_snoc K, Fin.snoc_last]

/-- Product (or sum) over `appendLast K` splits off the value at `Fin.last n` and the product
(or sum) over `K` embedded via `Fin.castSucc`. -/
@[to_additive /-- Sum over `appendLast K` splits off the value at `Fin.last n` and the sum over
`K` embedded via `Fin.castSucc`. -/]
theorem prod_appendLast {n k : ℕ} (K : Set.powersetCard (Fin n) k) {M : Type*} [CommMonoid M]
    (u : Fin (n + 1) → M) :
    ∏ i ∈ (appendLast K).1, u i = u (Fin.last n) * ∏ i ∈ K.1, u i.castSucc := by
  rw [val_appendLast, Finset.prod_insert (by simp [Fin.castSucc_ne_last]), Finset.prod_map]
  rfl

/-- Bundled equivalence between `Set.powersetCard (Fin n) k` and the `(k + 1)`-subsets of
`Fin (n + 1)` containing `Fin.last n`. -/
def appendLastEquiv {n k : ℕ} :
    Set.powersetCard (Fin n) k ≃
      { R : Set.powersetCard (Fin (n + 1)) (k + 1) // Fin.last n ∈ R } where
  toFun K := ⟨appendLast K, last_mem_appendLast K⟩
  invFun R := ⟨Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ R.1.1, by
    have hmap : (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ R.1.1).map Fin.castSuccEmb =
        R.1.1.erase (Fin.last n) := by
      ext x
      induction x using Fin.lastCases with
      | last => simp [Fin.castSucc_ne_last]
      | cast j => simp [Fin.castSucc_ne_last]
    have hcard :
        ((Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ R.1.1).map Fin.castSuccEmb).card =
          (R.1.1.erase (Fin.last n)).card :=
      congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_erase_of_mem R.2, R.1.2] at hcard
    rw [Set.powersetCard.mem_iff]
    omega⟩
  left_inv K := by
    apply SetLike.ext
    intro i
    change i ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ (appendLast K).1) ↔ i ∈ K.1
    simp
  right_inv R := by
    apply Subtype.ext
    apply SetLike.ext
    intro x
    induction x using Fin.lastCases with
    | last => simpa using R.2
    | cast i =>
      change i.castSucc ∈
          appendLast (⟨Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ R.1.1, _⟩ :
            Set.powersetCard (Fin n) k) ↔
        i.castSucc ∈ R.1
      rw [castSucc_mem_appendLast_iff]
      change i ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ R.1.1) ↔ i.castSucc ∈ R.1.1
      simp

/-- Evaluating `appendLastEquiv` recovers `appendLast`. -/
@[simp]
theorem appendLastEquiv_apply {n k : ℕ} (K : Set.powersetCard (Fin n) k) :
    (appendLastEquiv K : Set.powersetCard (Fin (n + 1)) (k + 1)) = appendLast K :=
  rfl

/-- Evaluating `appendLastEquiv.symm` filters the `Fin n` elements whose `castSucc` lies in `R`. -/
@[simp]
theorem appendLastEquiv_symm_apply {n k : ℕ}
    (R : { R : Set.powersetCard (Fin (n + 1)) (k + 1) // Fin.last n ∈ R }) :
    (appendLastEquiv.symm R : Finset (Fin n)) =
      Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ R.1.1) :=
  rfl

/-- Membership in `appendLastEquiv.symm R` is equivalent to `castSucc` membership in `R`. -/
@[simp]
theorem mem_appendLastEquiv_symm_iff {n k : ℕ}
    (R : { R : Set.powersetCard (Fin (n + 1)) (k + 1) // Fin.last n ∈ R }) (i : Fin n) :
    i ∈ appendLastEquiv.symm R ↔ i.castSucc ∈ R.1 := by
  change i ∈ (appendLastEquiv.symm R : Finset (Fin n)) ↔ i.castSucc ∈ R.1.1
  simp

/-- Reindexing a sum over `(k + 1)`-subsets of `Fin (n + 1)` containing `Fin.last n` to a sum
over `k`-subsets of `Fin n` via `appendLast`. -/
theorem sum_filter_last_mem {n k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Set.powersetCard (Fin (n + 1)) (k + 1) → M)
    [DecidablePred (fun R : Set.powersetCard (Fin (n + 1)) (k + 1) ↦ Fin.last n ∈ R)] :
    ∑ R ∈ Finset.univ.filter (fun R : Set.powersetCard (Fin (n + 1)) (k + 1) ↦ Fin.last n ∈ R),
        f R =
      ∑ J : Set.powersetCard (Fin n) k, f (appendLast J) := by
  refine (Finset.sum_bij (fun J _ ↦ appendLast J) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro J _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, last_mem_appendLast J⟩
  · intro J₁ _ J₂ _ h
    exact appendLast_injective h
  · intro R hR
    have hmem : Fin.last n ∈ R := (Finset.mem_filter.1 hR).2
    refine ⟨appendLastEquiv.symm ⟨R, hmem⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val (appendLastEquiv.apply_symm_apply ⟨R, hmem⟩)

end AppendLast

section SubmatrixCard

open Matrix

/-- The `p × q` submatrix of `A : Matrix ι κ R` on fixed-cardinality subsets `I` and `J`, with
rows and columns ordered increasingly. Models $\mathrm{sub}_I^J A$. -/
def submatrixCard {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ]
    (A : Matrix ι κ R) {p q : ℕ} (I : Set.powersetCard ι p) (J : Set.powersetCard κ q) :
    Matrix (Fin p) (Fin q) R :=
  A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)

/-- Definitional equation for `submatrixCard`. -/
theorem submatrixCard_def {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ]
    (A : Matrix ι κ R) {p q : ℕ} (I : Set.powersetCard ι p) (J : Set.powersetCard κ q) :
    submatrixCard A I J = A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) :=
  rfl

/-- Entry evaluation of `submatrixCard`. -/
@[simp, grind =]
theorem submatrixCard_apply {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ]
    (A : Matrix ι κ R) {p q : ℕ} (I : Set.powersetCard ι p) (J : Set.powersetCard κ q)
    (i : Fin p) (j : Fin q) :
    submatrixCard A I J i j = A (I.1.orderEmbOfFin I.2 i) (J.1.orderEmbOfFin J.2 j) :=
  rfl

/-- `submatrixCard` of the transpose is the transpose of `submatrixCard` with swapped subsets. -/
@[simp, grind =]
theorem submatrixCard_transpose {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ]
    (A : Matrix ι κ R) {p q : ℕ} (I : Set.powersetCard ι p) (J : Set.powersetCard κ q) :
    submatrixCard Aᵀ J I = (submatrixCard A I J)ᵀ :=
  rfl

/-- Entrywise `Matrix.map` commutes with `submatrixCard`. -/
@[simp, grind =]
theorem map_submatrixCard {ι κ R S : Type*} [LinearOrder ι] [LinearOrder κ]
    (f : R → S) (A : Matrix ι κ R) {p q : ℕ} (I : Set.powersetCard ι p)
    (J : Set.powersetCard κ q) :
    (submatrixCard A I J).map f = submatrixCard (A.map f) I J :=
  rfl

/-- Ring-homomorphism `RingHom.mapMatrix` commutes with `submatrixCard`. -/
theorem mapMatrix_submatrixCard {ι R S : Type*} [Fintype ι] [LinearOrder ι]
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) (A : Matrix ι ι R)
    {k : ℕ} (I J : Set.powersetCard ι k) :
    f.mapMatrix (submatrixCard A I J) = submatrixCard (f.mapMatrix A) I J :=
  rfl

/-- The determinant of a square `submatrixCard` is unchanged by transposition with swapped row
and column subsets. -/
theorem det_submatrixCard_transpose {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ] [CommRing R]
    (A : Matrix ι κ R) {k : ℕ} (I : Set.powersetCard ι k) (J : Set.powersetCard κ k) :
    (submatrixCard Aᵀ J I).det = (submatrixCard A I J).det := by
  rw [submatrixCard_transpose, det_transpose]

/-- Entry of `submatrixCard A (appendLast I) (appendLast J)` at `(i.castSucc, j.castSucc)`. -/
theorem submatrixCard_appendLast_castSucc_castSucc {n k : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k)
    (i j : Fin k) :
    submatrixCard A (appendLast I) (appendLast J) i.castSucc j.castSucc =
      A (I.1.orderEmbOfFin I.2 i).castSucc (J.1.orderEmbOfFin J.2 j).castSucc := by
  simp

/-- Entry of `submatrixCard A (appendLast I) (appendLast J)` at `(i.castSucc, Fin.last k)`. -/
theorem submatrixCard_appendLast_castSucc_last {n k : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k) (i : Fin k) :
    submatrixCard A (appendLast I) (appendLast J) i.castSucc (Fin.last k) =
      A (I.1.orderEmbOfFin I.2 i).castSucc (Fin.last n) := by
  simp

/-- Entry of `submatrixCard A (appendLast I) (appendLast J)` at `(Fin.last k, j.castSucc)`. -/
theorem submatrixCard_appendLast_last_castSucc {n k : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k) (j : Fin k) :
    submatrixCard A (appendLast I) (appendLast J) (Fin.last k) j.castSucc =
      A (Fin.last n) (J.1.orderEmbOfFin J.2 j).castSucc := by
  simp

/-- Entry of `submatrixCard A (appendLast I) (appendLast J)` at `(Fin.last k, Fin.last k)`. -/
theorem submatrixCard_appendLast_last_last {n k : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k) :
    submatrixCard A (appendLast I) (appendLast J) (Fin.last k) (Fin.last k) =
      A (Fin.last n) (Fin.last n) := by
  simp

/-- If the last row of `A` vanishes off the diagonal, then the determinant of
`submatrixCard A (appendLast I) (appendLast J)` factors as `A (Fin.last n) (Fin.last n)` times the
`submatrixCard` minor of the top-left `n × n` block on `I` and `J`. -/
theorem det_submatrixCard_appendLast_eq_mul_of_last_row_eq_zero {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k)
    (h : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0) :
    (submatrixCard A (appendLast I) (appendLast J)).det =
      A (Fin.last n) (Fin.last n) *
        (submatrixCard (A.submatrix Fin.castSucc Fin.castSucc) I J).det := by
  rw [det_eq_mul_det_submatrix_castSucc_of_row (submatrixCard A (appendLast I) (appendLast J))]
  · rw [submatrixCard_appendLast_last_last]
    congr 2
    ext i j
    simp
  · intro q hq
    obtain ⟨q', rfl⟩ := Fin.eq_castSucc_of_ne_last hq
    rw [submatrixCard_appendLast_last_castSucc]
    exact h _

/-- If the off-diagonal entries of the last row of `A` vanish and `Fin.last n ∉ S`, then the
`(appendLast I, S)` minor `det (submatrixCard A (appendLast I) S)` vanishes. -/
theorem det_submatrixCard_appendLast_eq_zero_of_notMem {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I : Set.powersetCard (Fin n) k)
    (S : Set.powersetCard (Fin (n + 1)) (k + 1)) (hS : Fin.last n ∉ S)
    (h : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0) :
    (submatrixCard A (appendLast I) S).det = 0 := by
  refine det_eq_zero_of_row_eq_zero (Fin.last k) fun q ↦ ?_
  rw [submatrixCard_apply, orderEmbOfFin_appendLast_last]
  have hne : S.1.orderEmbOfFin S.2 q ≠ Fin.last n := fun heq ↦
    hS (heq ▸ Finset.orderEmbOfFin_mem S.1 S.2 q)
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hne
  rw [← hj]
  exact h j

/-- Left multiplication by a diagonal matrix scales the determinant of `submatrixCard B I J` by the
product of the diagonal entries indexed by `I`. -/
theorem det_submatrixCard_mul_diagonal {ι κ R : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ]
    [CommRing R] (u : ι → R) (B : Matrix ι κ R) {k : ℕ}
    (I : Set.powersetCard ι k) (J : Set.powersetCard κ k) :
    (submatrixCard (diagonal u * B) I J).det = (∏ i ∈ I.1, u i) * (submatrixCard B I J).det := by
  have hmat : submatrixCard (diagonal u * B) I J =
      of fun a b ↦ u (I.1.orderEmbOfFin I.2 a) * submatrixCard B I J a b := by
    ext a b
    simp [diagonal_mul]
  rw [hmat, det_mul_column]
  congr 1
  simpa [Set.powersetCard.ofFinEmbEquiv_symm_apply] using
    Set.powersetCard.prod_comp_ofFinEmbEquiv_symm I u

/-- Right multiplication by a diagonal matrix scales the determinant of `submatrixCard B I J` by
the product of the diagonal entries indexed by `J`. -/
theorem det_submatrixCard_mul_diagonal_right {ι κ R : Type*} [LinearOrder ι] [Fintype κ]
    [LinearOrder κ] [CommRing R] (B : Matrix ι κ R) (u : κ → R) {k : ℕ}
    (I : Set.powersetCard ι k) (J : Set.powersetCard κ k) :
    (submatrixCard (B * diagonal u) I J).det = (∏ j ∈ J.1, u j) * (submatrixCard B I J).det := by
  rw [← det_submatrixCard_transpose, transpose_mul, diagonal_transpose,
    det_submatrixCard_mul_diagonal, det_submatrixCard_transpose]

/-- Bordered `appendLast` minor of `diagonal u * B`, factoring out `u (Fin.last n)` and the
product over `I`. -/
theorem det_submatrixCard_appendLast_diagonal_mul {n k : ℕ} {R : Type*} [CommRing R]
    (u : Fin (n + 1) → R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (I J : Set.powersetCard (Fin n) k) :
    (submatrixCard (diagonal u * B) (appendLast I) (appendLast J)).det =
      u (Fin.last n) * (∏ i ∈ I.1, u i.castSucc) *
        (submatrixCard B (appendLast I) (appendLast J)).det := by
  rw [det_submatrixCard_mul_diagonal, prod_appendLast]

/-- Bordered `appendLast` minor of `diagonal u * B` when `u (Fin.last n) = 1`. -/
theorem det_submatrixCard_appendLast_diagonal_mul_of_last_eq_one {n k : ℕ} {R : Type*} [CommRing R]
    (u : Fin (n + 1) → R) (hu : u (Fin.last n) = 1) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (I J : Set.powersetCard (Fin n) k) :
    (submatrixCard (diagonal u * B) (appendLast I) (appendLast J)).det =
      (∏ i ∈ I.1, u i.castSucc) *
        (submatrixCard B (appendLast I) (appendLast J)).det := by
  rw [det_submatrixCard_appendLast_diagonal_mul, hu, one_mul]

/-- Subtracting multiples of the last column from the earlier columns preserves every
`appendLast`-bordered minor `det (submatrixCard B (appendLast I) (appendLast J))`. -/
theorem det_submatrixCard_appendLast_clearLastRow {n k : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k)
    (hlast : ∀ i, B i (Fin.last n) = A i (Fin.last n))
    (hcols : ∀ j : Fin n, ∃ c : R, ∀ i, B i j.castSucc = A i j.castSucc - c * A i (Fin.last n)) :
    (submatrixCard B (appendLast I) (appendLast J)).det =
      (submatrixCard A (appendLast I) (appendLast J)).det := by
  classical
  rw [← det_transpose (submatrixCard B (appendLast I) (appendLast J)),
    ← det_transpose (submatrixCard A (appendLast I) (appendLast J))]
  let d : Fin (k + 1) → R :=
    Fin.lastCases 0 (fun q' ↦ -(hcols (J.1.orderEmbOfFin J.2 q')).choose)
  refine det_eq_of_forall_row_eq_smul_add_const d (Fin.last k) Fin.lastCases_last fun q p ↦ ?_
  induction q using Fin.lastCases with
  | last =>
    simp [d, hlast]
  | cast q' =>
    have hspec := (hcols (J.1.orderEmbOfFin J.2 q')).choose_spec
    simp only [transpose_apply, submatrixCard_apply,
      orderEmbOfFin_appendLast_castSucc, orderEmbOfFin_appendLast_last, d, Fin.lastCases_castSucc]
    rw [hspec]
    ring

/-- Subtracting `c` times the last column of `A` from column `j₀.castSucc` preserves every
`appendLast`-bordered minor. -/
theorem det_submatrixCard_appendLast_updateCol_sub {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k)
    (j₀ : Fin n) (c : R) :
    (submatrixCard (A.updateCol j₀.castSucc (fun i ↦ A i j₀.castSucc - c * A i (Fin.last n)))
        (appendLast I) (appendLast J)).det =
      (submatrixCard A (appendLast I) (appendLast J)).det := by
  refine det_submatrixCard_appendLast_clearLastRow A _ I J ?_ ?_
  · intro i
    rw [updateCol_ne (Fin.castSucc_lt_last j₀).ne']
  · intro j
    by_cases hj : j = j₀
    · subst hj
      exact ⟨c, fun i ↦ updateCol_self⟩
    · exact ⟨0, fun i ↦ by rw [updateCol_ne (Fin.castSucc_inj.ne.mpr hj), zero_mul, sub_zero]⟩

end SubmatrixCard

section DoubleSylvester

open Matrix

/-- The double Sylvester matrix $W_{A, B}$ of two `(n + 1) × (n + 1)` matrices `A` and `B` over a
commutative ring `R`, indexed by `Set.powersetCard (Fin n) k`, with `(I, J)` entry
`det (submatrixCard A (appendLast I) (appendLast J))` times
`det (submatrixCard B (appendLast I) (appendLast J))`. -/
def doubleSylvester {n : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) R :=
  Matrix.of fun I J ↦
    (submatrixCard A (appendLast I) (appendLast J)).det *
      (submatrixCard B (appendLast I) (appendLast J)).det

/-- Definitional equation for `doubleSylvester`. -/
theorem doubleSylvester_def {n : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    doubleSylvester k A B = Matrix.of fun I J ↦
      (submatrixCard A (appendLast I) (appendLast J)).det *
        (submatrixCard B (appendLast I) (appendLast J)).det :=
  rfl

/-- Entry formula for `doubleSylvester`. -/
@[simp, grind =]
theorem doubleSylvester_apply {n : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (I J : Set.powersetCard (Fin n) k) :
    doubleSylvester k A B I J =
      (submatrixCard A (appendLast I) (appendLast J)).det *
        (submatrixCard B (appendLast I) (appendLast J)).det :=
  rfl

/-- `doubleSylvester` is symmetric in `A` and `B`. -/
theorem doubleSylvester_comm {n : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    doubleSylvester k A B = doubleSylvester k B A := by
  ext I J
  simp [mul_comm]

/-- Transposing both input matrices transposes `doubleSylvester`. -/
@[simp, grind =]
theorem doubleSylvester_transpose {n : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    doubleSylvester k Aᵀ Bᵀ = (doubleSylvester k A B)ᵀ := by
  ext I J
  simp

/-- Entrywise application of a ring homomorphism commutes with `doubleSylvester`. -/
@[simp, grind =]
theorem map_doubleSylvester {n : ℕ} (k : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (doubleSylvester k A B).map f = doubleSylvester k (A.map f) (B.map f) := by
  ext I J
  simp [RingHom.map_det, RingHom.mapMatrix_apply]

/-- `RingHom.mapMatrix` commutes with `doubleSylvester`. -/
theorem mapMatrix_doubleSylvester {n : ℕ} (k : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    f.mapMatrix (doubleSylvester k A B) =
      doubleSylvester k (f.mapMatrix A) (f.mapMatrix B) := by
  simp [RingHom.mapMatrix_apply]

/-- The determinant of `doubleSylvester` is symmetric in `A` and `B`. -/
theorem det_doubleSylvester_comm {n : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (doubleSylvester k A B).det = (doubleSylvester k B A).det := by
  rw [doubleSylvester_comm]

/-- When `k = 0` and `B (Fin.last n) (Fin.last n) = 0`, the `0`-th double Sylvester matrix is
the `1 × 1` zero matrix, so its determinant is `0`. -/
theorem det_doubleSylvester_zero_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hB : B (Fin.last n) (Fin.last n) = 0) :
    (doubleSylvester 0 A B).det = 0 := by
  have hcard : Fintype.card (Set.powersetCard (Fin n) 0) = 1 := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.choose_zero_right]
  let I₀ : Set.powersetCard (Fin n) 0 := ⟨∅, Finset.card_empty⟩
  rw [det_eq_elem_of_card_eq_one hcard I₀, doubleSylvester_apply,
    det_eq_elem_of_card_eq_one (A := submatrixCard B (appendLast I₀) (appendLast I₀))
      (Fintype.card_fin 1) (0 : Fin (0 + 1)),
    show (0 : Fin (0 + 1)) = Fin.last 0 from rfl,
    submatrixCard_appendLast_last_last, hB, mul_zero]

end DoubleSylvester

end Papers.arxiv_1901_11109
