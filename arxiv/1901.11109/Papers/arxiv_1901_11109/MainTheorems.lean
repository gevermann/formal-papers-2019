module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1901_11109.Defs

import Mathlib.RingTheory.Localization.Away.Basic
import PaperLib.RingTheory.MvPolynomial.GenericDeterminant.Basic
import PaperLib.RingTheory.MvPolynomial.GenericDeterminant.Primitive
import Papers.arxiv_1901_11109.Preliminaries
import TauCeti.LinearAlgebra.Matrix.CornerMinor

/-!
# Main Theorems for the Double Sylvester Determinant

This module formalizes the main divisibility theorems from Section 2 and Section 3 of
Darij Grinberg, *A double Sylvester determinant*, `arXiv:1901.11109v3`
(DOI `10.26493/1855-3974.2248.d3f`, `CC0 1.0`: `https://creativecommons.org/publicdomain/zero/1.0/`,
`bisyl.tex`):

1. **Cleared last-row divisibility** (`det_dvd_det_doubleSylvester_of_last_row_eq_zero`): if
   `k ≤ n`, every off-diagonal entry in the last row of `A` vanishes, and
   `B (Fin.last n) (Fin.last n) = 0`, then `A.det ∣ (doubleSylvester k A B).det`.
2. **One-sided vanishing at the bottom-right entry**
   (`det_dvd_det_doubleSylvester_of_right_last_last_eq_zero`): if `k ≤ n` and
   `B (Fin.last n) (Fin.last n) = 0`, then `A.det ∣ (doubleSylvester k A B).det`.
3. **Two-sided vanishing at the bottom-right entry** (`det_mul_det_dvd_det_doubleSylvester`): if
   `k ≤ n` and both `A (Fin.last n) (Fin.last n) = 0` and `B (Fin.last n) (Fin.last n) = 0`, then
   `A.det * B.det ∣ (doubleSylvester k A B).det`.

## Main declarations

* `Papers.arxiv_1901_11109.det_dvd_det_doubleSylvester_of_last_row_eq_zero`
* `Papers.arxiv_1901_11109.det_dvd_det_doubleSylvester_of_right_last_last_eq_zero`
* `Papers.arxiv_1901_11109.det_mul_det_dvd_det_doubleSylvester`

## Source correspondence

All references are to `bisyl.tex` (`arXiv:1901.11109v3`):

* Lemma 3.9 (Section 3, lines 642–654): `det_dvd_det_doubleSylvester_of_last_row_eq_zero`.
* Theorem 2.1 (Section 2, lines 271–283): `det_dvd_det_doubleSylvester_of_right_last_last_eq_zero`.
* Theorem 2.2 (Section 2, lines 285–293): `det_mul_det_dvd_det_doubleSylvester`.
-/

@[expose] public section

namespace Papers.arxiv_1901_11109

open Matrix

private noncomputable def genZeroLastRow {m : ℕ} (σ : Type*)
    (f : Fin (m + 2) × Fin (m + 2) → σ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ) :=
  Matrix.of fun i j ↦
    if i = Fin.last (m + 1) ∧ j ≠ Fin.last (m + 1) then 0 else MvPolynomial.X (f (i, j))

private noncomputable def genZeroLastLast {m : ℕ} (σ : Type*)
    (f : Fin (m + 2) × Fin (m + 2) → σ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ) :=
  Matrix.of fun i j ↦
    if i = Fin.last (m + 1) ∧ j = Fin.last (m + 1) then 0 else MvPolynomial.X (f (i, j))

private lemma eval₂_genZeroLastRow_inl {R : Type*} [CommRing R] {m : ℕ}
    (A B : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (hA : ∀ j : Fin (m + 1), A (Fin.last (m + 1)) j.castSucc = 0) :
    (MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun p : Fin (m + 2) × Fin (m + 2) ↦ A p.1 p.2)
        (fun p : Fin (m + 2) × Fin (m + 2) ↦ B p.1 p.2))).mapMatrix
        (genZeroLastRow _ Sum.inl) = A := by
  ext i j
  by_cases h : i = Fin.last (m + 1) ∧ j ≠ Fin.last (m + 1)
  · obtain ⟨hi, hj⟩ := h
    obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    simp [genZeroLastRow, hi, Fin.castSucc_ne_last, hA j']
  · simp [genZeroLastRow, h]

private lemma eval₂_genZeroLastLast {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (hA : A (Fin.last (m + 1)) (Fin.last (m + 1)) = 0)
    {σ : Type*} (f : Fin (m + 2) × Fin (m + 2) → σ) (val : σ → R)
    (hval : ∀ p, val (f p) = A p.1 p.2) :
    (MvPolynomial.eval₂Hom (Int.castRingHom R) val).mapMatrix (genZeroLastLast σ f) = A := by
  ext i j
  by_cases h : i = Fin.last (m + 1) ∧ j = Fin.last (m + 1)
  · obtain ⟨rfl, rfl⟩ := h
    simp [genZeroLastLast, hA]
  · simp [genZeroLastLast, h, hval]

private lemma quotient_mk_ne_zero_of_eval {σ : Type*} {d p : MvPolynomial σ ℤ}
    (s : σ → ℤ) (hd : MvPolynomial.eval s d = 0) (hp : MvPolynomial.eval s p ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {d}) p ≠ 0 := by
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  obtain ⟨q, rfl⟩ := h0
  apply hp
  simp [hd]

private lemma mem_vars_det {ι σ R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι (MvPolynomial σ R)) {v : σ} (hv : v ∈ M.det.vars) :
    ∃ i j : ι, v ∈ (M i j).vars := by
  classical
  rw [Matrix.det_apply'] at hv
  obtain ⟨τ, _, hτ⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
  rw [← map_intCast (MvPolynomial.C (σ := σ) (R := R))] at hτ
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hτ) with hC | hprod
  · rw [MvPolynomial.vars_C] at hC
    exact False.elim (Finset.notMem_empty _ hC)
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hprod)
    exact ⟨τ i, i, hi⟩

private lemma finset_prod_X_eq_monomial {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    change MvPolynomial.monomial (Finsupp.single (g a) 1) (1 : R) * _ = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]

private lemma dvd_of_eval₂_doubleSylvester {R : Type*} [CommRing R] {m k : ℕ}
    {σ : Type*} {A₀ B₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ)}
    {A B : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (val : σ → R)
    (hA : (MvPolynomial.eval₂Hom (Int.castRingHom R) val).mapMatrix A₀ = A)
    (hB : (MvPolynomial.eval₂Hom (Int.castRingHom R) val).mapMatrix B₀ = B)
    {P : MvPolynomial σ ℤ} (hdvd : P ∣ (doubleSylvester k A₀ B₀).det) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) val P ∣ (doubleSylvester k A B).det := by
  have h := map_dvd (MvPolynomial.eval₂Hom (Int.castRingHom R) val) hdvd
  rwa [RingHom.map_det, mapMatrix_doubleSylvester, hA, hB] at h

private lemma mk_minor_ne_zero_of_last_row_zero {m : ℕ} (i : Fin (m + 1)) :
    let σ := (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2))
    let A_gen := genZeroLastRow σ Sum.inl
    let A_bar := A_gen.submatrix Fin.castSucc Fin.castSucc
    Ideal.Quotient.mk (Ideal.span {A_bar.det}) (A_bar.submatrix Fin.succ i.succAbove).det ≠ 0 := by
  intro σ A_gen A_bar
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun r c ↦ ∑ t : Fin m, if r = t.succ ∧ c = i.succAbove t then (1 : ℤ) else 0
  let s : σ → ℤ
    | Sum.inl (r, c) =>
        if h : (r : ℕ) < m + 1 ∧ (c : ℕ) < m + 1 then C ⟨r, h.1⟩ ⟨c, h.2⟩ else 0
    | Sum.inr _ => 0
  have hAbar_eval : (MvPolynomial.eval s).mapMatrix A_bar = C := by
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A_bar, submatrix_apply, A_gen,
      genZeroLastRow, Matrix.of_apply, Fin.castSucc_ne_last, false_and, ↓reduceIte,
      MvPolynomial.eval_X, s, Fin.val_castSucc]
    rw [dite_eq_left ⟨r.isLt, c.isLt⟩]
  have hd : MvPolynomial.eval s A_bar.det = 0 := by
    rw [RingHom.map_det, hAbar_eval]
    refine det_eq_zero_of_row_eq_zero 0 fun c ↦ ?_
    simp only [C, Matrix.of_apply]
    exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right (fun h ↦ (Fin.succ_ne_zero t).symm h.1)
  have hminor : C.submatrix Fin.succ i.succAbove = 1 := by
    ext a b
    simp only [submatrix_apply, C, Matrix.of_apply, Matrix.one_apply]
    have h_eq : ∀ t : Fin m, (a.succ = t.succ ∧ i.succAbove b = i.succAbove t) ↔ a = t ∧ b = t :=
      fun t ↦ by rw [Fin.succ_inj, Fin.succAbove_right_inj]
    simp_rw [h_eq]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Finset.sum_eq_single a]
      · simp
      · intro t _ hta
        simp [Ne.symm hta]
      · intro h
        exact absurd (Finset.mem_univ a) h
    · rw [ite_eq_right hab]
      exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ hab (h.1.trans h.2.symm)
  have hp : MvPolynomial.eval s (A_bar.submatrix Fin.succ i.succAbove).det ≠ 0 := by
    rw [RingHom.map_det]
    have hsub : (MvPolynomial.eval s).mapMatrix (A_bar.submatrix Fin.succ i.succAbove) =
        C.submatrix Fin.succ i.succAbove := by
      rw [← hAbar_eval]
      rfl
    rw [hsub, hminor, det_one]
    exact one_ne_zero
  exact quotient_mk_ne_zero_of_eval s hd hp

private lemma mk_X_ne_zero_of_outside {m : ℕ}
    (w : (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2)))
    (hw : ∀ r c : Fin (m + 1), w ≠ Sum.inl (r.castSucc, c.castSucc)) :
    let σ := (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2))
    let A_bar := (genZeroLastRow σ Sum.inl).submatrix Fin.castSucc Fin.castSucc
    Ideal.Quotient.mk (Ideal.span {A_bar.det}) (MvPolynomial.X w) ≠ 0 := by
  intro σ A_bar
  let s : σ → ℤ := fun v ↦ if v = w then 1 else 0
  have hAbar_zero : (MvPolynomial.eval s).mapMatrix A_bar = 0 := by
    ext r c
    have hne : Sum.inl (r.castSucc, c.castSucc) ≠ w := (hw r c).symm
    simp [A_bar, genZeroLastRow, Fin.castSucc_ne_last, s, hne]
  have hd : MvPolynomial.eval s A_bar.det = 0 := by
    rw [RingHom.map_det, hAbar_zero, det_zero]
  exact quotient_mk_ne_zero_of_eval s hd (by simp [s])

private lemma doubleSylvester_mulVec_eq_zero_of_last_col_zero {m k : ℕ} {M : Type*} [CommRing M]
    (A_M B_M : Matrix (Fin (m + 2)) (Fin (m + 2)) M) (u : Fin (m + 2) → M)
    (hu_last : u (Fin.last (m + 1)) = 1)
    (hA_last : ∀ j : Fin (m + 1), A_M (Fin.last (m + 1)) j.castSucc = 0)
    (hcol_last : ∀ p : Fin (m + 2), (A_M * (diagonal u * B_Mᵀ)) p (Fin.last (m + 1)) = 0) :
    (doubleSylvester k A_M B_M) *ᵥ (fun J : Set.powersetCard (Fin (m + 1)) k ↦
      ∏ j ∈ J.1, u j.castSucc) = 0 := by
  classical
  ext I
  have hdet0 : (submatrixCard (A_M * (diagonal u * B_Mᵀ))
      (appendLast I) (appendLast I)).det = 0 := by
    refine det_eq_zero_of_column_eq_zero (Fin.last k) fun q ↦ ?_
    rw [submatrixCard_apply, orderEmbOfFin_appendLast_last]
    exact hcol_last _
  rw [det_submatrixCard_mul] at hdet0
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun R : Set.powersetCard (Fin (m + 2)) (k + 1) ↦ Fin.last (m + 1) ∈ R)
    (fun R ↦ (submatrixCard A_M (appendLast I) R).det *
      (submatrixCard (diagonal u * B_Mᵀ) R (appendLast I)).det)
  have hzero_tail : ∑ R ∈ Finset.univ.filter
      (fun R : Set.powersetCard (Fin (m + 2)) (k + 1) ↦ ¬ Fin.last (m + 1) ∈ R),
      (submatrixCard A_M (appendLast I) R).det *
        (submatrixCard (diagonal u * B_Mᵀ) R (appendLast I)).det = 0 := by
    refine Finset.sum_eq_zero fun R hR ↦ ?_
    have hnot : Fin.last (m + 1) ∉ R := (Finset.mem_filter.mp hR).2
    rw [det_submatrixCard_appendLast_eq_zero_of_notMem A_M I R hnot hA_last, zero_mul]
  rw [hzero_tail, add_zero, sum_filter_last_mem] at hsplit
  have hsum0 : ∑ J : Set.powersetCard (Fin (m + 1)) k,
      (submatrixCard A_M (appendLast I) (appendLast J)).det *
        (submatrixCard (diagonal u * B_Mᵀ) (appendLast J) (appendLast I)).det = 0 :=
    hsplit.trans hdet0
  rw [Pi.zero_apply, ← hsum0]
  change (∑ J : Set.powersetCard (Fin (m + 1)) k,
      doubleSylvester k A_M B_M I J * ∏ j ∈ J.1, u j.castSucc) = _
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [doubleSylvester_apply,
    det_submatrixCard_appendLast_diagonal_mul_of_last_eq_one u hu_last B_Mᵀ J I,
    det_submatrixCard_transpose]
  ring

private lemma mul_diagonal_transpose_last_col_zero {m : ℕ} {M : Type*} [CommRing M]
    (A_M B_M : Matrix (Fin (m + 2)) (Fin (m + 2)) M) (x : Fin (m + 2) → M)
    (hAx : A_M *ᵥ x = 0) (hx_last : x (Fin.last (m + 1)) = 0)
    (hBlast : B_M (Fin.last (m + 1)) (Fin.last (m + 1)) = 0) (p : Fin (m + 2)) :
    let z : Fin (m + 1) → M :=
      fun i ↦ ∏ j ∈ Finset.univ.erase i, B_M (Fin.last (m + 1)) j.castSucc
    let u : Fin (m + 2) → M := Fin.lastCases 1 fun i ↦ z i * x i.castSucc
    (A_M * (diagonal u * B_Mᵀ)) p (Fin.last (m + 1)) = 0 := by
  intro z u
  let w : M := ∏ j : Fin (m + 1), B_M (Fin.last (m + 1)) j.castSucc
  have hdiag : ∀ r : Fin (m + 2), (diagonal u * B_Mᵀ) r (Fin.last (m + 1)) = w * x r := by
    intro r
    rw [diagonal_mul, transpose_apply]
    induction r using Fin.lastCases with
    | last => rw [hBlast, mul_zero, hx_last, mul_zero]
    | cast i =>
      dsimp only [u]
      rw [Fin.lastCases_castSucc]
      have hzi : B_M (Fin.last (m + 1)) i.castSucc * z i = w :=
        Finset.mul_prod_erase Finset.univ (fun j ↦ B_M (Fin.last (m + 1)) j.castSucc)
          (Finset.mem_univ i)
      calc z i * x i.castSucc * B_M (Fin.last (m + 1)) i.castSucc
          = (B_M (Fin.last (m + 1)) i.castSucc * z i) * x i.castSucc := by ring
        _ = w * x i.castSucc := by rw [hzi]
  calc (A_M * (diagonal u * B_Mᵀ)) p (Fin.last (m + 1))
      = ∑ r : Fin (m + 2), A_M p r * (diagonal u * B_Mᵀ) r (Fin.last (m + 1)) := by
        rw [Matrix.mul_apply]
    _ = ∑ r : Fin (m + 2), A_M p r * (w * x r) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hdiag r]
    _ = w * (A_M *ᵥ x) p := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = 0 := by rw [hAx, Pi.zero_apply, mul_zero]

private lemma a_last_dvd_det_doubleSylvester {m k : ℕ} (hk : k ≤ m + 1) :
    let σ := (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2))
    let A_gen := genZeroLastRow σ Sum.inl
    let B_gen := genZeroLastLast σ Sum.inr
    MvPolynomial.X (Sum.inl (Fin.last (m + 1), Fin.last (m + 1))) ∣
      (doubleSylvester k A_gen B_gen).det := by
  intro σ A_gen B_gen
  let a_last : MvPolynomial σ ℤ :=
    MvPolynomial.X (Sum.inl (Fin.last (m + 1), Fin.last (m + 1)))
  let A_bar := A_gen.submatrix Fin.castSucc Fin.castSucc
  have hA_last_row : ∀ j : Fin (m + 1), A_gen (Fin.last (m + 1)) j.castSucc = 0 := fun j ↦ by
    simp [A_gen, genZeroLastRow, Fin.castSucc_ne_last]
  have hcard_pos : 0 < Fintype.card (Set.powersetCard (Fin (m + 1)) k) := by
    have hk' : k ≤ (Finset.univ : Finset (Fin (m + 1))).card := by simpa using hk
    obtain ⟨J₀, _, hJ₀⟩ := Finset.exists_subset_card_eq hk'
    exact @Fintype.card_pos _ _ ⟨⟨J₀, hJ₀⟩⟩
  let W' : Matrix (Set.powersetCard (Fin (m + 1)) k)
      (Set.powersetCard (Fin (m + 1)) k) (MvPolynomial σ ℤ) :=
    Matrix.of fun I J ↦
      (submatrixCard A_bar I J).det *
        (submatrixCard B_gen (appendLast I) (appendLast J)).det
  have hW_smul : doubleSylvester k A_gen B_gen = a_last • W' := by
    ext1 I J
    rw [doubleSylvester_apply, Matrix.smul_apply, smul_eq_mul,
      det_submatrixCard_appendLast_eq_mul_of_last_row_eq_zero A_gen I J hA_last_row]
    have ha_eq : A_gen (Fin.last (m + 1)) (Fin.last (m + 1)) = a_last := by
      simp [A_gen, genZeroLastRow, a_last]
    rw [ha_eq]
    dsimp only [W']
    rw [Matrix.of_apply]
    change a_last * (submatrixCard A_bar I J).det * _ = _
    ring
  rw [hW_smul, det_smul]
  exact dvd_mul_of_dvd_left (dvd_pow_self a_last hcard_pos.ne') W'.det

private theorem det_dvd_det_doubleSylvester_of_last_row_eq_zero_gen (m k : ℕ) (hk : k ≤ m + 1) :
    let σ := (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2))
    let A_gen := genZeroLastRow σ Sum.inl
    let B_gen := genZeroLastLast σ Sum.inr
    A_gen.det ∣ (doubleSylvester k A_gen B_gen).det := by
  classical
  intro σ A_gen B_gen
  let K_gen := MvPolynomial σ ℤ
  let A_bar : Matrix (Fin (m + 1)) (Fin (m + 1)) K_gen :=
    A_gen.submatrix Fin.castSucc Fin.castSucc
  let ι : Fin (m + 1) × Fin (m + 1) → σ := fun p ↦ Sum.inl (p.1.castSucc, p.2.castSucc)
  have hι_inj : Function.Injective ι := fun p q hpq ↦ by
    have h1 := Sum.inl.inj hpq
    exact Prod.ext (Fin.castSucc_inj.mp (Prod.ext_iff.mp h1).1)
      (Fin.castSucc_inj.mp (Prod.ext_iff.mp h1).2)
  have hAbar_eq : A_bar = (MvPolynomial.rename ι).mapMatrix
      (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) ℤ) := by
    ext i j
    simp [A_bar, A_gen, genZeroLastRow, ι, Fin.castSucc_ne_last]
  have hAbar_det : A_bar.det =
      MvPolynomial.rename ι (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) ℤ).det := by
    rw [hAbar_eq, ← AlgHom.map_det]
  have hirr : Irreducible A_bar.det := by
    rw [hAbar_det]
    exact PaperLib.MvPolynomial.irreducible_rename_of_injective ι hι_inj
      (irreducible_det_mvPolynomialX_fin_int (Nat.succ_pos m))
  have hufd : UniqueFactorizationMonoid K_gen := mvPolynomial_int_uniqueFactorizationMonoid σ
  let M := K_gen ⧸ Ideal.span {A_bar.det}
  have hM : IsDomain M :=
    @isDomain_span_singleton_of_irreducible K_gen _ hufd A_bar.det hirr
  let π : K_gen →+* M := Ideal.Quotient.mk (Ideal.span {A_bar.det})
  let a_last : K_gen := MvPolynomial.X (Sum.inl (Fin.last (m + 1), Fin.last (m + 1)))
  have hA_last_row : ∀ j : Fin (m + 1), A_gen (Fin.last (m + 1)) j.castSucc = 0 := fun j ↦ by
    simp [A_gen, genZeroLastRow, Fin.castSucc_ne_last]
  have hAdet_eq : A_gen.det = a_last * A_bar.det := by
    rw [det_eq_mul_det_submatrix_castSucc_of_row A_gen (fun j hj ↦ by
      simp [A_gen, genZeroLastRow, hj])]
    simp [A_gen, genZeroLastRow, a_last, A_bar]
  have hπAbar : π A_bar.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hπAdet : π A_gen.det = 0 := by rw [hAdet_eq, map_mul, hπAbar, mul_zero]
  have ha_last_ne : π a_last ≠ 0 :=
    mk_X_ne_zero_of_outside (Sum.inl (Fin.last (m + 1), Fin.last (m + 1))) fun r _ h ↦
      Fin.castSucc_ne_last r (Prod.ext_iff.mp (Sum.inl.inj h)).1.symm
  have hB_last_ne : ∀ j : Fin (m + 1), π (B_gen (Fin.last (m + 1)) j.castSucc) ≠ 0 := by
    intro j
    simpa [B_gen, genZeroLastLast, Fin.castSucc_ne_last] using
      mk_X_ne_zero_of_outside (Sum.inr (Fin.last (m + 1), j.castSucc)) fun _ _ h ↦
        Sum.inl_ne_inr h.symm
  let A_M : Matrix (Fin (m + 2)) (Fin (m + 2)) M := π.mapMatrix A_gen
  let B_M : Matrix (Fin (m + 2)) (Fin (m + 2)) M := π.mapMatrix B_gen
  let x : Fin (m + 2) → M := fun i ↦ A_M.adjugate i 0
  have hAM_det : A_M.det = 0 := by
    rw [← RingHom.map_det, hπAdet]
  have hAx : A_M *ᵥ x = 0 := by
    have hmul : A_M * A_M.adjugate = 0 := by
      rw [mul_adjugate, hAM_det]
      exact zero_smul M (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) M)
    ext r
    change (∑ j : Fin (m + 2), A_M r j * A_M.adjugate j 0) = 0
    rw [← Matrix.mul_apply, hmul, Matrix.zero_apply]
  have hx_last : x (Fin.last (m + 1)) = 0 := by
    simp only [x, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last]
    have hrow0 : (A_M.submatrix Fin.succ Fin.castSucc) (Fin.last m) = 0 := by
      ext c
      simp [A_M, RingHom.mapMatrix_apply, hA_last_row c]
    rw [det_eq_zero_of_row_eq_zero (Fin.last m) (fun c ↦ congrFun hrow0 c), mul_zero]
  have hx_ne : ∀ i : Fin (m + 1), x i.castSucc ≠ 0 := by
    intro i
    simp only [x, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero]
    let C_i := A_M.submatrix Fin.succ i.castSucc.succAbove
    have hCi_row : ∀ q ≠ Fin.last m, C_i (Fin.last m) q = 0 := by
      intro q hq
      have hne_last : i.castSucc.succAbove q ≠ Fin.last (m + 1) :=
        Fin.succAbove_ne_last i.castSucc hq
      obtain ⟨q', hq'⟩ := Fin.eq_castSucc_of_ne_last hne_last
      dsimp only [C_i, A_M]
      rw [submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Fin.succ_last, ← hq',
        hA_last_row q', map_zero]
    have hCi_det : C_i.det = π a_last * π (A_bar.submatrix Fin.succ i.succAbove).det := by
      rw [det_eq_mul_det_submatrix_castSucc_of_row C_i hCi_row]
      have hlast_entry : C_i (Fin.last m) (Fin.last m) = π a_last := by
        simp [C_i, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i), A_M, A_gen,
          genZeroLastRow, a_last]
      have hcorner : C_i.submatrix Fin.castSucc Fin.castSucc =
          π.mapMatrix (A_bar.submatrix Fin.succ i.succAbove) := by
        ext a b
        simp [C_i, A_bar, A_M, Fin.castSucc_succAbove_castSucc]
      rw [hlast_entry, hcorner, ← RingHom.map_det]
    rw [hCi_det]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact mul_ne_zero ha_last_ne (mk_minor_ne_zero_of_last_row_zero i)
  let z : Fin (m + 1) → M := fun i ↦ ∏ j ∈ Finset.univ.erase i, B_M (Fin.last (m + 1)) j.castSucc
  let u : Fin (m + 2) → M := Fin.lastCases 1 fun i ↦ z i * x i.castSucc
  have hu_last : u (Fin.last (m + 1)) = 1 := Fin.lastCases_last
  have hu_cast : ∀ i : Fin (m + 1), u i.castSucc ≠ 0 := by
    intro i
    dsimp only [u]
    rw [Fin.lastCases_castSucc]
    refine mul_ne_zero ?_ (hx_ne i)
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hB_last_ne j
  have hBlast : B_M (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
    simp [B_M, B_gen, genZeroLastLast]
  have hcol_last : ∀ p : Fin (m + 2),
      (A_M * (diagonal u * B_Mᵀ)) p (Fin.last (m + 1)) = 0 :=
    mul_diagonal_transpose_last_col_zero A_M B_M x hAx hx_last hBlast
  let u_vec : Set.powersetCard (Fin (m + 1)) k → M := fun J ↦ ∏ j ∈ J.1, u j.castSucc
  have hAM_last : ∀ j : Fin (m + 1), A_M (Fin.last (m + 1)) j.castSucc = 0 := fun j ↦ by
    simp [A_M, hA_last_row j]
  have hWu : (doubleSylvester k A_M B_M) *ᵥ u_vec = 0 :=
    doubleSylvester_mulVec_eq_zero_of_last_col_zero A_M B_M u hu_last hAM_last hcol_last
  have hu_vec_ne : u_vec ≠ 0 := by
    have hk' : k ≤ (Finset.univ : Finset (Fin (m + 1))).card := by simpa using hk
    obtain ⟨J₀, _, hJ₀⟩ := Finset.exists_subset_card_eq hk'
    intro h0
    have hval := congrFun h0 ⟨J₀, hJ₀⟩
    rw [Pi.zero_apply] at hval
    exact (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hu_cast j) hval
  have hW_M_det : (doubleSylvester k A_M B_M).det = 0 :=
    det_eq_zero_of_mulVec_eq_zero (doubleSylvester k A_M B_M) hu_vec_ne hWu
  have hAbar_dvd_W : A_bar.det ∣ (doubleSylvester k A_gen B_gen).det := by
    have hπW : π (doubleSylvester k A_gen B_gen).det = 0 := by
      rw [RingHom.map_det, mapMatrix_doubleSylvester]
      exact hW_M_det
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hπW
    exact hπW
  have ha_last_dvd_W : a_last ∣ (doubleSylvester k A_gen B_gen).det :=
    a_last_dvd_det_doubleSylvester hk
  have ha_prim : a_last.IsPrimitive := MvPolynomial.isPrimitive_X _
  have hAbar_prim : A_bar.det.IsPrimitive := by
    rw [hAbar_det]
    refine MvPolynomial.isPrimitive_of_contentIdeal_eq_top ?_
    rw [MvPolynomial.contentIdeal_rename_of_injective ι hι_inj,
      PaperLib.Matrix.contentIdeal_det_mvPolynomialX]
  have hdisj : ∀ v : σ, ¬ (0 < a_last.degreeOf v ∧ 0 < A_bar.det.degreeOf v) := by
    rintro v ⟨h1, h2⟩
    have h1' : v ∈ a_last.vars :=
      MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h1)
    have h2' : v ∈ A_bar.det.vars :=
      MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h2)
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1'
    obtain ⟨r, c, hrc⟩ := mem_vars_det A_bar h2'
    have hrc' : v = Sum.inl (r.castSucc, c.castSucc) := by
      have : (A_bar r c).vars = {Sum.inl (r.castSucc, c.castSucc)} := by
        simp [A_bar, A_gen, genZeroLastRow, Fin.castSucc_ne_last]
      rw [this, Finset.mem_singleton] at hrc
      exact hrc
    rw [h1'] at hrc'
    exact Fin.castSucc_ne_last r (Prod.ext_iff.mp (Sum.inl.inj hrc')).1.symm
  have hcop := isPrimitive_isRelPrime_and_mul_dvd_of_disjoint_degreeOf ha_prim hAbar_prim hdisj
  rw [hAdet_eq]
  exact hcop.2 (doubleSylvester k A_gen B_gen).det ha_last_dvd_W hAbar_dvd_W

/-- **Lemma 3.9**: If `k ≤ n`, every off-diagonal entry in the last row of `A` vanishes, and
`B (Fin.last n) (Fin.last n) = 0`, then `A.det` divides `(doubleSylvester k A B).det`. -/
theorem det_dvd_det_doubleSylvester_of_last_row_eq_zero {R : Type*} [CommRing R] {n k : ℕ}
    (hk : k ≤ n) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0)
    (hB : B (Fin.last n) (Fin.last n) = 0) :
    A.det ∣ (doubleSylvester k A B).det := by
  rcases n with _ | m
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact (det_doubleSylvester_zero_eq_zero A B hB).symm ▸ dvd_zero _
  · let val : (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2)) → R :=
      Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    have hφA := eval₂_genZeroLastRow_inl A B hA
    have hφB := eval₂_genZeroLastLast B hB Sum.inr val (fun _ ↦ rfl)
    have h := dvd_of_eval₂_doubleSylvester val hφA hφB
      (det_dvd_det_doubleSylvester_of_last_row_eq_zero_gen m k hk)
    rwa [RingHom.map_det, hφA] at h

private theorem det_dvd_det_doubleSylvester_of_right_last_last_eq_zero_gen (m k : ℕ)
    (hk : k ≤ m + 1) :
    let σ := (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2))
    let A_gen : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ) :=
      Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
    let B_gen := genZeroLastLast σ Sum.inr
    A_gen.det ∣ (doubleSylvester k A_gen B_gen).det := by
  intro σ A_gen B_gen
  let K_gen := MvPolynomial σ ℤ
  let a : K_gen := MvPolynomial.X (Sum.inl (Fin.last (m + 1), Fin.last (m + 1)))
  let L := Localization.Away a
  let ι_L : K_gen →+* L := algebraMap K_gen L
  let A_L := ι_L.mapMatrix A_gen
  let B_L := ι_L.mapMatrix B_gen
  let a_inv : L := IsLocalization.Away.invSelf (S := L) a
  have ha_mul_inv : ι_L a * a_inv = 1 := IsLocalization.Away.mul_invSelf a
  let c : Fin (m + 2) → L := fun j ↦
    if j = Fin.last (m + 1) then 0 else -(A_L (Fin.last (m + 1)) j * a_inv)
  let A'_L : Matrix (Fin (m + 2)) (Fin (m + 2)) L :=
    Matrix.of fun i j ↦ A_L i j + c j * A_L i (Fin.last (m + 1))
  have hA'_det : A'_L.det = A_L.det := by
    rw [← det_transpose A'_L, ← det_transpose A_L]
    refine det_eq_of_forall_row_eq_smul_add_const c (Fin.last (m + 1)) (ite_eq_left rfl)
      fun i j ↦ ?_
    simp [A'_L, c]
  have hW'_eq : doubleSylvester k A'_L B_L = doubleSylvester k A_L B_L := by
    ext I J
    simp only [doubleSylvester_apply]
    congr 1
    refine det_submatrixCard_appendLast_clearLastRow A_L A'_L I J ?_ ?_
    · intro i
      simp [A'_L, c]
    · intro j
      refine ⟨A_L (Fin.last (m + 1)) j.castSucc * a_inv, fun i ↦ ?_⟩
      simp only [A'_L, Matrix.of_apply, c, Fin.castSucc_ne_last, ↓reduceIte]
      ring
  have hA'_last : ∀ j : Fin (m + 1), A'_L (Fin.last (m + 1)) j.castSucc = 0 := by
    intro j
    have hlast_eq : A_L (Fin.last (m + 1)) (Fin.last (m + 1)) = ι_L a := by
      simp [A_L, A_gen, a]
    simp only [A'_L, Matrix.of_apply, c, Fin.castSucc_ne_last, ↓reduceIte, hlast_eq]
    calc A_L (Fin.last (m + 1)) j.castSucc + -(A_L (Fin.last (m + 1)) j.castSucc * a_inv) * ι_L a
        = A_L (Fin.last (m + 1)) j.castSucc -
            A_L (Fin.last (m + 1)) j.castSucc * (ι_L a * a_inv) := by ring
      _ = 0 := by rw [ha_mul_inv, mul_one, sub_self]
  have hB_last : B_L (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
    simp [B_L, B_gen, genZeroLastLast]
  have hdvd_L : ι_L A_gen.det ∣ ι_L (doubleSylvester k A_gen B_gen).det := by
    rw [RingHom.map_det, RingHom.map_det, mapMatrix_doubleSylvester, ← hA'_det, ← hW'_eq]
    exact det_dvd_det_doubleSylvester_of_last_row_eq_zero hk A'_L B_L hA'_last hB_last
  obtain ⟨p, hp⟩ :=
    (PaperLib.IsLocalization.Away.algebraMap_dvd_algebraMap_iff a L).mp hdvd_L
  have hrel : IsRelPrime a A_gen.det := by
    classical
    intro d hda hdA
    let τ := Fin (m + 2) × Fin (m + 2)
    let x₀ : MvPolynomial τ ℤ := MvPolynomial.X (Fin.last (m + 1), Fin.last (m + 1))
    let A₀ := mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) ℤ
    let ψ : K_gen →ₐ[ℤ] MvPolynomial τ ℤ :=
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ 0))
    have hψ_ren : ∀ q : MvPolynomial τ ℤ, ψ (MvPolynomial.rename Sum.inl q) = q := fun q ↦ by
      dsimp only [ψ]
      rw [MvPolynomial.aeval_rename]
      exact MvPolynomial.aeval_X_left_apply q
    have hA_ren : A_gen = (MvPolynomial.rename Sum.inl).mapMatrix A₀ := by
      ext1 i j
      simp [A_gen, A₀]
    have hA_det : A_gen.det = MvPolynomial.rename Sum.inl A₀.det := by
      rw [hA_ren, ← AlgHom.map_det]
    have hd_range : (d.vars : Set σ) ⊆ Set.range Sum.inl := by
      intro v hv
      have hsub : d.vars ⊆ {Sum.inl (Fin.last (m + 1), Fin.last (m + 1))} := by
        simpa [a, MvPolynomial.vars_X] using
          PaperLib.MvPolynomial.vars_subset_of_dvd hda (MvPolynomial.X_ne_zero _)
      obtain rfl := Finset.mem_singleton.mp (hsub hv)
      exact ⟨_, rfl⟩
    obtain ⟨d₀, rfl⟩ :=
      MvPolynomial.exists_rename_eq_of_vars_subset_range d Sum.inl Sum.inl_injective hd_range
    have hda₀ : d₀ ∣ x₀ := by
      have ha_ren : a = MvPolynomial.rename Sum.inl x₀ := by simp [a, x₀]
      have h := map_dvd ψ hda
      rwa [ha_ren, hψ_ren, hψ_ren] at h
    have hdA₀ : d₀ ∣ A₀.det := by
      have h := map_dvd ψ hdA
      rwa [hA_det, hψ_ren, hψ_ren] at h
    have hrel₀ : IsRelPrime x₀ A₀.det :=
      PaperLib.Matrix.isRelPrime_X_det_mvPolynomialX (by rw [Fintype.card_fin]; omega)
        (Fin.last (m + 1)) (Fin.last (m + 1))
    have hu : IsUnit d₀ := hrel₀ hda₀ hdA₀
    exact hu.map (MvPolynomial.rename Sum.inl)
  exact ((hrel.pow_left).symm).dvd_of_dvd_mul_left hp

/-- **Theorem 2.1**: If `k ≤ n` and `B (Fin.last n) (Fin.last n) = 0`, then `A.det` divides
`(doubleSylvester k A B).det`. -/
theorem det_dvd_det_doubleSylvester_of_right_last_last_eq_zero {R : Type*} [CommRing R]
    {n k : ℕ} (hk : k ≤ n) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hB : B (Fin.last n) (Fin.last n) = 0) :
    A.det ∣ (doubleSylvester k A B).det := by
  rcases n with _ | m
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact (det_doubleSylvester_zero_eq_zero A B hB).symm ▸ dvd_zero _
  · let σ := (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2))
    let A_gen : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial σ ℤ) :=
      Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
    let val : σ → R := Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    have hφA : (MvPolynomial.eval₂Hom (Int.castRingHom R) val).mapMatrix A_gen = A := by
      ext i j
      simp [A_gen, val]
    have hφB := eval₂_genZeroLastLast B hB Sum.inr val (fun _ ↦ rfl)
    have h := dvd_of_eval₂_doubleSylvester val hφA hφB
      (det_dvd_det_doubleSylvester_of_right_last_last_eq_zero_gen m k hk)
    rwa [RingHom.map_det, hφA] at h

private lemma isPrimitive_det_zero_last_last {m : ℕ} {σ : Type*}
    (f : Fin (m + 2) × Fin (m + 2) → σ) (hf : Function.Injective f) :
    (genZeroLastLast σ f).det.IsPrimitive := by
  classical
  let A := genZeroLastLast σ f
  let τ₀ : Equiv.Perm (Fin (m + 2)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let μ : σ →₀ ℕ := ∑ i : Fin (m + 2), Finsupp.single (f (τ₀ i, i)) 1
  have hrev_ne : ∀ i : Fin (m + 2), ¬ (τ₀ i = Fin.last (m + 1) ∧ i = Fin.last (m + 1)) := by
    rintro i ⟨h1, rfl⟩
    have h0 : (Fin.last (m + 1) : Fin (m + 2)).rev = 0 := Fin.rev_last _
    change (Fin.last (m + 1) : Fin (m + 2)).rev = Fin.last (m + 1) at h1
    rw [h0] at h1
    have hval := congrArg Fin.val h1
    simp at hval
  have hcoeff : A.det.coeff μ = (Equiv.Perm.sign τ₀ : ℤ) := by
    rw [Matrix.det_apply', MvPolynomial.coeff_sum, Finset.sum_eq_single τ₀]
    · rw [← map_intCast (MvPolynomial.C (σ := σ) (R := ℤ))]
      have hprod : (∏ i : Fin (m + 2), A (τ₀ i) i) = MvPolynomial.monomial μ (1 : ℤ) := by
        calc ∏ i : Fin (m + 2), A (τ₀ i) i
            = ∏ i : Fin (m + 2), (MvPolynomial.X (f (τ₀ i, i)) : MvPolynomial σ ℤ) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp [A, genZeroLastLast, hrev_ne i]
          _ = MvPolynomial.monomial μ (1 : ℤ) := finset_prod_X_eq_monomial Finset.univ _
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
        ite_eq_left rfl]
      rfl
    · intro τ _ hτ
      by_cases hex : ∃ i : Fin (m + 2), τ i = Fin.last (m + 1) ∧ i = Fin.last (m + 1)
      · obtain ⟨i, hi1, hi2⟩ := hex
        have hzero : (∏ j : Fin (m + 2), A (τ j) j) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp only [A, genZeroLastLast]
          rw [Matrix.of_apply, ite_eq_left ⟨hi1, hi2⟩]
        simp [hzero]
      · push Not at hex
        have hprod : (∏ i : Fin (m + 2), A (τ i) i) =
            MvPolynomial.monomial (∑ i : Fin (m + 2), Finsupp.single (f (τ i, i)) 1) (1 : ℤ) := by
          calc ∏ i : Fin (m + 2), A (τ i) i
              = ∏ i : Fin (m + 2), (MvPolynomial.X (f (τ i, i)) : MvPolynomial σ ℤ) := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                have hni : ¬ (τ i = Fin.last (m + 1) ∧ i = Fin.last (m + 1)) := fun h ↦
                  hex i h.1 h.2
                simp [A, genZeroLastLast, hni]
            _ = _ := finset_prod_X_eq_monomial Finset.univ _
        rw [← map_intCast (MvPolynomial.C (σ := σ) (R := ℤ)), hprod, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        exfalso
        apply hτ
        refine Equiv.ext fun i ↦ ?_
        have hpos : 0 < Finsupp.applyAddHom (f (τ i, i))
            (∑ j : Fin (m + 2), Finsupp.single (f (τ j, j)) 1) := by
          rw [map_sum]
          exact Finset.sum_pos' (fun j _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp⟩
        rw [heq, map_sum] at hpos
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        have hpair : f (τ i, i) = f (τ₀ j, j) := by
          by_contra hne
          rw [Finsupp.applyAddHom_apply, Finsupp.single_eq_of_ne hne] at hj
          exact hj rfl
        have hpr := hf hpair
        exact (Prod.ext_iff.mp hpr).1.trans (congrArg τ₀ (Prod.ext_iff.mp hpr).2.symm)
    · intro h
      exact absurd (Finset.mem_univ τ₀) h
  refine MvPolynomial.isPrimitive_of_contentIdeal_eq_top ((Ideal.eq_top_iff_one _).mpr ?_)
  have hmem := A.det.coeff_mem_contentIdeal μ
  rw [hcoeff] at hmem
  have h1 : (Equiv.Perm.sign τ₀ : ℤ) * (Equiv.Perm.sign τ₀ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h | h <;> simp [h]
  rw [← h1]
  exact Ideal.mul_mem_right _ _ hmem

private theorem det_mul_det_dvd_det_doubleSylvester_gen (m k : ℕ) (hk : k ≤ m + 1) :
    let σ := (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2))
    let A_gen := genZeroLastLast σ Sum.inl
    let B_gen := genZeroLastLast σ Sum.inr
    A_gen.det * B_gen.det ∣ (doubleSylvester k A_gen B_gen).det := by
  classical
  intro σ A_gen B_gen
  have hAdvd : A_gen.det ∣ (doubleSylvester k A_gen B_gen).det := by
    have hB0 : B_gen (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
      simp [B_gen, genZeroLastLast]
    exact det_dvd_det_doubleSylvester_of_right_last_last_eq_zero hk A_gen B_gen hB0
  have hBdvd : B_gen.det ∣ (doubleSylvester k A_gen B_gen).det := by
    have hA0 : A_gen (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
      simp [A_gen, genZeroLastLast]
    rw [det_doubleSylvester_comm]
    exact det_dvd_det_doubleSylvester_of_right_last_last_eq_zero hk B_gen A_gen hA0
  have hAprim : A_gen.det.IsPrimitive :=
    isPrimitive_det_zero_last_last Sum.inl (fun _ _ h ↦ Sum.inl.inj h)
  have hBprim : B_gen.det.IsPrimitive :=
    isPrimitive_det_zero_last_last Sum.inr (fun _ _ h ↦ Sum.inr.inj h)
  have hdisj : ∀ v : σ, ¬ (0 < A_gen.det.degreeOf v ∧ 0 < B_gen.det.degreeOf v) := by
    rintro v ⟨h1, h2⟩
    have h1' : v ∈ A_gen.det.vars :=
      MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h1)
    have h2' : v ∈ B_gen.det.vars :=
      MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h2)
    obtain ⟨i1, j1, hv1⟩ := mem_vars_det A_gen h1'
    obtain ⟨i2, j2, hv2⟩ := mem_vars_det B_gen h2'
    have hv1_inl : ∃ p, v = Sum.inl p := by
      by_cases h : i1 = Fin.last (m + 1) ∧ j1 = Fin.last (m + 1)
      · simp [A_gen, genZeroLastLast, h] at hv1
      · simp only [A_gen, genZeroLastLast, Matrix.of_apply, h, ↓reduceIte, MvPolynomial.vars_X,
          Finset.mem_singleton] at hv1
        exact ⟨(i1, j1), hv1⟩
    have hv2_inr : ∃ p, v = Sum.inr p := by
      by_cases h : i2 = Fin.last (m + 1) ∧ j2 = Fin.last (m + 1)
      · simp [B_gen, genZeroLastLast, h] at hv2
      · simp only [B_gen, genZeroLastLast, Matrix.of_apply, h, ↓reduceIte, MvPolynomial.vars_X,
          Finset.mem_singleton] at hv2
        exact ⟨(i2, j2), hv2⟩
    obtain ⟨p1, hp1⟩ := hv1_inl
    obtain ⟨p2, hp2⟩ := hv2_inr
    exact Sum.inl_ne_inr (hp1.symm.trans hp2)
  have hcop := isPrimitive_isRelPrime_and_mul_dvd_of_disjoint_degreeOf hAprim hBprim hdisj
  exact hcop.2 (doubleSylvester k A_gen B_gen).det hAdvd hBdvd

/-- **Theorem 2.2**: If `k ≤ n` and `A (Fin.last n) (Fin.last n) = 0` and
`B (Fin.last n) (Fin.last n) = 0`, then `A.det * B.det` divides `(doubleSylvester k A B).det`. -/
theorem det_mul_det_dvd_det_doubleSylvester {R : Type*} [CommRing R] {n k : ℕ}
    (hk : k ≤ n) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : A (Fin.last n) (Fin.last n) = 0) (hB : B (Fin.last n) (Fin.last n) = 0) :
    A.det * B.det ∣ (doubleSylvester k A B).det := by
  rcases n with _ | m
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact (det_doubleSylvester_zero_eq_zero A B hB).symm ▸ dvd_zero _
  · let val : (Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (m + 2) × Fin (m + 2)) → R :=
      Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    have hφA := eval₂_genZeroLastLast A hA Sum.inl val (fun _ ↦ rfl)
    have hφB := eval₂_genZeroLastLast B hB Sum.inr val (fun _ ↦ rfl)
    have h := dvd_of_eval₂_doubleSylvester val hφA hφB
      (det_mul_det_dvd_det_doubleSylvester_gen m k hk)
    rwa [map_mul, RingHom.map_det, RingHom.map_det, hφA, hφB] at h

end Papers.arxiv_1901_11109
