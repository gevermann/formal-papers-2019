/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_09354.Preliminaries

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Real, Nonnegative, and Positive Centrosymmetric Matrix Realizations

Section 2 and Section 3 (first half) of *Centrosymmetric nonnegative realization of spectra*
(Ana I. Julio, Oscar Rojo, Ricardo L. Soto, `arXiv:1902.09354v1`), covering:

1. **Real centrosymmetric inverse eigenvalue problem** (Theorem 2.1, `main.tex:309–491`):
   sharp characterization of spectra realizable by `n × n` real centrosymmetric matrices across all
   `n : ℕ`, showing that conjugate symmetry `Λ.map star = Λ` is necessary and sufficient together
   with the existence of at least one real eigenvalue whenever `n = 2 * k` with `Odd k`, alongside
   a concrete `n = 6` counterexample without real eigenvalues.
2. **Nonnegative real spectra** (Theorem 3.1, , `main.tex:505–568`): every
   multiset of `n` nonnegative real numbers is realizable by an `n × n` entrywise nonnegative
   centrosymmetric matrix.
3. **Strictly positive real spectra** (Theorem 3.2, `main.tex:586–702`): every multiset of `n ≥ 1`
   nonnegative real numbers with simple positive Perron root (`lam 1 < lam 0` for `2 ≤ n`, or
   `0 < lam 0` for `n = 1`) is realizable by an `n × n` entrywise strictly positive centrosymmetric
   matrix via Hazel Perfect's similarity construction.
4. **Odd-pair non-realizability obstruction** (Theorem 3.3, ,
   `main.tex:707–741`): a spectrum consisting of a single real eigenvalue and an odd number `m` of
   nonreal complex conjugate pairs cannot be realized by a `(2 * m + 1) × (2 * m + 1)` entrywise
   nonnegative centrosymmetric matrix.

## Main declarations

* `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff_map_star_eq`,
  `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq`,
  `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq_of_odd_or_dvd`,
  `Papers.arxiv_1902_09354.thm2_1_even_no_real_counterexample`: sharp characterization and
  repaired real centrosymmetric realization theorem with `6 × 6` counterexample.
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_real_nonneg`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_nonneg_re_im_eq_zero`: centrosymmetric
  nonnegative realization of nonnegative real spectra.
* `Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_strict`,
  `Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_pos`: centrosymmetric strictly
  positive realization via Hazel Perfect's matrix.
* `Papers.arxiv_1902_09354.not_isCentrosymNonnegSpectrum_one_real_odd_pairs`,
  `Papers.arxiv_1902_09354.not_isCentrosymNonnegSpectrum_one_real_odd_pairs_pos`: parity
  obstruction to nonnegative centrosymmetric realization for one real eigenvalue and an odd number
  of nonreal conjugate pairs.

## Source correspondence

Corresponds to Sections 2 and 3 (`main.tex:300–741`) of `main.tex`
(`arXiv:1902.09354v1`):
* Section 2, Theorem 2.1 (`main.tex:309–491`):
  `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff_map_star_eq`,
  `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq`,
  `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq_of_odd_or_dvd`,
  `Papers.arxiv_1902_09354.thm2_1_even_no_real_counterexample`.
* Section 3, Theorem 3.1 (, `main.tex:505–568`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_real_nonneg`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_nonneg_re_im_eq_zero`.
* Section 3, Theorem 3.2 (`main.tex:586–702`):
  `Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_strict`,
  `Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_pos`.
* Section 3, Theorem 3.3 (, `main.tex:707–741`):
  `Papers.arxiv_1902_09354.not_isCentrosymNonnegSpectrum_one_real_odd_pairs`,
  `Papers.arxiv_1902_09354.not_isCentrosymNonnegSpectrum_one_real_odd_pairs_pos`.

## Formalization Notes

* Theorem 2.1 (`main.tex:309, 384–388`, `arXiv:1902.09354v1`): the paper states that any
  conjugate-symmetric list `Λ` of size `n ≥ 3` is realizable by an `n × n` real centrosymmetric
  matrix, and in Case 1 (`main.tex:384–388`, `n = 2 * m` with `Odd m` and `r` real eigenvalues)
  assigns `(r + 2) / 2` real eigenvalues to `Λ₁` and `(r - 2) / 2` to `Λ₂`. When `r = 0` and
  `Odd m` (so `n = 2 * m` with `Odd m`, e.g. `n = 6`), `(r - 2) / 2 = -1 < 0`, and in fact no
  realization exists because `A + J B` is a real `m × m` matrix of odd order `m` and must have at
  least one real eigenvalue (`Papers.arxiv_1902_09354.thm2_1_even_no_real_counterexample`). The
  sharp condition `∀ k, n = 2 * k → Odd k → ∃ z ∈ Λ, z.im = 0` is proved necessary and sufficient
  for all `n : ℕ` in `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff_map_star_eq`.
-/

@[expose] public section

open Matrix Polynomial Papers.arxiv_1902_09354

/-! ### 1. Conjugate-symmetric multisets and block-matrix helpers -/

section Helpers

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

private lemma roots_map_star_of_map_ofReal {p : ℝ[X]} (hp : p ≠ 0) :
    (p.map Complex.ofRealHom).roots.map star = (p.map Complex.ofRealHom).roots := by
  let q : ℂ[X] := p.map Complex.ofRealHom
  have hq0 : q ≠ 0 := fun h ↦ hp (Polynomial.map_injective Complex.ofRealHom
    Complex.ofReal_injective (by simpa [q] using h))
  have hqsplit : q = Polynomial.C q.leadingCoeff *
      (q.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  have hmap_self : q.map (starRingEnd ℂ) = q := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  have hmap_prod : (q.map (starRingEnd ℂ)).roots = q.roots.map star := by
    conv_lhs => rw [hqsplit]
    have hl0 : (starRingEnd ℂ) q.leadingCoeff ≠ 0 := by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hq0]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hprod_eq : (q.roots.map ((Polynomial.map (starRingEnd ℂ)) ∘
        fun a ↦ Polynomial.X - Polynomial.C a)).prod =
        ((q.roots.map star).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun a _ ↦ by simp [RCLike.star_def]
    rw [hprod_eq, Polynomial.roots_C_mul _ hl0, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← hmap_prod, hmap_self]

private lemma charpoly_map_ofReal_roots_map_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly.roots.map star = (M.map Complex.ofReal).charpoly.roots := by
  rw [charpoly_map_ofReal]
  exact roots_map_star_of_map_ofReal (charpoly_monic M).ne_zero

private lemma multiset_cons_eq_cons_cancel {α : Type*} {a : α} {s t : Multiset α}
    (h : a ::ₘ s = a ::ₘ t) : s = t := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add] at h
  exact add_left_cancel h

private lemma exists_conj_decomp (S : Multiset ℂ) (hstar : S.map star = S) :
    ∃ (Lreal : List ℝ) (Lcplx : List (ℝ × ℝ)),
      (∀ p ∈ Lcplx, p.2 ≠ 0) ∧
      Lreal.length + 2 * Lcplx.length = S.card ∧
      S = (Lreal.map Complex.ofReal : Multiset ℂ) +
        (Lcplx.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
          (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hS0 : S = 0
    · subst hS0
      exact ⟨[], [], by simp, by simpa using hn, by simp⟩
    · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hS0
      by_cases him : z.im = 0
      · have hstar_z : star z = z := Complex.ext (by simp) (by simp [him])
        let S' := S.erase z
        have hS_eq : S = z ::ₘ S' := (Multiset.cons_erase hz).symm
        have hS'star : S'.map star = S' := multiset_cons_eq_cons_cancel (by
          calc z ::ₘ S'.map star = star z ::ₘ S'.map star := by rw [hstar_z]
            _ = (z ::ₘ S').map star := (Multiset.map_cons star z S').symm
            _ = z ::ₘ S' := by rw [← hS_eq, hstar, hS_eq])
        obtain ⟨Lreal, Lcplx, hLp, hlen, hdecomp⟩ :=
          ih S'.card (hn ▸ Multiset.card_erase_lt_of_mem hz) S' hS'star rfl
        have hz_ofReal : (z.re : ℂ) = z := Complex.ext rfl him.symm
        refine ⟨z.re :: Lreal, Lcplx, hLp, ?_, ?_⟩
        · have hcardS : S.card = S'.card + 1 := by rw [hS_eq, Multiset.card_cons]
          simp only [List.length_cons]
          omega
        · rw [List.map_cons, show ((z.re : ℂ) :: Lreal.map Complex.ofReal : Multiset ℂ) =
            (z.re : ℂ) ::ₘ (Lreal.map Complex.ofReal : Multiset ℂ) from rfl,
            hz_ofReal, Multiset.cons_add, ← hdecomp, ← hS_eq]
      · have hstar_mem : star z ∈ S := hstar ▸ Multiset.mem_map_of_mem star hz
        have hne : star z ≠ z := fun heq ↦ him (by
          have him_eq := congrArg Complex.im heq
          simp only [Complex.star_def, Complex.conj_im] at him_eq
          linarith)
        let S' := (S.erase z).erase (star z)
        have hS_eq : S = z ::ₘ star z ::ₘ S' := by
          rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne).mpr hstar_mem),
            Multiset.cons_erase hz]
        have hS'star : S'.map star = S' :=
          multiset_cons_eq_cons_cancel (multiset_cons_eq_cons_cancel (by
            have hsw := Multiset.cons_swap z (star z) (S'.map star)
            calc z ::ₘ star z ::ₘ S'.map star = star z ::ₘ z ::ₘ S'.map star := hsw
              _ = star z ::ₘ star (star z) ::ₘ S'.map star := by rw [star_star]
              _ = (z ::ₘ star z ::ₘ S').map star := by simp only [Multiset.map_cons]
              _ = z ::ₘ star z ::ₘ S' := by rw [← hS_eq, hstar, hS_eq]))
        have hcard' : S'.card < m := by
          have h1 : S.card = S'.card + 2 := by rw [hS_eq]; simp
          omega
        obtain ⟨Lreal, Lcplx, hLp, hlen, hdecomp⟩ := ih S'.card hcard' S' hS'star rfl
        have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
        have hstar_eq : (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z :=
          Complex.ext (by simp) (by simp)
        have hpair : (([z, star z] : List ℂ) : Multiset ℂ) = z ::ₘ star z ::ₘ 0 := rfl
        refine ⟨Lreal, (z.re, z.im) :: Lcplx, fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ h ▸ him) (hLp p), ?_, ?_⟩
        · have hcardS : S.card = S'.card + 2 := by rw [hS_eq]; simp
          simp only [List.length_cons]
          omega
        · rw [List.flatMap_cons, ← Multiset.coe_add, hz_eq, hstar_eq, hS_eq, hdecomp, hpair]
          simp only [← Multiset.singleton_add]
          abel

private lemma countP_im_eq_zero_map_ofReal (L : List ℝ) :
    Multiset.countP (fun z : ℂ ↦ z.im = 0) (L.map Complex.ofReal : Multiset ℂ) = L.length := by
  classical
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, show ((a : ℂ) :: t.map Complex.ofReal : Multiset ℂ) =
      (a : ℂ) ::ₘ (t.map Complex.ofReal : Multiset ℂ) from rfl,
      Multiset.countP_cons_of_pos _ (by simp), List.length_cons, ih]

private lemma countP_im_eq_zero_conj_pairs (L : List (ℝ × ℝ)) (hL : ∀ p ∈ L, p.2 ≠ 0) :
    Multiset.countP (fun z : ℂ ↦ z.im = 0)
      (L.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) = 0 := by
  classical
  induction L with
  | nil => simp
  | cons p t ih =>
    have hp2 : p.2 ≠ 0 := hL p (List.mem_cons_self ..)
    have hpair : (([(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I] : List ℂ) : Multiset ℂ) =
        ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ::ₘ
          ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I) ::ₘ 0 := rfl
    rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.countP_add, hpair,
      Multiset.countP_cons_of_neg _ (by simp [hp2]),
      Multiset.countP_cons_of_neg _ (by simp [hp2]), Multiset.countP_zero, zero_add,
      ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)]

private lemma countP_im_eq_zero_mod_two {S : Multiset ℂ} (hstar : S.map star = S) :
    Multiset.countP (fun z : ℂ ↦ z.im = 0) S % 2 = S.card % 2 := by
  classical
  obtain ⟨Lreal, Lcplx, hLp, hlen, hdecomp⟩ := exists_conj_decomp S hstar
  conv_lhs => rw [hdecomp]
  rw [Multiset.countP_add, countP_im_eq_zero_map_ofReal,
    countP_im_eq_zero_conj_pairs Lcplx hLp, add_zero, ← hlen]
  omega

private lemma exists_im_eq_zero_of_map_star_of_odd_card {S : Multiset ℂ}
    (hstar : S.map star = S) (hodd : Odd S.card) : ∃ z ∈ S, z.im = 0 := by
  classical
  have hmod := countP_im_eq_zero_mod_two hstar
  have h1 : S.card % 2 = 1 := Nat.odd_iff.mp hodd
  have hpos : 0 < Multiset.countP (fun z : ℂ ↦ z.im = 0) S := by omega
  exact Multiset.countP_pos.mp hpos

private def rotBlock (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.1
    | 0, 1 => -p.2
    | 1, 0 => p.2
    | 1, 1 => p.1

private lemma charpoly_rotBlock_map_ofReal (p : ℝ × ℝ) :
    ((rotBlock p).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        (Polynomial.X - Polynomial.C ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)) := by
  rw [charpoly_fin_two]
  have htr : ((rotBlock p).map Complex.ofReal).trace = 2 * (p.1 : ℂ) := by
    simp [rotBlock, trace, Fin.sum_univ_two]
    ring
  have hdet : ((rotBlock p).map Complex.ofReal).det = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
    simp [rotBlock, det_fin_two]
    ring
  have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [htr, hdet, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_pow, map_ofNat,
    Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
  calc
    Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
        (Polynomial.C (p.1 : ℂ) ^ 2 + Polynomial.C (p.2 : ℂ) ^ 2)
      = Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
          (Polynomial.C (p.1 : ℂ) ^ 2 - Polynomial.C (p.2 : ℂ) ^ 2 * (-1)) := by ring
    _ = _ := by rw [← hI2]; ring

private lemma charpoly_blockDiagonal {o n R : Type*} [Fintype o] [DecidableEq o] [Fintype n]
    [DecidableEq n] [CommRing R] (M : o → Matrix n n R) :
    (blockDiagonal M).charpoly = ∏ j : o, (M j).charpoly := by
  have hcm : (blockDiagonal M).charmatrix = blockDiagonal fun j ↦ (M j).charmatrix := by
    ext ⟨a, j⟩ ⟨b, k⟩
    by_cases hjk : j = k
    · subst hjk
      by_cases hab : a = b <;> simp [charmatrix, diagonal, blockDiagonal_apply, hab]
    · simp [charmatrix, diagonal, blockDiagonal_apply, hjk]
  rw [charpoly, hcm, det_blockDiagonal]
  rfl

private lemma multiset_bind_eq_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    s.val.bind f = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.cons_bind,
      Finset.sum_insert ha, ih]

private lemma sum_fin_get_singleton (L : List ℝ) :
    (∑ i : Fin L.length, ({(L.get i : ℂ)} : Multiset ℂ)) =
      (L.map Complex.ofReal : Multiset ℂ) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), ({((a :: t).get i : ℂ)} : Multiset ℂ)) = _
    rw [Fin.sum_univ_succ]
    have h0 : ({((a :: t).get 0 : ℂ)} : Multiset ℂ) = {(a : ℂ)} := rfl
    have hs : ∀ i : Fin t.length,
        ({((a :: t).get i.succ : ℂ)} : Multiset ℂ) = {(t.get i : ℂ)} := fun _ ↦ rfl
    simp_rw [h0, hs, ih, List.map_cons]
    exact (Multiset.singleton_add (a : ℂ) (t.map Complex.ofReal : Multiset ℂ)).symm.trans rfl

private lemma sum_fin_get_pairs (L : List (ℝ × ℝ)) :
    (∑ j : Fin L.length, ({((L.get j).1 : ℂ) + ((L.get j).2 : ℂ) * Complex.I,
      ((L.get j).1 : ℂ) - ((L.get j).2 : ℂ) * Complex.I} : Multiset ℂ)) =
      (L.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) := by
  induction L with
  | nil => simp
  | cons p t ih =>
    change (∑ j : Fin (t.length + 1),
      ({(((p :: t).get j).1 : ℂ) + (((p :: t).get j).2 : ℂ) * Complex.I,
        (((p :: t).get j).1 : ℂ) - (((p :: t).get j).2 : ℂ) * Complex.I} : Multiset ℂ)) = _
    rw [Fin.sum_univ_succ]
    have h0 : ({(((p :: t).get 0).1 : ℂ) + (((p :: t).get 0).2 : ℂ) * Complex.I,
        (((p :: t).get 0).1 : ℂ) - (((p :: t).get 0).2 : ℂ) * Complex.I} : Multiset ℂ) =
        ({(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, (p.1 : ℂ) - (p.2 : ℂ) * Complex.I} : Multiset ℂ) :=
      rfl
    have hs : ∀ j : Fin t.length,
        ({(((p :: t).get j.succ).1 : ℂ) + (((p :: t).get j.succ).2 : ℂ) * Complex.I,
          (((p :: t).get j.succ).1 : ℂ) - (((p :: t).get j.succ).2 : ℂ) * Complex.I} :
          Multiset ℂ) =
        ({((t.get j).1 : ℂ) + ((t.get j).2 : ℂ) * Complex.I,
          ((t.get j).1 : ℂ) - ((t.get j).2 : ℂ) * Complex.I} : Multiset ℂ) := fun _ ↦ rfl
    simp_rw [h0, hs, ih, List.flatMap_cons, ← Multiset.coe_add]
    rfl

private noncomputable def realCplxMatrix {r s k : ℕ} (hk : r + 2 * s = k)
    (rv : Fin r → ℝ) (pv : Fin s → ℝ × ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let e : Fin r ⊕ (Fin 2 × Fin s) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod, hk])
  (fromBlocks (diagonal rv) 0 0 (blockDiagonal fun j ↦ rotBlock (pv j))).reindex e e

private lemma charpoly_roots_realCplxMatrix {r s k : ℕ} (hk : r + 2 * s = k)
    (rv : Fin r → ℝ) (pv : Fin s → ℝ × ℝ) :
    ((realCplxMatrix hk rv pv).map Complex.ofReal).charpoly.roots =
      (∑ i : Fin r, ({(rv i : ℂ)} : Multiset ℂ)) +
        ∑ j : Fin s, ({((pv j).1 : ℂ) + ((pv j).2 : ℂ) * Complex.I,
          ((pv j).1 : ℂ) - ((pv j).2 : ℂ) * Complex.I} : Multiset ℂ) := by
  let e : Fin r ⊕ (Fin 2 × Fin s) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod, hk])
  let M : Matrix (Fin r ⊕ (Fin 2 × Fin s)) (Fin r ⊕ (Fin 2 × Fin s)) ℝ :=
    fromBlocks (diagonal rv) 0 0 (blockDiagonal fun j ↦ rotBlock (pv j))
  have hre : (realCplxMatrix hk rv pv).map Complex.ofReal = (M.map Complex.ofReal).reindex e e := by
    ext i j
    rfl
  have hmap : M.map Complex.ofReal =
      fromBlocks (diagonal fun i ↦ (rv i : ℂ)) 0 0
        (blockDiagonal fun j ↦ (rotBlock (pv j)).map Complex.ofReal) := by
    ext (i | ⟨a, j⟩) (i' | ⟨b, j'⟩)
    · by_cases hii' : i = i' <;> simp [M, hii']
    · simp [M]
    · simp [M]
    · by_cases hjj' : j = j'
      · subst hjj'
        simp [M, blockDiagonal_apply]
      · simp [M, blockDiagonal_apply, hjj']
  rw [hre, charpoly_reindex, hmap, charpoly_fromBlocks_zero₁₂, charpoly_diagonal,
    charpoly_blockDiagonal]
  have hp1 : (∏ i : Fin r, (Polynomial.X - Polynomial.C (rv i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp2 : (∏ j : Fin s, ((rotBlock (pv j)).map Complex.ofReal).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (charpoly_monic _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_prod _ _ hp1,
    Polynomial.roots_prod _ _ hp2, multiset_bind_eq_finset_sum, multiset_bind_eq_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Polynomial.roots_X_sub_C _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [charpoly_rotBlock_map_ofReal, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [Multiset.insert_eq_cons]

private lemma list_real_cplx_roots_combine {Lreal : List ℝ} {Lcplx : List (ℝ × ℝ)}
    (L₁ L₂ : List ℝ) (P₁ P₂ : List (ℝ × ℝ))
    (hL : L₁ ++ L₂ = Lreal) (hP : P₁ ++ P₂ = Lcplx) :
    ((∑ i : Fin L₁.length, ({(L₁.get i : ℂ)} : Multiset ℂ)) +
        ∑ j : Fin P₁.length, ({((P₁.get j).1 : ℂ) + ((P₁.get j).2 : ℂ) * Complex.I,
          ((P₁.get j).1 : ℂ) - ((P₁.get j).2 : ℂ) * Complex.I} : Multiset ℂ)) +
      ((∑ i : Fin L₂.length, ({(L₂.get i : ℂ)} : Multiset ℂ)) +
        ∑ j : Fin P₂.length, ({((P₂.get j).1 : ℂ) + ((P₂.get j).2 : ℂ) * Complex.I,
          ((P₂.get j).1 : ℂ) - ((P₂.get j).2 : ℂ) * Complex.I} : Multiset ℂ)) =
      (Lreal.map Complex.ofReal : Multiset ℂ) +
        (Lcplx.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
          (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) := by
  rw [sum_fin_get_singleton, sum_fin_get_singleton, sum_fin_get_pairs, sum_fin_get_pairs]
  have hL' : ((L₁.map Complex.ofReal : Multiset ℂ) + (L₂.map Complex.ofReal : Multiset ℂ)) =
      (Lreal.map Complex.ofReal : Multiset ℂ) := by
    rw [← hL, List.map_append, ← Multiset.coe_add]
  have hP' : ((P₁.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
      (P₂.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ)) =
      (Lcplx.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) := by
    rw [← hP, List.flatMap_append, ← Multiset.coe_add]
  rw [← hL', ← hP']
  abel

private lemma isCentrosym_reindex_finCongr {m n : ℕ} (h : m = n)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsCentrosym) :
    (C.reindex (finCongr h) (finCongr h)).IsCentrosym := by
  rw [isCentrosym_iff] at hC ⊢
  intro i j
  have hrev : ∀ u : Fin n, ((finCongr h).symm u.rev) = ((finCongr h).symm u).rev := fun u ↦ by
    ext
    simp [Fin.val_rev]
    omega
  simp only [reindex_apply, submatrix_apply, hrev]
  exact hC _ _

private lemma isRealCentrosymSpectrum_congr {m n : ℕ} (h : m = n) {Λ : Multiset ℂ}
    (hspec : IsRealCentrosymSpectrum (n := m) Λ) : IsRealCentrosymSpectrum (n := n) Λ := by
  rw [isRealCentrosymSpectrum_iff] at hspec ⊢
  obtain ⟨C, hC, hroots⟩ := hspec
  refine ⟨C.reindex (finCongr h) (finCongr h), isCentrosym_reindex_finCongr h hC, ?_⟩
  have hmap : (C.reindex (finCongr h) (finCongr h)).map Complex.ofReal =
      (C.map Complex.ofReal).reindex (finCongr h) (finCongr h) := by
    ext i j
    simp
  rw [hmap, charpoly_reindex, hroots]

private lemma half_add_exchange_mul_sub {k : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin k) ℝ) :
    let A := (1 / 2 : ℝ) • (M₁ + M₂)
    let B := (1 / 2 : ℝ) • (exchangeMatrix k ℝ * (M₁ - M₂))
    A + exchangeMatrix k ℝ * B = M₁ ∧ A - exchangeMatrix k ℝ * B = M₂ := by
  intro A B
  have hJ : exchangeMatrix k ℝ * B = (1 / 2 : ℝ) • (M₁ - M₂) := by
    rw [show B = (1 / 2 : ℝ) • (exchangeMatrix k ℝ * (M₁ - M₂)) from rfl,
      Matrix.mul_smul, ← Matrix.mul_assoc, exchangeMatrix_mul_exchangeMatrix, Matrix.one_mul]
  constructor
  · rw [hJ, show A = (1 / 2 : ℝ) • (M₁ + M₂) from rfl, smul_add, smul_sub,
      add_add_sub_cancel, ← add_smul]
    norm_num
  · rw [hJ, show A = (1 / 2 : ℝ) • (M₁ + M₂) from rfl, smul_add, smul_sub,
      add_sub_sub_cancel, ← add_smul]
    norm_num

private lemma exists_centrosymEvenBlock_of_pair {k : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ,
      C.IsCentrosym ∧
        (C.map Complex.ofReal).charpoly.roots =
          (M₁.map Complex.ofReal).charpoly.roots + (M₂.map Complex.ofReal).charpoly.roots := by
  let A := (1 / 2 : ℝ) • (M₁ + M₂)
  let B := (1 / 2 : ℝ) • (exchangeMatrix k ℝ * (M₁ - M₂))
  obtain ⟨hplus, hminus⟩ := half_add_exchange_mul_sub M₁ M₂
  refine ⟨centrosymEvenBlock A B, isCentrosym_centrosymEvenBlock A B, ?_⟩
  have hm₁ : (M₁.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  have hm₂ : (M₂.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  rw [charpoly_map_ofReal, charpoly_centrosymEvenBlock, hplus, hminus, Polynomial.map_mul,
    Polynomial.roots_mul, ← charpoly_map_ofReal, ← charpoly_map_ofReal]
  rw [← charpoly_map_ofReal, ← charpoly_map_ofReal]
  exact mul_ne_zero hm₁ hm₂

private def twoEquivOneSumOne : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
  invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv := fun i ↦ by fin_cases i <;> rfl
  right_inv := fun s ↦ by rcases s with a | a <;> fin_cases a <;> rfl

private lemma prod_X_sub_C_roots {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  have hprod : (∏ i : ι, (Polynomial.X - Polynomial.C (f i))) =
      ((Finset.univ.val.map f).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

end Helpers

/-! ### 2. Real centrosymmetric realization (Theorem 2.1) -/

section RealCentrosym

/-- **Sharp characterization of real centrosymmetric spectra** for all `n : ℕ`: a multiset
`Λ : Multiset ℂ` of cardinality `n` is the spectrum of an `n × n` real centrosymmetric matrix if
and only if `Λ` is closed under complex conjugation and contains at least one real eigenvalue
whenever `n = 2 * k` with `Odd k`. -/
theorem Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff_map_star_eq {n : ℕ}
    {Λ : Multiset ℂ} (hcard : Λ.card = n) :
    Papers.arxiv_1902_09354.IsRealCentrosymSpectrum (n := n) Λ ↔
      Λ.map star = Λ ∧ ∀ k : ℕ, n = 2 * k → Odd k → ∃ z ∈ Λ, z.im = 0 := by
  constructor
  · intro h
    rw [isRealCentrosymSpectrum_iff] at h
    obtain ⟨C, hC, hroots⟩ := h
    refine ⟨?_, fun k hk hkodd ↦ ?_⟩
    · rw [← hroots]
      exact charpoly_map_ofReal_roots_map_star C
    · let C' : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
        C.reindex (finCongr hk) (finCongr hk)
      have hC' : C'.IsCentrosym := isCentrosym_reindex_finCongr hk hC
      obtain ⟨A, B, hC'eq, -⟩ := centrosym_block_even hC'
      have hchar : (C'.map Complex.ofReal).charpoly =
          ((A + exchangeMatrix k ℝ * B).map Complex.ofReal).charpoly *
            ((A - exchangeMatrix k ℝ * B).map Complex.ofReal).charpoly := by
        rw [charpoly_map_ofReal, hC'eq, charpoly_centrosymEvenBlock, Polynomial.map_mul,
          ← charpoly_map_ofReal, ← charpoly_map_ofReal]
      have hΛ_eq : Λ =
          ((A + exchangeMatrix k ℝ * B).map Complex.ofReal).charpoly.roots +
            ((A - exchangeMatrix k ℝ * B).map Complex.ofReal).charpoly.roots := by
        have hre : (C'.map Complex.ofReal).charpoly = (C.map Complex.ofReal).charpoly := by
          have hcm : C'.map Complex.ofReal = (C.map Complex.ofReal).reindex
              (finCongr hk) (finCongr hk) := by
            ext i j
            simp [C']
          rw [hcm, charpoly_reindex]
        have hm₁ : ((A + exchangeMatrix k ℝ * B).map Complex.ofReal).charpoly ≠ 0 :=
          (charpoly_monic _).ne_zero
        have hm₂ : ((A - exchangeMatrix k ℝ * B).map Complex.ofReal).charpoly ≠ 0 :=
          (charpoly_monic _).ne_zero
        rw [← hroots, ← hre, hchar, Polynomial.roots_mul (mul_ne_zero hm₁ hm₂)]
      let S₁ := ((A + exchangeMatrix k ℝ * B).map Complex.ofReal).charpoly.roots
      have hS₁card : S₁.card = k := by
        rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
      obtain ⟨z, hzS₁, hzim⟩ := exists_im_eq_zero_of_map_star_of_odd_card
        (charpoly_map_ofReal_roots_map_star (A + exchangeMatrix k ℝ * B)) (hS₁card.symm ▸ hkodd)
      exact ⟨z, hΛ_eq ▸ Multiset.mem_add.mpr (Or.inl hzS₁), hzim⟩
  · rintro ⟨hstar, hreal⟩
    obtain ⟨Lreal, Lcplx, hLp, hlen, hdecomp⟩ := exists_conj_decomp Λ hstar
    have hsum : Lreal.length + 2 * Lcplx.length = n := hlen.trans hcard
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have hp_even : Even Lreal.length := Nat.even_iff.mpr (by omega)
      obtain ⟨q, hq⟩ := hp_even
      rcases Nat.even_or_odd' Lcplx.length with ⟨s, hc | hc⟩
      · have hLlen : Lreal.length = q + q := by omega
        have hClen : Lcplx.length = s + s := by omega
        have hk_eq : k = q + 2 * s := by omega
        let L₁ := Lreal.take q
        let L₂ := Lreal.drop q
        let P₁ := Lcplx.take s
        let P₂ := Lcplx.drop s
        have hL₁ : L₁.length = q := List.length_take_of_le (by omega)
        have hL₂ : L₂.length = q := by simp [L₂, List.length_drop, hLlen]
        have hP₁ : P₁.length = s := List.length_take_of_le (by omega)
        have hP₂ : P₂.length = s := by simp [P₂, List.length_drop, hClen]
        let M₁ := realCplxMatrix (show L₁.length + 2 * P₁.length = k by omega) L₁.get P₁.get
        let M₂ := realCplxMatrix (show L₂.length + 2 * P₂.length = k by omega) L₂.get P₂.get
        obtain ⟨C, hC, hCroots⟩ := exists_centrosymEvenBlock_of_pair M₁ M₂
        refine isRealCentrosymSpectrum_congr hk.symm ?_
        rw [isRealCentrosymSpectrum_iff]
        refine ⟨C, hC, ?_⟩
        rw [hCroots, charpoly_roots_realCplxMatrix, charpoly_roots_realCplxMatrix,
          list_real_cplx_roots_combine L₁ L₂ P₁ P₂ (List.take_append_drop q Lreal)
            (List.take_append_drop s Lcplx), ← hdecomp]
      · have hqpos : 1 ≤ q := by
          by_contra hq0
          have hqzero : q = 0 := by omega
          have hkodd : Odd k := ⟨s, by omega⟩
          obtain ⟨z, hzΛ, hzim⟩ := hreal k hk hkodd
          rw [hdecomp, show Lreal = [] from List.eq_nil_of_length_eq_zero (by omega)] at hzΛ
          simp only [List.map_nil, Multiset.coe_nil, zero_add, Multiset.mem_coe,
            List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hzΛ
          obtain ⟨p, hp, hz_eq⟩ := hzΛ
          rcases hz_eq with rfl | rfl
          · exact hLp p hp (by simpa using hzim)
          · exact hLp p hp (by simpa using hzim)
        have hk_eq : k = q + (2 * s + 1) := by omega
        let L₁ := Lreal.take (q + 1)
        let L₂ := Lreal.drop (q + 1)
        let P₁ := Lcplx.take s
        let P₂ := Lcplx.drop s
        have hL₁ : L₁.length = q + 1 := List.length_take_of_le (by omega)
        have hL₂ : L₂.length = q - 1 := by simp [L₂, List.length_drop]; omega
        have hP₁ : P₁.length = s := List.length_take_of_le (by omega)
        have hP₂ : P₂.length = s + 1 := by simp [P₂, List.length_drop, hc]; omega
        let M₁ := realCplxMatrix (show L₁.length + 2 * P₁.length = k by omega) L₁.get P₁.get
        let M₂ := realCplxMatrix (show L₂.length + 2 * P₂.length = k by omega) L₂.get P₂.get
        obtain ⟨C, hC, hCroots⟩ := exists_centrosymEvenBlock_of_pair M₁ M₂
        refine isRealCentrosymSpectrum_congr hk.symm ?_
        rw [isRealCentrosymSpectrum_iff]
        refine ⟨C, hC, ?_⟩
        rw [hCroots, charpoly_roots_realCplxMatrix, charpoly_roots_realCplxMatrix,
          list_real_cplx_roots_combine L₁ L₂ P₁ P₂ (List.take_append_drop (q + 1) Lreal)
            (List.take_append_drop s Lcplx), ← hdecomp]
    · have hp_odd : Odd Lreal.length := by
        rw [Nat.odd_iff]
        omega
      obtain ⟨q, hq⟩ := hp_odd
      rcases Nat.even_or_odd' Lcplx.length with ⟨s, hc | hc⟩
      · have hk_eq : k = q + 2 * s := by omega
        cases Lreal with
        | nil => simp at hq
        | cons c₀ Lrest =>
          have hLrest : Lrest.length = 2 * q := by simp at hq; omega
          let L₁ := Lrest.take q
          let L₂ := Lrest.drop q
          let P₁ := Lcplx.take s
          let P₂ := Lcplx.drop s
          have hL₁ : L₁.length = q := List.length_take_of_le (by omega)
          have hL₂ : L₂.length = q := by simp only [L₂, List.length_drop, hLrest]; omega
          have hP₁ : P₁.length = s := List.length_take_of_le (by omega)
          have hP₂ : P₂.length = s := by simp only [P₂, List.length_drop, hc]; omega
          let M₁ := realCplxMatrix (show L₁.length + 2 * P₁.length = k by omega) L₁.get P₁.get
          let M₂ := realCplxMatrix (show L₂.length + 2 * P₂.length = k by omega) L₂.get P₂.get
          let A := (1 / 2 : ℝ) • (M₁ + M₂)
          let B := (1 / 2 : ℝ) • (exchangeMatrix k ℝ * (M₁ - M₂))
          obtain ⟨hplus, hminus⟩ := half_add_exchange_mul_sub M₁ M₂
          let C := centrosymOddBlock A B 0 0 c₀
          refine isRealCentrosymSpectrum_congr hk.symm ?_
          rw [isRealCentrosymSpectrum_iff]
          refine ⟨C, isCentrosym_centrosymOddBlock A B 0 0 c₀, ?_⟩
          have hborder : centrosymOddBorderLeft A B 0 0 c₀ =
              (fromBlocks (of fun _ _ : Fin 1 ↦ c₀) 0 0 M₁).reindex
                (finOneSumFinEquiv k) (finOneSumFinEquiv k) := by
            ext u v
            obtain ⟨u, rfl⟩ := (finOneSumFinEquiv k).surjective u
            obtain ⟨v, rfl⟩ := (finOneSumFinEquiv k).surjective v
            rcases u with a | i <;> rcases v with b | j
            · simp
            · simp
            · simp
            · rw [centrosymOddBorderLeft_apply_inr_inr, hplus]
              simp
          have hchar : C.charpoly =
              (Polynomial.X - Polynomial.C c₀) * M₁.charpoly * M₂.charpoly := by
            rw [charpoly_centrosymOddBlock_left, hborder, charpoly_reindex,
              charpoly_fromBlocks_zero₁₂, hminus]
            have h1 : (of fun _ _ : Fin 1 ↦ c₀).charpoly = Polynomial.X - Polynomial.C c₀ := by
              rw [charpoly, charmatrix, det_unique]
              simp
            rw [h1]
          have hCroots : (C.map Complex.ofReal).charpoly.roots =
              (c₀ : ℂ) ::ₘ ((M₁.map Complex.ofReal).charpoly.roots +
                (M₂.map Complex.ofReal).charpoly.roots) := by
            rw [charpoly_map_ofReal, hchar, Polynomial.map_mul, Polynomial.map_mul,
              Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
            have hm1 : (M₁.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
            have hm2 : (M₂.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
            have hm1' : M₁.charpoly.map Complex.ofRealHom ≠ 0 := by
              rwa [← charpoly_map_ofReal]
            have hm2' : M₂.charpoly.map Complex.ofRealHom ≠ 0 := by
              rwa [← charpoly_map_ofReal]
            rw [Polynomial.roots_mul (mul_ne_zero
              (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hm1') hm2'),
              Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hm1'),
              Polynomial.roots_X_sub_C, ← charpoly_map_ofReal, ← charpoly_map_ofReal,
              Multiset.singleton_add, Multiset.cons_add]
          rw [hCroots, charpoly_roots_realCplxMatrix, charpoly_roots_realCplxMatrix,
            list_real_cplx_roots_combine L₁ L₂ P₁ P₂ (List.take_append_drop q Lrest)
              (List.take_append_drop s Lcplx), ← Multiset.cons_add, hdecomp]
          rfl
      · cases Lcplx with
        | nil => simp at hc
        | cons p₀ Prest =>
          have hPrest : Prest.length = 2 * s := by simp at hc; omega
          let k' := q + 2 * s
          have hk'_succ : k = k' + 1 := by omega
          let L₁ := Lreal.take q
          let L₂ := Lreal.drop q
          let P₁ := Prest.take s
          let P₂ := Prest.drop s
          have hL₁ : L₁.length = q := List.length_take_of_le (by omega)
          have hL₂ : L₂.length = q + 1 := by simp [L₂, List.length_drop, hq]; omega
          have hP₁ : P₁.length = s := List.length_take_of_le (by omega)
          have hP₂ : P₂.length = s := by simp only [P₂, List.length_drop, hPrest]; omega
          let M₁_rest := realCplxMatrix (show L₁.length + 2 * P₁.length = k' by omega)
            L₁.get P₁.get
          let M₁ : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ :=
            (fromBlocks (of fun _ _ : Fin 1 ↦ p₀.1) 0 0 M₁_rest).reindex
              (finOneSumFinEquiv k') (finOneSumFinEquiv k')
          let M₂ := realCplxMatrix (show L₂.length + 2 * P₂.length = k' + 1 by omega)
            L₂.get P₂.get
          let A := (1 / 2 : ℝ) • (M₁ + M₂)
          let B := (1 / 2 : ℝ) • (exchangeMatrix (k' + 1) ℝ * (M₁ - M₂))
          let x : Fin (k' + 1) → ℝ :=
            (Sum.elim (fun _ : Fin 1 ↦ p₀.2 / Real.sqrt 2) (fun _ : Fin k' ↦ 0)) ∘
              (finOneSumFinEquiv k').symm
          let y : Fin (k' + 1) → ℝ :=
            (Sum.elim (fun _ : Fin 1 ↦ -p₀.2 / Real.sqrt 2) (fun _ : Fin k' ↦ 0)) ∘
              (finOneSumFinEquiv k').symm
          obtain ⟨hplus, hminus⟩ := half_add_exchange_mul_sub M₁ M₂
          let C := centrosymOddBlock A B x y p₀.1
          refine isRealCentrosymSpectrum_congr (by omega : 2 * (k' + 1) + 1 = n) ?_
          rw [isRealCentrosymSpectrum_iff]
          refine ⟨C, isCentrosym_centrosymOddBlock A B x y p₀.1, ?_⟩
          let E : Fin 2 ⊕ Fin k' ≃ Fin (k' + 1 + 1) :=
            (twoEquivOneSumOne.sumCongr (Equiv.refl (Fin k'))).trans
              ((Equiv.sumAssoc (Fin 1) (Fin 1) (Fin k')).trans
                ((Equiv.sumCongr (Equiv.refl (Fin 1)) (finOneSumFinEquiv k')).trans
                  (finOneSumFinEquiv (k' + 1))))
          have hE0 : E (Sum.inl 0) = finOneSumFinEquiv (k' + 1) (Sum.inl 0) := rfl
          have hE1 : E (Sum.inl 1) =
              finOneSumFinEquiv (k' + 1) (Sum.inr (finOneSumFinEquiv k' (Sum.inl 0))) := rfl
          have hEi : ∀ i : Fin k', E (Sum.inr i) =
              finOneSumFinEquiv (k' + 1) (Sum.inr (finOneSumFinEquiv k' (Sum.inr i))) := fun _ ↦ rfl
          have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h_two : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
          have hborder : (centrosymOddBorderLeft A B x y p₀.1).reindex E.symm E.symm =
              fromBlocks (rotBlock p₀) 0 0 M₁_rest := by
            ext u v
            change centrosymOddBorderLeft A B x y p₀.1 (E u) (E v) = _
            rcases u with a | i <;> rcases v with b | j
            · rcases h_two a with rfl | rfl <;> rcases h_two b with rfl | rfl
              · rw [hE0, centrosymOddBorderLeft_apply_inl_inl]
                rfl
              · rw [hE0, hE1, centrosymOddBorderLeft_apply_inl_inr]
                simp [y, rotBlock, mul_div_cancel₀ _ hsqrt]
              · rw [hE1, hE0, centrosymOddBorderLeft_apply_inr_inl]
                simp [x, rotBlock, mul_div_cancel₀ _ hsqrt]
              · rw [hE1, centrosymOddBorderLeft_apply_inr_inr, hplus]
                simp [M₁, rotBlock]
            · rcases h_two a with rfl | rfl
              · rw [hE0, hEi, centrosymOddBorderLeft_apply_inl_inr]
                simp [y]
              · rw [hE1, hEi, centrosymOddBorderLeft_apply_inr_inr, hplus]
                simp [M₁]
            · rcases h_two b with rfl | rfl
              · rw [hEi, hE0, centrosymOddBorderLeft_apply_inr_inl]
                simp [x]
              · rw [hEi, hE1, centrosymOddBorderLeft_apply_inr_inr, hplus]
                simp [M₁]
            · rw [hEi, hEi, centrosymOddBorderLeft_apply_inr_inr, hplus]
              simp [M₁]
          have hchar : C.charpoly =
              (rotBlock p₀).charpoly * M₁_rest.charpoly * M₂.charpoly := by
            rw [charpoly_centrosymOddBlock_left, hminus, ← charpoly_reindex E.symm, hborder,
              charpoly_fromBlocks_zero₁₂]
          have hCroots : (C.map Complex.ofReal).charpoly.roots =
              ((rotBlock p₀).map Complex.ofReal).charpoly.roots +
                (M₁_rest.map Complex.ofReal).charpoly.roots +
                (M₂.map Complex.ofReal).charpoly.roots := by
            rw [charpoly_map_ofReal, hchar, Polynomial.map_mul, Polynomial.map_mul,
              ← charpoly_map_ofReal, ← charpoly_map_ofReal, ← charpoly_map_ofReal]
            have hm0 : ((rotBlock p₀).map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
            have hm1 : (M₁_rest.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
            have hm2 : (M₂.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
            rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hm0 hm1) hm2),
              Polynomial.roots_mul (mul_ne_zero hm0 hm1)]
          rw [hCroots, charpoly_rotBlock_map_ofReal,
            Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
              (Polynomial.X_sub_C_ne_zero _)),
            Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
            charpoly_roots_realCplxMatrix, charpoly_roots_realCplxMatrix,
            sum_fin_get_singleton, sum_fin_get_singleton, sum_fin_get_pairs, sum_fin_get_pairs]
          have hpair0 : ({(p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I} +
              {(p₀.1 : ℂ) - (p₀.2 : ℂ) * Complex.I} : Multiset ℂ) =
              ([(p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I,
                (p₀.1 : ℂ) - (p₀.2 : ℂ) * Complex.I] : Multiset ℂ) := rfl
          have hL' : ((L₁.map Complex.ofReal : Multiset ℂ) + (L₂.map Complex.ofReal : Multiset ℂ)) =
              (Lreal.map Complex.ofReal : Multiset ℂ) := by
            rw [← List.take_append_drop q Lreal, List.map_append, ← Multiset.coe_add]
          have hP' : ((P₁.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
                (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
              (P₂.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
                (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ)) =
              (Prest.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
                (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) := by
            rw [← List.take_append_drop s Prest, List.flatMap_append, ← Multiset.coe_add]
          rw [hpair0, hdecomp, List.flatMap_cons, ← Multiset.coe_add, ← hL', ← hP']
          abel

/-- **Repaired real centrosymmetric realization theorem**: a conjugate-symmetric multiset `Λ` of
cardinality `n` is realizable by an `n × n` real centrosymmetric matrix whenever it contains at
least one real eigenvalue in the case `n = 2 * k` with `Odd k`. -/
theorem Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq {n : ℕ}
    {Λ : Multiset ℂ} (hcard : Λ.card = n) (hstar : Λ.map star = Λ)
    (hreal : ∀ k : ℕ, n = 2 * k → Odd k → ∃ z ∈ Λ, z.im = 0) :
    Papers.arxiv_1902_09354.IsRealCentrosymSpectrum (n := n) Λ :=
  (Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff_map_star_eq hcard).mpr ⟨hstar, hreal⟩

/-- **Unconditional real centrosymmetric realization for `Odd n` or `4 ∣ n`**: every
conjugate-symmetric multiset `Λ` of cardinality `n` is realizable by an `n × n` real
centrosymmetric matrix whenever `Odd n` or `4 ∣ n`. -/
theorem Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq_of_odd_or_dvd {n : ℕ}
    {Λ : Multiset ℂ} (hcard : Λ.card = n) (hstar : Λ.map star = Λ) (hn : Odd n ∨ 4 ∣ n) :
    Papers.arxiv_1902_09354.IsRealCentrosymSpectrum (n := n) Λ := by
  refine Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq hcard hstar
    fun k hk hkodd ↦ ?_
  exfalso
  rcases hn with hodd | hdvd
  · rw [hk] at hodd
    exact Nat.not_odd_iff_even.mpr (even_two_mul k) hodd
  · obtain ⟨t, ht⟩ := hdvd
    obtain ⟨s, hs⟩ := hkodd
    omega

/-- Concrete `6 × 6` counterexample showing that conjugate symmetry alone without a real eigenvalue
does not suffice for real centrosymmetric realizability in dimension `6 = 2 * 3`: `3 • {i, -i}` is
conjugate-symmetric of cardinality `6 ≥ 3` yet has no real centrosymmetric realization. -/
theorem Papers.arxiv_1902_09354.thm2_1_even_no_real_counterexample :
    let Λ : Multiset ℂ := 3 • ({Complex.I, -Complex.I} : Multiset ℂ)
    Λ.card = 6 ∧ 3 ≤ 6 ∧ Λ.map star = Λ ∧
      ¬ Papers.arxiv_1902_09354.IsRealCentrosymSpectrum (n := 6) Λ := by
  intro Λ
  have hcard : Λ.card = 6 := by simp [Λ]
  have hstar : Λ.map star = Λ := by
    simp only [Λ, Multiset.map_nsmul, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    congr 1
    rw [← Multiset.cons_zero Complex.I, ← Multiset.cons_zero (-Complex.I), Multiset.cons_swap]
  refine ⟨hcard, by decide, hstar, ?_⟩
  rw [Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff_map_star_eq hcard]
  intro ⟨_, hreal⟩
  obtain ⟨z, hz, hzim⟩ := hreal 3 (by norm_num) ⟨1, rfl⟩
  simp only [Λ, Multiset.mem_nsmul, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hz
  rcases hz.2 with rfl | rfl <;> norm_num at hzim

end RealCentrosym

/-! ### 3. Nonnegative centrosymmetric realization of real spectra (Theorem 3.1) -/

section NonnegReal

private lemma diagonal_add_exchange_mul_sub {m : ℕ} (d₁ d₂ : Fin m → ℝ) :
    let A := (1 / 2 : ℝ) • diagonal (fun i ↦ d₁ i + d₂ i)
    let B := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * diagonal (fun i ↦ d₁ i - d₂ i))
    A + exchangeMatrix m ℝ * B = diagonal d₁ ∧ A - exchangeMatrix m ℝ * B = diagonal d₂ := by
  intro A B
  obtain ⟨hp, hm⟩ := half_add_exchange_mul_sub (diagonal d₁) (diagonal d₂)
  have hA : A = (1 / 2 : ℝ) • (diagonal d₁ + diagonal d₂) := by
    ext i j
    by_cases hij : i = j <;> simp [A, hij]
  have hB : B = (1 / 2 : ℝ) • (exchangeMatrix m ℝ * (diagonal d₁ - diagonal d₂)) := by
    ext i j
    by_cases hij : i.rev = j <;> simp [B, hij]
  rw [← hA, ← hB] at hp hm
  exact ⟨hp, hm⟩

/-- Every finite nonincreasing sequence of `n` nonnegative real numbers is the spectrum of an
`n × n` entrywise nonnegative centrosymmetric real matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_real_nonneg {n : ℕ}
    (lam : Fin n → ℝ) (hanti : Antitone lam) (hnn : ∀ i, 0 ≤ lam i) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) := by
  rw [isCentrosymNonnegSpectrum_iff]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · let d₁ : Fin m → ℝ := fun i ↦ lam ⟨i.1, by omega⟩
    let d₂ : Fin m → ℝ := fun i ↦ lam ⟨m + i.1, by omega⟩
    let A := (1 / 2 : ℝ) • diagonal (fun i ↦ d₁ i + d₂ i)
    let B := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * diagonal (fun i ↦ d₁ i - d₂ i))
    have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [A, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
        exact mul_nonneg (by norm_num) (add_nonneg (hnn _) (hnn _))
      · simp [A, hij]
    have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
      simp only [B, Matrix.smul_apply, smul_eq_mul, exchangeMatrix_mul_apply]
      by_cases hij : i.rev = j
      · subst hij
        simp only [diagonal_apply_eq]
        have hle : d₂ i.rev ≤ d₁ i.rev := hanti (by change i.rev.1 ≤ m + i.rev.1; omega)
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hle)
      · simp [hij]
    obtain ⟨hplus, hminus⟩ := diagonal_add_exchange_mul_sub d₁ d₂
    refine ⟨centrosymEvenBlock A B, isCentrosym_centrosymEvenBlock A B,
      (centrosymEvenBlock_nonneg_iff A B).mpr ⟨hAnn, hBnn⟩, ?_⟩
    have hchar : (centrosymEvenBlock A B).charpoly =
        ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (lam i)) := by
      rw [charpoly_centrosymEvenBlock, hplus, hminus, charpoly_diagonal, charpoly_diagonal]
      let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := centrosymEvenEquiv m
      have hprod : (∏ x : Fin m ⊕ Fin m, (Polynomial.X - Polynomial.C (Sum.elim d₁ d₂ x))) =
          ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (lam i)) :=
        Fintype.prod_equiv e
          (fun x ↦ Polynomial.X - Polynomial.C (Sum.elim d₁ d₂ x))
          (fun i ↦ Polynomial.X - Polynomial.C (lam i)) fun x ↦ by
            rcases x with i | i
            · dsimp only [Sum.elim_inl, d₁]
              exact congrArg (fun t ↦ Polynomial.X - Polynomial.C (lam t))
                (Fin.ext (by simp [e, centrosymEvenEquiv_inl]))
            · dsimp only [Sum.elim_inr, d₂]
              exact congrArg (fun t ↦ Polynomial.X - Polynomial.C (lam t))
                (Fin.ext (by simp [e, centrosymEvenEquiv_inr, Nat.add_comm]))
      rw [← hprod, Fintype.prod_sum_type]
      rfl
    rw [charpoly_map_ofReal, hchar, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
    exact prod_X_sub_C_roots _
  · let d₁ : Fin m → ℝ := fun i ↦ lam ⟨i.1, by omega⟩
    let c : ℝ := lam ⟨m, by omega⟩
    let d₂ : Fin m → ℝ := fun i ↦ lam ⟨m + 1 + i.1, by omega⟩
    let A := (1 / 2 : ℝ) • diagonal (fun i ↦ d₁ i + d₂ i)
    let B := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * diagonal (fun i ↦ d₁ i - d₂ i))
    have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [A, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
        exact mul_nonneg (by norm_num) (add_nonneg (hnn _) (hnn _))
      · simp [A, hij]
    have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
      simp only [B, Matrix.smul_apply, smul_eq_mul, exchangeMatrix_mul_apply]
      by_cases hij : i.rev = j
      · subst hij
        simp only [diagonal_apply_eq]
        have hle : d₂ i.rev ≤ d₁ i.rev := hanti (by change i.rev.1 ≤ m + 1 + i.rev.1; omega)
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hle)
      · simp [hij]
    obtain ⟨hplus, hminus⟩ := diagonal_add_exchange_mul_sub d₁ d₂
    refine ⟨centrosymOddBlock A B 0 0 c, isCentrosym_centrosymOddBlock A B 0 0 c,
      (centrosymOddBlock_nonneg_iff A B 0 0 c).mpr
        ⟨hAnn, hBnn, fun _ ↦ le_rfl, fun _ ↦ le_rfl, hnn _⟩, ?_⟩
    have hborder : centrosymOddBorderLeft A B 0 0 c =
        (fromBlocks (of fun _ _ : Fin 1 ↦ c) 0 0 (diagonal d₁)).reindex
          (finOneSumFinEquiv m) (finOneSumFinEquiv m) := by
      ext u v
      obtain ⟨u, rfl⟩ := (finOneSumFinEquiv m).surjective u
      obtain ⟨v, rfl⟩ := (finOneSumFinEquiv m).surjective v
      rcases u with a | i <;> rcases v with b | j
      · simp
      · simp
      · simp
      · rw [centrosymOddBorderLeft_apply_inr_inr, hplus]
        simp
    have hchar : (centrosymOddBlock A B 0 0 c).charpoly =
        ∏ i : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (lam i)) := by
      rw [charpoly_centrosymOddBlock_left, hborder, charpoly_reindex, charpoly_fromBlocks_zero₁₂,
        hminus, charpoly_diagonal, charpoly_diagonal]
      have hc : (of fun _ _ : Fin 1 ↦ c).charpoly = Polynomial.X - Polynomial.C c := by
        rw [charpoly, charmatrix, det_unique]
        simp
      rw [hc]
      let e : Fin m ⊕ Fin 1 ⊕ Fin m ≃ Fin (2 * m + 1) := centrosymOddEquiv m
      have hprod : (∏ x : Fin m ⊕ Fin 1 ⊕ Fin m,
            (Polynomial.X - Polynomial.C (Sum.elim d₁ (Sum.elim (fun _ ↦ c) d₂) x))) =
          ∏ i : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (lam i)) :=
        Fintype.prod_equiv e
          (fun x ↦ Polynomial.X - Polynomial.C (Sum.elim d₁ (Sum.elim (fun _ ↦ c) d₂) x))
          (fun i ↦ Polynomial.X - Polynomial.C (lam i)) fun x ↦ by
            rcases x with i | (a | i)
            · dsimp only [Sum.elim_inl, d₁]
              exact congrArg (fun t ↦ Polynomial.X - Polynomial.C (lam t))
                (Fin.ext (by simp [e, centrosymOddEquiv_inl]))
            · dsimp only [Sum.elim_inr, Sum.elim_inl, c]
              rcases Subsingleton.elim a 0 with rfl
              exact congrArg (fun t ↦ Polynomial.X - Polynomial.C (lam t))
                (Fin.ext (by simp [e, centrosymOddEquiv_inr_inl]))
            · dsimp only [Sum.elim_inr, d₂]
              exact congrArg (fun t ↦ Polynomial.X - Polynomial.C (lam t))
                (Fin.ext (by simp [e, centrosymOddEquiv_inr_inr]; omega))
      rw [← hprod, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique]
      ring
    rw [charpoly_map_ofReal, hchar, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
    exact prod_X_sub_C_roots _

/-- Every multiset `Λ` of `n` nonnegative real complex numbers (`0 ≤ z.re` and `z.im = 0`) is
realizable by an `n × n` entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_nonneg_re_im_eq_zero {n : ℕ}
    {Λ : Multiset ℂ} (hcard : Λ.card = n) (hreal : ∀ z ∈ Λ, 0 ≤ z.re ∧ z.im = 0) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ := by
  classical
  let L : List ℝ := ((Λ.map Complex.re).sort (· ≤ ·)).reverse
  have hL_coe : (L : Multiset ℝ) = Λ.map Complex.re := by
    simp [L, Multiset.sort_eq]
  have hL_len : L.length = n := by
    have h1 := congrArg Multiset.card hL_coe
    simpa [hcard] using h1
  have hL_pair : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort (Λ.map Complex.re) (· ≤ ·)
  let lam : Fin n → ℝ := fun i ↦ L.get (i.cast hL_len.symm)
  have hanti : Antitone lam := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_get.mp hL_pair) (i.cast hL_len.symm) (j.cast hL_len.symm) hlt
  have hnn : ∀ i, 0 ≤ lam i := fun i ↦ by
    have hmem : lam i ∈ (L : Multiset ℝ) := List.get_mem L (i.cast hL_len.symm)
    rw [hL_coe, Multiset.mem_map] at hmem
    obtain ⟨z, hz, hzre⟩ := hmem
    rw [← hzre]
    exact (hreal z hz).1
  have hsp := Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_real_nonneg lam hanti hnn
  have hfin_map : ∀ (k : ℕ) (f : Fin k → ℂ),
      (Finset.univ.val.map f) = ∑ i : Fin k, ({f i} : Multiset ℂ) := by
    intro k f
    have hset : ∀ s : Finset (Fin k), s.val.map f = ∑ i ∈ s, ({f i} : Multiset ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons,
          Finset.sum_insert ha, ih, Multiset.singleton_add]
    exact hset Finset.univ
  have heq : (Finset.univ.val.map fun i ↦ (lam i : ℂ)) = Λ := by
    have hget : (Finset.univ.val.map fun i : Fin n ↦ (lam i : ℂ)) =
        (L.map Complex.ofReal : Multiset ℂ) := by
      let e : Fin L.length ≃ Fin n := finCongr hL_len
      have hu : (Finset.univ : Finset (Fin n)).val =
          (Finset.univ : Finset (Fin L.length)).val.map e := by
        simp
      rw [hu, Multiset.map_map]
      have hcomp : ((fun i : Fin n ↦ (lam i : ℂ)) ∘ e) = fun i : Fin L.length ↦ (L.get i : ℂ) := by
        ext i
        rfl
      rw [hcomp, hfin_map, sum_fin_get_singleton]
    rw [hget]
    have hmap : (L.map Complex.ofReal : Multiset ℂ) = (Λ.map Complex.re).map Complex.ofReal := by
      rw [← Multiset.map_coe, hL_coe]
    rw [hmap, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id Λ]
    exact Multiset.map_congr rfl fun z hz ↦ Complex.ext rfl (hreal z hz).2.symm
  rwa [heq] at hsp

end NonnegReal

/-! ### 4. Strictly positive centrosymmetric realization (Theorem 3.2) -/

section PosReal

open PaperLib.Matrix

private lemma finOne_centrosymPos {lam : Fin 1 → ℝ} (hpos : 0 < lam 0) :
    Papers.arxiv_1902_09354.IsCentrosymPosSpectrum (n := 1)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) := by
  rw [isCentrosymPosSpectrum_iff]
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ lam 0
  refine ⟨C, fun _ _ ↦ rfl, fun _ _ ↦ hpos, ?_⟩
  have hchar : (C.map Complex.ofReal).charpoly = Polynomial.X - Polynomial.C (lam 0 : ℂ) := by
    rw [charpoly, charmatrix, det_unique]
    simp [C]
  rw [hchar, Polynomial.roots_X_sub_C]
  simp [Finset.univ_unique]

/-- Unified strictly positive centrosymmetric realization theorem (`1 ≤ n`): every antitone
nonnegative sequence `lam : Fin n → ℝ` with `0 < lam 0` and `lam 1 < lam 0` (when `2 ≤ n`) is
realized by an `n × n` entrywise strictly positive centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_pos {n : ℕ}
    (hn : 1 ≤ n) (lam : Fin n → ℝ) (hpos0 : 0 < lam ⟨0, hn⟩) (hanti : Antitone lam)
    (hnn : ∀ i, 0 ≤ lam i) (hstrict : ∀ h : 2 ≤ n, lam ⟨1, h⟩ < lam ⟨0, hn⟩) :
    Papers.arxiv_1902_09354.IsCentrosymPosSpectrum (n := n)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) := by
  rcases hn.eq_or_lt with rfl | hn2
  · exact finOne_centrosymPos hpos0
  · rw [isCentrosymPosSpectrum_iff]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      have : NeZero m := ⟨by omega⟩
      let d₁ : Fin m → ℝ := fun i ↦ lam ⟨i.1, by omega⟩
      let d₂ : Fin m → ℝ := fun i ↦ lam ⟨m + i.1, by omega⟩
      let M₁ : Matrix (Fin m) (Fin m) ℝ :=
        perfectMatrix m * diagonal d₁ * perfectMatrixInv m
      have hd₁_anti : Antitone d₁ := fun i j hij ↦ hanti hij
      have hd₁_nn : ∀ i, 0 ≤ d₁ i := fun i ↦ hnn _
      have hd₁_pos0 : 0 < d₁ 0 := hpos0
      have hd₁_gap : 2 ≤ m → d₁ 1 < d₁ 0 := fun hm2 ↦ by
        have hd1 : (⟨(1 : Fin m).val, by omega⟩ : Fin (2 * m)) = ⟨1, hn2⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm2)
        have hd0 : (⟨(0 : Fin m).val, by omega⟩ : Fin (2 * m)) = ⟨0, hn⟩ := Fin.ext rfl
        dsimp only [d₁]
        rw [hd1, hd0]
        exact hstrict hn2
      have hM₁_pos : ∀ i j, 0 < M₁ i j :=
        perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos_of_antitone
          hd₁_pos0 hd₁_anti hd₁_nn hd₁_gap
      let A := (1 / 2 : ℝ) • (M₁ + diagonal d₂)
      let B := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * (M₁ - diagonal d₂))
      have hA_pos : ∀ i j, 0 < A i j := fun i j ↦ by
        simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
        have hd_nn : 0 ≤ diagonal d₂ i j := by
          by_cases hij : i = j
          · subst hij; simp only [diagonal_apply_eq]; exact hnn _
          · simp [hij]
        exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (hM₁_pos i j) hd_nn)
      have hB_pos : ∀ i j, 0 < B i j := fun i j ↦ by
        simp only [B, Matrix.smul_apply, smul_eq_mul, exchangeMatrix_mul_apply, Matrix.sub_apply]
        by_cases hij : i.rev = j
        · subst hij
          simp only [diagonal_apply_eq]
          have hlt : d₂ i.rev < M₁ i.rev i.rev := by
            have hc0 : d₂ i.rev < d₁ 0 := by
              have hle : (⟨1, hn2⟩ : Fin (2 * m)) ≤ ⟨m + i.rev.1, by omega⟩ := by
                change 1 ≤ m + i.rev.1
                omega
              exact (hanti hle).trans_lt (hstrict hn2)
            have hc : ∀ k : Fin m, d₂ i.rev ≤ d₁ k := fun k ↦
              hanti (by change k.1 ≤ m + i.rev.1; omega)
            exact lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag hc0 hc i.rev
          exact mul_pos (by norm_num) (sub_pos.mpr hlt)
        · simp [hij, hM₁_pos]
      obtain ⟨hplus, hminus⟩ := half_add_exchange_mul_sub M₁ (diagonal d₂)
      refine ⟨centrosymEvenBlock A B, isCentrosym_centrosymEvenBlock A B, fun u v ↦ ?_, ?_⟩
      · obtain ⟨u, rfl⟩ := (centrosymEvenEquiv m).surjective u
        obtain ⟨v, rfl⟩ := (centrosymEvenEquiv m).surjective v
        rcases u with i | i <;> rcases v with j | j
        · simp [hA_pos]
        · simp [hB_pos]
        · simp [hB_pos]
        · simp [hA_pos]
      · have hchar : (centrosymEvenBlock A B).charpoly =
            ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (lam i)) := by
          rw [charpoly_centrosymEvenBlock, hplus, hminus,
            charpoly_perfectMatrix_mul_diagonal_mul_perfectMatrixInv, charpoly_diagonal]
          let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := centrosymEvenEquiv m
          have hprod : (∏ x : Fin m ⊕ Fin m, (Polynomial.X - Polynomial.C (Sum.elim d₁ d₂ x))) =
              ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (lam i)) :=
            Fintype.prod_equiv e
              (fun x ↦ Polynomial.X - Polynomial.C (Sum.elim d₁ d₂ x))
              (fun i ↦ Polynomial.X - Polynomial.C (lam i)) fun x ↦ by
                rcases x with i | i
                · dsimp only [Sum.elim_inl, d₁]
                  exact congrArg (fun t ↦ Polynomial.X - Polynomial.C (lam t))
                    (Fin.ext (by simp [e, centrosymEvenEquiv_inl]))
                · dsimp only [Sum.elim_inr, d₂]
                  exact congrArg (fun t ↦ Polynomial.X - Polynomial.C (lam t))
                    (Fin.ext (by simp [e, centrosymEvenEquiv_inr, Nat.add_comm]))
          rw [← hprod, Fintype.prod_sum_type]
          rfl
        rw [charpoly_map_ofReal, hchar, Polynomial.map_prod]
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
        exact prod_X_sub_C_roots _
    · have hm : 1 ≤ m := by omega
      let d₁ : Fin (m + 1) → ℝ := fun i ↦ lam ⟨i.1, by omega⟩
      let d₂ : Fin m → ℝ := fun i ↦ lam ⟨m + 1 + i.1, by omega⟩
      let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        perfectMatrix (m + 1) * diagonal d₁ * perfectMatrixInv (m + 1)
      have hd₁_anti : Antitone d₁ := fun i j hij ↦ hanti hij
      have hd₁_nn : ∀ i, 0 ≤ d₁ i := fun i ↦ hnn _
      have hd₁_gap : d₁ 1 < d₁ 0 := by
        have hd1 : (⟨(1 : Fin (m + 1)).val, by omega⟩ : Fin (2 * m + 1)) = ⟨1, hn2⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (show 1 < m + 1 by omega))
        have hd0 : (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (2 * m + 1)) = ⟨0, hn⟩ := Fin.ext rfl
        dsimp only [d₁]
        rw [hd1, hd0]
        exact hstrict hn2
      have hM₁_pos : ∀ i j, 0 < M₁ i j :=
        perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos (by omega) hd₁_anti hd₁_gap hd₁_nn
      let A₁₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
        M₁ (finSumFinOneEquiv m (Sum.inl i)) (finSumFinOneEquiv m (Sum.inl j))
      let a : Fin m → ℝ := fun i ↦
        M₁ (finSumFinOneEquiv m (Sum.inl i)) (finSumFinOneEquiv m (Sum.inr 0))
      let b : Fin m → ℝ := fun j ↦
        M₁ (finSumFinOneEquiv m (Sum.inr 0)) (finSumFinOneEquiv m (Sum.inl j))
      let c₀ : ℝ := M₁ (finSumFinOneEquiv m (Sum.inr 0)) (finSumFinOneEquiv m (Sum.inr 0))
      let A := (1 / 2 : ℝ) • (A₁₁ + diagonal d₂)
      let B := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * (A₁₁ - diagonal d₂))
      let x : Fin m → ℝ := (Real.sqrt 2)⁻¹ • a
      let y : Fin m → ℝ := (Real.sqrt 2)⁻¹ • b
      have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hA_pos : ∀ i j, 0 < A i j := fun i j ↦ by
        simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
        have hd_nn : 0 ≤ diagonal d₂ i j := by
          by_cases hij : i = j
          · subst hij; simp only [diagonal_apply_eq]; exact hnn _
          · simp [hij]
        exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (hM₁_pos _ _) hd_nn)
      have hB_pos : ∀ i j, 0 < B i j := fun i j ↦ by
        simp only [B, Matrix.smul_apply, smul_eq_mul, exchangeMatrix_mul_apply, Matrix.sub_apply]
        by_cases hij : i.rev = j
        · subst hij
          simp only [diagonal_apply_eq]
          have hlt : d₂ i.rev < M₁ (finSumFinOneEquiv m (Sum.inl i.rev))
              (finSumFinOneEquiv m (Sum.inl i.rev)) := by
            have hc0 : d₂ i.rev < d₁ 0 := by
              have hle : (⟨1, hn2⟩ : Fin (2 * m + 1)) ≤ ⟨m + 1 + i.rev.1, by omega⟩ := by
                change 1 ≤ m + 1 + i.rev.1
                omega
              exact (hanti hle).trans_lt (hstrict hn2)
            have hc : ∀ k : Fin (m + 1), d₂ i.rev ≤ d₁ k := fun k ↦
              hanti (by change k.1 ≤ m + 1 + i.rev.1; omega)
            exact lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag hc0 hc _
          exact mul_pos (by norm_num) (sub_pos.mpr hlt)
        · rw [diagonal_apply_ne _ hij, sub_zero]
          exact mul_pos (by norm_num) (hM₁_pos _ _)
      have hx_pos : ∀ i, 0 < x i := fun i ↦ mul_pos (inv_pos.mpr hspos) (hM₁_pos _ _)
      have hy_pos : ∀ j, 0 < y j := fun j ↦ mul_pos (inv_pos.mpr hspos) (hM₁_pos _ _)
      have hc₀_pos : 0 < c₀ := hM₁_pos _ _
      obtain ⟨hplus, hminus⟩ := half_add_exchange_mul_sub A₁₁ (diagonal d₂)
      have hborder : centrosymOddBorderRight A B x y c₀ = M₁ := by
        ext u v
        obtain ⟨u, rfl⟩ := (finSumFinOneEquiv m).surjective u
        obtain ⟨v, rfl⟩ := (finSumFinOneEquiv m).surjective v
        rcases u with i | k <;> rcases v with j | l
        · rw [centrosymOddBorderRight_apply_inl_inl, hplus]
          rfl
        · rcases Subsingleton.elim l 0 with rfl
          rw [centrosymOddBorderRight_apply_inl_inr]
          simp [x, a]
        · rcases Subsingleton.elim k 0 with rfl
          rw [centrosymOddBorderRight_apply_inr_inl]
          simp [y, b]
        · rcases Subsingleton.elim k 0 with rfl
          rcases Subsingleton.elim l 0 with rfl
          rw [centrosymOddBorderRight_apply_inr_inr]
      refine ⟨centrosymOddBlock A B x y c₀, isCentrosym_centrosymOddBlock A B x y c₀,
        fun u v ↦ ?_, ?_⟩
      · obtain ⟨u, rfl⟩ := (centrosymOddEquiv m).surjective u
        obtain ⟨v, rfl⟩ := (centrosymOddEquiv m).surjective v
        rcases u with i | (k | i) <;> rcases v with j | (l | j)
        · simp [hA_pos]
        · simp [hx_pos]
        · simp [hB_pos]
        · simp [hy_pos]
        · simp [hc₀_pos]
        · simp [hy_pos]
        · simp [hB_pos]
        · simp [hx_pos]
        · simp [hA_pos]
      · have hchar : (centrosymOddBlock A B x y c₀).charpoly =
            ∏ i : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (lam i)) := by
          rw [charpoly_centrosymOddBlock_right, hborder, hminus,
            charpoly_perfectMatrix_mul_diagonal_mul_perfectMatrixInv, charpoly_diagonal]
          let e : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) := centrosymOddDiagEquiv m
          have h_inl_val : ∀ i : Fin (m + 1), (e (Sum.inl i)).val = i.val := fun _ ↦ rfl
          have h_inr_val : ∀ i : Fin m, (e (Sum.inr i)).val = m + 1 + i.val := fun _ ↦ rfl
          have hprod : (∏ z : Fin (m + 1) ⊕ Fin m,
                (Polynomial.X - Polynomial.C (Sum.elim d₁ d₂ z))) =
              ∏ i : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (lam i)) :=
            Fintype.prod_equiv e
              (fun z ↦ Polynomial.X - Polynomial.C (Sum.elim d₁ d₂ z))
              (fun i ↦ Polynomial.X - Polynomial.C (lam i)) fun z ↦ by
                rcases z with i | i
                · have hidx : e (Sum.inl i) = ⟨i.1, by omega⟩ := Fin.ext (h_inl_val i)
                  rw [hidx]
                  rfl
                · have hidx : e (Sum.inr i) = ⟨m + 1 + i.1, by omega⟩ := Fin.ext (h_inr_val i)
                  rw [hidx]
                  rfl
          rw [← hprod, Fintype.prod_sum_type]
          rfl
        rw [charpoly_map_ofReal, hchar, Polynomial.map_prod]
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
        exact prod_X_sub_C_roots _

/-- Every antitone nonnegative real sequence `lam : Fin n → ℝ` (`2 ≤ n`) with simple largest
eigenvalue `lam 1 < lam 0` is realized by an `n × n` entrywise strictly positive centrosymmetric
matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_strict {n : ℕ}
    (hn : 2 ≤ n) (lam : Fin n → ℝ) (hanti : Antitone lam)
    (hstrict : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩) (hnn : ∀ i, 0 ≤ lam i) :
    Papers.arxiv_1902_09354.IsCentrosymPosSpectrum (n := n)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) :=
  Papers.arxiv_1902_09354.isCentrosymPosSpectrum_of_real_nonneg_pos (by omega) lam
    ((hnn ⟨1, by omega⟩).trans_lt hstrict) hanti hnn fun _ ↦ hstrict

end PosReal

/-! ### 5. Odd-pair non-realizability obstruction (Theorem 3.3) -/

section OddPairsObstruction

private lemma countP_sum_fin {m : ℕ} (P : ℂ → Prop) [DecidablePred P] (f : Fin m → Multiset ℂ) :
    Multiset.countP P (∑ j : Fin m, f j) = ∑ j : Fin m, Multiset.countP P (f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Multiset.countP_add, ih, Fin.sum_univ_succ]

/-- **Odd-pair centrosymmetric obstruction**: a spectrum consisting of one real number `lam₁` and
an odd number `m` of nonreal complex conjugate pairs `(p j).1 ± i (p j).2` (`(p j).2 ≠ 0`) cannot
be realized by any `(2 * m + 1) × (2 * m + 1)` entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.not_isCentrosymNonnegSpectrum_one_real_odd_pairs {m : ℕ}
    (hm : Odd m) (lam₁ : ℝ) (p : Fin m → ℝ × ℝ) (hp : ∀ j, (p j).2 ≠ 0) :
    ¬ Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 2 * m + 1)
      ((lam₁ : ℂ) ::ₘ ∑ j : Fin m,
        ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  classical
  intro hspec
  rw [isCentrosymNonnegSpectrum_iff] at hspec
  obtain ⟨C, hC, hnn, hroots⟩ := hspec
  obtain ⟨A, B, x, y, c, hC_eq, -⟩ := centrosym_block_odd hC
  have hnn' : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j := by
    rw [← hC_eq]
    exact hnn
  let M₁ := centrosymOddBorderLeft A B x y c
  let M₂ := A - exchangeMatrix m ℝ * B
  let S₁ := (M₁.map Complex.ofReal).charpoly.roots
  let S₂ := (M₂.map Complex.ofReal).charpoly.roots
  have hchar : (C.map Complex.ofReal).charpoly =
      (M₁.map Complex.ofReal).charpoly * (M₂.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, hC_eq, charpoly_centrosymOddBlock_left, Polynomial.map_mul,
      ← charpoly_map_ofReal, ← charpoly_map_ofReal]
  have hS_add : S₁ + S₂ =
      (lam₁ : ℂ) ::ₘ ∑ j : Fin m,
        ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ) := by
    have hm1 : (M₁.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
    have hm2 : (M₂.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
    rw [← hroots, hchar, Polynomial.roots_mul (mul_ne_zero hm1 hm2)]
  have hρ_spec : perronRoot (centrosymOddBlock A B x y c) ∈ spectrum ℝ M₁ :=
    perronRoot_mem_spectrum_centrosymOddBorderLeft hnn'
  have hρ_mem : (perronRoot (centrosymOddBlock A B x y c) : ℂ) ∈ S₁ := by
    rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, charpoly_map_ofReal,
      Polynomial.IsRoot.def, Polynomial.eval_map]
    change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom _) M₁.charpoly = 0
    rw [Polynomial.eval₂_hom, (mem_spectrum_iff_isRoot_charpoly.mp hρ_spec).eq_zero, map_zero]
  have hS₁_card : S₁.card = m + 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hS₁_even : Even (Multiset.countP (fun z : ℂ ↦ z.im = 0) S₁) := by
    have hmod := countP_im_eq_zero_mod_two (charpoly_map_ofReal_roots_map_star M₁)
    have hmeven : (m + 1) % 2 = 0 := by
      obtain ⟨k, hk⟩ := hm
      omega
    rw [hS₁_card, hmeven] at hmod
    exact Nat.even_iff.mpr hmod
  have hS₁_pos : 1 ≤ Multiset.countP (fun z : ℂ ↦ z.im = 0) S₁ :=
    Multiset.countP_pos.mpr ⟨_, hρ_mem, rfl⟩
  have hS₁_ge2 : 2 ≤ Multiset.countP (fun z : ℂ ↦ z.im = 0) S₁ := by
    obtain ⟨k, hk⟩ := hS₁_even
    omega
  have hS₂_card : S₂.card = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hS₂_odd : Odd (Multiset.countP (fun z : ℂ ↦ z.im = 0) S₂) := by
    have hmod := countP_im_eq_zero_mod_two (charpoly_map_ofReal_roots_map_star M₂)
    have hmodd : m % 2 = 1 := Nat.odd_iff.mp hm
    rw [hS₂_card, hmodd] at hmod
    exact Nat.odd_iff.mpr hmod
  have hS₂_ge1 : 1 ≤ Multiset.countP (fun z : ℂ ↦ z.im = 0) S₂ := by
    obtain ⟨k, hk⟩ := hS₂_odd
    omega
  have hΛ_count : Multiset.countP (fun z : ℂ ↦ z.im = 0) (S₁ + S₂) = 1 := by
    rw [hS_add, Multiset.countP_cons_of_pos _ (by simp), countP_sum_fin]
    have hsum0 : ∑ j : Fin m, Multiset.countP (fun z : ℂ ↦ z.im = 0)
        ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hpj := hp j
      rw [Multiset.insert_eq_cons, Multiset.countP_cons_of_neg _ (by simp [hpj]),
        ← Multiset.cons_zero, Multiset.countP_cons_of_neg _ (by simp [hpj]), Multiset.countP_zero]
    rw [hsum0, zero_add]
  rw [Multiset.countP_add] at hΛ_count
  omega

/-- Specialization of the odd-pair centrosymmetric obstruction for strictly positive imaginary
parts `0 < (p j).2`. -/
theorem Papers.arxiv_1902_09354.not_isCentrosymNonnegSpectrum_one_real_odd_pairs_pos {m : ℕ}
    (hm : Odd m) (lam₁ : ℝ) (p : Fin m → ℝ × ℝ) (hp : ∀ j, 0 < (p j).2) :
    ¬ Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 2 * m + 1)
      ((lam₁ : ℂ) ::ₘ ∑ j : Fin m,
        ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) :=
  Papers.arxiv_1902_09354.not_isCentrosymNonnegSpectrum_one_real_odd_pairs hm lam₁ p
    fun j ↦ (hp j).ne'

end OddPairsObstruction
