/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_09354.Preliminaries

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Centrosymmetric Realization in Order Four

Paper-specific Section 3 order-four realization results for *Centrosymmetric nonnegative
realization of spectra* (Ana I. Julio, Oscar Rojo, Ricardo L. Soto, `arXiv:1902.09354v1`):

1. **Real NIEP and centrosymmetric NIEP in order four**: single-negative-eigenvalue realization
   (`Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_one_neg_real`) and equivalence of
   the real NIEP and centrosymmetric real NIEP for `n = 4`
   (`Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_iff`).
2. **Order-four prescribed-diagonal realizations**: sufficient conditions and Suleimanova
   characterizations for `4 × 4` nonnegative centrosymmetric matrices with prescribed palindromic
   diagonal `ω₁, ω₂, ω₂, ω₁` and either four real eigenvalues or two real eigenvalues and one
   complex conjugate pair.

## Main declarations

* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_one_neg_real`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_of_isNonnegSpectrum`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_iff`.
* `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_diag`,
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_suleimanova_diag_iff`.
* `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_complex_diag`,
  `Papers.arxiv_1902_09354.suleimanova_fin_four_complex_bounds`,
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_complex_suleimanova_diag_iff`.

## Source correspondence

Corresponds to Section 3 (single-negative-eigenvalue and order-four results) of
`main.tex` (`arXiv:1902.09354v1`):
* Single-negative-eigenvalue construction (`main.tex:1266–1302`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_one_neg_real`.
* Real NIEP equivalence for `n = 4` (`main.tex:1252–1356`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_of_isNonnegSpectrum`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_iff`.
*  and real Suleimanova diagonal equivalence (`main.tex:1360–1421`):
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_diag`,
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_suleimanova_diag_iff`.
*  and complex Suleimanova diagonal equivalence (`main.tex:1430–1500`):
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_complex_diag`,
  `Papers.arxiv_1902_09354.suleimanova_fin_four_complex_bounds`,
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_complex_suleimanova_diag_iff`.

## Formalization Notes

* Proof of  (`main.tex:1399–1404`, `arXiv:1902.09354v1`): the displayed
  `2 × 2` matrix `B` prints `B_{2,2} = 1` instead of `1 / 2`; using `B_{2,2} = 1 / 2` makes
  `A + J₂ B` and `A - J₂ B` match the preceding display (`main.tex:1380–1386`) and realize the
  prescribed spectrum and diagonal.
* Statement of  (`main.tex:1360–1374`) and the post-proof Suleimanova
  equivalences (`main.tex:1419–1421`, `main.tex:1494–1500`):
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_diag` omits the redundant
  hypotheses `0 ≤ ∑ λᵢ`, `|λⱼ| ≤ λ₁`, and `ω_k ≤ λ₁` as a strict generalization, and
  `Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_suleimanova_diag_iff` omits the
  redundant trace-nonnegativity hypothesis so that the equivalence holds unconditionally for all
  `λ₁` and `λ₂, λ₃, λ₄ ≤ 0`.
-/

public section

open Matrix Polynomial Papers.arxiv_1902_09354

/-! ### 1. Private algebraic and matrix helpers -/

section PrivateHelpers

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

private lemma finset_univ_sum_val {α β : Type*} [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ β)).val =
      Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := by
  classical
  have h : (Finset.univ : Finset (α ⊕ β)) =
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
        (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
          rcases Finset.mem_map.mp hz2 with ⟨b, _, hb⟩
          cases hb) := by
    ext (a | b) <;> simp
  rw [h, Finset.disjUnion_val]; rfl

private lemma multiset_bind_roots_X_sub_C {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ((Finset.univ : Finset ι).val.bind fun k ↦ (Polynomial.X - Polynomial.C (f k)).roots) =
      Finset.univ.val.map f := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.cons_bind,
      Multiset.map_cons, ih, Polynomial.roots_X_sub_C, Multiset.singleton_add]

private lemma diagonal_charpoly_roots_map_ofReal {m : ℕ} (d : Fin m → ℝ) :
    ((diagonal d).map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map (fun k ↦ (d k : ℂ)) := by
  have hm : (diagonal d).map Complex.ofReal = diagonal (fun k ↦ (d k : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hm, charpoly_diagonal,
    Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _),
    multiset_bind_roots_X_sub_C]

private lemma multiset_map_univ_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → ℂ) :
    Finset.univ.val.map (fun i ↦ f (σ i)) = Finset.univ.val.map f := by
  have hperm : Finset.univ.val.map (σ : Fin n → Fin n) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  calc Finset.univ.val.map (fun i ↦ f (σ i))
      = (Finset.univ.val.map (σ : Fin n → Fin n)).map f :=
        (Multiset.map_map f σ Finset.univ.val).symm
    _ = Finset.univ.val.map f := by rw [hperm]

private lemma multiset_map_fin_four (f : Fin 4 → ℂ) :
    Finset.univ.val.map f = {f 0, f 1, f 2, f 3} := by
  rw [show (Finset.univ : Finset (Fin 4)).val = {(0 : Fin 4), 1, 2, 3} from by decide]
  simp [Multiset.insert_eq_cons]

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_nonneg_iff (a b c d : ℝ) :
    (∀ i j, 0 ≤ mat2 a b c d i j) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by
  constructor
  · intro h; exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩
  · rintro ⟨ha, hb, hc, hd⟩ i j; fin_cases i <;> fin_cases j <;> simp [mat2, ha, hb, hc, hd]

private lemma mat2_charpoly (a b c d : ℝ) :
    (mat2 a b c d).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
  rw [charpoly_fin_two]
  have htr : (mat2 a b c d).trace = a + d := by simp [mat2, trace, Fin.sum_univ_two]
  have hdet : (mat2 a b c d).det = a * d - b * c := by simp [mat2, det_fin_two]
  rw [htr, hdet]

private lemma mat2_charpoly_roots_of_trace_det {a b c d : ℝ} (r₁ r₂ : ℝ)
    (htr : a + d = r₁ + r₂) (hdet : a * d - b * c = r₁ * r₂) :
    ((mat2 a b c d).map Complex.ofReal).charpoly.roots = {(r₁ : ℂ), (r₂ : ℂ)} := by
  rw [charpoly_map_ofReal, mat2_charpoly, htr, hdet]
  have hpoly : ((Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
      Polynomial.C (r₁ * r₂)).map Complex.ofRealHom) =
      (Polynomial.X - Polynomial.C (r₁ : ℂ)) * (Polynomial.X - Polynomial.C (r₂ : ℂ)) := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Polynomial.C_add,
      Polynomial.C_mul]
    ring
  rw [hpoly, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma mat2_charpoly_roots_complex_pair (a b : ℝ) :
    ((mat2 a 1 (-(b ^ 2)) a).map Complex.ofReal).charpoly.roots =
      {(a : ℂ) + (b : ℂ) * Complex.I, (a : ℂ) - (b : ℂ) * Complex.I} := by
  rw [charpoly_map_ofReal, mat2_charpoly]
  have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hreal_poly : Polynomial.X ^ 2 - Polynomial.C (a + a) * Polynomial.X +
      Polynomial.C (a * a - 1 * -(b ^ 2)) =
      Polynomial.X ^ 2 - 2 * Polynomial.C a * Polynomial.X +
        (Polynomial.C a ^ 2 + Polynomial.C b ^ 2) := by
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_one]
    ring
  have hpoly : ((Polynomial.X ^ 2 - Polynomial.C (a + a) * Polynomial.X +
      Polynomial.C (a * a - 1 * -(b ^ 2))).map Complex.ofRealHom) =
      (Polynomial.X - Polynomial.C ((a : ℂ) + (b : ℂ) * Complex.I)) *
        (Polynomial.X - Polynomial.C ((a : ℂ) - (b : ℂ) * Complex.I)) := by
    rw [hreal_poly]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, Complex.ofRealHom_eq_coe,
      Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
    calc
      Polynomial.X ^ 2 - 2 * Polynomial.C (a : ℂ) * Polynomial.X +
          (Polynomial.C (a : ℂ) ^ 2 + Polynomial.C (b : ℂ) ^ 2)
        = Polynomial.X ^ 2 - 2 * Polynomial.C (a : ℂ) * Polynomial.X +
            (Polynomial.C (a : ℂ) ^ 2 - Polynomial.C (b : ℂ) ^ 2 * (-1)) := by ring
      _ = _ := by rw [← hI2]; ring
  rw [hpoly, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma centrosymEvenBlock_sum_diff_spec {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ) :
    let A := (1 / 2 : ℝ) • (M₁ + M₂)
    let B := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * (M₁ - M₂))
    (centrosymEvenBlock A B).charpoly = M₁.charpoly * M₂.charpoly ∧
      A + exchangeMatrix m ℝ * B = M₁ ∧ A - exchangeMatrix m ℝ * B = M₂ := by
  intro A B
  have hJB : exchangeMatrix m ℝ * B = (1 / 2 : ℝ) • (M₁ - M₂) := by
    dsimp [B]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, exchangeMatrix_mul_exchangeMatrix, Matrix.one_mul]
  have hadd : A + exchangeMatrix m ℝ * B = M₁ := by
    rw [hJB]; ext i j; simp [A]; ring
  have hsub : A - exchangeMatrix m ℝ * B = M₂ := by
    rw [hJB]; ext i j; simp [A]; ring
  exact ⟨by rw [charpoly_centrosymEvenBlock, hadd, hsub], hadd, hsub⟩

private lemma exchangeMatrix_mul_nonneg_iff {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) :
    (∀ i j, 0 ≤ (exchangeMatrix m ℝ * N) i j) ↔ ∀ i j, 0 ≤ N i j :=
  ⟨fun h i j ↦ by simpa [exchangeMatrix_mul_apply] using h i.rev j,
   fun h i j ↦ by simpa [exchangeMatrix_mul_apply] using h i.rev j⟩

private lemma diag_half_sum_diff_nonneg {m : ℕ} {d₁ d₂ : Fin m → ℝ}
    (hd₁ : ∀ k : Fin m, k.1 ≠ 0 → 0 ≤ d₁ k) (hd₂ : ∀ k : Fin m, k.1 ≠ 0 → 0 ≤ d₂ k)
    (hsum0 : ∀ k : Fin m, k.1 = 0 → 0 ≤ d₁ k + d₂ k)
    (hdiff0 : ∀ k : Fin m, k.1 = 0 → 0 ≤ d₁ k - d₂ k)
    (hanti : ∀ k : Fin m, k.1 ≠ 0 → d₂ k ≤ d₁ k) :
    let M₁ := diagonal d₁
    let M₂ := diagonal d₂
    (∀ i j, 0 ≤ ((1 / 2 : ℝ) • (M₁ + M₂)) i j) ∧
      (∀ i j, 0 ≤ ((1 / 2 : ℝ) • (exchangeMatrix m ℝ * (M₁ - M₂))) i j) := by
  intro M₁ M₂
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [Matrix.smul_apply, Matrix.add_apply, M₁, M₂, smul_eq_mul]
    refine mul_nonneg (by norm_num) ?_
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      by_cases hi0 : i.1 = 0
      · exact hsum0 i hi0
      · exact add_nonneg (hd₁ i hi0) (hd₂ i hi0)
    · simp [diagonal_apply_ne _ hij]
  · simp only [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg (by norm_num) ?_
    refine (exchangeMatrix_mul_nonneg_iff (M₁ - M₂)).mpr (fun r s ↦ ?_) i j
    by_cases hrs : r = s
    · subst hrs
      simp only [M₁, M₂, Matrix.sub_apply, diagonal_apply_eq]
      by_cases hr0 : r.1 = 0
      · exact hdiff0 r hr0
      · exact sub_nonneg.mpr (hanti r hr0)
    · simp [M₁, M₂, diagonal_apply_ne _ hrs]

private lemma centrosymEvenBlock_mat2_diag (a b c d : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ i : Fin 4, centrosymEvenBlock (mat2 a b c d) B i i = ![a, d, d, a] i := by
  have h0 : (0 : Fin 4) = centrosymEvenEquiv 2 (Sum.inl 0) := by decide
  have h1 : (1 : Fin 4) = centrosymEvenEquiv 2 (Sum.inl 1) := by decide
  have h2 : (2 : Fin 4) = centrosymEvenEquiv 2 (Sum.inr 0) := by decide
  have h3 : (3 : Fin 4) = centrosymEvenEquiv 2 (Sum.inr 1) := by decide
  intro i
  fin_cases i
  · change centrosymEvenBlock (mat2 a b c d) B 0 0 = _
    rw [h0, centrosymEvenBlock_apply_inl_inl]; rfl
  · change centrosymEvenBlock (mat2 a b c d) B 1 1 = _
    rw [h1, centrosymEvenBlock_apply_inl_inl]; rfl
  · change centrosymEvenBlock (mat2 a b c d) B 2 2 = _
    rw [h2, centrosymEvenBlock_apply_inr_inr]; rfl
  · change centrosymEvenBlock (mat2 a b c d) B 3 3 = _
    rw [h3, centrosymEvenBlock_apply_inr_inr]; rfl

private lemma centrosymEvenBlock_fin_four_of_sum_diff {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {r₁ r₂ r₃ r₄ : ℂ} (hadd : ∀ i j, 0 ≤ (M₁ + M₂) i j) (hsub : ∀ i j, 0 ≤ (M₁ - M₂) i j)
    (hR₁ : (M₁.map Complex.ofReal).charpoly.roots = {r₁, r₂})
    (hR₂ : (M₂.map Complex.ofReal).charpoly.roots = {r₃, r₄}) :
    let A := (1 / 2 : ℝ) • (M₁ + M₂)
    let B := (1 / 2 : ℝ) • (exchangeMatrix 2 ℝ * (M₁ - M₂))
    let C := centrosymEvenBlock A B
    C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧
      (C.map Complex.ofReal).charpoly.roots = {r₁, r₂, r₃, r₄} := by
  intro A B C
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ mul_nonneg (by norm_num) (hadd i j)
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦
    mul_nonneg (by norm_num) ((exchangeMatrix_mul_nonneg_iff _).mpr hsub i j)
  obtain ⟨hchar, -, -⟩ := centrosymEvenBlock_sum_diff_spec M₁ M₂
  have hcharC : (C.map Complex.ofReal).charpoly =
      (M₁.map Complex.ofReal).charpoly * (M₂.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, hchar, Polynomial.map_mul,
      ← charpoly_map_ofReal, ← charpoly_map_ofReal]
  refine ⟨isCentrosym_centrosymEvenBlock A B,
    (centrosymEvenBlock_nonneg_iff A B).mpr ⟨hAnn, hBnn⟩, ?_⟩
  rw [hcharC, Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero
    (charpoly_monic _).ne_zero), hR₁, hR₂]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

private lemma trace_eq_sum_of_roots_four {C : Matrix (Fin 4) (Fin 4) ℝ} {ω₁ ω₂ : ℝ}
    {r₁ r₂ r₃ r₄ : ℂ}
    (hroots : (C.map Complex.ofReal).charpoly.roots = {r₁, r₂, r₃, r₄})
    (hdiag : ∀ i, C i i = ![ω₁, ω₂, ω₂, ω₁] i) :
    2 * (ω₁ + ω₂) = (r₁ + r₂ + r₃ + r₄).re := by
  have hcard : (C.map Complex.ofReal).charpoly.roots.card =
      (C.map Complex.ofReal).charpoly.natDegree := by
    rw [hroots, Matrix.charpoly_natDegree_eq_dim]
    simp
  have hsplits := Polynomial.splits_iff_card_roots.mpr hcard
  have htr_c := Matrix.trace_eq_sum_roots_charpoly_of_splits hsplits
  rw [hroots] at htr_c
  have htr_re := congrArg Complex.re htr_c
  simp only [trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.map_apply, Complex.ofReal_re,
    Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Complex.add_re] at htr_re
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3] at htr_re
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at htr_re
  simpa [Complex.add_re] using by linarith

end PrivateHelpers

/-! ### 2. Single-negative-eigenvalue realization and order-four real equivalence -/

section RealAndOrderFour

/-- Any realizable antitone real spectrum with at most one negative eigenvalue is realizable by an
entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_one_neg_real {n : ℕ}
    (lam : Fin n → ℝ) (hanti : Antitone lam)
    (hnonneg : ∀ i : Fin n, i.1 + 1 < n → 0 ≤ lam i)
    (hreal : IsNonnegSpectrum (n := n) (Finset.univ.val.map fun i ↦ (lam i : ℂ))) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨0, fun i _ ↦ Fin.elim0 i,
      fun i _ ↦ Fin.elim0 i, by simp⟩
  · obtain ⟨ρ, hρ_nn, hρ_mem, hρ_dom⟩ := hreal.exists_perron_mem hn
    obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp hρ_mem
    have hlam_i₀ : lam i₀ = ρ := Complex.ofReal_injective hi₀
    have hρ_le : ρ ≤ lam ⟨0, hn⟩ := hlam_i₀ ▸ hanti (Nat.zero_le i₀.1)
    let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hlast_le : |lam iLast| ≤ lam ⟨0, hn⟩ := by
      have hnorm := hρ_dom (lam iLast : ℂ)
        (Multiset.mem_map.mpr ⟨iLast, Finset.mem_val.mpr (Finset.mem_univ iLast), rfl⟩)
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact hnorm.trans hρ_le
    have hsum_last : 0 ≤ lam ⟨0, hn⟩ + lam iLast := by linarith [neg_abs_le (lam iLast)]
    have hdiff_last : 0 ≤ lam ⟨0, hn⟩ - lam iLast := by linarith [le_abs_self (lam iLast)]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · let idx₁ : Fin m → Fin (2 * m) := fun k ↦ ⟨k.1, by omega⟩
      let idx₂ : Fin m → Fin (2 * m) := fun k ↦
        if k.1 = 0 then ⟨2 * m - 1, by omega⟩ else ⟨m + k.1 - 1, by omega⟩
      let d₁ : Fin m → ℝ := fun k ↦ lam (idx₁ k)
      let d₂ : Fin m → ℝ := fun k ↦ lam (idx₂ k)
      let M₁ : Matrix (Fin m) (Fin m) ℝ := diagonal d₁
      let M₂ : Matrix (Fin m) (Fin m) ℝ := diagonal d₂
      let A : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (M₁ + M₂)
      let B : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * (M₁ - M₂))
      have hidx0 : ∀ k : Fin m, k.1 = 0 → idx₁ k = ⟨0, hn⟩ ∧ idx₂ k = iLast := fun k hk ↦
        ⟨Fin.ext (by simp [idx₁, hk]), Fin.ext (by simp [idx₂, iLast, hk])⟩
      have ⟨hAnn, hBnn⟩ := diag_half_sum_diff_nonneg
        (fun k _ ↦ hnonneg (idx₁ k) (by dsimp [idx₁]; omega))
        (fun k hk ↦ hnonneg (idx₂ k) (by dsimp [idx₂]; simp [hk]; omega))
        (fun k hk ↦ by rcases hidx0 k hk with ⟨h1, h2⟩; simpa [d₁, d₂, h1, h2] using hsum_last)
        (fun k hk ↦ by rcases hidx0 k hk with ⟨h1, h2⟩; simpa [d₁, d₂, h1, h2] using hdiff_last)
        (fun k hk ↦ hanti (by
          rw [Fin.le_def]; dsimp [idx₁, idx₂]; simp only [hk, ↓reduceIte]; omega))
      obtain ⟨hchar, -, -⟩ := centrosymEvenBlock_sum_diff_spec M₁ M₂
      let fPerm : Fin m ⊕ Fin m → Fin (2 * m) := Sum.elim idx₁ idx₂
      have hfPerm_inj : Function.Injective fPerm := by
        rintro (k₁ | k₁) (k₂ | k₂) h <;> have hv := congrArg Fin.val h <;>
          dsimp [fPerm, idx₁, idx₂] at hv
        · exact congrArg Sum.inl (Fin.ext hv)
        · by_cases hk₂ : k₂.1 = 0 <;> simp only [hk₂, ↓reduceIte] at hv <;> omega
        · by_cases hk₁ : k₁.1 = 0 <;> simp only [hk₁, ↓reduceIte] at hv <;> omega
        · refine congrArg Sum.inr (Fin.ext ?_)
          by_cases hk₁ : k₁.1 = 0 <;> by_cases hk₂ : k₂.1 = 0 <;>
            simp only [hk₁, hk₂, ↓reduceIte] at hv <;> omega
      let ePerm : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
        Equiv.ofBijective fPerm ((Fintype.bijective_iff_injective_and_card fPerm).mpr
          ⟨hfPerm_inj, by simp [two_mul]⟩)
      refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨centrosymEvenBlock A B,
        isCentrosym_centrosymEvenBlock A B,
        (centrosymEvenBlock_nonneg_iff A B).mpr ⟨hAnn, hBnn⟩, ?_⟩
      rw [show ((centrosymEvenBlock A B).map Complex.ofReal).charpoly =
          (M₁.map Complex.ofReal).charpoly * (M₂.map Complex.ofReal).charpoly from by
          rw [charpoly_map_ofReal, hchar, Polynomial.map_mul,
            ← charpoly_map_ofReal, ← charpoly_map_ofReal],
        Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
        diagonal_charpoly_roots_map_ofReal, diagonal_charpoly_roots_map_ofReal]
      have heq_map : Finset.univ.val.map (fun s : Fin m ⊕ Fin m ↦ (lam (ePerm s) : ℂ)) =
          Finset.univ.val.map (fun i ↦ (lam i : ℂ)) := by
        rw [← congrArg Finset.val (Finset.map_univ_equiv ePerm), Finset.map_val, Multiset.map_map]
        rfl
      rw [← heq_map, finset_univ_sum_val, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      rfl
    · let idx₁ : Fin m → Fin (2 * m + 1) := fun k ↦ ⟨k.1, by omega⟩
      let idxMid : Fin (2 * m + 1) := ⟨m, by omega⟩
      let idx₂ : Fin m → Fin (2 * m + 1) := fun k ↦
        if k.1 = 0 then ⟨2 * m, by omega⟩ else ⟨m + k.1, by omega⟩
      let d₁ : Fin m → ℝ := fun k ↦ lam (idx₁ k)
      let c : ℝ := lam idxMid
      let d₂ : Fin m → ℝ := fun k ↦ lam (idx₂ k)
      let M₁ : Matrix (Fin m) (Fin m) ℝ := diagonal d₁
      let M₂ : Matrix (Fin m) (Fin m) ℝ := diagonal d₂
      let A : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (M₁ + M₂)
      let B : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (exchangeMatrix m ℝ * (M₁ - M₂))
      have hc_nn : 0 ≤ c := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have htr := hreal.sum_nonneg.1
          have h1 : (Finset.univ : Finset (Fin (2 * 0 + 1))).val = {⟨0, by decide⟩} := by decide
          rw [h1, Multiset.map_singleton] at htr
          simpa [c, show idxMid = ⟨0, by decide⟩ from Fin.ext (by simp [idxMid])] using htr
        · exact hnonneg idxMid (by dsimp [idxMid]; omega)
      have hidx0 : ∀ k : Fin m, k.1 = 0 → idx₁ k = ⟨0, hn⟩ ∧ idx₂ k = iLast := fun k hk ↦
        ⟨Fin.ext (by simp [idx₁, hk]), Fin.ext (by simp [idx₂, iLast, hk])⟩
      have ⟨hAnn, hBnn⟩ := diag_half_sum_diff_nonneg
        (fun k _ ↦ hnonneg (idx₁ k) (by dsimp [idx₁]; omega))
        (fun k hk ↦ hnonneg (idx₂ k) (by dsimp [idx₂]; simp [hk]; omega))
        (fun k hk ↦ by rcases hidx0 k hk with ⟨h1, h2⟩; simpa [d₁, d₂, h1, h2] using hsum_last)
        (fun k hk ↦ by rcases hidx0 k hk with ⟨h1, h2⟩; simpa [d₁, d₂, h1, h2] using hdiff_last)
        (fun k hk ↦ hanti (by
          rw [Fin.le_def]; dsimp [idx₁, idx₂]; simp only [hk, ↓reduceIte]; omega))
      obtain ⟨-, hadd, hsub⟩ := centrosymEvenBlock_sum_diff_spec M₁ M₂
      have hborder_char : (centrosymOddBorderLeft A B 0 0 c).charpoly =
          (Polynomial.X - Polynomial.C c) * M₁.charpoly := by
        rw [centrosymOddBorderLeft_def, charpoly_reindex,
          show replicateRow (Fin 1) (Real.sqrt 2 • (0 : Fin m → ℝ)) = 0 from by ext _ _; simp,
          show replicateCol (Fin 1) (Real.sqrt 2 • (0 : Fin m → ℝ)) = 0 from by ext _ _; simp,
          hadd, charpoly_fromBlocks_zero₁₂,
          show (Matrix.of fun _ _ : Fin 1 ↦ c).charpoly = Polynomial.X - Polynomial.C c from by
            rw [charpoly, det_fin_one]; simp [charmatrix_apply_eq]]
      have hchar : (centrosymOddBlock A B 0 0 c).charpoly =
          (Polynomial.X - Polynomial.C c) * M₁.charpoly * M₂.charpoly := by
        rw [charpoly_centrosymOddBlock_left, hborder_char, hsub]
      let fPerm : Fin 1 ⊕ Fin m ⊕ Fin m → Fin (2 * m + 1)
        | Sum.inl _ => idxMid
        | Sum.inr (Sum.inl k) => idx₁ k
        | Sum.inr (Sum.inr k) => idx₂ k
      have hfPerm_inj : Function.Injective fPerm := by
        rintro (l₁ | (k₁ | k₁)) (l₂ | (k₂ | k₂)) h <;> have hv := congrArg Fin.val h <;>
          dsimp [fPerm, idxMid, idx₁, idx₂] at hv
        · exact congrArg Sum.inl (Subsingleton.elim l₁ l₂)
        · omega
        · by_cases hk₂ : k₂.1 = 0 <;> simp only [hk₂, ↓reduceIte] at hv <;> omega
        · omega
        · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hv)
        · by_cases hk₂ : k₂.1 = 0 <;> simp only [hk₂, ↓reduceIte] at hv <;> omega
        · by_cases hk₁ : k₁.1 = 0 <;> simp only [hk₁, ↓reduceIte] at hv <;> omega
        · by_cases hk₁ : k₁.1 = 0 <;> simp only [hk₁, ↓reduceIte] at hv <;> omega
        · refine congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ?_)
          by_cases hk₁ : k₁.1 = 0 <;> by_cases hk₂ : k₂.1 = 0 <;>
            simp only [hk₁, hk₂, ↓reduceIte] at hv <;> omega
      let ePerm : Fin 1 ⊕ Fin m ⊕ Fin m ≃ Fin (2 * m + 1) :=
        Equiv.ofBijective fPerm ((Fintype.bijective_iff_injective_and_card fPerm).mpr
          ⟨hfPerm_inj, by simp; omega⟩)
      refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨centrosymOddBlock A B 0 0 c,
        isCentrosym_centrosymOddBlock A B 0 0 c,
        (centrosymOddBlock_nonneg_iff A B 0 0 c).mpr ⟨hAnn, hBnn, fun _ ↦ le_rfl,
          fun _ ↦ le_rfl, hc_nn⟩, ?_⟩
      rw [show ((centrosymOddBlock A B 0 0 c).map Complex.ofReal).charpoly =
          (Polynomial.X - Polynomial.C (c : ℂ)) *
            ((M₁.map Complex.ofReal).charpoly * (M₂.map Complex.ofReal).charpoly) from by
          rw [charpoly_map_ofReal, hchar, mul_assoc, Polynomial.map_mul, Polynomial.map_mul,
            Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
            ← charpoly_map_ofReal, ← charpoly_map_ofReal],
        Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)),
        Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
        Polynomial.roots_X_sub_C,
        diagonal_charpoly_roots_map_ofReal, diagonal_charpoly_roots_map_ofReal]
      have heq_map : Finset.univ.val.map (fun s : Fin 1 ⊕ Fin m ⊕ Fin m ↦ (lam (ePerm s) : ℂ)) =
          Finset.univ.val.map (fun i ↦ (lam i : ℂ)) := by
        rw [← congrArg Finset.val (Finset.map_univ_equiv ePerm), Finset.map_val, Multiset.map_map]
        rfl
      have h1_univ : (Finset.univ : Finset (Fin 1)).val = {(0 : Fin 1)} := by decide
      rw [← heq_map, finset_univ_sum_val, Multiset.map_add, finset_univ_sum_val,
        Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_map,
        h1_univ, Multiset.map_singleton, Multiset.singleton_add]
      have he : ∀ x, ePerm x = fPerm x := fun _ ↦ rfl
      simp only [c, Multiset.map_add, Multiset.map_map, Function.comp_def, he, fPerm,
        Multiset.singleton_add]
      rfl

/-- **Equivalence of real NIEP and centrosymmetric real NIEP for `n = 4`** (forward direction):
every realizable list of four real numbers is realizable by a `4 × 4` entrywise nonnegative
centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_of_isNonnegSpectrum
    (lam : Fin 4 → ℝ)
    (hreal : IsNonnegSpectrum (n := 4) (Finset.univ.val.map fun i ↦ (lam i : ℂ))) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 4)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) := by
  let σ : Equiv.Perm (Fin 4) := Tuple.sortDesc lam
  let μ : Fin 4 → ℝ := lam ∘ σ
  have hanti : Antitone μ := Tuple.antitone_sortDesc lam
  have hmap_eq : Finset.univ.val.map (fun i ↦ (μ i : ℂ)) =
      Finset.univ.val.map (fun i ↦ (lam i : ℂ)) :=
    multiset_map_univ_perm σ (fun i ↦ (lam i : ℂ))
  have hreal' : IsNonnegSpectrum (n := 4) (Finset.univ.val.map fun i ↦ (μ i : ℂ)) := by
    rwa [hmap_eq]
  have hsum : 0 ≤ μ 0 + μ 1 + μ 2 + μ 3 := by
    have htr := hreal'.sum_nonneg.1
    rw [multiset_map_fin_four] at htr
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Complex.add_re, Complex.ofReal_re] at htr
    linarith
  obtain ⟨ρ, -, hρ_mem, hρ_dom⟩ := hreal'.exists_perron_mem (by omega)
  obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp hρ_mem
  have hμ_i₀ : μ i₀ = ρ := Complex.ofReal_injective hi₀
  have hρ_le : ρ ≤ μ 0 := hμ_i₀ ▸ hanti (Fin.zero_le i₀)
  have hdom : ∀ i : Fin 4, |μ i| ≤ μ 0 := fun i ↦ by
    have hnorm := hρ_dom (μ i : ℂ)
      (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm.trans hρ_le
  rw [← hmap_eq]
  by_cases hμ2 : 0 ≤ μ 2
  · refine isCentrosymNonnegSpectrum_of_one_neg_real μ hanti (fun i hi ↦ ?_) hreal'
    have hi2 : i ≤ 2 := by fin_cases i <;> simp at hi ⊢
    exact hμ2.trans (hanti hi2)
  · push Not at hμ2
    have hμ3 : μ 3 ≤ μ 2 := hanti (by decide : (2 : Fin 4) ≤ 3)
    by_cases hμ12 : 0 ≤ μ 1 + μ 2
    · let M₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (μ 0) 0 0 (μ 1)
      let M₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (μ 3) 0 0 (μ 2)
      have hadd : ∀ r s, 0 ≤ (M₁ + M₂) r s := by
        rw [show M₁ + M₂ = mat2 (μ 0 + μ 3) 0 0 (μ 1 + μ 2) by
          ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2]]
        exact (mat2_nonneg_iff _ _ _ _).mpr
          ⟨by linarith [neg_abs_le (μ 3), hdom 3], le_rfl, le_rfl, hμ12⟩
      have hsub : ∀ r s, 0 ≤ (M₁ - M₂) r s := by
        rw [show M₁ - M₂ = mat2 (μ 0 - μ 3) 0 0 (μ 1 - μ 2) by
          ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2]]
        exact (mat2_nonneg_iff _ _ _ _).mpr
          ⟨by linarith [le_abs_self (μ 3), hdom 3], le_rfl, le_rfl,
            by linarith [hanti (by decide : (1 : Fin 4) ≤ 2)]⟩
      obtain ⟨hcs, hnn, hroots⟩ := centrosymEvenBlock_fin_four_of_sum_diff hadd hsub
        (mat2_charpoly_roots_of_trace_det (μ 0) (μ 1) rfl (by ring))
        (mat2_charpoly_roots_of_trace_det (μ 3) (μ 2) rfl (by ring))
      refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨_, hcs, hnn, ?_⟩
      rw [hroots, multiset_map_fin_four]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    · push Not at hμ12
      let M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
        mat2 (-μ 2) 1 (-(μ 1 + μ 2) * (μ 0 + μ 2)) (μ 0 + μ 1 + μ 2)
      let M₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (μ 2) 0 0 (μ 3)
      have hprod : 0 ≤ -(μ 1 + μ 2) * (μ 0 + μ 2) :=
        mul_nonneg (by linarith) (by linarith [neg_abs_le (μ 2), hdom 2])
      have hadd : ∀ r s, 0 ≤ (M₁ + M₂) r s := by
        rw [show M₁ + M₂ =
            mat2 0 1 (-(μ 1 + μ 2) * (μ 0 + μ 2)) (μ 0 + μ 1 + μ 2 + μ 3) by
          ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2]]
        exact (mat2_nonneg_iff _ _ _ _).mpr ⟨le_rfl, zero_le_one, hprod, hsum⟩
      have hsub : ∀ r s, 0 ≤ (M₁ - M₂) r s := by
        rw [show M₁ - M₂ =
            mat2 (-2 * μ 2) 1 (-(μ 1 + μ 2) * (μ 0 + μ 2)) (μ 0 + μ 1 + μ 2 - μ 3) by
          ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2]; ring]
        exact (mat2_nonneg_iff _ _ _ _).mpr ⟨by linarith, zero_le_one, hprod, by linarith⟩
      obtain ⟨hcs, hnn, hroots⟩ := centrosymEvenBlock_fin_four_of_sum_diff hadd hsub
        (mat2_charpoly_roots_of_trace_det (μ 0) (μ 1) (by ring) (by ring))
        (mat2_charpoly_roots_of_trace_det (μ 2) (μ 3) rfl (by ring))
      refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨_, hcs, hnn, ?_⟩
      rw [hroots, multiset_map_fin_four]

/-- For lists of four real numbers, realizability by a `4 × 4` entrywise nonnegative
centrosymmetric matrix is equivalent to realizability by a `4 × 4` entrywise nonnegative
matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_fin_four_real_iff (lam : Fin 4 → ℝ) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 4)
        (Finset.univ.val.map fun i ↦ (lam i : ℂ)) ↔
      IsNonnegSpectrum (n := 4) (Finset.univ.val.map fun i ↦ (lam i : ℂ)) :=
  ⟨fun h ↦ h.isNonnegSpectrum,
    isCentrosymNonnegSpectrum_fin_four_real_of_isNonnegSpectrum lam⟩

end RealAndOrderFour

/-! ### 3. Order-four prescribed-diagonal realizations (real and complex) -/

section OrderFourPrescribedDiag

/-- **Sufficient condition for `4 × 4` real centrosymmetric realization with prescribed
diagonal**: if `0 ≤ ω₁, ω₂`, `ω₁ + ω₂ = (lam₁ + lam₂ + lam₃ + lam₄) / 2`, `lam₃ ≤ ω₁`,
`lam₄ ≤ ω₂`, and `lam₁ * lam₂ ≤ (2 * ω₁ - lam₃) * (2 * ω₂ - lam₄)`, then there exists a `4 × 4`
entrywise nonnegative centrosymmetric real matrix with eigenvalues `{lam₁, lam₂, lam₃, lam₄}` and
diagonal `![ω₁, ω₂, ω₂, ω₁]`. -/
theorem Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_diag
    {lam₁ lam₂ lam₃ lam₄ ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (htr : ω₁ + ω₂ = (lam₁ + lam₂ + lam₃ + lam₄) / 2) (h₃ : lam₃ ≤ ω₁) (h₄ : lam₄ ≤ ω₂)
    (hdet : lam₁ * lam₂ ≤ (2 * ω₁ - lam₃) * (2 * ω₂ - lam₄)) :
    ∃ C : Matrix (Fin 4) (Fin 4) ℝ,
      C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧
        (C.map Complex.ofReal).charpoly.roots =
          {(lam₁ : ℂ), (lam₂ : ℂ), (lam₃ : ℂ), (lam₄ : ℂ)} ∧
        ∀ i, C i i = ![ω₁, ω₂, ω₂, ω₁] i := by
  let δ : ℝ := (2 * ω₁ - lam₃) * (2 * ω₂ - lam₄) - lam₁ * lam₂
  have hδ : 0 ≤ δ := sub_nonneg.mpr hdet
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (2 * ω₁ - lam₃) 1 δ (2 * ω₂ - lam₄)
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 lam₃ 0 0 lam₄
  have hA_eq : (1 / 2 : ℝ) • (M₁ + M₂) = mat2 ω₁ (1 / 2) (δ / 2) ω₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₂, mat2]; ring
  have hadd : ∀ r s, 0 ≤ (M₁ + M₂) r s := by
    rw [show M₁ + M₂ = mat2 (2 * ω₁) 1 δ (2 * ω₂) by
      ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2]]
    exact (mat2_nonneg_iff _ _ _ _).mpr ⟨by linarith, zero_le_one, hδ, by linarith⟩
  have hsub : ∀ r s, 0 ≤ (M₁ - M₂) r s := by
    rw [show M₁ - M₂ = mat2 (2 * (ω₁ - lam₃)) 1 δ (2 * (ω₂ - lam₄)) by
      ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2] <;> ring]
    exact (mat2_nonneg_iff _ _ _ _).mpr ⟨by linarith, zero_le_one, hδ, by linarith⟩
  obtain ⟨hcs, hnn, hroots⟩ := centrosymEvenBlock_fin_four_of_sum_diff hadd hsub
    (mat2_charpoly_roots_of_trace_det lam₁ lam₂ (by linarith) (by dsimp [δ]; ring))
    (mat2_charpoly_roots_of_trace_det lam₃ lam₄ rfl (by ring))
  refine ⟨_, hcs, hnn, hroots, ?_⟩
  rw [hA_eq]
  exact centrosymEvenBlock_mat2_diag ω₁ (1 / 2) (δ / 2) ω₂ _

/-- **Exact diagonal realizability equivalence for `4 × 4` real Suleimanova spectra**: when
`lam₂, lam₃, lam₄ ≤ 0`, `{lam₁, lam₂, lam₃, lam₄}` is realizable by a `4 × 4` entrywise
nonnegative centrosymmetric matrix with diagonal `![ω₁, ω₂, ω₂, ω₁]` if and only if
`0 ≤ ω₁ ≤ lam₁`, `0 ≤ ω₂ ≤ lam₁`, and `ω₁ + ω₂ = (lam₁ + lam₂ + lam₃ + lam₄) / 2`. -/
theorem Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_real_suleimanova_diag_iff
    {lam₁ lam₂ lam₃ lam₄ : ℝ} (h₂ : lam₂ ≤ 0) (h₃ : lam₃ ≤ 0) (h₄ : lam₄ ≤ 0) (ω₁ ω₂ : ℝ) :
    (∃ C : Matrix (Fin 4) (Fin 4) ℝ,
      C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧
        (C.map Complex.ofReal).charpoly.roots =
          {(lam₁ : ℂ), (lam₂ : ℂ), (lam₃ : ℂ), (lam₄ : ℂ)} ∧
        ∀ i, C i i = ![ω₁, ω₂, ω₂, ω₁] i) ↔
      0 ≤ ω₁ ∧ ω₁ ≤ lam₁ ∧ 0 ≤ ω₂ ∧ ω₂ ≤ lam₁ ∧
        ω₁ + ω₂ = (lam₁ + lam₂ + lam₃ + lam₄) / 2 := by
  constructor
  · rintro ⟨C, -, hnn, hroots, hdiag⟩
    have hω₁ : 0 ≤ ω₁ := by simpa [hdiag 0] using hnn 0 0
    have hω₂ : 0 ≤ ω₂ := by simpa [hdiag 1] using hnn 1 1
    have htr_re := trace_eq_sum_of_roots_four hroots hdiag
    have htr : ω₁ + ω₂ = (lam₁ + lam₂ + lam₃ + lam₄) / 2 := by
      simp only [Complex.add_re, Complex.ofReal_re] at htr_re; linarith
    exact ⟨hω₁, by linarith, hω₂, by linarith, htr⟩
  · rintro ⟨hω₁, -, hω₂, -, htr⟩
    have hlam₁ : 0 ≤ lam₁ := by linarith
    have hdet : lam₁ * lam₂ ≤ (2 * ω₁ - lam₃) * (2 * ω₂ - lam₄) :=
      (mul_nonpos_of_nonneg_of_nonpos hlam₁ h₂).trans (mul_nonneg (by linarith) (by linarith))
    exact exists_centrosymNonneg_fin_four_real_diag hω₁ hω₂ htr (h₃.trans hω₁) (h₄.trans hω₂) hdet

/-- **Sufficient condition for `4 × 4` complex centrosymmetric realization with prescribed
diagonal**: if `0 ≤ ω₁, ω₂`, `(lam₁ + lam₂ + 2 * a) / 2 = ω₁ + ω₂`,
`lam₁ * lam₂ + b ^ 2 ≤ (2 * ω₁ - a) * (2 * ω₂ - a)`, `a ≤ ω₁`, and `a ≤ ω₂`, then there exists a
`4 × 4` entrywise nonnegative centrosymmetric real matrix with eigenvalues
`{lam₁, lam₂, a + b * I, a - b * I}` and diagonal `![ω₁, ω₂, ω₂, ω₁]`. -/
theorem Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_complex_diag
    {lam₁ lam₂ a b ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (htr : (lam₁ + lam₂ + 2 * a) / 2 = ω₁ + ω₂)
    (hdet : lam₁ * lam₂ + b ^ 2 ≤ (2 * ω₁ - a) * (2 * ω₂ - a))
    (ha₁ : a ≤ ω₁) (ha₂ : a ≤ ω₂) :
    ∃ C : Matrix (Fin 4) (Fin 4) ℝ,
      C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧
        (C.map Complex.ofReal).charpoly.roots =
          {(lam₁ : ℂ), (lam₂ : ℂ), (a : ℂ) + (b : ℂ) * Complex.I,
            (a : ℂ) - (b : ℂ) * Complex.I} ∧
        ∀ i, C i i = ![ω₁, ω₂, ω₂, ω₁] i := by
  let δ : ℝ := (2 * ω₁ - a) * (2 * ω₂ - a) - lam₁ * lam₂
  have hδ_sub : 0 ≤ δ - b ^ 2 := by dsimp [δ]; linarith
  have hδ_add : 0 ≤ δ + b ^ 2 := by have hb2 : 0 ≤ b ^ 2 := sq_nonneg b; linarith
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (2 * ω₁ - a) 1 δ (2 * ω₂ - a)
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 a 1 (-(b ^ 2)) a
  have hA_eq : (1 / 2 : ℝ) • (M₁ + M₂) = mat2 ω₁ 1 ((δ - b ^ 2) / 2) ω₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₂, mat2]; all_goals ring
  have hadd : ∀ r s, 0 ≤ (M₁ + M₂) r s := by
    rw [show M₁ + M₂ = mat2 (2 * ω₁) 2 (δ - b ^ 2) (2 * ω₂) by
      ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2]; all_goals ring]
    exact (mat2_nonneg_iff _ _ _ _).mpr ⟨by linarith, by norm_num, hδ_sub, by linarith⟩
  have hsub : ∀ r s, 0 ≤ (M₁ - M₂) r s := by
    rw [show M₁ - M₂ = mat2 (2 * (ω₁ - a)) 0 (δ + b ^ 2) (2 * (ω₂ - a)) by
      ext u v; fin_cases u <;> fin_cases v <;> simp [M₁, M₂, mat2]; all_goals ring]
    exact (mat2_nonneg_iff _ _ _ _).mpr ⟨by linarith, le_rfl, hδ_add, by linarith⟩
  obtain ⟨hcs, hnn, hroots⟩ := centrosymEvenBlock_fin_four_of_sum_diff hadd hsub
    (mat2_charpoly_roots_of_trace_det lam₁ lam₂ (by linarith) (by dsimp [δ]; ring))
    (mat2_charpoly_roots_complex_pair a b)
  refine ⟨_, hcs, hnn, hroots, ?_⟩
  rw [hA_eq]
  exact centrosymEvenBlock_mat2_diag ω₁ 1 ((δ - b ^ 2) / 2) ω₂ _

/-- In the order-four complex Suleimanova regime (`lam₂ ≤ 0`,
`(a : ℂ) + (b : ℂ) * Complex.I ∈ suleimanovaSector`, `0 ≤ lam₁ + lam₂ + 2 * a`), both
Soto–Rojo spectral inequalities `0 ≤ lam₁ + lam₂ - 2 * |a|` and `0 ≤ lam₁ - lam₂ - 2 * b` hold
automatically. -/
theorem Papers.arxiv_1902_09354.suleimanova_fin_four_complex_bounds
    {lam₁ lam₂ a b : ℝ} (h₂ : lam₂ ≤ 0)
    (hz : (a : ℂ) + (b : ℂ) * Complex.I ∈ suleimanovaSector)
    (htr : 0 ≤ lam₁ + lam₂ + 2 * a) :
    0 ≤ lam₁ + lam₂ - 2 * |a| ∧ 0 ≤ lam₁ - lam₂ - 2 * b := by
  rw [mem_suleimanovaSector_iff] at hz
  have ha : a ≤ 0 := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hz.1
  have hb : |b| ≤ |a| := by
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im] using hz.2
  have habs : |a| = -a := abs_of_nonpos ha
  have hb_le : b ≤ -a := (le_abs_self b).trans (habs ▸ hb)
  exact ⟨by rw [habs]; linarith, by linarith⟩

/-- **Exact diagonal realizability equivalence for `4 × 4` complex Suleimanova spectra**: when
`lam₂ ≤ 0` and `(a : ℂ) + (b : ℂ) * Complex.I ∈ suleimanovaSector`,
`{lam₁, lam₂, a + b * I, a - b * I}` is realizable by a `4 × 4` entrywise nonnegative
centrosymmetric matrix with diagonal `![ω₁, ω₂, ω₂, ω₁]` if and only if
`0 ≤ ω₁ ≤ lam₁`, `0 ≤ ω₂ ≤ lam₁`, and `(lam₁ + lam₂ + 2 * a) / 2 = ω₁ + ω₂`. -/
theorem Papers.arxiv_1902_09354.exists_centrosymNonneg_fin_four_complex_suleimanova_diag_iff
    {lam₁ lam₂ a b : ℝ} (h₂ : lam₂ ≤ 0)
    (hz : (a : ℂ) + (b : ℂ) * Complex.I ∈ suleimanovaSector) (ω₁ ω₂ : ℝ) :
    (∃ C : Matrix (Fin 4) (Fin 4) ℝ,
      C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧
        (C.map Complex.ofReal).charpoly.roots =
          {(lam₁ : ℂ), (lam₂ : ℂ), (a : ℂ) + (b : ℂ) * Complex.I,
            (a : ℂ) - (b : ℂ) * Complex.I} ∧
        ∀ i, C i i = ![ω₁, ω₂, ω₂, ω₁] i) ↔
      0 ≤ ω₁ ∧ ω₁ ≤ lam₁ ∧ 0 ≤ ω₂ ∧ ω₂ ≤ lam₁ ∧
        (lam₁ + lam₂ + 2 * a) / 2 = ω₁ + ω₂ := by
  rw [mem_suleimanovaSector_iff] at hz
  have ha : a ≤ 0 := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hz.1
  have hb : |b| ≤ |a| := by
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im] using hz.2
  constructor
  · rintro ⟨C, -, hnn, hroots, hdiag⟩
    have hω₁ : 0 ≤ ω₁ := by simpa [hdiag 0] using hnn 0 0
    have hω₂ : 0 ≤ ω₂ := by simpa [hdiag 1] using hnn 1 1
    have htr_re := trace_eq_sum_of_roots_four hroots hdiag
    have htr : (lam₁ + lam₂ + 2 * a) / 2 = ω₁ + ω₂ := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, sub_zero,
        add_zero] at htr_re
      linarith
    exact ⟨hω₁, by linarith, hω₂, by linarith, htr⟩
  · rintro ⟨hω₁, -, hω₂, -, htr⟩
    have hlam₁ : 0 ≤ lam₁ := by linarith
    have hdet : lam₁ * lam₂ + b ^ 2 ≤ (2 * ω₁ - a) * (2 * ω₂ - a) := by
      nlinarith [sq_le_sq.mpr hb, mul_nonpos_of_nonneg_of_nonpos hlam₁ h₂]
    exact exists_centrosymNonneg_fin_four_complex_diag hω₁ hω₂ htr hdet
      (ha.trans hω₁) (ha.trans hω₂)

end OrderFourPrescribedDiag
