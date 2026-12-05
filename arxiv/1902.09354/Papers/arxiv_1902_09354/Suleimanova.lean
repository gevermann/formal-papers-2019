/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_09354.Preliminaries

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Suleimanova Spectra and Centrosymmetric Nonnegative Realizability

Formalizes Section 3 (Part 2) of *Centrosymmetric nonnegative realization of spectra*
(Ana I. Julio, Oscar Rojo, Ricardo L. Soto, `arXiv:1902.09354v1`), characterizing when a spectrum
of Suleimanova type is realizable by an entrywise nonnegative centrosymmetric real matrix.

## Main declarations

* `Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum.perron_shift`: shifting the Perron
  eigenvalue of a centrosymmetric nonnegative spectrum by `ε ≥ 0` preserves centrosymmetric
  nonnegative realizability.
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_iff`: complete
  characterization of centrosymmetric nonnegative realizability for Suleimanova spectra with `r ≥ 1`
  real eigenvalues and `m` conjugate pairs, excluding the anomalous case `r = 1 ∧ Odd m` (for
  non-real pairs).
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_two_real`: realizable
  Suleimanova spectra with two real eigenvalues and `m` conjugate pairs are centrosymmetric
  nonnegatively realizable.
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_even_real`: realizable
  Suleimanova spectra with an even number `r ≥ 2` of real eigenvalues are centrosymmetric
  nonnegatively realizable.
* `Papers.arxiv_1902_09354.cor3_1_odd_r_counterexample`: concrete `Fin 3` counterexample
  (`r = 1, m = 1`, spectrum `{2, -1 + i, -1 - i}`) showing the necessity of `r ≥ 2`, `Even r`,
  and `¬ (r = 1 ∧ Odd m)`.
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_one_real_even_pairs`: realizable
  Suleimanova spectra with one real eigenvalue and an even number `m` of conjugate pairs are
  centrosymmetric nonnegatively realizable.
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_odd_real`: realizable
  Suleimanova spectra with an odd number `p` of real eigenvalues and `m` conjugate pairs, excluding
  `p = 1 ∧ Odd m`, are centrosymmetric nonnegatively realizable.
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_real_suleimanova`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_real_suleimanova_iff`: every realizable
  real Suleimanova spectrum is centrosymmetric nonnegatively realizable.

## Source correspondence

Corresponds to Section 3 ( through ) of
`main.tex` (`arXiv:1902.09354v1`, lines 742–992):
*  (`main.tex:744–758`):
  `Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum.perron_shift`.
* Master Suleimanova characterization (`main.tex:761–765`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_iff`.
*  (`main.tex:771–835`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_two_real`.
*  (`main.tex:836–873`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_even_real`,
  `Papers.arxiv_1902_09354.cor3_1_odd_r_counterexample`.
*  (`main.tex:876–936`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_one_real_even_pairs`.
* Odd-real corollary (`main.tex:937–987`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_odd_real`.
*  (`main.tex:988–992`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_real_suleimanova`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_real_suleimanova_iff`.

## Formalization Notes

*  (`main.tex:839–842`, `arXiv:1902.09354v1`): the formal `\begin{corollary}`
  statement omits the hypotheses `r ≥ 2` and `Even r` stated in the immediately preceding prose
  (`main.tex:836`). Without those hypotheses (in particular at `r = 1, m = 1`), the spectrum
  `{2, -1 + i, -1 - i}` satisfies every condition inside `\begin{corollary}` yet admits no `3 × 3`
  centrosymmetric nonnegative realization (formalized in
  `Papers.arxiv_1902_09354.cor3_1_odd_r_counterexample` and included in
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_even_real`).
* Unlabelled odd-real corollary (`main.tex:939–945`, `arXiv:1902.09354v1`): the formal
  `\begin{corollary}` statement omits both `Odd p` (stated in `main.tex:937`) and the exclusion
  `¬ (p = 1 ∧ Odd m)` (needed for the odd-`m` case in `main.tex:984` and noted in
  `main.tex:762–765`). At `p = 1, m = 1`, the same spectrum `{2, -1 + i, -1 - i}` satisfies every
  condition inside `\begin{corollary}` while failing centrosymmetric nonnegative realizability
  (formalized in `Papers.arxiv_1902_09354.cor3_1_odd_r_counterexample` and included in
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_odd_real`).
-/

@[expose] public section

open Matrix Polynomial Papers.arxiv_1902_09354
open scoped NNReal ENNReal

/-! ### 1. Perron Eigenvalue Shift for Centrosymmetric Nonnegative Spectra -/

section PerronShift

private lemma perronRoot_eq_of_charpoly_roots_cons {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} {S : Multiset ℂ} (hβ : 0 ≤ β)
    (hdom : ∀ z ∈ S, ‖z‖ ≤ β)
    (hroots : (A.map Complex.ofReal).charpoly.roots = (β : ℂ) ::ₘ S) :
    perronRoot A = β := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal β := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · have hz_roots : z ∈ (A.map Complex.ofReal).charpoly.roots := by
        rw [Polynomial.mem_roots (charpoly_monic _).ne_zero]
        exact mem_spectrum_iff_isRoot_charpoly.mp hz
      rw [hroots, Multiset.mem_cons] at hz_roots
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      rcases hz_roots with rfl | hzS
      · simp [Complex.norm_real, Real.norm_of_nonneg hβ]
      · exact ENNReal.ofReal_le_ofReal (hdom z hzS)
    · have hβ_spec : (β : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
        mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots
          (by rw [hroots]; exact Multiset.mem_cons_self _ _))
      refine le_iSup₂_of_le (β : ℂ) hβ_spec ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hβ]
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hβ]

/-- Shifting the Perron eigenvalue `lam₁` (dominating `‖z‖` for all `z ∈ S`) of a centrosymmetric
nonnegative spectrum `((lam₁ : ℂ) ::ₘ S)` by `ε ≥ 0` preserves centrosymmetric nonnegative
realizability. -/
theorem Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum.perron_shift
    {n : ℕ} {lam₁ ε : ℝ} {S : Multiset ℂ}
    (h : Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) ((lam₁ : ℂ) ::ₘ S))
    (hdom : ∀ z ∈ S, ‖z‖ ≤ lam₁) (hε : 0 ≤ ε) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) (((lam₁ + ε : ℝ) : ℂ) ::ₘ S) := by
  obtain ⟨C, hC, hnn, hroots⟩ := (isCentrosymNonnegSpectrum_iff _).mp h
  have hcard : S.card + 1 = n := by simpa using h.card_eq
  have hn : 0 < n := by omega
  have hlam₁ : 0 ≤ lam₁ := by
    by_cases hS : S = 0
    · simpa [hS] using h.isNonnegSpectrum.sum_nonneg.1
    · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hS
      exact (norm_nonneg z).trans (hdom z hz)
  have hρ : perronRoot C = lam₁ := perronRoot_eq_of_charpoly_roots_cons hlam₁ hdom hroots
  obtain ⟨v, hv_nn, hv0, hv_sym, hv_eig⟩ :=
    centrosym_exists_symmetric_perronEigenvector hn hC hnn
  rw [hρ] at hv_eig
  have hvv_pos : 0 < v ⬝ᵥ v := by
    have hne : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let q : Fin n → ℝ := (ε / (v ⬝ᵥ v)) • v
  have hq_sym : exchangeMatrix n ℝ *ᵥ q = q := by rw [mulVec_smul, hv_sym]
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ mul_nonneg (div_nonneg hε hvv_pos.le) (hv_nn i)
  have hvq : v ⬝ᵥ q = ε := by
    simp only [q, dotProduct_smul, smul_eq_mul]
    rw [mul_comm, mul_div_cancel₀ _ hvv_pos.ne']
  refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨C + vecMulVec v q, ?_, ?_, ?_⟩
  · exact hC.add (isCentrosym_vecMulVec hv_sym hq_sym)
  · exact fun i j ↦ add_nonneg (hnn i j) (mul_nonneg (hv_nn i) (hq_nn j))
  · have hbr := brauer_charpoly_roots_map_ofReal_eq_cons C v lam₁ q hv0 hv_eig hroots
    rwa [hvq, ← Complex.ofReal_add] at hbr

end PerronShift

/-! ### 2. Master Centrosymmetric Suleimanova Realization Engine -/

section GluingEngine

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

private lemma trace_eq_real_sum_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace = (A.map Complex.ofReal).charpoly.roots.sum.re := by
  have htr : (A.trace : ℂ) = (A.map Complex.ofReal).charpoly.roots.sum := by
    rw [← trace_eq_sum_roots_charpoly]; simp [trace]
  simpa using congrArg Complex.re htr

private lemma roots_map_ofReal_mul {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (B : Matrix β β ℝ) {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hchar : C.charpoly = A.charpoly * B.charpoly) :
    (C.map Complex.ofReal).charpoly.roots =
      (A.map Complex.ofReal).charpoly.roots + (B.map Complex.ofReal).charpoly.roots := by
  have hcharC : (C.map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly * (B.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, hchar, Polynomial.map_mul, ← charpoly_map_ofReal,
      ← charpoly_map_ofReal]
  have hne : (A.map Complex.ofReal).charpoly * (B.map Complex.ofReal).charpoly ≠ 0 :=
    mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  rw [hcharC, Polynomial.roots_mul hne]

private lemma split_from_col_dom {h : ℕ} {M₁ M₂ : Matrix (Fin h) (Fin h) ℝ}
    (hM₁ : ∀ i j, -M₂ j j ≤ M₁ i j) (hM₂ : ∀ i j, |M₂ i j| ≤ -M₂ j j) :
    let A : Matrix (Fin h) (Fin h) ℝ := (1 / 2 : ℝ) • (M₁ + M₂)
    let B : Matrix (Fin h) (Fin h) ℝ := (1 / 2 : ℝ) • (exchangeMatrix h ℝ * (M₁ - M₂))
    (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
      A + exchangeMatrix h ℝ * B = M₁ ∧ A - exchangeMatrix h ℝ * B = M₂ := by
  intro A B
  have hbound : ∀ i j, |M₂ i j| ≤ M₁ i j := fun i j ↦ (hM₂ i j).trans (hM₁ i j)
  have hJB : exchangeMatrix h ℝ * B = (1 / 2 : ℝ) • (M₁ - M₂) := by
    simp only [B, Matrix.mul_smul, ← Matrix.mul_assoc, exchangeMatrix_mul_exchangeMatrix,
      Matrix.one_mul]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
  · have hle := (abs_le.mp (hbound i j)).1
    simp only [A, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linarith
  · have hle := (abs_le.mp (hbound i.rev j)).2
    simp only [B, Matrix.smul_apply, exchangeMatrix_mul_apply, Matrix.sub_apply, smul_eq_mul]
    linarith
  · rw [hJB]; ext i j; simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  · rw [hJB]; ext i j; simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring

private lemma even_gluing_realize {h : ℕ} {S₁ : Multiset ℂ}
    (hcard₁ : S₁.card + 1 = h) (hstar₁ : S₁.map star = S₁)
    (hsec₁ : ∀ z ∈ S₁, z ∈ suleimanovaSector)
    {M₂ : Matrix (Fin h) (Fin h) ℝ} (hM₂ : ∀ i j, |M₂ i j| ≤ -M₂ j j) :
    IsCentrosymNonnegSpectrum (n := 2 * h)
      (((-(S₁ + (M₂.map Complex.ofReal).charpoly.roots).sum.re : ℝ) : ℂ) ::ₘ
        (S₁ + (M₂.map Complex.ofReal).charpoly.roots)) := by
  let S₂ := (M₂.map Complex.ofReal).charpoly.roots
  let S := S₁ + S₂
  let ω : Fin h → ℝ := fun j ↦ -M₂ j j
  have hω_nn : ∀ j, 0 ≤ ω j := fun j ↦ (abs_nonneg _).trans (hM₂ j j)
  have hω_sum : ∑ j, ω j = -S.sum.re + S₁.sum.re := by
    have htr : M₂.trace = S₂.sum.re := trace_eq_real_sum_roots M₂
    have hsum_re : S.sum.re = S₁.sum.re + S₂.sum.re := by simp [S]
    calc ∑ j, ω j = -M₂.trace := by simp [ω, trace, Finset.sum_neg_distrib]
      _ = -S₂.sum.re := by rw [htr]
      _ = -S.sum.re + S₁.sum.re := by linarith
  obtain ⟨M₁, -, hM₁_ge, -, hM₁_roots⟩ :=
    exists_nonneg_diag_and_col_ge_of_suleimanova hcard₁ hstar₁ hsec₁ hω_nn hω_sum
  obtain ⟨hAnn, hBnn, hAdd, hSub⟩ := split_from_col_dom hM₁_ge hM₂
  let A := (1 / 2 : ℝ) • (M₁ + M₂)
  let B := (1 / 2 : ℝ) • (exchangeMatrix h ℝ * (M₁ - M₂))
  refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨centrosymEvenBlock A B,
    isCentrosym_centrosymEvenBlock A B,
    (centrosymEvenBlock_nonneg_iff A B).mpr ⟨hAnn, hBnn⟩, ?_⟩
  have hchar : (centrosymEvenBlock A B).charpoly = M₁.charpoly * M₂.charpoly := by
    rw [charpoly_centrosymEvenBlock, hAdd, hSub]
  rw [roots_map_ofReal_mul M₁ M₂ (centrosymEvenBlock A B) hchar, hM₁_roots, Multiset.cons_add]

private lemma odd_gluing_realize {h : ℕ} {S₁ : Multiset ℂ}
    (hcard₁ : S₁.card = h) (hstar₁ : S₁.map star = S₁)
    (hsec₁ : ∀ z ∈ S₁, z ∈ suleimanovaSector)
    {M₂ : Matrix (Fin h) (Fin h) ℝ} (hM₂ : ∀ i j, |M₂ i j| ≤ -M₂ j j) :
    IsCentrosymNonnegSpectrum (n := 2 * h + 1)
      (((-(S₁ + (M₂.map Complex.ofReal).charpoly.roots).sum.re : ℝ) : ℂ) ::ₘ
        (S₁ + (M₂.map Complex.ofReal).charpoly.roots)) := by
  let S₂ := (M₂.map Complex.ofReal).charpoly.roots
  let S := S₁ + S₂
  let ω : Fin (h + 1) → ℝ :=
    Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun j : Fin h ↦ -M₂ j j) ∘ (finOneSumFinEquiv h).symm
  have hω_nn : ∀ u, 0 ≤ ω u := fun u ↦ by
    obtain ⟨u, rfl⟩ := (finOneSumFinEquiv h).surjective u
    rcases u with k | j
    · simp [ω]
    · simp only [ω, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact (abs_nonneg _).trans (hM₂ j j)
  have hω_sum : ∑ u, ω u = -S.sum.re + S₁.sum.re := by
    have htr : M₂.trace = S₂.sum.re := trace_eq_real_sum_roots M₂
    have hsum_re : S.sum.re = S₁.sum.re + S₂.sum.re := by simp [S]
    rw [← (finOneSumFinEquiv h).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [ω, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      zero_add, Finset.sum_neg_distrib]
    change -M₂.trace = -S.sum.re + S₁.sum.re
    rw [htr]; linarith
  have hcard₁' : S₁.card + 1 = h + 1 := by omega
  obtain ⟨M₁, -, hM₁_ge, hM₁_diag, hM₁_roots⟩ :=
    exists_nonneg_diag_and_col_ge_of_suleimanova hcard₁' hstar₁ hsec₁ hω_nn hω_sum
  let y : Fin h → ℝ := fun j ↦
    (Real.sqrt 2)⁻¹ * M₁ (finOneSumFinEquiv h (Sum.inl 0)) (finOneSumFinEquiv h (Sum.inr j))
  let x : Fin h → ℝ := fun i ↦
    (Real.sqrt 2)⁻¹ * M₁ (finOneSumFinEquiv h (Sum.inr i)) (finOneSumFinEquiv h (Sum.inl 0))
  let M₁_sub : Matrix (Fin h) (Fin h) ℝ :=
    of fun i j ↦ M₁ (finOneSumFinEquiv h (Sum.inr i)) (finOneSumFinEquiv h (Sum.inr j))
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) ?_
    have hge := hM₁_ge (finOneSumFinEquiv h (Sum.inr i)) (finOneSumFinEquiv h (Sum.inl 0))
    simpa [ω] using hge
  have hy_nn : ∀ j, 0 ≤ y j := fun j ↦ by
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) ?_
    have hge := hM₁_ge (finOneSumFinEquiv h (Sum.inl 0)) (finOneSumFinEquiv h (Sum.inr j))
    have hωj : ω (finOneSumFinEquiv h (Sum.inr j)) = -M₂ j j := by simp [ω]
    exact ((abs_nonneg _).trans (hM₂ j j)).trans (hωj ▸ hge)
  have hM₁_sub_ge : ∀ i j, -M₂ j j ≤ M₁_sub i j := fun i j ↦ by
    have hge := hM₁_ge (finOneSumFinEquiv h (Sum.inr i)) (finOneSumFinEquiv h (Sum.inr j))
    simpa [ω, M₁_sub] using hge
  obtain ⟨hAnn, hBnn, hAdd, hSub⟩ := split_from_col_dom hM₁_sub_ge hM₂
  let A := (1 / 2 : ℝ) • (M₁_sub + M₂)
  let B := (1 / 2 : ℝ) • (exchangeMatrix h ℝ * (M₁_sub - M₂))
  have hborder : centrosymOddBorderLeft A B x y 0 = M₁ := by
    ext u v
    obtain ⟨u, rfl⟩ := (finOneSumFinEquiv h).surjective u
    obtain ⟨v, rfl⟩ := (finOneSumFinEquiv h).surjective v
    have hs2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    rcases u with k | i <;> rcases v with l | j
    · rcases Subsingleton.elim k 0 with rfl
      rcases Subsingleton.elim l 0 with rfl
      have hdiag0 := hM₁_diag (finOneSumFinEquiv h (Sum.inl 0))
      have hω0 : ω (finOneSumFinEquiv h (Sum.inl 0)) = 0 := by simp [ω]
      rw [centrosymOddBorderLeft_apply_inl_inl, hdiag0, hω0]
    · rcases Subsingleton.elim k 0 with rfl
      rw [centrosymOddBorderLeft_apply_inl_inr]
      simp only [y]; rw [← mul_assoc, hs2, one_mul]
    · rcases Subsingleton.elim l 0 with rfl
      rw [centrosymOddBorderLeft_apply_inr_inl]
      simp only [x]; rw [← mul_assoc, hs2, one_mul]
    · rw [centrosymOddBorderLeft_apply_inr_inr, hAdd]; rfl
  refine (isCentrosymNonnegSpectrum_iff _).mpr ⟨centrosymOddBlock A B x y 0,
    isCentrosym_centrosymOddBlock A B x y 0,
    (centrosymOddBlock_nonneg_iff A B x y 0).mpr ⟨hAnn, hBnn, hx_nn, hy_nn, le_rfl⟩, ?_⟩
  have hchar : (centrosymOddBlock A B x y 0).charpoly = M₁.charpoly * M₂.charpoly := by
    rw [charpoly_centrosymOddBlock_left, hborder, hSub]
  rw [roots_map_ofReal_mul M₁ M₂ (centrosymOddBlock A B x y 0) hchar, hM₁_roots, Multiset.cons_add]

private lemma suleimanovaRotBlock_apply_00 (p : ℝ × ℝ) : suleimanovaRotBlock p 0 0 = p.1 := rfl
private lemma suleimanovaRotBlock_apply_01 (p : ℝ × ℝ) : suleimanovaRotBlock p 0 1 = -p.2 := rfl
private lemma suleimanovaRotBlock_apply_10 (p : ℝ × ℝ) : suleimanovaRotBlock p 1 0 = p.2 := rfl
private lemma suleimanovaRotBlock_apply_11 (p : ℝ × ℝ) : suleimanovaRotBlock p 1 1 = p.1 := rfl

private lemma charpoly_blockDiagonal {o n R : Type*} [Fintype o] [DecidableEq o] [Fintype n]
    [DecidableEq n] [CommRing R] (M : o → Matrix n n R) :
    (blockDiagonal M).charpoly = ∏ j : o, (M j).charpoly := by
  have hcm : (blockDiagonal M).charmatrix = blockDiagonal fun j ↦ (M j).charmatrix := by
    ext ⟨a, j⟩ ⟨b, k⟩
    by_cases hjk : j = k
    · subst hjk; by_cases hab : a = b <;> simp [charmatrix, diagonal, blockDiagonal_apply, hab]
    · simp [charmatrix, diagonal, blockDiagonal_apply, hjk]
  rw [charpoly, hcm, det_blockDiagonal]; rfl

private lemma charpoly_suleimanovaRotBlock_map_ofReal (p : ℝ × ℝ) :
    ((suleimanovaRotBlock p).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        (Polynomial.X - Polynomial.C ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)) := by
  rw [charpoly_fin_two]
  have htr : ((suleimanovaRotBlock p).map Complex.ofReal).trace = 2 * (p.1 : ℂ) := by
    rw [trace_fin_two]
    simp [suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_11]; ring
  have hdet : ((suleimanovaRotBlock p).map Complex.ofReal).det =
      (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
    rw [det_fin_two]
    simp [suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_01,
      suleimanovaRotBlock_apply_10, suleimanovaRotBlock_apply_11]; ring
  have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [htr, hdet, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_pow,
    map_ofNat, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
  calc Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
        (Polynomial.C (p.1 : ℂ) ^ 2 + Polynomial.C (p.2 : ℂ) ^ 2)
      = Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
          (Polynomial.C (p.1 : ℂ) ^ 2 - Polynomial.C (p.2 : ℂ) ^ 2 * (-1)) := by ring
    _ = _ := by rw [← hI2]; ring

private lemma multiset_bind_eq_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    s.val.bind f = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.cons_bind,
      Finset.sum_insert ha, ih]

private lemma multiset_map_eq_sum_singleton {ι α : Type*} [Fintype ι] (f : ι → α) :
    Finset.univ.val.map f = ∑ i : ι, ({f i} : Multiset α) := by
  rw [← multiset_bind_eq_finset_sum]
  simp only [Multiset.bind_singleton]

private lemma multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) : (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

private lemma multiset_real_sum_re {r : ℕ} (lam : Fin r → ℝ) :
    (Finset.univ.val.map fun i ↦ (lam i : ℂ)).sum.re = ∑ i, lam i := by
  rw [multiset_map_eq_sum_singleton]
  have h : ∀ s : Finset (Fin r),
      (∑ i ∈ s, ({(lam i : ℂ)} : Multiset ℂ)).sum.re = ∑ i ∈ s, lam i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, Complex.add_re, ih]
      simp
  exact h Finset.univ

private lemma multiset_cplx_sum_re {m : ℕ} (p : Fin m → ℝ × ℝ) :
    (∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
      ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)).sum.re =
      2 * ∑ j, (p j).1 := by
  have h : ∀ s : Finset (Fin m),
      (∑ j ∈ s, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)).sum.re =
        2 * ∑ j ∈ s, (p j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, Complex.add_re, ih]
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.I_im, Complex.ofReal_im, zero_mul, sub_self, sub_zero, add_zero]
      ring
  exact h Finset.univ

private lemma exists_suleimanova_M₂_block {a b : ℕ} (r_vec : Fin a → ℝ)
    (hr : ∀ i, r_vec i ≤ 0) (p_vec : Fin b → ℝ × ℝ)
    (hp : ∀ j, (p_vec j).1 ≤ 0 ∧ |(p_vec j).2| ≤ |(p_vec j).1|) :
    ∃ M₂ : Matrix (Fin (a + 2 * b)) (Fin (a + 2 * b)) ℝ,
      (∀ i j, |M₂ i j| ≤ -M₂ j j) ∧
      (M₂.map Complex.ofReal).charpoly.roots =
        (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
          ∑ j : Fin b, ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
            ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ) := by
  let e : Fin a ⊕ (Fin 2 × Fin b) ≃ Fin (a + 2 * b) :=
    (Equiv.sumCongr (Equiv.refl (Fin a)) finProdFinEquiv).trans finSumFinEquiv
  let M₂₀ : Matrix (Fin a ⊕ (Fin 2 × Fin b)) (Fin a ⊕ (Fin 2 × Fin b)) ℝ :=
    fromBlocks (diagonal r_vec) 0 0 (blockDiagonal fun j ↦ suleimanovaRotBlock (p_vec j))
  let M₂ := M₂₀.reindex e e
  refine ⟨M₂, fun i j ↦ ?_, ?_⟩
  · have hblk : ∀ u v, |M₂₀ u v| ≤ -M₂₀ v v := by
      rintro (i₁ | ⟨a₁, j₁⟩) (i₂ | ⟨a₂, j₂⟩)
      · by_cases hij : i₁ = i₂
        · subst hij
          simp [M₂₀, abs_of_nonpos (hr i₁)]
        · simp [M₂₀, hij, neg_nonneg.mpr (hr i₂)]
      · fin_cases a₂ <;>
          simp [M₂₀, neg_nonneg.mpr (hp j₂).1, suleimanovaRotBlock_apply_00,
            suleimanovaRotBlock_apply_11]
      · simp [M₂₀, neg_nonneg.mpr (hr i₂)]
      · by_cases hjj : j₁ = j₂
        · subst hjj
          have hab : |(p_vec j₁).2| ≤ -(p_vec j₁).1 := by
            simpa [abs_of_nonpos (hp j₁).1] using (hp j₁).2
          fin_cases a₁ <;> fin_cases a₂ <;>
            simp [M₂₀, suleimanovaRotBlock_apply_00, suleimanovaRotBlock_apply_01,
              suleimanovaRotBlock_apply_10, suleimanovaRotBlock_apply_11,
              abs_of_nonpos (hp j₁).1, hab]
        · fin_cases a₂ <;>
            simp [M₂₀, blockDiagonal_apply_ne _ _ _ hjj, suleimanovaRotBlock_apply_00,
              suleimanovaRotBlock_apply_11, neg_nonneg.mpr (hp j₂).1]
    exact hblk (e.symm i) (e.symm j)
  · have hmap : M₂.map Complex.ofReal = (M₂₀.map Complex.ofReal).reindex e e := by
      ext i j; simp [M₂]
    have hchar : M₂₀.charpoly =
        (diagonal r_vec).charpoly *
          (blockDiagonal fun j ↦ suleimanovaRotBlock (p_vec j)).charpoly :=
      charpoly_fromBlocks_zero₁₂ _ _ _
    have hcharC : (M₂₀.map Complex.ofReal).charpoly =
        (∏ i : Fin a, (Polynomial.X - Polynomial.C (r_vec i : ℂ))) *
          ∏ j : Fin b, ((suleimanovaRotBlock (p_vec j)).map Complex.ofReal).charpoly := by
      rw [charpoly_map_ofReal, hchar]
      simp only [Polynomial.map_mul, charpoly_diagonal, charpoly_blockDiagonal,
        Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Complex.ofRealHom_eq_coe]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ (charpoly_map_ofReal _).symm
    have hp1 : (∏ i : Fin a, (Polynomial.X - Polynomial.C (r_vec i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    have hp2 : (∏ j : Fin b, ((suleimanovaRotBlock (p_vec j)).map Complex.ofReal).charpoly) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (charpoly_monic _).ne_zero
    rw [hmap, charpoly_reindex, hcharC, Polynomial.roots_mul (mul_ne_zero hp1 hp2),
      Polynomial.roots_prod _ _ hp1, Polynomial.roots_prod _ _ hp2,
      multiset_bind_eq_finset_sum, multiset_bind_eq_finset_sum, multiset_map_eq_sum_singleton]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Polynomial.roots_X_sub_C _
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [charpoly_suleimanovaRotBlock_map_ofReal, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp [Multiset.insert_eq_cons]

private lemma suleimanova_multiset_props {a b : ℕ} (r_vec : Fin a → ℝ)
    (hr : ∀ i, r_vec i ≤ 0) (p_vec : Fin b → ℝ × ℝ)
    (hp : ∀ j, (p_vec j).1 ≤ 0 ∧ |(p_vec j).2| ≤ |(p_vec j).1|) :
    let S := (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
      ∑ j : Fin b, ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
        ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)
    S.card = a + 2 * b ∧ S.map star = S ∧ ∀ z ∈ S, z ∈ suleimanovaSector := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · simp [S, Multiset.card_sum]; ring
  · simp only [S, Multiset.map_add, Multiset.map_map, Function.comp_def, Complex.star_def,
      Complex.conj_ofReal]
    rw [multiset_map_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    have hs1 : (starRingEnd ℂ) ((p_vec j).1 + (p_vec j).2 * Complex.I) =
        (p_vec j).1 - (p_vec j).2 * Complex.I := by
      simp [sub_eq_add_neg]
    have hs2 : (starRingEnd ℂ) ((p_vec j).1 - (p_vec j).2 * Complex.I) =
        (p_vec j).1 + (p_vec j).2 * Complex.I := by simp
    rw [hs1, hs2]
    exact Multiset.cons_swap _ _ 0
  · intro z hz
    simp only [S, Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and] at hz
    rcases hz with ⟨i, rfl⟩ | hz_sum
    · rw [mem_suleimanovaSector_iff]
      simp [hr i]
    · have hmem : ∀ s : Finset (Fin b), z ∈ ∑ j ∈ s,
          ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
            ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ) →
          z ∈ suleimanovaSector := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp at hs
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Multiset.mem_add] at hs
          rcases hs with hza | hzt
          · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hza
            rcases hza with rfl | rfl <;> simp [mem_suleimanovaSector_iff, (hp a).1, (hp a).2]
          · exact ih hzt
      exact hmem Finset.univ hz_sum

private lemma suleimanova_sum_re_eq {a b : ℕ} (r_vec : Fin a → ℝ) (p_vec : Fin b → ℝ × ℝ) :
    ((Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
      ∑ j : Fin b, ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
        ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)).sum.re =
      (∑ i, r_vec i) + 2 * ∑ j, (p_vec j).1 := by
  simp only [Multiset.sum_add, Complex.add_re, multiset_real_sum_re, multiset_cplx_sum_re]

private def splitLeft {a b k : ℕ} (h : a + b = k) {α : Type*} (v : Fin k → α) : Fin a → α :=
  fun i ↦ v ((finSumFinEquiv.trans (finCongr h)) (Sum.inl i))

private def splitRight {a b k : ℕ} (h : a + b = k) {α : Type*} (v : Fin k → α) : Fin b → α :=
  fun i ↦ v ((finSumFinEquiv.trans (finCongr h)) (Sum.inr i))

private lemma split_spectrum_sum {r' m a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ + a₂ = r') (hb : b₁ + b₂ = m)
    (r_vec : Fin r' → ℝ) (p_vec : Fin m → ℝ × ℝ) :
    (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
        ∑ j : Fin m, ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
          ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ) =
      ((Finset.univ.val.map fun i ↦ ((splitLeft ha r_vec i : ℝ) : ℂ)) +
        ∑ j : Fin b₁, ({((splitLeft hb p_vec j).1 : ℂ) +
            ((splitLeft hb p_vec j).2 : ℂ) * Complex.I,
          ((splitLeft hb p_vec j).1 : ℂ) -
            ((splitLeft hb p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)) +
      ((Finset.univ.val.map fun i ↦ ((splitRight ha r_vec i : ℝ) : ℂ)) +
        ∑ j : Fin b₂, ({((splitRight hb p_vec j).1 : ℂ) +
            ((splitRight hb p_vec j).2 : ℂ) * Complex.I,
          ((splitRight hb p_vec j).1 : ℂ) -
            ((splitRight hb p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  let eR : Fin a₁ ⊕ Fin a₂ ≃ Fin r' := finSumFinEquiv.trans (finCongr ha)
  let eP : Fin b₁ ⊕ Fin b₂ ≃ Fin m := finSumFinEquiv.trans (finCongr hb)
  have hR : (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) =
      (Finset.univ.val.map fun i ↦ ((splitLeft ha r_vec i : ℝ) : ℂ)) +
        (Finset.univ.val.map fun i ↦ ((splitRight ha r_vec i : ℝ) : ℂ)) := by
    simp only [multiset_map_eq_sum_singleton]
    rw [← eR.sum_comp, Fintype.sum_sum_type]; rfl
  have hP : (∑ j : Fin m, ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
        ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)) =
      (∑ j : Fin b₁, ({((splitLeft hb p_vec j).1 : ℂ) +
          ((splitLeft hb p_vec j).2 : ℂ) * Complex.I,
        ((splitLeft hb p_vec j).1 : ℂ) -
          ((splitLeft hb p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)) +
      (∑ j : Fin b₂, ({((splitRight hb p_vec j).1 : ℂ) +
          ((splitRight hb p_vec j).2 : ℂ) * Complex.I,
        ((splitRight hb p_vec j).1 : ℂ) -
          ((splitRight hb p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
    rw [← eP.sum_comp, Fintype.sum_sum_type]; rfl
  rw [hR, hP]
  abel

private lemma suleimanova_glue_even_split {r' m a₁ a₂ b₁ b₂ h : ℕ}
    (ha : a₁ + a₂ = r') (hb : b₁ + b₂ = m)
    (hh₁ : a₁ + 2 * b₁ + 1 = h) (hh₂ : a₂ + 2 * b₂ = h) (hdim : r' + 1 + 2 * m = 2 * h)
    (r_vec : Fin r' → ℝ) (hr : ∀ i, r_vec i ≤ 0)
    (p_vec : Fin m → ℝ × ℝ) (hp : ∀ j, (p_vec j).1 ≤ 0 ∧ |(p_vec j).2| ≤ |(p_vec j).1|) :
    let S := (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
      ∑ j : Fin m, ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
        ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)
    IsCentrosymNonnegSpectrum (n := r' + 1 + 2 * m) (((-S.sum.re : ℝ) : ℂ) ::ₘ S) := by
  intro S
  obtain ⟨hcard₁, hstar₁, hsec₁⟩ := suleimanova_multiset_props
    (splitLeft ha r_vec) (fun i ↦ hr _) (splitLeft hb p_vec) (fun j ↦ hp _)
  obtain ⟨M₂, hM₂_dom, hM₂_roots⟩ := exists_suleimanova_M₂_block
    (splitRight ha r_vec) (fun i ↦ hr _) (splitRight hb p_vec) (fun j ↦ hp _)
  let M₂' : Matrix (Fin h) (Fin h) ℝ := M₂.reindex (finCongr hh₂) (finCongr hh₂)
  have hM₂'_dom : ∀ i j, |M₂' i j| ≤ -M₂' j j := fun i j ↦ hM₂_dom _ _
  have hM₂'_roots :
      (M₂'.map Complex.ofReal).charpoly.roots = (M₂.map Complex.ofReal).charpoly.roots := by
    have hmap : M₂'.map Complex.ofReal =
        (M₂.map Complex.ofReal).reindex (finCongr hh₂) (finCongr hh₂) := by
      ext i j; simp [M₂']
    rw [hmap, charpoly_reindex]
  have hgl := even_gluing_realize (by rw [hcard₁]; exact hh₁) hstar₁ hsec₁ hM₂'_dom
  rw [hM₂'_roots, hM₂_roots, ← split_spectrum_sum ha hb r_vec p_vec] at hgl
  change IsCentrosymNonnegSpectrum (n := r' + 1 + 2 * m) (((-S.sum.re : ℝ) : ℂ) ::ₘ S)
  rwa [hdim]

private lemma suleimanova_glue_odd_split {r' m a₁ a₂ b₁ b₂ h : ℕ}
    (ha : a₁ + a₂ = r') (hb : b₁ + b₂ = m)
    (hh₁ : a₁ + 2 * b₁ = h) (hh₂ : a₂ + 2 * b₂ = h) (hdim : r' + 1 + 2 * m = 2 * h + 1)
    (r_vec : Fin r' → ℝ) (hr : ∀ i, r_vec i ≤ 0)
    (p_vec : Fin m → ℝ × ℝ) (hp : ∀ j, (p_vec j).1 ≤ 0 ∧ |(p_vec j).2| ≤ |(p_vec j).1|) :
    let S := (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
      ∑ j : Fin m, ({((p_vec j).1 : ℂ) + ((p_vec j).2 : ℂ) * Complex.I,
        ((p_vec j).1 : ℂ) - ((p_vec j).2 : ℂ) * Complex.I} : Multiset ℂ)
    IsCentrosymNonnegSpectrum (n := r' + 1 + 2 * m) (((-S.sum.re : ℝ) : ℂ) ::ₘ S) := by
  intro S
  obtain ⟨hcard₁, hstar₁, hsec₁⟩ := suleimanova_multiset_props
    (splitLeft ha r_vec) (fun i ↦ hr _) (splitLeft hb p_vec) (fun j ↦ hp _)
  obtain ⟨M₂, hM₂_dom, hM₂_roots⟩ := exists_suleimanova_M₂_block
    (splitRight ha r_vec) (fun i ↦ hr _) (splitRight hb p_vec) (fun j ↦ hp _)
  let M₂' : Matrix (Fin h) (Fin h) ℝ := M₂.reindex (finCongr hh₂) (finCongr hh₂)
  have hM₂'_dom : ∀ i j, |M₂' i j| ≤ -M₂' j j := fun i j ↦ hM₂_dom _ _
  have hM₂'_roots :
      (M₂'.map Complex.ofReal).charpoly.roots = (M₂.map Complex.ofReal).charpoly.roots := by
    have hmap : M₂'.map Complex.ofReal =
        (M₂.map Complex.ofReal).reindex (finCongr hh₂) (finCongr hh₂) := by
      ext i j; simp [M₂']
    rw [hmap, charpoly_reindex]
  have hgl := odd_gluing_realize (hcard₁.trans hh₁) hstar₁ hsec₁ hM₂'_dom
  rw [hM₂'_roots, hM₂_roots, ← split_spectrum_sum ha hb r_vec p_vec] at hgl
  change IsCentrosymNonnegSpectrum (n := r' + 1 + 2 * m) (((-S.sum.re : ℝ) : ℂ) ::ₘ S)
  rwa [hdim]

private lemma suleimanova_shift_from_base {r m : ℕ} (hr : 1 ≤ r) (lam : Fin r → ℝ)
    (hlam : ∀ i, i ≠ ⟨0, hr⟩ → lam i ≤ 0) (p : Fin m → ℝ × ℝ)
    (hp : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1|)
    (htr : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1)
    (hbase : ∀ (r_vec : Fin (r - 1) → ℝ), (∀ i, r_vec i ≤ 0) →
      let S := (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)
      IsCentrosymNonnegSpectrum (n := (r - 1) + 1 + 2 * m) (((-S.sum.re : ℝ) : ℂ) ::ₘ S)) :
    IsCentrosymNonnegSpectrum (n := r + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  let e : Fin 1 ⊕ Fin (r - 1) ≃ Fin r := finSumFinEquiv.trans (finCongr (by omega))
  have he0 : e (Sum.inl 0) = ⟨0, hr⟩ := by ext; simp [e]
  have he_ne : ∀ i : Fin (r - 1), e (Sum.inr i) ≠ ⟨0, hr⟩ := fun i heq ↦ by
    have hval := congrArg Fin.val heq
    simp [e] at hval
  let r_vec : Fin (r - 1) → ℝ := fun i ↦ lam (e (Sum.inr i))
  have hr_vec : ∀ i, r_vec i ≤ 0 := fun i ↦ hlam _ (he_ne i)
  let S := (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) +
    ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
      ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)
  obtain ⟨-, hstarS, hsecS⟩ := suleimanova_multiset_props r_vec hr_vec p hp
  have hdom : ∀ z ∈ S, ‖z‖ ≤ -S.sum.re := fun z hz ↦
    norm_le_neg_sum_re_of_mem_suleimanovaSector hstarS hsecS hz
  have hlam_sum : ∑ i, lam i = lam ⟨0, hr⟩ + ∑ i, r_vec i := by
    rw [← e.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one, he0]
  have hS_re : S.sum.re = (∑ i, r_vec i) + 2 * ∑ j, (p j).1 := suleimanova_sum_re_eq r_vec p
  let ε : ℝ := (∑ i, lam i) + 2 * ∑ j, (p j).1
  have hshift := (hbase r_vec hr_vec).perron_shift hdom htr
  have hlam_split : (Finset.univ.val.map fun i ↦ (lam i : ℂ)) =
      (lam ⟨0, hr⟩ : ℂ) ::ₘ (Finset.univ.val.map fun i ↦ (r_vec i : ℂ)) := by
    simp only [multiset_map_eq_sum_singleton]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one, he0, Multiset.singleton_add]
  have hval : (-S.sum.re + ε : ℝ) = lam ⟨0, hr⟩ := by
    dsimp [ε]; rw [hS_re, hlam_sum]; ring
  rw [hval] at hshift
  rw [hlam_split, Multiset.cons_add]
  rwa [show r + 2 * m = (r - 1) + 1 + 2 * m by omega]

private lemma suleimanova_even_aux {r m : ℕ} (hr : 2 ≤ r) (heven : Even r)
    (lam : Fin r → ℝ) (hlam : ∀ i, i ≠ ⟨0, by omega⟩ → lam i ≤ 0)
    (p : Fin m → ℝ × ℝ) (hp : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1|)
    (htr : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1) :
    IsCentrosymNonnegSpectrum (n := r + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  obtain ⟨r₀, hr₀⟩ := heven
  refine suleimanova_shift_from_base (by omega) lam hlam p hp htr fun r_vec hr_vec ↦ ?_
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨m₀, hm₀⟩ := hm
    exact suleimanova_glue_even_split (a₁ := r₀ - 1) (a₂ := r₀) (b₁ := m₀) (b₂ := m₀)
      (h := r₀ + m) (by omega) (by omega) (by omega) (by omega) (by omega) r_vec hr_vec p hp
  · obtain ⟨m₀, hm₀⟩ := hm
    exact suleimanova_glue_even_split (a₁ := r₀) (a₂ := r₀ - 1) (b₁ := m₀) (b₂ := m₀ + 1)
      (h := r₀ + m) (by omega) (by omega) (by omega) (by omega) (by omega) r_vec hr_vec p hp

private lemma suleimanova_odd_aux {r m : ℕ} (hr : 1 ≤ r) (hodd : Odd r)
    (hexcl : ¬ (r = 1 ∧ Odd m)) (lam : Fin r → ℝ) (hlam : ∀ i, i ≠ ⟨0, hr⟩ → lam i ≤ 0)
    (p : Fin m → ℝ × ℝ) (hp : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1|)
    (htr : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1) :
    IsCentrosymNonnegSpectrum (n := r + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  obtain ⟨r₀, hr₀⟩ := hodd
  refine suleimanova_shift_from_base hr lam hlam p hp htr fun r_vec hr_vec ↦ ?_
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨m₀, hm₀⟩ := hm
    exact suleimanova_glue_odd_split (a₁ := r₀) (a₂ := r₀) (b₁ := m₀) (b₂ := m₀)
      (h := r₀ + m) (by omega) (by omega) (by omega) (by omega) (by omega) r_vec hr_vec p hp
  · have hr_ne : r ≠ 1 := fun h1 ↦ hexcl ⟨h1, hm⟩
    obtain ⟨m₀, hm₀⟩ := hm
    exact suleimanova_glue_odd_split (a₁ := r₀ + 1) (a₂ := r₀ - 1) (b₁ := m₀) (b₂ := m₀ + 1)
      (h := r₀ + m) (by omega) (by omega) (by omega) (by omega) (by omega) r_vec hr_vec p hp

end GluingEngine

/-! ### 3. Impossibility for One Real Eigenvalue and Oddly Many Non-Real Pairs -/

section OddPairObstruction

private lemma roots_map_star_of_map_ofReal {p : ℝ[X]} (hp : p ≠ 0) :
    (p.map Complex.ofRealHom).roots.map star = (p.map Complex.ofRealHom).roots := by
  let q : ℂ[X] := p.map Complex.ofRealHom
  have hq0 : q ≠ 0 := fun h ↦ hp (Polynomial.map_injective Complex.ofRealHom
    Complex.ofReal_injective (by simpa [q] using h))
  have hqsplit : q = Polynomial.C q.leadingCoeff *
      (q.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  have hmap_self : q.map (starRingEnd ℂ) = q := by
    rw [Polynomial.map_map]; congr 1; ext x; simp
  have hmap_prod : (q.map (starRingEnd ℂ)).roots = q.roots.map star := by
    conv_lhs => rw [hqsplit]
    have hl0 : (starRingEnd ℂ) q.leadingCoeff ≠ 0 := by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hq0]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hprod_eq : (q.roots.map ((Polynomial.map (starRingEnd ℂ)) ∘
        fun a ↦ Polynomial.X - Polynomial.C a)).prod =
        ((q.roots.map star).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]; congr 1
      exact Multiset.map_congr rfl fun a _ ↦ by simp [RCLike.star_def]
    rw [hprod_eq, Polynomial.roots_C_mul _ hl0, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← hmap_prod, hmap_self]

private lemma multiset_cons_eq_cons_cancel {α : Type*} {a : α} {s t : Multiset α}
    (h : a ::ₘ s = a ::ₘ t) : s = t := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add] at h
  exact add_left_cancel h

private lemma even_card_of_map_star_of_im_ne_zero (S : Multiset ℂ) (hstar : S.map star = S)
    (him : ∀ z ∈ S, z.im ≠ 0) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS0 : S = 0
    · rw [← hn, hS0, Multiset.card_zero]; exact Nat.even_iff.mpr rfl
    · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hS0
      have hzim : z.im ≠ 0 := him z hz
      have hstar_mem : star z ∈ S := hstar ▸ Multiset.mem_map_of_mem star hz
      have hne : star z ≠ z := fun heq ↦ hzim (by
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
      have hcard' : S'.card < n := by
        have h1 : S.card = S'.card + 2 := by rw [hS_eq]; simp
        omega
      have hev := ih S'.card hcard' S' hS'star
        (fun w hw ↦ him w (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hw))) rfl
      rw [← hn, hS_eq, Multiset.card_cons, Multiset.card_cons]
      exact hev.add (by decide : Even 2)

private lemma not_isCentrosymNonnegSpectrum_one_real_odd_pairs {m : ℕ} (hm : Odd m)
    (lam₁ : ℝ) (p : Fin m → ℝ × ℝ) (hp_im : ∀ j, 0 < (p j).2) :
    ¬ IsCentrosymNonnegSpectrum (n := 1 + 2 * m)
      ((lam₁ : ℂ) ::ₘ ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  intro h
  have h' : IsCentrosymNonnegSpectrum (n := 2 * m + 1)
      ((lam₁ : ℂ) ::ₘ ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
    rwa [show 2 * m + 1 = 1 + 2 * m by omega]
  obtain ⟨C, hC, hnn, hroots⟩ := (isCentrosymNonnegSpectrum_iff _).mp h'
  obtain ⟨A, B, x, y, c, rfl, hblk_nn⟩ := centrosym_block_odd hC
  have hnn' := hblk_nn hnn
  have hblk_nonneg : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j :=
    (centrosymOddBlock_nonneg_iff A B x y c).mpr hnn'
  let M₁ := centrosymOddBorderLeft A B x y c
  let M₂ := A - exchangeMatrix m ℝ * B
  have hchar : (centrosymOddBlock A B x y c).charpoly = M₁.charpoly * M₂.charpoly :=
    charpoly_centrosymOddBlock_left A B x y c
  let S₁ := (M₁.map Complex.ofReal).charpoly.roots
  let S₂ := (M₂.map Complex.ofReal).charpoly.roots
  have hsplit : (lam₁ : ℂ) ::ₘ ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
      ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ) = S₁ + S₂ := by
    rw [← hroots, roots_map_ofReal_mul M₁ M₂ (centrosymOddBlock A B x y c) hchar]
  have hρ_mem : perronRoot (centrosymOddBlock A B x y c) ∈ spectrum ℝ M₁ :=
    (centrosym_perronRoot_odd hblk_nonneg).2.2.1
  have hρ_root : ((perronRoot (centrosymOddBlock A B x y c) : ℝ) : ℂ) ∈ S₁ := by
    rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
      charpoly_map_ofReal, ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply]
    have hrootR : M₁.charpoly.IsRoot (perronRoot (centrosymOddBlock A B x y c)) :=
      mem_spectrum_iff_isRoot_charpoly.mp hρ_mem
    simp [hrootR.eq_zero]
  have hz₂_ex : ∃ z ∈ S₂, z.im = 0 := by
    by_contra hno
    push Not at hno
    have hS₂_star : S₂.map star = S₂ := by
      dsimp [S₂]; rw [charpoly_map_ofReal]
      exact roots_map_star_of_map_ofReal (charpoly_monic M₂).ne_zero
    have hev : Even S₂.card := even_card_of_map_star_of_im_ne_zero S₂ hS₂_star hno
    have hcard₂ : S₂.card = m := by
      dsimp [S₂]
      rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [hcard₂] at hev
    exact (Nat.not_even_iff_odd.mpr hm) hev
  obtain ⟨z₂, hz₂_mem, hz₂_im⟩ := hz₂_ex
  have hc₁ : 1 ≤ (S₁.filter fun z : ℂ ↦ z.im = 0).card :=
    Multiset.card_pos_iff_exists_mem.mpr
      ⟨_, Multiset.mem_filter.mpr ⟨hρ_root, Complex.ofReal_im _⟩⟩
  have hc₂ : 1 ≤ (S₂.filter fun z : ℂ ↦ z.im = 0).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_filter.mpr ⟨hz₂_mem, hz₂_im⟩⟩
  have hge2 : 2 ≤ ((S₁ + S₂).filter fun z : ℂ ↦ z.im = 0).card := by
    rw [Multiset.filter_add, Multiset.card_add]
    omega
  have hflt_zero : ((∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
      ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)).filter
      fun z : ℂ ↦ z.im = 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz
    have hmem : ∀ s : Finset (Fin m), z ∈ ∑ j ∈ s, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ) → z.im ≠ 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Multiset.mem_add] at hs
        rcases hs with hza | hzt
        · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hza
          rcases hza with rfl | rfl <;> simp [(hp_im a).ne']
        · exact ih hzt
    exact hmem Finset.univ hz
  have heq1 : (((lam₁ : ℂ) ::ₘ ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
      ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)).filter
      fun z : ℂ ↦ z.im = 0).card = 1 := by
    rw [Multiset.filter_cons_of_pos _ (by simp), hflt_zero, Multiset.card_cons,
      Multiset.card_zero]
  rw [hsplit] at heq1
  omega

end OddPairObstruction

/-! ### 4. Main Theorems for Suleimanova Spectra (Section 3, Part 2) -/

section MainTheorems

private lemma ofReal_mem_suleimanovaSector_iff (a : ℝ) :
    (a : ℂ) ∈ suleimanovaSector ↔ a ≤ 0 := by
  rw [mem_suleimanovaSector_iff]
  simp

private lemma add_mul_I_mem_suleimanovaSector_iff (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I) ∈ suleimanovaSector ↔ a ≤ 0 ∧ |b| ≤ |a| := by
  rw [mem_suleimanovaSector_iff]
  simp

/-- General sufficiency for Suleimanova spectra: a multiset consisting of `r ≥ 1` real numbers
(with `lam i ≤ 0` for `i ≠ 0`) and `m` conjugate pairs `(p j).1 ± i (p j).2` in the Suleimanova
sector (not necessarily strictly non-real) with nonnegative total sum is realized by an entrywise
nonnegative centrosymmetric matrix whenever `¬ (r = 1 ∧ Odd m)`. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova
    {r m : ℕ} (hr : 1 ≤ r) (lam : Fin r → ℝ) (hlam : ∀ i, i ≠ ⟨0, hr⟩ → lam i ≤ 0)
    (p : Fin m → ℝ × ℝ) (hp : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1|)
    (htr : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1) (hexcl : ¬ (r = 1 ∧ Odd m)) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := r + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  rcases Nat.even_or_odd r with heven | hodd
  · have hr2 : 2 ≤ r := by
      rcases heven with ⟨k, rfl⟩
      omega
    exact suleimanova_even_aux hr2 heven lam (fun i hi ↦ hlam i hi) p hp htr
  · exact suleimanova_odd_aux hr hodd hexcl lam hlam p hp htr

/-- Complete characterization of centrosymmetric nonnegative realizability for Suleimanova spectra:
a Suleimanova spectrum with `r ≥ 1` real eigenvalues and `m` strictly non-real conjugate pairs
(`0 < (p j).2`) is the spectrum of an entrywise nonnegative centrosymmetric matrix if and only if
its total trace is nonnegative and `¬ (r = 1 ∧ Odd m)`. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_iff
    {r m : ℕ} (hr : 1 ≤ r) (lam : Fin r → ℝ) (hlam : ∀ i, i ≠ ⟨0, hr⟩ → lam i ≤ 0)
    (p : Fin m → ℝ × ℝ) (hp : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1| ∧ 0 < (p j).2) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := r + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) ↔
      (0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1) ∧ ¬ (r = 1 ∧ Odd m) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hsum := h.isNonnegSpectrum.sum_nonneg.1
      rw [Multiset.sum_add, Complex.add_re, multiset_real_sum_re, multiset_cplx_sum_re] at hsum
      exact hsum
    · rintro ⟨rfl, hm⟩
      have hlam_eq : (Finset.univ.val.map fun i : Fin 1 ↦ (lam i : ℂ)) = {(lam ⟨0, hr⟩ : ℂ)} := by
        rw [multiset_map_eq_sum_singleton, Fin.sum_univ_one]; rfl
      rw [hlam_eq, Multiset.singleton_add] at h
      exact not_isCentrosymNonnegSpectrum_one_real_odd_pairs hm (lam ⟨0, hr⟩) p
        (fun j ↦ (hp j).2.2) h
  · rintro ⟨htr, hexcl⟩
    exact Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova hr lam hlam p
      (fun j ↦ ⟨(hp j).1, (hp j).2.1⟩) htr hexcl

/-- Every realizable Suleimanova spectrum with two real eigenvalues `lam₁, lam₂` (with `lam₂` in
the Suleimanova sector) and `m` conjugate pairs in the Suleimanova sector is the spectrum of a
`(2 * m + 2) × (2 * m + 2)` entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_two_real
    {m : ℕ} {lam₁ lam₂ : ℝ} {p : Fin m → ℝ × ℝ}
    (hlam₂ : (lam₂ : ℂ) ∈ suleimanovaSector)
    (hp : ∀ j, ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I ∈ suleimanovaSector)
    (hreal : IsNonnegSpectrum (n := 2 * m + 2) ((lam₁ : ℂ) ::ₘ (lam₂ : ℂ) ::ₘ
      ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ))) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 2 * m + 2)
      ((lam₁ : ℂ) ::ₘ (lam₂ : ℂ) ::ₘ
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  let lam : Fin 2 → ℝ := ![lam₁, lam₂]
  have hlam : ∀ i : Fin 2, i ≠ ⟨0, by decide⟩ → lam i ≤ 0 := fun i hi ↦ by
    fin_cases i
    · exact absurd rfl hi
    · exact (ofReal_mem_suleimanovaSector_iff lam₂).mp hlam₂
  have hp' : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1| := fun j ↦
    (add_mul_I_mem_suleimanovaSector_iff _ _).mp (hp j)
  have hlam_eq : (Finset.univ.val.map fun i : Fin 2 ↦ (lam i : ℂ)) =
      (lam₁ : ℂ) ::ₘ {(lam₂ : ℂ)} := by
    rw [multiset_map_eq_sum_singleton, Fin.sum_univ_two]
    simp [lam, Multiset.singleton_add]
  have hsum : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1 := by
    have htr := hreal.sum_nonneg.1
    simp only [Multiset.sum_cons, Complex.add_re, Complex.ofReal_re, multiset_cplx_sum_re] at htr
    simpa [lam, Fin.sum_univ_two, add_assoc] using htr
  have hres := suleimanova_even_aux (r := 2) (by decide) ⟨1, rfl⟩ lam hlam p hp' hsum
  rw [hlam_eq, Multiset.cons_add, Multiset.singleton_add] at hres
  rwa [show 2 * m + 2 = 2 + 2 * m by omega]

/-- Every realizable Suleimanova spectrum with an even number `r ≥ 2` of real eigenvalues and `m`
conjugate pairs in the Suleimanova sector is the spectrum of an `(r + 2 * m) × (r + 2 * m)`
entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_even_real
    {r m : ℕ} (hr : 2 ≤ r) (heven : Even r) {lam : Fin r → ℝ}
    (hlam : ∀ i, i ≠ ⟨0, by omega⟩ → (lam i : ℂ) ∈ suleimanovaSector)
    {p : Fin m → ℝ × ℝ}
    (hp : ∀ j, ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I ∈ suleimanovaSector)
    (hreal : IsNonnegSpectrum (n := r + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ))) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := r + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  have hlam' : ∀ i, i ≠ ⟨0, by omega⟩ → lam i ≤ 0 := fun i hi ↦
    (ofReal_mem_suleimanovaSector_iff _).mp (hlam i hi)
  have hp' : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1| := fun j ↦
    (add_mul_I_mem_suleimanovaSector_iff _ _).mp (hp j)
  have hsum : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1 := by
    have htr := hreal.sum_nonneg.1
    rw [Multiset.sum_add, Complex.add_re, multiset_real_sum_re, multiset_cplx_sum_re] at htr
    exact htr
  exact suleimanova_even_aux hr heven lam hlam' p hp' hsum

/-- Concrete `Fin 3` counterexample (`r = 1, m = 1`, `Λ = {2, -1 + i, -1 - i}`): every literal
condition inside the unguarded even-real and odd-real corollaries holds (since the sector condition
on non-leading real eigenvalues is vacuous at `r = 1`, `-1 ± i` lie in the Suleimanova sector with
imaginary part `1 > 0`, and `Λ` is a nonnegative spectrum of order `3`), yet `Λ` admits no `3 × 3`
centrosymmetric nonnegative realization because every complex characteristic root of a `3 × 3`
centrosymmetric nonnegative matrix is real. -/
theorem Papers.arxiv_1902_09354.cor3_1_odd_r_counterexample :
    let Λ : Multiset ℂ := {(2 : ℂ), -1 + Complex.I, -1 - Complex.I}
    let lam : Fin 1 → ℝ := fun _ ↦ 2
    let p : Fin 1 → ℝ × ℝ := fun _ ↦ (-1, 1)
    Λ = (Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin 1, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ) ∧
      (∀ i : Fin 1, i ≠ 0 → (lam i : ℂ) ∈ suleimanovaSector) ∧
      (∀ j : Fin 1, ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I ∈ suleimanovaSector ∧
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I ∈ suleimanovaSector ∧ 0 < (p j).2) ∧
      IsNonnegSpectrum (n := 1 + 2 * 1) Λ ∧
      ¬ Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 1 + 2 * 1) Λ := by
  intro Λ lam p
  have hΛ : Λ = (Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
      ∑ j : Fin 1, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ) := by
    rw [multiset_map_eq_sum_singleton, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Λ, lam, p, Multiset.singleton_add, Multiset.insert_eq_cons,
      Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one, one_mul]
  have hlam : ∀ i : Fin 1, i ≠ 0 → (lam i : ℂ) ∈ suleimanovaSector := fun i hi ↦
    False.elim (hi (Fin.eq_zero i))
  have hp : ∀ j : Fin 1, ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I ∈ suleimanovaSector ∧
      ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I ∈ suleimanovaSector ∧ 0 < (p j).2 := by
    intro j
    simp [p, mem_suleimanovaSector_iff]
  have hreal : IsNonnegSpectrum (n := 1 + 2 * 1) Λ := by
    let S : Multiset ℂ := {(-1 + Complex.I : ℂ), -1 - Complex.I}
    have hstar : S.map star = S := by
      simp only [S, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      have hs1 : star (-1 + Complex.I : ℂ) = -1 - Complex.I := by simp [sub_eq_add_neg]
      have hs2 : star (-1 - Complex.I : ℂ) = -1 + Complex.I := by simp
      rw [hs1, hs2]
      exact Multiset.cons_swap _ _ 0
    have hsec : ∀ z ∈ S, z ∈ suleimanovaSector := fun z hz ↦ by
      simp only [S, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [mem_suleimanovaSector_iff]
    have htr : (0 : ℝ) ≤ 2 + S.sum.re := by simp [S]; norm_num
    have hspec := (isNonnegSpectrum_suleimanova_iff (n := 3) (by simp [S]) hstar hsec 2).mpr htr
    simpa [Λ, S] using hspec
  refine ⟨hΛ, hlam, hp, hreal, fun hcs ↦ ?_⟩
  obtain ⟨C, hC, hnn, hroots⟩ := (isCentrosymNonnegSpectrum_iff _).mp hcs
  have hmem : (-1 + Complex.I : ℂ) ∈ (C.map Complex.ofReal).charpoly.roots := by
    rw [hroots]; simp [Λ]
  have him := im_eq_zero_of_isRoot_charpoly_fin_three hC hnn
    (Polynomial.isRoot_of_mem_roots hmem)
  norm_num at him

/-- Every realizable Suleimanova spectrum with one real eigenvalue and an even number `m` of
conjugate pairs in the Suleimanova sector is the spectrum of a `(2 * m + 1) × (2 * m + 1)`
entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_one_real_even_pairs
    {m : ℕ} {lam₁ : ℝ} {p : Fin m → ℝ × ℝ} (hm : Even m)
    (hp : ∀ j, ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I ∈ suleimanovaSector)
    (hreal : IsNonnegSpectrum (n := 2 * m + 1) ((lam₁ : ℂ) ::ₘ
      ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ))) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := 2 * m + 1)
      ((lam₁ : ℂ) ::ₘ
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  let lam : Fin 1 → ℝ := fun _ ↦ lam₁
  have hlam : ∀ i : Fin 1, i ≠ ⟨0, Nat.zero_lt_one⟩ → lam i ≤ 0 := fun i hi ↦
    False.elim (hi (Fin.eq_zero i))
  have hp' : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1| := fun j ↦
    (add_mul_I_mem_suleimanovaSector_iff _ _).mp (hp j)
  have hlam_eq : (Finset.univ.val.map fun i : Fin 1 ↦ (lam i : ℂ)) = {(lam₁ : ℂ)} := by
    rw [multiset_map_eq_sum_singleton, Fin.sum_univ_one]
  have hsum : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p j).1 := by
    have htr := hreal.sum_nonneg.1
    simp only [Multiset.sum_cons, Complex.add_re, Complex.ofReal_re, multiset_cplx_sum_re] at htr
    simpa [lam, Fin.sum_univ_one] using htr
  have hexcl : ¬ (1 = 1 ∧ Odd m) := fun ⟨_, hod⟩ ↦ (Nat.not_even_iff_odd.mpr hod) hm
  have hres := suleimanova_odd_aux (r := 1) le_rfl odd_one hexcl lam hlam p hp' hsum
  rw [hlam_eq, Multiset.singleton_add] at hres
  exact (show 2 * m + 1 = 1 + 2 * m by omega) ▸ hres

/-- Every realizable Suleimanova spectrum with an odd number `p` of real eigenvalues and `m`
conjugate pairs in the Suleimanova sector, excluding `p = 1 ∧ Odd m`, is the spectrum of a
`(p + 2 * m) × (p + 2 * m)` entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_odd_real
    {p m : ℕ} (hp : 1 ≤ p) (hodd : Odd p) (hexcl : ¬ (p = 1 ∧ Odd m))
    {lam : Fin p → ℝ} (hlam : ∀ i, i ≠ ⟨0, hp⟩ → (lam i : ℂ) ∈ suleimanovaSector)
    {p_cplx : Fin m → ℝ × ℝ}
    (hp_cplx : ∀ j, ((p_cplx j).1 : ℂ) + ((p_cplx j).2 : ℂ) * Complex.I ∈ suleimanovaSector)
    (hreal : IsNonnegSpectrum (n := p + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p_cplx j).1 : ℂ) + ((p_cplx j).2 : ℂ) * Complex.I,
          ((p_cplx j).1 : ℂ) - ((p_cplx j).2 : ℂ) * Complex.I} : Multiset ℂ))) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := p + 2 * m)
      ((Finset.univ.val.map fun i ↦ (lam i : ℂ)) +
        ∑ j : Fin m, ({((p_cplx j).1 : ℂ) + ((p_cplx j).2 : ℂ) * Complex.I,
          ((p_cplx j).1 : ℂ) - ((p_cplx j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  have hlam' : ∀ i, i ≠ ⟨0, hp⟩ → lam i ≤ 0 := fun i hi ↦
    (ofReal_mem_suleimanovaSector_iff _).mp (hlam i hi)
  have hp' : ∀ j, (p_cplx j).1 ≤ 0 ∧ |(p_cplx j).2| ≤ |(p_cplx j).1| := fun j ↦
    (add_mul_I_mem_suleimanovaSector_iff _ _).mp (hp_cplx j)
  have hsum : 0 ≤ (∑ i, lam i) + 2 * ∑ j, (p_cplx j).1 := by
    have htr := hreal.sum_nonneg.1
    rw [Multiset.sum_add, Complex.add_re, multiset_real_sum_re, multiset_cplx_sum_re] at htr
    exact htr
  exact suleimanova_odd_aux hp hodd hexcl lam hlam' p_cplx hp' hsum

/-- Every realizable real Suleimanova spectrum (`n ≥ 1`, with `lam i ≤ 0` for `i ≠ 0`) is the
spectrum of an `n × n` entrywise nonnegative centrosymmetric matrix. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_real_suleimanova
    {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ} (hlam : ∀ i, i ≠ ⟨0, hn⟩ → lam i ≤ 0)
    (hreal : IsNonnegSpectrum (n := n) (Finset.univ.val.map fun i ↦ (lam i : ℂ))) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) := by
  have hsum : 0 ≤ ∑ i, lam i := by
    have htr := hreal.sum_nonneg.1
    rwa [multiset_real_sum_re] at htr
  have hres := Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova hn lam hlam
    (Fin.elim0 : Fin 0 → ℝ × ℝ) (fun j ↦ Fin.elim0 j) (by simpa using hsum)
    (fun ⟨_, hod⟩ ↦ Nat.not_odd_zero hod)
  simpa using hres

/-- Exact characterization for real Suleimanova spectra (`n ≥ 1`, with `lam i ≤ 0` for `i ≠ 0`):
centrosymmetric nonnegative realizability holds if and only if `0 ≤ ∑ i, lam i`. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_real_suleimanova_iff
    {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) (hlam : ∀ i, i ≠ ⟨0, hn⟩ → lam i ≤ 0) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n)
      (Finset.univ.val.map fun i ↦ (lam i : ℂ)) ↔ 0 ≤ ∑ i, lam i := by
  have hiff := Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_iff hn lam hlam
    (Fin.elim0 : Fin 0 → ℝ × ℝ) (fun j ↦ Fin.elim0 j)
  simpa [Nat.not_odd_zero] using hiff

end MainTheorems
