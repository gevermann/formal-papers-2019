module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.QuasiDetAndSpectral
public import Papers.arxiv_1907_04280.PearsonWeights
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Simple Roots, Modal Matrix Powers, Moments, and Gaussian Quadrature

Formalization of Section 4.3 (Propositions 18–21, `paper.tex:1084-1155`) of Manuel Mañas's
lecture notes *"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"*
(`arXiv:1907.04280`): real simple zeros of orthogonal polynomials in Pearson intervals, Pearson
weight measure induced positivity, modal matrix diagonalization of Jacobi truncations, moment
formulas via powers of the spectral matrix, and exactness of Gaussian quadrature.

## Main declarations

* `Papers.arxiv_1907_04280.poly₁_roots_in_domain_and_simple`,
  `Papers.arxiv_1907_04280.eigenvalues_leadingPrincipal_spectralMatrix_in_domain`
* `Papers.arxiv_1907_04280.modalMatrix`, `Papers.arxiv_1907_04280.det_modalMatrix`,
  `Papers.arxiv_1907_04280.modalMatrix_isUnit`,
  `Papers.arxiv_1907_04280.leadingPrincipal_spectralMatrix_pow_modal`
* `Papers.arxiv_1907_04280.infMatPow`,
  `Papers.arxiv_1907_04280.moment_eq_infMatPow_spectralMatrix`,
  `Papers.arxiv_1907_04280.moment_eq_infMatPow_spectralMatrix_measure`
* `Papers.arxiv_1907_04280.gaussQuadWeight`,
  `Papers.arxiv_1907_04280.gaussian_quadrature_exact`,
  `Papers.arxiv_1907_04280.gaussian_quadrature_poly`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Section 4.3 (Propositions 18–21, `paper.tex:1084-1155`).

## Formalization notes

* The quadrature weights written `\lambda_{j,l}` at `paper.tex:1136, 1150` (Section 4.3,
  Proposition 21) do not depend on `j`; formalized as `gaussQuadWeight`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

private lemma poly_as_sum_range_quad {K : Type*} [Semiring K] (P : K[X]) :
    P = ∑ k ∈ range (P.natDegree + 1), C (P.coeff k) * X ^ k := by
  simpa only [Polynomial.C_mul_X_pow_eq_monomial] using P.as_sum_range

private lemma poly₁_zero_quad {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) : poly₁ d 0 = 1 := by
  rw [poly₁_def, range_one, sum_singleton, d.hS₁.2 0, map_one, pow_zero, mul_one]

private lemma spectrality_poly₁_poly_quad {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (m : ℕ) :
    ∑ j ∈ range (m + 2), C (spectralMatrix₁ d m j) * poly₁ d j = X * poly₁ d m := by
  have hJ_bound : ∀ j : ℕ, m + 2 ≤ j → spectralMatrix₁ d m j = 0 :=
    fun j hj ↦ (spectralMatrix₁_isLowerUniHessenberg d).1 m j (by omega)
  have hΛ : Matrix.IsInfRowBounded (Matrix.infShift : ℕ → ℕ → K) :=
    Matrix.infShiftPow_isInfRowBounded 1
  have hmul : Matrix.infMul (spectralMatrix₁ d) d.S₁ = Matrix.infMul d.S₁ Matrix.infShift := by
    rw [spectralMatrix₁_def, Matrix.infMul_assoc_of_row_bounded
        (d.hS₁.1.isInfRowBounded.infMul hΛ) d.hS₁.infLowerInv.1.isInfRowBounded d.S₁,
      Matrix.infLowerInv_infMul d.hS₁.1 (fun i ↦ by rw [d.hS₁.2]; exact one_ne_zero),
      Matrix.infMul_infOne]
  calc
    ∑ j ∈ range (m + 2), C (spectralMatrix₁ d m j) * poly₁ d j
      = ∑ j ∈ range (m + 2), ∑ r ∈ range (m + 2),
          C (spectralMatrix₁ d m j * d.S₁ j r) * X ^ r := by
          refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
          rw [poly₁_def, mul_sum, ← sum_subset (range_mono (by omega : j + 1 ≤ m + 2))]
          · exact sum_congr rfl fun r _ ↦ by rw [map_mul, mul_assoc]
          · intro r hr hk; rw [mem_range] at hr hk
            rw [d.hS₁.1 j r (by omega), mul_zero, map_zero, zero_mul]
    _ = ∑ r ∈ range (m + 2), C (Matrix.infMul d.S₁ Matrix.infShift m r) * X ^ r := by
          rw [sum_comm, ← hmul]; exact sum_congr rfl fun r _ ↦ by
            rw [Matrix.infMul_eq_sum_range_of_row_bound hJ_bound, map_sum, sum_mul]
    _ = X * poly₁ d m := by
          rw [poly₁_def, mul_sum, sum_range_succ']
          have h0 : C (Matrix.infMul d.S₁ Matrix.infShift m 0) * X ^ 0 = 0 := by
            rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1,
              sum_eq_zero fun k _ ↦ by simp [Matrix.infShift_apply], map_zero, zero_mul]
          rw [h0, add_zero]; refine sum_congr rfl fun r hr ↦ ?_
          rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1, sum_eq_single r]
          · simp [Matrix.infShift_apply, pow_succ']; ring
          · intro k _ _; simp [Matrix.infShift_apply]; omega
          · exact fun hmem ↦ absurd hr hmem

private lemma measure_spectralMatrix₁_tridiagonal (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ)) :
    ∀ m n : ℕ, m + 1 < n ∨ n + 1 < m → spectralMatrix₁ d m n = 0 := by
  let B := measureBilinearForm μ hμ
  have hqd : IsQuasiDefinite B := by
    rw [isQuasiDefinite_iff]; intro N
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (leadingPrincipal_gram_isUnit d N)).ne_zero
  have hsymm : (gramMatrix B : Matrix ℕ ℕ ℝ)ᵀ = gramMatrix B := by
    ext i j; change gramMatrix B j i = gramMatrix B i j
    dsimp only [B]; rw [gramMatrix_apply, gramMatrix_apply, measureBilinearForm_apply,
      measureBilinearForm_apply]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ by simp only [eval_pow, eval_X]; ring)
  have hS : d.S₁ = d.S₂ := gaussBorel_symm_eq hqd d hsymm
  have hpoly₂ : ∀ k : ℕ, poly₂ d k = poly₁ d k := fun k ↦ by rw [poly₁_def, poly₂_def, hS]
  intro m n hmn; rcases hmn with h1 | h2
  · exact (spectralMatrix₁_isLowerUniHessenberg d).1 m n h1
  · have hLHS : B (∑ j ∈ range (m + 2), C (spectralMatrix₁ d m j) * poly₁ d j) (poly₁ d n) =
        spectralMatrix₁ d m n * d.H n := by
      rw [map_sum, LinearMap.sum_apply, sum_eq_single n]
      · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hb := biorthogonality_poly d n n
        rw [hpoly₂ n, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hb
        rw [hb]
      · intro j _ hjn
        rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hb := biorthogonality_poly d j n
        rw [hpoly₂ n, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hjn] at hb
        rw [hb, mul_zero]
      · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    have hRHS : B (X * poly₁ d m) (poly₁ d n) = 0 := by
      have hcomm : B (X * poly₁ d m) (poly₁ d n) = B (poly₁ d m) (X * poly₁ d n) := by
        simp only [B, measureBilinearForm_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [eval_mul, eval_X]; ring
      rw [hcomm]; nth_rw 2 [poly₁_def]; rw [mul_sum, map_sum]
      refine sum_eq_zero fun j hj ↦ ?_; rw [mem_range] at hj
      rw [mul_left_comm, ← pow_succ', ← smul_eq_C_mul, map_smul, smul_eq_mul,
        orthogonality_poly₁_monomial d (by omega : j + 1 ≤ m),
        ite_eq_right_iff.mpr fun heq ↦ by omega, mul_zero]
    have hprod := hLHS.symm.trans
      ((congrArg (fun p ↦ B p (poly₁ d n)) (spectrality_poly₁_poly_quad d m)).trans hRHS)
    exact (mul_eq_zero.mp hprod).resolve_right (d.hH n)

/-! ### Real Simple Roots, Modal Matrix Powers, Moments, and Gaussian Quadrature -/

section RootsAndQuadrature

private lemma pearsonDomain_ordConnected (lo hi : EReal) :
    Set.OrdConnected (pearsonDomain lo hi) := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rw [Set.mem_Icc] at hz; rw [mem_pearsonDomain_iff] at hx hy ⊢
  exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr hz.1),
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2) hy.2⟩

private lemma eval_constant_sign_on_pearsonDomain {lo hi : EReal} (hlo : lo < hi)
    {R : ℝ[X]} (hR : ∀ x ∈ pearsonDomain lo hi, R.eval x ≠ 0) :
    (∀ x ∈ pearsonDomain lo hi, 0 < R.eval x) ∨ (∀ x ∈ pearsonDomain lo hi, R.eval x < 0) := by
  obtain ⟨x₀, hx₀⟩ := pearsonDomain_nonempty hlo
  rcases lt_or_gt_of_ne (hR x₀ hx₀) with hneg | hpos
  · right; intro y hy; rcases lt_or_gt_of_ne (hR y hy) with hy_neg | hy_pos
    · exact hy_neg
    · obtain ⟨z, hz, hRz⟩ := intermediate_value_uIcc R.continuous.continuousOn
        (Set.mem_uIcc_of_le hneg.le hy_pos.le)
      exact absurd hRz (hR z ((pearsonDomain_ordConnected lo hi).uIcc_subset hx₀ hy hz))
  · left; intro y hy; rcases lt_or_gt_of_ne (hR y hy) with hy_neg | hy_pos
    · obtain ⟨z, hz, hRz⟩ := intermediate_value_uIcc R.continuous.continuousOn
        (Set.mem_uIcc_of_le hy_neg.le hpos.le)
      exact absurd hRz (hR z ((pearsonDomain_ordConnected lo hi).uIcc_subset hy hx₀ hz))
    · exact hy_pos

private lemma measureBilinearForm_poly_eq_zero_of_degree_lt {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) {k : ℕ} {Q : ℝ[X]} (hQ : Q.degree < k) :
    ∫ x : ℝ, Q.eval x * (poly₁ d k).eval x ∂μ = 0 := by
  have heq : (∫ x : ℝ, Q.eval x * (poly₁ d k).eval x ∂μ) =
      measureBilinearForm μ hμ (poly₁ d k) Q := by
    rw [measureBilinearForm_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [heq]; by_cases hQ0 : Q = 0
  · subst hQ0; simp
  · have hQ_nat : Q.natDegree < k := by rwa [degree_eq_natDegree hQ0, Nat.cast_lt] at hQ
    conv_lhs => rw [poly_as_sum_range_quad Q]
    rw [map_sum]; refine sum_eq_zero fun j hj ↦ ?_; rw [mem_range] at hj
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul,
      orthogonality_poly₁_monomial d (by omega : j ≤ k),
      ite_eq_right_iff.mpr (fun heq ↦ by omega), mul_zero]

/-- All `k` roots of `poly₁ d k` are real, distinct, simple, and lie in `pearsonDomain lo hi`
when `μ` is supported on `(lo, hi)` and assigns strictly positive integral to nonzero nonnegative
polynomials on `(lo, hi)`. -/
theorem poly₁_roots_in_domain_and_simple {lo hi : EReal} (hlo : lo < hi) (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ))
    (hsupp : μ (pearsonDomain lo hi)ᶜ = 0)
    (hpos : ∀ Q : ℝ[X], Q ≠ 0 → (∀ x ∈ pearsonDomain lo hi, 0 ≤ Q.eval x) → 0 < ∫ x, Q.eval x ∂μ)
    (k : ℕ) :
    ∃ α : Fin k → ℝ, StrictMono α ∧
      (∀ l : Fin k, α l ∈ pearsonDomain lo hi) ∧
      (∀ l : Fin k, (poly₁ d k).eval (α l) = 0) ∧
      (∀ z : ℝ, (poly₁ d k).eval z = 0 ↔ ∃ l : Fin k, α l = z) ∧
      (∀ l : Fin k, (poly₁ d k).derivative.eval (α l) ≠ 0) := by
  classical
  let P := poly₁ d k
  have hP_ne : P ≠ 0 := (monic_poly₁ d k).ne_zero
  have hP_deg : P.natDegree = k := natDegree_poly₁ d k
  let S : Finset ℝ :=
    P.roots.toFinset.filter (fun r ↦ r ∈ pearsonDomain lo hi ∧ Odd (P.rootMultiplicity r))
  have hS_ge : k ≤ S.card := by
    by_contra hlt; push Not at hlt
    let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
    have hQ_ne : Q ≠ 0 := (monic_prod_X_sub_C id S).ne_zero
    have hQ_deg : Q.degree < k := by
      rw [degree_eq_natDegree hQ_ne, natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
      simp [Nat.cast_lt.mpr hlt]
    have horth : ∫ x : ℝ, (Q * P).eval x ∂μ = 0 := by
      simpa only [eval_mul] using measureBilinearForm_poly_eq_zero_of_degree_lt d hQ_deg
    obtain ⟨q, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
    have hPfac : P = (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) * q := by
      rw [← prod_multiset_root_eq_finset_root, hqp]
    have hq_ne : q ≠ 0 := fun hq0 ↦ hP_ne (by rw [hPfac, hq0, mul_zero])
    let A : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∈ pearsonDomain lo hi)
    let B : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∉ pearsonDomain lo hi)
    have hsplit : P.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
    have hSA : S ⊆ A := fun r hr ↦ by
      simp only [S, A, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
    let R : ℝ[X] := (∏ r ∈ B, (X - C r) ^ P.rootMultiplicity r) * q
    have hR_no : ∀ x ∈ pearsonDomain lo hi, R.eval x ≠ 0 := fun x hx hRx ↦ by
      rw [eval_mul, eval_prod] at hRx; rcases mul_eq_zero.mp hRx with hB0 | hq0
      · rw [Finset.prod_eq_zero_iff] at hB0; rcases hB0 with ⟨r, hrB, hr0⟩
        rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
        have hxr : x = r := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0); subst hxr
        exact (mem_filter.mp hrB).2 hx
      · exact Multiset.notMem_zero x (hqroots ▸ (mem_roots hq_ne).mpr hq0)
    have hQPeval : ∀ x : ℝ, (Q * P).eval x =
        (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) * R.eval x :=
      fun x ↦ by
        have hPev : P.eval x = (∏ r ∈ A, (x - r) ^ P.rootMultiplicity r) * R.eval x := by
          conv_lhs =>
            rw [hPfac, hsplit, Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _),
              mul_assoc]
          simp only [R, A, B, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
        have hQev : Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
          rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
          simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
          exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
        rw [eval_mul, hQev, hPev, ← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
        exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, add_comm]
    have heven : ∀ r ∈ A, Even (P.rootMultiplicity r + if r ∈ S then 1 else 0) := fun r hr ↦ by
      by_cases hodd : Odd (P.rootMultiplicity r)
      · have hrS : r ∈ S := by simp only [S, A, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2, hodd⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrS h]; exact hodd.add_odd odd_one
      · have hrS : r ∉ S := fun h ↦ hodd (mem_filter.mp h).2.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS, add_zero]
        exact Nat.not_odd_iff_even.mp hodd
    have hprod_nn : ∀ x : ℝ,
        0 ≤ ∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
      fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven r hr).pow_nonneg (x - r)
    have hQP_ne : Q * P ≠ 0 := mul_ne_zero hQ_ne hP_ne
    have hsupp_use : μ.restrict (pearsonDomain lo hi) = μ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
    rcases eval_constant_sign_on_pearsonDomain hlo hR_no with hR_pos | hR_neg
    · have hpos_QP := hpos (Q * P) hQP_ne (fun x hx ↦
        hQPeval x ▸ mul_nonneg (hprod_nn x) (hR_pos x hx).le)
      rw [← hsupp_use] at hpos_QP horth; linarith
    · have hpos_QP := hpos (-(Q * P)) (neg_ne_zero.mpr hQP_ne) (fun x hx ↦ by
        rw [eval_neg, hQPeval x]
        linarith [mul_nonpos_of_nonneg_of_nonpos (hprod_nn x) (hR_neg x hx).le])
      have hneg_int : ∫ x : ℝ, (-(Q * P)).eval x ∂μ = -∫ x : ℝ, (Q * P).eval x ∂μ := by
        simp_rw [eval_neg]; exact integral_neg _
      rw [← hsupp_use] at hpos_QP horth hneg_int; linarith
  have hS_sub : S ⊆ P.roots.toFinset := Finset.filter_subset _ _
  have hS_le := Finset.card_le_card hS_sub
  have hfin_le := Multiset.toFinset_card_le P.roots
  have hroots_le : P.roots.card ≤ k := by simpa [hP_deg] using Polynomial.card_roots' P
  have hS_card : S.card = k := by omega
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hnodup : P.roots.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup).mp (by omega)
  let α : Fin k → ℝ := S.orderEmbOfFin hS_card
  refine ⟨α, (S.orderEmbOfFin hS_card).strictMono, ?_, ?_, ?_, ?_⟩
  · exact fun l ↦ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS_card l)).2.1
  · exact fun l ↦ (mem_roots hP_ne).mp
      (Multiset.mem_toFinset.mp (hS_eq ▸ Finset.orderEmbOfFin_mem S hS_card l))
  · intro z; constructor
    · intro hz
      have hz' : z ∈ (S : Set ℝ) := by
        change z ∈ S; rw [hS_eq, Multiset.mem_toFinset, mem_roots hP_ne]; exact hz
      rwa [← Finset.range_orderEmbOfFin S hS_card] at hz'
    · rintro ⟨l, rfl⟩
      exact (mem_roots hP_ne).mp
        (Multiset.mem_toFinset.mp (hS_eq ▸ Finset.orderEmbOfFin_mem S hS_card l))
  · intro l hderiv
    have hl : α l ∈ P.roots :=
      Multiset.mem_toFinset.mp (hS_eq ▸ Finset.orderEmbOfFin_mem S hS_card l)
    have hmult : P.rootMultiplicity (α l) ≤ 1 := by
      rw [← Polynomial.count_roots]; exact (Multiset.nodup_iff_count_le_one.mp hnodup) (α l)
    have h1lt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP_ne).mpr
      ⟨(mem_roots hP_ne).mp hl, hderiv⟩
    omega

/-- All eigenvalues of the `k × k` truncation of the Jacobi matrix lie in `pearsonDomain lo hi`
and have multiplicity `1` in the characteristic polynomial. -/
theorem eigenvalues_leadingPrincipal_spectralMatrix_in_domain {lo hi : EReal} (hlo : lo < hi)
    (μ : Measure ℝ) (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ))
    (hsupp : μ (pearsonDomain lo hi)ᶜ = 0)
    (hpos : ∀ Q : ℝ[X], Q ≠ 0 → (∀ x ∈ pearsonDomain lo hi, 0 ≤ Q.eval x) → 0 < ∫ x, Q.eval x ∂μ)
    (k : ℕ) {z : ℝ}
    (hz : Module.End.HasEigenvalue
      (Matrix.toLin' (Matrix.leadingPrincipal (spectralMatrix₁ d) k)) z) :
    z ∈ pearsonDomain lo hi ∧
      (Matrix.leadingPrincipal (spectralMatrix₁ d) k).charpoly.rootMultiplicity z = 1 := by
  classical
  have hz_root := (eigenvalue_leadingPrincipal_spectralMatrix₁_iff_root d k z).mp hz
  obtain ⟨α, _, hdom, hroots, hiff, hderiv⟩ :=
    poly₁_roots_in_domain_and_simple hlo μ hμ d hsupp hpos k
  obtain ⟨l, rfl⟩ := (hiff z).mp hz_root
  refine ⟨hdom l, ?_⟩; rw [charpoly_leadingPrincipal_spectralMatrix₁]
  have hP_ne : poly₁ d k ≠ 0 := (monic_poly₁ d k).ne_zero
  have hge := (Polynomial.rootMultiplicity_pos hP_ne).mpr (hroots l)
  have hnot : ¬ 1 < (poly₁ d k).rootMultiplicity (α l) := fun h ↦
    hderiv l ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hP_ne).mp h).2
  omega

/-- Measure `w.u dx` on `ℝ` induced by a `PearsonWeightData` structure. -/
def measure_of_pearsonWeight (w : PearsonWeightData) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (w.u x))

theorem measure_of_pearsonWeight_def (w : PearsonWeightData) :
    measure_of_pearsonWeight w = volume.withDensity (fun x ↦ ENNReal.ofReal (w.u x)) := by rfl

private lemma pearsonWeight_u_aemeasurable (w : PearsonWeightData) :
    AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (w.u x)) volume := by
  have h1 : Integrable w.u volume := by simpa only [eval_one, one_mul] using w.hintegrable 1 1
  exact ENNReal.measurable_ofReal.comp_aemeasurable h1.aestronglyMeasurable.aemeasurable

/-- Positivity, finiteness, and support properties of `measure_of_pearsonWeight w` when
`w.u > 0` on `pearsonDomain w.lo w.hi`. -/
theorem pos_integral_of_pearsonWeight (w : PearsonWeightData)
    (hu_pos : ∀ x ∈ pearsonDomain w.lo w.hi, 0 < w.u x) :
    IsFiniteMeasure (measure_of_pearsonWeight w) ∧
    (measure_of_pearsonWeight w) (pearsonDomain w.lo w.hi)ᶜ = 0 ∧
    (∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) (measure_of_pearsonWeight w)) ∧
    (∀ p q : ℝ[X],
      (∫ x : ℝ, p.eval x * q.eval x ∂(measure_of_pearsonWeight w)) = w.bilinearForm p q) ∧
    (∀ Q : ℝ[X], Q ≠ 0 → (∀ x ∈ pearsonDomain w.lo w.hi, 0 ≤ Q.eval x) →
      0 < ∫ x : ℝ, Q.eval x ∂(measure_of_pearsonWeight w)) := by
  have hu_nn : ∀ x : ℝ, 0 ≤ w.u x := fun x ↦ by
    by_cases hx : x ∈ pearsonDomain w.lo w.hi
    · exact (hu_pos x hx).le
    · rw [w.hu_zero_of_not_mem x hx]
  have hae_m := pearsonWeight_u_aemeasurable w
  have hae_lt : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal (w.u x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure (measure_of_pearsonWeight w) := by
    rw [isFiniteMeasure_iff, measure_of_pearsonWeight_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have h1 : Integrable w.u volume := by simpa only [eval_one, one_mul] using w.hintegrable 1 1
    exact lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hu_nn x)]) h1.hasFiniteIntegral
  have hsupp : (measure_of_pearsonWeight w) (pearsonDomain w.lo w.hi)ᶜ = 0 := by
    rw [measure_of_pearsonWeight_def,
      withDensity_apply _ (measurableSet_pearsonDomain w.lo w.hi).compl]
    exact setLIntegral_eq_zero (measurableSet_pearsonDomain w.lo w.hi).compl fun x hx ↦
      by simp [w.hu_zero_of_not_mem x hx]
  have hint : ∀ p q : ℝ[X],
      Integrable (fun x : ℝ ↦ p.eval x * q.eval x) (measure_of_pearsonWeight w) := fun p q ↦ by
    rw [measure_of_pearsonWeight_def, integrable_withDensity_iff_integrable_smul₀' hae_m hae_lt]
    exact (w.hintegrable p q).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hu_nn x)]; ring)
  have heq : ∀ p q : ℝ[X],
      (∫ x : ℝ, p.eval x * q.eval x ∂(measure_of_pearsonWeight w)) = w.bilinearForm p q :=
    fun p q ↦ by
      rw [measure_of_pearsonWeight_def, integral_withDensity_eq_integral_toReal_smul₀ hae_m hae_lt,
        w.bilinearForm_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (hu_nn x)]; ring)
  refine ⟨hfin, hsupp, hint, heq, fun Q hQ hQ_nn ↦ ?_⟩
  have hQ_pos : 0 < w.bilinearForm Q 1 := by
    rw [w.bilinearForm_eq_setIntegral]
    let f : ℝ → ℝ := fun x ↦ Q.eval x * (1 : ℝ[X]).eval x * w.u x
    have hf_nn : ∀ x ∈ pearsonDomain w.lo w.hi, 0 ≤ f x := fun x hx ↦ by
      simp only [f, eval_one, mul_one]; exact mul_nonneg (hQ_nn x hx) (hu_pos x hx).le
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (measurableSet_pearsonDomain w.lo w.hi) hf_nn)
      (w.hintegrable Q 1).integrableOn]
    have hex_ne : ∃ x₀ ∈ pearsonDomain w.lo w.hi, Q.eval x₀ ≠ 0 := by
      by_contra h0; push Not at h0
      have h0b := w.bilinearForm_self_pos hu_pos hQ
      rw [w.bilinearForm_eq_setIntegral,
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [h0 x hx]] at h0b
      exact lt_irrefl 0 h0b
    obtain ⟨x₀, hx₀, hQx₀⟩ := hex_ne
    have hf_cont : ContinuousAt f x₀ :=
      (Q.continuous.continuousAt.mul (1 : ℝ[X]).continuous.continuousAt).mul
        (w.hu_diff x₀ hx₀).continuousAt
    have hf₀ : 0 < f x₀ := by
      simp only [f, eval_one, mul_one]
      exact mul_pos (lt_of_le_of_ne (hQ_nn x₀ hx₀) hQx₀.symm) (hu_pos x₀ hx₀)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <|
      Filter.inter_mem (hf_cont.eventually (Ioi_mem_nhds hf₀))
        ((isOpen_pearsonDomain w.lo w.hi).mem_nhds hx₀)
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hr)
      (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr (hball hx).1.ne', (hball hx).2⟩)
  have hQ1 := heq Q 1; simp only [eval_one, mul_one] at hQ1; exact hQ1.symm ▸ hQ_pos

/-- Modal matrix `ℙ_{i,j} = P_{1,i}(α_j)` of size `k × k`. -/
def modalMatrix {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (α : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  fun i j ↦ (poly₁ d i.val).eval (α j)

theorem modalMatrix_def {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (α : Fin k → K) :
    modalMatrix d k α = fun i j ↦ (poly₁ d i.val).eval (α j) := by rfl

@[simp] theorem modalMatrix_apply {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (α : Fin k → K) (i j : Fin k) :
    modalMatrix d k α i j = (poly₁ d i.val).eval (α j) := by rfl

/-- Factorization `ℙ = S₁^{[k]} * V(α)ᵀ` of the modal matrix. -/
theorem modalMatrix_eq_leadingPrincipal_mul_vandermonde_transpose {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) (α : Fin k → K) :
    modalMatrix d k α = Matrix.leadingPrincipal d.S₁ k * (Matrix.vandermonde α)ᵀ := by
  ext i j; rw [modalMatrix_apply, poly₁_def, ← coe_evalRingHom, map_sum, Matrix.mul_apply]
  simp_rw [Matrix.leadingPrincipal_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ d.S₁ i.val r * α j ^ r) k,
    ← sum_subset (range_mono (Nat.succ_le_of_lt i.isLt))]
  · exact sum_congr rfl fun r _ ↦ by simp
  · intro r hr hk; rw [mem_range] at hr hk; rw [d.hS₁.1 i.val r (by omega), zero_mul]

/-- Determinant of the modal matrix equals the Vandermonde determinant `det V(α)`. -/
theorem det_modalMatrix {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (α : Fin k → K) :
    (modalMatrix d k α).det = (Matrix.vandermonde α).det := by
  rw [modalMatrix_eq_leadingPrincipal_mul_vandermonde_transpose, Matrix.det_mul,
    Matrix.det_transpose]
  have hS_det : (Matrix.leadingPrincipal d.S₁ k).det = 1 :=
    det_of_finUnitLower ((isFinUnitLower_iff _).mpr
      ⟨fun i j hij ↦ d.hS₁.1 i.val j.val hij, fun i ↦ d.hS₁.2 i.val⟩)
  rw [hS_det, one_mul]

/-- The modal matrix `modalMatrix d k α` is invertible whenever `α : Fin k → K` is injective. -/
theorem modalMatrix_isUnit {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) {α : Fin k → K} (hα : Function.Injective α) :
    IsUnit (modalMatrix d k α) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_modalMatrix]
  exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα)

/-- Eigenvector relation `J₁^{[k]} * ℙ = ℙ * diag(α)` when `α` lists roots of `P_{1,k}`. -/
theorem leadingPrincipal_spectralMatrix_mul_modalMatrix {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) (α : Fin k → K)
    (hroots : ∀ l : Fin k, (poly₁ d k).eval (α l) = 0) :
    Matrix.leadingPrincipal (spectralMatrix₁ d) k * modalMatrix d k α =
      modalMatrix d k α * Matrix.diagonal α := by
  ext i l; rw [Matrix.mul_apply, Matrix.mul_diagonal, modalMatrix_apply]
  have hspec := spectrality_poly₁ d i.val (α l); rw [mul_comm (α l)] at hspec
  simp_rw [Matrix.leadingPrincipal_apply, modalMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ spectralMatrix₁ d i.val j * (poly₁ d j).eval (α l)) k]
  by_cases hi : i.val + 1 < k
  · rw [← sum_subset (range_mono (by omega : i.val + 2 ≤ k)), hspec]
    intro j hj hk; rw [mem_range] at hj hk
    rw [(spectralMatrix₁_isLowerUniHessenberg d).1 i.val j (by omega), zero_mul]
  · have hik : i.val + 1 = k := by omega
    have hs := sum_range_succ
      (fun j ↦ spectralMatrix₁ d i.val j * (poly₁ d j).eval (α l)) (i.val + 1)
    rw [(spectralMatrix₁_isLowerUniHessenberg d).2 i.val, one_mul,
      congrArg (fun n ↦ ∑ j ∈ range n, spectralMatrix₁ d i.val j * (poly₁ d j).eval (α l)) hik,
      congrArg (fun n ↦ (poly₁ d n).eval (α l)) hik, hroots l, add_zero] at hs
    rw [← hs, hspec]

/-- Spectral diagonalization of powers `(J₁^{[k]}) ^ j = ℙ * diag(α ^ j) * ℙ⁻¹`. -/
theorem leadingPrincipal_spectralMatrix_pow_modal {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) (α : Fin k → K)
    (hroots : ∀ l : Fin k, (poly₁ d k).eval (α l) = 0) (hα : Function.Injective α) (j : ℕ) :
    (Matrix.leadingPrincipal (spectralMatrix₁ d) k) ^ j =
      modalMatrix d k α * Matrix.diagonal (fun l ↦ (α l) ^ j) * (modalMatrix d k α)⁻¹ := by
  let P := modalMatrix d k α
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp (modalMatrix_isUnit d k hα)
  have hJ_conj : Matrix.leadingPrincipal (spectralMatrix₁ d) k = P * Matrix.diagonal α * P⁻¹ := by
    have hmul := congrArg (· * P⁻¹) (leadingPrincipal_spectralMatrix_mul_modalMatrix d k α hroots)
    simpa [P, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one] using hmul
  induction j with
  | zero =>
    simp only [pow_zero]
    have hdiag1 : Matrix.diagonal (fun _ : Fin k ↦ (1 : K)) = 1 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    rw [hdiag1, Matrix.mul_one, Matrix.mul_nonsing_inv P hP_det]
  | succ j ih =>
    rw [pow_succ, ih, hJ_conj]
    calc (P * Matrix.diagonal (fun l ↦ α l ^ j) * P⁻¹) * (P * Matrix.diagonal α * P⁻¹)
        = P * (Matrix.diagonal (fun l ↦ α l ^ j) * (P⁻¹ * P) * Matrix.diagonal α) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal (fun l ↦ α l ^ j) * Matrix.diagonal α) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hP_det, Matrix.mul_one]
      _ = P * Matrix.diagonal (fun l ↦ α l ^ (j + 1)) * P⁻¹ := by
          congr 2; ext a b; by_cases hab : a = b <;> simp [hab, pow_succ]

/-- Powers of a semi-infinite matrix `A ^ j` via left multiplication by `A`. -/
def infMatPow {K : Type*} [Zero K] [One K] [NonUnitalNonAssocSemiring K]
    (A : ℕ → ℕ → K) : ℕ → ℕ → ℕ → K
  | 0 => Matrix.infOne
  | j + 1 => Matrix.infMul A (infMatPow A j)

@[simp] theorem infMatPow_zero {K : Type*} [Zero K] [One K] [NonUnitalNonAssocSemiring K]
    (A : ℕ → ℕ → K) : infMatPow A 0 = Matrix.infOne := by rfl

@[simp] theorem infMatPow_succ {K : Type*} [Zero K] [One K] [NonUnitalNonAssocSemiring K]
    (A : ℕ → ℕ → K) (j : ℕ) : infMatPow A (j + 1) = Matrix.infMul A (infMatPow A j) := by rfl

private lemma infMatPow_isInfRowBounded {K : Type*} [Semiring K] {A : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) (j : ℕ) : Matrix.IsInfRowBounded (infMatPow A j) := by
  induction j with
  | zero => exact fun i ↦ ⟨i + 1, fun k hk ↦ Matrix.infOne_apply_ne (by omega)⟩
  | succ j ih => exact hA.infMul ih

private lemma infMatPow_succ_right {K : Type*} [Semiring K] {A : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) (j : ℕ) :
    infMatPow A (j + 1) = Matrix.infMul (infMatPow A j) A := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc infMatPow A (j + 2)
        = Matrix.infMul A (infMatPow A (j + 1)) := infMatPow_succ A (j + 1)
      _ = Matrix.infMul A (Matrix.infMul (infMatPow A j) A) := by rw [ih]
      _ = Matrix.infMul (Matrix.infMul A (infMatPow A j)) A :=
          (Matrix.infMul_assoc_of_row_bounded hA (infMatPow_isInfRowBounded hA j) A).symm
      _ = Matrix.infMul (infMatPow A (j + 1)) A := by rw [← infMatPow_succ]

private lemma infMatPow_spectralMatrix_bound {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (j m r : ℕ) (hmj : m + j < r) :
    infMatPow (spectralMatrix₁ d) j m r = 0 := by
  induction j generalizing m r with
  | zero => exact Matrix.infOne_apply_ne (by omega)
  | succ j ih =>
    rw [infMatPow_succ, Matrix.infMul_eq_sum_range_of_row_bound (M := m + 2)
      (fun k hk ↦ (spectralMatrix₁_isLowerUniHessenberg d).1 m k (by omega))]
    exact sum_eq_zero fun k hk ↦ by rw [mem_range] at hk; rw [ih k r (by omega), mul_zero]

private lemma pow_X_mul_poly₁ {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (j m : ℕ) :
    X ^ j * poly₁ d m =
      ∑ r ∈ range (m + j + 1), C (infMatPow (spectralMatrix₁ d) j m r) * poly₁ d r := by
  have hJ_row : Matrix.IsInfRowBounded (spectralMatrix₁ d) :=
    fun i ↦ ⟨i + 2, fun k hk ↦ (spectralMatrix₁_isLowerUniHessenberg d).1 i k (by omega)⟩
  induction j with
  | zero =>
    rw [pow_zero, one_mul, add_zero, infMatPow_zero, sum_eq_single m]
    · simp
    · intro r _ hrm; simp [Matrix.infOne_apply_ne hrm.symm]
    · exact fun hm ↦ absurd (mem_range.mpr (Nat.lt_succ_self m)) hm
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, mul_sum]
    calc
      ∑ r ∈ range (m + j + 1), X * (C (infMatPow (spectralMatrix₁ d) j m r) * poly₁ d r)
        = ∑ r ∈ range (m + j + 1), C (infMatPow (spectralMatrix₁ d) j m r) *
            ∑ s ∈ range (r + 2), C (spectralMatrix₁ d r s) * poly₁ d s :=
          sum_congr rfl fun r _ ↦ by rw [mul_left_comm, ← spectrality_poly₁_poly_quad d r]
      _ = ∑ r ∈ range (m + j + 1), ∑ s ∈ range (m + j + 2),
            C (infMatPow (spectralMatrix₁ d) j m r * spectralMatrix₁ d r s) * poly₁ d s := by
          refine sum_congr rfl fun r hr ↦ ?_; rw [mem_range] at hr
          rw [mul_sum, ← sum_subset (range_mono (by omega : r + 2 ≤ m + j + 2))]
          · exact sum_congr rfl fun s _ ↦ by rw [map_mul, mul_assoc]
          · intro s hs hk; rw [mem_range] at hs hk
            rw [(spectralMatrix₁_isLowerUniHessenberg d).1 r s (by omega), mul_zero, map_zero,
              zero_mul]
      _ = ∑ s ∈ range (m + (j + 1) + 1),
            C (infMatPow (spectralMatrix₁ d) (j + 1) m s) * poly₁ d s := by
          rw [sum_comm]; refine sum_congr rfl fun s _ ↦ ?_
          rw [infMatPow_succ_right hJ_row,
            Matrix.infMul_eq_sum_range_of_row_bound (M := m + j + 1)
              (fun r hr ↦ infMatPow_spectralMatrix_bound d j m r (by omega)),
            map_sum, sum_mul]

/-- Moment identity `B (X ^ j) 1 = (J₁ ^ j)_{0,0} * H_0`. -/
theorem moment_eq_infMatPow_spectralMatrix {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (j : ℕ) :
    B (X ^ j) 1 = infMatPow (spectralMatrix₁ d) j 0 0 * d.H 0 := by
  have hX : X ^ j = ∑ r ∈ range (j + 1), C (infMatPow (spectralMatrix₁ d) j 0 r) * poly₁ d r := by
    simpa only [poly₁_zero_quad d, mul_one, zero_add] using pow_X_mul_poly₁ d j 0
  conv_lhs => rw [hX]
  rw [map_sum, LinearMap.sum_apply, sum_eq_single 0]
  · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h0 := orthogonality_poly₁_monomial d (le_refl 0)
    simp only [pow_zero, ↓reduceIte] at h0; rw [h0]
  · intro r _ hr0
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h0 := orthogonality_poly₁_monomial d (Nat.zero_le r)
    rw [pow_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hr0)] at h0; rw [h0, mul_zero]
  · exact fun h0 ↦ absurd (mem_range.mpr (Nat.zero_lt_succ j)) h0

/-- Measure moment identity `∫ x, x ^ j ∂μ = (J₁ ^ j)_{0,0} * H_0`. -/
theorem moment_eq_infMatPow_spectralMatrix_measure (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ)) (j : ℕ) :
    ∫ x : ℝ, x ^ j ∂μ = infMatPow (spectralMatrix₁ d) j 0 0 * d.H 0 := by
  have h := moment_eq_infMatPow_spectralMatrix d j
  simpa only [measureBilinearForm_apply, eval_pow, eval_X, eval_one, mul_one] using h

private lemma sum_fin_eq_sum_range_dite {K : Type*} [AddCommMonoid K] (k : ℕ) (g : Fin k → K) :
    ∑ j : Fin k, g j = ∑ m ∈ range k, if hm : m < k then g ⟨m, hm⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if hm : m < k then g ⟨m, hm⟩ else 0) k]
  exact sum_congr rfl fun j _ ↦ by simp only [dite_eq_left j.isLt, Fin.eta]

/-- For a tridiagonal semi-infinite matrix `T`, `(T ^ b)_{r, s}` agrees with
`((T^{[k]}) ^ b)_{r, s}` whenever `r, s < k` and `r + s + b < 2 * k`. -/
theorem infMatPow_eq_leadingPrincipal_pow {K : Type*} [Semiring K] {T : ℕ → ℕ → K}
    (hT : ∀ m n : ℕ, m + 1 < n ∨ n + 1 < m → T m n = 0) :
    ∀ {b k r s : ℕ} (hr : r < k) (hs : s < k), r + s + b < 2 * k →
      infMatPow T b r s = ((Matrix.leadingPrincipal T k) ^ b) ⟨r, hr⟩ ⟨s, hs⟩ := by
  have hT_row : Matrix.IsInfRowBounded T := fun i ↦ ⟨i + 2, fun j hj ↦ hT i j (Or.inl (by omega))⟩
  intro b; induction b with
  | zero =>
    intro k r s hr hs _
    rw [infMatPow_zero, pow_zero, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  | succ b ih =>
    intro k r s hr hs hlt
    by_cases hr1 : r + 1 < k
    · rw [infMatPow_succ, pow_succ', Matrix.mul_apply,
        Matrix.infMul_eq_sum_range_of_row_bound (M := r + 2)
          (fun m hm ↦ hT r m (Or.inl (by omega)))]
      simp_rw [Matrix.leadingPrincipal_apply]
      rw [sum_fin_eq_sum_range_dite k
          (fun j ↦ T r j.val * (Matrix.leadingPrincipal T k ^ b) j ⟨s, hs⟩),
        ← sum_subset (range_mono (by omega : r + 2 ≤ k))]
      · refine sum_congr rfl fun m hm ↦ ?_; rw [mem_range] at hm
        have hmk : m < k := by omega
        rw [dite_eq_left hmk, ih hmk hs (by omega)]
      · intro m hm hk; rw [mem_range] at hm hk
        rw [dite_eq_left hm]; change T r m * _ = 0; rw [hT r m (Or.inl (by omega)), zero_mul]
    · by_cases hs1 : s + 1 < k
      · rw [infMatPow_succ_right hT_row, pow_succ, Matrix.mul_apply,
          Matrix.infMul_eq_sum_range_of_col_bound (M := s + 2)
            (fun m hm ↦ hT m s (Or.inr (by omega)))]
        simp_rw [Matrix.leadingPrincipal_apply]
        rw [sum_fin_eq_sum_range_dite k
            (fun j ↦ (Matrix.leadingPrincipal T k ^ b) ⟨r, hr⟩ j * T j.val s),
          ← sum_subset (range_mono (by omega : s + 2 ≤ k))]
        · refine sum_congr rfl fun m hm ↦ ?_; rw [mem_range] at hm
          have hmk : m < k := by omega
          rw [dite_eq_left hmk, ih hr hmk (by omega)]
        · intro m hm hk; rw [mem_range] at hm hk
          rw [dite_eq_left hm]; change _ * T m s = 0; rw [hT m s (Or.inr (by omega)), mul_zero]
      · have hb0 : b = 0 := by omega
        subst hb0
        rw [infMatPow_succ, infMatPow_zero, Matrix.infMul_infOne, pow_one,
          Matrix.leadingPrincipal_apply]

/-- Gaussian quadrature Christoffel weight `λ_l = H_0 * (ℙ⁻¹)_{l, 0}`. -/
def gaussQuadWeight {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (hk : 0 < k) (α : Fin k → K) (l : Fin k) : K :=
  d.H 0 * (modalMatrix d k α)⁻¹ l ⟨0, hk⟩

theorem gaussQuadWeight_def {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (hk : 0 < k) (α : Fin k → K) (l : Fin k) :
    gaussQuadWeight d k hk α l = d.H 0 * (modalMatrix d k α)⁻¹ l ⟨0, hk⟩ := by rfl

/-- Exactness of the `k`-point Gaussian quadrature rule on monomials `x ^ j` for `j < 2 * k`. -/
theorem gaussian_quadrature_exact (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ)) {k : ℕ} (hk : 0 < k)
    (α : Fin k → ℝ) (hroots : ∀ l : Fin k, (poly₁ d k).eval (α l) = 0)
    (hα : Function.Injective α) {j : ℕ} (hj : j < 2 * k) :
    ∫ x : ℝ, x ^ j ∂μ = ∑ l : Fin k, gaussQuadWeight d k hk α l * (α l) ^ j := by
  have htrid := measure_spectralMatrix₁_tridiagonal μ hμ d
  rw [moment_eq_infMatPow_spectralMatrix_measure μ hμ d j,
    infMatPow_eq_leadingPrincipal_pow htrid hk hk (by omega),
    leadingPrincipal_spectralMatrix_pow_modal d k α hroots hα j, Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_diagonal, modalMatrix_apply, poly₁_zero_quad d, eval_one, one_mul,
    gaussQuadWeight_def]
  ring

/-- Exactness of the `k`-point Gaussian quadrature rule for all polynomials `P` of degree
`< 2 * k`. -/
theorem gaussian_quadrature_poly (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ)) {k : ℕ} (hk : 0 < k)
    (α : Fin k → ℝ) (hroots : ∀ l : Fin k, (poly₁ d k).eval (α l) = 0)
    (hα : Function.Injective α) {P : ℝ[X]} (hP : P.degree < 2 * k) :
    ∫ x : ℝ, P.eval x ∂μ = ∑ l : Fin k, gaussQuadWeight d k hk α l * P.eval (α l) := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have hP_nat : P.natDegree < 2 * k := by rw [degree_eq_natDegree hP0] at hP; exact_mod_cast hP
  conv_lhs => rw [poly_as_sum_range_quad P]
  conv_rhs => rw [poly_as_sum_range_quad P]
  simp_rw [← coe_evalRingHom, map_sum, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  have hint_term : ∀ j ∈ range (P.natDegree + 1),
      Integrable (fun x : ℝ ↦ P.coeff j * x ^ j) μ := fun j _ ↦ by
    simpa only [eval_pow, eval_X, eval_one, mul_one] using (hμ (X ^ j) 1).const_mul (P.coeff j)
  rw [integral_finsetSum _ hint_term]; simp_rw [integral_const_mul, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
  rw [gaussian_quadrature_exact μ hμ d hk α hroots hα (by omega), mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

end RootsAndQuadrature

end Papers.arxiv_1907_04280
