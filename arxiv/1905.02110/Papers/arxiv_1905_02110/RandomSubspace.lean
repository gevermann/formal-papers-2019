module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Bab Hadiashar, Ashwin Nayak, "On the
   Entanglement Cost of One-Shot Compression", arXiv:1905.02110,
   https://arxiv.org/abs/1905.02110, DOI: https://doi.org/10.22331/q-2020-06-25-286. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.UnitaryHaarConcentration
public import Papers.arxiv_1905_02110.Defs
public import Papers.arxiv_1905_02110.Preliminaries
public import Papers.arxiv_1905_02110.SubspaceNet

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Concentration on the Unitary Group (Theorem 2.2) and Random Subspaces (Lemma 3.2)

Recalls Theorem 2.2 (`\label{lemma-concentration}`, Meckes 2019, Theorem 5.17) from
`PaperLib.Probability.Concentration.UnitaryHaarConcentration` and proves Lemma 3.2, showing that
for a fixed `d`-dimensional subspace `W ⊆ ℂ^m ⊗ ℂ^p`, the
measurement semi-norm `‖(U P Uᴴ) ⊗ I_p‖_W` onto a Haar-random `ℓ`-dimensional subspace of `ℂ^m`
concentrates sharply around `ℓ / m`.

## Main definitions

* `rankProj`: the canonical rank-`ℓ` diagonal orthogonal projection on `ℂ^m`.

## Main results

* `thm_2_2_concentration`: Theorem 2.2.
* `lemma_3_2_main`: Lemma 3.2, the random-subspace projection tail bound.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix MeasureTheory PaperLib.Probability
open scoped ComplexOrder MatrixOrder ENNReal Kronecker

/-! ### Theorem 2.2: Concentration of Measure on the Unitary Group -/

/-- **Theorem 2.2** (`\label{lemma-concentration}`, Meckes 2019, Theorem 5.17, p. 159):
Concentration of measure for Frobenius-`κ`-Lipschitz functions on `Matrix.unitaryGroup (Fin m) ℂ`
under normalized Haar probability measure `η`. Recalled from `PaperLib`. -/
theorem thm_2_2_concentration {m : ℕ}
    (f : Matrix.unitaryGroup (Fin m) ℂ → ℝ) {κ t : ℝ}
    (hκ : 0 < κ) (ht : 0 < t)
    [MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    (η : Measure (Matrix.unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η]
    (hlip : ∀ U V : Matrix.unitaryGroup (Fin m) ℂ,
      |f U - f V| ≤ κ * frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) -
        (V : Matrix (Fin m) (Fin m) ℂ))) :
    η {U : Matrix.unitaryGroup (Fin m) ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
      ENNReal.ofReal (Real.exp (-(((m : ℝ) - 2) * t ^ 2) / (24 * κ ^ 2))) := by
  simpa [Fintype.card_fin] using
    PaperLib.Probability.unitaryHaar_concentration f hκ ht η hlip

/-! ### Canonical Rank-`ℓ` Projection and Helper Lemmas -/

/-- The canonical rank-`ℓ` diagonal orthogonal projection on `ℂ^m`. -/
def rankProj (m ℓ : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun i : Fin m ↦ if i.val < ℓ then (1 : ℂ) else 0)

theorem rankProj_eq (m ℓ : ℕ) :
    rankProj m ℓ = Matrix.diagonal (fun i : Fin m ↦ if i.val < ℓ then (1 : ℂ) else 0) := by
  rfl

theorem isMeasurementOp_rankProj (m ℓ : ℕ) : IsMeasurementOp (rankProj m ℓ) := by
  refine IsMeasurementOp.mk ?_ ?_
  · unfold rankProj
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    split_ifs <;> simp
  · rw [Matrix.le_iff]
    have hsub : (1 : Matrix (Fin m) (Fin m) ℂ) - rankProj m ℓ =
        Matrix.diagonal (fun i : Fin m ↦ if i.val < ℓ then (0 : ℂ) else 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [rankProj]; split_ifs <;> simp
      · simp [rankProj, hij]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro i
    split_ifs <;> simp

theorem trace_rankProj {m ℓ : ℕ} (hℓm : ℓ ≤ m) :
    (rankProj m ℓ).trace = (ℓ : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, rankProj, Matrix.diagonal_apply_eq]
  have hcard : (Finset.univ.filter (fun i : Fin m ↦ i.val < ℓ)).card = ℓ := by
    have hbij : Finset.univ.filter (fun i : Fin m ↦ i.val < ℓ) =
        (Finset.range ℓ).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hℓm⟩, by
            intro a b h
            apply Subtype.ext
            exact congrArg Fin.val h⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
      · rintro ⟨x, hx, hxi⟩; rw [← hxi]; exact hx
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    hcard]

theorem isMeasurementOp_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    IsMeasurementOp (U * M * Uᴴ) := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  refine IsMeasurementOp.mk ?_ ?_
  · exact hM.posSemidef.mul_mul_conjTranspose_same U
  · rw [Matrix.le_iff]
    have hsub : 1 - U * M * Uᴴ = U * (1 - M) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUU]
    rw [hsub]
    exact hM.one_sub_posSemidef.mul_mul_conjTranspose_same U

/-- Operator-norm bound by the Frobenius norm: `‖A v‖ ≤ ‖A‖_F ‖v‖`. -/
theorem norm_toEuclideanLin_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖A.toEuclideanLin v‖ ≤ frobeniusNorm A * ‖v‖ := by
  have hfrob_sq : frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    rw [frobeniusNorm_eq_sqrt_trace_conjTranspose_mul,
      Real.sq_sqrt (by
        have h : (Aᴴ * A).trace.re = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
            Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rw [h]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (frobeniusNorm A * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      hfrob_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hcs : (∑ j : n, ‖A i j‖ * ‖v.ofLp j‖) ^ 2 ≤
        (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖v.ofLp j‖)
    have htri : ‖∑ j : n, A i j * v.ofLp j‖ ≤ ∑ j : n, ‖A i j‖ * ‖v.ofLp j‖ := by
      calc ‖∑ j : n, A i j * v.ofLp j‖
          ≤ ∑ j : n, ‖A i j * v.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j : n, ‖A i j‖ * ‖v.ofLp j‖ := by simp_rw [norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hrhs : 0 ≤ frobeniusNorm A * ‖v‖ := mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg v)
  nlinarith [norm_nonneg (A.toEuclideanLin v)]

/-- The quadratic form `U ↦ Re ⟨v | (U P Uᴴ ⊗ I_p) | v⟩` is `2`-Lipschitz in Frobenius norm. -/
private lemma lipschitz_inner_unitary_conj_kron {m ℓ p : ℕ}
    (v : EuclideanSpace ℂ (Fin m × Fin p)) (hv : ‖v‖ = 1)
    (U W : Matrix.unitaryGroup (Fin m) ℂ) :
    |(@inner ℂ _ _ v ((((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re -
      (@inner ℂ _ _ v ((((W : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
        (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re| ≤
      2 * frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) - (W : Matrix (Fin m) (Fin m) ℂ)) := by
  let Um : Matrix (Fin m) (Fin m) ℂ := U
  let Wm : Matrix (Fin m) (Fin m) ℂ := W
  let P : Matrix (Fin m) (Fin m) ℂ := rankProj m ℓ
  let D : Matrix (Fin m) (Fin m) ℂ := Um * P * Umᴴ - Wm * P * Wmᴴ
  have hsub_eq :
      (@inner ℂ _ _ v (((Um * P * Umᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re -
      (@inner ℂ _ _ v (((Wm * P * Wmᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re =
      (@inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re := by
    rw [← Complex.sub_re, ← inner_sub_right]
    congr 2
    ext ⟨i, b⟩
    simp only [D, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub_eq]
  -- Slice `v` into `v_b : EuclideanSpace ℂ (Fin m)` for each `b : Fin p`.
  let vb : Fin p → EuclideanSpace ℂ (Fin m) := fun b ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (i, b))
  have hsum_vb : ∑ b : Fin p, ‖vb b‖ ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [← h1, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hinner_sum : @inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v) =
      ∑ b : Fin p, @inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, vb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hinner_b : ∀ j : Fin m,
        ∑ c : Fin p, D i j * (if b = c then (1 : ℂ) else 0) * v.ofLp (j, c) =
          D i j * v.ofLp (j, b) := by
      intro j
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    exact Finset.sum_congr rfl fun j _ ↦ hinner_b j
  -- Decompose `D = (Um - Wm) P Umᴴ + Wm P (Um - Wm)ᴴ` and bound each slice by `2 ‖Um - Wm‖_F ‖vb
  -- b‖²`.
  have hD_eq : D = (Um - Wm) * P * Umᴴ + Wm * P * (Um - Wm)ᴴ := by
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]
    abel
  have hP_norm : ∀ z : EuclideanSpace ℂ (Fin m), ‖P.toEuclideanLin z‖ ≤ ‖z‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [P, rankProj, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  have hslice : ∀ b : Fin p,
      ‖@inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b))‖ ≤
        2 * frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by
    intro b
    have hsplit : @inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b)) =
        @inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b)) +
        @inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b)) := by
      rw [hD_eq, map_add, LinearMap.add_apply, inner_add_right]
    rw [hsplit]
    have ht1 : ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b))‖ ≤
        frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (vb b)
        (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b))
      have hvec : ((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b) =
          (Um - Wm).toEuclideanLin (P.toEuclideanLin (Umᴴ.toEuclideanLin (vb b))) := by
        ext i
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have hUm : ‖Umᴴ.toEuclideanLin (vb b)‖ = ‖vb b‖ := by
        have hU' : Umᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_conjTranspose]
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
        have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Umᴴ).mp hU' (vb b)
        exact hnorm
      have hnorm : ‖((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b)‖ ≤
          frobeniusNorm (Um - Wm) * ‖vb b‖ := by
        rw [hvec]
        calc ‖(Um - Wm).toEuclideanLin (P.toEuclideanLin (Umᴴ.toEuclideanLin (vb b)))‖
            ≤ frobeniusNorm (Um - Wm) * ‖P.toEuclideanLin (Umᴴ.toEuclideanLin (vb b))‖ :=
              norm_toEuclideanLin_le_frobeniusNorm _ _
          _ ≤ frobeniusNorm (Um - Wm) * ‖Umᴴ.toEuclideanLin (vb b)‖ :=
              mul_le_mul_of_nonneg_left (hP_norm _) (frobeniusNorm_nonneg _)
          _ = frobeniusNorm (Um - Wm) * ‖vb b‖ := by rw [hUm]
      calc ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b))‖
          ≤ ‖vb b‖ * ‖((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b)‖ := hcs
        _ ≤ ‖vb b‖ * (frobeniusNorm (Um - Wm) * ‖vb b‖) :=
            mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
        _ = frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by ring
    have ht2 : ‖@inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b))‖ ≤
        frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by
      have hadj : @inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b)) =
          @inner ℂ _ _ (P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b)))
            ((Um - Wm)ᴴ.toEuclideanLin (vb b)) := by
        have h1 : (Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b) =
            (Wm * P).toEuclideanLin ((Um - Wm)ᴴ.toEuclideanLin (vb b)) := by
          ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [h1, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_mul]
        have hP_herm : Pᴴ = P := (isMeasurementOp_rankProj m ℓ).posSemidef.isHermitian.eq
        rw [hP_herm]
        congr 1
        ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hadj]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b)))
        ((Um - Wm)ᴴ.toEuclideanLin (vb b))
      have hWm : ‖Wmᴴ.toEuclideanLin (vb b)‖ = ‖vb b‖ := by
        have hW' : Wmᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_conjTranspose]
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp W.2
        have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Wmᴴ).mp hW' (vb b)
        exact hnorm
      have hleft : ‖P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b))‖ ≤ ‖vb b‖ :=
        (hP_norm _).trans_eq hWm
      have hright : ‖(Um - Wm)ᴴ.toEuclideanLin (vb b)‖ ≤ frobeniusNorm (Um - Wm) * ‖vb b‖ := by
        rw [← frobeniusNorm_conjTranspose (Um - Wm)]
        exact norm_toEuclideanLin_le_frobeniusNorm _ _
      calc ‖@inner ℂ _ _ (P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b)))
              ((Um - Wm)ᴴ.toEuclideanLin (vb b))‖
          ≤ ‖P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b))‖ *
              ‖(Um - Wm)ᴴ.toEuclideanLin (vb b)‖ := hcs
        _ ≤ ‖vb b‖ * (frobeniusNorm (Um - Wm) * ‖vb b‖) :=
            mul_le_mul hleft hright (norm_nonneg _) (norm_nonneg _)
        _ = frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by ring
    calc ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b)) +
            @inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b))‖
        ≤ ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b))‖ +
          ‖@inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b))‖ :=
          norm_add_le _ _
      _ ≤ frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 + frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 :=
          add_le_add ht1 ht2
      _ = 2 * frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by ring
  calc |(@inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re|
      ≤ ‖@inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)‖ :=
        Complex.abs_re_le_norm _
    _ = ‖∑ b : Fin p, @inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b))‖ := by rw [hinner_sum]
    _ ≤ ∑ b : Fin p, ‖@inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b))‖ := norm_sum_le _ _
    _ ≤ ∑ b : Fin p, 2 * frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 :=
        Finset.sum_le_sum fun b _ ↦ hslice b
    _ = 2 * frobeniusNorm (Um - Wm) * ∑ b : Fin p, ‖vb b‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = 2 * frobeniusNorm (Um - Wm) := by rw [hsum_vb, mul_one]

private lemma integrable_finset_sum_c {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℂ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun x ↦ ∑ b ∈ s, f b x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_c {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℂ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ x, (∑ b ∈ s, f b x) ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ b ∈ s, Integrable (f b) μ := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int (integrable_finset_sum_c s f hs_int), ih hs_int]

/-- Haar expectation of `U ↦ Re ⟨v | (U P_ℓ Uᴴ ⊗ I_p) | v⟩` equals `ℓ / m`. -/
private lemma haar_expectation_inner_rankProj_kron {m ℓ p : ℕ} (hm : 0 < m) (hℓm : ℓ ≤ m)
    [MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    (η : Measure (Matrix.unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η]
    (v : EuclideanSpace ℂ (Fin m × Fin p)) (hv : ‖v‖ = 1) :
    (∫ U : Matrix.unitaryGroup (Fin m) ℂ,
      (@inner ℂ _ _ v ((((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re ∂η) =
      (ℓ : ℝ) / (m : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let fC : Matrix.unitaryGroup (Fin m) ℂ → ℂ := fun U ↦
    @inner ℂ _ _ v ((((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)
  have hcont_entry : ∀ i j : Fin m, Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ ↦
      ((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) i j) := by
    intro i j
    have h1 : Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ ↦
        (U : Matrix (Fin m) (Fin m) ℂ)) := continuous_subtype_val
    have h2 : Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ ↦
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) := continuous_star.comp h1
    exact ((continuous_apply j).comp ((continuous_apply i).comp ((h1.mul continuous_const).mul h2)))
  have hint_entry : ∀ i j : Fin m, Integrable (fun U : Matrix.unitaryGroup (Fin m) ℂ ↦
      ((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) i j) η := fun i j ↦
    (hcont_entry i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfC_eq : ∀ U : Matrix.unitaryGroup (Fin m) ℂ,
      fC U = ∑ b : Fin p, ∑ i : Fin m, ∑ j : Fin m,
        (star (v.ofLp (i, b)) * v.ofLp (j, b)) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) i j := by
    intro U
    simp only [fC, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp; ring
    · intro c _ hc; simp [Ne.symm hc]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hcont_fC : Continuous fC := by
    have hcont_sum : ∀ {α β : Type} [TopologicalSpace α] (s : Finset β) (g : β → α → ℂ),
        (∀ x ∈ s, Continuous (g x)) → Continuous (fun a ↦ ∑ x ∈ s, g x a) := by
      intro α β _ s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))
    have : fC = fun U : Matrix.unitaryGroup (Fin m) ℂ ↦
        ∑ b : Fin p, ∑ i : Fin m, ∑ j : Fin m,
          (star (v.ofLp (i, b)) * v.ofLp (j, b)) *
            ((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
              (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) i j := funext hfC_eq
    rw [this]
    exact hcont_sum _ _ fun _ _ ↦ hcont_sum _ _ fun _ _ ↦
      hcont_sum _ _ fun _ _ ↦ continuous_const.mul (hcont_entry _ _)
  have hint_fC : Integrable fC η :=
    hcont_fC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_pull : (∫ U, (fC U).re ∂η) = (∫ U, fC U ∂η).re :=
    Complex.reCLM.integral_comp_comm hint_fC
  rw [show (∫ U, (@inner ℂ _ _ v ((((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ
      (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re ∂η) = ∫ U, (fC U).re ∂η from rfl,
    hre_pull]
  have hint_fC_val : ∫ U, fC U ∂η =
      ∑ b : Fin p, ∑ i : Fin m, ∑ j : Fin m,
        (star (v.ofLp (i, b)) * v.ofLp (j, b)) *
          (((ℓ : ℂ) / (m : ℂ)) * (1 : Matrix (Fin m) (Fin m) ℂ) i j) := by
    simp_rw [hfC_eq]
    rw [integral_finset_sum_c _ _ fun _ _ ↦
      integrable_finset_sum_c _ _ fun _ _ ↦ integrable_finset_sum_c _ _ fun _ _ ↦
        (hint_entry _ _).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finset_sum_c _ _ fun _ _ ↦
      integrable_finset_sum_c _ _ fun _ _ ↦ (hint_entry _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_c _ _ fun _ _ ↦ (hint_entry _ _).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      PaperLib.Probability.haar_expectation_conj_apply (rankProj m ℓ) i j η,
      trace_rankProj hℓm, Fintype.card_fin]
  rw [hint_fC_val]
  have hsimp : (∑ b : Fin p, ∑ i : Fin m, ∑ j : Fin m,
      (star (v.ofLp (i, b)) * v.ofLp (j, b)) *
        (((ℓ : ℂ) / (m : ℂ)) * (1 : Matrix (Fin m) (Fin m) ℂ) i j)) =
      (((ℓ : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
    have hnorm_sq : (∑ b : Fin p, ∑ i : Fin m, star (v.ofLp (i, b)) * v.ofLp (i, b)) = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      have hreal : (∑ b : Fin p, ∑ i : Fin m, ‖v.ofLp (i, b)‖ ^ 2) = 1 := by
        rw [← h1, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fintype.sum_prod_type, Finset.sum_comm]
      have hcast : ((∑ b : Fin p, ∑ i : Fin m, ‖v.ofLp (i, b)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [hreal]; norm_num
      rw [← hcast]
      push_cast
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp
    calc ∑ b : Fin p, ∑ i : Fin m, ∑ j : Fin m,
          (star (v.ofLp (i, b)) * v.ofLp (j, b)) *
            (((ℓ : ℂ) / (m : ℂ)) * (1 : Matrix (Fin m) (Fin m) ℂ) i j)
        = ∑ b : Fin p, ∑ i : Fin m,
            (star (v.ofLp (i, b)) * v.ofLp (i, b)) * ((ℓ : ℂ) / (m : ℂ)) := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = (∑ b : Fin p, ∑ i : Fin m, star (v.ofLp (i, b)) * v.ofLp (i, b)) *
            ((ℓ : ℂ) / (m : ℂ)) := by
          simp_rw [← Finset.sum_mul]
      _ = (((ℓ : ℝ) / (m : ℝ) : ℝ) : ℂ) := by rw [hnorm_sq, one_mul]; simp
  rw [hsimp, Complex.ofReal_re]

/-! ### Lemma 3.2: Random Subspace Projection Bound -/

/-- **Lemma 3.2**:
Let `m, d, ℓ, p` be positive integers with `ℓ ≤ m`, `W` a fixed `d`-dimensional subspace of
`ℂ^m ⊗ ℂ^p`, and `P = rankProj m ℓ`. Under the normalized Haar probability measure `η` on
`U(ℂ^m)` (so `U P Uᴴ` is the orthogonal projection onto a uniformly random `ℓ`-dimensional
subspace of `ℂ^m`), for every `α > 2` satisfying
`(α - 2)^2 * ℓ^2 * (m - 2) ≥ 4 * 384 * d * m^2 * ln (8 * m / (α * ℓ))`,
we have
`η {U | ‖(U P Uᴴ) ⊗ I_p‖_W ≥ α * ℓ / m} ≤ exp(-((α - 2)^2 / 768) * ℓ^2 * (m - 2) / m^2)`. -/
theorem lemma_3_2_main {m d ℓ p : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hℓ : 0 < ℓ) (_hp : 0 < p) (hℓm : ℓ ≤ m)
    [MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    (η : Measure (Matrix.unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η]
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin p)))
    (hW : Module.finrank ℂ W = d)
    {α : ℝ} (hα : 2 < α)
    (hcond : (α - 2) ^ 2 * (ℓ : ℝ) ^ 2 * ((m : ℝ) - 2) ≥
      4 * 384 * (d : ℝ) * (m : ℝ) ^ 2 * Real.log (8 * (m : ℝ) / (α * (ℓ : ℝ)))) :
    η {U : Matrix.unitaryGroup (Fin m) ℂ |
        subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) W ≥
          α * (ℓ : ℝ) / (m : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(((α - 2) ^ 2 / 768) * (ℓ : ℝ) ^ 2 * ((m : ℝ) - 2) /
        (m : ℝ) ^ 2))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hα_pos : 0 < α := by linarith
  -- Case 1: If `α * ℓ / m > 1`, the event is empty since every measurement semi-norm is `≤ 1`.
  by_cases hgt1 : 1 < α * (ℓ : ℝ) / (m : ℝ)
  · have hempty : {U : Matrix.unitaryGroup (Fin m) ℂ |
        subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) W ≥
          α * (ℓ : ℝ) / (m : ℝ)} = ∅ := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hM : IsMeasurementOp (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) :=
        (isMeasurementOp_unitary_conj (isMeasurementOp_rankProj m ℓ) U.2).kronecker_one
      exact lt_of_le_of_lt (subspaceSeminorm_le_one hM W) hgt1
    rw [hempty, measure_empty]
    exact zero_le
  -- Case 2: `α * ℓ / m ≤ 1`, so `ε := α * ℓ / (2 * m) ∈ (0, 1/2] ⊆ (0, 1]`.
  push Not at hgt1
  let ε : ℝ := α * (ℓ : ℝ) / (2 * (m : ℝ))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have hhalf : α * (ℓ : ℝ) / (2 * (m : ℝ)) = (α * (ℓ : ℝ) / (m : ℝ)) / 2 := by ring
    simp only [ε]; linarith
  -- Construct an `ε`-net `N` of `Sphere(W)` of size `|N| ≤ (8m / (αℓ))^(2d)` via Proposition 2.1.
  obtain ⟨N₀, hN₀_unit, hN₀_cov, hN₀_card⟩ := prop_2_1_epsilon_net hd hε0 hε1
  have hW_onb : Nonempty (OrthonormalBasis (Fin d) ℂ W) :=
    ⟨stdOrthonormalBasis ℂ W |>.reindex (Fintype.equivFinOfCardEq (by simp [hW]))⟩
  obtain ⟨b⟩ := hW_onb
  let embed : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin m × Fin p) :=
    fun u ↦ (b.repr.symm u : EuclideanSpace ℂ (Fin m × Fin p))
  have hembed_norm : ∀ u : EuclideanSpace ℂ (Fin d), ‖embed u‖ = ‖u‖ := fun u ↦ by
    exact b.repr.symm.norm_map u
  have hembed_sub : ∀ u v : EuclideanSpace ℂ (Fin d), ‖embed u - embed v‖ = ‖u - v‖ := fun u v ↦ by
    have : embed u - embed v = embed (u - v) := by
      simp only [embed, map_sub, Submodule.coe_sub]
    rw [this, hembed_norm]
  let N : Finset (EuclideanSpace ℂ (Fin m × Fin p)) := N₀.image embed
  have hN_card : (N.card : ℝ) ≤ (8 * (m : ℝ) / (α * (ℓ : ℝ))) ^ (2 * d) := by
    have h4ε : 4 / ε = 8 * (m : ℝ) / (α * (ℓ : ℝ)) := by
      simp only [ε]; field_simp [hm_pos.ne', hℓ_pos.ne', hα_pos.ne']; ring
    have hle : (N.card : ℝ) ≤ (N₀.card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [h4ε] at hN₀_card
    exact hle.trans hN₀_card
  -- Union bound inclusion: if `‖M_U ⊗ I‖_W ≥ αℓ/m`, then some `v ∈ N` has `⟨v | M_U ⊗ I | v⟩ ≥
  -- αℓ/(2m)`.
  let f : EuclideanSpace ℂ (Fin m × Fin p) → Matrix.unitaryGroup (Fin m) ℂ → ℝ := fun v U ↦
    (@inner ℂ _ _ v ((((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re
  have hW_ne : W ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hW; omega
  have hsubset :
      {U : Matrix.unitaryGroup (Fin m) ℂ |
        subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) W ≥
          α * (ℓ : ℝ) / (m : ℝ)} ⊆
      ⋃ v ∈ N, {U : Matrix.unitaryGroup (Fin m) ℂ | f v U ≥ α * (ℓ : ℝ) / (2 * (m : ℝ))} := by
    intro U hU
    simp only [Set.mem_ofPred_eq] at hU
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    obtain ⟨w, hwW, hw1, hmax⟩ := exists_eq_subspaceSeminorm _ hW_ne
    let u₀ : EuclideanSpace ℂ (Fin d) := b.repr ⟨w, hwW⟩
    have hu₀1 : ‖u₀‖ = 1 := by
      simp only [u₀, b.repr.norm_map]; simpa using hw1
    obtain ⟨u, huN₀, hdu⟩ := hN₀_cov u₀ hu₀1
    refine ⟨embed u, Finset.mem_image.mpr ⟨u, huN₀, rfl⟩, ?_⟩
    have hv1 : ‖embed u‖ = 1 := by rw [hembed_norm, hN₀_unit u huN₀]
    have hw_eq : embed u₀ = w := by simp [embed, u₀]
    have hdist : ‖w - embed u‖ ≤ ε := by
      rw [← hw_eq, hembed_sub]; exact hdu
    have hM : IsMeasurementOp (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) :=
      (isMeasurementOp_unitary_conj (isMeasurementOp_rankProj m ℓ) U.2).kronecker_one
    have hlip := abs_inner_measurement_sub_le_norm_sub hM hw1 hv1
    rw [norm_inner_measurement_eq_re hM hw1, norm_inner_measurement_eq_re hM hv1] at hlip
    have hmax' : (@inner ℂ _ _ w ((((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin w)).re ≥
        α * (ℓ : ℝ) / (m : ℝ) := by
      rw [← norm_inner_measurement_eq_re hM hw1, hmax]; exact hU
    have hε_eq : α * (ℓ : ℝ) / (m : ℝ) - ε = α * (ℓ : ℝ) / (2 * (m : ℝ)) := by
      simp only [ε]; ring
    change (@inner ℂ _ _ (embed u) _).re ≥ α * (ℓ : ℝ) / (2 * (m : ℝ))
    linarith [(abs_le.mp hlip).2]
  -- Bound each `v ∈ N` via `thm_2_2_concentration` with `κ = 2` and `t = (α - 2) * ℓ / (2 * m)`.
  have hsingle : ∀ v ∈ N,
      η {U : Matrix.unitaryGroup (Fin m) ℂ | f v U ≥ α * (ℓ : ℝ) / (2 * (m : ℝ))} ≤
        ENNReal.ofReal (Real.exp (-(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) /
          (384 * (m : ℝ) ^ 2))) := by
    intro v hvN
    obtain ⟨u, huN₀, rfl⟩ := Finset.mem_image.mp hvN
    have hv1 : ‖embed u‖ = 1 := by rw [hembed_norm, hN₀_unit u huN₀]
    have hexp_val : ∫ V, f (embed u) V ∂η = (ℓ : ℝ) / (m : ℝ) :=
      haar_expectation_inner_rankProj_kron hm hℓm η (embed u) hv1
    let t : ℝ := (α - 2) * (ℓ : ℝ) / (2 * (m : ℝ))
    have ht : 0 < t := by
      have : 0 < α - 2 := by linarith
      positivity
    have hev : {U : Matrix.unitaryGroup (Fin m) ℂ | f (embed u) U ≥ α * (ℓ : ℝ) / (2 * (m : ℝ))} =
        {U : Matrix.unitaryGroup (Fin m) ℂ | f (embed u) U - ∫ V, f (embed u) V ∂η ≥ t} := by
      ext U
      simp only [Set.mem_ofPred_eq, hexp_val, t]
      have hsub : α * (ℓ : ℝ) / (2 * (m : ℝ)) - (ℓ : ℝ) / (m : ℝ) =
          (α - 2) * (ℓ : ℝ) / (2 * (m : ℝ)) := by ring
      constructor <;> intro h <;> linarith
    rw [hev]
    have hconc := thm_2_2_concentration (f (embed u)) (κ := 2) (t := t)
      (by norm_num) ht η (lipschitz_inner_unitary_conj_kron (embed u) hv1)
    have hexp_eq : -(((m : ℝ) - 2) * t ^ 2) / (24 * (2 : ℝ) ^ 2) =
        -(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) / (384 * (m : ℝ) ^ 2) := by
      simp only [t]; field_simp [hm_pos.ne']; ring
    rw [hexp_eq] at hconc
    exact hconc
  -- Combine the union bound with `hcond`.
  have hunion : η {U : Matrix.unitaryGroup (Fin m) ℂ |
        subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) W ≥
          α * (ℓ : ℝ) / (m : ℝ)} ≤
      (N.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) /
        (384 * (m : ℝ) ^ 2))) := by
    calc η {U : Matrix.unitaryGroup (Fin m) ℂ |
            subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m ℓ *
              (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) W ≥
              α * (ℓ : ℝ) / (m : ℝ)}
        ≤ η (⋃ v ∈ N, {U | f v U ≥ α * (ℓ : ℝ) / (2 * (m : ℝ))}) := measure_mono hsubset
      _ ≤ ∑ v ∈ N, η {U | f v U ≥ α * (ℓ : ℝ) / (2 * (m : ℝ))} := measure_biUnion_finset_le N _
      _ ≤ ∑ _v ∈ N, ENNReal.ofReal (Real.exp (-(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) /
            (384 * (m : ℝ) ^ 2))) := Finset.sum_le_sum hsingle
      _ = (N.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp
            (-(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) / (384 * (m : ℝ) ^ 2))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  refine hunion.trans ?_
  rw [show (N.card : ℝ≥0∞) = ENNReal.ofReal (N.card : ℝ) from (ENNReal.ofReal_natCast _).symm,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbase_pos : 0 < 8 * (m : ℝ) / (α * (ℓ : ℝ)) := by positivity
  have hpow_eq : (8 * (m : ℝ) / (α * (ℓ : ℝ))) ^ (2 * d) =
      Real.exp ((2 * (d : ℝ)) * Real.log (8 * (m : ℝ) / (α * (ℓ : ℝ)))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
    push_cast; rfl
  calc (N.card : ℝ) * Real.exp (-(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) /
          (384 * (m : ℝ) ^ 2))
      ≤ (8 * (m : ℝ) / (α * (ℓ : ℝ))) ^ (2 * d) *
          Real.exp (-(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) / (384 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hN_card (Real.exp_nonneg _)
    _ = Real.exp ((2 * (d : ℝ)) * Real.log (8 * (m : ℝ) / (α * (ℓ : ℝ))) +
          -(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) / (384 * (m : ℝ) ^ 2)) := by
        rw [hpow_eq, ← Real.exp_add]
    _ ≤ Real.exp (-(((α - 2) ^ 2 / 768) * (ℓ : ℝ) ^ 2 * ((m : ℝ) - 2) / (m : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hdiv : 2 * (d : ℝ) * Real.log (8 * (m : ℝ) / (α * (ℓ : ℝ))) ≤
            ((α - 2) ^ 2 * (ℓ : ℝ) ^ 2 * ((m : ℝ) - 2)) / (768 * (m : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 768 * (m : ℝ) ^ 2)]
          linarith
        have hcalc : ((α - 2) ^ 2 * (ℓ : ℝ) ^ 2 * ((m : ℝ) - 2)) / (768 * (m : ℝ) ^ 2) +
            -(((m : ℝ) - 2) * (α - 2) ^ 2 * (ℓ : ℝ) ^ 2) / (384 * (m : ℝ) ^ 2) =
            -(((α - 2) ^ 2 / 768) * (ℓ : ℝ) ^ 2 * ((m : ℝ) - 2) / (m : ℝ) ^ 2) := by
          field_simp [hm_pos.ne']; ring
        linarith

end Papers.arxiv_1905_02110
