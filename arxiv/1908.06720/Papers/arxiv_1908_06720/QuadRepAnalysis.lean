module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Papers.arxiv_1908_06720.JordanAlgebra

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Quadratic Representation Analysis for Single-Block Lorentz Cones

Single-block properties of the quadratic representation `Q_x`, the scaling operator
`T_x = Q_{x^{1/2}}`, and the inverse arrowhead matrix `Arw(x)⁻¹` for `x ∈ int ℒ^{k+1}`
(Section 2.2 Proposition 3 `main.tex:288-296`, Lemma 1 ingredients `main.tex:439-480`,
and Section 4.3 scaling invariance).

## Main definitions

* `arwInvMatrix`: explicit closed-form inverse of `Arw(x)` for `x ∈ int ℒ^{k+1}`.

## Main results

* `lorentzForm_quadRep`: `q(Q_x y) = q(x)² q(y)`.
* `quadRep_jordanPow_eq_cfc`: `Q_{x^p} = cfc (· ^ p) Q_x` for all `p : ℝ`.
* `quadRep_inv_eq`, `sqrtQuadRep_inv_eq`: `Q_x⁻¹ = Q_{x⁻¹}` and `T_x⁻¹ = T_{x⁻¹}`.
* `matOpNorm_quadRep`, `matOpNorm_sqrtQuadRep`: `‖Q_x‖₂ = ‖x‖₂²` and `‖T_x‖₂ = ‖x‖₂`.
* `quadRep_maps_lorentzCone`, `quadRep_maps_interior`: cone automorphism property of `Q_x`.
* `eigs_sqrtQuadRep_symm`, `eigs_sqrtQuadRep_scale_invariant`: spectral symmetry `T_x s ~ T_s x`
  and scaling invariance `T_{T_w u} (T_w⁻¹ v) ~ T_u v`.
* `arwMatrix_inv_eq`: `Arw(x)⁻¹ = arwInvMatrix x` and its eigenbasis action.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace

/-- Norm-squared formula along an orthogonal Jordan-frame decomposition. -/
theorem norm_sq_frame_decomp {k : ℕ} (hk : 0 < k) (x : LorentzSpace k)
    (c₁ c₂ : ℝ) (v : EuclideanSpace ℝ (Fin k)) (huv : ⟪unitDir x, v⟫ = 0) :
    ‖c₁ • jordanFrame1 x + c₂ • jordanFrame2 x + ofHeadTail 0 v‖ ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) / 2 + ‖v‖ ^ 2 := by
  have hu : ‖unitDir x‖ = 1 := norm_unitDir hk x
  rw [norm_sq_eq_head_sq_add_tail_sq]
  have hh : head (c₁ • jordanFrame1 x + c₂ • jordanFrame2 x + ofHeadTail 0 v) =
      (c₁ + c₂) / 2 := by
    simp; ring
  have ht : tail (c₁ • jordanFrame1 x + c₂ • jordanFrame2 x + ofHeadTail 0 v) =
      ((c₁ - c₂) / 2) • unitDir x + v := by
    simp only [tail_add, tail_smul, tail_jordanFrame1, tail_jordanFrame2, tail_ofHeadTail,
      smul_smul, ← add_smul]
    congr 2; ring
  have hvu : ⟪v, unitDir x⟫ = 0 := by rw [real_inner_comm, huv]
  have ht_sq : ‖((c₁ - c₂) / 2) • unitDir x + v‖ ^ 2 = ((c₁ - c₂) / 2) ^ 2 + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      huv, hvu, real_inner_self_eq_norm_sq, hu, real_inner_self_eq_norm_sq]
    ring
  rw [hh, ht, ht_sq]
  ring

/-- `Q_x` preserves the Lorentz quadratic form up to `q(x)²`: `q(Q_x y) = q(x)² q(y)`. -/
theorem lorentzForm_quadRep {k : ℕ} (x y : LorentzSpace k) :
    lorentzForm (Matrix.toEuclideanLin (quadRep x) y) = lorentzForm x ^ 2 * lorentzForm y := by
  by_cases hk : 0 < k
  · rcases decomp_along_frame hk x y with ⟨hy, huv, hxv, _⟩
    set u := unitDir x
    set a := head y + ⟪tail y, u⟫
    set b := head y - ⟪tail y, u⟫
    set v := tail y - ⟪tail y, u⟫ • u
    have hu : ‖u‖ = 1 := norm_unitDir hk x
    have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hQ : Matrix.toEuclideanLin (quadRep x) y =
        (jordanEig1 x ^ 2 * a) • jordanFrame1 x +
        (jordanEig2 x ^ 2 * b) • jordanFrame2 x +
        ofHeadTail 0 (lorentzForm x • v) := by
      conv_lhs => rw [hy]
      rw [map_add, map_add, map_smul, map_smul, quadRep_apply_frame1 hk, quadRep_apply_frame2 hk,
        quadRep_apply_orth x hxv, smul_smul, smul_smul, ofHeadTail_smul, mul_zero]
      ring_nf
    have hqy : lorentzForm y = a * b - ‖v‖ ^ 2 := by
      have htv : ‖v‖ ^ 2 = ‖tail y‖ ^ 2 - ⟪tail y, u⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hu2, real_inner_comm u (tail y)]
        rw [real_inner_self_eq_norm_sq]
        ring
      rw [lorentzForm_eq_head_sq_sub_tail_sq, htv]
      simp only [a, b]; ring
    have hqQ : lorentzForm (Matrix.toEuclideanLin (quadRep x) y) =
        (jordanEig1 x ^ 2 * a) * (jordanEig2 x ^ 2 * b) - ‖lorentzForm x • v‖ ^ 2 := by
      have hqv : ⟪u, lorentzForm x • v⟫ = 0 := by rw [real_inner_smul_right, huv, mul_zero]
      have hnorm := norm_sq_frame_decomp hk x (jordanEig1 x ^ 2 * a) (jordanEig2 x ^ 2 * b)
        (lorentzForm x • v) hqv
      have hh : head (Matrix.toEuclideanLin (quadRep x) y) =
          (jordanEig1 x ^ 2 * a + jordanEig2 x ^ 2 * b) / 2 := by
        rw [hQ]; simp; ring
      rw [← hQ, norm_sq_eq_head_sq_add_tail_sq, hh] at hnorm
      rw [lorentzForm_eq_head_sq_sub_tail_sq, hh]
      linarith
    rw [hqQ, hqy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, lorentzForm_eq_mul_eigs]
    ring
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have htx : tail x = 0 := Subsingleton.elim _ _
    have hty : tail y = 0 := Subsingleton.elim _ _
    have htQ : tail (Matrix.toEuclideanLin (quadRep x) y) = 0 := Subsingleton.elim _ _
    rcases quadRep_apply_head_tail x y with ⟨hh, _⟩
    simp only [lorentzForm_eq_head_sq_sub_tail_sq, htQ, htx, hty, norm_zero, hh,
      inner_zero_left, mul_zero, add_zero, norm_sq_eq_head_sq_add_tail_sq]
    ring

/-- Action of `Q_{x^p}` on the Jordan frame of `x` when `x ∈ int ℒ^{k+1}`. -/
theorem quadRep_jordanPow_apply_basis {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (p : ℝ) :
    Matrix.toEuclideanLin (quadRep (jordanPow x p)) (jordanFrame1 x) =
      ((jordanEig1 x ^ 2) ^ p) • jordanFrame1 x ∧
    Matrix.toEuclideanLin (quadRep (jordanPow x p)) (jordanFrame2 x) =
      ((jordanEig2 x ^ 2) ^ p) • jordanFrame2 x ∧
    ∀ v : EuclideanSpace ℝ (Fin k), ⟪unitDir x, v⟫ = 0 →
      Matrix.toEuclideanLin (quadRep (jordanPow x p)) (ofHeadTail 0 v) =
        ((lorentzForm x) ^ p) • ofHeadTail 0 v := by
  have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have hu : ‖unitDir x‖ = 1 := norm_unitDir hk x
  have hu2 : ⟪unitDir x, unitDir x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h1p : (jordanEig1 x ^ 2) ^ p = (jordanEig1 x ^ p) ^ 2 := by
    rw [← Real.rpow_natCast (jordanEig1 x) 2, ← Real.rpow_mul (le_of_lt h1),
      ← Real.rpow_natCast (jordanEig1 x ^ p) 2, ← Real.rpow_mul (le_of_lt h1), mul_comm]
  have h2p : (jordanEig2 x ^ 2) ^ p = (jordanEig2 x ^ p) ^ 2 := by
    rw [← Real.rpow_natCast (jordanEig2 x) 2, ← Real.rpow_mul (le_of_lt h2),
      ← Real.rpow_natCast (jordanEig2 x ^ p) 2, ← Real.rpow_mul (le_of_lt h2), mul_comm]
  have hq : lorentzForm (jordanPow x p) = lorentzForm x ^ p := by
    rw [lorentzForm_eq_head_sq_sub_tail_sq, head_jordanPow, tail_jordanPow, norm_smul,
      Real.norm_eq_abs, hu, mul_one, sq_abs, lorentzForm_eq_mul_eigs,
      Real.mul_rpow (le_of_lt h1) (le_of_lt h2)]
    ring
  have hnx : ‖jordanPow x p‖ ^ 2 = ((jordanEig1 x ^ p) ^ 2 + (jordanEig2 x ^ p) ^ 2) / 2 := by
    rw [norm_sq_eq_head_sq_add_tail_sq, head_jordanPow, tail_jordanPow, norm_smul,
      Real.norm_eq_abs, hu, mul_one, sq_abs]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rcases quadRep_apply_head_tail (jordanPow x p) (jordanFrame1 x) with ⟨hh, ht⟩
    apply lorentzSpace_ext_head_tail
    · rw [hh, hnx, head_jordanPow, tail_jordanPow, head_smul, head_jordanFrame1,
        tail_jordanFrame1, real_inner_smul_left, real_inner_smul_right, hu2, h1p]
      ring
    · rw [ht, head_jordanPow, tail_jordanPow, hq, lorentzForm_eq_mul_eigs,
        Real.mul_rpow (le_of_lt h1) (le_of_lt h2), tail_smul, head_jordanFrame1,
        tail_jordanFrame1, real_inner_smul_left, real_inner_smul_right, hu2, h1p]
      simp only [smul_smul, ← add_smul]
      congr 1; ring
  · rcases quadRep_apply_head_tail (jordanPow x p) (jordanFrame2 x) with ⟨hh, ht⟩
    apply lorentzSpace_ext_head_tail
    · rw [hh, hnx, head_jordanPow, tail_jordanPow, head_smul, head_jordanFrame2,
        tail_jordanFrame2, real_inner_smul_left, real_inner_smul_right, hu2, h2p]
      ring
    · rw [ht, head_jordanPow, tail_jordanPow, hq, lorentzForm_eq_mul_eigs,
        Real.mul_rpow (le_of_lt h1) (le_of_lt h2), tail_smul, head_jordanFrame2,
        tail_jordanFrame2, real_inner_smul_left, real_inner_smul_right, hu2, h2p]
      simp only [smul_smul, ← add_smul]
      congr 1; ring
  · intro v hv
    have htpv : ⟪tail (jordanPow x p), v⟫ = 0 := by
      rw [tail_jordanPow, real_inner_smul_left, hv, mul_zero]
    rw [quadRep_apply_orth (jordanPow x p) htpv, hq]

/-- Proposition 3(2) single-block (`main.tex:292`): `Q_{x^p} = Q_x^p` via the Hermitian
continuous functional calculus `cfc (· ^ p) (Q_x)`. -/
theorem quadRep_jordanPow_eq_cfc {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (p : ℝ) :
    quadRep (jordanPow x p) = cfc (fun t : ℝ ↦ t ^ p) (quadRep x) := by
  have hH : (quadRep x).IsHermitian := quadRep_isHermitian x
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  by_cases hk : 0 < k
  · rcases decomp_along_frame hk x y with ⟨hy, huv, hxv, _⟩
    rcases quadRep_jordanPow_apply_basis hk hx p with ⟨hB1, hB2, hBv⟩
    have hC1 : Matrix.toEuclideanLin (cfc (fun t : ℝ ↦ t ^ p) (quadRep x)) (jordanFrame1 x) =
        ((jordanEig1 x ^ 2) ^ p) • jordanFrame1 x :=
      hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (quadRep_apply_frame1 hk x)
    have hC2 : Matrix.toEuclideanLin (cfc (fun t : ℝ ↦ t ^ p) (quadRep x)) (jordanFrame2 x) =
        ((jordanEig2 x ^ 2) ^ p) • jordanFrame2 x :=
      hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (quadRep_apply_frame2 hk x)
    have hCv : Matrix.toEuclideanLin (cfc (fun t : ℝ ↦ t ^ p) (quadRep x))
        (ofHeadTail 0 (tail y - ⟪tail y, unitDir x⟫ • unitDir x)) =
        (lorentzForm x ^ p) • ofHeadTail 0 (tail y - ⟪tail y, unitDir x⟫ • unitDir x) :=
      hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (quadRep_apply_orth x hxv)
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp only [map_add, map_smul, hB1, hB2, hBv _ huv, hC1, hC2, hCv]
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have ⟨h1, _⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
    have ht : tail x = 0 := Subsingleton.elim _ _
    have hx0 : 0 < head x := by
      simpa [jordanEig1_eq_head_add_norm_tail, ht] using h1
    have hQ : Matrix.toEuclideanLin (quadRep x) y = (head x ^ 2) • y := by
      apply lorentzSpace_ext_head_tail
      · rcases quadRep_apply_head_tail x y with ⟨hh, _⟩
        rw [hh, norm_sq_eq_head_sq_add_tail_sq, ht, norm_zero, inner_zero_left, head_smul]
        ring
      · exact Subsingleton.elim _ _
    have hC : Matrix.toEuclideanLin (cfc (fun t : ℝ ↦ t ^ p) (quadRep x)) y =
        ((head x ^ 2) ^ p) • y :=
      hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hQ
    have hQp : Matrix.toEuclideanLin (quadRep (jordanPow x p)) y =
        ((head x ^ 2) ^ p) • y := by
      apply lorentzSpace_ext_head_tail
      · rcases quadRep_apply_head_tail (jordanPow x p) y with ⟨hh, _⟩
        have htp : tail (jordanPow x p) = 0 := Subsingleton.elim _ _
        rw [hh, norm_sq_eq_head_sq_add_tail_sq, htp, norm_zero, inner_zero_left,
          head_jordanPow, jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail, ht,
          norm_zero, add_zero, sub_zero, head_smul]
        have hhalf : (head x ^ p + head x ^ p) / 2 = head x ^ p := by ring
        rw [hhalf]
        have hp2 : (head x ^ p) ^ 2 = (head x ^ 2) ^ p := by
          rw [← Real.rpow_natCast (head x) 2, ← Real.rpow_mul (le_of_lt hx0),
            ← Real.rpow_natCast (head x ^ p) 2, ← Real.rpow_mul (le_of_lt hx0), mul_comm]
        rw [hp2]
        ring
      · exact Subsingleton.elim _ _
    exact hQp.trans hC.symm

theorem quadRep_mul_quadRep_inv {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : quadRep x * quadRep (jordanInv x) = 1 := by
  have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have hq : lorentzForm x ≠ 0 := ne_of_gt (lorentzForm_pos_of_mem_interior hx)
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  rw [toEuclideanLin_mul, jordanInv_eq_jordanPow_neg_one, toEuclideanLin_one]
  by_cases hk : 0 < k
  · rcases decomp_along_frame hk x y with ⟨hy, huv, hxv, _⟩
    rcases quadRep_jordanPow_apply_basis hk hx (-1) with ⟨hB1, hB2, hBv⟩
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, hB1, hB2, hBv _ huv, Real.rpow_neg_one,
      quadRep_apply_frame1 hk, quadRep_apply_frame2 hk, quadRep_apply_orth x hxv, smul_smul]
    rw [mul_assoc _ (jordanEig1 x ^ 2)⁻¹, mul_assoc _ (jordanEig2 x ^ 2)⁻¹,
      inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt h1)),
      inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt h2)),
      inv_mul_cancel₀ hq, mul_one, mul_one, one_smul]
    exact hy.symm
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have ht : tail x = 0 := Subsingleton.elim _ _
    have hx0 : head x ≠ 0 := by
      simpa [jordanEig1_eq_head_add_norm_tail, ht] using ne_of_gt h1
    apply lorentzSpace_ext_head_tail
    · rcases quadRep_apply_head_tail (jordanPow x (-1)) y with ⟨hh1, _⟩
      rcases quadRep_apply_head_tail x (Matrix.toEuclideanLin (quadRep (jordanPow x (-1))) y)
        with ⟨hh2, _⟩
      have ht1 : tail (jordanPow x (-1)) = 0 := Subsingleton.elim _ _
      have ht2 : tail (Matrix.toEuclideanLin (quadRep (jordanPow x (-1))) y) = 0 :=
        Subsingleton.elim _ _
      rw [hh2, hh1, norm_sq_eq_head_sq_add_tail_sq x,
        norm_sq_eq_head_sq_add_tail_sq (jordanPow x (-1)), ht, ht1, ht2, norm_zero,
        inner_zero_left, inner_zero_left, head_jordanPow, jordanEig1_eq_head_add_norm_tail,
        jordanEig2_eq_head_sub_norm_tail, ht, norm_zero, add_zero, sub_zero, Real.rpow_neg_one]
      field_simp [hx0]
      ring
    · exact Subsingleton.elim _ _

theorem quadRep_inv_mul_quadRep {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : quadRep (jordanInv x) * quadRep x = 1 := by
  have h := congrArg Matrix.transpose (quadRep_mul_quadRep_inv hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (quadRep_isSymm x).eq,
    (quadRep_isSymm (jordanInv x)).eq] at h

theorem quadRep_inv_eq {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : (quadRep x)⁻¹ = quadRep (jordanInv x) :=
  Matrix.inv_eq_right_inv (quadRep_mul_quadRep_inv hx)

theorem sqrtQuadRep_mul_inv {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    sqrtQuadRep x * sqrtQuadRep (jordanInv x) = 1 := by
  have hsqinv : jordanSqrt (jordanInv x) = jordanInv (jordanSqrt x) := by
    have h1 := jordanEig1_jordanSqrt (mem_lorentzCone_of_mem_interior hx)
    have h2 := jordanEig2_jordanSqrt (mem_lorentzCone_of_mem_interior hx)
    have ⟨he1, he2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
    have hq : 0 < lorentzForm x := lorentzForm_pos_of_mem_interior hx
    apply lorentzSpace_ext_head_tail
    · rw [jordanSqrt_eq_jordanPow_half (jordanInv x),
        jordanInv_eq_jordanPow_neg_one (jordanSqrt x),
        head_jordanPow, head_jordanPow, jordanEig1_jordanInv hx, jordanEig2_jordanInv hx, h1, h2,
        Real.inv_rpow (le_of_lt he1), Real.inv_rpow (le_of_lt he2),
        Real.rpow_neg_one, Real.rpow_neg_one, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      ring
    · rw [jordanSqrt_eq_jordanPow_half (jordanInv x),
        jordanInv_eq_jordanPow_neg_one (jordanSqrt x),
        tail_jordanPow, tail_jordanPow, jordanEig1_jordanInv hx, jordanEig2_jordanInv hx, h1, h2,
        Real.inv_rpow (le_of_lt he1), Real.inv_rpow (le_of_lt he2),
        Real.rpow_neg_one, Real.rpow_neg_one, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      by_cases htx : tail x = 0
      · have h12 : jordanEig1 x = jordanEig2 x := by
          simp [jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail, htx]
        simp [h12]
      · have hti : unitDir (jordanInv x) = -unitDir x := by
          rw [jordanInv_eq_closed_form (ne_of_gt hq)]
          have hnt : tail ((lorentzForm x)⁻¹ • ofHeadTail (head x) (-tail x)) ≠ 0 := by
            simp [tail_smul, ne_of_gt (inv_pos.mpr hq), htx]
          rw [unitDir_of_tail_ne_zero hnt, unitDir_of_tail_ne_zero htx]
          simp only [tail_smul, tail_ofHeadTail, norm_smul, norm_neg, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hq), smul_neg]
          rw [smul_smul, mul_inv, inv_inv]
          congr 2
          field_simp [ne_of_gt hq]
        have hts : unitDir (jordanSqrt x) = unitDir x := by
          have hsqne : 0 < Real.sqrt (jordanEig1 x) - Real.sqrt (jordanEig2 x) := by
            have hlt : jordanEig2 x < jordanEig1 x := by
              rw [jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail]
              linarith [norm_pos_iff.mpr htx]
            linarith [Real.sqrt_lt_sqrt (le_of_lt he2) hlt]
          have hts_eq : tail (jordanSqrt x) =
              ((Real.sqrt (jordanEig1 x) - Real.sqrt (jordanEig2 x)) / 2) • unitDir x := by
            rw [jordanSqrt_eq_jordanPow_half, tail_jordanPow,
              ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          have hk : 0 < k := by
            by_contra hk0
            have : k = 0 := Nat.eq_zero_of_not_pos hk0
            subst this; exact htx (Subsingleton.elim _ _)
          have hts_ne : tail (jordanSqrt x) ≠ 0 := by
            rw [hts_eq]
            exact smul_ne_zero (by linarith) (fun h ↦ by
              have := norm_unitDir hk x; rw [h, norm_zero] at this; norm_num at this)
          rw [unitDir_of_tail_ne_zero hts_ne, hts_eq, norm_smul, norm_unitDir hk, mul_one,
            Real.norm_eq_abs,
            abs_of_pos (by linarith :
              0 < (Real.sqrt (jordanEig1 x) - Real.sqrt (jordanEig2 x)) / 2),
            smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        rw [hti, hts, smul_neg, ← neg_smul]
        congr 1; ring
  rw [sqrtQuadRep_eq_quadRep_sqrt, sqrtQuadRep_eq_quadRep_sqrt, hsqinv]
  exact quadRep_mul_quadRep_inv (jordanSqrt_mem_interior hx)

theorem sqrtQuadRep_inv_mul {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    sqrtQuadRep (jordanInv x) * sqrtQuadRep x = 1 := by
  have h := congrArg Matrix.transpose (sqrtQuadRep_mul_inv hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (sqrtQuadRep_isSymm x).eq,
    (sqrtQuadRep_isSymm (jordanInv x)).eq] at h

theorem sqrtQuadRep_inv_eq {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : (sqrtQuadRep x)⁻¹ = sqrtQuadRep (jordanInv x) :=
  Matrix.inv_eq_right_inv (sqrtQuadRep_mul_inv hx)

theorem sqrtQuadRep_apply_self_inv {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) x = jordanUnit k := by
  have h := toEuclideanLin_mul (sqrtQuadRep (jordanInv x)) (sqrtQuadRep x) (jordanUnit k)
  rw [sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior hx), sqrtQuadRep_inv_mul hx,
    toEuclideanLin_one] at h
  exact h.symm

theorem sqrtQuadRep_apply_inv_self {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (sqrtQuadRep x) (jordanInv x) = jordanUnit k := by
  have h := toEuclideanLin_mul (sqrtQuadRep x) (sqrtQuadRep (jordanInv x)) (jordanUnit k)
  rw [sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior (jordanInv_mem_interior hx)),
    sqrtQuadRep_mul_inv hx, toEuclideanLin_one] at h
  exact h.symm

/-- Two-sided spectral norm bounds for `Q_x` on `x ∈ int ℒ^{k+1}`:
`λ₂(x)² ‖y‖ ≤ ‖Q_x y‖ ≤ λ₁(x)² ‖y‖`. -/
theorem norm_quadRep_bounds {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k)
    (y : LorentzSpace k) :
    jordanEig2 x ^ 2 * ‖y‖ ≤ ‖Matrix.toEuclideanLin (quadRep x) y‖ ∧
    ‖Matrix.toEuclideanLin (quadRep x) y‖ ≤ jordanEig1 x ^ 2 * ‖y‖ := by
  have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have hle : jordanEig2 x ≤ jordanEig1 x := jordanEig2_le_jordanEig1 x
  have h12_ge : jordanEig2 x ^ 2 ≤ lorentzForm x := by
    rw [lorentzForm_eq_mul_eigs]; nlinarith
  have h12_le : lorentzForm x ≤ jordanEig1 x ^ 2 := by
    rw [lorentzForm_eq_mul_eigs]; nlinarith
  by_cases hk : 0 < k
  · rcases decomp_along_frame hk x y with ⟨hy, huv, hxv, hynorm⟩
    set u := unitDir x
    set a := head y + ⟪tail y, u⟫
    set b := head y - ⟪tail y, u⟫
    set v := tail y - ⟪tail y, u⟫ • u
    have hQ : Matrix.toEuclideanLin (quadRep x) y =
        (jordanEig1 x ^ 2 * a) • jordanFrame1 x +
        (jordanEig2 x ^ 2 * b) • jordanFrame2 x +
        ofHeadTail 0 (lorentzForm x • v) := by
      conv_lhs => rw [hy]
      rw [map_add, map_add, map_smul, map_smul, quadRep_apply_frame1 hk, quadRep_apply_frame2 hk,
        quadRep_apply_orth x hxv, smul_smul, smul_smul, ofHeadTail_smul, mul_zero]
      ring_nf
    have hqv : ⟪u, lorentzForm x • v⟫ = 0 := by rw [real_inner_smul_right, huv, mul_zero]
    have hQnorm : ‖Matrix.toEuclideanLin (quadRep x) y‖ ^ 2 =
        ((jordanEig1 x ^ 2 * a) ^ 2 + (jordanEig2 x ^ 2 * b) ^ 2) / 2 +
          lorentzForm x ^ 2 * ‖v‖ ^ 2 := by
      rw [hQ, norm_sq_frame_decomp hk x _ _ _ hqv, norm_smul, Real.norm_eq_abs]
      simp only [mul_pow, sq_abs]
    have hsq1 : (jordanEig2 x ^ 2 * ‖y‖) ^ 2 ≤ ‖Matrix.toEuclideanLin (quadRep x) y‖ ^ 2 := by
      rw [mul_pow, hynorm, hQnorm]
      have h14 : (jordanEig2 x ^ 2) ^ 2 ≤ (jordanEig1 x ^ 2) ^ 2 := by nlinarith
      have hq4 : (jordanEig2 x ^ 2) ^ 2 ≤ lorentzForm x ^ 2 := by nlinarith
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg ‖v‖]
    have hsq2 : ‖Matrix.toEuclideanLin (quadRep x) y‖ ^ 2 ≤ (jordanEig1 x ^ 2 * ‖y‖) ^ 2 := by
      rw [mul_pow, hynorm, hQnorm]
      have h14 : (jordanEig2 x ^ 2) ^ 2 ≤ (jordanEig1 x ^ 2) ^ 2 := by nlinarith
      have hq4 : lorentzForm x ^ 2 ≤ (jordanEig1 x ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg ‖v‖]
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg (jordanEig2 x)) (norm_nonneg y),
        norm_nonneg (Matrix.toEuclideanLin (quadRep x) y)],
      by nlinarith [mul_nonneg (sq_nonneg (jordanEig1 x)) (norm_nonneg y),
        norm_nonneg (Matrix.toEuclideanLin (quadRep x) y)]⟩
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have htx : tail x = 0 := Subsingleton.elim _ _
    have hQ : Matrix.toEuclideanLin (quadRep x) y = (head x ^ 2) • y := by
      apply lorentzSpace_ext_head_tail
      · rcases quadRep_apply_head_tail x y with ⟨hh, _⟩
        rw [hh, norm_sq_eq_head_sq_add_tail_sq, htx, norm_zero, inner_zero_left]
        simp
      · exact Subsingleton.elim _ _
    rw [hQ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail, htx, norm_zero]
    simp

/-- Proposition 3(3) single-block (`main.tex:293`): `‖Q_x‖₂ = ‖x‖₂²` and `‖T_x‖₂ = ‖x‖₂`. -/
theorem matOpNorm_quadRep {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k) :
    matOpNorm (quadRep x) = specNorm x ^ 2 := by
  rw [specNorm_eq_jordanEig1_of_mem (mem_lorentzCone_of_mem_interior hx)]
  apply le_antisymm
  · exact matOpNorm_le_of_forall (sq_nonneg _) (fun y ↦ (norm_quadRep_bounds hx y).2)
  · by_cases hk : 0 < k
    · have hne : ‖jordanFrame1 x‖ ≠ 0 := by
        intro h0
        have := norm_eq_zero.mp h0
        have hhead : head (jordanFrame1 x) = 0 := by rw [this]; simp
        simp at hhead
      have hle := norm_toEuclideanLin_le (quadRep x) (jordanFrame1 x)
      rw [quadRep_apply_frame1 hk, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hle
      exact le_of_mul_le_mul_right hle (lt_of_le_of_ne (norm_nonneg _) hne.symm)
    · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
      subst hk0
      have htx : tail x = 0 := Subsingleton.elim _ _
      have he : ‖jordanUnit 0‖ = 1 := by
        have hsq : ‖jordanUnit 0‖ ^ 2 = 1 := by
          rw [norm_sq_eq_head_sq_add_tail_sq]; simp
        nlinarith [norm_nonneg (jordanUnit 0)]
      have hle := norm_toEuclideanLin_le (quadRep x) (jordanUnit 0)
      rw [quadRep_apply_unit, he, mul_one] at hle
      have hmul : ‖jordanMul x x‖ = jordanEig1 x ^ 2 := by
        have hsq : ‖jordanMul x x‖ ^ 2 = (head x ^ 2) ^ 2 := by
          rw [norm_sq_eq_head_sq_add_tail_sq, head_jordanMul, inner_eq_head_add_tail,
            tail_jordanMul, htx]
          simp [sq]
        rw [jordanEig1_eq_head_add_norm_tail, htx, norm_zero, add_zero]
        nlinarith [norm_nonneg (jordanMul x x), sq_nonneg (head x)]
      rwa [hmul] at hle

theorem matOpNorm_sqrtQuadRep {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k) :
    matOpNorm (sqrtQuadRep x) = specNorm x := by
  have ⟨h1, _⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  rw [sqrtQuadRep_eq_quadRep_sqrt, matOpNorm_quadRep (jordanSqrt_mem_interior hx),
    specNorm_eq_jordanEig1_of_mem (mem_lorentzCone_of_mem_interior (jordanSqrt_mem_interior hx)),
    jordanEig1_jordanSqrt (mem_lorentzCone_of_mem_interior hx), Real.sq_sqrt (le_of_lt h1),
    specNorm_eq_jordanEig1_of_mem (mem_lorentzCone_of_mem_interior hx)]

theorem norm_sqrtQuadRep_bounds {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k)
    (y : LorentzSpace k) :
    jordanEig2 x * ‖y‖ ≤ ‖Matrix.toEuclideanLin (sqrtQuadRep x) y‖ ∧
    ‖Matrix.toEuclideanLin (sqrtQuadRep x) y‖ ≤ jordanEig1 x * ‖y‖ := by
  have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  rw [sqrtQuadRep_eq_quadRep_sqrt]
  have h := norm_quadRep_bounds (jordanSqrt_mem_interior hx) y
  rw [jordanEig1_jordanSqrt (mem_lorentzCone_of_mem_interior hx),
    jordanEig2_jordanSqrt (mem_lorentzCone_of_mem_interior hx),
    Real.sq_sqrt (le_of_lt h1), Real.sq_sqrt (le_of_lt h2)] at h
  exact h

/-- Proposition 3(4) single-block (`main.tex:294`): `Q_x` preserves `ℒ^{k+1}` and `int ℒ^{k+1}`. -/
theorem quadRep_maps_lorentzCone {k : ℕ} {x y : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (hy : y ∈ lorentzCone k) :
    Matrix.toEuclideanLin (quadRep x) y ∈ lorentzCone k := by
  have hq : 0 ≤ lorentzForm (Matrix.toEuclideanLin (quadRep x) y) := by
    rw [lorentzForm_quadRep]
    exact mul_nonneg (sq_nonneg _) (by
      rw [lorentzForm_eq_mul_eigs]
      rcases (proposition_lorentzCone_iff y).mp hy with ⟨hy1, hy2⟩
      exact mul_nonneg hy1 hy2)
  have hh : 0 ≤ head (Matrix.toEuclideanLin (quadRep x) y) := by
    rcases quadRep_apply_head_tail x y with ⟨hheq, _⟩
    rw [hheq]
    have hx0 : ‖tail x‖ < head x := mem_lorentzConeInterior_iff.mp hx
    have hy0 : ‖tail y‖ ≤ head y := mem_lorentzCone_iff.mp hy
    have hcs : -(‖tail x‖ * ‖tail y‖) ≤ ⟪tail x, tail y⟫ := by
      have := abs_real_inner_le_norm (tail x) (tail y)
      linarith [neg_abs_le ⟪tail x, tail y⟫]
    rw [norm_sq_eq_head_sq_add_tail_sq]
    nlinarith [norm_nonneg (tail x), norm_nonneg (tail y), sq_nonneg (head x - ‖tail x‖)]
  rw [mem_lorentzCone_iff]
  rw [lorentzForm_eq_head_sq_sub_tail_sq] at hq
  nlinarith [norm_nonneg (tail (Matrix.toEuclideanLin (quadRep x) y))]

theorem quadRep_maps_interior {k : ℕ} {x y : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (hy : y ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (quadRep x) y ∈ lorentzConeInterior k := by
  have hq : 0 < lorentzForm (Matrix.toEuclideanLin (quadRep x) y) := by
    rw [lorentzForm_quadRep]
    exact mul_pos (sq_pos_of_pos (lorentzForm_pos_of_mem_interior hx))
      (lorentzForm_pos_of_mem_interior hy)
  have hh : 0 ≤ head (Matrix.toEuclideanLin (quadRep x) y) := by
    have hmem := quadRep_maps_lorentzCone hx (mem_lorentzCone_of_mem_interior hy)
    exact le_trans (norm_nonneg _) (mem_lorentzCone_iff.mp hmem)
  rw [mem_lorentzConeInterior_iff]
  rw [lorentzForm_eq_head_sq_sub_tail_sq] at hq
  nlinarith [norm_nonneg (tail (Matrix.toEuclideanLin (quadRep x) y))]

theorem sqrtQuadRep_maps_interior {k : ℕ} {x y : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (hy : y ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (sqrtQuadRep x) y ∈ lorentzConeInterior k := by
  rw [sqrtQuadRep_eq_quadRep_sqrt]
  exact quadRep_maps_interior (jordanSqrt_mem_interior hx) hy

/-- `T_x s` and `T_s x` have identical Jordan eigenvalues (needed for Lemma 1(2),
`main.tex:465`). -/
theorem eigs_sqrtQuadRep_symm {k : ℕ} {x s : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (hs : s ∈ lorentzConeInterior k) :
    jordanEig1 (Matrix.toEuclideanLin (sqrtQuadRep x) s) =
      jordanEig1 (Matrix.toEuclideanLin (sqrtQuadRep s) x) ∧
    jordanEig2 (Matrix.toEuclideanLin (sqrtQuadRep x) s) =
      jordanEig2 (Matrix.toEuclideanLin (sqrtQuadRep s) x) := by
  set u := Matrix.toEuclideanLin (sqrtQuadRep x) s
  set v := Matrix.toEuclideanLin (sqrtQuadRep s) x
  have hhead : head u = head v := by
    have hu : head u = ⟪jordanUnit k, u⟫ := by simp [inner_eq_head_add_tail]
    have hv : head v = ⟪jordanUnit k, v⟫ := by simp [inner_eq_head_add_tail]
    rw [hu, hv]
    have h1 : ⟪jordanUnit k, u⟫ = ⟪x, s⟫ := by
      have hsym := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (sqrtQuadRep x)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (sqrtQuadRep_isSymm x).eq] at hsym
      calc ⟪jordanUnit k, Matrix.toEuclideanLin (sqrtQuadRep x) s⟫
          = ⟪(Matrix.toEuclideanLin (sqrtQuadRep x)).adjoint (jordanUnit k), s⟫ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪Matrix.toEuclideanLin (sqrtQuadRep x) (jordanUnit k), s⟫ := by rw [← hsym]
        _ = ⟪x, s⟫ := by rw [sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior hx)]
    have h2 : ⟪jordanUnit k, v⟫ = ⟪s, x⟫ := by
      have hsym := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (sqrtQuadRep s)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (sqrtQuadRep_isSymm s).eq] at hsym
      calc ⟪jordanUnit k, Matrix.toEuclideanLin (sqrtQuadRep s) x⟫
          = ⟪(Matrix.toEuclideanLin (sqrtQuadRep s)).adjoint (jordanUnit k), x⟫ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪Matrix.toEuclideanLin (sqrtQuadRep s) (jordanUnit k), x⟫ := by rw [← hsym]
        _ = ⟪s, x⟫ := by rw [sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior hs)]
    rw [h1, h2, real_inner_comm]
  have hq : lorentzForm u = lorentzForm v := by
    simp only [u, v, sqrtQuadRep_eq_quadRep_sqrt, lorentzForm_quadRep,
      lorentzForm_jordanSqrt (mem_lorentzCone_of_mem_interior hx),
      lorentzForm_jordanSqrt (mem_lorentzCone_of_mem_interior hs), mul_comm]
  have htail_sq : ‖tail u‖ ^ 2 = ‖tail v‖ ^ 2 := by
    rw [lorentzForm_eq_head_sq_sub_tail_sq, lorentzForm_eq_head_sq_sub_tail_sq, hhead] at hq
    linarith
  have htail : ‖tail u‖ = ‖tail v‖ := by
    nlinarith [norm_nonneg (tail u), norm_nonneg (tail v)]
  exact ⟨by rw [jordanEig1_eq_head_add_norm_tail, jordanEig1_eq_head_add_norm_tail, hhead, htail],
    by rw [jordanEig2_eq_head_sub_norm_tail, jordanEig2_eq_head_sub_norm_tail, hhead, htail]⟩

/-- Scaling invariance of eigenvalues: `T_{T_w u} (T_w⁻¹ v)` has the same Jordan eigenvalues as
`T_u v` for all `w, u ∈ int ℒ^{k+1}` and `v : LorentzSpace k`. -/
theorem eigs_sqrtQuadRep_scale_invariant {k : ℕ} {w u v : LorentzSpace k}
    (hw : w ∈ lorentzConeInterior k) (hu : u ∈ lorentzConeInterior k) :
    let u' := Matrix.toEuclideanLin (sqrtQuadRep w) u
    let v' := Matrix.toEuclideanLin (sqrtQuadRep (jordanInv w)) v
    jordanEig1 (Matrix.toEuclideanLin (sqrtQuadRep u') v') =
      jordanEig1 (Matrix.toEuclideanLin (sqrtQuadRep u) v) ∧
    jordanEig2 (Matrix.toEuclideanLin (sqrtQuadRep u') v') =
      jordanEig2 (Matrix.toEuclideanLin (sqrtQuadRep u) v) := by
  intro u' v'
  have hu' : u' ∈ lorentzConeInterior k := sqrtQuadRep_maps_interior hw hu
  set z1 := Matrix.toEuclideanLin (sqrtQuadRep u') v'
  set z2 := Matrix.toEuclideanLin (sqrtQuadRep u) v
  have hhead : head z1 = head z2 := by
    have hinner : ∀ {a b : LorentzSpace k}, a ∈ lorentzConeInterior k →
        head (Matrix.toEuclideanLin (sqrtQuadRep a) b) = ⟪a, b⟫ := by
      intro a b ha
      have hsym := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (sqrtQuadRep a)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (sqrtQuadRep_isSymm a).eq] at hsym
      calc head (Matrix.toEuclideanLin (sqrtQuadRep a) b)
          = ⟪jordanUnit k, Matrix.toEuclideanLin (sqrtQuadRep a) b⟫ := by
            simp [inner_eq_head_add_tail]
        _ = ⟪(Matrix.toEuclideanLin (sqrtQuadRep a)).adjoint (jordanUnit k), b⟫ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪Matrix.toEuclideanLin (sqrtQuadRep a) (jordanUnit k), b⟫ := by rw [← hsym]
        _ = ⟪a, b⟫ := by rw [sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior ha)]
    rw [hinner hu', hinner hu]
    have hsymw := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (sqrtQuadRep w)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (sqrtQuadRep_isSymm w).eq] at hsymw
    calc ⟪Matrix.toEuclideanLin (sqrtQuadRep w) u,
            Matrix.toEuclideanLin (sqrtQuadRep (jordanInv w)) v⟫
        = ⟪u, (Matrix.toEuclideanLin (sqrtQuadRep w)).adjoint
            (Matrix.toEuclideanLin (sqrtQuadRep (jordanInv w)) v)⟫ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪u, Matrix.toEuclideanLin (sqrtQuadRep w)
            (Matrix.toEuclideanLin (sqrtQuadRep (jordanInv w)) v)⟫ := by rw [← hsymw]
      _ = ⟪u, Matrix.toEuclideanLin (sqrtQuadRep w * sqrtQuadRep (jordanInv w)) v⟫ := by
          rw [toEuclideanLin_mul]
      _ = ⟪u, v⟫ := by rw [sqrtQuadRep_mul_inv hw, toEuclideanLin_one]
  have hq : lorentzForm z1 = lorentzForm z2 := by
    have hqw : lorentzForm w * lorentzForm (jordanInv w) = 1 := by
      rw [lorentzForm_eq_mul_eigs, lorentzForm_eq_mul_eigs, jordanEig1_jordanInv hw,
        jordanEig2_jordanInv hw]
      have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff w).mp (by rwa [interior_lorentzCone])
      field_simp [ne_of_gt h1, ne_of_gt h2]
    have hqz1 : lorentzForm z1 = lorentzForm u' * lorentzForm v' := by
      simp only [z1, sqrtQuadRep_eq_quadRep_sqrt, lorentzForm_quadRep,
        lorentzForm_jordanSqrt (mem_lorentzCone_of_mem_interior hu')]
    have hqu' : lorentzForm u' = lorentzForm w * lorentzForm u := by
      simp only [u', sqrtQuadRep_eq_quadRep_sqrt, lorentzForm_quadRep,
        lorentzForm_jordanSqrt (mem_lorentzCone_of_mem_interior hw)]
    have hqv' : lorentzForm v' = lorentzForm (jordanInv w) * lorentzForm v := by
      simp only [v', sqrtQuadRep_eq_quadRep_sqrt, lorentzForm_quadRep,
        lorentzForm_jordanSqrt (mem_lorentzCone_of_mem_interior (jordanInv_mem_interior hw))]
    have hqz2 : lorentzForm z2 = lorentzForm u * lorentzForm v := by
      simp only [z2, sqrtQuadRep_eq_quadRep_sqrt, lorentzForm_quadRep,
        lorentzForm_jordanSqrt (mem_lorentzCone_of_mem_interior hu)]
    rw [hqz1, hqu', hqv', hqz2]
    calc lorentzForm w * lorentzForm u * (lorentzForm (jordanInv w) * lorentzForm v)
        = (lorentzForm w * lorentzForm (jordanInv w)) * (lorentzForm u * lorentzForm v) := by ring
      _ = lorentzForm u * lorentzForm v := by rw [hqw, one_mul]
  have htail_sq : ‖tail z1‖ ^ 2 = ‖tail z2‖ ^ 2 := by
    rw [lorentzForm_eq_head_sq_sub_tail_sq, lorentzForm_eq_head_sq_sub_tail_sq, hhead] at hq
    linarith
  have htail : ‖tail z1‖ = ‖tail z2‖ := by
    nlinarith [norm_nonneg (tail z1), norm_nonneg (tail z2)]
  exact ⟨by rw [jordanEig1_eq_head_add_norm_tail, jordanEig1_eq_head_add_norm_tail, hhead, htail],
    by rw [jordanEig2_eq_head_sub_norm_tail, jordanEig2_eq_head_sub_norm_tail, hhead, htail]⟩

/-- Explicit inverse of `Arw(x)` for `x ∈ int ℒ^{k+1}`. -/
noncomputable def arwInvMatrix {k : ℕ} (x : LorentzSpace k) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (head x / lorentzForm x) (fun j' ↦ -(tail x).ofLp j' / lorentzForm x) j)
      (fun i' ↦ Fin.cases (-(tail x).ofLp i' / lorentzForm x)
        (fun j' ↦ (if i' = j' then (head x)⁻¹ else 0) +
          (tail x).ofLp i' * (tail x).ofLp j' / (head x * lorentzForm x)) j)
      i

@[simp] theorem arwInvMatrix_apply_zero_zero {k : ℕ} (x : LorentzSpace k) :
    arwInvMatrix x 0 0 = head x / lorentzForm x := by
  simp [arwInvMatrix]

theorem arwInvMatrix_isSymm {k : ℕ} (x : LorentzSpace k) : (arwInvMatrix x).IsSymm := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rfl
  · simp [arwInvMatrix]
  · simp [arwInvMatrix]
  · simp [arwInvMatrix, eq_comm, mul_comm]

theorem arwMatrix_mul_arwInv {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k) :
    arwMatrix x * arwInvMatrix x = 1 := by
  have hq : lorentzForm x ≠ 0 := ne_of_gt (lorentzForm_pos_of_mem_interior hx)
  have hx0 : head x ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (norm_nonneg _) (mem_lorentzConeInterior_iff.mp hx))
  have htail_sum : ∑ r : Fin k, (tail x).ofLp r * (tail x).ofLp r = ‖tail x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [arwMatrix_apply_zero_zero, arwMatrix_apply_zero_succ, arwInvMatrix,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply_eq]
      have hsum : ∑ r : Fin k, (tail x).ofLp r * (-(tail x).ofLp r / lorentzForm x) =
          -(‖tail x‖ ^ 2) / lorentzForm x := by
        have : ∀ r : Fin k, (tail x).ofLp r * (-(tail x).ofLp r / lorentzForm x) =
            -((tail x).ofLp r * (tail x).ofLp r) / lorentzForm x := fun r ↦ by ring
        simp_rw [this, ← Finset.sum_div, Finset.sum_neg_distrib, htail_sum]
      rw [hsum]
      rw [lorentzForm_eq_head_sq_sub_tail_sq] at hq ⊢
      field_simp [hq]
      ring
    · simp only [arwMatrix_apply_zero_zero, arwMatrix_apply_zero_succ, arwInvMatrix,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
        Ne.symm (Fin.succ_ne_zero j'), ↓reduceIte]
      have hsum : ∑ r : Fin k, (tail x).ofLp r *
          ((if r = j' then (head x)⁻¹ else 0) +
            (tail x).ofLp r * (tail x).ofLp j' / (head x * lorentzForm x)) =
          (tail x).ofLp j' * (head x)⁻¹ +
            ‖tail x‖ ^ 2 * (tail x).ofLp j' / (head x * lorentzForm x) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single j']
          · simp
          · intro r _ hr; simp [hr]
          · intro hj; exact absurd (Finset.mem_univ j') hj
        · have : ∀ r : Fin k, (tail x).ofLp r *
              ((tail x).ofLp r * (tail x).ofLp j' / (head x * lorentzForm x)) =
              ((tail x).ofLp r * (tail x).ofLp r) *
                ((tail x).ofLp j' / (head x * lorentzForm x)) :=
            fun r ↦ by ring
          simp_rw [this, ← Finset.sum_mul, htail_sum]; ring
      rw [hsum]
      rw [lorentzForm_eq_head_sq_sub_tail_sq] at hq ⊢
      field_simp [hx0, hq]
      ring
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [arwMatrix_apply_succ_zero, arwMatrix_apply_succ_succ, arwInvMatrix,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
        Fin.succ_ne_zero i', ↓reduceIte]
      rw [Finset.sum_eq_single i']
      · simp; field_simp [hq]; ring
      · intro r _ hr; simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i') hi
    · simp only [arwMatrix_apply_succ_zero, arwMatrix_apply_succ_succ, arwInvMatrix,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply, Fin.succ_inj]
      rw [Finset.sum_eq_single i']
      · simp only [↓reduceIte]
        by_cases hij : i' = j'
        · subst hij; simp; field_simp [hx0, hq]; ring
        · simp [hij]; field_simp [hx0, hq]; ring
      · intro r _ hr; simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i') hi

theorem arwInv_mul_arwMatrix {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k) :
    arwInvMatrix x * arwMatrix x = 1 := by
  have h := congrArg Matrix.transpose (arwMatrix_mul_arwInv hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (arwMatrix_isSymm x).eq,
    (arwInvMatrix_isSymm x).eq] at h

theorem arwMatrix_inv_eq {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k) :
    (arwMatrix x)⁻¹ = arwInvMatrix x :=
  Matrix.inv_eq_right_inv (arwMatrix_mul_arwInv hx)

theorem arwInv_apply_frame1 {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (arwInvMatrix x) (jordanFrame1 x) =
      (jordanEig1 x)⁻¹ • jordanFrame1 x := by
  have ⟨h1, _⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have h : Matrix.toEuclideanLin (arwInvMatrix x * arwMatrix x) (jordanFrame1 x) =
      jordanEig1 x • Matrix.toEuclideanLin (arwInvMatrix x) (jordanFrame1 x) := by
    rw [toEuclideanLin_mul, arwMatrix_apply_frame1 hk, map_smul]
  rw [arwInv_mul_arwMatrix hx, toEuclideanLin_one] at h
  have := congrArg ((jordanEig1 x)⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt h1)] using this.symm

theorem arwInv_apply_frame2 {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (arwInvMatrix x) (jordanFrame2 x) =
      (jordanEig2 x)⁻¹ • jordanFrame2 x := by
  have ⟨_, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have h : Matrix.toEuclideanLin (arwInvMatrix x * arwMatrix x) (jordanFrame2 x) =
      jordanEig2 x • Matrix.toEuclideanLin (arwInvMatrix x) (jordanFrame2 x) := by
    rw [toEuclideanLin_mul, arwMatrix_apply_frame2 hk, map_smul]
  rw [arwInv_mul_arwMatrix hx, toEuclideanLin_one] at h
  have := congrArg ((jordanEig2 x)⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt h2)] using this.symm

theorem arwInv_apply_orth {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k)
    {v : EuclideanSpace ℝ (Fin k)} (hv : ⟪tail x, v⟫ = 0) :
    Matrix.toEuclideanLin (arwInvMatrix x) (ofHeadTail 0 v) = (head x)⁻¹ • ofHeadTail 0 v := by
  have hx0 : head x ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (norm_nonneg _) (mem_lorentzConeInterior_iff.mp hx))
  have h : Matrix.toEuclideanLin (arwInvMatrix x * arwMatrix x) (ofHeadTail 0 v) =
      head x • Matrix.toEuclideanLin (arwInvMatrix x) (ofHeadTail 0 v) := by
    rw [toEuclideanLin_mul, arwMatrix_apply_orth x hv, map_smul]
  rw [arwInv_mul_arwMatrix hx, toEuclideanLin_one] at h
  have := congrArg ((head x)⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ hx0] using this.symm

end Papers.arxiv_1908_06720
