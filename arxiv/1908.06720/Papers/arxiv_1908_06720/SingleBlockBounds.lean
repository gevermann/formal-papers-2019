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

public import Papers.arxiv_1908_06720.QuadRepAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Block Auxiliary Operator and Inverse Perturbation Bounds

Single-block analytic estimates supporting Claim 3 (`claim:R_xs bound`, `main.tex:548-553`) and
Lemma 4 (`lemma:we stay on central path`, `main.tex:631-642`) in Kerenidis, Prakash, and Szilágyi,
*Quantum algorithms for Second-Order Cone Programming and Support Vector Machines*
(`arXiv:1908.06720`).

## Main definitions

* `rxsBlock`: single-block Monteiro–Tsuchiya auxiliary operator
  `R_{xs} = T_x Arw(x)⁻¹ Arw(s) T_x`.

## Main results

* `rxsBlock_self_inv`: exact identity `R_{x, x⁻¹} = I`.
* `matOpNorm_rxsBlock_sub_le`: sharp single-block bound
  `‖R_{xs} - ν I‖₂ ≤ 2 ‖T_x s - ν e‖_F`.
* `frobNorm_jordanInv_sub_le`: single-block inverse Lipschitz bound
  `‖u⁻¹ - v⁻¹‖_F ≤ ‖u⁻¹‖₂ · ‖v⁻¹‖₂ · ‖u - v‖_F`.
* `counterexample_jordan_nonassoc_inv`: compiling counterexample showing the intermediate
  non-associative identity `u⁻¹ - v⁻¹ = u⁻¹ ∘ (e - u ∘ v⁻¹)` in `main.tex:633` fails.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace Topology

/-- Single-block Monteiro–Tsuchiya auxiliary operator `R_{xs} = T_x Arw(x)⁻¹ Arw(s) T_x`
(`main.tex:547`). -/
@[expose] noncomputable def rxsBlock {k : ℕ} (x s : LorentzSpace k) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  sqrtQuadRep x * (arwMatrix x)⁻¹ * arwMatrix s * sqrtQuadRep x

theorem rxsBlock_eq {k : ℕ} (x s : LorentzSpace k) :
    rxsBlock x s = sqrtQuadRep x * (arwMatrix x)⁻¹ * arwMatrix s * sqrtQuadRep x := rfl

private theorem sqrtQuadRep_apply_frame1 {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (sqrtQuadRep x) (jordanFrame1 x) = jordanEig1 x • jordanFrame1 x := by
  have ⟨h1, _⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  rw [sqrtQuadRep_eq_quadRep_sqrt, jordanSqrt_eq_jordanPow_half]
  have h := (quadRep_jordanPow_apply_basis hk hx (1 / 2)).1
  have hp : (jordanEig1 x ^ 2) ^ (1 / 2 : ℝ) = jordanEig1 x := by
    rw [← Real.rpow_natCast (jordanEig1 x) 2, ← Real.rpow_mul (le_of_lt h1)]
    norm_num
  rwa [hp] at h

private theorem sqrtQuadRep_apply_frame2 {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (sqrtQuadRep x) (jordanFrame2 x) = jordanEig2 x • jordanFrame2 x := by
  have ⟨_, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  rw [sqrtQuadRep_eq_quadRep_sqrt, jordanSqrt_eq_jordanPow_half]
  have h := (quadRep_jordanPow_apply_basis hk hx (1 / 2)).2.1
  have hp : (jordanEig2 x ^ 2) ^ (1 / 2 : ℝ) = jordanEig2 x := by
    rw [← Real.rpow_natCast (jordanEig2 x) 2, ← Real.rpow_mul (le_of_lt h2)]
    norm_num
  rwa [hp] at h

private theorem sqrtQuadRep_apply_orth {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) {v : EuclideanSpace ℝ (Fin k)} (hv : ⟪unitDir x, v⟫ = 0) :
    Matrix.toEuclideanLin (sqrtQuadRep x) (ofHeadTail 0 v) =
      Real.sqrt (lorentzForm x) • ofHeadTail 0 v := by
  rw [sqrtQuadRep_eq_quadRep_sqrt, jordanSqrt_eq_jordanPow_half]
  have h := (quadRep_jordanPow_apply_basis hk hx (1 / 2)).2.2 v hv
  rwa [← Real.sqrt_eq_rpow] at h

private theorem sqrtQuadRep_inv_apply_frame1 {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) (jordanFrame1 x) =
      (jordanEig1 x)⁻¹ • jordanFrame1 x := by
  have ⟨h1, _⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have h : Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x) * sqrtQuadRep x) (jordanFrame1 x) =
      jordanEig1 x • Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) (jordanFrame1 x) := by
    rw [toEuclideanLin_mul, sqrtQuadRep_apply_frame1 hk hx, map_smul]
  rw [sqrtQuadRep_inv_mul hx, toEuclideanLin_one] at h
  have := congrArg ((jordanEig1 x)⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt h1)] using this.symm

private theorem sqrtQuadRep_inv_apply_frame2 {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) :
    Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) (jordanFrame2 x) =
      (jordanEig2 x)⁻¹ • jordanFrame2 x := by
  have ⟨_, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have h : Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x) * sqrtQuadRep x) (jordanFrame2 x) =
      jordanEig2 x • Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) (jordanFrame2 x) := by
    rw [toEuclideanLin_mul, sqrtQuadRep_apply_frame2 hk hx, map_smul]
  rw [sqrtQuadRep_inv_mul hx, toEuclideanLin_one] at h
  have := congrArg ((jordanEig2 x)⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt h2)] using this.symm

private theorem sqrtQuadRep_inv_apply_orth {k : ℕ} (hk : 0 < k) {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) {v : EuclideanSpace ℝ (Fin k)} (hv : ⟪unitDir x, v⟫ = 0) :
    Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) (ofHeadTail 0 v) =
      (Real.sqrt (lorentzForm x))⁻¹ • ofHeadTail 0 v := by
  have hq : 0 < lorentzForm x := lorentzForm_pos_of_mem_interior hx
  have hsq : Real.sqrt (lorentzForm x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have h : Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x) * sqrtQuadRep x) (ofHeadTail 0 v) =
      Real.sqrt (lorentzForm x) •
        Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) (ofHeadTail 0 v) := by
    rw [toEuclideanLin_mul, sqrtQuadRep_apply_orth hk hx hv, map_smul]
  rw [sqrtQuadRep_inv_mul hx, toEuclideanLin_one] at h
  have := congrArg ((Real.sqrt (lorentzForm x))⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ hsq] using this.symm

/-- Exact identity `R_{x, x⁻¹} = I` for `x ∈ int ℒ^{k+1}`. -/
theorem rxsBlock_self_inv {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k) :
    rxsBlock x (jordanInv x) = 1 := by
  have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have hq : 0 < lorentzForm x := lorentzForm_pos_of_mem_interior hx
  have hx0 : head x ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (norm_nonneg _) (mem_lorentzConeInterior_iff.mp hx))
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  rw [toEuclideanLin_one]
  have hmul : Matrix.toEuclideanLin (rxsBlock x (jordanInv x)) y =
      Matrix.toEuclideanLin (sqrtQuadRep x)
        (Matrix.toEuclideanLin (arwInvMatrix x)
          (jordanMul (jordanInv x) (Matrix.toEuclideanLin (sqrtQuadRep x) y))) := by
    unfold rxsBlock
    rw [arwMatrix_inv_eq hx, toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul,
      arwMatrix_toEuclideanLin]
  rw [hmul]
  by_cases hk : 0 < k
  · rcases decomp_along_frame hk x y with ⟨hy, huv, hxv, _⟩
    rcases proposition_jordanFrame hk x with ⟨hf12, hf11, hf22, _, _, _, _⟩
    have hf21 : jordanMul (jordanFrame2 x) (jordanFrame1 x) = 0 := by
      rw [jordanMul_comm]; exact hf12
    have hji_f1 : jordanMul (jordanInv x) (jordanFrame1 x) =
        (jordanEig1 x)⁻¹ • jordanFrame1 x := by
      rw [jordanInv_eq_frame_sum]
      simp [jordanMul_add_left, jordanMul_smul_left, hf11, hf21]
    have hji_f2 : jordanMul (jordanInv x) (jordanFrame2 x) =
        (jordanEig2 x)⁻¹ • jordanFrame2 x := by
      rw [jordanInv_eq_frame_sum]
      simp [jordanMul_add_left, jordanMul_smul_left, hf12, hf22]
    have hji_v : jordanMul (jordanInv x) (ofHeadTail 0 (tail y - ⟪tail y, unitDir x⟫ • unitDir x)) =
        (head x / lorentzForm x) • ofHeadTail 0 (tail y - ⟪tail y, unitDir x⟫ • unitDir x) := by
      rw [jordanInv_eq_closed_form (ne_of_gt hq), jordanMul_smul_left]
      apply lorentzSpace_ext_head_tail
      · simp [inner_eq_head_add_tail, inner_neg_left, hxv]
      · simp [smul_smul, div_eq_inv_mul, mul_comm]
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, sqrtQuadRep_apply_frame1 hk hx, sqrtQuadRep_apply_frame2 hk hx,
      sqrtQuadRep_apply_orth hk hx huv, jordanMul_add_right, jordanMul_smul_right,
      hji_f1, hji_f2, hji_v, arwInv_apply_frame1 hk hx, arwInv_apply_frame2 hk hx,
      arwInv_apply_orth hx hxv, smul_smul]
    have hc1 : (head y + ⟪tail y, unitDir x⟫) *
        jordanEig1 x * (jordanEig1 x)⁻¹ * (jordanEig1 x)⁻¹ * jordanEig1 x =
        head y + ⟪tail y, unitDir x⟫ := by
      field_simp [ne_of_gt h1]
    have hc2 : (head y - ⟪tail y, unitDir x⟫) *
        jordanEig2 x * (jordanEig2 x)⁻¹ * (jordanEig2 x)⁻¹ * jordanEig2 x =
        head y - ⟪tail y, unitDir x⟫ := by
      field_simp [ne_of_gt h2]
    have hcv : Real.sqrt (lorentzForm x) *
        (head x / lorentzForm x) * (head x)⁻¹ * Real.sqrt (lorentzForm x) = 1 := by
      have hsq : Real.sqrt (lorentzForm x) * Real.sqrt (lorentzForm x) = lorentzForm x :=
        Real.mul_self_sqrt (le_of_lt hq)
      calc Real.sqrt (lorentzForm x) *
            (head x / lorentzForm x) * (head x)⁻¹ * Real.sqrt (lorentzForm x)
          = (Real.sqrt (lorentzForm x) * Real.sqrt (lorentzForm x)) *
              (head x / lorentzForm x * (head x)⁻¹) := by ring
        _ = lorentzForm x * (head x / lorentzForm x * (head x)⁻¹) := by rw [hsq]
        _ = 1 := by field_simp [hx0, ne_of_gt hq]
    rw [hc1, hc2, hcv, one_smul]
    exact hy.symm
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have htx : tail x = 0 := Subsingleton.elim _ _
    have hx0p : 0 < head x := lt_of_le_of_lt (norm_nonneg _) (mem_lorentzConeInterior_iff.mp hx)
    have hsqx : head (jordanSqrt x) = Real.sqrt (head x) := by
      rw [jordanSqrt_eq_jordanPow_half, head_jordanPow, jordanEig1_eq_head_add_norm_tail,
        jordanEig2_eq_head_sub_norm_tail, htx, norm_zero, add_zero, sub_zero, ← Real.sqrt_eq_rpow]
      ring
    have hTx : ∀ z : LorentzSpace 0, Matrix.toEuclideanLin (sqrtQuadRep x) z = head x • z := by
      intro z
      apply lorentzSpace_ext_head_tail
      · rcases quadRep_apply_head_tail (jordanSqrt x) z with ⟨hh, _⟩
        have hts : tail (jordanSqrt x) = 0 := Subsingleton.elim _ _
        rw [sqrtQuadRep_eq_quadRep_sqrt, hh, norm_sq_eq_head_sq_add_tail_sq, hts, norm_zero,
          inner_zero_left, hsqx, sq, Real.mul_self_sqrt (le_of_lt hx0p)]
        simp
      · exact Subsingleton.elim _ _
    have hArw : ∀ z : LorentzSpace 0, Matrix.toEuclideanLin (arwMatrix x) z = head x • z := by
      intro z
      rw [arwMatrix_toEuclideanLin]
      apply lorentzSpace_ext_head_tail
      · simp [inner_eq_head_add_tail, htx, Subsingleton.elim (tail z) 0]
      · exact Subsingleton.elim _ _
    have hAx : ∀ z : LorentzSpace 0,
        Matrix.toEuclideanLin (arwInvMatrix x) z = (head x)⁻¹ • z := by
      intro z
      have h1 : Matrix.toEuclideanLin (arwMatrix x)
          (Matrix.toEuclideanLin (arwInvMatrix x) z) = z := by
        rw [← toEuclideanLin_mul, arwMatrix_mul_arwInv hx, toEuclideanLin_one]
      rw [hArw] at h1
      have := congrArg ((head x)⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hx0] using this
    have hInv : ∀ z : LorentzSpace 0, jordanMul (jordanInv x) z = (head x)⁻¹ • z := by
      intro z
      apply lorentzSpace_ext_head_tail
      · rw [head_jordanMul, jordanInv_eq_closed_form (ne_of_gt hq), inner_eq_head_add_tail,
          lorentzForm_eq_head_sq_sub_tail_sq, htx, norm_zero, zero_pow two_ne_zero, sub_zero,
          head_smul, head_smul, head_ofHeadTail, tail_smul, tail_ofHeadTail, neg_zero,
          smul_zero, inner_zero_left, add_zero]
        field_simp [hx0]
      · exact Subsingleton.elim _ _
    rw [hTx, hInv, hAx, hTx, smul_smul, smul_smul, smul_smul]
    have : head x * (head x)⁻¹ * (head x)⁻¹ * head x = 1 := by field_simp [hx0]
    rw [this, one_smul]

/-- Single-block sharp Monteiro–Tsuchiya Lemma 3 bound:
`‖R_{xs} - ν I‖₂ ≤ 2 ‖T_x s - ν e‖_F` (hence `≤ 3 η ν` whenever `‖T_x s - ν e‖_F ≤ η ν`). -/
theorem matOpNorm_rxsBlock_sub_le {k : ℕ} {x s : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (ν : ℝ) :
    matOpNorm (rxsBlock x s - ν • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) ≤
      2 * frobNorm (Matrix.toEuclideanLin (sqrtQuadRep x) s - ν • jordanUnit k) := by
  set δ := Matrix.toEuclideanLin (sqrtQuadRep x) s - ν • jordanUnit k
  have hδ_eq : s = ν • jordanInv x + Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) δ := by
    have h1 : Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x))
        (Matrix.toEuclideanLin (sqrtQuadRep x) s) = s := by
      rw [← toEuclideanLin_mul, sqrtQuadRep_inv_mul hx]; simp
    have h2 : Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) (jordanUnit k) = jordanInv x :=
      sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior (jordanInv_mem_interior hx))
    simp only [δ, map_sub, map_smul, h1, h2]
    abel
  set z := Matrix.toEuclideanLin (sqrtQuadRep (jordanInv x)) δ
  have hRdiff : rxsBlock x s - ν • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) = rxsBlock x z := by
    have hlin : rxsBlock x s = ν • rxsBlock x (jordanInv x) + rxsBlock x z := by
      unfold rxsBlock
      rw [hδ_eq, arwMatrix_add, arwMatrix_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin, rxsBlock_self_inv hx, add_sub_cancel_left]
  rw [hRdiff]
  apply matOpNorm_le_of_forall (mul_nonneg (by norm_num) (frobNorm_nonneg δ))
  intro h
  have hmul : Matrix.toEuclideanLin (rxsBlock x z) h =
      Matrix.toEuclideanLin (sqrtQuadRep x)
        (Matrix.toEuclideanLin (arwInvMatrix x)
          (jordanMul z (Matrix.toEuclideanLin (sqrtQuadRep x) h))) := by
    unfold rxsBlock
    rw [arwMatrix_inv_eq hx, toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul,
      arwMatrix_toEuclideanLin]
  rw [hmul]
  have ⟨hl1, hl2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  have hq : 0 < lorentzForm x := lorentzForm_pos_of_mem_interior hx
  have hx0 : 0 < head x := lt_of_le_of_lt (norm_nonneg _) (mem_lorentzConeInterior_iff.mp hx)
  by_cases hk : 0 < k
  · rcases decomp_along_frame hk x δ with ⟨hδd, huv, _, hδnorm⟩
    rcases decomp_along_frame hk x h with ⟨hhd, huw, _, hhnorm⟩
    set u := unitDir x
    set a := head δ + ⟪tail δ, u⟫
    set b := head δ - ⟪tail δ, u⟫
    set v := tail δ - ⟪tail δ, u⟫ • u
    set α := head h + ⟪tail h, u⟫
    set β := head h - ⟪tail h, u⟫
    set w := tail h - ⟪tail h, u⟫ • u
    have hz : z = (a / jordanEig1 x) • jordanFrame1 x +
        (b / jordanEig2 x) • jordanFrame2 x +
        ofHeadTail 0 ((Real.sqrt (lorentzForm x))⁻¹ • v) := by
      dsimp only [z]
      conv_lhs => rw [hδd]
      simp only [map_add, map_smul, sqrtQuadRep_inv_apply_frame1 hk hx,
        sqrtQuadRep_inv_apply_frame2 hk hx, sqrtQuadRep_inv_apply_orth hk hx huv,
        smul_smul, div_eq_mul_inv, ofHeadTail_smul, mul_zero]
    have hTh : Matrix.toEuclideanLin (sqrtQuadRep x) h =
        (jordanEig1 x * α) • jordanFrame1 x +
        (jordanEig2 x * β) • jordanFrame2 x +
        ofHeadTail 0 (Real.sqrt (lorentzForm x) • w) := by
      conv_lhs => rw [hhd]
      simp only [map_add, map_smul, sqrtQuadRep_apply_frame1 hk hx,
        sqrtQuadRep_apply_frame2 hk hx, sqrtQuadRep_apply_orth hk hx huw,
        smul_smul, ofHeadTail_smul, mul_zero]
      ring_nf
    rcases proposition_jordanFrame hk x with ⟨hf12, hf11, hf22, _, _, _, _⟩
    have hf21 : jordanMul (jordanFrame2 x) (jordanFrame1 x) = 0 := by
      rw [jordanMul_comm]; exact hf12
    have hmul_f1_orth : ∀ t : EuclideanSpace ℝ (Fin k), ⟪u, t⟫ = 0 →
        jordanMul (jordanFrame1 x) (ofHeadTail 0 t) = (1 / 2 : ℝ) • ofHeadTail 0 t := by
      intro t ht
      change ⟪unitDir x, t⟫ = 0 at ht
      apply lorentzSpace_ext_head_tail
      · simp [inner_eq_head_add_tail, real_inner_smul_left, ht]
      · simp
    have hmul_f2_orth : ∀ t : EuclideanSpace ℝ (Fin k), ⟪u, t⟫ = 0 →
        jordanMul (jordanFrame2 x) (ofHeadTail 0 t) = (1 / 2 : ℝ) • ofHeadTail 0 t := by
      intro t ht
      change ⟪unitDir x, t⟫ = 0 at ht
      apply lorentzSpace_ext_head_tail
      · simp [inner_eq_head_add_tail, real_inner_smul_left, ht]
      · simp
    have hmul_orth_orth : ∀ t₁ t₂ : EuclideanSpace ℝ (Fin k),
        jordanMul (ofHeadTail 0 t₁) (ofHeadTail 0 t₂) =
          ⟪t₁, t₂⟫ • jordanFrame1 x + ⟪t₁, t₂⟫ • jordanFrame2 x := by
      intro t₁ t₂
      rw [← smul_add, jordanFrame_add]
      apply lorentzSpace_ext_head_tail
      · simp [inner_eq_head_add_tail]
      · simp
    set θ : ℝ := jordanEig1 x / (jordanEig1 x + jordanEig2 x)
    have hθ_pos : 0 < θ := div_pos hl1 (by linarith)
    have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1subθ : 1 - θ = jordanEig2 x / (jordanEig1 x + jordanEig2 x) := by
      simp only [θ]; field_simp [ne_of_gt (add_pos hl1 hl2)]; ring
    have hsq_pos : 0 < Real.sqrt (lorentzForm x) := Real.sqrt_pos.mpr hq
    have hsq_sq : Real.sqrt (lorentzForm x) * Real.sqrt (lorentzForm x) =
        jordanEig1 x * jordanEig2 x := by
      rw [Real.mul_self_sqrt (le_of_lt hq), lorentzForm_eq_mul_eigs]
    have hstep :
        Matrix.toEuclideanLin (sqrtQuadRep x)
          (Matrix.toEuclideanLin (arwInvMatrix x)
            (jordanMul z (Matrix.toEuclideanLin (sqrtQuadRep x) h))) =
        (a * α + ⟪v, w⟫) • jordanFrame1 x +
        (b * β + ⟪v, w⟫) • jordanFrame2 x +
        ofHeadTail 0 (((1 - θ) * a + θ * b) • w + (θ * α + (1 - θ) * β) • v) := by
      rw [hz, hTh]
      have hvw_orth : ⟪u, Real.sqrt (lorentzForm x) • w⟫ = 0 := by
        rw [real_inner_smul_right, huw, mul_zero]
      have hvv_orth : ⟪u, (Real.sqrt (lorentzForm x))⁻¹ • v⟫ = 0 := by
        rw [real_inner_smul_right, huv, mul_zero]
      have hzTh :
          jordanMul
            ((a / jordanEig1 x) • jordanFrame1 x + (b / jordanEig2 x) • jordanFrame2 x +
              ofHeadTail 0 ((Real.sqrt (lorentzForm x))⁻¹ • v))
            ((jordanEig1 x * α) • jordanFrame1 x + (jordanEig2 x * β) • jordanFrame2 x +
              ofHeadTail 0 (Real.sqrt (lorentzForm x) • w)) =
          (a * α + ⟪v, w⟫) • jordanFrame1 x +
          (b * β + ⟪v, w⟫) • jordanFrame2 x +
          ofHeadTail 0
            ((((a / jordanEig1 x + b / jordanEig2 x) / 2) * Real.sqrt (lorentzForm x)) • w +
             (((jordanEig1 x * α + jordanEig2 x * β) / 2) *
               (Real.sqrt (lorentzForm x))⁻¹) • v) := by
        simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_smul_left,
          jordanMul_smul_right, hf11, hf22, hf12, hf21, smul_zero, add_zero, zero_add,
          hmul_f1_orth _ hvw_orth, hmul_f2_orth _ hvw_orth,
          jordanMul_comm (ofHeadTail 0 _) (jordanFrame1 x),
          jordanMul_comm (ofHeadTail 0 _) (jordanFrame2 x),
          hmul_f1_orth _ hvv_orth, hmul_f2_orth _ hvv_orth, hmul_orth_orth,
          real_inner_smul_left, real_inner_smul_right]
        have hcancel1 : (a / jordanEig1 x) * (jordanEig1 x * α) = a * α := by
          field_simp [ne_of_gt hl1]
        have hcancel2 : (b / jordanEig2 x) * (jordanEig2 x * β) = b * β := by
          field_simp [ne_of_gt hl2]
        have hcancel3 : (Real.sqrt (lorentzForm x))⁻¹ * (Real.sqrt (lorentzForm x) * ⟪v, w⟫) =
            ⟪v, w⟫ := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsq_pos), one_mul]
        apply lorentzSpace_ext_head_tail
        · simp only [head_add, head_smul, head_jordanFrame1, head_jordanFrame2, head_ofHeadTail]
          field_simp [ne_of_gt hl1, ne_of_gt hl2, ne_of_gt hsq_pos]
          ring
        · simp only [tail_add, tail_smul, tail_jordanFrame1, tail_jordanFrame2, tail_ofHeadTail,
            smul_smul, smul_add, add_smul]
          have h1' : jordanEig1 x * α * (a / jordanEig1 x) * (1 / 2) = a * α * (1 / 2) := by
            field_simp [ne_of_gt hl1]
          have h2' : jordanEig2 x * β * (b / jordanEig2 x) * -(1 / 2) = b * β * -(1 / 2) := by
            field_simp [ne_of_gt hl2]
          have h3' : Real.sqrt (lorentzForm x) *
              ((Real.sqrt (lorentzForm x))⁻¹ * ⟪v, w⟫) * (1 / 2) = ⟪v, w⟫ * (1 / 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsq_pos), one_mul]
          have h4' : Real.sqrt (lorentzForm x) *
              ((Real.sqrt (lorentzForm x))⁻¹ * ⟪v, w⟫) * -(1 / 2) = ⟪v, w⟫ * -(1 / 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsq_pos), one_mul]
          rw [h1', h2', h3', h4']
          module
      rw [hzTh]
      have hlin_orth_u : ⟪u,
          (((a / jordanEig1 x + b / jordanEig2 x) / 2) * Real.sqrt (lorentzForm x)) • w +
          (((jordanEig1 x * α + jordanEig2 x * β) / 2) *
            (Real.sqrt (lorentzForm x))⁻¹) • v⟫ = 0 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, huw, huv]
        ring
      have hlin_orth_x : ⟪tail x,
          (((a / jordanEig1 x + b / jordanEig2 x) / 2) * Real.sqrt (lorentzForm x)) • w +
          (((jordanEig1 x * α + jordanEig2 x * β) / 2) *
            (Real.sqrt (lorentzForm x))⁻¹) • v⟫ = 0 := by
        rw [← norm_tail_smul_unitDir x, real_inner_smul_left, hlin_orth_u, mul_zero]
      simp only [map_add, map_smul, arwInv_apply_frame1 hk hx, arwInv_apply_frame2 hk hx,
        arwInv_apply_orth hx hlin_orth_x]
      simp only [sqrtQuadRep_apply_frame1 hk hx,
        sqrtQuadRep_apply_frame2 hk hx, sqrtQuadRep_apply_orth hk hx hlin_orth_u]
      simp only [smul_smul, ofHeadTail_smul, mul_zero, smul_add]
      have c1 : (a * α + ⟪v, w⟫) * ((jordanEig1 x)⁻¹ * jordanEig1 x) = a * α + ⟪v, w⟫ := by
        rw [inv_mul_cancel₀ (ne_of_gt hl1), mul_one]
      have c2 : (b * β + ⟪v, w⟫) * ((jordanEig2 x)⁻¹ * jordanEig2 x) = b * β + ⟪v, w⟫ := by
        rw [inv_mul_cancel₀ (ne_of_gt hl2), mul_one]
      have cw : (head x)⁻¹ * (Real.sqrt (lorentzForm x) *
          ((a / jordanEig1 x + b / jordanEig2 x) / 2 * Real.sqrt (lorentzForm x))) =
          (1 - θ) * a + θ * b := by
        have hhead2 : 2 * head x = jordanEig1 x + jordanEig2 x :=
          (jordanEig1_add_jordanEig2 x).symm
        rw [h1subθ]; simp only [θ]
        calc (head x)⁻¹ * (Real.sqrt (lorentzForm x) *
              ((a / jordanEig1 x + b / jordanEig2 x) / 2 * Real.sqrt (lorentzForm x)))
            = (Real.sqrt (lorentzForm x) * Real.sqrt (lorentzForm x)) *
                (a / jordanEig1 x + b / jordanEig2 x) / (2 * head x) := by ring
          _ = (jordanEig1 x * jordanEig2 x) *
                (a / jordanEig1 x + b / jordanEig2 x) / (jordanEig1 x + jordanEig2 x) := by
              rw [hsq_sq, hhead2]
          _ = jordanEig2 x / (jordanEig1 x + jordanEig2 x) * a +
                jordanEig1 x / (jordanEig1 x + jordanEig2 x) * b := by
              field_simp [ne_of_gt hl1, ne_of_gt hl2, ne_of_gt (add_pos hl1 hl2)]
      have cv : (head x)⁻¹ * (Real.sqrt (lorentzForm x) *
          ((jordanEig1 x * α + jordanEig2 x * β) / 2 * (Real.sqrt (lorentzForm x))⁻¹)) =
          θ * α + (1 - θ) * β := by
        have hhead2 : 2 * head x = jordanEig1 x + jordanEig2 x :=
          (jordanEig1_add_jordanEig2 x).symm
        rw [h1subθ]; simp only [θ]
        calc (head x)⁻¹ * (Real.sqrt (lorentzForm x) *
              ((jordanEig1 x * α + jordanEig2 x * β) / 2 * (Real.sqrt (lorentzForm x))⁻¹))
            = (Real.sqrt (lorentzForm x) * (Real.sqrt (lorentzForm x))⁻¹) *
                (jordanEig1 x * α + jordanEig2 x * β) / (2 * head x) := by ring
          _ = (jordanEig1 x * α + jordanEig2 x * β) / (jordanEig1 x + jordanEig2 x) := by
              rw [mul_inv_cancel₀ (ne_of_gt hsq_pos), one_mul, hhead2]
          _ = jordanEig1 x / (jordanEig1 x + jordanEig2 x) * α +
                jordanEig2 x / (jordanEig1 x + jordanEig2 x) * β := by
              field_simp [ne_of_gt (add_pos hl1 hl2)]
      rw [c1, c2, cw, cv]
    rw [hstep]
    set t := ((1 - θ) * a + θ * b) • w + (θ * α + (1 - θ) * β) • v
    have hut : ⟪u, t⟫ = 0 := by
      simp only [t, inner_add_right, real_inner_smul_right, huw, huv]; ring
    have hnorm_res := norm_sq_frame_decomp hk x (a * α + ⟪v, w⟫) (b * β + ⟪v, w⟫) t hut
    have hF2 : frobNorm δ ^ 2 = a ^ 2 + b ^ 2 + 2 * ‖v‖ ^ 2 := by
      rw [frobNorm_sq, hδnorm]; ring
    have ha2 : a ^ 2 ≤ frobNorm δ ^ 2 := by linarith [sq_nonneg b, sq_nonneg ‖v‖]
    have hb2 : b ^ 2 ≤ frobNorm δ ^ 2 := by linarith [sq_nonneg a, sq_nonneg ‖v‖]
    have hv2 : 2 * ‖v‖ ^ 2 ≤ frobNorm δ ^ 2 := by linarith [sq_nonneg a, sq_nonneg b]
    have hconv_ab : ((1 - θ) * a + θ * b) ^ 2 ≤ frobNorm δ ^ 2 := by
      have hdiff : (1 - θ) * a ^ 2 + θ * b ^ 2 - ((1 - θ) * a + θ * b) ^ 2 =
          θ * (1 - θ) * (a - b) ^ 2 := by ring
      have hpos : 0 ≤ θ * (1 - θ) * (a - b) ^ 2 :=
        mul_nonneg (mul_nonneg (le_of_lt hθ_pos) (by linarith)) (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 1 - θ by linarith)
      have h3 := mul_le_mul_of_nonneg_left hb2 (le_of_lt hθ_pos)
      linarith
    have hconv_ab2 : (θ * α + (1 - θ) * β) ^ 2 ≤ α ^ 2 + β ^ 2 := by
      have hdiff : (θ ^ 2 + (1 - θ) ^ 2) * (α ^ 2 + β ^ 2) - (θ * α + (1 - θ) * β) ^ 2 =
          (θ * β - (1 - θ) * α) ^ 2 := by ring
      have h1 : (θ * α + (1 - θ) * β) ^ 2 ≤ (θ ^ 2 + (1 - θ) ^ 2) * (α ^ 2 + β ^ 2) := by
        linarith [sq_nonneg (θ * β - (1 - θ) * α)]
      have h2 : θ ^ 2 + (1 - θ) ^ 2 ≤ 1 := by
        have hpos : 0 ≤ 2 * (θ * (1 - θ)) :=
          mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hθ_pos) (by linarith))
        have hEq : (1 : ℝ) - (θ ^ 2 + (1 - θ) ^ 2) = 2 * (θ * (1 - θ)) := by ring
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg (sq_nonneg α) (sq_nonneg β))
      linarith
    have hcs_vw : ⟪v, w⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm v w
      have h1 : |⟪v, w⟫| ≤ |‖v‖ * ‖w‖| := by
        rwa [abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w))]
      simpa [mul_pow] using sq_le_sq.mpr h1
    have ht_sq : ‖t‖ ^ 2 ≤
        2 * ((1 - θ) * a + θ * b) ^ 2 * ‖w‖ ^ 2 + 2 * (θ * α + (1 - θ) * β) ^ 2 * ‖v‖ ^ 2 := by
      have htr : ‖t‖ ≤ |((1 - θ) * a + θ * b)| * ‖w‖ + |θ * α + (1 - θ) * β| * ‖v‖ := by
        calc ‖t‖ ≤ ‖((1 - θ) * a + θ * b) • w‖ + ‖(θ * α + (1 - θ) * β) • v‖ := norm_add_le _ _
          _ = |((1 - θ) * a + θ * b)| * ‖w‖ + |θ * α + (1 - θ) * β| * ‖v‖ := by
            simp [norm_smul, Real.norm_eq_abs]
      have hpow := pow_le_pow_left₀ (norm_nonneg t) htr 2
      have hquad : (|((1 - θ) * a + θ * b)| * ‖w‖ + |θ * α + (1 - θ) * β| * ‖v‖) ^ 2 ≤
          2 * (|((1 - θ) * a + θ * b)| * ‖w‖) ^ 2 + 2 * (|θ * α + (1 - θ) * β| * ‖v‖) ^ 2 := by
        have hdiff :
            2 * (|((1 - θ) * a + θ * b)| * ‖w‖) ^ 2 + 2 * (|θ * α + (1 - θ) * β| * ‖v‖) ^ 2 -
            (|((1 - θ) * a + θ * b)| * ‖w‖ + |θ * α + (1 - θ) * β| * ‖v‖) ^ 2 =
            (|((1 - θ) * a + θ * b)| * ‖w‖ - |θ * α + (1 - θ) * β| * ‖v‖) ^ 2 := by ring
        linarith [sq_nonneg (|((1 - θ) * a + θ * b)| * ‖w‖ - |θ * α + (1 - θ) * β| * ‖v‖)]
      simpa [mul_pow, sq_abs, mul_assoc] using hpow.trans hquad
    have hfinal_sq :
        ‖(a * α + ⟪v, w⟫) • jordanFrame1 x + (b * β + ⟪v, w⟫) • jordanFrame2 x +
          ofHeadTail 0 t‖ ^ 2 ≤ (2 * frobNorm δ * ‖h‖) ^ 2 := by
      rw [hnorm_res, mul_pow, mul_pow, hhnorm]
      have hterm1 : ((a * α + ⟪v, w⟫) ^ 2 + (b * β + ⟪v, w⟫) ^ 2) / 2 ≤
          a ^ 2 * α ^ 2 + b ^ 2 * β ^ 2 + 2 * ⟪v, w⟫ ^ 2 := by
        have hdiff :
            (a ^ 2 * α ^ 2 + b ^ 2 * β ^ 2 + 2 * ⟪v, w⟫ ^ 2) -
            ((a * α + ⟪v, w⟫) ^ 2 + (b * β + ⟪v, w⟫) ^ 2) / 2 =
            ((a * α - ⟪v, w⟫) ^ 2 + (b * β - ⟪v, w⟫) ^ 2) / 2 := by ring
        linarith [sq_nonneg (a * α - ⟪v, w⟫), sq_nonneg (b * β - ⟪v, w⟫)]
      have hterm2 : a ^ 2 * α ^ 2 + b ^ 2 * β ^ 2 ≤ frobNorm δ ^ 2 * (α ^ 2 + β ^ 2) := by
        calc a ^ 2 * α ^ 2 + b ^ 2 * β ^ 2
            ≤ frobNorm δ ^ 2 * α ^ 2 + frobNorm δ ^ 2 * β ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right ha2 (sq_nonneg α))
                (mul_le_mul_of_nonneg_right hb2 (sq_nonneg β))
          _ = frobNorm δ ^ 2 * (α ^ 2 + β ^ 2) := by ring
      have hterm3 : 2 * ⟪v, w⟫ ^ 2 ≤ frobNorm δ ^ 2 * ‖w‖ ^ 2 := by
        calc 2 * ⟪v, w⟫ ^ 2 ≤ (2 * ‖v‖ ^ 2) * ‖w‖ ^ 2 := by
              have := mul_le_mul_of_nonneg_left hcs_vw (by norm_num : (0 : ℝ) ≤ 2)
              linarith
          _ ≤ frobNorm δ ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hv2 (sq_nonneg ‖w‖)
      have hterm4 : 2 * ((1 - θ) * a + θ * b) ^ 2 * ‖w‖ ^ 2 ≤ 2 * frobNorm δ ^ 2 * ‖w‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hconv_ab (sq_nonneg ‖w‖)
        linarith
      have hterm5 : 2 * (θ * α + (1 - θ) * β) ^ 2 * ‖v‖ ^ 2 ≤
          frobNorm δ ^ 2 * (α ^ 2 + β ^ 2) := by
        calc 2 * (θ * α + (1 - θ) * β) ^ 2 * ‖v‖ ^ 2
            = (θ * α + (1 - θ) * β) ^ 2 * (2 * ‖v‖ ^ 2) := by ring
          _ ≤ (α ^ 2 + β ^ 2) * frobNorm δ ^ 2 :=
              mul_le_mul hconv_ab2 hv2 (mul_nonneg (by norm_num) (sq_nonneg ‖v‖))
                (add_nonneg (sq_nonneg α) (sq_nonneg β))
          _ = frobNorm δ ^ 2 * (α ^ 2 + β ^ 2) := mul_comm _ _
      have h2w : 0 ≤ frobNorm δ ^ 2 * ‖w‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have habs := sq_le_sq.mp hfinal_sq
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg δ))
        (norm_nonneg h))] at habs
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have htx : tail x = 0 := Subsingleton.elim _ _
    have hsqx : head (jordanSqrt x) = Real.sqrt (head x) := by
      rw [jordanSqrt_eq_jordanPow_half, head_jordanPow, jordanEig1_eq_head_add_norm_tail,
        jordanEig2_eq_head_sub_norm_tail, htx, norm_zero, add_zero, sub_zero, ← Real.sqrt_eq_rpow]
      ring
    have hTx : ∀ w : LorentzSpace 0, Matrix.toEuclideanLin (sqrtQuadRep x) w = head x • w := by
      intro w
      apply lorentzSpace_ext_head_tail
      · rcases quadRep_apply_head_tail (jordanSqrt x) w with ⟨hh, _⟩
        have hts : tail (jordanSqrt x) = 0 := Subsingleton.elim _ _
        rw [sqrtQuadRep_eq_quadRep_sqrt, hh, norm_sq_eq_head_sq_add_tail_sq, hts, norm_zero,
          inner_zero_left, hsqx, sq, Real.mul_self_sqrt (le_of_lt hx0)]
        simp
      · exact Subsingleton.elim _ _
    have hArw : ∀ w : LorentzSpace 0, Matrix.toEuclideanLin (arwMatrix x) w = head x • w := by
      intro w
      rw [arwMatrix_toEuclideanLin]
      apply lorentzSpace_ext_head_tail
      · simp [inner_eq_head_add_tail, htx, Subsingleton.elim (tail w) 0]
      · exact Subsingleton.elim _ _
    have hAx : ∀ w : LorentzSpace 0,
        Matrix.toEuclideanLin (arwInvMatrix x) w = (head x)⁻¹ • w := by
      intro w
      have h1 : Matrix.toEuclideanLin (arwMatrix x)
          (Matrix.toEuclideanLin (arwInvMatrix x) w) = w := by
        rw [← toEuclideanLin_mul, arwMatrix_mul_arwInv hx, toEuclideanLin_one]
      rw [hArw] at h1
      have := congrArg ((head x)⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hx0)] using this
    have hz_eq : z = (head x)⁻¹ • δ := by
      have h1 : Matrix.toEuclideanLin (sqrtQuadRep x) z = δ := by
        rw [← toEuclideanLin_mul, sqrtQuadRep_mul_inv hx, toEuclideanLin_one]
      rw [hTx] at h1
      have := congrArg ((head x)⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hx0)] using this
    have hjmul : jordanMul z (head x • h) = head δ • h := by
      rw [hz_eq]
      apply lorentzSpace_ext_head_tail
      · simp [inner_eq_head_add_tail, Subsingleton.elim (tail h) 0]
        field_simp [ne_of_gt hx0]
      · exact Subsingleton.elim _ _
    rw [hTx h, hjmul, hAx, hTx, smul_smul, smul_smul]
    have hc : head x * (head x)⁻¹ * head δ = head δ := by field_simp [ne_of_gt hx0]
    rw [hc, norm_smul, Real.norm_eq_abs]
    have hδ_norm : |head δ| ≤ frobNorm δ := by
      have hsq : |head δ| ^ 2 = ‖δ‖ ^ 2 := by
        rw [sq_abs, norm_sq_eq_head_sq_add_tail_sq, Subsingleton.elim (tail δ) 0, norm_zero]; ring
      have heq : |head δ| = ‖δ‖ := by nlinarith [abs_nonneg (head δ), norm_nonneg δ]
      rw [heq, frobNorm_eq_sqrt_two_mul_norm]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [norm_nonneg δ]
    nlinarith [norm_nonneg h, frobNorm_nonneg δ]

/-- Exact derivative of `t ↦ jordanInv ((1 - t) • u + t • v)`: equals `-Q_{w(t)⁻¹} (v - u)`. -/
private theorem hasDerivAt_jordanInv_segment {k : ℕ} {u v : LorentzSpace k}
    (hu : u ∈ lorentzConeInterior k) (hv : v ∈ lorentzConeInterior k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let w : ℝ → LorentzSpace k := fun s ↦ (1 - s) • u + s • v
    HasDerivAt (fun s ↦ jordanInv (w s))
      (-Matrix.toEuclideanLin (quadRep (jordanInv (w t))) (v - u)) t := by
  intro w
  have hw_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, w s ∈ lorentzConeInterior k := by
    intro s hs
    rw [mem_lorentzConeInterior_iff]
    have h1 : ‖tail u‖ < head u := mem_lorentzConeInterior_iff.mp hu
    have h2 : ‖tail v‖ < head v := mem_lorentzConeInterior_iff.mp hv
    have ht_le : ‖tail (w s)‖ ≤ (1 - s) * ‖tail u‖ + s * ‖tail v‖ := by
      simp only [w, tail_add, tail_smul]
      calc ‖(1 - s) • tail u + s • tail v‖
          ≤ ‖(1 - s) • tail u‖ + ‖s • tail v‖ := norm_add_le _ _
        _ = (1 - s) * ‖tail u‖ + s * ‖tail v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
    simp only [w] at ht_le
    simp only [w, head_add, head_smul]
    by_cases hs0 : s = 0
    · subst hs0; simp [h1]
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hle1 : (1 - s) * ‖tail u‖ ≤ (1 - s) * head u :=
        mul_le_mul_of_nonneg_left (le_of_lt h1) (by linarith [hs.2])
      have hlt2 : s * ‖tail v‖ < s * head v := mul_lt_mul_of_pos_left h2 hspos
      linarith
  have hwt : w t ∈ lorentzConeInterior k := hw_mem t ht
  have hqt : 0 < lorentzForm (w t) := lorentzForm_pos_of_mem_interior hwt
  let J : LorentzSpace k → LorentzSpace k := fun x ↦ ofHeadTail (head x) (-tail x)
  have hJ_lin : ∀ x y : LorentzSpace k, J (x + y) = J x + J y := by
    intro x y
    apply lorentzSpace_ext_head_tail
    · simp [J]
    · simp [J]; abel
  have hJ_smul : ∀ (c : ℝ) (x : LorentzSpace k), J (c • x) = c • J x := by
    intro c x; apply lorentzSpace_ext_head_tail <;> simp [J, smul_neg]
  have hJ_eq : ∀ s : ℝ, J (w s) = (1 - s) • J u + s • J v := by
    intro s; simp only [w, hJ_lin, hJ_smul]
  have hq_cont : Continuous (fun s ↦ lorentzForm (w s)) := by
    have hw_cont : Continuous w :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hq_eq : (fun s ↦ lorentzForm (w s)) = fun s ↦ head (w s) ^ 2 - ‖tail (w s)‖ ^ 2 :=
      funext fun s ↦ lorentzForm_eq_head_sq_sub_tail_sq (w s)
    rw [hq_eq]
    exact ((continuous_head.comp hw_cont).pow 2).sub
      (((continuous_tail.comp hw_cont).norm).pow 2)
  have hev : (fun s ↦ jordanInv (w s)) =ᶠ[𝓝 t]
      (fun s ↦ (lorentzForm (w s))⁻¹ • J (w s)) := by
    have hopen : IsOpen {s : ℝ | 0 < lorentzForm (w s)} := isOpen_lt continuous_const hq_cont
    filter_upwards [hopen.mem_nhds hqt] with s hs
    exact jordanInv_eq_closed_form (ne_of_gt hs)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd_head : HasDerivAt (fun s ↦ head (w s)) (head v - head u) t := by
    have h1 : (fun s ↦ head (w s)) = fun s ↦ (1 - s) * head u + s * head v := by
      ext s; simp [w]
    rw [h1]
    have := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const (head u)).add
      ((hasDerivAt_id' t).mul_const (head v))
    convert this using 1; ring
  have hd_tail : HasDerivAt (fun s ↦ tail (w s)) (tail v - tail u) t := by
    have h1 : (fun s ↦ tail (w s)) = fun s ↦ (1 - s) • tail u + s • tail v := by
      ext s; simp [w]
    rw [h1]
    have := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const (tail u)).add
      ((hasDerivAt_id' t).smul_const (tail v))
    convert this using 1
    simp [sub_eq_add_neg, add_comm]
  have hd_q : HasDerivAt (fun s ↦ lorentzForm (w s))
      (2 * (head (w t) * (head v - head u) - ⟪tail (w t), tail v - tail u⟫)) t := by
    have hq_rw : (fun s ↦ lorentzForm (w s)) =
        fun s ↦ head (w s) ^ 2 - ⟪tail (w s), tail (w s)⟫ := by
      ext s; rw [lorentzForm_eq_head_sq_sub_tail_sq, real_inner_self_eq_norm_sq]
    rw [hq_rw]
    have h1 := hd_head.pow 2
    have h2 := hd_tail.inner ℝ hd_tail
    convert h1.sub h2 using 1
    rw [real_inner_comm (tail v - tail u) (tail (w t))]
    ring
  have hd_invq : HasDerivAt (fun s ↦ (lorentzForm (w s))⁻¹)
      (-(2 * (head (w t) * (head v - head u) - ⟪tail (w t), tail v - tail u⟫)) /
        lorentzForm (w t) ^ 2) t :=
    hd_q.inv (ne_of_gt hqt)
  have hd_J : HasDerivAt (fun s ↦ J (w s)) (J v - J u) t := by
    have h1 : (fun s ↦ J (w s)) = fun s ↦ (1 - s) • J u + s • J v := funext hJ_eq
    rw [h1]
    have := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const (J u)).add
      ((hasDerivAt_id' t).smul_const (J v))
    convert this using 1
    simp [sub_eq_add_neg, add_comm]
  have hprod := hd_invq.smul hd_J
  convert hprod using 1
  set z := w t
  set d := v - u
  have hJd : J v - J u = J d := by
    apply lorentzSpace_ext_head_tail <;> simp [J, d, sub_eq_add_neg, add_comm]
  rw [hJd]
  have hinv_z : jordanInv z = (lorentzForm z)⁻¹ • J z :=
    jordanInv_eq_closed_form (ne_of_gt hqt)
  rcases quadRep_apply_head_tail (jordanInv z) d with ⟨hhQ, htQ⟩
  have hnz : ‖jordanInv z‖ ^ 2 = ‖z‖ ^ 2 / lorentzForm z ^ 2 := by
    rw [hinv_z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      norm_sq_eq_head_sq_add_tail_sq (J z), norm_sq_eq_head_sq_add_tail_sq z]
    simp [J, div_eq_inv_mul]
  have hqz : lorentzForm (jordanInv z) = (lorentzForm z)⁻¹ := by
    rw [hinv_z, lorentzForm_eq_head_sq_sub_tail_sq, head_smul, tail_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_sub]
    simp only [J, head_ofHeadTail, tail_ofHeadTail, norm_neg]
    rw [← lorentzForm_eq_head_sq_sub_tail_sq z]
    field_simp [ne_of_gt hqt]
  apply lorentzSpace_ext_head_tail
  · rw [head_neg, hhQ, hnz]
    simp only [hinv_z, head_smul, tail_smul, J, head_ofHeadTail, tail_ofHeadTail,
      real_inner_smul_left, inner_neg_left, head_add, d, head_sub, tail_sub]
    rw [norm_sq_eq_head_sq_add_tail_sq z]
    rw [lorentzForm_eq_head_sq_sub_tail_sq z] at hqt ⊢
    field_simp [ne_of_gt hqt]
    ring
  · rw [tail_neg, htQ, hqz]
    simp only [hinv_z, head_smul, tail_smul, J, head_ofHeadTail, tail_ofHeadTail,
      real_inner_smul_left, inner_neg_left, tail_add, d, head_sub, tail_sub,
      smul_neg, smul_smul]
    have hqne : lorentzForm z ≠ 0 := ne_of_gt hqt
    rw [neg_add, neg_neg, add_comm]
    congr 1
    rw [← neg_smul]
    congr 1
    field_simp [hqne]
    ring

/-- Single-block inverse Lipschitz inequality:
`‖u⁻¹ - v⁻¹‖_F ≤ ‖u⁻¹‖₂ · ‖v⁻¹‖₂ · ‖u - v‖_F` for all `u, v ∈ int ℒ^{k+1}`.
This rigorously replaces the non-associative intermediate step in `main.tex:633`. -/
theorem frobNorm_jordanInv_sub_le {k : ℕ} {u v : LorentzSpace k}
    (hu : u ∈ lorentzConeInterior k) (hv : v ∈ lorentzConeInterior k) :
    frobNorm (jordanInv u - jordanInv v) ≤
      specNorm (jordanInv u) * specNorm (jordanInv v) * frobNorm (u - v) := by
  have ⟨_, ha⟩ := (proposition_lorentzCone_interior_iff u).mp (by rwa [interior_lorentzCone])
  have ⟨_, hb⟩ := (proposition_lorentzCone_interior_iff v).mp (by rwa [interior_lorentzCone])
  set a := jordanEig2 u
  set b := jordanEig2 v
  let w : ℝ → LorentzSpace k := fun t ↦ (1 - t) • u + t • v
  let f : ℝ → LorentzSpace k := fun t ↦ jordanInv (w t) - jordanInv u
  let B : ℝ → ℝ := fun t ↦ ‖v - u‖ * (t / (a * ((1 - t) * a + t * b)))
  let B' : ℝ → ℝ := fun t ↦ ‖v - u‖ / ((1 - t) * a + t * b) ^ 2
  have hlin_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - t) * a + t * b := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa using ha
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [ht.2, ha, hb]
  have hlin_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * a + t * b ≤ jordanEig2 (w t) := by
    intro t ht
    simp only [jordanEig2_eq_head_sub_norm_tail, w, head_add, head_smul, tail_add, tail_smul, a, b]
    have ht_le : ‖(1 - t) • tail u + t • tail v‖ ≤ (1 - t) * ‖tail u‖ + t * ‖tail v‖ := by
      calc ‖(1 - t) • tail u + t • tail v‖
          ≤ ‖(1 - t) • tail u‖ + ‖t • tail v‖ := norm_add_le _ _
        _ = (1 - t) * ‖tail u‖ + t * ‖tail v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
    linarith
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (-Matrix.toEuclideanLin (quadRep (jordanInv (w t))) (v - u)) t := by
    intro t ht
    exact (hasDerivAt_jordanInv_segment hu hv ht).sub_const (jordanInv u)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  have hB_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t := by
    intro t ht
    have hd_den : HasDerivAt (fun s ↦ a * ((1 - s) * a + s * b)) (a * (b - a)) t := by
      have h1 : HasDerivAt (fun s ↦ (1 - s) * a + s * b) (b - a) t := by
        have := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const a).add
          ((hasDerivAt_id' t).mul_const b)
        convert this using 1; ring
      exact h1.const_mul a
    have hden_ne : a * ((1 - t) * a + t * b) ≠ 0 :=
      ne_of_gt (mul_pos ha (hlin_pos t ht))
    have hq := ((hasDerivAt_id' t).div hd_den hden_ne).const_mul ‖v - u‖
    convert hq using 1
    dsimp only [B']
    field_simp [ne_of_gt ha, ne_of_gt (hlin_pos t ht)]
    ring
  have hB_cont : ContinuousOn B (Set.Icc 0 1) :=
    fun t ht ↦ (hB_deriv t ht).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖-Matrix.toEuclideanLin (quadRep (jordanInv (w t))) (v - u)‖ ≤ B' t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    have hwt : w t ∈ lorentzConeInterior k := by
      rw [← interior_lorentzCone, proposition_lorentzCone_interior_iff]
      have h2 := lt_of_lt_of_le (hlin_pos t ht') (hlin_le t ht')
      exact ⟨lt_of_lt_of_le h2 (jordanEig2_le_jordanEig1 _), h2⟩
    rw [norm_neg]
    calc ‖Matrix.toEuclideanLin (quadRep (jordanInv (w t))) (v - u)‖
        ≤ matOpNorm (quadRep (jordanInv (w t))) * ‖v - u‖ := norm_toEuclideanLin_le _ _
      _ = (jordanEig2 (w t))⁻¹ ^ 2 * ‖v - u‖ := by
        rw [matOpNorm_quadRep (jordanInv_mem_interior hwt), specNorm_jordanInv hwt]
      _ ≤ ((1 - t) * a + t * b)⁻¹ ^ 2 * ‖v - u‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact pow_le_pow_left₀
          (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le (hlin_pos t ht') (hlin_le t ht'))))
          (inv_anti₀ (hlin_pos t ht') (hlin_le t ht')) 2
      _ = B' t := by dsimp only [B']; rw [inv_pow, div_eq_inv_mul, mul_comm]
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hf_cont
    (fun t ht ↦ (hf_deriv t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
    (by simp [f, B, w]) hB_cont
    (fun t ht ↦ (hB_deriv t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
    hbound (x := 1) ⟨by norm_num, le_rfl⟩
  have hf1 : ‖f 1‖ = ‖jordanInv u - jordanInv v‖ := by
    simp only [f, w, sub_self, zero_smul, one_smul, zero_add]
    exact norm_sub_rev _ _
  have hB1 : B 1 = specNorm (jordanInv u) * specNorm (jordanInv v) * ‖u - v‖ := by
    simp only [B, sub_self, zero_mul, one_mul, zero_add, specNorm_jordanInv hu,
      specNorm_jordanInv hv, a, b, norm_sub_rev v u]
    field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [hf1, hB1] at hle
  rw [frobNorm_eq_sqrt_two_mul_norm, frobNorm_eq_sqrt_two_mul_norm]
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Counterexample showing the intermediate Jordan identity in `main.tex:633`,
`u⁻¹ - v⁻¹ = u⁻¹ ∘ (e - u ∘ v⁻¹)`, is false due to non-associativity of the Jordan product. -/
theorem counterexample_jordan_nonassoc_inv :
    ∃ (u v : LorentzSpace 2), u ∈ lorentzConeInterior 2 ∧ v ∈ lorentzConeInterior 2 ∧
      jordanInv u - jordanInv v ≠
        jordanMul (jordanInv u) (jordanUnit 2 - jordanMul u (jordanInv v)) := by
  let u : LorentzSpace 2 := ofHeadTail 1 (WithLp.toLp 2 ![1 / 2, 0])
  let v : LorentzSpace 2 := ofHeadTail 1 (WithLp.toLp 2 ![0, 1 / 2])
  have htu : ‖tail u‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Fin.sum_univ_two]
  have htv : ‖tail v‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_two]
  have hu : u ∈ lorentzConeInterior 2 := by
    rw [mem_lorentzConeInterior_iff, htu]; simp [u]; norm_num
  have hv : v ∈ lorentzConeInterior 2 := by
    rw [mem_lorentzConeInterior_iff, htv]; simp [v]; norm_num
  refine ⟨u, v, hu, hv, ?_⟩
  intro heq
  have hqu : lorentzForm u = 3 / 4 := by
    rw [lorentzForm_eq_head_sq_sub_tail_sq, htu]; simp [u]; norm_num
  have hqv : lorentzForm v = 3 / 4 := by
    rw [lorentzForm_eq_head_sq_sub_tail_sq, htv]; simp [v]; norm_num
  have hiu : jordanInv u = (4 / 3 : ℝ) • ofHeadTail 1 (-tail u) := by
    rw [jordanInv_eq_closed_form (by rw [hqu]; norm_num), hqu]
    simp [u]
  have hiv : jordanInv v = (4 / 3 : ℝ) • ofHeadTail 1 (-tail v) := by
    rw [jordanInv_eq_closed_form (by rw [hqv]; norm_num), hqv]
    simp [v]
  have hcoord := congrArg (fun z : LorentzSpace 2 ↦ (tail z).ofLp 1) heq
  rw [hiu, hiv] at hcoord
  simp only [tail_sub, tail_smul, tail_jordanMul, tail_ofHeadTail, tail_jordanUnit,
    head_sub, head_smul, head_jordanMul, head_ofHeadTail, head_jordanUnit,
    inner_eq_head_add_tail, inner_neg_right, real_inner_smul_right,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    smul_eq_mul, u, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hcoord
  norm_num at hcoord

end Papers.arxiv_1908_06720
