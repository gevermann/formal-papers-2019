module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuohui Zhang, "Intertwining Operator for
   $Sp(4,\mathbb{R})$ and Orthogonal Polynomials", arXiv:1909.01510 (arXiv:1909.01510v1),
   https://arxiv.org/abs/1909.01510v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1909_01510.Structure
public import Papers.arxiv_1909_01510.WignerJacobi

/-!
# Noncompact Root Basis and Adjoint $U(2)$-Action on $\mathfrak{p}_{\mathbb{C}}^\pm$

This module formalizes Subsection 5.1 (`Sp4.tex` lines 858–913) and the adjoint $U(2)$-action on
$\mathfrak{p}_{\mathbb{C}}^\pm$ (`Sp4.tex` lines 940–943) from Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`):

1. **Normalized noncompact root vectors `sp4NoncompactU`** (`Sp4.tex` lines 862–866, Table 1),
   their Lie algebra Iwasawa decompositions (–),
   compact Cartan weights (–), and compact ladder brackets
   (`Sp4.tex` lines 888–894).
2. **Adjoint $U(2)$-action on $\mathfrak{p}_{\mathbb{C}}^\pm$**
   (`spConjAd_embedK_inv_sp4NoncompactU`, `Sp4.tex` line 942):
   $\mathrm{Ad}(k^{-1}) u_\beta = \sum_\nu W^{(1,\pm 1)}_{m_\beta, m_\nu}(k) u_\nu$.
-/

public noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset Matrix LieAlgebra
open scoped Nat

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Normalized Noncompact Root Basis and Lie Algebra Iwasawa Decomposition -/

private lemma sp4V_2b1b2_eq :
    sp4V_2b1b2 = (1 / 2 : ℂ) • (spRealToComplex sp4H1 +
      I • (spRealToComplex sp4X_2a1a2 + spRealToComplex sp4Xm_2a1a2)) := rfl

private lemma sp4V_m2b1b2_eq :
    sp4V_m2b1b2 = (1 / 2 : ℂ) • (spRealToComplex sp4H1 -
      I • (spRealToComplex sp4X_2a1a2 + spRealToComplex sp4Xm_2a1a2)) := rfl

private lemma sp4V_b2_eq :
    sp4V_b2 = (1 / 2 : ℂ) • (spRealToComplex sp4H2 +
      I • (spRealToComplex sp4X_a2 + spRealToComplex sp4Xm_a2)) := rfl

private lemma sp4V_mb2_eq :
    sp4V_mb2 = (1 / 2 : ℂ) • (spRealToComplex sp4H2 -
      I • (spRealToComplex sp4X_a2 + spRealToComplex sp4Xm_a2)) := rfl

private lemma sp4V_b1b2_eq :
    sp4V_b1b2 = (1 / 2 : ℂ) • ((spRealToComplex sp4X_a1a2 + spRealToComplex sp4Xm_a1a2) -
      I • (spRealToComplex sp4X_a1 + spRealToComplex sp4Xm_a1)) := rfl

private lemma sp4V_mb1b2_eq :
    sp4V_mb1b2 = (1 / 2 : ℂ) • ((spRealToComplex sp4X_a1a2 + spRealToComplex sp4Xm_a1a2) +
      I • (spRealToComplex sp4X_a1 + spRealToComplex sp4Xm_a1)) := rfl

private lemma sp4TC_eq (t₁ t₂ : ℂ) :
    sp4TC t₁ t₂ = t₁ • spRealToComplex (sp4U 0 + sp4U 3) +
      t₂ • spRealToComplex (sp4U 0 - sp4U 3) := rfl

/-- Normalized noncompact root vectors $u_\beta \in \mathfrak{p}_{\mathbb{C}}$ indexed by the
compact weight pair $(n_\beta, m_\beta) \in \{-1, 1\} \times \{-1, 0, 1\}$ (`Sp4.tex` lines
862–866 and Table 1, ), and $0$ outside noncompact weights. -/
def sp4NoncompactU (nβ mβ : ℤ) : sp4C :=
  if nβ = 1 then
    if mβ = 1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_2b1b2
    else if mβ = 0 then sp4V_b1b2
    else if mβ = -1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_b2
    else 0
  else if nβ = -1 then
    if mβ = 1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_mb2
    else if mβ = 0 then sp4V_mb1b2
    else if mβ = -1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_m2b1b2
    else 0
  else 0

/-- Definitional expansion of `sp4NoncompactU`. -/
theorem sp4NoncompactU_def (nβ mβ : ℤ) :
    sp4NoncompactU nβ mβ =
      if nβ = 1 then
        if mβ = 1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_2b1b2
        else if mβ = 0 then sp4V_b1b2
        else if mβ = -1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_b2
        else 0
      else if nβ = -1 then
        if mβ = 1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_mb2
        else if mβ = 0 then sp4V_mb1b2
        else if mβ = -1 then ((Real.sqrt 2 : ℂ) * I) • sp4V_m2b1b2
        else 0
      else 0 := (rfl)

/-- Each normalized vector $u_\beta$ lies in the $(-1)$-eigenspace $\mathfrak{p}_{\mathbb{C}}$
of the Cartan involution on $\mathfrak{sp}(4,\mathbb{C})$. -/
theorem sp4NoncompactU_cartanInv (nβ mβ : ℤ) :
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ (sp4NoncompactU nβ mβ) =
      -sp4NoncompactU nβ mβ := by
  have h := sp4_cartanInv_eigenspaces
  rw [sp4NoncompactU_def]
  split_ifs <;>
    simp [map_smul, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]

private lemma sp4NoncompactU_eq_zero_of_not_mem {nβ mβ : ℤ}
    (h : ¬((nβ = -1 ∨ nβ = 1) ∧ (mβ = -1 ∨ mβ = 0 ∨ mβ = 1))) :
    sp4NoncompactU nβ mβ = 0 := by
  rw [sp4NoncompactU_def]
  split_ifs <;> first | rfl | exfalso; apply h; constructor <;> omega

@[local simp] private lemma inv_two_re : ((2 : ℂ)⁻¹).re = 2⁻¹ := by norm_num
@[local simp] private lemma inv_two_im : ((2 : ℂ)⁻¹).im = 0 := by norm_num

private lemma mat4C_mul_apply (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (a b : Fin 2 ⊕ Fin 2) :
    (A * B) a b = A a (.inl 0) * B (.inl 0) b + A a (.inl 1) * B (.inl 1) b +
      A a (.inr 0) * B (.inr 0) b + A a (.inr 1) * B (.inr 1) b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]

private def uMat (nβ mβ : ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let c : ℂ := (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)
  let h : ℂ := (2 : ℂ)⁻¹
  match nβ, mβ with
  | 1, 1 => Matrix.fromBlocks (Matrix.of ![![c * I, 0], ![0, 0]]) (Matrix.of ![![-c, 0], ![0, 0]])
      (Matrix.of ![![-c, 0], ![0, 0]]) (Matrix.of ![![-c * I, 0], ![0, 0]])
  | 1, 0 => Matrix.fromBlocks (Matrix.of ![![0, -h * I], ![-h * I, 0]])
      (Matrix.of ![![0, h], ![h, 0]]) (Matrix.of ![![0, h], ![h, 0]])
      (Matrix.of ![![0, h * I], ![h * I, 0]])
  | 1, -1 => Matrix.fromBlocks (Matrix.of ![![0, 0], ![0, c * I]]) (Matrix.of ![![0, 0], ![0, -c]])
      (Matrix.of ![![0, 0], ![0, -c]]) (Matrix.of ![![0, 0], ![0, -c * I]])
  | -1, 1 => Matrix.fromBlocks (Matrix.of ![![0, 0], ![0, c * I]]) (Matrix.of ![![0, 0], ![0, c]])
      (Matrix.of ![![0, 0], ![0, c]]) (Matrix.of ![![0, 0], ![0, -c * I]])
  | -1, 0 => Matrix.fromBlocks (Matrix.of ![![0, h * I], ![h * I, 0]])
      (Matrix.of ![![0, h], ![h, 0]]) (Matrix.of ![![0, h], ![h, 0]])
      (Matrix.of ![![0, -h * I], ![-h * I, 0]])
  | -1, -1 => Matrix.fromBlocks (Matrix.of ![![c * I, 0], ![0, 0]]) (Matrix.of ![![c, 0], ![0, 0]])
      (Matrix.of ![![c, 0], ![0, 0]]) (Matrix.of ![![-c * I, 0], ![0, 0]])
  | _, _ => 0

private lemma coe_sp4NoncompactU_uMat_neg {mβ : ℤ} (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    (sp4NoncompactU (-1) mβ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = uMat (-1) mβ := by
  rcases hmβ with rfl | rfl | rfl
  · change (((Real.sqrt 2 : ℂ) * I) • sp4V_m2b1b2).1 = uMat (-1) (-1); rw [sp4V_m2b1b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      apply Complex.ext <;> simp [uMat] <;> ring
  · change sp4V_mb1b2.1 = uMat (-1) 0; rw [sp4V_mb1b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      apply Complex.ext <;> simp [uMat]
  · change (((Real.sqrt 2 : ℂ) * I) • sp4V_mb2).1 = uMat (-1) 1; rw [sp4V_mb2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      apply Complex.ext <;> simp [uMat] <;> ring

private lemma coe_sp4NoncompactU_uMat_pos {mβ : ℤ} (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    (sp4NoncompactU 1 mβ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = uMat 1 mβ := by
  rcases hmβ with rfl | rfl | rfl
  · change (((Real.sqrt 2 : ℂ) * I) • sp4V_b2).1 = uMat 1 (-1); rw [sp4V_b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      apply Complex.ext <;> simp [uMat] <;> ring
  · change sp4V_b1b2.1 = uMat 1 0; rw [sp4V_b1b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      apply Complex.ext <;> simp [uMat]
  · change (((Real.sqrt 2 : ℂ) * I) • sp4V_2b1b2).1 = uMat 1 1; rw [sp4V_2b1b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      apply Complex.ext <;> simp [uMat] <;> ring

private lemma coe_sp4NoncompactU_uMat (nβ mβ : ℤ) :
    (sp4NoncompactU nβ mβ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = uMat nβ mβ := by
  by_cases hmem : (nβ = -1 ∨ nβ = 1) ∧ (mβ = -1 ∨ mβ = 0 ∨ mβ = 1)
  · rcases hmem with ⟨rfl | rfl, hmβ⟩
    · exact coe_sp4NoncompactU_uMat_neg hmβ
    · exact coe_sp4NoncompactU_uMat_pos hmβ
  · rw [sp4NoncompactU_eq_zero_of_not_mem hmem]
    have hu0 : uMat nβ mβ = 0 := by
      unfold uMat; split <;> first | rfl | (exfalso; omega)
    rw [hu0]; rfl

/-- Lie algebra Iwasawa decomposition of $u_{\pm(2\beta_1+\beta_2)}$ (,
`Sp4.tex` line 875): $u_{\pm(2\beta_1+\beta_2)} =
\frac{1}{\sqrt{2}}(\pm(U_0 + U_3) + i H_1 \mp 2 X_{2\alpha_1+\alpha_2})$. -/
theorem sp4NoncompactU_iwasawa_2b1b2 {s : ℤ} (hs : s = 1 ∨ s = -1) :
    sp4NoncompactU s s =
      (1 / (Real.sqrt 2 : ℂ)) •
        ((s : ℂ) • spRealToComplex (sp4U 0 + sp4U 3) +
          I • spRealToComplex sp4H1 -
          (2 * (s : ℂ)) • spRealToComplex sp4X_2a1a2) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hrel := congrArg spRealToComplex sp4U_basis_relations.1
  rw [map_sub] at hrel
  rcases hs with rfl | rfl <;>
  · rw [sp4NoncompactU_def]
    simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide]
    (try rw [sp4V_2b1b2_eq]); (try rw [sp4V_m2b1b2_eq])
    apply Subtype.ext
    ext i j
    have hij := congrArg (fun X : sp4C ↦ (X : Matrix _ _ ℂ) i j) hrel
    simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, SetLike.val_smul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_one, Int.cast_neg] at hij ⊢
    rw [hij]
    field_simp [h2ne]
    ring_nf
    rw [hsq2, I_sq]
    ring

/-- Lie algebra Iwasawa decomposition of $u_{\pm\beta_2}$ (,
`Sp4.tex` line 876):
$u_{\pm\beta_2} = \frac{1}{\sqrt{2}}(\pm(U_0 - U_3) + i H_2 \mp 2 X_{\alpha_2})$. -/
theorem sp4NoncompactU_iwasawa_b2 {s : ℤ} (hs : s = 1 ∨ s = -1) :
    sp4NoncompactU s (-s) =
      (1 / (Real.sqrt 2 : ℂ)) •
        ((s : ℂ) • spRealToComplex (sp4U 0 - sp4U 3) +
          I • spRealToComplex sp4H2 -
          (2 * (s : ℂ)) • spRealToComplex sp4X_a2) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hrel : spRealToComplex (sp4U 0 - sp4U 3) =
      spRealToComplex sp4X_a2 - spRealToComplex sp4Xm_a2 := by
    simpa only [map_sub] using congrArg spRealToComplex sp4U_basis_relations.2.2.2
  rcases hs with rfl | rfl <;>
  · rw [sp4NoncompactU_def]
    simp only [Int.reduceNeg, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide]
    (try rw [sp4V_b2_eq]); (try rw [sp4V_mb2_eq])
    apply Subtype.ext
    ext i j
    have hij := congrArg (fun X : sp4C ↦ (X : Matrix _ _ ℂ) i j) hrel
    simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, SetLike.val_smul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_one, Int.cast_neg] at hij ⊢
    rw [hij]
    field_simp [h2ne]
    ring_nf
    rw [hsq2, I_sq]
    ring

/-- Lie algebra Iwasawa decomposition of $u_{\pm(\beta_1+\beta_2)}$ (,
`Sp4.tex` line 877):
$u_{\pm(\beta_1+\beta_2)} = -(U_1 \mp i U_2) + X_{\alpha_1+\alpha_2} \mp i X_{\alpha_1}$. -/
theorem sp4NoncompactU_iwasawa_b1b2 {s : ℤ} (hs : s = 1 ∨ s = -1) :
    sp4NoncompactU s 0 =
      -(spRealToComplex (sp4U 1) - ((s : ℂ) * I) • spRealToComplex (sp4U 2)) +
        spRealToComplex sp4X_a1a2 - ((s : ℂ) * I) • spRealToComplex sp4X_a1 := by
  have hrel1 : spRealToComplex (sp4U 1) + spRealToComplex (sp4U 1) =
      spRealToComplex sp4X_a1a2 - spRealToComplex sp4Xm_a1a2 := by
    have h := sp4U_basis_relations.2.1
    rw [two_smul ℝ] at h
    simpa only [map_add, map_sub] using congrArg spRealToComplex h
  have hrel2 : spRealToComplex (sp4U 2) + spRealToComplex (sp4U 2) =
      spRealToComplex sp4X_a1 - spRealToComplex sp4Xm_a1 := by
    have h := sp4U_basis_relations.2.2.1
    rw [two_smul ℝ] at h
    simpa only [map_add, map_sub] using congrArg spRealToComplex h
  rcases hs with rfl | rfl
  · rw [sp4NoncompactU_def]
    simp only [↓reduceIte, show (0 : ℤ) ≠ 1 by decide]
    rw [sp4V_b1b2_eq]
    apply Subtype.ext
    ext i j
    have h1 := congrArg (fun X : sp4C ↦ (X : Matrix _ _ ℂ) i j) hrel1
    have h2 := congrArg (fun X : sp4C ↦ (X : Matrix _ _ ℂ) i j) hrel2
    simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, NegMemClass.coe_neg,
      SetLike.val_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_one] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * h1 - (I / 2) * h2
  · rw [sp4NoncompactU_def]
    simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide]
    rw [sp4V_mb1b2_eq]
    apply Subtype.ext
    ext i j
    have h1 := congrArg (fun X : sp4C ↦ (X : Matrix _ _ ℂ) i j) hrel1
    have h2 := congrArg (fun X : sp4C ↦ (X : Matrix _ _ ℂ) i j) hrel2
    simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, NegMemClass.coe_neg,
      SetLike.val_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_neg, Int.cast_one] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * h1 + (I / 2) * h2

/-- Compact Cartan weight identity $\mathrm{ad}(U_3) u_\beta = i m_\beta u_\beta$
(`\`label{Sp4M}` and Table 1, `Sp4.tex` lines 899–912). -/
theorem sp4NoncompactU_cartan_U3 (nβ mβ : ℤ) :
    ⁅spRealToComplex (sp4U 3), sp4NoncompactU nβ mβ⁆ =
      (I * (mβ : ℂ)) • sp4NoncompactU nβ mβ := by
  have hU3 : spRealToComplex (sp4U 3) = sp4TC (1 / 2) (-1 / 2) := by
    rw [sp4TC_eq, map_add, map_sub]
    apply Subtype.ext; ext i j
    simp [AddMemClass.coe_add, AddSubgroupClass.coe_sub, smul_eq_mul]; ring
  have hb := sp4V_brackets (1 / 2) (-1 / 2)
  by_cases hmem : (nβ = -1 ∨ nβ = 1) ∧ (mβ = -1 ∨ mβ = 0 ∨ mβ = 1)
  · rcases hmem with ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
    · rw [hU3, sp4NoncompactU_def]
      simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide,
        show (0 : ℤ) ≠ 1 by decide, lie_smul, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
        hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, sp4Beta1_apply, sp4Beta2_apply,
        smul_smul]
      congr 1; push_cast; ring
  · rw [sp4NoncompactU_eq_zero_of_not_mem hmem, lie_zero, smul_zero]

/-- Compact Cartan weight identity $\mathrm{ad}(U_0) u_\beta = i n_\beta u_\beta$
(`\`label{Sp4N}` and Table 1, `Sp4.tex` lines 900–912). -/
theorem sp4NoncompactU_cartan_U0 (nβ mβ : ℤ) :
    ⁅spRealToComplex (sp4U 0), sp4NoncompactU nβ mβ⁆ =
      (I * (nβ : ℂ)) • sp4NoncompactU nβ mβ := by
  have hU0 : spRealToComplex (sp4U 0) = sp4TC (1 / 2) (1 / 2) := by
    rw [sp4TC_eq, map_add, map_sub]
    apply Subtype.ext; ext i j
    simp [AddMemClass.coe_add, AddSubgroupClass.coe_sub, smul_eq_mul]; ring
  have hb := sp4V_brackets (1 / 2) (1 / 2)
  by_cases hmem : (nβ = -1 ∨ nβ = 1) ∧ (mβ = -1 ∨ mβ = 0 ∨ mβ = 1)
  · rcases hmem with ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
    · rw [hU0, sp4NoncompactU_def]
      simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide,
        show (0 : ℤ) ≠ 1 by decide, lie_smul, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
        hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, sp4Beta1_apply, sp4Beta2_apply,
        smul_smul]
      congr 1; push_cast; ring
  · rw [sp4NoncompactU_eq_zero_of_not_mem hmem, lie_zero, smul_zero]

private lemma sp4C_lie_ext (X Y Z : sp4C)
    (h : ∀ a b : Fin 2 ⊕ Fin 2, (X.1 * Y.1 - Y.1 * X.1) a b = Z.1 a b) :
    ⁅X, Y⁆ = Z :=
  Subtype.ext (Matrix.ext h)

private lemma sp4U_complex_val_one :
    (spRealToComplex (sp4U 1)).1 =
      (1 / 2 : ℂ) • ((spRealToComplex sp4X_a1a2).1 - (spRealToComplex sp4Xm_a1a2).1) := by
  have h0 := sp4U_basis_relations.2.1
  rw [two_smul ℝ] at h0
  have h := congrArg (fun X : sp4C ↦ X.1) (congrArg spRealToComplex h0)
  rw [map_add, map_sub] at h
  ext i j
  have hij := congrArg (fun M : Matrix _ _ ℂ ↦ M i j) h
  simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination (1 / 2 : ℂ) * hij

private lemma sp4U_complex_val_two :
    (spRealToComplex (sp4U 2)).1 =
      (1 / 2 : ℂ) • ((spRealToComplex sp4X_a1).1 - (spRealToComplex sp4Xm_a1).1) := by
  have h0 := sp4U_basis_relations.2.2.1
  rw [two_smul ℝ] at h0
  have h := congrArg (fun X : sp4C ↦ X.1) (congrArg spRealToComplex h0)
  rw [map_add, map_sub] at h
  ext i j
  have hij := congrArg (fun M : Matrix _ _ ℂ ↦ M i j) h
  simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination (1 / 2 : ℂ) * hij

private def uSubMat (nβ mβ : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)
  let h : ℂ := (2 : ℂ)⁻¹
  match nβ, mβ with
  | 1, 1 => Matrix.of ![![-c, 0], ![0, 0]]
  | 1, 0 => Matrix.of ![![0, h], ![h, 0]]
  | 1, -1 => Matrix.of ![![0, 0], ![0, -c]]
  | -1, 1 => Matrix.of ![![0, 0], ![0, c]]
  | -1, 0 => Matrix.of ![![0, h], ![h, 0]]
  | -1, -1 => Matrix.of ![![c, 0], ![0, 0]]
  | _, _ => 0

private lemma uMat_eq_fromBlocks {nβ mβ : ℤ} (hnβ : nβ = -1 ∨ nβ = 1) :
    uMat nβ mβ = Matrix.fromBlocks ((-(nβ : ℂ) * I) • uSubMat nβ mβ) (uSubMat nβ mβ)
      (uSubMat nβ mβ) (-(-(nβ : ℂ) * I) • uSubMat nβ mβ) := by
  rcases hnβ with rfl | rfl
  · by_cases hm1 : mβ = 1
    · subst hm1
      ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [uMat, uSubMat] <;> ring
    · by_cases hm0 : mβ = 0
      · subst hm0
        ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [uMat, uSubMat] <;> ring
      · by_cases hmm1 : mβ = -1
        · subst hmm1
          ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [uMat, uSubMat] <;> ring
        · have hu : uMat (-1) mβ = 0 := by
            unfold uMat; split <;> first | (exfalso; omega) | rfl
          have hs : uSubMat (-1) mβ = 0 := by
            unfold uSubMat; split <;> first | (exfalso; omega) | rfl
          rw [hu, hs, smul_zero, smul_zero, Matrix.fromBlocks_zero]
  · by_cases hm1 : mβ = 1
    · subst hm1
      ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [uMat, uSubMat] <;> ring
    · by_cases hm0 : mβ = 0
      · subst hm0
        ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [uMat, uSubMat] <;> ring
      · by_cases hmm1 : mβ = -1
        · subst hmm1
          ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [uMat, uSubMat] <;> ring
        · have hu : uMat 1 mβ = 0 := by
            unfold uMat; split <;> first | (exfalso; omega) | rfl
          have hs : uSubMat 1 mβ = 0 := by
            unfold uSubMat; split <;> first | (exfalso; omega) | rfl
          rw [hu, hs, smul_zero, smul_zero, Matrix.fromBlocks_zero]

private def uLadderL : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, (2 : ℂ)⁻¹ * I], ![-(2 : ℂ)⁻¹ * I, 0]]

private def uLadderK : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, (2 : ℂ)⁻¹], ![(2 : ℂ)⁻¹, 0]]

private def uLadderMat (s : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (s • uLadderL) uLadderK (-uLadderK) (s • uLadderL)

private lemma uLadderMat_add_eq :
    (spRealToComplex (sp4U 1) + I • spRealToComplex (sp4U 2)).1 = uLadderMat 1 := by
  rw [AddMemClass.coe_add, SetLike.val_smul, sp4U_complex_val_one, sp4U_complex_val_two]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp [uLadderMat, uLadderL, uLadderK]

private lemma uLadderMat_sub_eq :
    (spRealToComplex (sp4U 1) - I • spRealToComplex (sp4U 2)).1 = uLadderMat (-1) := by
  rw [AddSubgroupClass.coe_sub, SetLike.val_smul, sp4U_complex_val_one, sp4U_complex_val_two]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp [uLadderMat, uLadderL, uLadderK]

private lemma fromBlocks_smul_eq (c : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    c • Matrix.fromBlocks A B C D = Matrix.fromBlocks (c • A) (c • B) (c • C) (c • D) := by
  ext (i | i) (j | j) <;> rfl

private lemma fromBlocks_sub_eq (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma fromBlocks_add_eq (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ + Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma uLadder_fromBlocks_comm (s α : ℂ) (hα : α ^ 2 = -1)
    (B B' : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℂ)
    (hB : s • (uLadderL * B - B * uLadderL) - α • (uLadderK * B + B * uLadderK) = γ • B') :
    uLadderMat s * Matrix.fromBlocks (α • B) B B ((-α) • B) -
        Matrix.fromBlocks (α • B) B B ((-α) • B) * uLadderMat s =
      γ • Matrix.fromBlocks (α • B') B' B' ((-α) • B') := by
  have h1' : (s * α) • (uLadderL * B - B * uLadderL) + (uLadderK * B + B * uLadderK) =
      (γ * α) • B' := by
    have hmul := congrArg (fun M ↦ α • M) hB
    rw [smul_sub, smul_smul, mul_comm α s, smul_smul, ← sq, hα, neg_one_smul,
      sub_neg_eq_add, smul_smul, mul_comm α γ] at hmul
    exact hmul
  have h1_ij := fun i j ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h1'
  have hB_ij := fun i j ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hB
  dsimp only [uLadderMat]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub_eq,
    fromBlocks_smul_eq]
  congr 1
  · ext i j; have h := h1_ij i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_apply, smul_eq_mul] at h ⊢
    linear_combination h
  · ext i j; have h := hB_ij i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, smul_eq_mul] at h ⊢
    linear_combination h
  · ext i j; have h := hB_ij i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply, smul_eq_mul] at h ⊢
    linear_combination h
  · ext i j; have h := h1_ij i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.neg_mul, Matrix.neg_apply, smul_eq_mul] at h ⊢
    linear_combination -h

private lemma uSubMat_ladder_block {s nβ mβ : ℤ} (hs : s = 1 ∨ s = -1)
    (hnβ : nβ = -1 ∨ nβ = 1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    (s : ℂ) • (uLadderL * uSubMat nβ mβ - uSubMat nβ mβ * uLadderL) -
        (-(nβ : ℂ) * I) • (uLadderK * uSubMat nβ mβ + uSubMat nβ mβ * uLadderK) =
      (-I * (Real.sqrt 2 : ℂ)) • uSubMat nβ (mβ + s) := by
  have hsq2 : Complex.ofReal (Real.sqrt 2) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rcases hs with rfl | rfl <;> rcases hnβ with rfl | rfl <;> rcases hmβ with rfl | rfl | rfl <;>
  · ext i j
    simp only [uLadderL, uLadderK, uSubMat, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_eq_mul, Int.cast_one, Int.cast_neg, Int.reduceAdd, Int.reduceNeg,
      neg_add_cancel, add_neg_cancel]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
      first
      | ring1
      | (ring_nf; rw [hsq2]; ring1)

private lemma uLadderMat_comm {s nβ mβ : ℤ} (hs : s = 1 ∨ s = -1)
    (hnβ : nβ = -1 ∨ nβ = 1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    uLadderMat (s : ℂ) * uMat nβ mβ - uMat nβ mβ * uLadderMat (s : ℂ) =
      (-I * (Real.sqrt 2 : ℂ)) • uMat nβ (mβ + s) := by
  have hα : (-(nβ : ℂ) * I) ^ 2 = -1 := by
    rcases hnβ with rfl | rfl <;> simp [I_sq]
  rw [uMat_eq_fromBlocks hnβ, uMat_eq_fromBlocks hnβ]
  simpa only [neg_smul] using uLadder_fromBlocks_comm (s : ℂ) (-(nβ : ℂ) * I) hα
    (uSubMat nβ mβ) (uSubMat nβ (mβ + s)) (-I * (Real.sqrt 2 : ℂ))
    (uSubMat_ladder_block hs hnβ hmβ)

/-- Compact raising bracket $\mathrm{ad}(U_1 + i U_2) u_\beta = -i\sqrt{2}\, u_{\beta + \beta_1}$
(`Sp4.tex` lines 888–894). -/
theorem sp4NoncompactU_ladder_add (nβ : ℤ) {mβ : ℤ} (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    ⁅spRealToComplex (sp4U 1) + I • spRealToComplex (sp4U 2), sp4NoncompactU nβ mβ⁆ =
      (-I * (Real.sqrt 2 : ℂ)) • sp4NoncompactU nβ (mβ + 1) := by
  by_cases hnβ : nβ = -1 ∨ nβ = 1
  · apply Subtype.ext
    change (spRealToComplex (sp4U 1) + I • spRealToComplex (sp4U 2)).1 *
          (sp4NoncompactU nβ mβ).1 -
        (sp4NoncompactU nβ mβ).1 *
          (spRealToComplex (sp4U 1) + I • spRealToComplex (sp4U 2)).1 =
      ((-I * (Real.sqrt 2 : ℂ)) • sp4NoncompactU nβ (mβ + 1)).1
    rw [uLadderMat_add_eq, SetLike.val_smul, coe_sp4NoncompactU_uMat, coe_sp4NoncompactU_uMat]
    simpa using uLadderMat_comm (Or.inl rfl) hnβ hmβ
  · rw [sp4NoncompactU_eq_zero_of_not_mem (fun h ↦ hnβ h.1),
      sp4NoncompactU_eq_zero_of_not_mem (fun h ↦ hnβ h.1), lie_zero, smul_zero]

/-- Compact lowering bracket $\mathrm{ad}(U_1 - i U_2) u_\beta = -i\sqrt{2}\, u_{\beta - \beta_1}$
(`Sp4.tex` lines 888–894). -/
theorem sp4NoncompactU_ladder_sub (nβ : ℤ) {mβ : ℤ} (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    ⁅spRealToComplex (sp4U 1) - I • spRealToComplex (sp4U 2), sp4NoncompactU nβ mβ⁆ =
      (-I * (Real.sqrt 2 : ℂ)) • sp4NoncompactU nβ (mβ - 1) := by
  by_cases hnβ : nβ = -1 ∨ nβ = 1
  · apply Subtype.ext
    change (spRealToComplex (sp4U 1) - I • spRealToComplex (sp4U 2)).1 *
          (sp4NoncompactU nβ mβ).1 -
        (sp4NoncompactU nβ mβ).1 *
          (spRealToComplex (sp4U 1) - I • spRealToComplex (sp4U 2)).1 =
      ((-I * (Real.sqrt 2 : ℂ)) • sp4NoncompactU nβ (mβ - 1)).1
    rw [uLadderMat_sub_eq, SetLike.val_smul, coe_sp4NoncompactU_uMat, coe_sp4NoncompactU_uMat,
      show mβ - 1 = mβ + (-1) by ring]
    simpa using uLadderMat_comm (Or.inr rfl) hnβ hmβ
  · rw [sp4NoncompactU_eq_zero_of_not_mem (fun h ↦ hnβ h.1),
      sp4NoncompactU_eq_zero_of_not_mem (fun h ↦ hnβ h.1), lie_zero, smul_zero]

/-! ### 2. Adjoint Action of $K \cong U(2)$ on $\mathfrak{p}_{\mathbb{C}}^\pm$ -/

/-- Canonical group monomorphism $Sp(4,\mathbb{R}) \hookrightarrow Sp(4,\mathbb{C})$ induced by
entrywise inclusion $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
def spRealToComplexGroup :
    Matrix.symplecticGroup (Fin 2) ℝ →* Matrix.symplecticGroup (Fin 2) ℂ where
  toFun g := ⟨g.1.map Complex.ofRealHom, by
    rw [SymplecticGroup.mem_iff]
    have hg := SymplecticGroup.mem_iff.mp g.2
    rw [← Matrix.transpose_map, ← Matrix.map_J _ Complex.ofRealHom, ← Matrix.map_mul,
      ← Matrix.map_mul, hg, Matrix.map_J _ Complex.ofRealHom]⟩
  map_one' := Subtype.ext (by ext i j; simp [Matrix.one_apply])
  map_mul' g h := Subtype.ext (by ext i j; simp [Matrix.mul_apply])

@[simp] theorem coe_spRealToComplexGroup (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (spRealToComplexGroup g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      g.1.map Complex.ofReal := (rfl)

private lemma isSpinCharge_one_int (n : ℤ) : IsSpinCharge 1 (n : ℚ) :=
  (isSpinCharge_iff 1 (n : ℚ)).mpr ⟨⟨2, by norm_num⟩, ⟨1 + n, by push_cast; ring⟩⟩

private lemma isWeight_one_int {m : ℤ} (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    IsWeight 1 (m : ℚ) := by
  rw [isWeight_iff]
  rcases hm with rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 0, by norm_num⟩

private lemma weightFinset_one_eq :
    weightFinset 1 = ({(-1 : ℚ), 0, 1} : Finset ℚ) := by
  ext m
  rw [mem_weightFinset_iff ⟨2, by norm_num⟩]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hm
    obtain ⟨_, _, p, hp⟩ := (isWeight_iff 1 m).mp hm
    have hle : p ≤ 2 := by exact_mod_cast show (p : ℚ) ≤ 2 by linarith
    interval_cases p
    · right; right; push_cast at hp; linarith
    · right; left; push_cast at hp; linarith
    · left; push_cast at hp; linarith
  · rintro (rfl | rfl | rfl)
    · exact isWeight_one_int (m := -1) (Or.inl rfl)
    · exact isWeight_one_int (m := 0) (Or.inr (Or.inl rfl))
    · exact isWeight_one_int (m := 1) (Or.inr (Or.inr rfl))

private lemma sum_three_int {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∑ mν ∈ ({-1, 0, 1} : Finset ℤ), g mν = g (-1) + (g 0 + g 1) := by
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]

private lemma spConjAd_u2Euler_mul {u₁ u₂ : Matrix.unitaryGroup (Fin 2) ℂ}
    (h₁ : ∀ nβ : ℤ, (nβ = -1 ∨ nβ = 1) → ∀ mβ : ℤ, (mβ = -1 ∨ mβ = 0 ∨ mβ = 1) →
      spConjAd (spRealToComplexGroup (embedK u₁)⁻¹) (sp4NoncompactU nβ mβ) =
        ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
          wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) u₁ • sp4NoncompactU nβ mν)
    (h₂ : ∀ nβ : ℤ, (nβ = -1 ∨ nβ = 1) → ∀ mβ : ℤ, (mβ = -1 ∨ mβ = 0 ∨ mβ = 1) →
      spConjAd (spRealToComplexGroup (embedK u₂)⁻¹) (sp4NoncompactU nβ mβ) =
        ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
          wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) u₂ • sp4NoncompactU nβ mν)
    {nβ mβ : ℤ} (hnβ : nβ = -1 ∨ nβ = 1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    spConjAd (spRealToComplexGroup (embedK (u₁ * u₂))⁻¹) (sp4NoncompactU nβ mβ) =
      ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
        wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) (u₁ * u₂) • sp4NoncompactU nβ mν := by
  have hsc : IsSpinCharge 1 (nβ : ℚ) := isSpinCharge_one_int nβ
  rw [map_mul, DivisionMonoid.mul_inv_rev, map_mul, spConjAd_mul, LieEquiv.trans_apply,
    h₁ nβ hnβ mβ hmβ, map_sum]
  have hstep : ∑ x ∈ ({-1, 0, 1} : Finset ℤ),
      (spConjAd (spRealToComplexGroup (embedK u₂)⁻¹))
        (wignerD 1 (nβ : ℚ) (mβ : ℚ) (x : ℚ) u₁ • sp4NoncompactU nβ x) =
      ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
        (∑ x ∈ ({-1, 0, 1} : Finset ℤ),
          wignerD 1 (nβ : ℚ) (mβ : ℚ) (x : ℚ) u₁ *
            wignerD 1 (nβ : ℚ) (x : ℚ) (mν : ℚ) u₂) • sp4NoncompactU nβ mν := by
    have hinner : ∀ x ∈ ({-1, 0, 1} : Finset ℤ),
        (spConjAd (spRealToComplexGroup (embedK u₂)⁻¹))
          (wignerD 1 (nβ : ℚ) (mβ : ℚ) (x : ℚ) u₁ • sp4NoncompactU nβ x) =
        ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
          (wignerD 1 (nβ : ℚ) (mβ : ℚ) (x : ℚ) u₁ *
            wignerD 1 (nβ : ℚ) (x : ℚ) (mν : ℚ) u₂) • sp4NoncompactU nβ mν := by
      intro x hx
      have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by simpa using hx
      rw [map_smul, h₂ nβ hnβ x hx', Finset.smul_sum]
      refine Finset.sum_congr rfl fun mν _ ↦ by rw [smul_smul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun mν _ ↦ (Finset.sum_smul).symm
  rw [hstep]
  refine Finset.sum_congr rfl fun mν hmν ↦ ?_
  have hmν' : mν = -1 ∨ mν = 0 ∨ mν = 1 := by simpa using hmν
  congr 1
  rw [wignerD_mul hsc (isWeight_one_int hmβ) (isWeight_one_int hmν') u₁ u₂, weightFinset_one_eq]
  rw [sum_three_int, Finset.sum_insert (by norm_num : (-1 : ℚ) ∉ ({0, 1} : Finset ℚ)),
    Finset.sum_insert (by norm_num : (0 : ℚ) ∉ ({1} : Finset ℚ)), Finset.sum_singleton]
  simp [Int.cast_neg, Int.cast_one, Int.cast_zero]

private lemma spConjAd_embedK_inv_coe {u v : Matrix.unitaryGroup (Fin 2) ℂ} (hinv : u⁻¹ = v)
    (Z : sp4C) :
    (spConjAd (spRealToComplexGroup (embedK u)⁻¹) Z).1 =
      (embedK v).1.map Complex.ofReal * Z.1 * (embedK u).1.map Complex.ofReal := by
  rw [coe_spConjAd, ← map_inv spRealToComplexGroup, inv_inv, ← map_inv embedK, hinv,
    coe_spRealToComplexGroup, coe_spRealToComplexGroup]

private lemma embedK_u2Euler_zeta_blocks (t : ℝ) :
    ((embedK (u2Euler t 0 0 0)).1.map Complex.ofReal) =
      Matrix.fromBlocks ((Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((-(Real.sin (t / 2) : ℂ)) • 1) ((Real.sin (t / 2) : ℂ) • 1)
        ((Real.cos (t / 2) : ℂ) • 1) := by
  have hu : (u2Euler t 0 0 0).1 =
      (Real.cos (t / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal +
        I • ((-Real.sin (t / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal := by
    rw [u2Euler_coe_apply]
    have hc : cexp (-(I / 2 * (t : ℂ))) =
        (Real.cos (t / 2) : ℂ) - I * (Real.sin (t / 2) : ℂ) := by
      rw [show -(I / 2 * (t : ℂ)) = ((-(t / 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc] <;> ring
  have hk : (embedK (u2Euler t 0 0 0) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks (Real.cos (t / 2) • 1) (-Real.sin (t / 2) • 1)
        (Real.sin (t / 2) • 1) (Real.cos (t / 2) • 1) := by
    rw [coe_embedK, hu, embedKMat_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
  rw [hk, Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private lemma conj_zeta_block_eval (c s α : ℂ) (hα : α ^ 2 = -1)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.fromBlocks (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (s • 1) ((-s) • 1) (c • 1) *
        Matrix.fromBlocks (α • B) B B ((-α) • B) *
        Matrix.fromBlocks (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ((-s) • 1) (s • 1) (c • 1) =
      (c ^ 2 - s ^ 2 - 2 * α * c * s) • Matrix.fromBlocks (α • B) B B ((-α) • B) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_smul_eq]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
    linear_combination (2 * c * s * B i j) * hα
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
    linear_combination (-2 * c * s * B i j) * hα

private lemma spConjAd_u2Euler_zeta (ζ : ℝ) {nβ mβ : ℤ}
    (hnβ : nβ = -1 ∨ nβ = 1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    spConjAd (spRealToComplexGroup (embedK (u2Euler ζ 0 0 0))⁻¹) (sp4NoncompactU nβ mβ) =
      ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
        wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) (u2Euler ζ 0 0 0) • sp4NoncompactU nβ mν := by
  have hsc : IsSpinCharge 1 (nβ : ℚ) := isSpinCharge_one_int nβ
  have hu_inv : (u2Euler ζ 0 0 0)⁻¹ = u2Euler (-ζ) 0 0 0 := by
    rw [inv_eq_iff_mul_eq_one, u2Euler_def, u2Euler_def]; simp
  have hw : ∀ mν : ℤ, (mν = -1 ∨ mν = 0 ∨ mν = 1) →
      wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) (u2Euler ζ 0 0 0) =
        if (mβ : ℚ) = (mν : ℚ) then cexp (I * (nβ : ℂ) * (ζ : ℂ)) else 0 := fun mν hmν ↦ by
    simpa using wignerD_u2Euler_theta_zero hsc (isWeight_one_int hmβ) (isWeight_one_int hmν) ζ 0
  have heul : cexp (I * (nβ : ℂ) * (ζ : ℂ)) =
      (Real.cos (ζ / 2) : ℂ) ^ 2 - (Real.sin (ζ / 2) : ℂ) ^ 2 -
        2 * (-(nβ : ℂ) * I) * (Real.cos (ζ / 2) : ℂ) * (Real.sin (ζ / 2) : ℂ) := by
    rw [show I * (nβ : ℂ) * (ζ : ℂ) = (((nβ : ℝ) * (2 * (ζ / 2)) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hnβ with rfl | rfl
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg, Real.cos_two_mul', Real.sin_two_mul]
      push_cast; ring
    · simp only [Int.cast_one, one_mul, Real.cos_two_mul', Real.sin_two_mul]
      push_cast; ring
  have hα : (-(nβ : ℂ) * I) ^ 2 = -1 := by rcases hnβ with rfl | rfl <;> simp [I_sq]
  apply Subtype.ext
  rw [spConjAd_embedK_inv_coe hu_inv, coe_sp4NoncompactU_uMat, uMat_eq_fromBlocks hnβ,
    embedK_u2Euler_zeta_blocks, embedK_u2Euler_zeta_blocks]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg]
  rw [conj_zeta_block_eval _ _ _ hα, ← uMat_eq_fromBlocks hnβ, ← coe_sp4NoncompactU_uMat,
    ← heul]
  rw [sum_three_int, hw (-1) (Or.inl rfl), hw 0 (Or.inr (Or.inl rfl)), hw 1 (Or.inr (Or.inr rfl))]
  rcases hmβ with rfl | rfl | rfl <;>
    simp [show (-1 : ℚ) ≠ 0 by norm_num, show (-1 : ℚ) ≠ 1 by norm_num,
      show (0 : ℚ) ≠ -1 by norm_num, show (0 : ℚ) ≠ 1 by norm_num,
      show (1 : ℚ) ≠ -1 by norm_num, show (1 : ℚ) ≠ 0 by norm_num]

private def diagZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, 1]

private lemma embedK_u2Euler_psi_blocks (t : ℝ) :
    ((embedK (u2Euler 0 t 0 0)).1.map Complex.ofReal) =
      Matrix.fromBlocks ((Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((Real.sin (t / 2) : ℂ) • diagZ) ((-(Real.sin (t / 2) : ℂ)) • diagZ)
        ((Real.cos (t / 2) : ℂ) • 1) := by
  have hu : (u2Euler 0 t 0 0).1 =
      (Matrix.diagonal ![Real.cos (t / 2), Real.cos (t / 2)]).map Complex.ofReal +
        I • (Matrix.diagonal ![-Real.sin (t / 2), Real.sin (t / 2)]).map Complex.ofReal := by
    rw [u2Euler_coe_apply]
    have hc1 : cexp (-(I / 2 * (t : ℂ))) =
        (Real.cos (t / 2) : ℂ) - I * (Real.sin (t / 2) : ℂ) := by
      rw [show -(I / 2 * (t : ℂ)) = ((-(t / 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    have hc2 : cexp (I / 2 * (t : ℂ)) =
        (Real.cos (t / 2) : ℂ) + I * (Real.sin (t / 2) : ℂ) := by
      rw [show I / 2 * (t : ℂ) = ((t / 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc1, hc2]; ring
  have hk : (embedK (u2Euler 0 t 0 0) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks (Matrix.diagonal ![Real.cos (t / 2), Real.cos (t / 2)])
        (Matrix.diagonal ![-Real.sin (t / 2), Real.sin (t / 2)])
        (-Matrix.diagonal ![-Real.sin (t / 2), Real.sin (t / 2)])
        (Matrix.diagonal ![Real.cos (t / 2), Real.cos (t / 2)]) := by
    rw [coe_embedK, hu, embedKMat_fromBlocks]
  rw [hk, Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diagZ]

private lemma diagZ_mul_uSubMat_same {nβ mβ : ℤ} (hnβ : nβ = -1 ∨ nβ = 1)
    (hmβ : mβ = -1 ∨ mβ = 1) :
    diagZ * uSubMat nβ mβ = (-(nβ * mβ : ℤ) : ℂ) • uSubMat nβ mβ ∧
      uSubMat nβ mβ * diagZ = (-(nβ * mβ : ℤ) : ℂ) • uSubMat nβ mβ := by
  rcases hnβ with rfl | rfl <;> rcases hmβ with rfl | rfl
  all_goals
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagZ, uSubMat, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagZ, uSubMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagZ_mul_uSubMat_zero {nβ : ℤ} (hnβ : nβ = -1 ∨ nβ = 1) :
    uSubMat nβ 0 * diagZ = -(diagZ * uSubMat nβ 0) := by
  rcases hnβ with rfl | rfl <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagZ, uSubMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagZ_sq : diagZ * diagZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma conj_psi_diag_block (c s α σ : ℂ) (hα : α ^ 2 = -1)
    (hσ : σ ^ 2 = 1) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (h1 : diagZ * B = σ • B) (h2 : B * diagZ = σ • B) :
    Matrix.fromBlocks (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ((-s) • diagZ) (s • diagZ) (c • 1) *
        Matrix.fromBlocks (α • B) B B ((-α) • B) *
        Matrix.fromBlocks (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (s • diagZ) ((-s) • diagZ) (c • 1) =
      (c ^ 2 - s ^ 2 + 2 * α * σ * c * s) • Matrix.fromBlocks (α • B) B B ((-α) • B) := by
  have ha1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * (α • B) + (-s) • diagZ * B) * (c • 1) +
      (c • 1 * B + (-s) • diagZ * ((-α) • B)) * ((-s) • diagZ) =
      (c ^ 2 - s ^ 2 + 2 * α * σ * c * s) • (α • B) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, h1, h2, smul_add, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    linear_combination (-2 * c * s * σ) * hα + (-α * s ^ 2) * hσ
  have hb1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * (α • B) + (-s) • diagZ * B) * (s • diagZ) +
      (c • 1 * B + (-s) • diagZ * ((-α) • B)) * (c • 1) =
      (c ^ 2 - s ^ 2 + 2 * α * σ * c * s) • B := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, h1, h2, smul_add, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    linear_combination (-s ^ 2) * hσ
  have hc1 : (s • diagZ * (α • B) + c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * B) * (c • 1) +
      (s • diagZ * B + c • 1 * ((-α) • B)) * ((-s) • diagZ) =
      (c ^ 2 - s ^ 2 + 2 * α * σ * c * s) • B := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, h1, h2, smul_add, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    linear_combination (-s ^ 2) * hσ
  have hd1 : (s • diagZ * (α • B) + c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * B) * (s • diagZ) +
      (s • diagZ * B + c • 1 * ((-α) • B)) * (c • 1) =
      (c ^ 2 - s ^ 2 + 2 * α * σ * c * s) • ((-α) • B) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, h1, h2, smul_add, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    linear_combination (2 * c * s * σ) * hα + (α * s ^ 2) * hσ
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_smul_eq,
    ha1, hb1, hc1, hd1]

private lemma conj_psi_zero_block (c s α : ℂ) (hcs : c ^ 2 + s ^ 2 = 1)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hanti : B * diagZ = -(diagZ * B)) :
    Matrix.fromBlocks (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ((-s) • diagZ) (s • diagZ) (c • 1) *
        Matrix.fromBlocks (α • B) B B ((-α) • B) *
        Matrix.fromBlocks (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (s • diagZ) ((-s) • diagZ) (c • 1) =
      Matrix.fromBlocks (α • B) B B ((-α) • B) := by
  have hJBJ : diagZ * B * diagZ = -B := by
    rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, diagZ_sq, Matrix.one_mul]
  have ha1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * (α • B) + (-s) • diagZ * B) * (c • 1) +
      (c • 1 * B + (-s) • diagZ * ((-α) • B)) * ((-s) • diagZ) = α • B := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, hanti, hJBJ, smul_neg, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (α * B i j) * hcs
  have hb1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * (α • B) + (-s) • diagZ * B) * (s • diagZ) +
      (c • 1 * B + (-s) • diagZ * ((-α) • B)) * (c • 1) = B := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, hanti, hJBJ, smul_neg, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination B i j * hcs
  have hc1 : (s • diagZ * (α • B) + c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * B) * (c • 1) +
      (s • diagZ * B + c • 1 * ((-α) • B)) * ((-s) • diagZ) = B := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, hanti, hJBJ, smul_neg, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination B i j * hcs
  have hd1 : (s • diagZ * (α • B) + c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * B) * (s • diagZ) +
      (s • diagZ * B + c • 1 * ((-α) • B)) * (c • 1) = (-α) • B := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, hanti, hJBJ, smul_neg, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-α * B i j) * hcs
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, ha1, hb1, hc1, hd1]

private lemma spConjAd_u2Euler_psi (ψ : ℝ) {nβ mβ : ℤ}
    (hnβ : nβ = -1 ∨ nβ = 1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    spConjAd (spRealToComplexGroup (embedK (u2Euler 0 ψ 0 0))⁻¹) (sp4NoncompactU nβ mβ) =
      ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
        wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) (u2Euler 0 ψ 0 0) • sp4NoncompactU nβ mν := by
  have hsc : IsSpinCharge 1 (nβ : ℚ) := isSpinCharge_one_int nβ
  have hinv : (u2Euler 0 ψ 0 0)⁻¹ = u2Euler 0 (-ψ) 0 0 := by
    rw [inv_eq_iff_mul_eq_one, u2Euler_def, u2Euler_def]; simp
  have hw : ∀ mν : ℤ, (mν = -1 ∨ mν = 0 ∨ mν = 1) →
      wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) (u2Euler 0 ψ 0 0) =
        if (mβ : ℚ) = (mν : ℚ) then cexp (I * (mβ : ℂ) * (ψ : ℂ)) else 0 := fun mν hmν ↦ by
    simpa using wignerD_u2Euler_theta_zero hsc (isWeight_one_int hmβ) (isWeight_one_int hmν) 0 ψ
  have hcs : (Real.cos (ψ / 2) : ℂ) ^ 2 + (Real.sin (ψ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (ψ / 2)
  have hα : (-(nβ : ℂ) * I) ^ 2 = -1 := by rcases hnβ with rfl | rfl <;> simp [I_sq]
  apply Subtype.ext
  rw [spConjAd_embedK_inv_coe hinv, coe_sp4NoncompactU_uMat, uMat_eq_fromBlocks hnβ,
    embedK_u2Euler_psi_blocks, embedK_u2Euler_psi_blocks]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg]
  rw [sum_three_int, hw (-1) (Or.inl rfl), hw 0 (Or.inr (Or.inl rfl)), hw 1 (Or.inr (Or.inr rfl))]
  rcases hmβ with rfl | rfl | hm1
  · have hdz := diagZ_mul_uSubMat_same hnβ (Or.inl rfl)
    have hσ : (-(nβ * (-1 : ℤ) : ℤ) : ℂ) ^ 2 = 1 := by
      rcases hnβ with rfl | rfl <;> norm_num
    have heul : cexp (I * ((-1 : ℤ) : ℂ) * (ψ : ℂ)) =
        (Real.cos (ψ / 2) : ℂ) ^ 2 - (Real.sin (ψ / 2) : ℂ) ^ 2 +
          2 * (-(nβ : ℂ) * I) * (-(nβ * (-1 : ℤ) : ℤ) : ℂ) *
            (Real.cos (ψ / 2) : ℂ) * (Real.sin (ψ / 2) : ℂ) := by
      rw [show I * ((-1 : ℤ) : ℂ) * (ψ : ℂ) = ((-(2 * (ψ / 2)) : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, Real.cos_two_mul', Real.sin_two_mul]
      rcases hnβ with rfl | rfl <;> (push_cast; ring)
    rw [conj_psi_diag_block _ _ _ _ hα hσ _ hdz.1 hdz.2, ← uMat_eq_fromBlocks hnβ,
      ← coe_sp4NoncompactU_uMat, ← heul]
    simp [show (-1 : ℚ) ≠ 0 by norm_num, show (-1 : ℚ) ≠ 1 by norm_num]
  · rw [conj_psi_zero_block _ _ _ hcs _ (diagZ_mul_uSubMat_zero hnβ), ← uMat_eq_fromBlocks hnβ,
      ← coe_sp4NoncompactU_uMat]
    simp [show (0 : ℚ) ≠ -1 by norm_num, show (0 : ℚ) ≠ 1 by norm_num]
  · subst hm1
    have hdz := diagZ_mul_uSubMat_same hnβ (Or.inr rfl)
    have hσ : (-(nβ * (1 : ℤ) : ℤ) : ℂ) ^ 2 = 1 := by
      rcases hnβ with rfl | rfl <;> norm_num
    have heul : cexp (I * ((1 : ℤ) : ℂ) * (ψ : ℂ)) =
        (Real.cos (ψ / 2) : ℂ) ^ 2 - (Real.sin (ψ / 2) : ℂ) ^ 2 +
          2 * (-(nβ : ℂ) * I) * (-(nβ * (1 : ℤ) : ℤ) : ℂ) *
            (Real.cos (ψ / 2) : ℂ) * (Real.sin (ψ / 2) : ℂ) := by
      rw [show I * ((1 : ℤ) : ℂ) * (ψ : ℂ) = ((2 * (ψ / 2) : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_two_mul', Real.sin_two_mul]
      rcases hnβ with rfl | rfl <;> (push_cast; ring)
    rw [conj_psi_diag_block _ _ _ _ hα hσ _ hdz.1 hdz.2, ← uMat_eq_fromBlocks hnβ,
      ← coe_sp4NoncompactU_uMat, ← heul]
    simp [show (1 : ℚ) ≠ -1 by norm_num, show (1 : ℚ) ≠ 0 by norm_num]

private def wignerOneThetaVal (mβ mν : ℤ) (θ : ℝ) : ℝ :=
  let c := Real.cos (θ / 2); let s := Real.sin (θ / 2)
  match mβ, mν with
  | 1, 1 => c ^ 2 | 1, 0 => Real.sqrt 2 * s * c | 1, -1 => s ^ 2
  | 0, 1 => -Real.sqrt 2 * s * c | 0, 0 => c ^ 2 - s ^ 2 | 0, -1 => Real.sqrt 2 * s * c
  | -1, 1 => s ^ 2 | -1, 0 => -Real.sqrt 2 * s * c | -1, -1 => c ^ 2 | _, _ => 0

private lemma wignerD_one_theta (θ : ℝ) {nβ mβ mν : ℤ}
    (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) (hmν : mν = -1 ∨ mν = 0 ∨ mν = 1) :
    wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) (u2Euler 0 0 θ 0) =
      (wignerOneThetaVal mβ mν θ : ℂ) := by
  have hsc : IsSpinCharge 1 (nβ : ℚ) := isSpinCharge_one_int nβ
  have hc0 : wignerNormC 1 0 = 1 := by rw [wignerNormC_def]; norm_num
  have hc1 : wignerNormC 1 1 = Real.sqrt 2 := by rw [wignerNormC_def]; norm_num
  have hcm1 : wignerNormC 1 (-1) = Real.sqrt 2 := by rw [wignerNormC_def]; norm_num
  have hw1 : (1 : ℚ) ∈ weightFinset 1 := by rw [weightFinset_one_eq]; simp
  have hw0 : (0 : ℚ) ∈ weightFinset 1 := by rw [weightFinset_one_eq]; simp
  have hwm1 : (-1 : ℚ) ∈ weightFinset 1 := by rw [weightFinset_one_eq]; simp
  have hsq2a : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [wignerD_u2Euler hsc (isWeight_one_int hmβ) (isWeight_one_int hmν)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rcases hmβ with rfl | rfl | rfl <;> rcases hmν with rfl | rfl | rfl <;>
  · rw [wignerSmallD_def]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, hc0, hc1, hcm1, hw1, hw0, hwm1,
      zero_le_one, Rat.den_ofNat, mul_one, and_self, ↓reduceIte]
    dsimp only [wignerOneThetaVal]; norm_num
    (try rw [Finset.sum_Icc_succ_top (by decide : 0 ≤ 1)])
    (try simp only [Finset.Icc_self, Finset.sum_singleton])
    norm_num
    (repeat rw [hsq2a]); ring

private def rot2C (c s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![c, -s], ![s, c]]

private lemma embedK_u2Euler_theta_blocks (t : ℝ) :
    ((embedK (u2Euler 0 0 t 0)).1.map Complex.ofReal) =
      Matrix.fromBlocks (rot2C (Real.cos (t / 2) : ℂ) (Real.sin (t / 2) : ℂ)) 0 0
        (rot2C (Real.cos (t / 2) : ℂ) (Real.sin (t / 2) : ℂ)) := by
  have hu : (u2Euler 0 0 t 0).1 =
      (Matrix.of ![![Real.cos (t / 2), -Real.sin (t / 2)],
        ![Real.sin (t / 2), Real.cos (t / 2)]]).map Complex.ofReal +
        I • (0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
    rw [u2Euler_coe_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hk : (embedK (u2Euler 0 0 t 0)).1 =
      Matrix.fromBlocks (Matrix.of ![![Real.cos (t / 2), -Real.sin (t / 2)],
        ![Real.sin (t / 2), Real.cos (t / 2)]]) 0 0
        (Matrix.of ![![Real.cos (t / 2), -Real.sin (t / 2)],
          ![Real.sin (t / 2), Real.cos (t / 2)]]) := by
    rw [coe_embedK, hu, embedKMat_fromBlocks, neg_zero]
  rw [hk, Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot2C]

private lemma conj_theta_fromBlocks (c s α : ℂ) (B B' : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : rot2C c (-s) * B * rot2C c s = B') :
    Matrix.fromBlocks (rot2C c (-s)) 0 0 (rot2C c (-s)) *
        Matrix.fromBlocks (α • B) B B ((-α) • B) *
        Matrix.fromBlocks (rot2C c s) 0 0 (rot2C c s) =
      Matrix.fromBlocks (α • B') B' B' ((-α) • B') := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_zero, hB]

private lemma conj_theta_uSubMat (θ : ℝ) {nβ mβ : ℤ} (hnβ : nβ = -1 ∨ nβ = 1)
    (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    rot2C (Real.cos (θ / 2) : ℂ) (-Real.sin (θ / 2) : ℂ) * uSubMat nβ mβ *
        rot2C (Real.cos (θ / 2) : ℂ) (Real.sin (θ / 2) : ℂ) =
      ∑ mν ∈ ({-1, 0, 1} : Finset ℤ), (wignerOneThetaVal mβ mν θ : ℂ) • uSubMat nβ mν := by
  have hsq2 : Complex.ofReal (Real.sqrt 2) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [sum_three_int]
  rcases hnβ with rfl | rfl <;> rcases hmβ with rfl | rfl | rfl <;>
  · ext i j
    simp only [rot2C, uSubMat, wignerOneThetaVal, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
      first
      | ring1
      | (ring_nf; rw [hsq2]; ring1)

private lemma spConjAd_u2Euler_theta (θ : ℝ) {nβ mβ : ℤ}
    (hnβ : nβ = -1 ∨ nβ = 1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    spConjAd (spRealToComplexGroup (embedK (u2Euler 0 0 θ 0))⁻¹) (sp4NoncompactU nβ mβ) =
      ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
        wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) (u2Euler 0 0 θ 0) • sp4NoncompactU nβ mν := by
  have hinv : (u2Euler 0 0 θ 0)⁻¹ = u2Euler 0 0 (-θ) 0 := by
    rw [inv_eq_iff_mul_eq_one, u2Euler_def, u2Euler_def]; simp
  apply Subtype.ext
  rw [sum_three_int, AddMemClass.coe_add, AddMemClass.coe_add, SetLike.val_smul,
    SetLike.val_smul, SetLike.val_smul, wignerD_one_theta θ (nβ := nβ) hmβ (Or.inl rfl),
    wignerD_one_theta θ (nβ := nβ) hmβ (Or.inr (Or.inl rfl)),
    wignerD_one_theta θ (nβ := nβ) hmβ (Or.inr (Or.inr rfl)),
    coe_sp4NoncompactU_uMat, coe_sp4NoncompactU_uMat, coe_sp4NoncompactU_uMat,
    uMat_eq_fromBlocks hnβ, spConjAd_embedK_inv_coe hinv, coe_sp4NoncompactU_uMat,
    uMat_eq_fromBlocks hnβ, embedK_u2Euler_theta_blocks, embedK_u2Euler_theta_blocks]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  rw [conj_theta_fromBlocks _ _ _ _ _ (conj_theta_uSubMat θ hnβ hmβ), sum_three_int]
  simp only [uMat_eq_fromBlocks hnβ, fromBlocks_smul_eq, fromBlocks_add_eq, smul_add, smul_smul]
  congr 1 <;> simp only [mul_comm]

/-- **Adjoint $U(2)$-action on $\mathfrak{p}_{\mathbb{C}}^\pm$** (`Sp4.tex` line 942):
for every $u \in U(2)$, $n_\beta \in \{-1, 1\}$, and $m_\beta \in \{-1, 0, 1\}$,
$\mathrm{Ad}(k^{-1}) u_\beta = \sum_{m_\nu \in \{-1, 0, 1\}} W^{(1, n_\beta)}_{m_\beta, m_\nu}(u)
u_{n_\beta, m_\nu}$. -/
theorem spConjAd_embedK_inv_sp4NoncompactU (u : Matrix.unitaryGroup (Fin 2) ℂ) {nβ mβ : ℤ}
    (hnβ : nβ = -1 ∨ nβ = 1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) :
    spConjAd (spRealToComplexGroup (embedK u)⁻¹) (sp4NoncompactU nβ mβ) =
      ∑ mν ∈ ({-1, 0, 1} : Finset ℤ),
        wignerD 1 (nβ : ℚ) (mβ : ℚ) (mν : ℚ) u • sp4NoncompactU nβ mν := by
  obtain ⟨ζ, ψ, θ, phi, rfl⟩ := u2Euler_surjective u
  have hdecomp : u2Euler ζ ψ θ phi =
      u2Euler ζ 0 0 0 * u2Euler 0 ψ 0 0 * u2Euler 0 0 θ 0 * u2Euler 0 phi 0 0 := by
    simp [u2Euler_def, mul_assoc]
  rw [hdecomp]
  exact spConjAd_u2Euler_mul
    (fun _ hn _ hm ↦ spConjAd_u2Euler_mul
      (fun _ hn' _ hm' ↦ spConjAd_u2Euler_mul
        (fun _ hn'' _ hm'' ↦ spConjAd_u2Euler_zeta ζ hn'' hm'')
        (fun _ hn'' _ hm'' ↦ spConjAd_u2Euler_psi ψ hn'' hm'') hn' hm')
      (fun _ hn' _ hm' ↦ spConjAd_u2Euler_theta θ hn' hm') hn hm)
    (fun _ hn _ hm ↦ spConjAd_u2Euler_psi phi hn hm) hnβ hmβ

end Papers.arxiv_1909_01510
