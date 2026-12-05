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

public import Papers.arxiv_1909_01510.LaurentIntertwining
public import Papers.arxiv_1909_01510.RankOneIntertwining

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Knapp–Stein Intertwining Operators on $I_{P_0}(\chi_{\delta,\lambda})$ and Theorem 1.1

This module formalizes Proposition 6.1, parity vanishing, and the principal-series operator form
of Headline Theorem 1.1 from Zhuohui Zhang, *Intertwining Operator for $Sp(4,\mathbb{R})$ and
Orthogonal Polynomials* (`arXiv:1909.01510v1`, `Sp4.tex`):

1. **Global $P_0$-equivariance and $Sp(4,\mathbb{R})$-intertwining**:
   `rankOneIntertwiningFun_alpha1_mem`, `rankOneIntertwiningFun_alpha2_mem`,
   `principalIntertwiningAlpha1Fun`, `principalIntertwiningAlpha2Fun`,
   `principalLongIntertwiningFun`, and `principalIntertwining_intertwines`.
2. **Parity vanishing and Proposition 6.1**:
   `intertwiningS_eq_zero_of_not_mem_admissibleM`, `principalIntertwiningAlpha1Fun_wignerBasis`,
   `principalIntertwiningAlpha2Fun_wignerBasis`, `principalLongIntertwiningFun_wignerBasis`, and
   the off-diagonal counterexample `errata_prop61_A3_offDiag_counterexample`.
3. **Spherical normalization and Headline Theorem 1.1**:
   `gindikinKarpelevichC0`, `normalizedPrincipalLongIntertwiningFun`,
   `normalizedPrincipalLongIntertwiningFun_spherical`,
   `normalizedPrincipalLongIntertwiningFun_wignerBasis_eq_constCoeff`, and the higher-spin
   intended-domain witness `intendedDomain_theorem11_witness`.
-/

public noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset MeasureTheory
open scoped Nat Polynomial

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by simp [h]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

@[local simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma sp4Rho_eq : sp4Rho = (2, 1) := rfl

private lemma sp4Weyl1Weight_eq (lam : ℂ × ℂ) : sp4Weyl1Weight lam = (lam.2, lam.1) := rfl

private lemma sp4Weyl2Weight_eq (lam : ℂ × ℂ) : sp4Weyl2Weight lam = (lam.1, -lam.2) := rfl

private lemma coe_sp4A0Elem_eq {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (sp4A0Elem ha₁ ha₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![a₁, a₂] ![a₁⁻¹, a₂⁻¹]) := rfl

private lemma coe_sp4N0Elem_eq (x₁ x₂ x₃ x₄ : ℝ) :
    (sp4N0Elem x₁ x₂ x₃ x₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks (Matrix.of ![![1, x₁], ![0, 1]])
        (Matrix.of ![![1, x₁], ![0, 1]] * Matrix.of ![![x₄, x₃], ![x₃, x₂]])
        0 (Matrix.of ![![1, 0], ![-x₁, 1]]) := rfl

private lemma integrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma principalSeriesSpace_sum_apply {ι : Type*} {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (s : Finset ι) (F : ι → principalSeriesSpace δ lam) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (∑ i ∈ s, F i).1 g = ∑ i ∈ s, (F i).1 g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Pi.add_apply, ih]

private lemma principalSeriesSpace_smul_apply {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (c : ℂ) (f : principalSeriesSpace δ lam) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (c • f).1 g = c * f.1 g := by
  rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]

private lemma sp4CentralizerM_exists_sp4MElem (m : sp4CentralizerM) :
    ∃ ε₁ ε₂ : ZMod 2, m = ⟨sp4MElem ε₁ ε₂, sp4MElem_mem_centralizerM ε₁ ε₂⟩ := by
  let e : ZMod 2 × ZMod 2 ≃ sp4CentralizerM :=
    Multiplicative.ofAdd.trans sp4CentralizerMEquiv.toEquiv
  let inst : Fintype sp4CentralizerM := Fintype.ofEquiv (ZMod 2 × ZMod 2) e
  let fM : ZMod 2 × ZMod 2 → sp4CentralizerM :=
    fun p ↦ ⟨sp4MElem p.1 p.2, sp4MElem_mem_centralizerM p.1 p.2⟩
  have hfM_inj : Function.Injective fM := fun a b hab ↦ by
    have hmat := congrArg (fun x : sp4CentralizerM ↦
      (x.1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) hab
    dsimp only [fM] at hmat
    rw [coe_sp4MElem, coe_sp4MElem] at hmat
    have h00 := congrFun (congrFun hmat (.inl 0)) (.inl 0)
    have h11 := congrFun (congrFun hmat (.inl 1)) (.inl 1)
    simp only [Matrix.diagonal_apply_eq, Sum.elim_inl, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    ext
    · rcases zmod2_eq_zero_or_one a.1 with ha | ha <;>
        rcases zmod2_eq_zero_or_one b.1 with hb | hb
      · exact ha.trans hb.symm
      · exfalso; simp only [ha, hb, ZMod.val_zero, zmod2_val_one] at h11; norm_num at h11
      · exfalso; simp only [ha, hb, ZMod.val_zero, zmod2_val_one] at h11; norm_num at h11
      · exact ha.trans hb.symm
    · rcases zmod2_eq_zero_or_one a.2 with ha | ha <;>
        rcases zmod2_eq_zero_or_one b.2 with hb | hb
      · exact ha.trans hb.symm
      · exfalso; simp only [ha, hb, ZMod.val_zero, zmod2_val_one] at h00; norm_num at h00
      · exfalso; simp only [ha, hb, ZMod.val_zero, zmod2_val_one] at h00; norm_num at h00
      · exact ha.trans hb.symm
  have hbij : Function.Bijective fM :=
    (@Fintype.bijective_iff_injective_and_card _ _ _ inst fM).mpr
      ⟨hfM_inj, (Fintype.ofEquiv_card e).symm⟩
  obtain ⟨⟨ε₁, ε₂⟩, hp⟩ := hbij.2 m
  exact ⟨ε₁, ε₂, hp.symm⟩

section PrincipalSeriesIntertwining

private lemma sp4MElem_mul_wAlpha1_chiNeg (ε₁ ε₂ : ZMod 2) (t : ℝ) :
    sp4MElem ε₁ ε₂ * wAlpha1 * PhiSl2 0 (sl2ChiNeg t) =
      wAlpha1 * PhiSl2 0 (sl2ChiNeg ((-1 : ℝ) ^ (ε₁.val + ε₂.val) * t)) *
        sp4MElem ε₂ ε₁ := by
  apply Subtype.ext
  rw [← embedK_wAlpha1U2, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul, coe_sp4MElem, coe_sp4MElem, (PhiSl2_generators t one_ne_zero).2.1,
    (PhiSl2_generators ((-1 : ℝ) ^ (ε₁.val + ε₂.val) * t) one_ne_zero).2.1,
    coe_embedK, embedKMat_apply]
  rcases zmod2_eq_zero_or_one ε₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one ε₂ with rfl | rfl <;>
    (ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

private lemma sp4MElem_mul_wAlpha2_chiNeg (ε₁ ε₂ : ZMod 2) (t : ℝ) :
    sp4MElem ε₁ ε₂ * wAlpha2 * PhiSl2 1 (sl2ChiNeg t) =
      wAlpha2 * PhiSl2 1 (sl2ChiNeg t) * sp4MElem ε₁ ε₂ := by
  apply Subtype.ext
  rw [← embedK_wAlpha2U2, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul, coe_sp4MElem, (PhiSl2_generators t one_ne_zero).2.2.2.2.2.1,
    coe_embedK, embedKMat_apply]
  rcases zmod2_eq_zero_or_one ε₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one ε₂ with rfl | rfl <;>
    (ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])

private lemma sp4A0Elem_mul_wAlpha1_chiNeg {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (t : ℝ) :
    sp4A0Elem ha₁ ha₂ * wAlpha1 * PhiSl2 0 (sl2ChiNeg t) =
      wAlpha1 * PhiSl2 0 (sl2ChiNeg ((a₁ / a₂) * t)) * sp4A0Elem ha₂ ha₁ := by
  apply Subtype.ext
  rw [← embedK_wAlpha1U2, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul, coe_sp4A0Elem_eq, coe_sp4A0Elem_eq,
    (PhiSl2_generators t one_ne_zero).2.1, (PhiSl2_generators ((a₁ / a₂) * t) one_ne_zero).2.1,
    coe_embedK, embedKMat_apply]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
    field_simp [ha₁.ne', ha₂.ne']

private lemma sp4A0Elem_mul_wAlpha2_chiNeg {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (t : ℝ) :
    sp4A0Elem ha₁ ha₂ * wAlpha2 * PhiSl2 1 (sl2ChiNeg t) =
      wAlpha2 * PhiSl2 1 (sl2ChiNeg (a₂ ^ 2 * t)) * sp4A0Elem ha₁ (inv_pos.mpr ha₂) := by
  apply Subtype.ext
  rw [← embedK_wAlpha2U2, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul, coe_sp4A0Elem_eq, coe_sp4A0Elem_eq,
    (PhiSl2_generators t one_ne_zero).2.2.2.2.2.1,
    (PhiSl2_generators (a₂ ^ 2 * t) one_ne_zero).2.2.2.2.2.1,
    coe_embedK, embedKMat_apply]
  (ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]);
  field_simp [ha₂.ne']

private lemma sp4N0Elem_mul_wAlpha1_chiNeg (x₁ x₂ x₃ x₄ t : ℝ) :
    sp4N0Elem x₁ x₂ x₃ x₄ * wAlpha1 * PhiSl2 0 (sl2ChiNeg t) =
      wAlpha1 * PhiSl2 0 (sl2ChiNeg (t - x₁)) *
        sp4N0Elem 0 (x₄ + 2 * t * x₃ + t ^ 2 * x₂) (-x₃ - t * x₂) x₂ := by
  apply Subtype.ext
  rw [← embedK_wAlpha1U2, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul, coe_sp4N0Elem_eq, coe_sp4N0Elem_eq,
    (PhiSl2_generators t one_ne_zero).2.1, (PhiSl2_generators (t - x₁) one_ne_zero).2.1,
    coe_embedK, embedKMat_apply]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

private lemma sp4N0Elem_mul_wAlpha2_chiNeg (x₁ x₂ x₃ x₄ t : ℝ) :
    let u₁ : ℝ := -(x₃ + x₁ * x₂)
    let u₄ : ℝ := x₄ + 2 * x₁ * x₃ + x₁ ^ 2 * x₂
    sp4N0Elem x₁ x₂ x₃ x₄ * wAlpha2 * PhiSl2 1 (sl2ChiNeg t) =
      wAlpha2 * PhiSl2 1 (sl2ChiNeg (t - x₂)) *
        sp4N0Elem (u₁ + t * x₁) 0 x₁ (u₄ - t * x₁ ^ 2) := by
  intro u₁ u₄
  apply Subtype.ext
  rw [← embedK_wAlpha2U2, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    Submonoid.coe_mul, coe_sp4N0Elem_eq, coe_sp4N0Elem_eq,
    (PhiSl2_generators t one_ne_zero).2.2.2.2.2.1,
    (PhiSl2_generators (t - x₂) one_ne_zero).2.2.2.2.2.1,
    coe_embedK, embedKMat_apply]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [u₁, u₄, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

private lemma torusPow_jacobian_alpha1 (lam : ℂ × ℂ) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ((a₂ / a₁ : ℝ) : ℂ) *
        (((sp4TorusPow (lam + sp4Rho)
          ⟨sp4A0Elem ha₂ ha₁,
            mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₂, a₁, ha₂, ha₁, rfl⟩⟩)⁻¹ : ℂˣ) : ℂ) =
      (((sp4TorusPow (sp4Weyl1Weight lam + sp4Rho)
        ⟨sp4A0Elem ha₁ ha₂,
          mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₁, a₂, ha₁, ha₂, rfl⟩⟩)⁻¹ : ℂˣ) : ℂ) := by
  have h1 : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁.ne'
  have h2 : (a₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₂.ne'
  have hdiv : ((a₂ / a₁ : ℝ) : ℂ) = cexp (Real.log a₂ - Real.log a₁) := by
    rw [Complex.exp_sub, ← ofReal_exp, ← ofReal_exp, Real.exp_log ha₂, Real.exp_log ha₁,
      ofReal_div]
  rw [sp4Weyl1Weight_eq, sp4Rho_eq, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    sp4TorusPow_sp4A0Elem, sp4TorusPow_sp4A0Elem, cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2,
    cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2, ← ofReal_log ha₁.le, ← ofReal_log ha₂.le,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_neg, hdiv,
    ← Complex.exp_add]
  congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

private lemma torusPow_jacobian_alpha2 (lam : ℂ × ℂ) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (((a₂ ^ 2)⁻¹ : ℝ) : ℂ) *
        (((sp4TorusPow (lam + sp4Rho)
          ⟨sp4A0Elem ha₁ (inv_pos.mpr ha₂),
            mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₁, a₂⁻¹, ha₁, inv_pos.mpr ha₂, rfl⟩⟩)⁻¹ : ℂˣ) : ℂ) =
      (((sp4TorusPow (sp4Weyl2Weight lam + sp4Rho)
        ⟨sp4A0Elem ha₁ ha₂,
          mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₁, a₂, ha₁, ha₂, rfl⟩⟩)⁻¹ : ℂˣ) : ℂ) := by
  have h1 : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁.ne'
  have h2 : (a₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₂.ne'
  have h2i : ((a₂⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr ha₂).ne'
  have hsq : (((a₂ ^ 2)⁻¹ : ℝ) : ℂ) = cexp (-((2 : ℂ) * Real.log a₂)) := by
    have hlog : Real.log ((a₂ ^ 2)⁻¹) = -(2 * Real.log a₂) := by
      rw [Real.log_inv, Real.log_pow]; push_cast; rfl
    have hp : 0 < (a₂ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos ha₂)
    rw [show -((2 : ℂ) * Real.log a₂) = ((Real.log ((a₂ ^ 2)⁻¹) : ℝ) : ℂ) by
        rw [hlog]; push_cast; ring, ← ofReal_exp, Real.exp_log hp]
  rw [sp4Weyl2Weight_eq, sp4Rho_eq, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    sp4TorusPow_sp4A0Elem, sp4TorusPow_sp4A0Elem, cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2i,
    cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2, ← ofReal_log ha₁.le, ← ofReal_log ha₂.le,
    ← ofReal_log (inv_pos.mpr ha₂).le, Real.log_inv, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_neg, ← Complex.exp_neg, hsq, ← Complex.exp_add]
  congr 1; simp only [Prod.fst_add, Prod.snd_add, ofReal_neg]; ring

private lemma integral_neg_one_pow_mul (k : ℕ) (g : ℝ → ℂ) :
    (∫ t : ℝ, g ((-1 : ℝ) ^ k * t)) = ∫ t : ℝ, g t := by
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (-1 : ℝ) ^ (r + r) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    simp_rw [h1, one_mul]
  · have h1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    simp_rw [h1, neg_one_mul]
    exact MeasureTheory.integral_neg_eq_self g volume

/-- **Membership of `rankOneIntertwiningFun 0` in $I_{P_0}(w_{\alpha_1}\chi_{\delta,\lambda})$**
(`Sp4.tex` lines 1082, 1087): for every $f \in I_{P_0}(\chi_{\delta,\lambda})$,
$A(w_{\alpha_1}) f \in I_{P_0}(\chi_{(\delta_2,\delta_1), w_{\alpha_1}\lambda})$. -/
theorem rankOneIntertwiningFun_alpha1_mem {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (f : principalSeriesSpace δ lam) :
    rankOneIntertwiningFun 0 f.1 ∈ principalSeriesSpace (δ.2, δ.1) (sp4Weyl1Weight lam) := by
  rw [mem_principalSeriesSpace_iff]
  intro g m a n
  have hn_inv : ∀ h : Matrix.symplecticGroup (Fin 2) ℝ,
      rankOneIntertwiningFun 0 f.1 (h * n) = rankOneIntertwiningFun 0 f.1 h := fun h ↦ by
    obtain ⟨x₁, x₂, x₃, x₄, hn_eq⟩ := (mem_sp4UnipotentN0_iff n.1).mp n.2
    rw [rankOneIntertwiningFun_def, rankOneIntertwiningFun_def]
    simp only [↓reduceIte, hn_eq]
    have hstep : ∀ t : ℝ,
        f.1 (h * sp4N0Elem x₁ x₂ x₃ x₄ * wAlpha1 * PhiSl2 0 (sl2ChiNeg t)) =
          f.1 (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg (t - x₁))) := fun t ↦ by
      let n' : sp4UnipotentN0 := ⟨sp4N0Elem 0 (x₄ + 2 * t * x₃ + t ^ 2 * x₂) (-x₃ - t * x₂) x₂,
        mem_sp4UnipotentN0_iff _ |>.mpr ⟨0, x₄ + 2 * t * x₃ + t ^ 2 * x₂, -x₃ - t * x₂, x₂, rfl⟩⟩
      rw [mul_assoc h, mul_assoc h, sp4N0Elem_mul_wAlpha1_chiNeg, ← mul_assoc h, ← mul_assoc]
      have hf := mem_principalSeriesSpace_iff.mp f.2
        (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg (t - x₁))) 1 1 n'
      simpa [sp4PrincipalChar_def] using hf
    simp_rw [hstep]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun s ↦ f.1 (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg s))) x₁
  have ha_inv : ∀ h : Matrix.symplecticGroup (Fin 2) ℝ,
      rankOneIntertwiningFun 0 f.1 (h * a) =
        (((sp4TorusPow (sp4Weyl1Weight lam + sp4Rho) a)⁻¹ : ℂˣ) : ℂ) *
          rankOneIntertwiningFun 0 f.1 h := fun h ↦ by
    obtain ⟨a₁, a₂, ha₁, ha₂, ha_eq⟩ := (mem_sp4SplitTorusA0_iff a.1).mp a.2
    have ha_sub : a = ⟨sp4A0Elem ha₁ ha₂,
        mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₁, a₂, ha₁, ha₂, rfl⟩⟩ := Subtype.ext ha_eq
    let a' : sp4SplitTorusA0 :=
      ⟨sp4A0Elem ha₂ ha₁, mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₂, a₁, ha₂, ha₁, rfl⟩⟩
    rw [rankOneIntertwiningFun_def, rankOneIntertwiningFun_def]
    simp only [↓reduceIte, ha_eq]
    have hstep : ∀ t : ℝ,
        f.1 (h * sp4A0Elem ha₁ ha₂ * wAlpha1 * PhiSl2 0 (sl2ChiNeg t)) =
          (((sp4TorusPow (lam + sp4Rho) a')⁻¹ : ℂˣ) : ℂ) *
            f.1 (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg ((a₁ / a₂) * t))) := fun t ↦ by
      rw [mul_assoc h, mul_assoc h, sp4A0Elem_mul_wAlpha1_chiNeg ha₁ ha₂ t, ← mul_assoc h,
        ← mul_assoc]
      have hf := mem_principalSeriesSpace_iff.mp f.2
        (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg ((a₁ / a₂) * t))) 1 a' 1
      simpa [sp4PrincipalChar_def] using hf
    simp_rw [hstep]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left
        (fun s ↦ f.1 (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg s))) (a₁ / a₂),
      inv_div, abs_of_pos (div_pos ha₂ ha₁), Complex.real_smul, ← mul_assoc,
      mul_comm (((sp4TorusPow (lam + sp4Rho) a')⁻¹ : ℂˣ) : ℂ), ha_sub,
      torusPow_jacobian_alpha1 lam ha₁ ha₂]
  have hm_inv : ∀ h : Matrix.symplecticGroup (Fin 2) ℝ,
      rankOneIntertwiningFun 0 f.1 (h * m) =
        (((sp4CharDelta (δ.2, δ.1) m)⁻¹ : ℂˣ) : ℂ) *
          rankOneIntertwiningFun 0 f.1 h := fun h ↦ by
    obtain ⟨ε₁, ε₂, hm_sub⟩ := sp4CentralizerM_exists_sp4MElem m
    have hm_eq : (m : Matrix.symplecticGroup (Fin 2) ℝ) = sp4MElem ε₁ ε₂ :=
      congrArg Subtype.val hm_sub
    let m' : sp4CentralizerM := ⟨sp4MElem ε₂ ε₁, sp4MElem_mem_centralizerM ε₂ ε₁⟩
    rw [rankOneIntertwiningFun_def, rankOneIntertwiningFun_def]
    simp only [↓reduceIte, hm_eq]
    have hstep : ∀ t : ℝ,
        f.1 (h * sp4MElem ε₁ ε₂ * wAlpha1 * PhiSl2 0 (sl2ChiNeg t)) =
          (((sp4CharDelta δ m')⁻¹ : ℂˣ) : ℂ) *
            f.1 (h * wAlpha1 *
              PhiSl2 0 (sl2ChiNeg ((-1 : ℝ) ^ (ε₁.val + ε₂.val) * t))) := fun t ↦ by
      rw [mul_assoc h, mul_assoc h, sp4MElem_mul_wAlpha1_chiNeg ε₁ ε₂ t, ← mul_assoc h,
        ← mul_assoc]
      have hf := mem_principalSeriesSpace_iff.mp f.2
        (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg ((-1 : ℝ) ^ (ε₁.val + ε₂.val) * t))) m' 1 1
      simpa [sp4PrincipalChar_def] using hf
    have hch : (((sp4CharDelta δ m')⁻¹ : ℂˣ) : ℂ) =
        (((sp4CharDelta (δ.2, δ.1) m)⁻¹ : ℂˣ) : ℂ) := by
      rw [hm_sub, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
        sp4CharDelta_sp4MElem, sp4CharDelta_sp4MElem, add_comm (δ.1.val * ε₂.val)]
    simp_rw [hstep]
    rw [MeasureTheory.integral_const_mul,
      integral_neg_one_pow_mul (ε₁.val + ε₂.val)
        (fun s ↦ f.1 (h * wAlpha1 * PhiSl2 0 (sl2ChiNeg s))), hch]
  rw [hn_inv, ha_inv, hm_inv, sp4PrincipalChar_def, mul_inv_rev, Units.val_mul]
  ring

/-- **Membership of `rankOneIntertwiningFun 1` in $I_{P_0}(w_{\alpha_2}\chi_{\delta,\lambda})$**
(`Sp4.tex` lines 1087, 1102): for every $f \in I_{P_0}(\chi_{\delta,\lambda})$,
$A(w_{\alpha_2}) f \in I_{P_0}(\chi_{\delta, w_{\alpha_2}\lambda})$. -/
theorem rankOneIntertwiningFun_alpha2_mem {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (f : principalSeriesSpace δ lam) :
    rankOneIntertwiningFun 1 f.1 ∈ principalSeriesSpace δ (sp4Weyl2Weight lam) := by
  rw [mem_principalSeriesSpace_iff]
  intro g m a n
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hn_inv : ∀ h : Matrix.symplecticGroup (Fin 2) ℝ,
      rankOneIntertwiningFun 1 f.1 (h * n) = rankOneIntertwiningFun 1 f.1 h := fun h ↦ by
    obtain ⟨x₁, x₂, x₃, x₄, hn_eq⟩ := (mem_sp4UnipotentN0_iff n.1).mp n.2
    rw [rankOneIntertwiningFun_def, rankOneIntertwiningFun_def]
    simp only [h10, ↓reduceIte, hn_eq]
    have hstep : ∀ t : ℝ,
        f.1 (h * sp4N0Elem x₁ x₂ x₃ x₄ * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) =
          f.1 (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg (t - x₂))) := fun t ↦ by
      let u₁ : ℝ := -(x₃ + x₁ * x₂)
      let u₄ : ℝ := x₄ + 2 * x₁ * x₃ + x₁ ^ 2 * x₂
      let n' : sp4UnipotentN0 := ⟨sp4N0Elem (u₁ + t * x₁) 0 x₁ (u₄ - t * x₁ ^ 2),
        mem_sp4UnipotentN0_iff _ |>.mpr ⟨u₁ + t * x₁, 0, x₁, u₄ - t * x₁ ^ 2, rfl⟩⟩
      rw [mul_assoc h, mul_assoc h, sp4N0Elem_mul_wAlpha2_chiNeg, ← mul_assoc h, ← mul_assoc]
      have hf := mem_principalSeriesSpace_iff.mp f.2
        (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg (t - x₂))) 1 1 n'
      simp only [OneMemClass.coe_one, mul_one, sp4PrincipalChar_def, map_one, inv_one,
        Units.val_one, one_mul] at hf
      exact hf
    simp_rw [hstep]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun s ↦ f.1 (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg s))) x₂
  have ha_inv : ∀ h : Matrix.symplecticGroup (Fin 2) ℝ,
      rankOneIntertwiningFun 1 f.1 (h * a) =
        (((sp4TorusPow (sp4Weyl2Weight lam + sp4Rho) a)⁻¹ : ℂˣ) : ℂ) *
          rankOneIntertwiningFun 1 f.1 h := fun h ↦ by
    obtain ⟨a₁, a₂, ha₁, ha₂, ha_eq⟩ := (mem_sp4SplitTorusA0_iff a.1).mp a.2
    have ha_sub : a = ⟨sp4A0Elem ha₁ ha₂,
        mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₁, a₂, ha₁, ha₂, rfl⟩⟩ := Subtype.ext ha_eq
    let a' : sp4SplitTorusA0 := ⟨sp4A0Elem ha₁ (inv_pos.mpr ha₂),
      mem_sp4SplitTorusA0_iff _ |>.mpr ⟨a₁, a₂⁻¹, ha₁, inv_pos.mpr ha₂, rfl⟩⟩
    rw [rankOneIntertwiningFun_def, rankOneIntertwiningFun_def]
    simp only [h10, ↓reduceIte, ha_eq]
    have hstep : ∀ t : ℝ,
        f.1 (h * sp4A0Elem ha₁ ha₂ * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) =
          (((sp4TorusPow (lam + sp4Rho) a')⁻¹ : ℂˣ) : ℂ) *
            f.1 (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg (a₂ ^ 2 * t))) := fun t ↦ by
      rw [mul_assoc h, mul_assoc h, sp4A0Elem_mul_wAlpha2_chiNeg ha₁ ha₂ t, ← mul_assoc h,
        ← mul_assoc]
      have hf := mem_principalSeriesSpace_iff.mp f.2
        (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg (a₂ ^ 2 * t))) 1 a' 1
      simpa [sp4PrincipalChar_def] using hf
    simp_rw [hstep]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left
        (fun s ↦ f.1 (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg s))) (a₂ ^ 2),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha₂)), Complex.real_smul, ← mul_assoc,
      mul_comm (((sp4TorusPow (lam + sp4Rho) a')⁻¹ : ℂˣ) : ℂ), ha_sub,
      torusPow_jacobian_alpha2 lam ha₁ ha₂]
  have hm_inv : ∀ h : Matrix.symplecticGroup (Fin 2) ℝ,
      rankOneIntertwiningFun 1 f.1 (h * m) =
        (((sp4CharDelta δ m)⁻¹ : ℂˣ) : ℂ) * rankOneIntertwiningFun 1 f.1 h := fun h ↦ by
    obtain ⟨ε₁, ε₂, hm_sub⟩ := sp4CentralizerM_exists_sp4MElem m
    have hm_eq : (m : Matrix.symplecticGroup (Fin 2) ℝ) = sp4MElem ε₁ ε₂ :=
      congrArg Subtype.val hm_sub
    rw [rankOneIntertwiningFun_def, rankOneIntertwiningFun_def]
    simp only [h10, ↓reduceIte, hm_eq]
    have hstep : ∀ t : ℝ,
        f.1 (h * sp4MElem ε₁ ε₂ * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) =
          (((sp4CharDelta δ m)⁻¹ : ℂˣ) : ℂ) *
            f.1 (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) := fun t ↦ by
      rw [mul_assoc h, mul_assoc h, sp4MElem_mul_wAlpha2_chiNeg ε₁ ε₂ t, ← mul_assoc h,
        ← mul_assoc, hm_sub]
      have hf := mem_principalSeriesSpace_iff.mp f.2 (h * wAlpha2 * PhiSl2 1 (sl2ChiNeg t))
        ⟨sp4MElem ε₁ ε₂, sp4MElem_mem_centralizerM ε₁ ε₂⟩ 1 1
      simpa [sp4PrincipalChar_def] using hf
    simp_rw [hstep]
    rw [MeasureTheory.integral_const_mul]
  rw [hn_inv, ha_inv, hm_inv, sp4PrincipalChar_def, mul_inv_rev, Units.val_mul]
  ring

/-- **Rank-one Knapp–Stein intertwining operator $A(w_{\alpha_1}, \chi_{\delta,\lambda})$** on
$I_{P_0}(\chi_{\delta,\lambda})$ (`Sp4.tex` line 1087). -/
def principalIntertwiningAlpha1Fun (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ)
    (f : principalSeriesSpace δ lam) :
    principalSeriesSpace (δ.2, δ.1) (sp4Weyl1Weight lam) :=
  ⟨rankOneIntertwiningFun 0 f.1, rankOneIntertwiningFun_alpha1_mem f⟩

@[simp] theorem principalIntertwiningAlpha1Fun_apply (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ)
    (f : principalSeriesSpace δ lam) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (principalIntertwiningAlpha1Fun δ lam f).1 g = rankOneIntertwiningFun 0 f.1 g := (rfl)

/-- **Rank-one Knapp–Stein intertwining operator $A(w_{\alpha_2}, \chi_{\delta,\lambda})$** on
$I_{P_0}(\chi_{\delta,\lambda})$ (`Sp4.tex` line 1087). -/
def principalIntertwiningAlpha2Fun (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ)
    (f : principalSeriesSpace δ lam) :
    principalSeriesSpace δ (sp4Weyl2Weight lam) :=
  ⟨rankOneIntertwiningFun 1 f.1, rankOneIntertwiningFun_alpha2_mem f⟩

@[simp] theorem principalIntertwiningAlpha2Fun_apply (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ)
    (f : principalSeriesSpace δ lam) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (principalIntertwiningAlpha2Fun δ lam f).1 g = rankOneIntertwiningFun 1 f.1 g := (rfl)

/-- Longest Weyl element action $w_0 = w_{\alpha_2} w_{\alpha_1} w_{\alpha_2} w_{\alpha_1}$ on
$\mathfrak{a}_{\mathbb{C}}^* \cong \mathbb{C}^2$ (`Sp4.tex` line 1050). -/
@[expose] def sp4Weyl0Weight (lam : ℂ × ℂ) : ℂ × ℂ :=
  sp4Weyl2Weight (sp4Weyl1Weight (sp4Weyl2Weight (sp4Weyl1Weight lam)))

@[simp] theorem sp4Weyl0Weight_eq (lam : ℂ × ℂ) : sp4Weyl0Weight lam = -lam := rfl

/-- **Long Knapp–Stein intertwining operator $A(w_0, \chi_{\delta,\lambda})$** via the 4-fold
Langlands decomposition $w_0 = w_{\alpha_2} w_{\alpha_1} w_{\alpha_2} w_{\alpha_1}$
(`Sp4.tex` lines 1050–1054). -/
def principalLongIntertwiningFun (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ)
    (f : principalSeriesSpace δ lam) :
    principalSeriesSpace δ (sp4Weyl0Weight lam) :=
  principalIntertwiningAlpha2Fun δ (sp4Weyl1Weight (sp4Weyl2Weight (sp4Weyl1Weight lam)))
    (principalIntertwiningAlpha1Fun (δ.2, δ.1) (sp4Weyl2Weight (sp4Weyl1Weight lam))
      (principalIntertwiningAlpha2Fun (δ.2, δ.1) (sp4Weyl1Weight lam)
        (principalIntertwiningAlpha1Fun δ lam f)))

/-- **Global $Sp(4,\mathbb{R})$-intertwining property** of $A(w_{\alpha_1})$, $A(w_{\alpha_2})$,
and $A(w_0)$ with the left regular principal series representation `principalSeriesRep`. -/
theorem principalIntertwining_intertwines (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) (f : principalSeriesSpace δ lam) :
    principalIntertwiningAlpha1Fun δ lam (principalSeriesRep δ lam g f) =
      principalSeriesRep (δ.2, δ.1) (sp4Weyl1Weight lam) g
        (principalIntertwiningAlpha1Fun δ lam f) ∧
    principalIntertwiningAlpha2Fun δ lam (principalSeriesRep δ lam g f) =
      principalSeriesRep δ (sp4Weyl2Weight lam) g
        (principalIntertwiningAlpha2Fun δ lam f) ∧
    principalLongIntertwiningFun δ lam (principalSeriesRep δ lam g f) =
      principalSeriesRep δ (sp4Weyl0Weight lam) g
        (principalLongIntertwiningFun δ lam f) := by
  have h1 : ∀ (δ' : ZMod 2 × ZMod 2) (μ : ℂ × ℂ) (f' : principalSeriesSpace δ' μ),
      principalIntertwiningAlpha1Fun δ' μ (principalSeriesRep δ' μ g f') =
        principalSeriesRep (δ'.2, δ'.1) (sp4Weyl1Weight μ) g
          (principalIntertwiningAlpha1Fun δ' μ f') := fun δ' μ f' ↦ by
    ext h
    simp [principalIntertwiningAlpha1Fun_apply, rankOneIntertwiningFun_def, mul_assoc]
  have h2 : ∀ (δ' : ZMod 2 × ZMod 2) (μ : ℂ × ℂ) (f' : principalSeriesSpace δ' μ),
      principalIntertwiningAlpha2Fun δ' μ (principalSeriesRep δ' μ g f') =
        principalSeriesRep δ' (sp4Weyl2Weight μ) g
          (principalIntertwiningAlpha2Fun δ' μ f') := fun δ' μ f' ↦ by
    ext h
    simp [principalIntertwiningAlpha2Fun_apply, rankOneIntertwiningFun_def, mul_assoc]
  refine ⟨h1 δ lam f, h2 δ lam f, ?_⟩
  dsimp only [principalLongIntertwiningFun]
  rw [h1, h2, h1, h2]
  rfl

theorem principalSeriesSpace_ext_embedK {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    {f₁ f₂ : principalSeriesSpace δ lam}
    (h : ∀ u : Matrix.unitaryGroup (Fin 2) ℂ, f₁.1 (embedK u) = f₂.1 (embedK u)) :
    f₁ = f₂ :=
  (principalSeriesRestrictEquiv δ lam).injective (Subtype.ext (funext fun u ↦ by
    rw [principalSeriesRestrictEquiv_apply, principalSeriesRestrictEquiv_apply, h u]))

/-- Lifted Wigner $D$-basis function $W^{(j,n)}_{m_1,m_2} \in I_{P_0}(\chi_{\delta,\lambda})$ via
the Iwasawa isomorphism $I_{P_0}(\chi_{\delta,\lambda}) \simeq_l C_\delta(K)$ (`Sp4.tex`
lines 767, 807, 1051) when $W^{(j,n)}_{m_1,m_2} \in C_\delta(K)$, and $0$ otherwise. -/
def principalWignerBasis (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ) (j n m₁ m₂ : ℚ) :
    principalSeriesSpace δ lam :=
  @dite _ (wignerD j n m₁ m₂ ∈ compactInducedSpace δ) (Classical.dec _)
    (fun h ↦ (principalSeriesRestrictEquiv δ lam).symm ⟨wignerD j n m₁ m₂, h⟩)
    (fun _ ↦ 0)

theorem principalWignerBasis_embedK {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ)
    {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁)
    (hm₂ : m₂ ∈ admissibleM j n δ) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) = wignerD j n m₁ m₂ u := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hwm₂ : IsWeight j m₂ := (mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm₂).1
  have hk : (j, n) ∈ admissibleKTypes δ := by
    obtain ⟨⟨d, hjd⟩, ⟨s, hns⟩⟩ := (isSpinCharge_iff j n).mp hsc
    obtain ⟨_, _, p, hjm₂⟩ := (isWeight_iff j m₂).mp hwm₂
    obtain ⟨_, hd1, hd2⟩ := mem_admissibleM_iff.mp hm₂
    have hf2j : ⌊2 * j⌋ = (d : ℤ) := by
      rw [hjd, show (2 : ℚ) * ((d : ℚ) / 2) = ((d : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
    have hf2n : ⌊2 * n⌋ = 2 * s - (d : ℤ) := by
      rw [show 2 * n = ((2 * s - (d : ℤ) : ℤ) : ℚ) by push_cast; linarith, Int.floor_intCast]
    have hfnm : ⌊n - m₂⌋ = s + p - (d : ℤ) := by
      rw [show n - m₂ = ((s + p - (d : ℤ) : ℤ) : ℚ) by push_cast; linarith, Int.floor_intCast]
    have hfnp : ⌊n + m₂⌋ = s - (p : ℤ) := by
      rw [show n + m₂ = ((s - (p : ℤ) : ℤ) : ℚ) by push_cast; linarith, Int.floor_intCast]
    rw [mem_admissibleKTypes_iff]
    refine ⟨hsc, ?_, ?_⟩
    · rw [hf2j, ← hd1, ← hd2, hfnm, hfnp]; push_cast
      rw [show (s : ZMod 2) + p - d + ((s : ZMod 2) - p) = (1 + 1 : ZMod 2) * s - d by ring]
      simp [show (1 + 1 : ZMod 2) = 0 from rfl, CharTwo.neg_eq]
    · rw [hf2n, ← hd1, ← hd2, hfnm, hfnp]; push_cast; ring
  have hmem : wignerD j n m₁ m₂ ∈ compactInducedSpace δ :=
    (wignerD_mem_compactInducedSpace_iff hsc hm₁ hwm₂ δ).mpr ⟨hk, hm₂⟩
  dsimp only [principalWignerBasis]
  simp only [hmem, ↓reduceDIte]
  have h1 := principalSeriesRestrictEquiv_symm_apply_kan δ lam ⟨wignerD j n m₁ m₂, hmem⟩ u 1 1
  simpa using h1

private lemma principalIntertwiningAlpha1Fun_wignerBasis_embedK_full
    {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (hre : 0 < (lam.1 - lam.2).re) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    (principalIntertwiningAlpha1Fun δ lam (principalWignerBasis δ lam j n m₁ m₂)).1 (embedK u) =
      ∑ m₃ ∈ weightFinset j,
        intertwiningS j n m₃ m₂ ((lam.1 - lam.2 + 1) / 2) * wignerD j n m₁ m₃ u := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hwm₂ : IsWeight j m₂ := (mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm₂).1
  set z : ℂ := (lam.1 - lam.2 + 1) / 2
  have hz : 1 / 2 < z.re := by
    dsimp only [z]
    have hdiv : ((lam.1 - lam.2 + 1) / 2).re = ((lam.1 - lam.2).re + 1) / 2 := by
      simp [add_div]
    linarith
  rw [principalIntertwiningAlpha1Fun_apply, rankOneIntertwiningFun_def]
  simp only [↓reduceIte]
  have hstep : ∀ t : ℝ,
      (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u * wAlpha1 * PhiSl2 0 (sl2ChiNeg t)) =
        ∑ m₃ ∈ weightFinset j, wignerD j n m₁ m₃ u *
          ∑ m₄ ∈ weightFinset j, ∑ m₅ ∈ weightFinset j,
            (ratChangeM j n m₃ m₄ * ratChangeN j n m₅ m₂) *
              (((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
                wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0)) := fun t ↦ by
    rw [rankOneIntertwining_integrand_alpha1, principalWignerBasis_embedK lam hsc hm₁ hm₂,
      wignerD_mul hsc hm₁ hwm₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₃ hm₃_mem ↦ ?_
    have hwm₃ : IsWeight j m₃ := (mem_weightFinset_iff hj).mp hm₃_mem
    rw [wignerD_diagonalize_alpha1 hsc hwm₃ hwm₂ t,
      mul_left_comm (((1 + t ^ 2 : ℝ) : ℂ) ^ (-z))]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₄ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₅ _ ↦ ?_; ring
  simp_rw [hstep]
  rw [integral_sum _ fun m₃ hm₃_mem ↦
    Integrable.const_mul (integrable_sum _ fun m₄ hm₄_mem ↦
      integrable_sum _ fun m₅ hm₅_mem ↦
        (integrable_singularIntegral_alpha1 hsc ((mem_weightFinset_iff hj).mp hm₄_mem)
          ((mem_weightFinset_iff hj).mp hm₅_mem) hz).const_mul _) _]
  refine Finset.sum_congr rfl fun m₃ _ ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    integral_sum _ fun m₄ hm₄_mem ↦
      integrable_sum _ fun m₅ hm₅_mem ↦
        (integrable_singularIntegral_alpha1 hsc ((mem_weightFinset_iff hj).mp hm₄_mem)
          ((mem_weightFinset_iff hj).mp hm₅_mem) hz).const_mul _]
  have hinter : (∑ m₄ ∈ weightFinset j, ∫ t : ℝ, ∑ m₅ ∈ weightFinset j,
        (ratChangeM j n m₃ m₄ * ratChangeN j n m₅ m₂) *
          (((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
            wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0))) =
      intertwiningS j n m₃ m₂ z := by
    rw [intertwiningS_def]
    refine Finset.sum_congr rfl fun m₄ hm₄_mem ↦ ?_
    have hwm₄ : IsWeight j m₄ := (mem_weightFinset_iff hj).mp hm₄_mem
    rw [integral_sum _ fun m₅ hm₅_mem ↦
      (integrable_singularIntegral_alpha1 hsc hwm₄
        ((mem_weightFinset_iff hj).mp hm₅_mem) hz).const_mul _]
    have hsum5 : ∀ m₅ ∈ weightFinset j,
        (∫ t : ℝ, (ratChangeM j n m₃ m₄ * ratChangeN j n m₅ m₂) *
          (((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
            wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0))) =
          if m₄ = m₅ then
            ratChangeM j n m₃ m₄ * ratChangeN j n m₄ m₂ * I ^ (-⌊2 * m₄⌋) *
              intertwiningQ z (m₄ : ℂ)
          else 0 := fun m₅ hm₅_mem ↦ by
      rw [MeasureTheory.integral_const_mul,
        singularIntegral_alpha1 hsc hwm₄ ((mem_weightFinset_iff hj).mp hm₅_mem) hz]
      split_ifs with hm45
      · subst hm45; ring
      · simp
    rw [Finset.sum_congr rfl hsum5, Finset.sum_ite_eq, ite_true_eq hm₄_mem]
  rw [hinter, mul_comm]

/-- **Parity vanishing of $S^{j,n}_{m_3,m_2}(z)$ outside $\mathtt{M}(j,n;\delta_2,\delta_1)$**
(`Sp4.tex` lines 1116–1137, ): for $m_2 \in \mathtt{M}(j,n;\delta_1,\delta_2)$
and $m_3 \notin \mathtt{M}(j,n;\delta_2,\delta_1)$, $S^{j,n}_{m_3,m_2}(z) = 0$ on the convergence
half-plane $\mathrm{Re}(z) > 1/2$. -/
theorem intertwiningS_eq_zero_of_not_mem_admissibleM {δ : ZMod 2 × ZMod 2}
    {j n m₃ m₂ : ℚ} (hsc : IsSpinCharge j n) (hm₂ : m₂ ∈ admissibleM j n δ)
    (hm₃ : IsWeight j m₃) (hm₃_not : m₃ ∉ admissibleM j n (δ.2, δ.1))
    {z : ℂ} (hz : 1 / 2 < z.re) :
    intertwiningS j n m₃ m₂ z = 0 := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hmj : IsWeight j j := (isWeight_iff j j).mpr ⟨by
    obtain ⟨d, rfl⟩ := hj; linarith [Nat.cast_nonneg (α := ℚ) d], le_rfl, 0, by simp⟩
  let lam : ℂ × ℂ := (2 * z - 1, 0)
  have hlam_z : (lam.1 - lam.2 + 1) / 2 = z := by dsimp only [lam]; ring
  have hre : 0 < (lam.1 - lam.2).re := by
    dsimp only [lam]
    have h1 : (2 * z - 1 - 0).re = 2 * z.re - 1 := by simp
    linarith
  let F := principalSeriesRestrictEquiv (δ.2, δ.1) (sp4Weyl1Weight lam)
    (principalIntertwiningAlpha1Fun δ lam (principalWignerBasis δ lam j n j m₂))
  have hF_eval : ∀ u : Matrix.unitaryGroup (Fin 2) ℂ,
      F.1 u = ∑ m' ∈ weightFinset j, intertwiningS j n m' m₂ z * wignerD j n j m' u := fun u ↦ by
    dsimp only [F]
    rw [principalSeriesRestrictEquiv_apply,
      principalIntertwiningAlpha1Fun_wignerBasis_embedK_full hsc hmj hm₂ hre u, hlam_z]
  let idxType := {s : ℚ × ℚ × ℚ × ℚ //
    IsSpinCharge s.1 s.2.1 ∧ IsWeight s.1 s.2.2.1 ∧ IsWeight s.1 s.2.2.2}
  let emb : {m' // m' ∈ weightFinset j} → idxType := fun m' ↦
    ⟨(j, n, j, m'.1), hsc, hmj, (mem_weightFinset_iff hj).mp m'.2⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (by simpa [emb] using congrArg Subtype.val hab)
  have hlin := linearIndependent_wignerD.comp emb hemb_inj
  have hcoeff_eq : ∀ ε₁ ε₂ : ZMod 2,
      ((-1 : ℂ) ^ (-(⌊n - m₃⌋ * (ε₁.val : ℤ)) - ⌊n + m₃⌋ * (ε₂.val : ℤ)) -
        (-1 : ℂ) ^ (δ.2.val * ε₁.val + δ.1.val * ε₂.val)) *
          intertwiningS j n m₃ m₂ z = 0 := fun ε₁ ε₂ ↦ by
    have hfun : ∑ m' : {m' // m' ∈ weightFinset j},
        (((-1 : ℂ) ^ (-(⌊n - m'.1⌋ * (ε₁.val : ℤ)) - ⌊n + m'.1⌋ * (ε₂.val : ℤ)) -
          (-1 : ℂ) ^ (δ.2.val * ε₁.val + δ.1.val * ε₂.val)) *
            intertwiningS j n m'.1 m₂ z) •
          (fun u ↦ wignerD j n j m'.1 u) = 0 := by
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort (weightFinset j) fun m' ↦
        ((-1 : ℂ) ^ (-(⌊n - m'⌋ * (ε₁.val : ℤ)) - ⌊n + m'⌋ * (ε₂.val : ℤ)) -
          (-1 : ℂ) ^ (δ.2.val * ε₁.val + δ.1.val * ε₂.val)) *
            intertwiningS j n m' m₂ z * wignerD j n j m' u]
      have hM := mem_compactInducedSpace_iff.mp F.2 u ε₁ ε₂
      rw [hF_eval (u * u2CentralizerElem ε₁ ε₂), hF_eval u, Finset.mul_sum] at hM
      have hW : ∑ m' ∈ weightFinset j,
          intertwiningS j n m' m₂ z * wignerD j n j m' (u * u2CentralizerElem ε₁ ε₂) =
        ∑ m' ∈ weightFinset j,
          (-1 : ℂ) ^ (-(⌊n - m'⌋ * (ε₁.val : ℤ)) - ⌊n + m'⌋ * (ε₂.val : ℤ)) *
            intertwiningS j n m' m₂ z * wignerD j n j m' u :=
        Finset.sum_congr rfl fun m' hm' ↦ by
          rw [wignerD_mul_u2CentralizerElem hsc hmj ((mem_weightFinset_iff hj).mp hm') u ε₁ ε₂]
          ring
      rw [hW] at hM
      have hsub := sub_eq_zero.mpr hM
      rw [← Finset.sum_sub_distrib] at hsub
      refine (Finset.sum_congr rfl fun m' _ ↦ ?_).trans hsub
      ring
    have hm₃_wf : m₃ ∈ weightFinset j := (mem_weightFinset_iff hj).mpr hm₃
    exact linearIndependent_iff'.mp hlin Finset.univ _ hfun ⟨m₃, hm₃_wf⟩ (Finset.mem_univ _)
  have hm₃_wf : m₃ ∈ weightFinset j := (mem_weightFinset_iff hj).mpr hm₃
  have hnot_and : ¬(((⌊n - m₃⌋ : ℤ) : ZMod 2) = δ.2 ∧ ((⌊n + m₃⌋ : ℤ) : ZMod 2) = δ.1) :=
    fun h ↦ hm₃_not (mem_admissibleM_iff.mpr ⟨hm₃_wf, h⟩)
  have hsign : ∀ (k : ℤ) (d : ZMod 2), ((k : ZMod 2) ≠ d) →
      (-1 : ℂ) ^ (-k) - (-1 : ℂ) ^ d.val ≠ 0 := fun k d hne ↦ by
    rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have hk0 : (((a + a : ℤ) : ZMod 2)) = 0 := by
        push_cast; exact CharTwo.add_self_eq_zero _
      have hd1 : d = 1 := by
        rcases zmod2_eq_zero_or_one d with rfl | rfl
        · exact absurd hk0 hne
        · rfl
      rw [hd1, zmod2_val_one, show -(a + a) = 2 * (-a) by ring, zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]; norm_num
    · have hk1 : (((2 * a + 1 : ℤ) : ZMod 2)) = 1 := by
        rw [show (2 * a + 1 : ℤ) = a + a + 1 by ring]; push_cast
        rw [CharTwo.add_self_eq_zero, zero_add]
      have hd0 : d = 0 := by
        rcases zmod2_eq_zero_or_one d with rfl | rfl
        · rfl
        · exact absurd hk1 hne
      rw [hd0, ZMod.val_zero, pow_zero, show -(2 * a + 1) = 2 * (-a - 1) + 1 by ring,
        zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow, one_mul, zpow_one]; norm_num
  by_cases hd1 : ((⌊n - m₃⌋ : ℤ) : ZMod 2) = δ.2
  · have hd2 : ((⌊n + m₃⌋ : ℤ) : ZMod 2) ≠ δ.1 := fun h ↦ hnot_and ⟨hd1, h⟩
    have hc := hcoeff_eq 0 1
    simp only [ZMod.val_zero, zmod2_val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      neg_zero, zero_sub, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hsign _ _ hd2)
  · have hc := hcoeff_eq 1 0
    simp only [ZMod.val_zero, zmod2_val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      sub_zero, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hsign _ _ hd1)

/-- **Proposition 6.1, Equation `(\ref{A1})` (, `Sp4.tex`
line 1075)**: action of $A(w_{\alpha_1}, \chi_{\delta,\lambda})$ on $W^{(j,n)}_{m_1,m_2}$ for
$\mathrm{Re}(\lambda_1 - \lambda_2) > 0$. -/
theorem principalIntertwiningAlpha1Fun_wignerBasis {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁)
    (hm₂ : m₂ ∈ admissibleM j n δ) (hre : 0 < (lam.1 - lam.2).re) :
    principalIntertwiningAlpha1Fun δ lam (principalWignerBasis δ lam j n m₁ m₂) =
      ∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
        intertwiningS j n m₃ m₂ ((lam.1 - lam.2 + 1) / 2) •
          principalWignerBasis (δ.2, δ.1) (sp4Weyl1Weight lam) j n m₁ m₃ := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hz : 1 / 2 < ((lam.1 - lam.2 + 1) / 2).re := by
    have hdiv : ((lam.1 - lam.2 + 1) / 2).re = ((lam.1 - lam.2).re + 1) / 2 := by simp [add_div]
    linarith
  apply principalSeriesSpace_ext_embedK; intro u
  rw [principalIntertwiningAlpha1Fun_wignerBasis_embedK_full hsc hm₁ hm₂ hre u]
  have hrhs : (∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
        intertwiningS j n m₃ m₂ ((lam.1 - lam.2 + 1) / 2) •
          principalWignerBasis (δ.2, δ.1) (sp4Weyl1Weight lam) j n m₁ m₃).1 (embedK u) =
      ∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
        intertwiningS j n m₃ m₂ ((lam.1 - lam.2 + 1) / 2) * wignerD j n m₁ m₃ u := by
    rw [principalSeriesSpace_sum_apply]
    refine Finset.sum_congr rfl fun m₃ hm₃ ↦ ?_
    rw [principalSeriesSpace_smul_apply,
      principalWignerBasis_embedK (sp4Weyl1Weight lam) hsc hm₁ hm₃ u]
  rw [hrhs]
  symm
  refine Finset.sum_subset (fun m₃ hm₃ ↦ (mem_admissibleM_iff.mp hm₃).1) fun m₃ hm₃_wf hm₃_not ↦ ?_
  rw [intertwiningS_eq_zero_of_not_mem_admissibleM hsc hm₂
    ((mem_weightFinset_iff hj).mp hm₃_wf) hm₃_not hz, zero_mul]

/-- **Proposition 6.1, Equation `(\ref{A2})` / `(\ref{A4})` (,
`Sp4.tex` lines 1076, 1078)**: diagonal action of $A(w_{\alpha_2}, \chi_{\delta,\lambda})$ on
$W^{(j,n)}_{m_1,m_2}$ for $\mathrm{Re}(\lambda_2) > 0$. -/
theorem principalIntertwiningAlpha2Fun_wignerBasis {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁)
    (hm₂ : m₂ ∈ admissibleM j n δ) (hre : 0 < lam.2.re) :
    principalIntertwiningAlpha2Fun δ lam (principalWignerBasis δ lam j n m₁ m₂) =
      ratIntertwiningT n m₂ ((lam.2 + 1) / 2) •
        principalWignerBasis δ (sp4Weyl2Weight lam) j n m₁ m₂ := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hwm₂ : IsWeight j m₂ := (mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm₂).1
  have hm₂_wf : m₂ ∈ weightFinset j := (mem_admissibleM_iff.mp hm₂).1
  have hz : 1 / 2 < ((lam.2 + 1) / 2).re := by
    have hdiv : ((lam.2 + 1) / 2).re = (lam.2.re + 1) / 2 := by simp [add_div]
    linarith
  apply principalSeriesSpace_ext_embedK; intro u
  rw [principalIntertwiningAlpha2Fun_apply, principalSeriesSpace_smul_apply,
    principalWignerBasis_embedK (sp4Weyl2Weight lam) hsc hm₁ hm₂ u,
    rankOneIntertwiningFun_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]
  have hstep : ∀ t : ℝ,
      (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) =
        ∑ m₃ ∈ weightFinset j, wignerD j n m₁ m₃ u *
          (((1 + t ^ 2 : ℝ) : ℂ) ^ (-((lam.2 + 1) / 2)) *
            wignerD j n m₃ m₂ (u2Euler (-Real.pi / 2 - (-Real.arctan t))
              (Real.pi / 2 + (-Real.arctan t)) 0 0)) := fun t ↦ by
    rw [rankOneIntertwining_integrand_alpha2, principalWignerBasis_embedK lam hsc hm₁ hm₂,
      wignerD_mul hsc hm₁ hwm₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₃ _ ↦ by ring
  simp_rw [hstep]
  rw [integral_sum _ fun m₃ hm₃_mem ↦
    (integrable_singularIntegral_alpha2 hsc ((mem_weightFinset_iff hj).mp hm₃_mem)
      hwm₂ hz).const_mul _]
  have hsum3 : ∀ m₃ ∈ weightFinset j,
      (∫ t : ℝ, wignerD j n m₁ m₃ u *
        (((1 + t ^ 2 : ℝ) : ℂ) ^ (-((lam.2 + 1) / 2)) *
          wignerD j n m₃ m₂ (u2Euler (-Real.pi / 2 - (-Real.arctan t))
            (Real.pi / 2 + (-Real.arctan t)) 0 0))) =
        if m₃ = m₂ then ratIntertwiningT n m₂ ((lam.2 + 1) / 2) * wignerD j n m₁ m₂ u else 0 :=
    fun m₃ hm₃_mem ↦ by
      rw [MeasureTheory.integral_const_mul,
        singularIntegral_alpha2 hsc ((mem_weightFinset_iff hj).mp hm₃_mem) hwm₂ hz]
      split_ifs with hm32
      · subst hm32; ring
      · simp
  rw [Finset.sum_congr rfl hsum3, Finset.sum_ite_eq', ite_true_eq hm₂_wf]

private lemma rankOneIntertwiningFun_integrable_alpha1_wignerBasis
    {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (hre : 0 < (lam.1 - lam.2).re) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    Integrable (fun t : ℝ ↦ (principalWignerBasis δ lam j n m₁ m₂).1
      (embedK u * wAlpha1 * PhiSl2 0 (sl2ChiNeg t))) := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hwm₂ : IsWeight j m₂ := (mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm₂).1
  have hz : 1 / 2 < ((lam.1 - lam.2 + 1) / 2).re := by
    have hdiv : ((lam.1 - lam.2 + 1) / 2).re = ((lam.1 - lam.2).re + 1) / 2 := by simp [add_div]
    linarith
  refine (integrable_sum (weightFinset j) fun m₃ hm₃_mem ↦
    Integrable.const_mul (integrable_sum (weightFinset j) fun m₄ hm₄_mem ↦
      integrable_sum (weightFinset j) fun m₅ hm₅_mem ↦
        (integrable_singularIntegral_alpha1 hsc ((mem_weightFinset_iff hj).mp hm₄_mem)
          ((mem_weightFinset_iff hj).mp hm₅_mem) hz).const_mul
            (ratChangeM j n m₃ m₄ * ratChangeN j n m₅ m₂))
      (wignerD j n m₁ m₃ u)).congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [rankOneIntertwining_integrand_alpha1, principalWignerBasis_embedK lam hsc hm₁ hm₂,
    wignerD_mul hsc hm₁ hwm₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₃ hm₃_mem ↦ ?_
  rw [wignerD_diagonalize_alpha1 hsc ((mem_weightFinset_iff hj).mp hm₃_mem) hwm₂ t,
    mul_left_comm (((1 + t ^ 2 : ℝ) : ℂ) ^ (-((lam.1 - lam.2 + 1) / 2)))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₄ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₅ _ ↦ ?_; ring

private lemma rankOneIntertwiningFun_integrable_alpha2_wignerBasis
    {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (hre : 0 < lam.2.re) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    Integrable (fun t : ℝ ↦ (principalWignerBasis δ lam j n m₁ m₂).1
      (embedK u * wAlpha2 * PhiSl2 1 (sl2ChiNeg t))) := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hwm₂ : IsWeight j m₂ := (mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm₂).1
  have hz : 1 / 2 < ((lam.2 + 1) / 2).re := by
    have hdiv : ((lam.2 + 1) / 2).re = (lam.2.re + 1) / 2 := by simp [add_div]
    linarith
  refine (integrable_sum (weightFinset j) fun m₃ hm₃_mem ↦
    (integrable_singularIntegral_alpha2 hsc ((mem_weightFinset_iff hj).mp hm₃_mem)
      hwm₂ hz).const_mul (wignerD j n m₁ m₃ u)).congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [rankOneIntertwining_integrand_alpha2, principalWignerBasis_embedK lam hsc hm₁ hm₂,
    wignerD_mul hsc hm₁ hwm₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₃ _ ↦ by ring

/-- **Proposition 6.1 (, `Sp4.tex` lines 1050–1080)**: 4-fold
factorization of the long intertwining operator $A(w_0, \chi_{\delta,\lambda})$ on any Wigner
basis vector $W^{(j,n)}_{\mu, m_1} \in I_{P_0}(\chi_{\delta,\lambda})$ in the positive chamber
$\mathrm{Re}(\lambda_1 - \lambda_2) > 0, \mathrm{Re}(\lambda_2) > 0$ (repaired for general
$\delta \in (\mathbb{Z}/2\mathbb{Z})^2$ so the outer sum ranges over
$m_2 \in \mathtt{M}(j,n;\delta_1,\delta_2)$ and the inner sum over
$m_3 \in \mathtt{M}(j,n;\delta_2,\delta_1)$). -/
theorem principalLongIntertwiningFun_wignerBasis {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    {j n μ m₁ : ℚ} (hsc : IsSpinCharge j n) (hμ : IsWeight j μ)
    (hm₁ : m₁ ∈ admissibleM j n δ) (hre12 : 0 < (lam.1 - lam.2).re) (hre2 : 0 < lam.2.re) :
    principalLongIntertwiningFun δ lam (principalWignerBasis δ lam j n μ m₁) =
      ∑ m₂ ∈ admissibleM j n δ,
        (ratIntertwiningT n m₂ ((lam.2 + 1) / 2) *
          ∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
            intertwiningS j n m₂ m₃ ((lam.1 + lam.2 + 1) / 2) *
              ratIntertwiningT n m₃ ((lam.1 + 1) / 2) *
              intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2)) •
          principalWignerBasis δ (sp4Weyl0Weight lam) j n μ m₂ := by
  have hre1 : 0 < lam.1.re := by
    have hsub : (lam.1 - lam.2).re = lam.1.re - lam.2.re := Complex.sub_re _ _
    linarith
  have hre_add : 0 < (lam.2 - -lam.1).re := by
    have hsub : (lam.2 - -lam.1).re = lam.2.re + lam.1.re := by simp
    linarith
  have hlin1 : ∀ {δ' : ZMod 2 × ZMod 2} {ν : ℂ × ℂ} (hν : 0 < (ν.1 - ν.2).re)
      (S : Finset ℚ) (hS : S ⊆ admissibleM j n δ') (c : ℚ → ℂ),
      principalIntertwiningAlpha1Fun δ' ν
        (∑ m ∈ S, c m • principalWignerBasis δ' ν j n μ m) =
        ∑ m ∈ S, c m • principalIntertwiningAlpha1Fun δ' ν
          (principalWignerBasis δ' ν j n μ m) := fun {δ' ν} hν S hS c ↦ by
    apply principalSeriesSpace_ext_embedK; intro u
    rw [principalIntertwiningAlpha1Fun_apply, rankOneIntertwiningFun_def]
    simp only [↓reduceIte]
    have hsum_in : ∀ t : ℝ, (∑ m ∈ S, c m • principalWignerBasis δ' ν j n μ m).1
        (embedK u * wAlpha1 * PhiSl2 0 (sl2ChiNeg t)) =
        ∑ m ∈ S, c m * (principalWignerBasis δ' ν j n μ m).1
          (embedK u * wAlpha1 * PhiSl2 0 (sl2ChiNeg t)) := fun t ↦ by
      rw [principalSeriesSpace_sum_apply]
      exact Finset.sum_congr rfl fun m _ ↦ principalSeriesSpace_smul_apply _ _ _
    simp_rw [hsum_in]
    rw [integral_sum _ fun m hm ↦
      (rankOneIntertwiningFun_integrable_alpha1_wignerBasis hsc hμ (hS hm) hν u).const_mul _,
      principalSeriesSpace_sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [principalSeriesSpace_smul_apply, principalIntertwiningAlpha1Fun_apply,
        rankOneIntertwiningFun_def]
      simp [MeasureTheory.integral_const_mul]
  have hlin2 : ∀ {δ' : ZMod 2 × ZMod 2} {ν : ℂ × ℂ} (hν : 0 < ν.2.re)
      (S : Finset ℚ) (hS : S ⊆ admissibleM j n δ') (c : ℚ → ℂ),
      principalIntertwiningAlpha2Fun δ' ν
        (∑ m ∈ S, c m • principalWignerBasis δ' ν j n μ m) =
        ∑ m ∈ S, c m • principalIntertwiningAlpha2Fun δ' ν
          (principalWignerBasis δ' ν j n μ m) := fun {δ' ν} hν S hS c ↦ by
    apply principalSeriesSpace_ext_embedK; intro u
    rw [principalIntertwiningAlpha2Fun_apply, rankOneIntertwiningFun_def]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    have hsum_in : ∀ t : ℝ, (∑ m ∈ S, c m • principalWignerBasis δ' ν j n μ m).1
        (embedK u * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) =
        ∑ m ∈ S, c m * (principalWignerBasis δ' ν j n μ m).1
          (embedK u * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) := fun t ↦ by
      rw [principalSeriesSpace_sum_apply]
      exact Finset.sum_congr rfl fun m _ ↦ principalSeriesSpace_smul_apply _ _ _
    simp_rw [hsum_in]
    rw [integral_sum _ fun m hm ↦
      (rankOneIntertwiningFun_integrable_alpha2_wignerBasis hsc hμ (hS hm) hν u).const_mul _,
      principalSeriesSpace_sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [principalSeriesSpace_smul_apply, principalIntertwiningAlpha2Fun_apply,
        rankOneIntertwiningFun_def]
      simp [MeasureTheory.integral_const_mul, h10]
  let w121 : ℂ × ℂ := sp4Weyl1Weight (sp4Weyl2Weight (sp4Weyl1Weight lam))
  change principalIntertwiningAlpha2Fun δ w121
      (principalIntertwiningAlpha1Fun (δ.2, δ.1) (sp4Weyl2Weight (sp4Weyl1Weight lam))
        (principalIntertwiningAlpha2Fun (δ.2, δ.1) (sp4Weyl1Weight lam)
          (principalIntertwiningAlpha1Fun δ lam (principalWignerBasis δ lam j n μ m₁)))) =
    ∑ m₂ ∈ admissibleM j n δ,
      (ratIntertwiningT n m₂ ((lam.2 + 1) / 2) *
        ∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
          intertwiningS j n m₂ m₃ ((lam.1 + lam.2 + 1) / 2) *
            ratIntertwiningT n m₃ ((lam.1 + 1) / 2) *
            intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2)) •
        principalWignerBasis δ (sp4Weyl2Weight w121) j n μ m₂
  rw [principalIntertwiningAlpha1Fun_wignerBasis hsc hμ hm₁ hre12,
    hlin2 hre1 _ Subset.rfl]
  have hstep2 : ∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
      intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2) •
        principalIntertwiningAlpha2Fun (δ.2, δ.1) (sp4Weyl1Weight lam)
          (principalWignerBasis (δ.2, δ.1) (sp4Weyl1Weight lam) j n μ m₃) =
      ∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
        (ratIntertwiningT n m₃ ((lam.1 + 1) / 2) *
          intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2)) •
          principalWignerBasis (δ.2, δ.1) (sp4Weyl2Weight (sp4Weyl1Weight lam)) j n μ m₃ :=
    Finset.sum_congr rfl fun m₃ hm₃ ↦ by
      rw [principalIntertwiningAlpha2Fun_wignerBasis hsc hμ hm₃ hre1, smul_smul, mul_comm]
      rfl
  rw [hstep2, hlin1 hre_add _ Subset.rfl]
  have hz_eq : ((sp4Weyl2Weight (sp4Weyl1Weight lam)).1 -
      (sp4Weyl2Weight (sp4Weyl1Weight lam)).2 + 1) / 2 = (lam.1 + lam.2 + 1) / 2 := by
    rw [sp4Weyl2Weight_eq, sp4Weyl1Weight_eq]; ring
  have hstep3 : ∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
      (ratIntertwiningT n m₃ ((lam.1 + 1) / 2) *
        intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2)) •
        principalIntertwiningAlpha1Fun (δ.2, δ.1) (sp4Weyl2Weight (sp4Weyl1Weight lam))
          (principalWignerBasis (δ.2, δ.1)
            (sp4Weyl2Weight (sp4Weyl1Weight lam)) j n μ m₃) =
      ∑ m₂ ∈ admissibleM j n δ,
        (∑ m₃ ∈ admissibleM j n (δ.2, δ.1),
          intertwiningS j n m₂ m₃ ((lam.1 + lam.2 + 1) / 2) *
            ratIntertwiningT n m₃ ((lam.1 + 1) / 2) *
            intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2)) •
          principalWignerBasis δ w121 j n μ m₂ := by
    have harg : ∀ m₃ ∈ admissibleM j n (δ.2, δ.1),
        (ratIntertwiningT n m₃ ((lam.1 + 1) / 2) *
          intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2)) •
          principalIntertwiningAlpha1Fun (δ.2, δ.1) (sp4Weyl2Weight (sp4Weyl1Weight lam))
            (principalWignerBasis (δ.2, δ.1)
              (sp4Weyl2Weight (sp4Weyl1Weight lam)) j n μ m₃) =
        ∑ m₂ ∈ admissibleM j n δ,
          (intertwiningS j n m₂ m₃ ((lam.1 + lam.2 + 1) / 2) *
            ratIntertwiningT n m₃ ((lam.1 + 1) / 2) *
            intertwiningS j n m₃ m₁ ((lam.1 - lam.2 + 1) / 2)) •
            principalWignerBasis δ w121 j n μ m₂ :=
      fun m₃ hm₃ ↦ by
        rw [principalIntertwiningAlpha1Fun_wignerBasis hsc hμ hm₃ hre_add, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [smul_smul, hz_eq]
        exact congrArg (· • principalWignerBasis δ w121 j n μ m₂) (by ring)
    rw [Finset.sum_congr rfl harg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_smul.symm
  have hre2_w121 : 0 < w121.2.re := hre2
  rw [hstep3, hlin2 hre2_w121 _ Subset.rfl]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  rw [principalIntertwiningAlpha2Fun_wignerBasis hsc hμ hm₂ hre2_w121, smul_smul, mul_comm]
  rfl

/-- **Counterexample to unflipped summation set in Proposition 6.1 `(\ref{A3})`** (`Sp4.tex`
line 1077): for off-diagonal $\delta = (1, 0)$ and half-integer $K$-type $(j, n) = (1/2, 1/2)$,
$\mathtt{M}(1/2, 1/2; 1, 0) = \{-1/2\}$ and $\mathtt{M}(1/2, 1/2; 0, 1) = \{1/2\}$ are disjoint,
and $A_3(3, 1)$ maps $W^{(1/2,1/2)}_{1/2, 1/2} \in I_{P_0}(\chi_{(0,1), (1,-3)})$ into the span of
$W^{(1/2,1/2)}_{1/2, -1/2}$ ($m_3 \in \mathtt{M}(1/2, 1/2; 1, 0)$) while $W^{(1/2,1/2)}_{1/2, 1/2}
\notin C_{(1,0)}(K)$. -/
theorem errata_prop61_A3_offDiag_counterexample :
    ((1 / 2 : ℚ), (1 / 2 : ℚ)) ∈ admissibleKTypes (1, 0) ∧
    (1 / 2 : ℚ) ∈ admissibleM (1 / 2) (1 / 2) (0, 1) ∧
    (-1 / 2 : ℚ) ∈ admissibleM (1 / 2) (1 / 2) (1, 0) ∧
    Disjoint (admissibleM (1 / 2) (1 / 2) (1, 0)) (admissibleM (1 / 2) (1 / 2) (0, 1)) ∧
    wignerD (1 / 2) (1 / 2) (1 / 2) (1 / 2) ∉ compactInducedSpace (1, 0) := by
  have hsc : IsSpinCharge (1 / 2) (1 / 2) :=
    (isSpinCharge_iff _ _).mpr ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  have hwh : IsWeight (1 / 2) (1 / 2) :=
    (isWeight_iff _ _).mpr ⟨by norm_num, by norm_num, 0, by norm_num⟩
  have hwn : IsWeight (1 / 2) (-1 / 2) :=
    (isWeight_iff _ _).mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
  have hj : ∃ d : ℕ, (1 / 2 : ℚ) = (d : ℚ) / 2 := ⟨1, by norm_num⟩
  have hk : ((1 / 2 : ℚ), (1 / 2 : ℚ)) ∈ admissibleKTypes (1, 0) := by
    rw [mem_admissibleKTypes_iff]
    refine ⟨hsc, ?_, ?_⟩ <;> norm_num
  have hm01 : (1 / 2 : ℚ) ∈ admissibleM (1 / 2) (1 / 2) (0, 1) := by
    rw [mem_admissibleM_iff]
    refine ⟨(mem_weightFinset_iff hj).mpr hwh, ?_, ?_⟩ <;> norm_num
  have hm10 : (-1 / 2 : ℚ) ∈ admissibleM (1 / 2) (1 / 2) (1, 0) := by
    rw [mem_admissibleM_iff]
    refine ⟨(mem_weightFinset_iff hj).mpr hwn, ?_, ?_⟩ <;> norm_num
  have hnot10 : (1 / 2 : ℚ) ∉ admissibleM (1 / 2) (1 / 2) (1, 0) := by
    rw [mem_admissibleM_iff]; norm_num
  refine ⟨hk, hm01, hm10, Finset.disjoint_left.mpr fun m hmA hmB ↦ ?_, fun hmem ↦
    hnot10 ((wignerD_mem_compactInducedSpace_iff hsc hwh hwh (1, 0)).mp hmem).2⟩
  have h1 := (mem_admissibleM_iff.mp hmA).2.1
  have h2 := (mem_admissibleM_iff.mp hmB).2.1
  exact absurd (h1.symm.trans h2) (by decide)

/-- **Gindikin–Karpelevich spherical scalar $c_0(\lambda)$** (`Sp4.tex` lines 1638–1641,
1691–1705): product of the 4 rank-one spherical eigenvalues $Q(z_i, 0)$. -/
def gindikinKarpelevichC0 (lam : ℂ × ℂ) : ℂ :=
  intertwiningQ ((lam.2 + 1) / 2) 0 *
    intertwiningQ ((lam.1 + lam.2 + 1) / 2) 0 *
    intertwiningQ ((lam.1 + 1) / 2) 0 *
    intertwiningQ ((lam.1 - lam.2 + 1) / 2) 0

/-- **Normalized long intertwining operator $A'(w_0, \chi_{\delta,\lambda}) =
c_0(\lambda)^{-1} A(w_0, \chi_{\delta,\lambda})$** on $I_{P_0}(\chi_{\delta,\lambda})$
(`Sp4.tex` lines 1642–1645, 1700–1706). -/
def normalizedPrincipalLongIntertwiningFun (δ : ZMod 2 × ZMod 2) (lam : ℂ × ℂ)
    (f : principalSeriesSpace δ lam) :
    principalSeriesSpace δ (sp4Weyl0Weight lam) :=
  (gindikinKarpelevichC0 lam)⁻¹ • principalLongIntertwiningFun δ lam f

private lemma gamma_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith

private lemma intertwiningQ_zero_ne_zero {z : ℂ} (hz : 1 / 2 < z.re) :
    intertwiningQ z 0 ≠ 0 := by
  have h1 : ∀ k : ℕ, 2 * z - 1 ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk; simp at hre; linarith
  rw [intertwiningQ_zero h1]
  have hre_sub : 0 < (z - 1 / 2).re := by simp; linarith
  have hre_z : 0 < z.re := by linarith
  exact div_ne_zero
    (mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
      (gamma_ne_zero_of_re_pos hre_sub))
    (gamma_ne_zero_of_re_pos hre_z)

/-- Non-vanishing of `gindikinKarpelevichC0 lam` on the positive Weyl chamber
$\mathrm{Re}(\lambda_1 - \lambda_2) > 0, \mathrm{Re}(\lambda_2) > 0$. -/
theorem gindikinKarpelevichC0_ne_zero {lam : ℂ × ℂ}
    (hre12 : 0 < (lam.1 - lam.2).re) (hre2 : 0 < lam.2.re) :
    gindikinKarpelevichC0 lam ≠ 0 := by
  have hre1 : 0 < lam.1.re := by
    have h := Complex.sub_re lam.1 lam.2; linarith
  have hz1 : 1 / 2 < ((lam.2 + 1) / 2).re := by simp [add_div]; linarith
  have hz2 : 1 / 2 < ((lam.1 + lam.2 + 1) / 2).re := by simp [add_div]; linarith
  have hz3 : 1 / 2 < ((lam.1 + 1) / 2).re := by simp [add_div]; linarith
  have hz4 : 1 / 2 < ((lam.1 - lam.2 + 1) / 2).re := by
    have h : ((lam.1 - lam.2 + 1) / 2).re = ((lam.1 - lam.2).re + 1) / 2 := by simp [add_div]
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (intertwiningQ_zero_ne_zero hz1)
    (intertwiningQ_zero_ne_zero hz2)) (intertwiningQ_zero_ne_zero hz3))
    (intertwiningQ_zero_ne_zero hz4)

/-- Spherical normalization: `normalizedPrincipalLongIntertwiningFun (0, 0) lam` fixes the
$K$-spherical basis vector $W^{(0,0)}_{0,0}$ (`Sp4.tex` lines 1638–1645, 1700–1706). -/
theorem normalizedPrincipalLongIntertwiningFun_spherical {lam : ℂ × ℂ}
    (hre12 : 0 < (lam.1 - lam.2).re) (hre2 : 0 < lam.2.re) :
    normalizedPrincipalLongIntertwiningFun (0, 0) lam
      (principalWignerBasis (0, 0) lam 0 0 0 0) =
      principalWignerBasis (0, 0) (sp4Weyl0Weight lam) 0 0 0 0 := by
  have hsc : IsSpinCharge 0 0 := isSpinCharge_intCast 0 0
  have hw0 : IsWeight 0 0 := isWeight_intCast (j := 0) (m := 0) ⟨le_rfl, le_rfl⟩
  have hadm : (0 : ℚ) ∈ admissibleM 0 0 (0, 0) := by
    rw [mem_admissibleM_iff]
    exact ⟨(mem_weightFinset_iff ⟨0, by norm_num⟩).mpr hw0, by norm_num, by norm_num⟩
  have hsub : admissibleM 0 0 (0, 0) = {0} := by
    ext m; simp only [Finset.mem_singleton]
    constructor
    · intro hm
      obtain ⟨h1, h2, _⟩ := (isWeight_iff 0 m).mp
        ((mem_weightFinset_iff ⟨0, by norm_num⟩).mp (mem_admissibleM_iff.mp hm).1)
      linarith
    · rintro rfl; exact hadm
  have hS0 : ∀ z : ℂ, intertwiningS 0 0 0 0 z = intertwiningQ z 0 := fun z ↦ by
    have h0 := intertwiningS_intCast (j := 0) 0 (m₃ := 0) (m₂ := 0)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ z
    simp only [Nat.cast_zero, Int.cast_zero] at h0
    rw [h0, intIntertwiningS_def]
    simp [intChangeM_zero_zero, intChangeN_zero_zero]
  have hT0 : ∀ z : ℂ, ratIntertwiningT 0 0 z = intertwiningQ z 0 := fun z ↦ by
    simp [ratIntertwiningT_def]
  dsimp only [normalizedPrincipalLongIntertwiningFun]
  rw [principalLongIntertwiningFun_wignerBasis hsc hw0 hadm hre12 hre2, hsub]
  simp only [Finset.sum_singleton, hS0, hT0, smul_smul]
  rw [show intertwiningQ ((lam.2 + 1) / 2) 0 *
        (intertwiningQ ((lam.1 + lam.2 + 1) / 2) 0 *
          intertwiningQ ((lam.1 + 1) / 2) 0 *
          intertwiningQ ((lam.1 - lam.2 + 1) / 2) 0) = gindikinKarpelevichC0 lam by
      dsimp only [gindikinKarpelevichC0]; ring,
    inv_mul_cancel₀ (gindikinKarpelevichC0_ne_zero hre12 hre2), one_smul]

/-- Bridge `intertwiningT n m z / intertwiningQ z 0 = normalizedT n m z` (`Sp4.tex`
line 1701). -/
theorem intertwiningT_div_intertwiningQ_zero (n m : ℤ) {z : ℂ} (hz : 1 / 2 < z.re) :
    intertwiningT n m z / intertwiningQ z 0 = normalizedT n m z := by
  have hre2z : 0 < (2 * z - 1).re := by simp; linarith
  have hG2z : Complex.Gamma (2 * z - 1) ≠ 0 := gamma_ne_zero_of_re_pos hre2z
  have hA : (Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * z) * Complex.Gamma (2 * z - 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
        (by intro h; rw [cpow_def_of_ne_zero two_ne_zero] at h; exact Complex.exp_ne_zero _ h))
      hG2z
  have hGz : Complex.Gamma z ≠ 0 := gamma_ne_zero_of_re_pos (by linarith)
  rw [intertwiningT_def, intertwiningQ_def, intertwiningQ_def, normalizedT_def,
    Complex.gammaPochhammer_def, Complex.gammaPochhammer_def, add_zero, sub_zero,
    show z + ((-m + n : ℤ) : ℂ) / 2 = z - ((m - n : ℤ) : ℂ) / 2 by push_cast; ring]
  field_simp [hA, hGz, hG2z]

private lemma intCast_mem_admissibleM_iff_intWeightParity {j : ℕ} {n m : ℤ}
    {δ : ZMod 2 × ZMod 2} (hδ : δ.1 = δ.2) :
    (m : ℚ) ∈ admissibleM (j : ℚ) (n : ℚ) δ ↔
      m ∈ intWeightParityFinset j n (δ.1.val : ℤ) := by
  have hj : ∃ d : ℕ, (j : ℚ) = (d : ℚ) / 2 := ⟨2 * j, by push_cast; ring⟩
  rw [mem_admissibleM_iff, mem_weightFinset_iff hj, mem_intWeightParityFinset]
  have hfnm : ⌊(n : ℚ) - (m : ℚ)⌋ = n - m := by
    rw [show (n : ℚ) - (m : ℚ) = ((n - m : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  have hfnp : ⌊(n : ℚ) + (m : ℚ)⌋ = n + m := by
    rw [show (n : ℚ) + (m : ℚ) = ((n + m : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  rw [hfnm, hfnp, ← hδ]
  have hpar : (((n - m : ℤ) : ZMod 2) = δ.1 ∧ ((n + m : ℤ) : ZMod 2) = δ.1) ↔
      Even (n - m - (δ.1.val : ℤ)) := by
    have hsum : ((n + m : ℤ) : ZMod 2) = ((n - m : ℤ) : ZMod 2) := by
      rw [show n + m = (n - m) + (m + m) by ring]; push_cast
      rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hsum, and_self, even_iff_two_dvd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd _ 2]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, sub_eq_zero]
  rw [hpar]
  refine and_congr_left fun _ ↦ ⟨fun hw ↦ ?_, isWeight_intCast⟩
  obtain ⟨h1, h2, _⟩ := (isWeight_iff _ _).mp hw
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma admissibleM_natCast_sum_diag {M : Type*} [AddCommMonoid M]
    {j : ℕ} {n : ℤ} {δ : ZMod 2 × ZMod 2} (hδ : δ.1 = δ.2) (f : ℚ → M) :
    ∑ m ∈ admissibleM (j : ℚ) (n : ℚ) δ, f m =
      ∑ m ∈ intWeightParityFinset j n (δ.1.val : ℤ), f (m : ℚ) := by
  have hj : ∃ d : ℕ, (j : ℚ) = (d : ℚ) / 2 := ⟨2 * j, by push_cast; ring⟩
  refine Finset.sum_bij (fun m _ ↦ ⌊m⌋) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨_, _, p, hp⟩ := (isWeight_iff _ _).mp
      ((mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm).1)
    have hm_int : m = (((j : ℤ) - p : ℤ) : ℚ) := by push_cast; linarith
    rw [hm_int, Int.floor_intCast]
    exact (intCast_mem_admissibleM_iff_intWeightParity hδ).mp (hm_int ▸ hm)
  · intro a ha b hb heq
    obtain ⟨_, _, pa, hpa⟩ := (isWeight_iff _ _).mp
      ((mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp ha).1)
    obtain ⟨_, _, pb, hpb⟩ := (isWeight_iff _ _).mp
      ((mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hb).1)
    have ha_int : a = (((j : ℤ) - pa : ℤ) : ℚ) := by push_cast; linarith
    have hb_int : b = (((j : ℤ) - pb : ℤ) : ℚ) := by push_cast; linarith
    rw [ha_int, hb_int, Int.floor_intCast, Int.floor_intCast] at heq
    rw [ha_int, hb_int, heq]
  · intro m hm
    exact ⟨(m : ℚ), (intCast_mem_admissibleM_iff_intWeightParity hδ).mpr hm, Int.floor_intCast m⟩
  · intro m hm
    obtain ⟨_, _, p, hp⟩ := (isWeight_iff _ _).mp
      ((mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm).1)
    have hm_int : m = (((j : ℤ) - p : ℤ) : ℚ) := by push_cast; linarith
    rw [hm_int, Int.floor_intCast]

/-- **Headline Theorem 1.1 (, `Sp4.tex` lines 147–162 & 1703–1910)**: for
diagonal $\delta \in \{(0,0), (1,1)\}$ (`δ.1 = δ.2`), integer spin-charge $(j, n)$, admissible
weight $m_1 \in \mathtt{M}(j, n; \delta)$, and generic $\lambda = (\lambda_1, \lambda_2)$ in the
positive Weyl chamber $\mathrm{Re}(\lambda_1 - \lambda_2) > 0, \mathrm{Re}(\lambda_2) > 0$, the
normalized Knapp–Stein long intertwining operator $A'(w_0, \chi_{\delta,\lambda})$ acts on
$W^{(j,n)}_{\mu, m_1} \in I_{P_0}(\chi_{\delta,\lambda})$ with $(m_1, m_2)$-matrix entry equal to
the constant Laurent coefficient $[t_1^0 t_2^0]$ of the bivariate ${}_5F_4$ generating series
`longGeneratingSeries`. -/
theorem normalizedPrincipalLongIntertwiningFun_wignerBasis_eq_constCoeff
    {δ : ZMod 2 × ZMod 2} (hδ : δ.1 = δ.2) {j : ℕ} {n μ m₁ : ℤ} {lam : ℂ × ℂ}
    (hμ : -(j : ℤ) ≤ μ ∧ μ ≤ j)
    (hm₁ : (m₁ : ℚ) ∈ admissibleM (j : ℚ) (n : ℚ) δ)
    (hre12 : 0 < (lam.1 - lam.2).re) (hre2 : 0 < lam.2.re)
    (hl₁ : ∀ k : ℤ, lam.1 ≠ (k : ℂ)) (hl₂ : ∀ k : ℤ, lam.2 ≠ (k : ℂ))
    (hsub : ∀ k : ℤ, lam.1 - lam.2 ≠ (k : ℂ)) (hadd : ∀ k : ℤ, lam.1 + lam.2 ≠ (k : ℂ)) :
    normalizedPrincipalLongIntertwiningFun δ lam
        (principalWignerBasis δ lam (j : ℚ) (n : ℚ) (μ : ℚ) (m₁ : ℚ)) =
      ∑ m₂ ∈ intWeightParityFinset j n (δ.1.val : ℤ),
        (((longGeneratingSeries (δ.1.val : ℤ) j n m₁ m₂ lam.1 lam.2).coeff 0).coeff 0) •
          principalWignerBasis δ (sp4Weyl0Weight lam) (j : ℚ) (n : ℚ) (μ : ℚ) (m₂ : ℚ) := by
  have hsc := isSpinCharge_intCast j n
  have hwμ := isWeight_intCast hμ
  have hm₁_par := (intCast_mem_admissibleM_iff_intWeightParity hδ).mp hm₁
  have hm₁_bd := (mem_intWeightParityFinset.mp hm₁_par).1
  have hre1 : 0 < lam.1.re := by have h := Complex.sub_re lam.1 lam.2; linarith
  have hz1 : 1 / 2 < ((lam.2 + 1) / 2).re := by simp [add_div]; linarith
  have hz2 : 1 / 2 < ((lam.1 + lam.2 + 1) / 2).re := by simp [add_div]; linarith
  have hz3 : 1 / 2 < ((lam.1 + 1) / 2).re := by simp [add_div]; linarith
  have hz4 : 1 / 2 < ((lam.1 - lam.2 + 1) / 2).re := by
    have h : ((lam.1 - lam.2 + 1) / 2).re = ((lam.1 - lam.2).re + 1) / 2 := by simp [add_div]
    linarith
  have hQ_ne : ∀ {z : ℂ}, 1 / 2 < z.re → intertwiningQ z 0 ≠ 0 := intertwiningQ_zero_ne_zero
  have hS_norm : ∀ {a b : ℤ} {z : ℂ}, -(j : ℤ) ≤ a ∧ a ≤ j → -(j : ℤ) ≤ b ∧ b ≤ j →
      1 / 2 < z.re →
      intertwiningS (j : ℚ) (n : ℚ) (a : ℚ) (b : ℚ) z / intertwiningQ z 0 =
        normalizedS j a b z := fun {a b z} ha hb hz ↦ by
    have hno : ∀ k : ℕ, 2 * z - 1 ≠ -(k : ℂ) := fun k hk ↦ by
      have hre := congrArg Complex.re hk; simp at hre; linarith
    rw [intertwiningS_intCast n ha hb z, intertwiningQ_zero hno, normalizedS_def]
  have hswap : (δ.2, δ.1) = δ := Prod.ext hδ.symm hδ
  dsimp only [normalizedPrincipalLongIntertwiningFun]
  rw [principalLongIntertwiningFun_wignerBasis hsc hwμ hm₁ hre12 hre2, hswap, Finset.smul_sum,
    admissibleM_natCast_sum_diag hδ]
  refine Finset.sum_congr rfl fun m₂ hm₂_par ↦ ?_
  have hm₂_bd := (mem_intWeightParityFinset.mp hm₂_par).1
  rw [admissibleM_natCast_sum_diag hδ, smul_smul,
    constCoeff_longGeneratingSeries_eq hm₁_par hm₂_par hl₁ hl₂ hsub hadd,
    longIntertwiningEntry_def]
  congr 1
  dsimp only [gindikinKarpelevichC0]
  have hsum_div : (∑ m₃ ∈ intWeightParityFinset j n (δ.1.val : ℤ),
        intertwiningS (j : ℚ) (n : ℚ) (m₂ : ℚ) (m₃ : ℚ) ((lam.1 + lam.2 + 1) / 2) *
          ratIntertwiningT (n : ℚ) (m₃ : ℚ) ((lam.1 + 1) / 2) *
          intertwiningS (j : ℚ) (n : ℚ) (m₃ : ℚ) (m₁ : ℚ) ((lam.1 - lam.2 + 1) / 2)) /
      (intertwiningQ ((lam.1 + lam.2 + 1) / 2) 0 *
        intertwiningQ ((lam.1 + 1) / 2) 0 *
        intertwiningQ ((lam.1 - lam.2 + 1) / 2) 0) =
      ∑ m₃ ∈ intWeightParityFinset j n (δ.1.val : ℤ),
        normalizedS j m₂ m₃ ((lam.1 + lam.2 + 1) / 2) *
          normalizedT n m₃ ((lam.1 + 1) / 2) *
          normalizedS j m₃ m₁ ((lam.1 - lam.2 + 1) / 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m₃ hm₃_par ↦ ?_
    have hm₃_bd := (mem_intWeightParityFinset.mp hm₃_par).1
    rw [ratIntertwiningT_intCast, ← hS_norm hm₂_bd hm₃_bd hz2,
      ← intertwiningT_div_intertwiningQ_zero n m₃ hz3, ← hS_norm hm₃_bd hm₁_bd hz4]
    field_simp [hQ_ne hz2, hQ_ne hz3, hQ_ne hz4]
  rw [ratIntertwiningT_intCast, ← intertwiningT_div_intertwiningQ_zero n m₂ hz1, ← hsum_div]
  field_simp [hQ_ne hz1, hQ_ne hz2, hQ_ne hz3, hQ_ne hz4]

/-- **Intended-domain joint non-vacuity witness for Theorem 1.1**: at $\delta = (0,0)$, higher
spin $j = 2$, $n = 0$, $m_1 = 2$, $m_2 = -2$, and $\lambda = (11/5, 3/5)$ in the positive Weyl
chamber, all hypotheses of `normalizedPrincipalLongIntertwiningFun_wignerBasis_eq_constCoeff` hold
jointly and $W^{(2,0)}_{2,2} \ne 0$ in $I_{P_0}(\chi_{(0,0), (11/5, 3/5)})$. -/
theorem intendedDomain_theorem11_witness :
    let δ : ZMod 2 × ZMod 2 := (0, 0)
    let lam : ℂ × ℂ := (11 / 5, 3 / 5)
    δ.1 = δ.2 ∧
    ((2 : ℚ) ∈ admissibleM (2 : ℚ) (0 : ℚ) δ) ∧
    ((-2 : ℤ) ∈ intWeightParityFinset 2 0 (δ.1.val : ℤ)) ∧
    0 < (lam.1 - lam.2).re ∧ 0 < lam.2.re ∧
    (∀ k : ℤ, lam.1 ≠ (k : ℂ)) ∧ (∀ k : ℤ, lam.2 ≠ (k : ℂ)) ∧
    (∀ k : ℤ, lam.1 - lam.2 ≠ (k : ℂ)) ∧ (∀ k : ℤ, lam.1 + lam.2 ≠ (k : ℂ)) ∧
    principalWignerBasis δ lam 2 0 2 2 ≠ 0 ∧
    normalizedPrincipalLongIntertwiningFun δ lam (principalWignerBasis δ lam 2 0 2 2) =
      ∑ m₂ ∈ intWeightParityFinset 2 0 0,
        (((longGeneratingSeries 0 2 0 2 m₂ (11 / 5) (3 / 5)).coeff 0).coeff 0) •
          principalWignerBasis δ (sp4Weyl0Weight lam) 2 0 2 (m₂ : ℚ) := by
  dsimp only
  have hfrac : ∀ (p : ℤ), ¬((5 : ℤ) ∣ p) → ∀ k : ℤ, ((p : ℂ) / 5) ≠ (k : ℂ) :=
    fun p hp k hk ↦ hp ⟨k, by
      have h5 : (p : ℂ) = 5 * (k : ℂ) := by linear_combination 5 * hk
      exact_mod_cast h5⟩
  have hadm2_cast : ((2 : ℤ) : ℚ) ∈ admissibleM ((2 : ℕ) : ℚ) ((0 : ℤ) : ℚ) (0, 0) :=
    (intCast_mem_admissibleM_iff_intWeightParity (j := 2) (n := 0) (m := 2) (δ := (0, 0)) rfl).mpr
      (mem_intWeightParityFinset.mpr ⟨⟨by omega, by omega⟩,
        ⟨-1, by simp only [ZMod.val_zero, Nat.cast_zero]; omega⟩⟩)
  have hadm2 : (2 : ℚ) ∈ admissibleM (2 : ℚ) (0 : ℚ) (0, 0) := by
    simpa only [Nat.cast_ofNat, Int.cast_zero, Int.cast_ofNat] using hadm2_cast
  have hm2 : (-2 : ℤ) ∈ intWeightParityFinset 2 0 (((0, 0) : ZMod 2 × ZMod 2).1.val : ℤ) :=
    mem_intWeightParityFinset.mpr ⟨⟨by omega, by omega⟩,
      ⟨1, by simp only [ZMod.val_zero, Nat.cast_zero]; omega⟩⟩
  have hre12 : (0 : ℝ) < ((11 / 5 : ℂ) - 3 / 5).re := by norm_num
  have hre2 : (0 : ℝ) < (3 / 5 : ℂ).re := by norm_num
  have hl1 : ∀ k : ℤ, (11 / 5 : ℂ) ≠ (k : ℂ) := by
    simpa using hfrac 11 (by omega)
  have hl2 : ∀ k : ℤ, (3 / 5 : ℂ) ≠ (k : ℂ) := by
    simpa using hfrac 3 (by omega)
  have hsub : ∀ k : ℤ, (11 / 5 : ℂ) - 3 / 5 ≠ (k : ℂ) := by
    intro k; rw [show (11 / 5 : ℂ) - 3 / 5 = (8 : ℂ) / 5 by ring]; exact hfrac 8 (by omega) k
  have hadd : ∀ k : ℤ, (11 / 5 : ℂ) + 3 / 5 ≠ (k : ℂ) := by
    intro k; rw [show (11 / 5 : ℂ) + 3 / 5 = (14 : ℂ) / 5 by ring]; exact hfrac 14 (by omega) k
  have hne0 : principalWignerBasis (0, 0) (11 / 5, 3 / 5) 2 0 2 2 ≠ 0 := by
    intro h0
    have hev := congrArg (fun f : principalSeriesSpace (0, 0) (11 / 5, 3 / 5) ↦ f.1 (embedK 1)) h0
    simp only [Submodule.coe_zero, Pi.zero_apply] at hev
    have hsc : IsSpinCharge 2 0 := by
      simpa only [Nat.cast_ofNat, Int.cast_zero] using isSpinCharge_intCast 2 0
    have hw2 : IsWeight 2 2 := by
      simpa only [Nat.cast_ofNat, Int.cast_ofNat] using
        isWeight_intCast (j := 2) (m := 2) ⟨by omega, by omega⟩
    have hev1 := principalWignerBasis_embedK ((11 / 5 : ℂ), (3 / 5 : ℂ)) hsc hw2 hadm2 1
    rw [hev1, wignerD_one_apply hsc hw2 hw2, ite_true_eq rfl] at hev
    exact one_ne_zero hev
  refine ⟨rfl, hadm2, hm2, hre12, hre2, hl1, hl2, hsub, hadd, hne0, ?_⟩
  have hthm := normalizedPrincipalLongIntertwiningFun_wignerBasis_eq_constCoeff
    (δ := (0, 0)) rfl (j := 2) (n := 0) (μ := 2) (m₁ := 2) (lam := (11 / 5, 3 / 5))
    ⟨by omega, by omega⟩ hadm2_cast hre12 hre2 hl1 hl2 hsub hadd
  dsimp only at hthm
  have hval0 : (((0 : ZMod 2).val : ℕ) : ℤ) = 0 := rfl
  have hc2n : ((2 : ℕ) : ℚ) = 2 := by norm_num
  have hc2i : ((2 : ℤ) : ℚ) = 2 := by norm_num
  have hc0i : ((0 : ℤ) : ℚ) = 0 := by norm_num
  rw [hval0, hc2n, hc0i, hc2i] at hthm
  exact hthm

end PrincipalSeriesIntertwining

end Papers.arxiv_1909_01510
