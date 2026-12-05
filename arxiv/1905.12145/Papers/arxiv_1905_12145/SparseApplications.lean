module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019-2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Papers.arxiv_1905_12145.Algorithm
public import Papers.arxiv_1905_12145.SparseLearning

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Sparse Learning End-to-End Approximation and Nonsingular Least Squares

This module formalizes the concluding application claims of Section 4.1 (`applications.tex:69-70`)
of El Halabi and Jegelka (`arXiv:1905.12145 (v4)`), under standard Lean axioms:

* `leastSquaresLoss`: the unregularized least-squares loss `(1 / 2) * ‖y - A x‖^2`.
* `prop_least_squares_wdr_mod`: for a nonsingular square measurement matrix `A : Matrix V V ℝ`
  (`IsUnit A`) and target distribution `ℙ ≪ MeasureTheory.volume`, the support-loss gain
  `supportLossGain (leastSquaresLoss A y)` is almost surely `(αG, βG)`-weakly DR-modular.
* `structured_sparse_pgm_guarantee`: end-to-end almost-sure approximation guarantee obtained by
  combining `corr_thresholding` with `prop_ls_wdr_mod` on Equation (4)
  (`min_{S ⊆ V} λ * F S - G^{ℓ_z}(S)`).
* `structured_sparse_least_squares_pgm_guarantee`: end-to-end almost-sure PGM guarantee for
  structured sparse least squares with a nonsingular measurement matrix (`applications.tex:70`).
* `structured_sparse_least_squares_sanity_fin2`: non-diagonal `Fin 2` joint-satisfiability check.

## Source correspondence

* `applications.tex:69-70`: `leastSquaresLoss`, `prop_least_squares_wdr_mod`,
  `structured_sparse_pgm_guarantee`, `structured_sparse_least_squares_pgm_guarantee`,
  `structured_sparse_least_squares_sanity_fin2`.
-/

public section

namespace Papers.arxiv_1905_12145

open scoped InnerProductSpace Matrix MeasureTheory

section LeastSquaresWDR

/-- Unregularized least-squares loss `(1 / 2) * ‖y - A x‖ ^ 2`. -/
noncomputable def leastSquaresLoss {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ V) : ℝ :=
  (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2

theorem leastSquaresLoss_def {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) :
    leastSquaresLoss A y = fun x ↦ (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 := by
  ext x; rw [leastSquaresLoss]

theorem leastSquaresLoss_apply {m V : Type*} [Fintype m] [Fintype V] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ V) :
    leastSquaresLoss A y x = (1 / 2 : ℝ) * ‖y - A.toEuclideanLin x‖ ^ 2 := by
  rw [leastSquaresLoss]

private lemma supportLossGain_add_const {V : Type*} [Fintype V]
    (ℓ : EuclideanSpace ℝ V → ℝ) (c : ℝ)
    (hbd : ∀ S : Finset V, BddBelow (ℓ '' {x | vecSupport x ⊆ S})) (S : Finset V) :
    supportLossGain (fun x ↦ c + ℓ x) S = supportLossGain ℓ S := by
  rw [supportLossGain_def, supportLossGain_def]
  have hne_c : ((fun x ↦ c + ℓ x) '' {x | vecSupport x ⊆ S}).Nonempty :=
    ⟨c + ℓ 0, 0, by simp, rfl⟩
  obtain ⟨b, hb⟩ := hbd S
  have hbd_c : BddBelow ((fun x ↦ c + ℓ x) '' {x | vecSupport x ⊆ S}) :=
    ⟨c + b, by rintro _ ⟨x, hxS, rfl⟩; exact add_le_add_right (hb ⟨x, hxS, rfl⟩) c⟩
  have hinf : sInf ((fun x ↦ c + ℓ x) '' {x | vecSupport x ⊆ S}) =
      c + sInf (ℓ '' {x | vecSupport x ⊆ S}) := by
    refine le_antisymm ?_ ?_
    · have hle : sInf ((fun x ↦ c + ℓ x) '' {x | vecSupport x ⊆ S}) - c ≤
          sInf (ℓ '' {x | vecSupport x ⊆ S}) := by
        refine le_csInf ⟨ℓ 0, 0, by simp, rfl⟩ fun r ⟨x, hxS, hrx⟩ ↦ ?_
        rw [← hrx, sub_le_iff_le_add']
        exact csInf_le hbd_c ⟨x, hxS, rfl⟩
      linarith
    · refine le_csInf hne_c fun r ⟨x, hxS, hrx⟩ ↦ ?_
      rw [← hrx]
      exact add_le_add_right (csInf_le (hbd S) ⟨x, hxS, rfl⟩) c
  rw [hinf]
  ring

private lemma inner_toEuclideanLin_eq_transpose {m V : Type*} [Fintype m] [Fintype V]
    [DecidableEq m] [DecidableEq V]
    (A : Matrix m V ℝ) (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ V) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ j : m, (A *ᵥ x.ofLp) j * y.ofLp j = ∑ i : V, x.ofLp i * (Aᵀ *ᵥ y.ofLp) i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply]; ring

private lemma toEuclideanLin_transpose_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (w : EuclideanSpace ℝ V) :
    Aᵀ.toEuclideanLin (A.toEuclideanLin w) = (Aᵀ * A).toEuclideanLin w := by
  ext i
  change (Aᵀ *ᵥ (A *ᵥ w.ofLp)) i = ((Aᵀ * A) *ᵥ w.ofLp) i
  rw [Matrix.mulVec_mulVec]

private lemma half_norm_toEuclideanLin_sq_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x y : EuclideanSpace ℝ V) :
    (1 / 2 : ℝ) * ‖A.toEuclideanLin y‖ ^ 2 - (1 / 2 : ℝ) * ‖A.toEuclideanLin x‖ ^ 2 -
        ⟪(Aᵀ * A).toEuclideanLin x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ⟪y - x, (Aᵀ * A).toEuclideanLin (y - x)⟫_ℝ := by
  have h1 : ‖A.toEuclideanLin y‖ ^ 2 - ‖A.toEuclideanLin x‖ ^ 2 =
      2 * ⟪A.toEuclideanLin x, A.toEuclideanLin (y - x)⟫_ℝ +
        ‖A.toEuclideanLin (y - x)‖ ^ 2 := by
    have hadd : A.toEuclideanLin y = A.toEuclideanLin x + A.toEuclideanLin (y - x) := by
      rw [← map_add]; congr 1; abel
    rw [hadd, norm_add_sq_real]; ring
  have h2 : ⟪A.toEuclideanLin x, A.toEuclideanLin (y - x)⟫_ℝ =
      ⟪(Aᵀ * A).toEuclideanLin x, y - x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_transpose A, toEuclideanLin_transpose_apply]
  have h3 : ‖A.toEuclideanLin (y - x)‖ ^ 2 =
      ⟪y - x, (Aᵀ * A).toEuclideanLin (y - x)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose A, real_inner_comm,
      toEuclideanLin_transpose_apply]
  linarith

private lemma isUnit_toEuclideanLin_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsUnit A) :
    LinearMap.det (Aᵀ.toEuclideanLin : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) ≠ 0 := by
  obtain ⟨u, hu⟩ := hA
  let v : Matrix V V ℝ := ↑(u⁻¹)
  have hinvL : v * A = 1 := by simpa [v, hu] using u.inv_mul
  have hlinL : Aᵀ.toEuclideanLin.comp vᵀ.toEuclideanLin = LinearMap.id := by
    ext x i
    change (Aᵀ *ᵥ (vᵀ *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hinvL, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hdet := congrArg LinearMap.det hlinL
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro h0
  rw [h0, zero_mul] at hdet
  exact one_ne_zero hdet.symm

/-- For a nonsingular square matrix `A : Matrix V V ℝ` (`IsUnit A`) and target distribution
`ℙ ≪ MeasureTheory.volume` on `EuclideanSpace ℝ V`, the least-squares support-loss gain
`supportLossGain (leastSquaresLoss A y)` is `ℙ`-almost surely `(αG, βG)`-weakly DR-modular
(`applications.tex:69-70`). -/
theorem prop_least_squares_wdr_mod {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsUnit A)
    {ℙ : MeasureTheory.Measure (EuclideanSpace ℝ V)}
    (hℙ : ℙ ≪ MeasureTheory.volume) :
    ∀ᵐ y ∂ℙ, ∃ αG βG : ℝ,
      IsWeaklyDRModular (supportLossGain (leastSquaresLoss A y)) αG βG := by
  have hA_inj : Function.Injective A.mulVec := by
    obtain ⟨u, hu⟩ := hA
    let v : Matrix V V ℝ := ↑(u⁻¹)
    have hmul : v * A = 1 := by simpa [v, hu] using u.inv_mul
    intro x₁ x₂ hx
    calc x₁ = (1 : Matrix V V ℝ).mulVec x₁ := (Matrix.one_mulVec x₁).symm
      _ = (v * A).mulVec x₁ := by rw [hmul]
      _ = v.mulVec (A.mulVec x₁) := (Matrix.mulVec_mulVec x₁ v A).symm
      _ = v.mulVec (A.mulVec x₂) := by rw [hx]
      _ = (v * A).mulVec x₂ := Matrix.mulVec_mulVec x₂ v A
      _ = (1 : Matrix V V ℝ).mulVec x₂ := by rw [hmul]
      _ = x₂ := Matrix.one_mulVec x₂
  have hAtA_pd : (Aᵀ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self A hA_inj
  let idxLast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lamMin : ℝ := hAtA_pd.isHermitian.eigenvalues₀ idxLast
  let lamMax : ℝ := hAtA_pd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hlamMin_pos : 0 < lamMin := by
    have hmem : (RCLike.ofReal lamMin : ℝ) ∈ (Aᵀ * A).charpoly.roots := by
      rw [hAtA_pd.isHermitian.roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ idxLast)
    rw [hAtA_pd.isHermitian.roots_charpoly_eq_eigenvalues] at hmem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
    have hjeq : hAtA_pd.isHermitian.eigenvalues j = lamMin := by simpa using hj
    rw [← hjeq]
    exact hAtA_pd.eigenvalues_pos j
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le hlamMin_pos (hAtA_pd.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
  let L : EuclideanSpace ℝ V → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin x‖ ^ 2
  let g : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun x ↦ (Aᵀ * A).toEuclideanLin x
  have hRSC : IsRSCOn L g lamMin Set.univ := isRSCOn_iff.mpr fun ⟨x, y⟩ _ ↦ by
    dsimp only [L, g]
    rw [half_norm_toEuclideanLin_sq_expansion A x y]
    have hsand := (hAtA_pd.isHermitian.rayleigh_sandwich_toEuclideanLin (y - x)).1
    rw [norm_sub_rev] at hsand
    linarith
  have hRSM : IsRSMOn L g lamMax Set.univ := isRSMOn_iff.mpr fun ⟨x, y⟩ _ ↦ by
    dsimp only [L, g]
    rw [half_norm_toEuclideanLin_sq_expansion A x y]
    have hsand := (hAtA_pd.isHermitian.rayleigh_sandwich_toEuclideanLin (y - x)).2
    rw [norm_sub_rev] at hsand
    linarith
  have hgrad : ∀ x, HasGradientAt L (g x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    let fclm : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
      A.toEuclideanLin.toContinuousLinearMap
    have hsq := (fclm.hasFDerivAt (x := x)).norm_sq.const_mul (1 / 2 : ℝ)
    have hfun : (fun y : EuclideanSpace ℝ V ↦ (1 / 2 : ℝ) * ‖fclm y‖ ^ 2) = L := rfl
    have hder : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (fclm x)).comp fclm) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) (g x) := by
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      change (1 / 2 : ℝ) * (2 * ⟪A.toEuclideanLin x, A.toEuclideanLin v⟫_ℝ) = ⟪g x, v⟫_ℝ
      rw [inner_toEuclideanLin_eq_transpose A, toEuclideanLin_transpose_apply]
      change (1 / 2 : ℝ) * (2 * ⟪(Aᵀ * A).toEuclideanLin x, v⟫_ℝ) =
        ⟪(Aᵀ * A).toEuclideanLin x, v⟫_ℝ
      ring
    rw [← hder, ← hfun]
    exact hsq
  let Tmap : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Aᵀ.toEuclideanLin
  have hT_qmp : MeasureTheory.QuasiMeasurePreserving Tmap MeasureTheory.volume
      MeasureTheory.volume :=
    MeasureTheory.Measure.LinearMap.quasiMeasurePreserving MeasureTheory.volume Tmap
      (isUnit_toEuclideanLin_transpose hA)
  have hmap_ac : ℙ.map Tmap ≪ MeasureTheory.volume :=
    (hℙ.map Tmap.continuous_of_finiteDimensional.measurable).trans hT_qmp.absolutelyContinuous
  have hae := prop_ls_wdr_mod hlamMin_pos hlamMax_pos hgrad hRSC hRSM hmap_ac
  have hae_pre : ∀ᵐ y ∂ℙ, ∃ αG βG : ℝ,
      IsWeaklyDRModular (supportLossGain (fun x ↦ L x - ⟪Tmap y, x⟫_ℝ)) αG βG :=
    MeasureTheory.ae_of_ae_map Tmap.continuous_of_finiteDimensional.aemeasurable hae
  filter_upwards [hae_pre] with y ⟨αG, βG, hmod⟩
  refine ⟨αG, βG, ?_⟩
  have hfun : leastSquaresLoss A y = fun x ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (L x - ⟪Tmap y, x⟫_ℝ) := by
    ext x
    rw [leastSquaresLoss_apply, norm_sub_sq_real, inner_toEuclideanLin_eq_transpose]
    dsimp only [L, Tmap]
    ring
  have hbd : ∀ S : Finset V,
      BddBelow ((fun x ↦ L x - ⟪Tmap y, x⟫_ℝ) '' {x | vecSupport x ⊆ S}) := fun S ↦ by
    refine ⟨-(‖Tmap y‖ ^ 2 / (2 * lamMin)), ?_⟩
    rintro _ ⟨x, -, rfl⟩
    have hlow : lamMin * ‖x‖ ^ 2 ≤ 2 * L x := by
      have hr := (isRSCOn_iff.mp hRSC) (0, x) (Set.mem_univ _)
      have h0 : L 0 = 0 := by simp [L]
      have hg0 : g 0 = 0 := by simp [g]
      rw [h0, hg0, zero_sub, norm_neg, inner_zero_left, sub_zero, sub_zero] at hr
      linarith
    have hcs : -⟪Tmap y, x⟫_ℝ ≥ -(‖Tmap y‖ * ‖x‖) := by
      linarith [abs_real_inner_le_norm (Tmap y) x, le_abs_self ⟪Tmap y, x⟫_ℝ]
    have hquad : ‖Tmap y‖ ^ 2 + lamMin ^ 2 * ‖x‖ ^ 2 - 2 * lamMin * ‖Tmap y‖ * ‖x‖ ≥ 0 := by
      nlinarith [sq_nonneg (lamMin * ‖x‖ - ‖Tmap y‖)]
    have hmul : -(‖Tmap y‖ ^ 2) ≤ 2 * lamMin * (L x - ⟪Tmap y, x⟫_ℝ) := by
      nlinarith
    rw [← neg_div, div_le_iff₀ (by positivity : 0 < 2 * lamMin)]
    dsimp only
    linarith
  have hgain_eq : supportLossGain (leastSquaresLoss A y) =
      supportLossGain (fun x ↦ L x - ⟪Tmap y, x⟫_ℝ) := by
    ext S
    rw [hfun, supportLossGain_add_const _ _ hbd S]
  rwa [hgain_eq]

end LeastSquaresWDR

section StructuredSparseGuarantee

/-- End-to-end almost-sure approximation guarantee (`applications.tex:69`) for structured sparse
learning: given an `α`-weakly DR-submodular normalized monotone regularizer `F`, `λ > 0`, a
smooth strongly convex loss `L`, and `z ∼ ℙ ≪ volume`, `ℙ`-almost surely `supportLossGain` is
`(αG, βG)`-weakly DR-modular and PGM on `H(S) = λ * F S - G^{ℓ_z}(S)` achieves
`H(S_hat) ≤ (λ / α) * F(S*) - βG * G^{ℓ_z}(S*) + R * L_H / √T` whenever `L_H > 0`. -/
theorem structured_sparse_pgm_guarantee {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {F : Finset V → ℝ} {α lam : ℝ} (hF0 : F ∅ = 0) (hFmono : Monotone F)
    (hF : IsWeaklyDRSubmodular F α) (hlam : 0 < lam)
    {L : EuclideanSpace ℝ V → ℝ} {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hgrad : ∀ x, HasGradientAt L (g x) x)
    (hRSC : IsRSCOn L g μ Set.univ) (hRSM : IsRSMOn L g ν Set.univ)
    {ℙ : MeasureTheory.Measure (EuclideanSpace ℝ V)} (hℙ : ℙ ≪ MeasureTheory.volume) :
    ∀ᵐ z ∂ℙ, ∃ αG βG : ℝ,
      let Gz : Finset V → ℝ := supportLossGain (fun x ↦ L x - ⟪z, x⟫_ℝ)
      let Hz : Finset V → ℝ := fun S ↦ lam * F S - Gz S
      IsWeaklyDRModular Gz αG βG ∧
        ∀ (T : ℕ) (s₁ : EuclideanSpace ℝ V) (S_star : Finset V),
          s₁ ∈ unitCube V → 1 ≤ T → 0 < lam * F Finset.univ + Gz Finset.univ →
          let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
          let L_H : ℝ := lam * F Finset.univ + Gz Finset.univ
          let η : ℝ := R / (L_H * Real.sqrt (T : ℝ))
          ∃ t < T, ∃ k : Fin (Fintype.card V + 1),
            Hz (chainPrefix (pgmOrder (pgmIterate Hz η s₁ t)) k) ≤
              α⁻¹ * (lam * F S_star) - βG * Gz S_star + R * L_H / Real.sqrt (T : ℝ) := by
  have hae := prop_ls_wdr_mod hμ hν hgrad hRSC hRSM hℙ
  filter_upwards [hae] with z ⟨αG, βG, hmod⟩
  refine ⟨αG, βG, hmod, fun T s₁ S_star hs₁ hT hL_pos ↦ ?_⟩
  let Gz : Finset V → ℝ := supportLossGain (fun x ↦ L x - ⟪z, x⟫_ℝ)
  have hGz_mono : Monotone Gz := by
    intro A B hAB
    dsimp only [Gz]
    rw [supportLossGain_def, supportLossGain_def]
    have hsub : {x : EuclideanSpace ℝ V | vecSupport x ⊆ A} ⊆
        {x : EuclideanSpace ℝ V | vecSupport x ⊆ B} := fun x hx ↦ hx.trans hAB
    have hbd : BddBelow ((fun x ↦ L x - ⟪z, x⟫_ℝ) '' {x | vecSupport x ⊆ B}) := by
      refine ⟨L 0 - ‖g 0 - z‖ ^ 2 / (2 * μ), ?_⟩
      rintro _ ⟨x, -, rfl⟩
      have h0 := (isRSCOn_iff.mp (isRSCOn_sub_inner hRSC z)) (0, x) (Set.mem_univ _)
      simp only [zero_sub, sub_zero, norm_neg, inner_zero_right] at h0
      have hcs : -⟪g 0 - z, x⟫_ℝ ≤ ‖g 0 - z‖ * ‖x‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hsq : μ ^ 2 * ‖x‖ ^ 2 - 2 * μ * ‖g 0 - z‖ * ‖x‖ + ‖g 0 - z‖ ^ 2 ≥ 0 := by
        nlinarith [sq_nonneg (μ * ‖x‖ - ‖g 0 - z‖)]
      have hmul : 2 * μ * (L 0 - (L x - ⟪z, x⟫_ℝ)) ≤ ‖g 0 - z‖ ^ 2 := by
        nlinarith
      have hdiv : L 0 - (L x - ⟪z, x⟫_ℝ) ≤ ‖g 0 - z‖ ^ 2 / (2 * μ) :=
        (le_div_iff₀' (by positivity : 0 < 2 * μ)).mpr hmul
      linarith
    have hinf : sInf ((fun x ↦ L x - ⟪z, x⟫_ℝ) '' {x | vecSupport x ⊆ B}) ≤
        sInf ((fun x ↦ L x - ⟪z, x⟫_ℝ) '' {x | vecSupport x ⊆ A}) :=
      csInf_le_csInf hbd ⟨L 0 - ⟪z, 0⟫_ℝ, 0, by simp, rfl⟩ (Set.image_mono hsub)
    linarith
  exact corr_thresholding (fun _ ↦ rfl) (by simp [hF0]) (supportLossGain_empty _)
    (hF.smul_pos hlam) hmod.supermodular (fun _ _ h ↦ mul_le_mul_of_nonneg_left (hFmono h) hlam.le)
    hGz_mono hs₁ S_star hL_pos hT

/-- Specialization of `structured_sparse_pgm_guarantee` to the least-squares loss
`leastSquaresLoss A y` with a nonsingular measurement matrix `A` (`applications.tex:69-70`). -/
theorem structured_sparse_least_squares_pgm_guarantee {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {F : Finset V → ℝ} {α lam : ℝ} (hF0 : F ∅ = 0) (hFmono : Monotone F)
    (hF : IsWeaklyDRSubmodular F α) (hlam : 0 < lam) {A : Matrix V V ℝ} (hA : IsUnit A)
    {ℙ : MeasureTheory.Measure (EuclideanSpace ℝ V)} (hℙ : ℙ ≪ MeasureTheory.volume) :
    ∀ᵐ y ∂ℙ, ∃ αG βG : ℝ,
      let Gy : Finset V → ℝ := supportLossGain (leastSquaresLoss A y)
      let Hy : Finset V → ℝ := fun S ↦ lam * F S - Gy S
      IsWeaklyDRModular Gy αG βG ∧
        ∀ (T : ℕ) (s₁ : EuclideanSpace ℝ V) (S_star : Finset V),
          s₁ ∈ unitCube V → 1 ≤ T → 0 < lam * F Finset.univ + Gy Finset.univ →
          let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
          let L_H : ℝ := lam * F Finset.univ + Gy Finset.univ
          let η : ℝ := R / (L_H * Real.sqrt (T : ℝ))
          ∃ t < T, ∃ k : Fin (Fintype.card V + 1),
            Hy (chainPrefix (pgmOrder (pgmIterate Hy η s₁ t)) k) ≤
              α⁻¹ * (lam * F S_star) - βG * Gy S_star + R * L_H / Real.sqrt (T : ℝ) := by
  have hae := prop_least_squares_wdr_mod hA hℙ
  filter_upwards [hae] with y ⟨αG, βG, hmod⟩
  refine ⟨αG, βG, hmod, fun T s₁ S_star hs₁ hT hL_pos ↦ ?_⟩
  let Gy : Finset V → ℝ := supportLossGain (leastSquaresLoss A y)
  have hGy_mono : Monotone Gy := by
    intro A₁ B₁ hAB
    dsimp only [Gy]
    rw [supportLossGain_def, supportLossGain_def]
    have hsub : {x : EuclideanSpace ℝ V | vecSupport x ⊆ A₁} ⊆
        {x : EuclideanSpace ℝ V | vecSupport x ⊆ B₁} := fun x hx ↦ hx.trans hAB
    have hbd : BddBelow (leastSquaresLoss A y '' {x | vecSupport x ⊆ B₁}) :=
      ⟨0, by rintro _ ⟨x, -, rfl⟩; rw [leastSquaresLoss_apply]; positivity⟩
    have hinf : sInf (leastSquaresLoss A y '' {x | vecSupport x ⊆ B₁}) ≤
        sInf (leastSquaresLoss A y '' {x | vecSupport x ⊆ A₁}) :=
      csInf_le_csInf hbd ⟨leastSquaresLoss A y 0, 0, by simp, rfl⟩ (Set.image_mono hsub)
    linarith
  exact corr_thresholding (fun _ ↦ rfl) (by simp [hF0]) (supportLossGain_empty _)
    (hF.smul_pos hlam) hmod.supermodular (fun _ _ h ↦ mul_le_mul_of_nonneg_left (hFmono h) hlam.le)
    hGy_mono hs₁ S_star hL_pos hT

/-- Concrete non-diagonal sanity check on `Fin 2` for
`structured_sparse_least_squares_pgm_guarantee`, using the invertible matrix `![![2, 1], ![1, 2]]`,
`F(S) = |S|`, `λ = 1`, and Lebesgue measure. -/
theorem structured_sparse_least_squares_sanity_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
    let F : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ)
    ∀ᵐ y ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))),
      ∃ αG βG : ℝ,
        let Gy : Finset (Fin 2) → ℝ := supportLossGain (leastSquaresLoss A y)
        let Hy : Finset (Fin 2) → ℝ := fun S ↦ 1 * F S - Gy S
        IsWeaklyDRModular Gy αG βG ∧
          ∀ (T : ℕ) (s₁ : EuclideanSpace ℝ (Fin 2)) (S_star : Finset (Fin 2)),
            s₁ ∈ unitCube (Fin 2) → 1 ≤ T → 0 < 1 * F Finset.univ + Gy Finset.univ →
            let R : ℝ := 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ)
            let L_H : ℝ := 1 * F Finset.univ + Gy Finset.univ
            let η : ℝ := R / (L_H * Real.sqrt (T : ℝ))
            ∃ t < T, ∃ k : Fin (Fintype.card (Fin 2) + 1),
              Hy (chainPrefix (pgmOrder (pgmIterate Hy η s₁ t)) k) ≤
                (1 : ℝ)⁻¹ * (1 * F S_star) - βG * Gy S_star + R * L_H / Real.sqrt (T : ℝ) := by
  intro A F
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    dsimp only [A]
    norm_num
  have hF_mod : IsWeaklyDRModular F 1 1 := by
    have hsum : F = fun S : Finset (Fin 2) ↦ ∑ _i ∈ S, (1 : ℝ) := by ext S; simp [F]
    rw [hsum]; exact isWeaklyDRModular_finsetSum _
  exact structured_sparse_least_squares_pgm_guarantee (by simp)
    (fun _ _ h ↦ Nat.cast_le.mpr (Finset.card_le_card h)) hF_mod.submodular one_pos hA
    MeasureTheory.Measure.AbsolutelyContinuous.rfl

end StructuredSparseGuarantee

end Papers.arxiv_1905_12145
