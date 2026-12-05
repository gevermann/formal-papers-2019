/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Sekine, Kazuaki Tanaka, Shin'ichi
   Oishi, "Inverse norm estimation of perturbed Laplace operators and corresponding eigenvalue
   problems", arXiv:1910.02200, https://arxiv.org/abs/1910.02200, DOI:
   https://doi.org/10.1016/j.camwa.2021.12.002. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_02200.Defs

import PaperLib.Analysis.Spectral.RitzSpectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Eigenvalue Characterization of the Perturbed Inverse Norm

Formalizes Section 2 (Theorem 2.1 and Remark 2.2) and Appendix A (Theorem A.1) of Sekine, Tanaka,
and Oishi (`arXiv:1910.02200`, 2021-03-30 revision):

* **Auxiliary eigenvalue problem (4) for `T = A^{1/2} - A^{-1/2} Q^*`**: defines eigenpairs
  `IsEigPairT` and minimal eigenvalues `IsMinimalEigvalT`, proves characterization via
  ground-state eigenpairs (`isMinimalEigvalT_of_eigPair`), and establishes variational existence
  when `T` satisfies a positive lower bound (`exists_minimalEigPairT_of_pos_bound`).
* **Theorem 2.1 (`eig_inverse_norm1`)**: proves that if the minimal eigenvalue `λ'_min` of
  equation (4) is strictly positive, then `T` and `T^*` are bijective via the Riesz–Schauder
  Fredholm alternative on compact perturbations of `A^{1/2}`, so `L = A - Q : 𝒟(A) → X` is
  bijective (`bijective_perturbedOp_of_minimalEigvalT_pos`) and
  `‖L^{-1}‖_{ℬ(X, V)} = 1 / √(λ'_min)` (`eig_inverse_norm1`).
* **Remark 2.2**: proves the expanded inner product identity `inner_opTStar_apply` for equation (7)
  and its equivalence `eig_prob2_iff_eig_probL` with the higher-order eigenvalue problem (8) on
  `𝒟(A)` under `u' = A^{-1/2} u`.
* **Appendix Theorem A.1 (`eig_inverse_norm2`)**: proves that if the minimal eigenvalue `λ'_min`
  of equation (7) is strictly positive, then `L` is bijective
  (`bijective_perturbedOp_of_minimalEigvalTStar_pos`) and `‖L^{-1}‖_{ℬ(X, V)} = 1 / √(λ'_min)`
  (`eig_inverse_norm2`).

## Main declarations

* `Papers.arxiv_1910_02200.IsEigPairT`, `Papers.arxiv_1910_02200.IsMinimalEigvalT`,
  `Papers.arxiv_1910_02200.isMinimalEigvalT_of_eigPair`,
  `Papers.arxiv_1910_02200.exists_minimalEigPairT_of_pos_bound`.
* `Papers.arxiv_1910_02200.bijective_perturbedOp_of_minimalEigvalT_pos`,
  `Papers.arxiv_1910_02200.eig_inverse_norm1`.
* `Papers.arxiv_1910_02200.inner_opTStar_apply`,
  `Papers.arxiv_1910_02200.eig_prob2_iff_eig_probL`.
* `Papers.arxiv_1910_02200.IsEigPairTStar`, `Papers.arxiv_1910_02200.IsMinimalEigvalTStar`,
  `Papers.arxiv_1910_02200.isMinimalEigvalTStar_of_eigPair`,
  `Papers.arxiv_1910_02200.bijective_perturbedOp_of_minimalEigvalTStar_pos`,
  `Papers.arxiv_1910_02200.eig_inverse_norm2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1910.02200`, 2021-03-30 revision), Section 2 (lines 300–414)
and Appendix A (lines 821–857):
* Eigenvalue problem (4): `IsEigPairT`, `IsMinimalEigvalT`, `isMinimalEigvalT_of_eigPair`,
  `exists_minimalEigPairT_of_pos_bound`.
* Theorem 2.1: `bijective_perturbedOp_of_minimalEigvalT_pos`, `eig_inverse_norm1`.
* Remark 2.2 (equations (7) and (8)): `inner_opTStar_apply`, `eig_prob2_iff_eig_probL`.
* Theorem A.1: `IsEigPairTStar`, `IsMinimalEigvalTStar`,
  `bijective_perturbedOp_of_minimalEigvalTStar_pos`, `eig_inverse_norm2`.

## Implementation notes

* Remark 2.2 (`main.tex` line 397) attaches subscript `V` to `(T^* u, T^* v)` when expanding
  equation (7); `inner_opTStar_apply` proves the identity with the `X`-inner product
  `⟪T^* u, T^* v⟫_X`, matching equation (7) (see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open Filter Module Topology
open scoped InnerProductSpace

namespace Papers.arxiv_1910_02200

section EigenvalueNorm

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
  (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)

/-! ### 1. Eigenvalue Problem (4) and Variational Characterization -/

/-- Eigenpair `(u, λ')` of equation (4): `u ≠ 0` and
`⟪T u, T v⟫_X = λ' ⟪J u, J v⟫_X` for all `v ∈ V`. -/
def IsEigPairT (Q : X →L[ℝ] X) (u : V) (lam : ℝ) : Prop :=
  u ≠ 0 ∧ ∀ v : V,
    ⟪opT J hJ hdense hinf hJinj Q u, opT J hJ hdense hinf hJinj Q v⟫_ℝ = lam * ⟪J u, J v⟫_ℝ

@[simp]
theorem isEigPairT_iff (Q : X →L[ℝ] X) (u : V) (lam : ℝ) :
    IsEigPairT J hJ hdense hinf hJinj Q u lam ↔
      u ≠ 0 ∧ ∀ v : V,
        ⟪opT J hJ hdense hinf hJinj Q u, opT J hJ hdense hinf hJinj Q v⟫_ℝ = lam * ⟪J u, J v⟫_ℝ :=
  Iff.rfl

/-- Minimal eigenvalue `λ'_min ≥ 0` of equation (4), characterized by the Rayleigh quotient
lower bound `λ'_min * ‖J u‖ ^ 2 ≤ ‖T u‖ ^ 2` for all `u ∈ V` and
`IsGLB { ‖T u‖ ^ 2 / ‖J u‖ ^ 2 | u ≠ 0 } λ'_min`. -/
def IsMinimalEigvalT (Q : X →L[ℝ] X) (lamMin' : ℝ) : Prop :=
  0 ≤ lamMin' ∧
    (∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2) ∧
    IsGLB ((fun u : V ↦ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 / ‖J u‖ ^ 2) '' {u : V | u ≠ 0})
      lamMin'

@[simp]
theorem isMinimalEigvalT_iff (Q : X →L[ℝ] X) (lamMin' : ℝ) :
    IsMinimalEigvalT J hJ hdense hinf hJinj Q lamMin' ↔
      0 ≤ lamMin' ∧
        (∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2) ∧
        IsGLB ((fun u : V ↦ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 / ‖J u‖ ^ 2) ''
          {u : V | u ≠ 0}) lamMin' :=
  Iff.rfl

omit [CompleteSpace V] [CompleteSpace X] in
private lemma isMinimalEigval_of_eigPair_general (hJinj : Function.Injective J)
    {S : V →L[ℝ] X} {u₀ : V} {lamMin' : ℝ}
    (hu₀ : u₀ ≠ 0) (heig : ⟪S u₀, S u₀⟫_ℝ = lamMin' * ⟪J u₀, J u₀⟫_ℝ)
    (hnonneg : 0 ≤ lamMin') (hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖S u‖ ^ 2) :
    0 ≤ lamMin' ∧ (∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖S u‖ ^ 2) ∧
      IsGLB ((fun u : V ↦ ‖S u‖ ^ 2 / ‖J u‖ ^ 2) '' {u : V | u ≠ 0}) lamMin' := by
  refine ⟨hnonneg, hlb, ⟨?_, ?_⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hJu : 0 < ‖J u‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦ hu (hJinj (h.trans (map_zero J).symm)))
    exact (le_div_iff₀ hJu).mpr (hlb u)
  · intro y hy
    have hJu₀ : ‖J u₀‖ ^ 2 ≠ 0 :=
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦
        hu₀ (hJinj (h.trans (map_zero J).symm)))).ne'
    have hmem : ‖S u₀‖ ^ 2 / ‖J u₀‖ ^ 2 ∈
        (fun u : V ↦ ‖S u‖ ^ 2 / ‖J u‖ ^ 2) '' {u : V | u ≠ 0} :=
      ⟨u₀, hu₀, rfl⟩
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at heig
    have hval : ‖S u₀‖ ^ 2 / ‖J u₀‖ ^ 2 = lamMin' := by
      rw [heig, mul_div_cancel_right₀ _ hJu₀]
    exact hval ▸ hy hmem

/-- An eigenpair `(u₀, λ'_min)` of equation (4) attaining the lower bound
`λ'_min * ‖J u‖ ^ 2 ≤ ‖T u‖ ^ 2` certifies that `λ'_min` is the minimal eigenvalue. -/
theorem isMinimalEigvalT_of_eigPair (Q : X →L[ℝ] X) {u₀ : V} {lamMin' : ℝ}
    (heig : IsEigPairT J hJ hdense hinf hJinj Q u₀ lamMin')
    (hnonneg : 0 ≤ lamMin')
    (hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2) :
    IsMinimalEigvalT J hJ hdense hinf hJinj Q lamMin' :=
  isMinimalEigval_of_eigPair_general J hJinj heig.1 (heig.2 u₀) hnonneg hlb

private def compactPerturbT (Q : X →L[ℝ] X) : V →L[ℝ] V :=
  ((sqrtEquiv J hJ hdense hinf hJinj).symm : X →L[ℝ] V).comp
    ((invSqrtOp J hJ hdense hinf hJinj).comp (Q.adjoint.comp J))

private lemma isCompactOperator_compactPerturbT (Q : X →L[ℝ] X) :
    IsCompactOperator (compactPerturbT J hJ hdense hinf hJinj Q) := by
  have h1 : IsCompactOperator ((invSqrtOp J hJ hdense hinf hJinj).comp (Q.adjoint.comp J)) :=
    (isCompactOperator_invSqrtOp J hJ hdense hinf hJinj).comp_clm (Q.adjoint.comp J)
  exact h1.clm_comp ((sqrtEquiv J hJ hdense hinf hJinj).symm : X →L[ℝ] V)

private lemma sqrtEquiv_symm_opT_eq (Q : X →L[ℝ] X) (u : V) :
    (sqrtEquiv J hJ hdense hinf hJinj).symm (opT J hJ hdense hinf hJinj Q u) =
      u - compactPerturbT J hJ hdense hinf hJinj Q u := by
  rw [opT_apply J hJ hdense hinf hJinj, map_sub, LinearIsometryEquiv.symm_apply_apply]
  rfl

private lemma isCoercive_bilinear_opT (Q : X →L[ℝ] X) {c : ℝ} (hc : 0 < c)
    (hbnd : ∀ u : V, c * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2) :
    IsCoercive ((innerSL ℝ).bilinearComp
      (opT J hJ hdense hinf hJinj Q) (opT J hJ hdense hinf hJinj Q)) := by
  let T := opT J hJ hdense hinf hJinj Q
  let KV := compactPerturbT J hJ hdense hinf hJinj Q
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 := hbnd u
    rw [show opT J hJ hdense hinf hJinj Q u = T u from rfl, hu, norm_zero] at h1
    have hJu0 : ‖J u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖J u‖]
    have hJu : J u = 0 := norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖J u‖])
    exact hJinj (hJu.trans (map_zero J).symm)
  have hnotEig : ¬ Module.End.HasEigenvalue (KV : Module.End ℝ V) (1 : ℝ) := by
    intro heig
    obtain ⟨u, hmem, hu0⟩ := heig.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, one_smul] at hmem
    have hsub : (sqrtEquiv J hJ hdense hinf hJinj).symm (T u) = 0 := by
      rw [sqrtEquiv_symm_opT_eq J hJ hdense hinf hJinj Q u, show KV u = u from hmem, sub_self]
    have hTu : T u = 0 := (sqrtEquiv J hJ hdense hinf hJinj).symm.injective
      (hsub.trans (map_zero _).symm)
    exact hu0 (hTinj (hTu.trans (map_zero T).symm))
  obtain ⟨K, hK⟩ :=
    (isCompactOperator_compactPerturbT J hJ hdense hinf hJinj Q).antilipschitz_of_not_hasEigenvalue
      one_ne_zero hnotEig
  refine ⟨((K : ℝ) + 1)⁻¹ ^ 2, by positivity, fun u ↦ ?_⟩
  have hanti := hK.le_mul_dist u 0
  rw [map_zero, dist_zero_right, dist_zero_right, sub_apply, smul_apply, one_smul,
    one_apply_eq_self, norm_sub_rev, ← sqrtEquiv_symm_opT_eq J hJ hdense hinf hJinj Q u,
    LinearIsometryEquiv.norm_map] at hanti
  have hle : ‖u‖ ≤ ((K : ℝ) + 1) * ‖T u‖ :=
    hanti.trans (mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) (norm_nonneg _))
  have hposK : 0 < (K : ℝ) + 1 := by positivity
  have hle' : ((K : ℝ) + 1)⁻¹ * ‖u‖ ≤ ‖T u‖ := (inv_mul_le_iff₀ hposK).mpr hle
  have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg (T u))).mpr hle'
  rw [mul_pow] at hsq
  simp only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]
  linarith

/-- If `T` satisfies a strictly positive lower bound `c * ‖J u‖ ^ 2 ≤ ‖T u‖ ^ 2`, then
equation (4) admits a strictly positive minimal eigenvalue `λ'_min > 0` and an
associated eigenpair `(u₀, λ'_min)`. -/
theorem exists_minimalEigPairT_of_pos_bound (Q : X →L[ℝ] X) {c : ℝ} (hc : 0 < c)
    (hbnd : ∀ u : V, c * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2) :
    ∃ lamMin' > 0, IsMinimalEigvalT J hJ hdense hinf hJinj Q lamMin' ∧
      ∃ u₀ : V, IsEigPairT J hJ hdense hinf hJinj Q u₀ lamMin' := by
  let BT : V →L[ℝ] V →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (opT J hJ hdense hinf hJinj Q) (opT J hJ hdense hinf hJinj Q)
  have hBT : IsCoercive BT := isCoercive_bilinear_opT J hJ hdense hinf hJinj Q hc hbnd
  have hsymm : ∀ u v : V, BT u v = BT v u := fun u v ↦ by
    simp only [BT, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    exact real_inner_comm _ _
  let lamMin' := hBT.variationalEigval hsymm J hJ hdense hinf 0
  let u₀ := hBT.variationalEigenvec hsymm J hJ hdense hinf 0
  have hpos : 0 < lamMin' := hBT.variationalEigval_pos hsymm J hJ hdense hinf 0
  have heig : IsEigPairT J hJ hdense hinf hJinj Q u₀ lamMin' := by
    refine ⟨hBT.variationalEigenvec_ne_zero hsymm J hJ hdense hinf 0, fun v ↦ ?_⟩
    have h := hBT.variationalEigenvec_apply_eq hsymm J hJ hdense hinf 0 v
    simp only [BT, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply] at h
    exact h
  have hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 := by
    intro u
    have h := hBT.variationalEigval_mul_sq_le_apply_self hsymm J hJ hdense hinf (i := 0) (v := u)
      (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    simp only [BT, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] at h
    exact h
  exact ⟨lamMin', hpos,
    isMinimalEigvalT_of_eigPair J hJ hdense hinf hJinj Q heig hpos.le hlb, u₀, heig⟩

/-! ### 2. Theorem 2.1 -/

omit [CompleteSpace V] [CompleteSpace X] in
private lemma norm_map_le_inv_sqrt_mul {S : V →L[ℝ] X} {lamMin' : ℝ} (hpos : 0 < lamMin')
    (hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖S u‖ ^ 2) (φ : V) :
    ‖J φ‖ ≤ (Real.sqrt lamMin')⁻¹ * ‖S φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  exact (le_inv_mul_iff₀ hpos).mpr (hlb φ)

omit [CompleteSpace V] [CompleteSpace X] in
private lemma injective_of_pos_bound (hJinj : Function.Injective J)
    {S : V →L[ℝ] X} {lamMin' : ℝ} (hpos : 0 < lamMin')
    (hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖S u‖ ^ 2) :
    Function.Injective S := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have h1 := norm_map_le_inv_sqrt_mul J hpos hlb φ
  rw [hφ, norm_zero, mul_zero] at h1
  exact hJinj ((norm_le_zero_iff.mp h1).trans (map_zero J).symm)

private lemma bijective_of_sqrt_sub_compact (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    {LV : V →L[ℝ] X} {KV : V →L[ℝ] V}
    (hK : IsCompactOperator KV) (hinj : Function.Injective LV)
    (hfac : ∀ u : V, (sqrtEquiv J hJ hdense hinf hJinj).symm (LV u) = u - KV u) :
    Function.Bijective LV := by
  have h1minK_inj : Function.Injective (ContinuousLinearMap.id ℝ V - KV) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [sub_apply, ContinuousLinearMap.id_apply, ← hfac u] at hu
    have hLVu : LV u = 0 := (sqrtEquiv J hJ hdense hinf hJinj).symm.injective
      (hu.trans (map_zero _).symm)
    exact hinj (hLVu.trans (map_zero LV).symm)
  have hnotEig : ¬ Module.End.HasEigenvalue (KV : Module.End ℝ V) (1 : ℝ) := by
    intro heig
    obtain ⟨u, hmem, hu0⟩ := heig.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, one_smul] at hmem
    have h0 : (ContinuousLinearMap.id ℝ V - KV) u = 0 := by
      simp [show KV u = u from hmem]
    exact hu0 (h1minK_inj (h0.trans (map_zero _).symm))
  have hres : (1 : ℝ) ∈ resolventSet ℝ KV :=
    (hK.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hnotEig
  rw [spectrum.mem_resolventSet_iff] at hres
  have hbijSub : Function.Bijective (ContinuousLinearMap.id ℝ V - KV) := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      (ContinuousLinearMap.isUnit_iff_bijective.mp hres)
  have hcomp : LV = (sqrtEquiv J hJ hdense hinf hJinj : V →L[ℝ] X).comp
      (ContinuousLinearMap.id ℝ V - KV) := by
    ext u
    have h := congrArg (sqrtEquiv J hJ hdense hinf hJinj) (hfac u)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  rw [hcomp]
  exact (sqrtEquiv J hJ hdense hinf hJinj).bijective.comp hbijSub

private lemma inner_opT_eq_inner_opTStar (Q : X →L[ℝ] X) (u v : V) :
    ⟪opT J hJ hdense hinf hJinj Q u, J v⟫_ℝ = ⟪J u, opTStar J hJ hdense hinf hJinj Q v⟫_ℝ := by
  rw [opT_apply J hJ hdense hinf hJinj, opTStar_apply J hJ hdense hinf hJinj,
    inner_sub_left, inner_sub_right, inner_map_sqrtEquiv_eq J hJ hdense hinf hJinj]
  congr 1
  calc
    ⟪invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J u)), J v⟫_ℝ
      = ⟪Q.adjoint (J u), invSqrtOp J hJ hdense hinf hJinj (J v)⟫_ℝ :=
          isSymmetric_invSqrtOp J hJ hdense hinf hJinj _ _
    _ = ⟪invSqrtOp J hJ hdense hinf hJinj (J v), Q.adjoint (J u)⟫_ℝ :=
          real_inner_comm _ _
    _ = ⟪Q (invSqrtOp J hJ hdense hinf hJinj (J v)), J u⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_right Q _ (J u)
    _ = ⟪J u, Q (invSqrtOp J hJ hdense hinf hJinj (J v))⟫_ℝ :=
          real_inner_comm _ _

private def compactPerturbTStar (Q : X →L[ℝ] X) : V →L[ℝ] V :=
  ((sqrtEquiv J hJ hdense hinf hJinj).symm : X →L[ℝ] V).comp
    (Q.comp ((invSqrtOp J hJ hdense hinf hJinj).comp J))

private lemma isCompactOperator_compactPerturbTStar (Q : X →L[ℝ] X) :
    IsCompactOperator (compactPerturbTStar J hJ hdense hinf hJinj Q) := by
  have h1 : IsCompactOperator ((invSqrtOp J hJ hdense hinf hJinj).comp J) :=
    (isCompactOperator_invSqrtOp J hJ hdense hinf hJinj).comp_clm J
  have h2 : IsCompactOperator (Q.comp ((invSqrtOp J hJ hdense hinf hJinj).comp J)) :=
    h1.clm_comp Q
  exact h2.clm_comp ((sqrtEquiv J hJ hdense hinf hJinj).symm : X →L[ℝ] V)

private lemma sqrtEquiv_symm_opTStar_eq (Q : X →L[ℝ] X) (u : V) :
    (sqrtEquiv J hJ hdense hinf hJinj).symm (opTStar J hJ hdense hinf hJinj Q u) =
      u - compactPerturbTStar J hJ hdense hinf hJinj Q u := by
  rw [opTStar_apply J hJ hdense hinf hJinj, map_sub, LinearIsometryEquiv.symm_apply_apply]
  rfl

private def opTEquiv (Q : X →L[ℝ] X) (hbij : Function.Bijective (opT J hJ hdense hinf hJinj Q)) :
    V ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofBijective (opT J hJ hdense hinf hJinj Q)
    ((LinearMap.ker_eq_bot (f := (opT J hJ hdense hinf hJinj Q : V →ₗ[ℝ] X))).mpr hbij.1)
    ((LinearMap.range_eq_top (f := (opT J hJ hdense hinf hJinj Q : V →ₗ[ℝ] X))).mpr hbij.2)

private lemma opTStar_opTStarEquiv_symm (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) (f : X) :
    opTStar J hJ hdense hinf hJinj Q
      ((opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm f) = f := by
  rw [opTStar_eq_perturbedOp J hJ hdense hinf hJinj]
  have heq : (⟨(sqrtEquiv J hJ hdense hinf hJinj).symm
        (J ((opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm f)),
      sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj _⟩ : domA J) =
      ⟨perturbedInvOp J hJ hdense hinf hJinj Q hbij f,
        perturbedInvOp_mem_domA J hJ hdense hinf hJinj Q hbij f⟩ :=
    Subtype.ext (perturbedInvOp_apply J hJ hdense hinf hJinj Q hbij f).symm
  rw [heq, perturbedOp_perturbedInvOp]

private lemma opTStarEquiv_apply (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) (u : V) :
    opTStarEquiv J hJ hdense hinf hJinj Q hbij u = opTStar J hJ hdense hinf hJinj Q u := by
  have hinj : Function.Injective (opTStar J hJ hdense hinf hJinj Q) :=
    ((bijective_opTStar_iff_bijective_perturbedOp J hJ hdense hinf hJinj Q).mpr hbij).1
  apply (opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply hinj
  rw [opTStar_opTStarEquiv_symm]

private lemma norm_comp_symm_eq_inv_sqrt (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    {E : V ≃L[ℝ] X} {lamMin' : ℝ} (hpos : 0 < lamMin')
    (hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖E u‖ ^ 2)
    (hglb : IsGLB ((fun u : V ↦ ‖E u‖ ^ 2 / ‖J u‖ ^ 2) '' {u : V | u ≠ 0}) lamMin') :
    ‖J.comp E.symm.toContinuousLinearMap‖ = 1 / Real.sqrt lamMin' := by
  let S : X →L[ℝ] X := J.comp E.symm.toContinuousLinearMap
  have hS_apply : ∀ x : X, S x = J (E.symm x) := fun _ ↦ rfl
  have hupper : ‖S‖ ≤ (Real.sqrt lamMin')⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound S (by positivity) fun x ↦ ?_
    rw [hS_apply]
    have h1 := norm_map_le_inv_sqrt_mul J (S := (E : V →L[ℝ] X)) hpos hlb (E.symm x)
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h1
  have hSpos : 0 < ‖S‖ := by
    let u₀ : V := (sqrtEquiv J hJ hdense hinf hJinj).symm (laplaceBasis J hJ hdense hinf 0)
    have hu₀ : u₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (sqrtEquiv J hJ hdense hinf hJinj) h0
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.map_zero] at h1
      exact (laplaceBasis J hJ hdense hinf).orthonormal.ne_zero 0 h1
    have hJu₀ : 0 < ‖J u₀‖ :=
      norm_pos_iff.mpr fun h ↦ hu₀ (hJinj (h.trans (map_zero J).symm))
    have hle := S.le_opNorm (E u₀)
    rw [hS_apply, ContinuousLinearEquiv.symm_apply_apply] at hle
    exact pos_of_mul_pos_left (hJu₀.trans_le hle) (norm_nonneg _)
  have hlb_set : (‖S‖ ^ 2)⁻¹ ∈
      lowerBounds ((fun u : V ↦ ‖E u‖ ^ 2 / ‖J u‖ ^ 2) '' {u : V | u ≠ 0}) := by
    rintro _ ⟨u, hu, rfl⟩
    have hJu : 0 < ‖J u‖ := norm_pos_iff.mpr fun h ↦ hu (hJinj (h.trans (map_zero J).symm))
    have hle := S.le_opNorm (E u)
    rw [hS_apply, ContinuousLinearEquiv.symm_apply_apply] at hle
    have hle' : ‖S‖⁻¹ * ‖J u‖ ≤ ‖E u‖ := (inv_mul_le_iff₀ hSpos).mpr hle
    have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hle'
    rw [mul_pow, inv_pow] at hsq
    exact (le_div_iff₀ (sq_pos_of_pos hJu)).mpr hsq
  have hle_lam : (‖S‖ ^ 2)⁻¹ ≤ lamMin' := hglb.2 hlb_set
  have hlam_le : lamMin'⁻¹ ≤ ‖S‖ ^ 2 := (inv_le_comm₀ (sq_pos_of_pos hSpos) hpos).mp hle_lam
  have hlower : (Real.sqrt lamMin')⁻¹ ≤ ‖S‖ := by
    have hsq := Real.sqrt_le_sqrt hlam_le
    rwa [Real.sqrt_inv, Real.sqrt_sq hSpos.le] at hsq
  rw [one_div]
  exact le_antisymm hupper hlower

/-- **Theorem 2.1 (bijectivity)**: if the minimal eigenvalue `λ'_min` of equation (4) is
strictly positive, then `L = A - Q : 𝒟(A) → X` is bijective. -/
theorem bijective_perturbedOp_of_minimalEigvalT_pos (Q : X →L[ℝ] X) {lamMin' : ℝ}
    (hmin : IsMinimalEigvalT J hJ hdense hinf hJinj Q lamMin') (hpos : 0 < lamMin') :
    Function.Bijective (perturbedOp J Q) := by
  have hTinj : Function.Injective (opT J hJ hdense hinf hJinj Q) :=
    injective_of_pos_bound J hJinj hpos hmin.2.1
  have hTbij : Function.Bijective (opT J hJ hdense hinf hJinj Q) :=
    bijective_of_sqrt_sub_compact J hJ hdense hinf hJinj
      (isCompactOperator_compactPerturbT J hJ hdense hinf hJinj Q) hTinj
      (sqrtEquiv_symm_opT_eq J hJ hdense hinf hJinj Q)
  have hTstarInj : Function.Injective (opTStar J hJ hdense hinf hJinj Q) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have horth : ∀ x : X, ⟪x, J v⟫_ℝ = 0 := by
      intro x
      obtain ⟨u, rfl⟩ := hTbij.2 x
      rw [inner_opT_eq_inner_opTStar J hJ hdense hinf hJinj, hv, inner_zero_right]
    have hJv : J v = 0 := inner_self_eq_zero.mp (horth (J v))
    exact hJinj (hJv.trans (map_zero J).symm)
  have hTstarBij : Function.Bijective (opTStar J hJ hdense hinf hJinj Q) :=
    bijective_of_sqrt_sub_compact J hJ hdense hinf hJinj
      (isCompactOperator_compactPerturbTStar J hJ hdense hinf hJinj Q) hTstarInj
      (sqrtEquiv_symm_opTStar_eq J hJ hdense hinf hJinj Q)
  exact (bijective_opTStar_iff_bijective_perturbedOp J hJ hdense hinf hJinj Q).mp hTstarBij

/-- **Theorem 2.1 (inverse norm identity, equation (5))**: if the minimal eigenvalue `λ'_min` of
equation (4) is strictly positive, then `‖L^{-1}‖_{ℬ(X, V)} = 1 / √(λ'_min)`. -/
theorem eig_inverse_norm1 (Q : X →L[ℝ] X) {lamMin' : ℝ}
    (hmin : IsMinimalEigvalT J hJ hdense hinf hJinj Q lamMin') (hpos : 0 < lamMin')
    (hbij : Function.Bijective (perturbedOp J Q)) :
    ‖perturbedInvOp J hJ hdense hinf hJinj Q hbij‖ = 1 / Real.sqrt lamMin' := by
  have hTinj : Function.Injective (opT J hJ hdense hinf hJinj Q) :=
    injective_of_pos_bound J hJinj hpos hmin.2.1
  have hTbij : Function.Bijective (opT J hJ hdense hinf hJinj Q) :=
    bijective_of_sqrt_sub_compact J hJ hdense hinf hJinj
      (isCompactOperator_compactPerturbT J hJ hdense hinf hJinj Q) hTinj
      (sqrtEquiv_symm_opT_eq J hJ hdense hinf hJinj Q)
  let eT : V ≃L[ℝ] X := opTEquiv J hJ hdense hinf hJinj Q hTbij
  let eTstar : V ≃L[ℝ] X := opTStarEquiv J hJ hdense hinf hJinj Q hbij
  let S₁ : X →L[ℝ] X := J.comp eTstar.symm.toContinuousLinearMap
  let S₂ : X →L[ℝ] X := J.comp eT.symm.toContinuousLinearMap
  have hadj : S₁.adjoint = S₂ := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, J (eTstar.symm y)⟫_ℝ = ⟪J (eT.symm x), y⟫_ℝ
    have hx : opT J hJ hdense hinf hJinj Q (eT.symm x) = x := eT.apply_symm_apply x
    have hy : opTStar J hJ hdense hinf hJinj Q (eTstar.symm y) = y :=
      opTStar_opTStarEquiv_symm J hJ hdense hinf hJinj Q hbij y
    conv_lhs => rw [← hx]
    conv_rhs => rw [← hy]
    exact inner_opT_eq_inner_opTStar J hJ hdense hinf hJinj Q (eT.symm x) (eTstar.symm y)
  have hnorm_eq : ‖perturbedInvOp J hJ hdense hinf hJinj Q hbij‖ = ‖S₂‖ := by
    rw [norm_perturbedInvOp_eq J hJ hdense hinf hJinj]
    change ‖S₁‖ = ‖S₂‖
    rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
  rw [hnorm_eq]
  exact norm_comp_symm_eq_inv_sqrt J hJ hdense hinf hJinj hpos hmin.2.1 hmin.2.2

/-! ### 3. Remark 2.2: Dual Eigenvalue Formulation (Equations (7) and (8)) -/

/-- Quadratic inner product expansion for `T^* = A^{1/2} - Q A^{-1/2}` (Remark 2.2,
equation (7)). -/
theorem inner_opTStar_apply (Q : X →L[ℝ] X) (u v : V) :
    ⟪opTStar J hJ hdense hinf hJinj Q u, opTStar J hJ hdense hinf hJinj Q v⟫_ℝ =
      ⟪u, v⟫_ℝ -
        ⟪sqrtEquiv J hJ hdense hinf hJinj u,
          Q (invSqrtOp J hJ hdense hinf hJinj (J v))⟫_ℝ -
        ⟪Q (invSqrtOp J hJ hdense hinf hJinj (J u)),
          sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ +
        ⟪Q (invSqrtOp J hJ hdense hinf hJinj (J u)),
          Q (invSqrtOp J hJ hdense hinf hJinj (J v))⟫_ℝ := by
  rw [opTStar_apply J hJ hdense hinf hJinj, opTStar_apply J hJ hdense hinf hJinj,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_sqrtEquiv J hJ hdense hinf hJinj]
  ring

/-- Equivalence between equation (7) for `T^*` on `V` and equation (8) for `L = A - Q` on
`𝒟(A)` under `u' = A^{-1/2} u` (Remark 2.2). -/
theorem eig_prob2_iff_eig_probL (Q : X →L[ℝ] X) (u v : V) (lam' : ℝ) :
    ⟪opTStar J hJ hdense hinf hJinj Q u, opTStar J hJ hdense hinf hJinj Q v⟫_ℝ =
      lam' * ⟪J u, J v⟫_ℝ ↔
      ⟪perturbedOp J Q
          ⟨(sqrtEquiv J hJ hdense hinf hJinj).symm (J u),
            sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj u⟩,
        perturbedOp J Q
          ⟨(sqrtEquiv J hJ hdense hinf hJinj).symm (J v),
            sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj v⟩⟫_ℝ =
        lam' * ⟪(sqrtEquiv J hJ hdense hinf hJinj).symm (J u),
          (sqrtEquiv J hJ hdense hinf hJinj).symm (J v)⟫_ℝ := by
  rw [← opTStar_eq_perturbedOp J hJ hdense hinf hJinj Q u,
    ← opTStar_eq_perturbedOp J hJ hdense hinf hJinj Q v,
    inner_sqrtEquiv_symm J hJ hdense hinf hJinj (J u) (J v)]

/-! ### 4. Appendix Theorem A.1 -/

/-- Eigenpair `(u, λ')` of equation (7): `u ≠ 0` and
`⟪T^* u, T^* v⟫_X = λ' ⟪J u, J v⟫_X` for all `v ∈ V`. -/
def IsEigPairTStar (Q : X →L[ℝ] X) (u : V) (lam : ℝ) : Prop :=
  u ≠ 0 ∧ ∀ v : V,
    ⟪opTStar J hJ hdense hinf hJinj Q u, opTStar J hJ hdense hinf hJinj Q v⟫_ℝ =
      lam * ⟪J u, J v⟫_ℝ

/-- Minimal eigenvalue `λ'_min ≥ 0` of equation (7), characterized by the Rayleigh
quotient lower bound `λ'_min * ‖J u‖ ^ 2 ≤ ‖T^* u‖ ^ 2` for all `u ∈ V` and
`IsGLB { ‖T^* u‖ ^ 2 / ‖J u‖ ^ 2 | u ≠ 0 } λ'_min`. -/
def IsMinimalEigvalTStar (Q : X →L[ℝ] X) (lamMin' : ℝ) : Prop :=
  0 ≤ lamMin' ∧
    (∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖opTStar J hJ hdense hinf hJinj Q u‖ ^ 2) ∧
    IsGLB ((fun u : V ↦ ‖opTStar J hJ hdense hinf hJinj Q u‖ ^ 2 / ‖J u‖ ^ 2) ''
      {u : V | u ≠ 0}) lamMin'

/-- An eigenpair `(u₀, λ'_min)` of equation (7) attaining the lower bound
`λ'_min * ‖J u‖ ^ 2 ≤ ‖T^* u‖ ^ 2` certifies that `λ'_min` is the minimal eigenvalue. -/
theorem isMinimalEigvalTStar_of_eigPair (Q : X →L[ℝ] X) {u₀ : V} {lamMin' : ℝ}
    (heig : IsEigPairTStar J hJ hdense hinf hJinj Q u₀ lamMin')
    (hnonneg : 0 ≤ lamMin')
    (hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤ ‖opTStar J hJ hdense hinf hJinj Q u‖ ^ 2) :
    IsMinimalEigvalTStar J hJ hdense hinf hJinj Q lamMin' :=
  isMinimalEigval_of_eigPair_general J hJinj heig.1 (heig.2 u₀) hnonneg hlb

/-- **Theorem A.1 (bijectivity)**: if the minimal eigenvalue `λ'_min` of equation (7) is
strictly positive, then `L = A - Q : 𝒟(A) → X` is bijective. -/
theorem bijective_perturbedOp_of_minimalEigvalTStar_pos (Q : X →L[ℝ] X) {lamMin' : ℝ}
    (hmin : IsMinimalEigvalTStar J hJ hdense hinf hJinj Q lamMin') (hpos : 0 < lamMin') :
    Function.Bijective (perturbedOp J Q) := by
  have hTstarInj : Function.Injective (opTStar J hJ hdense hinf hJinj Q) :=
    injective_of_pos_bound J hJinj hpos hmin.2.1
  have hTstarBij : Function.Bijective (opTStar J hJ hdense hinf hJinj Q) :=
    bijective_of_sqrt_sub_compact J hJ hdense hinf hJinj
      (isCompactOperator_compactPerturbTStar J hJ hdense hinf hJinj Q) hTstarInj
      (sqrtEquiv_symm_opTStar_eq J hJ hdense hinf hJinj Q)
  exact (bijective_opTStar_iff_bijective_perturbedOp J hJ hdense hinf hJinj Q).mp hTstarBij

/-- **Theorem A.1 (inverse norm identity)**: if the minimal eigenvalue `λ'_min` of equation (7)
is strictly positive, then `‖L^{-1}‖_{ℬ(X, V)} = 1 / √(λ'_min)`. -/
theorem eig_inverse_norm2 (Q : X →L[ℝ] X) {lamMin' : ℝ}
    (hmin : IsMinimalEigvalTStar J hJ hdense hinf hJinj Q lamMin') (hpos : 0 < lamMin')
    (hbij : Function.Bijective (perturbedOp J Q)) :
    ‖perturbedInvOp J hJ hdense hinf hJinj Q hbij‖ = 1 / Real.sqrt lamMin' := by
  rw [norm_perturbedInvOp_eq J hJ hdense hinf hJinj]
  have hlb : ∀ u : V, lamMin' * ‖J u‖ ^ 2 ≤
      ‖opTStarEquiv J hJ hdense hinf hJinj Q hbij u‖ ^ 2 := by
    intro u
    rw [opTStarEquiv_apply]
    exact hmin.2.1 u
  have hglb : IsGLB ((fun u : V ↦
      ‖opTStarEquiv J hJ hdense hinf hJinj Q hbij u‖ ^ 2 / ‖J u‖ ^ 2) '' {u : V | u ≠ 0})
      lamMin' := by
    have hfun : (fun u : V ↦ ‖opTStarEquiv J hJ hdense hinf hJinj Q hbij u‖ ^ 2 / ‖J u‖ ^ 2) =
        fun u : V ↦ ‖opTStar J hJ hdense hinf hJinj Q u‖ ^ 2 / ‖J u‖ ^ 2 := by
      ext u
      rw [opTStarEquiv_apply]
    rw [hfun]
    exact hmin.2.2
  exact norm_comp_symm_eq_inv_sqrt J hJ hdense hinf hJinj hpos hlb hglb

end EigenvalueNorm

end Papers.arxiv_1910_02200
