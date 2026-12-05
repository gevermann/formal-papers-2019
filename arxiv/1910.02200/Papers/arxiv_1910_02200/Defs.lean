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

public import PaperLib.Analysis.Spectral.RitzSpectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Core Operator Setup for Perturbed Positive Self-Adjoint Operators

Defines the Hilbert-space operator framework of Sekine, Tanaka, and Oishi (`arXiv:1910.02200`,
Sections 1–2):

* **Unperturbed positive self-adjoint operator `A` and spectral decomposition**: given real
  Hilbert spaces `V` and `X` with `¬ FiniteDimensional ℝ X` and an injective compact dense-range
  continuous linear embedding `J : V →L[ℝ] X`, extracts the orthonormal eigenbasis
  `laplaceBasis J hJ hdense hinf : HilbertBasis ℕ ℝ X`, monotone positive eigenvalues
  `laplaceEigval J hJ hdense hinf : ℕ → ℝ`, and eigenfunctions
  `laplaceEigenvec J hJ hdense hinf : ℕ → V`, together with the Lax–Milgram solution map
  `laplaceSolMap J : X →L[ℝ] V` and compact self-adjoint inverse `laplaceSolOp J : X →L[ℝ] X`.
* **Fractional powers `A^{1/2}` and `A^{-1/2}`**: constructs the orthonormal Hilbert basis
  `sqrtBasisV` of `V`, the isometric isomorphism `sqrtEquiv : V ≃ₗᵢ[ℝ] X` (`A^{1/2}`), and
  the compact self-adjoint operator `invSqrtOp : X →L[ℝ] X` (`A^{-1/2}`), proving all
  intertwining identities (`invSqrtOp_sqrtEquiv`, `invSqrtOp_invSqrtOp`, `isSymmetric_invSqrtOp`).
* **Domain `𝒟(A)`, perturbed operator `L = A - Q`, and auxiliary operators `T` and `T^*`**:
  defines `domA J : Submodule ℝ V`, `applyA J : domA J → X`, `perturbedOp J Q : domA J → X`,
  its bounded inverse `perturbedInvOp`, `opT`, and `opTStar`, establishing the quadratic
  identity `inner_opT_apply` and the adjoint factorization `perturbedOp_eq_opTStar_invSqrt`.

## Main declarations

* `Papers.arxiv_1910_02200.laplaceBasis`, `Papers.arxiv_1910_02200.laplaceEigval`,
  `Papers.arxiv_1910_02200.laplaceEigenvec`, `Papers.arxiv_1910_02200.laplaceSolMap`,
  `Papers.arxiv_1910_02200.laplaceSolOp`.
* `Papers.arxiv_1910_02200.sqrtBasisV`, `Papers.arxiv_1910_02200.sqrtEquiv`,
  `Papers.arxiv_1910_02200.invSqrtOp`.
* `Papers.arxiv_1910_02200.domA`, `Papers.arxiv_1910_02200.applyA`,
  `Papers.arxiv_1910_02200.perturbedOp`, `Papers.arxiv_1910_02200.perturbedInvOp`.
* `Papers.arxiv_1910_02200.opT`, `Papers.arxiv_1910_02200.opTStar`,
  `Papers.arxiv_1910_02200.inner_opT_apply`,
  `Papers.arxiv_1910_02200.perturbedOp_eq_opTStar_invSqrt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1910.02200`, 2021-03-30 revision), Sections 1–2
(lines 126–151 and 265–305):
* Hilbert spaces `X`, `V`, embedding `J`, weak operator `𝒜`, and unbounded `A : 𝒟(A) → X`:
  `domA`, `applyA`, `laplaceSolMap`, `laplaceSolOp`.
* Spectral decomposition of `A^{-1/2}` and `A^{1/2}` and their five properties:
  `laplaceBasis`, `laplaceEigval`, `laplaceEigenvec`, `sqrtEquiv`, `invSqrtOp`.
* Perturbed operator `L = A - Q` and auxiliary operators `T = A^{1/2} - A^{-1/2} Q^*` and
  `T^* = A^{1/2} - Q A^{-1/2}`: `perturbedOp`, `opT`, `opTStar`, `inner_opT_apply`.
-/

public section

noncomputable section

open Filter Module Topology
open scoped InnerProductSpace

namespace Papers.arxiv_1910_02200

section OperatorSetup

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace V] in
private lemma isCoercive_innerSL : IsCoercive (innerSL ℝ (E := V)) :=
  ⟨1, zero_lt_one, fun u ↦ by
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]⟩

omit [CompleteSpace V] in
private lemma innerSL_symm (u v : V) : innerSL ℝ (E := V) u v = innerSL ℝ (E := V) v u :=
  real_inner_comm v u

omit [CompleteSpace V] [CompleteSpace X] in
private lemma eq_of_inner_right_dense {J : V →L[ℝ] X} (hdense : DenseRange J) {x y : X}
    (h : ∀ v : V, ⟪x, J v⟫_ℝ = ⟪y, J v⟫_ℝ) : x = y := by
  have heq : (fun z : X ↦ ⟪x, z⟫_ℝ) = (fun z : X ↦ ⟪y, z⟫_ℝ) :=
    hdense.equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext h)
  have hxy : ⟪x - y, x - y⟫_ℝ = 0 := by
    rw [inner_sub_left, congrFun heq (x - y), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hxy)

private lemma hilbertBasis_span_top {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H) :
    (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, map_zero]
  exact Submodule.inner_right_of_mem_orthogonal
    (K := Submodule.span ℝ (Set.range b)) (Submodule.subset_span ⟨i, rfl⟩) hv

private lemma hilbertBasis_ext {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {x y : H}
    (h : ∀ i : ι, ⟪b i, x⟫_ℝ = ⟪b i, y⟫_ℝ) : x = y := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply, h i]

variable (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
  (hinf : ¬ FiniteDimensional ℝ X)

/-- Complete orthonormal eigenbasis `{ψ_n}` in `X` of the positive self-adjoint operator `A`. -/
def laplaceBasis : HilbertBasis ℕ ℝ X :=
  isCoercive_innerSL.variationalBasis innerSL_symm J hJ hdense hinf

/-- Monotone positive eigenvalues `{μ_n}` of `A` corresponding to `laplaceBasis J`. -/
def laplaceEigval : ℕ → ℝ :=
  isCoercive_innerSL.variationalEigval innerSL_symm J hJ hdense hinf

/-- Eigenfunctions `{e_n}` in `V` satisfying `J e_n = ψ_n` and `⟪e_n, v⟫_V = μ_n ⟪ψ_n, J v⟫_X`. -/
def laplaceEigenvec : ℕ → V :=
  isCoercive_innerSL.variationalEigenvec innerSL_symm J hJ hdense hinf

theorem laplaceEigval_pos (n : ℕ) : 0 < laplaceEigval J hJ hdense hinf n :=
  isCoercive_innerSL.variationalEigval_pos innerSL_symm J hJ hdense hinf n

theorem laplaceEigval_monotone : Monotone (laplaceEigval J hJ hdense hinf) :=
  isCoercive_innerSL.variationalEigval_monotone innerSL_symm J hJ hdense hinf

theorem laplaceEigval_tendsto_atTop :
    Tendsto (laplaceEigval J hJ hdense hinf) atTop atTop :=
  isCoercive_innerSL.variationalEigval_tendsto_atTop innerSL_symm J hJ hdense hinf

@[simp]
theorem map_laplaceEigenvec (n : ℕ) :
    J (laplaceEigenvec J hJ hdense hinf n) = laplaceBasis J hJ hdense hinf n :=
  isCoercive_innerSL.map_variationalEigenvec innerSL_symm J hJ hdense hinf n

theorem laplaceEigenvec_apply_eq (n : ℕ) (v : V) :
    ⟪laplaceEigenvec J hJ hdense hinf n, v⟫_ℝ =
      laplaceEigval J hJ hdense hinf n * ⟪laplaceBasis J hJ hdense hinf n, J v⟫_ℝ := by
  have h := isCoercive_innerSL.variationalEigenvec_apply_eq innerSL_symm J hJ hdense hinf n v
  rwa [innerSL_apply_apply, isCoercive_innerSL.map_variationalEigenvec] at h

theorem laplaceEigenvec_ne_zero (n : ℕ) : laplaceEigenvec J hJ hdense hinf n ≠ 0 :=
  isCoercive_innerSL.variationalEigenvec_ne_zero innerSL_symm J hJ hdense hinf n

/-- Lax–Milgram solution map `S_𝒜 : X →L[ℝ] V` characterizing `u = A^{-1} f` in `V` via
`⟪S_𝒜 f, v⟫_V = ⟪f, J v⟫_X`. -/
def laplaceSolMap : X →L[ℝ] V :=
  isCoercive_innerSL.formSolutionMap J

omit [CompleteSpace X] in
theorem apply_laplaceSolMap (f : X) (v : V) :
    ⟪laplaceSolMap J f, v⟫_ℝ = ⟪f, J v⟫_ℝ := by
  have h := isCoercive_innerSL.apply_formSolutionMap J f v
  rwa [innerSL_apply_apply] at h

omit [CompleteSpace X] in
theorem eq_laplaceSolMap {f : X} {u : V} (hu : ∀ v : V, ⟪u, v⟫_ℝ = ⟪f, J v⟫_ℝ) :
    u = laplaceSolMap J f :=
  isCoercive_innerSL.eq_formSolutionMap J fun v ↦ by rw [innerSL_apply_apply]; exact hu v

/-- Compact self-adjoint inverse operator `A^{-1} = J ∘ S_𝒜 : X →L[ℝ] X`. -/
def laplaceSolOp : X →L[ℝ] X :=
  isCoercive_innerSL.formSolutionOperator J

omit [CompleteSpace X] in
theorem laplaceSolOp_apply (f : X) : laplaceSolOp J f = J (laplaceSolMap J f) :=
  isCoercive_innerSL.formSolutionOperator_apply J f

omit [CompleteSpace X] in
theorem isCompactOperator_laplaceSolOp (hJ : IsCompactOperator J) :
    IsCompactOperator (laplaceSolOp J) :=
  isCoercive_innerSL.isCompactOperator_formSolutionOperator hJ

omit [CompleteSpace X] in
theorem isSymmetric_laplaceSolOp :
    LinearMap.IsSymmetric (laplaceSolOp J : X →ₗ[ℝ] X) :=
  isCoercive_innerSL.isSymmetric_formSolutionOperator J innerSL_symm

omit [CompleteSpace X] in
theorem inner_laplaceSolOp_self (f : X) :
    ⟪f, laplaceSolOp J f⟫_ℝ = ‖laplaceSolMap J f‖ ^ 2 := by
  have h := isCoercive_innerSL.inner_formSolutionOperator_self J f
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

omit [CompleteSpace X] in
theorem inner_laplaceSolOp_self_nonneg (f : X) : 0 ≤ ⟪f, laplaceSolOp J f⟫_ℝ :=
  isCoercive_innerSL.inner_formSolutionOperator_self_nonneg J f

theorem laplaceSolOp_laplaceBasis (n : ℕ) :
    laplaceSolOp J (laplaceBasis J hJ hdense hinf n) =
      (laplaceEigval J hJ hdense hinf n)⁻¹ • laplaceBasis J hJ hdense hinf n :=
  isCoercive_innerSL.formSolutionOperator_variationalBasis innerSL_symm J hJ hdense hinf n

private lemma orthonormal_sqrtVec :
    Orthonormal ℝ (fun n ↦
      (Real.sqrt (laplaceEigval J hJ hdense hinf n))⁻¹ • laplaceEigenvec J hJ hdense hinf n) := by
  rw [orthonormal_iff_ite]
  intro m n
  have hm : 0 < laplaceEigval J hJ hdense hinf m := laplaceEigval_pos J hJ hdense hinf m
  rw [inner_smul_left, inner_smul_right, laplaceEigenvec_apply_eq, map_laplaceEigenvec,
    orthonormal_iff_ite.mp (laplaceBasis J hJ hdense hinf).orthonormal m n]
  simp only [starRingEnd_apply, star_trivial]
  split_ifs with hmn
  · subst hmn
    have hsq : Real.sqrt (laplaceEigval J hJ hdense hinf m) ≠ 0 :=
      (Real.sqrt_pos.mpr hm).ne'
    calc
      (Real.sqrt (laplaceEigval J hJ hdense hinf m))⁻¹ *
          ((Real.sqrt (laplaceEigval J hJ hdense hinf m))⁻¹ *
            (laplaceEigval J hJ hdense hinf m * 1))
        = (laplaceEigval J hJ hdense hinf m) /
            (Real.sqrt (laplaceEigval J hJ hdense hinf m) ^ 2) := by field_simp [hsq]
      _ = 1 := by rw [Real.sq_sqrt hm.le]; exact div_self hm.ne'
  · simp

private lemma span_sqrtVec_top (hJinj : Function.Injective J) :
    ⊤ ≤ (Submodule.span ℝ (Set.range fun n ↦
      (Real.sqrt (laplaceEigval J hJ hdense hinf n))⁻¹ •
        laplaceEigenvec J hJ hdense hinf n)).topologicalClosure := by
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hinner : ∀ n : ℕ, ⟪laplaceBasis J hJ hdense hinf n, J v⟫_ℝ = 0 := by
    intro n
    have hn : 0 < laplaceEigval J hJ hdense hinf n := laplaceEigval_pos J hJ hdense hinf n
    have hmem : (Real.sqrt (laplaceEigval J hJ hdense hinf n))⁻¹ •
        laplaceEigenvec J hJ hdense hinf n ∈
          Submodule.span ℝ (Set.range fun k ↦
            (Real.sqrt (laplaceEigval J hJ hdense hinf k))⁻¹ •
              laplaceEigenvec J hJ hdense hinf k) :=
      Submodule.subset_span ⟨n, rfl⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem hv
    rw [inner_smul_left, laplaceEigenvec_apply_eq] at h0
    simp only [starRingEnd_apply, star_trivial] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hn).ne')
    exact (mul_eq_zero.mp h1).resolve_left hn.ne'
  have hJv : J v = 0 := by
    apply hilbertBasis_ext (laplaceBasis J hJ hdense hinf)
    intro n
    rw [hinner n, inner_zero_right]
  exact hJinj (hJv.trans (map_zero J).symm)

/-- Orthonormal Hilbert basis `{μ_n^{-1/2} e_n}` of `V` for the inner product `⟪·, ·⟫_V`. -/
def sqrtBasisV (hJinj : Function.Injective J) : HilbertBasis ℕ ℝ V :=
  HilbertBasis.mk (orthonormal_sqrtVec J hJ hdense hinf)
    (span_sqrtVec_top J hJ hdense hinf hJinj)

@[simp]
theorem sqrtBasisV_apply (hJinj : Function.Injective J) (n : ℕ) :
    sqrtBasisV J hJ hdense hinf hJinj n =
      (Real.sqrt (laplaceEigval J hJ hdense hinf n))⁻¹ • laplaceEigenvec J hJ hdense hinf n := by
  simp [sqrtBasisV]

/-- Fractional power `A^{1/2} : V ≃ₗᵢ[ℝ] X` sending `μ_n^{-1/2} e_n ↦ ψ_n`, satisfying
`⟪A^{1/2} u, A^{1/2} v⟫_X = ⟪u, v⟫_V` and `𝒟(A^{1/2}) = V`. -/
def sqrtEquiv (hJinj : Function.Injective J) : V ≃ₗᵢ[ℝ] X :=
  (sqrtBasisV J hJ hdense hinf hJinj).repr.trans
    (laplaceBasis J hJ hdense hinf).repr.symm

theorem sqrtEquiv_sqrtBasisV (hJinj : Function.Injective J) (n : ℕ) :
    sqrtEquiv J hJ hdense hinf hJinj (sqrtBasisV J hJ hdense hinf hJinj n) =
      laplaceBasis J hJ hdense hinf n := by
  simp only [sqrtEquiv, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single]

@[simp]
theorem sqrtEquiv_symm_laplaceBasis (hJinj : Function.Injective J) (n : ℕ) :
    (sqrtEquiv J hJ hdense hinf hJinj).symm (laplaceBasis J hJ hdense hinf n) =
      sqrtBasisV J hJ hdense hinf hJinj n := by
  apply (sqrtEquiv J hJ hdense hinf hJinj).injective
  rw [LinearIsometryEquiv.apply_symm_apply, sqrtEquiv_sqrtBasisV]

theorem sqrtEquiv_laplaceEigenvec (hJinj : Function.Injective J) (n : ℕ) :
    sqrtEquiv J hJ hdense hinf hJinj (laplaceEigenvec J hJ hdense hinf n) =
      Real.sqrt (laplaceEigval J hJ hdense hinf n) • laplaceBasis J hJ hdense hinf n := by
  have hn : 0 < laplaceEigval J hJ hdense hinf n := laplaceEigval_pos J hJ hdense hinf n
  have hsq : Real.sqrt (laplaceEigval J hJ hdense hinf n) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have heq : laplaceEigenvec J hJ hdense hinf n =
      Real.sqrt (laplaceEigval J hJ hdense hinf n) • sqrtBasisV J hJ hdense hinf hJinj n := by
    rw [sqrtBasisV_apply, smul_smul, mul_inv_cancel₀ hsq, one_smul]
  rw [heq, map_smul, sqrtEquiv_sqrtBasisV]

theorem inner_sqrtEquiv (hJinj : Function.Injective J) (u v : V) :
    ⟪sqrtEquiv J hJ hdense hinf hJinj u, sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (sqrtEquiv J hJ hdense hinf hJinj).inner_map_map u v

theorem inner_sqrtEquiv_symm (hJinj : Function.Injective J) (x y : X) :
    ⟪(sqrtEquiv J hJ hdense hinf hJinj).symm x,
      (sqrtEquiv J hJ hdense hinf hJinj).symm y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (sqrtEquiv J hJ hdense hinf hJinj).symm.inner_map_map x y

/-- Compact positive self-adjoint operator `A^{-1/2} = J ∘ (A^{1/2})^{-1} : X →L[ℝ] X`. -/
def invSqrtOp (hJinj : Function.Injective J) : X →L[ℝ] X :=
  J.comp ((sqrtEquiv J hJ hdense hinf hJinj).symm : X →L[ℝ] V)

theorem invSqrtOp_apply (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (x : X) :
    invSqrtOp J hJ hdense hinf hJinj x =
      J ((sqrtEquiv J hJ hdense hinf hJinj).symm x) := by
  unfold invSqrtOp
  rfl

@[simp]
theorem invSqrtOp_laplaceBasis (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (n : ℕ) :
    invSqrtOp J hJ hdense hinf hJinj (laplaceBasis J hJ hdense hinf n) =
      (Real.sqrt (laplaceEigval J hJ hdense hinf n))⁻¹ • laplaceBasis J hJ hdense hinf n := by
  rw [invSqrtOp_apply J hJ hdense hinf, sqrtEquiv_symm_laplaceBasis, sqrtBasisV_apply,
    map_smul, map_laplaceEigenvec]

theorem isCompactOperator_invSqrtOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) :
    IsCompactOperator (invSqrtOp J hJ hdense hinf hJinj) := by
  unfold invSqrtOp
  exact IsCompactOperator.comp_clm hJ _

theorem injective_invSqrtOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) :
    Function.Injective (invSqrtOp J hJ hdense hinf hJinj) := by
  unfold invSqrtOp
  exact hJinj.comp (sqrtEquiv J hJ hdense hinf hJinj).symm.injective

@[simp]
theorem invSqrtOp_sqrtEquiv (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (u : V) :
    invSqrtOp J hJ hdense hinf hJinj (sqrtEquiv J hJ hdense hinf hJinj u) = J u := by
  rw [invSqrtOp_apply J hJ hdense hinf, LinearIsometryEquiv.symm_apply_apply]

theorem isSymmetric_invSqrtOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) :
    LinearMap.IsSymmetric (invSqrtOp J hJ hdense hinf hJinj : X →ₗ[ℝ] X) := by
  intro x y
  let b := laplaceBasis J hJ hdense hinf
  let Ainv2 := invSqrtOp J hJ hdense hinf hJinj
  have hbasis : ∀ m n : ℕ, ⟪Ainv2 (b m), b n⟫_ℝ = ⟪b m, Ainv2 (b n)⟫_ℝ := by
    intro m n
    dsimp [Ainv2, b]
    rw [invSqrtOp_laplaceBasis, invSqrtOp_laplaceBasis, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp (laplaceBasis J hJ hdense hinf).orthonormal m n]
    split_ifs with hmn
    · subst hmn; simp
    · simp
  have hleft : ∀ m : ℕ, ⟪Ainv2 (b m), y⟫_ℝ = ⟪b m, Ainv2 y⟫_ℝ := by
    intro m
    let f : X →L[ℝ] ℝ := (innerSL ℝ (Ainv2 (b m)))
    let g : X →L[ℝ] ℝ := (innerSL ℝ (b m)).comp Ainv2
    have hle : Submodule.span ℝ (Set.range b) ≤ f.eqLocus g := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact hbasis m n
    have hcl := Submodule.topologicalClosure_minimal _ hle (isClosed_eq f.continuous g.continuous)
    rw [hilbertBasis_span_top b] at hcl
    exact hcl Submodule.mem_top
  let f₂ : X →L[ℝ] ℝ := (innerSL ℝ y).comp Ainv2
  let g₂ : X →L[ℝ] ℝ := innerSL ℝ (Ainv2 y)
  have hle₂ : Submodule.span ℝ (Set.range b) ≤ f₂.eqLocus g₂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    calc
      ⟪y, Ainv2 (b m)⟫_ℝ = ⟪Ainv2 (b m), y⟫_ℝ := real_inner_comm _ _
      _ = ⟪b m, Ainv2 y⟫_ℝ := hleft m
      _ = ⟪Ainv2 y, b m⟫_ℝ := real_inner_comm _ _
  have hcl₂ := Submodule.topologicalClosure_minimal _ hle₂ (isClosed_eq f₂.continuous g₂.continuous)
  rw [hilbertBasis_span_top b] at hcl₂
  have hx : ⟪y, Ainv2 x⟫_ℝ = ⟪Ainv2 y, x⟫_ℝ := hcl₂ Submodule.mem_top
  calc
    ⟪invSqrtOp J hJ hdense hinf hJinj x, y⟫_ℝ = ⟪y, Ainv2 x⟫_ℝ := real_inner_comm _ _
    _ = ⟪Ainv2 y, x⟫_ℝ := hx
    _ = ⟪x, invSqrtOp J hJ hdense hinf hJinj y⟫_ℝ := real_inner_comm _ _

theorem inner_map_sqrtEquiv_eq (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (u v : V) :
    ⟪J u, sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ =
      ⟪sqrtEquiv J hJ hdense hinf hJinj u, J v⟫_ℝ := by
  calc
    ⟪J u, sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ
      = ⟪invSqrtOp J hJ hdense hinf hJinj (sqrtEquiv J hJ hdense hinf hJinj u),
          sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ := by rw [invSqrtOp_sqrtEquiv]
    _ = ⟪sqrtEquiv J hJ hdense hinf hJinj u,
          invSqrtOp J hJ hdense hinf hJinj (sqrtEquiv J hJ hdense hinf hJinj v)⟫_ℝ :=
        isSymmetric_invSqrtOp J hJ hdense hinf hJinj _ _
    _ = ⟪sqrtEquiv J hJ hdense hinf hJinj u, J v⟫_ℝ := by rw [invSqrtOp_sqrtEquiv]

theorem invSqrtOp_invSqrtOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (x : X) :
    invSqrtOp J hJ hdense hinf hJinj (invSqrtOp J hJ hdense hinf hJinj x) = laplaceSolOp J x := by
  rw [laplaceSolOp_apply, invSqrtOp_apply J hJ hdense hinf]
  congr 1
  apply eq_laplaceSolMap J
  intro v
  calc
    ⟪(sqrtEquiv J hJ hdense hinf hJinj).symm (invSqrtOp J hJ hdense hinf hJinj x), v⟫_ℝ
      = ⟪invSqrtOp J hJ hdense hinf hJinj x, sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ := by
          rw [← inner_sqrtEquiv J hJ hdense hinf hJinj, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪x, invSqrtOp J hJ hdense hinf hJinj (sqrtEquiv J hJ hdense hinf hJinj v)⟫_ℝ :=
          isSymmetric_invSqrtOp J hJ hdense hinf hJinj _ _
    _ = ⟪x, J v⟫_ℝ := by rw [invSqrtOp_sqrtEquiv]

end OperatorSetup

section DomainAndOperators

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Domain `𝒟(A) ⊆ V` of the unbounded positive self-adjoint operator `A`: elements `u ∈ V` for
which `v ↦ ⟪u, v⟫_V` is represented by some `f ∈ X` via `⟪u, v⟫_V = ⟪f, J v⟫_X`. -/
def domA (J : V →L[ℝ] X) : Submodule ℝ V where
  carrier := { u : V | ∃ f : X, ∀ v : V, ⟪u, v⟫_ℝ = ⟪f, J v⟫_ℝ }
  zero_mem' := ⟨0, fun v ↦ by simp⟩
  add_mem' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦
    ⟨f₁ + f₂, fun v ↦ by simp [inner_add_left, hf₁ v, hf₂ v]⟩
  smul_mem' := fun c _ ⟨f, hf⟩ ↦
    ⟨c • f, fun v ↦ by simp [inner_smul_left, hf v]⟩

theorem mem_domA_iff (J : V →L[ℝ] X) (u : V) :
    u ∈ domA J ↔ ∃ f : X, ∀ v : V, ⟪u, v⟫_ℝ = ⟪f, J v⟫_ℝ := by
  unfold domA
  rfl

/-- Unbounded operator `A : 𝒟(A) → X` characterized by `⟪u, v⟫_V = ⟪A u, J v⟫_X`. -/
def applyA (J : V →L[ℝ] X) (u : domA J) : X :=
  Classical.choose u.2

theorem applyA_spec (J : V →L[ℝ] X) (u : domA J) (v : V) :
    ⟪(u : V), v⟫_ℝ = ⟪applyA J u, J v⟫_ℝ := by
  unfold applyA
  exact Classical.choose_spec u.2 v

theorem applyA_eq_of_forall {J : V →L[ℝ] X} (hdense : DenseRange J) {u : domA J} {f : X}
    (hf : ∀ v : V, ⟪(u : V), v⟫_ℝ = ⟪f, J v⟫_ℝ) :
    applyA J u = f := by
  apply eq_of_inner_right_dense hdense
  intro v
  rw [← applyA_spec J u v, hf v]

/-- Perturbed linear operator `L = A - Q : 𝒟(A) → X`, `L u = A u - Q (J u)`. -/
def perturbedOp (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (u : domA J) : X :=
  applyA J u - Q (J (u : V))

theorem perturbedOp_apply (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (u : domA J) :
    perturbedOp J Q u = applyA J u - Q (J (u : V)) := by
  unfold perturbedOp
  rfl

end DomainAndOperators

section CompleteOperators

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
  (hinf : ¬ FiniteDimensional ℝ X)

omit [CompleteSpace X] in
theorem laplaceSolMap_mem_domA (f : X) : laplaceSolMap J f ∈ domA J :=
  ⟨f, apply_laplaceSolMap J f⟩

omit [CompleteSpace X] in
@[simp]
theorem applyA_laplaceSolMap (hdense : DenseRange J) (f : X) :
    applyA J ⟨laplaceSolMap J f, laplaceSolMap_mem_domA J f⟩ = f :=
  applyA_eq_of_forall hdense (apply_laplaceSolMap J f)

theorem sqrtEquiv_symm_map_mem_domA (hJinj : Function.Injective J) (w : V) :
    (sqrtEquiv J hJ hdense hinf hJinj).symm (J w) ∈ domA J := by
  refine ⟨sqrtEquiv J hJ hdense hinf hJinj w, fun v ↦ ?_⟩
  rw [← inner_sqrtEquiv J hJ hdense hinf hJinj, LinearIsometryEquiv.apply_symm_apply,
    inner_map_sqrtEquiv_eq J hJ hdense hinf hJinj]

@[simp]
theorem applyA_sqrtEquiv_symm_map (hJinj : Function.Injective J) (w : V) :
    applyA J ⟨(sqrtEquiv J hJ hdense hinf hJinj).symm (J w),
      sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj w⟩ =
      sqrtEquiv J hJ hdense hinf hJinj w := by
  apply applyA_eq_of_forall hdense
  intro v
  rw [← inner_sqrtEquiv J hJ hdense hinf hJinj, LinearIsometryEquiv.apply_symm_apply,
    inner_map_sqrtEquiv_eq J hJ hdense hinf hJinj]

theorem invSqrtOp_applyA_eq_sqrtEquiv (hJinj : Function.Injective J) (u : domA J) :
    invSqrtOp J hJ hdense hinf hJinj (applyA J u) =
      sqrtEquiv J hJ hdense hinf hJinj (u : V) := by
  apply eq_of_inner_right_dense hdense
  intro v
  calc
    ⟪invSqrtOp J hJ hdense hinf hJinj (applyA J u), J v⟫_ℝ
      = ⟪applyA J u, invSqrtOp J hJ hdense hinf hJinj (J v)⟫_ℝ :=
          isSymmetric_invSqrtOp J hJ hdense hinf hJinj _ _
    _ = ⟪applyA J u, J ((sqrtEquiv J hJ hdense hinf hJinj).symm (J v))⟫_ℝ := by
          rw [invSqrtOp_apply J hJ hdense hinf]
    _ = ⟪(u : V), (sqrtEquiv J hJ hdense hinf hJinj).symm (J v)⟫_ℝ :=
          (applyA_spec J u _).symm
    _ = ⟪sqrtEquiv J hJ hdense hinf hJinj (u : V), J v⟫_ℝ := by
          rw [← inner_sqrtEquiv J hJ hdense hinf hJinj, LinearIsometryEquiv.apply_symm_apply]

theorem coe_domA_eq_invSqrt_applyA (hJinj : Function.Injective J) (u : domA J) :
    (u : V) = (sqrtEquiv J hJ hdense hinf hJinj).symm
      (J ((sqrtEquiv J hJ hdense hinf hJinj).symm (applyA J u))) := by
  have h := congrArg (sqrtEquiv J hJ hdense hinf hJinj).symm
    (invSqrtOp_applyA_eq_sqrtEquiv J hJ hdense hinf hJinj u)
  rw [invSqrtOp_apply J hJ hdense hinf, LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

/-- Auxiliary operator `T = A^{1/2} - A^{-1/2} Q^*|_V : V →L[ℝ] X`. -/
def opT (hJinj : Function.Injective J) (Q : X →L[ℝ] X) : V →L[ℝ] X :=
  (sqrtEquiv J hJ hdense hinf hJinj : V →L[ℝ] X) -
    (invSqrtOp J hJ hdense hinf hJinj).comp (Q.adjoint.comp J)

theorem opT_apply (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (u : V) :
    opT J hJ hdense hinf hJinj Q u =
      sqrtEquiv J hJ hdense hinf hJinj u -
        invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J u)) := by
  unfold opT
  rfl

/-- Quadratic inner product identity `(T u, T v)_X = (u, v)_V - ((Q + Q^*) u, v)_X +
(A^{-1} Q^* u, Q^* v)_X`. -/
theorem inner_opT_apply (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (u v : V) :
    ⟪opT J hJ hdense hinf hJinj Q u, opT J hJ hdense hinf hJinj Q v⟫_ℝ =
      ⟪u, v⟫_ℝ - ⟪(Q + Q.adjoint) (J u), J v⟫_ℝ +
        ⟪laplaceSolOp J (Q.adjoint (J u)), Q.adjoint (J v)⟫_ℝ := by
  have h1 : ⟪sqrtEquiv J hJ hdense hinf hJinj u,
      sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ = ⟪u, v⟫_ℝ :=
    inner_sqrtEquiv J hJ hdense hinf hJinj u v
  have h2 : ⟪sqrtEquiv J hJ hdense hinf hJinj u,
      invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J v))⟫_ℝ = ⟪Q (J u), J v⟫_ℝ := by
    calc
      ⟪sqrtEquiv J hJ hdense hinf hJinj u,
          invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J v))⟫_ℝ
        = ⟪invSqrtOp J hJ hdense hinf hJinj (sqrtEquiv J hJ hdense hinf hJinj u),
            Q.adjoint (J v)⟫_ℝ :=
          (isSymmetric_invSqrtOp J hJ hdense hinf hJinj _ _).symm
      _ = ⟪J u, Q.adjoint (J v)⟫_ℝ := by rw [invSqrtOp_sqrtEquiv]
      _ = ⟪Q (J u), J v⟫_ℝ := ContinuousLinearMap.adjoint_inner_right Q (J u) (J v)
  have h3 : ⟪invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J u)),
      sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ = ⟪Q.adjoint (J u), J v⟫_ℝ := by
    calc
      ⟪invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J u)),
          sqrtEquiv J hJ hdense hinf hJinj v⟫_ℝ
        = ⟪Q.adjoint (J u),
            invSqrtOp J hJ hdense hinf hJinj (sqrtEquiv J hJ hdense hinf hJinj v)⟫_ℝ :=
          isSymmetric_invSqrtOp J hJ hdense hinf hJinj _ _
      _ = ⟪Q.adjoint (J u), J v⟫_ℝ := by rw [invSqrtOp_sqrtEquiv]
  have h4 : ⟪invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J u)),
      invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J v))⟫_ℝ =
      ⟪laplaceSolOp J (Q.adjoint (J u)), Q.adjoint (J v)⟫_ℝ := by
    calc
      ⟪invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J u)),
          invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J v))⟫_ℝ
        = ⟪invSqrtOp J hJ hdense hinf hJinj
            (invSqrtOp J hJ hdense hinf hJinj (Q.adjoint (J u))), Q.adjoint (J v)⟫_ℝ :=
          (isSymmetric_invSqrtOp J hJ hdense hinf hJinj _ _).symm
      _ = ⟪laplaceSolOp J (Q.adjoint (J u)), Q.adjoint (J v)⟫_ℝ := by
          rw [invSqrtOp_invSqrtOp J hJ hdense hinf hJinj]
  rw [opT_apply J hJ hdense hinf hJinj, opT_apply J hJ hdense hinf hJinj,
    inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]
  simp only [add_apply, inner_add_left]
  ring

/-- Formal adjoint operator `T^* = A^{1/2} - Q A^{-1/2}|_V : V →L[ℝ] X`. -/
def opTStar (hJinj : Function.Injective J) (Q : X →L[ℝ] X) : V →L[ℝ] X :=
  (sqrtEquiv J hJ hdense hinf hJinj : V →L[ℝ] X) -
    Q.comp ((invSqrtOp J hJ hdense hinf hJinj).comp J)

theorem opTStar_apply (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (u : V) :
    opTStar J hJ hdense hinf hJinj Q u =
      sqrtEquiv J hJ hdense hinf hJinj u -
        Q (invSqrtOp J hJ hdense hinf hJinj (J u)) := by
  unfold opTStar
  rfl

theorem opTStar_eq_perturbedOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (u : V) :
    opTStar J hJ hdense hinf hJinj Q u =
      perturbedOp J Q ⟨(sqrtEquiv J hJ hdense hinf hJinj).symm (J u),
        sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj u⟩ := by
  rw [opTStar_apply J hJ hdense hinf hJinj, perturbedOp_apply,
    applyA_sqrtEquiv_symm_map, invSqrtOp_apply J hJ hdense hinf]

theorem perturbedOp_eq_opTStar_invSqrt (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (u : domA J) :
    perturbedOp J Q u =
      opTStar J hJ hdense hinf hJinj Q
        ((sqrtEquiv J hJ hdense hinf hJinj).symm (applyA J u)) := by
  rw [opTStar_apply J hJ hdense hinf hJinj, LinearIsometryEquiv.apply_symm_apply,
    ← invSqrtOp_apply J hJ hdense hinf, invSqrtOp_applyA_eq_sqrtEquiv J hJ hdense hinf hJinj,
    perturbedOp_apply]
  congr 2
  exact (invSqrtOp_sqrtEquiv J hJ hdense hinf hJinj (u : V)).symm

theorem bijective_opTStar_iff_bijective_perturbedOp (hJ : IsCompactOperator J)
    (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X)
    (hJinj : Function.Injective J) (Q : X →L[ℝ] X) :
    Function.Bijective (opTStar J hJ hdense hinf hJinj Q) ↔
      Function.Bijective (perturbedOp J Q) := by
  let Φ : V ≃ domA J :=
    { toFun := fun w ↦ ⟨(sqrtEquiv J hJ hdense hinf hJinj).symm (J w),
        sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj w⟩
      invFun := fun u ↦ (sqrtEquiv J hJ hdense hinf hJinj).symm (applyA J u)
      left_inv := fun w ↦ by
        simp [applyA_sqrtEquiv_symm_map J hJ hdense hinf hJinj]
      right_inv := fun u ↦ by
        ext
        exact (coe_domA_eq_invSqrt_applyA J hJ hdense hinf hJinj u).symm }
  have hcomp : opTStar J hJ hdense hinf hJinj Q = perturbedOp J Q ∘ Φ := by
    ext w
    exact opTStar_eq_perturbedOp J hJ hdense hinf hJinj Q w
  rw [hcomp]
  exact ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp Φ.symm.bijective,
    fun h ↦ h.comp Φ.bijective⟩

/-- Equivalence `V ≃L[ℝ] X` induced by `T^*` when `L : 𝒟(A) → X` is bijective. -/
def opTStarEquiv (hJinj : Function.Injective J) (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) : V ≃L[ℝ] X :=
  let hTstar := (bijective_opTStar_iff_bijective_perturbedOp J hJ hdense hinf hJinj Q).mpr hbij
  ContinuousLinearEquiv.ofBijective (opTStar J hJ hdense hinf hJinj Q)
    ((LinearMap.ker_eq_bot (f := (opTStar J hJ hdense hinf hJinj Q : V →ₗ[ℝ] X))).mpr hTstar.1)
    ((LinearMap.range_eq_top (f := (opTStar J hJ hdense hinf hJinj Q : V →ₗ[ℝ] X))).mpr hTstar.2)

/-- Bounded linear inverse `L^{-1} : X →L[ℝ] V` when `L : 𝒟(A) → X` is bijective. -/
def perturbedInvOp (hJinj : Function.Injective J) (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) : X →L[ℝ] V :=
  ((sqrtEquiv J hJ hdense hinf hJinj).symm : X →L[ℝ] V).comp
    (J.comp (opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm.toContinuousLinearMap)

theorem perturbedInvOp_apply (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (hbij : Function.Bijective (perturbedOp J Q)) (f : X) :
    perturbedInvOp J hJ hdense hinf hJinj Q hbij f =
      (sqrtEquiv J hJ hdense hinf hJinj).symm
        (J ((opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm f)) := by
  unfold perturbedInvOp
  rfl

theorem perturbedInvOp_mem_domA (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (hbij : Function.Bijective (perturbedOp J Q)) (f : X) :
    perturbedInvOp J hJ hdense hinf hJinj Q hbij f ∈ domA J := by
  rw [perturbedInvOp_apply]
  exact sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj _

@[simp]
theorem perturbedOp_perturbedInvOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) (f : X) :
    perturbedOp J Q ⟨perturbedInvOp J hJ hdense hinf hJinj Q hbij f,
      perturbedInvOp_mem_domA J hJ hdense hinf hJinj Q hbij f⟩ = f := by
  have heq : (⟨perturbedInvOp J hJ hdense hinf hJinj Q hbij f,
      perturbedInvOp_mem_domA J hJ hdense hinf hJinj Q hbij f⟩ : domA J) =
      ⟨(sqrtEquiv J hJ hdense hinf hJinj).symm
        (J ((opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm f)),
        sqrtEquiv_symm_map_mem_domA J hJ hdense hinf hJinj _⟩ :=
    Subtype.ext (perturbedInvOp_apply J hJ hdense hinf hJinj Q hbij f)
  rw [heq, ← opTStar_eq_perturbedOp J hJ hdense hinf hJinj]
  exact (opTStarEquiv J hJ hdense hinf hJinj Q hbij).apply_symm_apply f

@[simp]
theorem perturbedInvOp_perturbedOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) (u : domA J) :
    perturbedInvOp J hJ hdense hinf hJinj Q hbij (perturbedOp J Q u) = (u : V) := by
  apply hJinj
  have h1 := perturbedOp_perturbedInvOp J hJ hdense hinf hJinj Q hbij (perturbedOp J Q u)
  have hinj := hbij.1 h1
  exact congrArg (fun z : domA J ↦ J (z : V)) hinj

theorem sqrtEquiv_perturbedInvOp (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) (f : X) :
    sqrtEquiv J hJ hdense hinf hJinj (perturbedInvOp J hJ hdense hinf hJinj Q hbij f) =
      J ((opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm f) := by
  rw [perturbedInvOp_apply, LinearIsometryEquiv.apply_symm_apply]

theorem norm_perturbedInvOp_eq (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J) (Q : X →L[ℝ] X)
    (hbij : Function.Bijective (perturbedOp J Q)) :
    ‖perturbedInvOp J hJ hdense hinf hJinj Q hbij‖ =
      ‖J.comp (opTStarEquiv J hJ hdense hinf hJinj Q hbij).symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro f
  rw [← (sqrtEquiv J hJ hdense hinf hJinj).norm_map,
    sqrtEquiv_perturbedInvOp J hJ hdense hinf hJinj]
  rfl

end CompleteOperators

end Papers.arxiv_1910_02200
