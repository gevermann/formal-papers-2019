module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Long Peng, Ze-Qiong Zhang, Junyuan
   Yang, Zhen Jin, "An SIS epidemic model with vaccination in a dynamical contact network of
   mobile individuals with heterogeneous spatial constraints", arXiv:1902.06393 (v1),
   https://arxiv.org/abs/1902.06393, DOI: https://doi.org/10.1016/j.cnsns.2019.02.004. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Dynamics.Semigroup.Persistence
public import Papers.arxiv_1902_06393.InvarianceAndEquilibria

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Local Stability of the Endemic Equilibrium and Disease Persistence

This module formalizes Section 4.2 (Theorem 4) and Section 5 (Theorem 5) of
`arXiv:1902.06393v1`:

1. Linearization of the reduced `2m`-dimensional ODE system at the endemic
   equilibrium `E*` and Fréchet differentiability of `reducedSystemField` at
   `eePoint`.
2. Complex eigenvalue analysis (`\label{func12b}`–`\label{func18}`) proving that every eigenvalue
   `ξ` of `eeJacobian` has `Re(ξ) < 0` whenever `R₀ > 1`, yielding local asymptotic stability of
   `E*` in `Γ` via Poincaré–Lyapunov linearization (Theorem 4, Section 4.2).
3. Positive invariance of the positive-infection stratum `Γ* = {x ∈ Γ | I(x) > 0}`, weak
   repulsion of the disease-free equilibrium `E₀`, and uniform persistence
   `liminf_{t → ∞} I(t) > ε` for `R₀ > 1` (Theorem 5, Section 5).

## Source correspondence

* Section 4.2 (`\label{func12a}`–`\label{func18}`, Theorem 4): `eeJacobian`,
  `hasFDerivAt_reducedSystemField_eePoint`, `isHurwitzStable_eeJacobian`, and
  `theorem4_ee_local_asymptotic_stability`.
* Section 5 (`\label{section5}`, Theorem 5):
  `totalInfected_ge_mul_exp_neg`, `isForwardInvariant_positiveInfectedRegion`,
  `isWeaklyRhoRepellingPoint_dfePoint`, and `theorem5_uniform_persistence`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_1902_06393

open Finset Filter Metric Set Topology
open scoped Matrix

public section

namespace ModelParams

variable {m : ℕ} (p : ModelParams m)

/-! ### 1. Linearization at the Endemic Equilibrium -/

/-- Jacobian matrix `J_{E*}` of the reduced `2m`-dimensional ODE system at the
endemic equilibrium `E*` (`\label{func12a}`, Section 4.2). -/
noncomputable def eeJacobian [NeZero m] : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
    | Sum.inl i, Sum.inl j =>
        if i = j then
          -(p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.eeInfectedStar + p.vaccRate i + p.φ)
        else 0
    | Sum.inl i, Sum.inr j =>
        (if i = j then p.lam - p.φ else 0) -
          redS p.eePoint i * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j
    | Sum.inr i, Sum.inl j =>
        if i = j then p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.eeInfectedStar else 0
    | Sum.inr i, Sum.inr j =>
        (if i = j then -p.lam else 0) +
          redS p.eePoint i * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j

theorem eeJacobian_def [NeZero m] :
    p.eeJacobian = Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
      | Sum.inl i, Sum.inl j =>
          if i = j then
            -(p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.eeInfectedStar + p.vaccRate i + p.φ)
          else 0
      | Sum.inl i, Sum.inr j =>
          (if i = j then p.lam - p.φ else 0) -
            redS p.eePoint i * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j
      | Sum.inr i, Sum.inl j =>
          if i = j then p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.eeInfectedStar else 0
      | Sum.inr i, Sum.inr j =>
          (if i = j then -p.lam else 0) +
            redS p.eePoint i * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j := by
  rfl

@[simp]
theorem eeJacobian_inl_inl [NeZero m] (i j : Fin m) :
    p.eeJacobian (Sum.inl i) (Sum.inl j) =
      if i = j then
        -(p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.eeInfectedStar + p.vaccRate i + p.φ)
      else 0 := by
  rw [eeJacobian_def]; rfl

@[simp]
theorem eeJacobian_inl_inr [NeZero m] (i j : Fin m) :
    p.eeJacobian (Sum.inl i) (Sum.inr j) =
      (if i = j then p.lam - p.φ else 0) -
        redS p.eePoint i * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j := by
  rw [eeJacobian_def]; rfl

@[simp]
theorem eeJacobian_inr_inl [NeZero m] (i j : Fin m) :
    p.eeJacobian (Sum.inr i) (Sum.inl j) =
      if i = j then p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.eeInfectedStar else 0 := by
  rw [eeJacobian_def]; rfl

@[simp]
theorem eeJacobian_inr_inr [NeZero m] (i j : Fin m) :
    p.eeJacobian (Sum.inr i) (Sum.inr j) =
      (if i = j then -p.lam else 0) +
        redS p.eePoint i * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j := by
  rw [eeJacobian_def]; rfl

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    v = ∑ idx : ι, (v idx) • EuclideanSpace.single idx (1 : ℝ) := by
  ext k
  simp [Pi.single_apply, Finset.sum_apply]

/-- Fréchet differentiability of `p.reducedSystemField` at `p.eePoint` with Jacobian operator
`Matrix.toEuclideanCLM p.eeJacobian` when `R₀ > 1`. -/
theorem hasFDerivAt_reducedSystemField_eePoint [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    HasFDerivAt p.reducedSystemField
      (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin m) (𝕜 := ℝ) p.eeJacobian) p.eePoint := by
  let projS (j : Fin m) : ReducedState m →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)
  let projI (j : Fin m) : ReducedState m →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)
  let dI : ReducedState m →L[ℝ] ℝ := ∑ k : Fin m, p.P k • projI k
  have hdI : HasFDerivAt p.totalInfected dI p.eePoint := by
    have heq : p.totalInfected = fun x : ReducedState m ↦ ∑ k : Fin m, p.P k * projI k x :=
      funext fun x ↦ totalInfected_def p x
    rw [heq]
    exact HasFDerivAt.fun_sum fun k _ ↦ (projI k).hasFDerivAt.const_smul (p.P k)
  have hmul (i : Fin m) : HasFDerivAt
      (fun x : ReducedState m ↦
        projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x)
      ((p.β * p.ρ * Real.pi * (p.r i) ^ 2) •
        (projS i p.eePoint • dI + p.totalInfected p.eePoint • projS i)) p.eePoint := by
    convert ((projS i).hasFDerivAt.mul hdI).const_mul (p.β * p.ρ * Real.pi * (p.r i) ^ 2) using 1
    ext x
    simp only [Pi.mul_apply]
    ring
  have hcoord : ∀ idx : Fin m ⊕ Fin m,
      HasFDerivAt (fun x : ReducedState m ↦ p.reducedSystemField x idx)
        (∑ k : Fin m ⊕ Fin m, p.eeJacobian idx k • EuclideanSpace.proj (𝕜 := ℝ) k)
        p.eePoint := by
    intro idx
    rcases idx with i | i
    · have h1 : HasFDerivAt
          (fun x : ReducedState m ↦ p.lam * projI i x -
            projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x -
            projS i x * p.vaccRate i + p.φ * (1 - projS i x - projI i x))
          (p.lam • projI i -
            (p.β * p.ρ * Real.pi * (p.r i) ^ 2) •
              (projS i p.eePoint • dI + p.totalInfected p.eePoint • projS i) -
            p.vaccRate i • projS i + p.φ • (0 - projS i - projI i))
          p.eePoint :=
        (((projI i).hasFDerivAt.const_mul p.lam).sub (hmul i)).sub
          ((projS i).hasFDerivAt.mul_const (p.vaccRate i)) |>.add
          (((hasFDerivAt_const _ _).sub (projS i).hasFDerivAt).sub
            (projI i).hasFDerivAt |>.const_mul p.φ)
      have heq : (fun x : ReducedState m ↦ p.reducedSystemField x (Sum.inl i)) =
          (fun x : ReducedState m ↦ p.lam * projI i x -
            projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x -
            projS i x * p.vaccRate i + p.φ * (1 - projS i x - projI i x)) :=
        funext fun x ↦ reducedSystemField_redS p x i
      rw [heq]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      have hs_ee : (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)) p.eePoint = redS p.eePoint i := rfl
      simp only [Fintype.sum_sum_type, add_apply, sub_apply, smul_apply, zero_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, dI, projS, projI,
        eeJacobian_inl_inl, eeJacobian_inl_inr, ite_mul, zero_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hs_ee, p.totalInfected_eePoint hR₀]
      rw [mul_add, ← mul_assoc, Finset.mul_sum]
      have hsum_congr : ∑ x : Fin m,
          p.β * p.ρ * Real.pi * p.r i ^ 2 * redS p.eePoint i *
            (p.P x * (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr x)) h) =
          ∑ x : Fin m,
            redS p.eePoint i * p.β * p.ρ * Real.pi * p.r i ^ 2 * p.P x *
              (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr x)) h :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum_congr]
      ring
    · have h1 : HasFDerivAt
          (fun x : ReducedState m ↦ (-p.lam) * projI i x +
            projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x)
          ((-p.lam) • projI i +
            (p.β * p.ρ * Real.pi * (p.r i) ^ 2) •
              (projS i p.eePoint • dI + p.totalInfected p.eePoint • projS i))
          p.eePoint :=
        ((projI i).hasFDerivAt.const_mul (-p.lam)).add (hmul i)
      have heq : (fun x : ReducedState m ↦ p.reducedSystemField x (Sum.inr i)) =
          (fun x : ReducedState m ↦ (-p.lam) * projI i x +
            projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x) :=
        funext fun x ↦ reducedSystemField_redI p x i
      rw [heq]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      have hs_ee : (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)) p.eePoint = redS p.eePoint i := rfl
      simp only [Fintype.sum_sum_type, add_apply, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_eq_mul, dI, projS, projI, eeJacobian_inr_inl,
        eeJacobian_inr_inr, ite_mul, zero_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hs_ee, p.totalInfected_eePoint hR₀]
      rw [mul_add, ← mul_assoc, Finset.mul_sum]
      have hsum_congr : ∑ x : Fin m,
          p.β * p.ρ * Real.pi * p.r i ^ 2 * redS p.eePoint i *
            (p.P x * (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr x)) h) =
          ∑ x : Fin m,
            redS p.eePoint i * p.β * p.ρ * Real.pi * p.r i ^ 2 * p.P x *
              (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr x)) h :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum_congr]
      ring
  have hsum : HasFDerivAt
      (fun x : ReducedState m ↦
        ∑ idx : Fin m ⊕ Fin m, (p.reducedSystemField x idx) • EuclideanSpace.single idx (1 : ℝ))
      (∑ idx : Fin m ⊕ Fin m,
        (∑ k : Fin m ⊕ Fin m, p.eeJacobian idx k • EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
          (EuclideanSpace.single idx (1 : ℝ)))
      p.eePoint :=
    HasFDerivAt.fun_sum fun idx _ ↦ (hcoord idx).smul_const (EuclideanSpace.single idx (1 : ℝ))
  have hfield : p.reducedSystemField = fun x : ReducedState m ↦
      ∑ idx : Fin m ⊕ Fin m, (p.reducedSystemField x idx) • EuclideanSpace.single idx (1 : ℝ) :=
    funext fun x ↦ euclideanSpace_eq_sum_single (p.reducedSystemField x)
  rw [hfield]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have hlin : Matrix.toEuclideanCLM (n := Fin m ⊕ Fin m) (𝕜 := ℝ) p.eeJacobian h =
      ∑ idx : Fin m ⊕ Fin m,
        (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin m) (𝕜 := ℝ) p.eeJacobian h idx) •
          EuclideanSpace.single idx (1 : ℝ) :=
    euclideanSpace_eq_sum_single
      (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin m) (𝕜 := ℝ) p.eeJacobian h)
  rw [hlin]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1

/-! ### 2. Hurwitz Stability of `eeJacobian` and Theorem 4 (Section 4.2) -/

private lemma complex_add_ofReal_ne_zero {ξ : ℂ} (hξ : 0 ≤ ξ.re) {a : ℝ} (ha : 0 < a) :
    ξ + (a : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private lemma re_div_pos_of_re_nonneg {ξ : ℂ} (hξ : 0 ≤ ξ.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    0 < ((ξ + (a : ℂ)) / (ξ + (b : ℂ))).re := by
  let z₁ : ℂ := ξ + (a : ℂ)
  let z₂ : ℂ := ξ + (b : ℂ)
  have hz₂_ne : z₂ ≠ 0 := complex_add_ofReal_ne_zero hξ hb
  have hnsq_pos : 0 < Complex.normSq z₂ := Complex.normSq_pos.mpr hz₂_ne
  have hdiv : z₁ / z₂ = (((Complex.normSq z₂)⁻¹ : ℝ) : ℂ) * (z₁ * star z₂) := by
    rw [div_eq_iff hz₂_ne]
    calc z₁ = z₁ * (1 : ℂ) := (mul_one z₁).symm
      _ = z₁ * ((((Complex.normSq z₂)⁻¹ : ℝ) : ℂ) * ((Complex.normSq z₂ : ℝ) : ℂ)) := by
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ hnsq_pos.ne', Complex.ofReal_one]
      _ = z₁ * ((((Complex.normSq z₂)⁻¹ : ℝ) : ℂ) * (z₂ * star z₂)) := by
            rw [Complex.star_def, Complex.mul_conj]
      _ = (((Complex.normSq z₂)⁻¹ : ℝ) : ℂ) * (z₁ * star z₂) * z₂ := by ring
  rw [hdiv, Complex.re_ofReal_mul]
  have hre_num : 0 < (z₁ * star z₂).re := by
    simp only [z₁, z₂, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, add_zero]
    nlinarith [sq_nonneg ξ.im]
  exact mul_pos (inv_pos.mpr hnsq_pos) hre_num

private lemma inv_re_lt_inv_of_pos_lt {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : r < w.re) :
    ((1 : ℂ) / w).re < 1 / r := by
  have hw_pos : 0 < w.re := hr.trans hw
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hnsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
  have hnsq_ge : w.re ^ 2 ≤ Complex.normSq w := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg w.im]
  have hdiv : (1 : ℂ) / w = (((Complex.normSq w)⁻¹ : ℝ) : ℂ) * star w := by
    rw [div_eq_iff hw_ne]
    calc (1 : ℂ) = (((Complex.normSq w)⁻¹ : ℝ) : ℂ) * ((Complex.normSq w : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ hnsq_pos.ne', Complex.ofReal_one]
      _ = (((Complex.normSq w)⁻¹ : ℝ) : ℂ) * (w * star w) := by
            rw [Complex.star_def, Complex.mul_conj]
      _ = (((Complex.normSq w)⁻¹ : ℝ) : ℂ) * star w * w := by ring
  rw [hdiv, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
  calc (Complex.normSq w)⁻¹ * w.re = w.re / Complex.normSq w := (div_eq_inv_mul _ _).symm
    _ ≤ w.re / w.re ^ 2 := div_le_div_of_nonneg_left hw_pos.le (sq_pos_of_pos hw_pos) hnsq_ge
    _ = 1 / w.re := by field_simp [hw_pos.ne']
    _ < 1 / r := one_div_lt_one_div_of_lt hr hw

private lemma eeJacobian_map_mulVec_inl [NeZero m] (v : Fin m ⊕ Fin m → ℂ) (j : Fin m) :
    ((p.eeJacobian.map (algebraMap ℝ ℂ)) *ᵥ v) (Sum.inl j) =
      -((p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar + p.vaccRate j + p.φ : ℝ) : ℂ) *
        v (Sum.inl j) +
      ((p.lam - p.φ : ℝ) : ℂ) * v (Sum.inr j) -
      ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin m, (p.P k : ℂ) * v (Sum.inr k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    Fintype.sum_sum_type, eeJacobian_inl_inl, eeJacobian_inl_inr]
  have h1 : ∑ k : Fin m,
      ((if j = k then
        -(p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar + p.vaccRate j + p.φ)
      else 0 : ℝ) : ℂ) * v (Sum.inl k) =
      -((p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar + p.vaccRate j + p.φ : ℝ) : ℂ) *
        v (Sum.inl j) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [Complex.ofReal_neg]
  have h2 : ∑ k : Fin m, ((if j = k then p.lam - p.φ else 0 : ℝ) : ℂ) * v (Sum.inr k) =
      ((p.lam - p.φ : ℝ) : ℂ) * v (Sum.inr j) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  have h3 : ∑ k : Fin m,
      ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.P k : ℝ) : ℂ) * v (Sum.inr k) =
      ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin m, (p.P k : ℂ) * v (Sum.inr k) := by
    simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  have hsplit : ∑ x : Fin m,
      (((if j = x then p.lam - p.φ else 0) -
        redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.P x : ℝ) : ℂ) * v (Sum.inr x) =
      (∑ k : Fin m, ((if j = k then p.lam - p.φ else 0 : ℝ) : ℂ) * v (Sum.inr k)) -
      (∑ k : Fin m,
        ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.P k : ℝ) : ℂ) *
          v (Sum.inr k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_sub, sub_mul]
  rw [h1, hsplit, h2, h3]
  ring

private lemma eeJacobian_map_mulVec_inr [NeZero m] (v : Fin m ⊕ Fin m → ℂ) (j : Fin m) :
    ((p.eeJacobian.map (algebraMap ℝ ℂ)) *ᵥ v) (Sum.inr j) =
      ((p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar : ℝ) : ℂ) * v (Sum.inl j) -
      (p.lam : ℂ) * v (Sum.inr j) +
      ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin m, (p.P k : ℂ) * v (Sum.inr k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    Fintype.sum_sum_type, eeJacobian_inr_inl, eeJacobian_inr_inr]
  have h1 : ∑ k : Fin m,
      ((if j = k then p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar else 0 : ℝ) : ℂ) *
        v (Sum.inl k) =
      ((p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar : ℝ) : ℂ) * v (Sum.inl j) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  have h2 : ∑ k : Fin m, ((if j = k then -p.lam else 0 : ℝ) : ℂ) * v (Sum.inr k) =
      -(p.lam : ℂ) * v (Sum.inr j) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [Complex.ofReal_neg]
  have h3 : ∑ k : Fin m,
      ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.P k : ℝ) : ℂ) * v (Sum.inr k) =
      ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin m, (p.P k : ℂ) * v (Sum.inr k) := by
    simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  have hsplit : ∑ x : Fin m,
      (((if j = x then -p.lam else 0) +
        redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.P x : ℝ) : ℂ) * v (Sum.inr x) =
      (∑ k : Fin m, ((if j = k then -p.lam else 0 : ℝ) : ℂ) * v (Sum.inr k)) +
      (∑ k : Fin m,
        ((redS p.eePoint j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.P k : ℝ) : ℂ) *
          v (Sum.inr k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_add, add_mul]
  rw [h1, hsplit, h2, h3]
  ring

/-- **Theorem 4 (spectral part, Section 4.2)**: when `R₀ > 1`, every complex eigenvalue `ξ` of the
endemic Jacobian `eeJacobian` satisfies `Re(ξ) < 0`. -/
theorem isHurwitzStable_eeJacobian [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    p.eeJacobian.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro ξ v hv hmv
  by_contra hξ_nonneg
  push Not at hξ_nonneg
  let c : Fin m → ℝ := fun j ↦ p.β * p.ρ * Real.pi * (p.r j) ^ 2
  let θ : Fin m → ℝ := p.vaccRate
  let Istar : ℝ := p.eeInfectedStar
  let sStar : Fin m → ℝ := redS p.eePoint
  let s₀ : Fin m → ℂ := fun j ↦ v (Sum.inl j)
  let i₀ : Fin m → ℂ := fun j ↦ v (Sum.inr j)
  let Y : ℂ := ∑ j : Fin m, (p.P j : ℂ) * i₀ j
  have hc_pos (j : Fin m) : 0 < c j := by
    have hr := p.r_pos j; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
    dsimp only [c]; positivity
  have hIstar_pos : 0 < Istar := p.eeInfectedStar_pos hR₀
  have hsStar_pos (j : Fin m) : 0 < sStar j := (p.eePoint_bounds hR₀ j).1
  have hθφ_pos (j : Fin m) : 0 < θ j + p.φ :=
    add_comm p.φ (p.vaccRate j) ▸ p.φ_add_vaccRate_pos j
  have hden1 (j : Fin m) : ξ + (c j * Istar + θ j + p.φ : ℝ) ≠ 0 :=
    complex_add_ofReal_ne_zero hξ_nonneg
      (add_pos (add_pos (mul_pos (hc_pos j) hIstar_pos) (p.vaccRate_pos j)) p.φ_pos)
  have hden2 (j : Fin m) : ξ + (θ j + p.φ : ℝ) ≠ 0 :=
    complex_add_ofReal_ne_zero hξ_nonneg (hθφ_pos j)
  have eq_s (j : Fin m) :
      (ξ + (c j * Istar + θ j + p.φ : ℝ)) * s₀ j =
        ((p.lam - p.φ : ℝ) : ℂ) * i₀ j - (sStar j * c j : ℝ) * Y := by
    have hrow := congrFun hmv (Sum.inl j)
    rw [p.eeJacobian_map_mulVec_inl] at hrow
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    dsimp only [c, θ, Istar, sStar, s₀, i₀, Y]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at hrow ⊢
    linear_combination -hrow
  have eq_i (j : Fin m) :
      (ξ + (p.lam : ℂ)) * i₀ j = (c j * Istar : ℝ) * s₀ j + (sStar j * c j : ℝ) * Y := by
    have hrow := congrFun hmv (Sum.inr j)
    rw [p.eeJacobian_map_mulVec_inr] at hrow
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    dsimp only [c, Istar, sStar, s₀, i₀, Y]
    simp only [Complex.ofReal_mul] at hrow ⊢
    linear_combination -hrow
  let w : Fin m → ℂ := fun j ↦
    ξ + (p.lam : ℂ) + ((ξ + (p.φ : ℂ)) / (ξ + (θ j + p.φ : ℝ))) * (c j * Istar : ℝ)
  have hw_re (j : Fin m) : p.lam < (w j).re := by
    have hquot : 0 < ((ξ + (p.φ : ℂ)) / (ξ + (θ j + p.φ : ℝ))).re :=
      re_div_pos_of_re_nonneg hξ_nonneg p.φ_pos (hθφ_pos j)
    have hci : 0 < c j * Istar := mul_pos (hc_pos j) hIstar_pos
    simp only [w, Complex.add_re, Complex.ofReal_re, mul_comm _ ((c j * Istar : ℝ) : ℂ),
      Complex.re_ofReal_mul]
    nlinarith
  have hw_ne (j : Fin m) : w j ≠ 0 := fun h ↦ by
    have hlt := hw_re j
    simp [h] at hlt
    linarith [p.lam_pos]
  have eq_w (j : Fin m) : w j * i₀ j = (sStar j * c j : ℝ) * Y := by
    have hw_mul : w j * (ξ + (θ j + p.φ : ℝ)) =
        (ξ + (p.lam : ℂ)) * (ξ + (θ j + p.φ : ℝ)) + (ξ + (p.φ : ℂ)) * (c j * Istar : ℝ) := by
      dsimp only [w]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ (hden2 j)]
    have hcomb :
        (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((ξ + (p.lam : ℂ)) * i₀ j) =
        (c j * Istar : ℝ) * (((p.lam - p.φ : ℝ) : ℂ) * i₀ j - (sStar j * c j : ℝ) * Y) +
          (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((sStar j * c j : ℝ) * Y) := by
      calc (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((ξ + (p.lam : ℂ)) * i₀ j)
          = (ξ + (c j * Istar + θ j + p.φ : ℝ)) *
              ((c j * Istar : ℝ) * s₀ j + (sStar j * c j : ℝ) * Y) := by rw [eq_i j]
        _ = (c j * Istar : ℝ) * ((ξ + (c j * Istar + θ j + p.φ : ℝ)) * s₀ j) +
              (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((sStar j * c j : ℝ) * Y) := by ring
        _ = (c j * Istar : ℝ) * (((p.lam - p.φ : ℝ) : ℂ) * i₀ j - (sStar j * c j : ℝ) * Y) +
              (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((sStar j * c j : ℝ) * Y) := by rw [eq_s j]
    have hAlgL :
        (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((ξ + (p.lam : ℂ)) * i₀ j) -
          (c j * Istar : ℝ) * (((p.lam - p.φ : ℝ) : ℂ) * i₀ j) =
        (w j * (ξ + (θ j + p.φ : ℝ))) * i₀ j := by
      rw [hw_mul]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    have hAlgR :
        (c j * Istar : ℝ) * (((p.lam - p.φ : ℝ) : ℂ) * i₀ j - (sStar j * c j : ℝ) * Y) +
          (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((sStar j * c j : ℝ) * Y) -
          (c j * Istar : ℝ) * (((p.lam - p.φ : ℝ) : ℂ) * i₀ j) =
        ((sStar j * c j : ℝ) * Y) * (ξ + (θ j + p.φ : ℝ)) := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    have hprod : (w j * i₀ j) * (ξ + (θ j + p.φ : ℝ)) =
        ((sStar j * c j : ℝ) * Y) * (ξ + (θ j + p.φ : ℝ)) := by
      calc (w j * i₀ j) * (ξ + (θ j + p.φ : ℝ))
          = (w j * (ξ + (θ j + p.φ : ℝ))) * i₀ j := by ring
        _ = (ξ + (c j * Istar + θ j + p.φ : ℝ)) * ((ξ + (p.lam : ℂ)) * i₀ j) -
              (c j * Istar : ℝ) * (((p.lam - p.φ : ℝ) : ℂ) * i₀ j) := hAlgL.symm
        _ = ((sStar j * c j : ℝ) * Y) * (ξ + (θ j + p.φ : ℝ)) := by
              rw [hcomb]; exact hAlgR
    exact mul_right_cancel₀ (hden2 j) hprod
  have hY_ne : Y ≠ 0 := by
    intro hY0
    have hi0 (j : Fin m) : i₀ j = 0 := by
      have h := eq_w j
      rw [hY0, mul_zero, mul_eq_zero] at h
      exact h.resolve_left (hw_ne j)
    have hs0 (j : Fin m) : s₀ j = 0 := by
      have h := eq_s j
      rw [hi0 j, hY0, mul_zero, mul_zero, sub_self, mul_eq_zero] at h
      exact h.resolve_left (hden1 j)
    apply hv
    ext idx
    rcases idx with j | j
    · exact hs0 j
    · exact hi0 j
  have hsum16 : ∑ j : Fin m, (p.P j : ℂ) * ((sStar j * c j : ℝ) / w j) = 1 := by
    have hmulY : (∑ j : Fin m, (p.P j : ℂ) * ((sStar j * c j : ℝ) / w j)) * Y = 1 * Y := by
      rw [Finset.sum_mul, one_mul]
      change ∑ j : Fin m, (p.P j : ℂ) * ((sStar j * c j : ℝ) / w j) * Y = Y
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, div_mul_eq_mul_div, ← eq_w j, mul_div_cancel_left₀ _ (hw_ne j)]
    exact mul_right_cancel₀ hY_ne hmulY
  have hsum17 : ∑ j : Fin m, p.P j * sStar j * c j = p.lam := by
    have hterm (j : Fin m) :
        p.P j * sStar j * c j * Istar = p.P j * (p.lam * redI p.eePoint j) := by
      dsimp only [sStar, c, Istar]
      rw [p.redS_eePoint j, p.redI_eePoint j]
      ring
    have hmulI : (∑ j : Fin m, p.P j * sStar j * c j) * Istar = p.lam * Istar := by
      calc (∑ j : Fin m, p.P j * sStar j * c j) * Istar
          = ∑ j : Fin m, p.P j * sStar j * c j * Istar := Finset.sum_mul _ _ _
        _ = ∑ j : Fin m, p.P j * (p.lam * redI p.eePoint j) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = p.lam * ∑ j : Fin m, p.P j * redI p.eePoint j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = p.lam * p.totalInfected p.eePoint := by rw [totalInfected_def]
        _ = p.lam * Istar := by rw [p.totalInfected_eePoint hR₀]
    exact mul_right_cancel₀ hIstar_pos.ne' hmulI
  have hre16 : ∑ j : Fin m, ((p.P j : ℂ) * ((sStar j * c j : ℝ) / w j)).re = 1 := by
    have h := congrArg Complex.re hsum16
    have hsum_re : (∑ j : Fin m, (p.P j : ℂ) * ((sStar j * c j : ℝ) / w j)).re =
        ∑ j : Fin m, ((p.P j : ℂ) * ((sStar j * c j : ℝ) / w j)).re := by
      simp
    rw [hsum_re, Complex.one_re] at h
    exact h
  have hlt : ∑ j : Fin m, (p.P j * sStar j * c j) * ((1 : ℂ) / w j).re <
      ∑ j : Fin m, (p.P j * sStar j * c j) * (1 / p.lam) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
    have hcoeff : 0 < p.P j * sStar j * c j :=
      mul_pos (mul_pos (p.P_pos j) (hsStar_pos j)) (hc_pos j)
    exact mul_lt_mul_of_pos_left (inv_re_lt_inv_of_pos_lt p.lam_pos (hw_re j)) hcoeff
  have hre_eq : ∑ j : Fin m, ((p.P j : ℂ) * ((sStar j * c j : ℝ) / w j)).re =
      ∑ j : Fin m, (p.P j * sStar j * c j) * ((1 : ℂ) / w j).re := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_one_div, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [← Finset.sum_mul, hsum17, mul_one_div_cancel p.lam_pos.ne'] at hlt
  linarith

/-- **Theorem 4 (Section 4.2)**: when `R₀ > 1`, the endemic equilibrium `E*` (`eePoint`) is locally
asymptotically stable for the reduced `2m`-dimensional system. -/
theorem theorem4_ee_local_asymptotic_stability [NeZero m] (hR₀ : 1 < p.basicReprodNum)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ReducedState m, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (p.reducedSystemField (y t)) (Set.Ici 0) t) →
        ‖y 0 - p.eePoint‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - p.eePoint‖ < r ∧
          ‖y t - p.eePoint‖ ≤ K * Real.exp (-α * t) * ‖y 0 - p.eePoint‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (p.isReducedEquilibrium_iff.mp (p.isReducedEquilibrium_eePoint hR₀))
    (p.hasFDerivAt_reducedSystemField_eePoint hR₀)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff p.eeJacobian).mpr
      (p.isHurwitzStable_eeJacobian hR₀))

/-! ### 3. Positive Invariance of `Γ*`, Weak Repulsion of `E₀`, and Theorem 5 (Section 5) -/

private noncomputable def totalInfectedDeriv (x : ReducedState m) : ℝ :=
  ∑ j : Fin m, p.P j * redI (p.reducedSystemField x) j

private lemma totalInfectedDeriv_eq (x : ReducedState m) :
    p.totalInfectedDeriv x =
      (p.β * p.ρ * Real.pi * (∑ j : Fin m, p.P j * redS x j * (p.r j) ^ 2) - p.lam) *
        p.totalInfected x := by
  rw [totalInfectedDeriv]
  conv_rhs => rw [totalInfected_def, sub_mul, Finset.mul_sum, Finset.mul_sum]
  simp only [reducedSystemField_redI, totalInfected_def, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_totalInfected_comp {y : ℝ → ReducedState m} {t : ℝ}
    (hy : HasDerivAt y (p.reducedSystemField (y t)) t) :
    HasDerivAt (fun τ ↦ p.totalInfected (y τ)) (p.totalInfectedDeriv (y t)) t := by
  have heq : (fun τ ↦ p.totalInfected (y τ)) = fun τ ↦ ∑ j : Fin m, p.P j * redI (y τ) j :=
    funext fun τ ↦ totalInfected_def p (y τ)
  rw [heq]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).hasFDerivAt.comp_hasDerivAt t hy).const_mul
    (p.P j)

private lemma totalInfected_nonneg_of_mem_feasibleRegion {x : ReducedState m}
    (hx : x ∈ feasibleRegion m) : 0 ≤ p.totalInfected x := by
  rw [totalInfected_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (p.P_pos j).le (mem_feasibleRegion_iff.mp hx j).2.2.1

private lemma totalInfected_le_one_of_mem_feasibleRegion {x : ReducedState m}
    (hx : x ∈ feasibleRegion m) : p.totalInfected x ≤ 1 := by
  rw [totalInfected_def]
  calc ∑ j : Fin m, p.P j * redI x j
      ≤ ∑ j : Fin m, p.P j * 1 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (mem_feasibleRegion_iff.mp hx j).2.2.2.1 (p.P_pos j).le
    _ = 1 := by simp [p.P_sum]

private lemma neg_lam_mul_le_totalInfectedDeriv {x : ReducedState m}
    (hx : x ∈ feasibleRegion m) :
    -p.lam * p.totalInfected x ≤ p.totalInfectedDeriv x := by
  rw [p.totalInfectedDeriv_eq]
  have hsum_nonneg : 0 ≤ p.β * p.ρ * Real.pi * ∑ j : Fin m, p.P j * redS x j * (p.r j) ^ 2 := by
    have hβ := p.β_pos.le; have hρ := p.ρ_pos.le; have hpi := Real.pi_pos.le
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (p.P_pos j).le (mem_feasibleRegion_iff.mp hx j).1) (sq_nonneg _)
  nlinarith [p.totalInfected_nonneg_of_mem_feasibleRegion hx]

/-- Exponential lower bound `I(0) e^{-λ t} ≤ I(t)` along solutions in `Γ*` (Section 5). -/
theorem totalInfected_ge_mul_exp_neg {y : ℝ → ReducedState m}
    (hy₀ : y 0 ∈ p.positiveInfectedRegion) (hy_sol : p.IsReducedSolution y)
    {t : ℝ} (ht : 0 ≤ t) :
    p.totalInfected (y 0) * Real.exp (-p.lam * t) ≤ p.totalInfected (y t) := by
  have hy_feas := p.isForwardInvariant_feasibleRegion hy₀.1 hy_sol
  have hbound := Dynamics.Semigroup.mul_exp_neg_le_of_hasDerivWithinAt_ge
    (x := fun τ ↦ p.totalInfected (y τ)) (x' := fun τ ↦ p.totalInfectedDeriv (y τ))
    (t₀ := 0) (a := p.lam)
    (fun s hs ↦ (p.hasDerivAt_totalInfected_comp (hy_sol s hs)).hasDerivWithinAt)
    (fun s hs ↦ p.neg_lam_mul_le_totalInfectedDeriv (hy_feas s hs)) ht
  simpa only [sub_zero] using hbound

/-- **Positive invariance of `Γ*` (`\label{section5}`, Section 5)**: every solution starting in
`Γ* = {x ∈ Γ | I(x) > 0}` remains in `Γ*` for all `t ≥ 0`. -/
theorem isForwardInvariant_positiveInfectedRegion {y : ℝ → ReducedState m}
    (hy₀ : y 0 ∈ p.positiveInfectedRegion) (hy_sol : p.IsReducedSolution y) :
    ∀ t ∈ Set.Ici (0 : ℝ), y t ∈ p.positiveInfectedRegion := by
  intro t ht
  refine ⟨p.isForwardInvariant_feasibleRegion hy₀.1 hy_sol t ht, ?_⟩
  exact (mul_pos hy₀.2 (Real.exp_pos _)).trans_le (p.totalInfected_ge_mul_exp_neg hy₀ hy_sol ht)

private lemma exists_persistence_margin [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      C = p.β * p.ρ * Real.pi *
        (∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) - η)) - p.lam := by
  have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
  let S_r2 : ℝ := ∑ j : Fin m, p.P j * (p.r j) ^ 2
  have hSr2_pos : 0 < S_r2 :=
    Finset.sum_pos (fun j _ ↦ mul_pos (p.P_pos j) (sq_pos_of_pos (p.r_pos j))) Finset.univ_nonempty
  have hβρpi_pos : 0 < p.β * p.ρ * Real.pi := by positivity
  have hR₀_gt : p.lam < p.β * p.ρ * Real.pi *
      ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j)) := by
    have h1 : p.lam < p.lam * p.basicReprodNum := by nlinarith [p.lam_pos]
    rw [basicReprodNum_def, ← mul_assoc, mul_div_cancel₀ _ p.lam_pos.ne'] at h1
    have heq : p.β * p.φ * p.ρ * Real.pi *
        ∑ j : Fin m, p.P j * ((p.r j) ^ 2 / (p.φ + p.vaccRate j)) =
        p.β * p.ρ * Real.pi *
          ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  let Δ : ℝ := p.β * p.ρ * Real.pi *
    (∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j))) - p.lam
  have hΔ_pos : 0 < Δ := sub_pos.mpr hR₀_gt
  let η : ℝ := Δ / (2 * p.β * p.ρ * Real.pi * S_r2)
  have hη_pos : 0 < η := div_pos hΔ_pos (by positivity)
  let C : ℝ := p.β * p.ρ * Real.pi *
    (∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) - η)) - p.lam
  have hC_eq : C = Δ / 2 := by
    have hsum : ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) - η) =
        (∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j))) - S_r2 * η := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S_r2]
    have hcancel : p.β * p.ρ * Real.pi * (S_r2 * η) = Δ / 2 := by
      calc p.β * p.ρ * Real.pi * (S_r2 * η)
          = ((2 * p.β * p.ρ * Real.pi * S_r2) * η) / 2 := by ring
        _ = Δ / 2 := by
              dsimp only [η]
              rw [mul_div_cancel₀ _ (by positivity)]
    dsimp only [C]
    rw [hsum, mul_sub, hcancel]
    dsimp only [Δ]
    ring
  exact ⟨η, hη_pos, C, by linarith, rfl⟩

/-- **Weak repulsion of `E₀` (`\label{func13}`, Section 5)**: when `R₀ > 1`, no solution starting
in `Γ*` converges to the disease-free equilibrium `E₀` as `t → ∞`. -/
theorem isWeaklyRhoRepellingPoint_dfePoint [NeZero m] (hR₀ : 1 < p.basicReprodNum)
    {y : ℝ → ReducedState m} (hy₀ : y 0 ∈ p.positiveInfectedRegion)
    (hy_sol : p.IsReducedSolution y) :
    ¬ Filter.Tendsto y Filter.atTop (nhds p.dfePoint) := by
  intro htend
  obtain ⟨η, hη_pos, C, hC_pos, hC_def⟩ := p.exists_persistence_margin hR₀
  have hβρpi_pos : 0 < p.β * p.ρ * Real.pi := mul_pos (mul_pos p.β_pos p.ρ_pos) Real.pi_pos
  have hev_all : ∀ᶠ t in Filter.atTop,
      ∀ j : Fin m, p.φ / (p.φ + p.vaccRate j) - η ≤ redS (y t) j := by
    rw [Filter.eventually_all]
    intro j
    have hsj : Filter.Tendsto (fun t ↦ redS (y t) j) Filter.atTop
        (nhds (p.φ / (p.φ + p.vaccRate j))) := by
      rw [← p.redS_dfePoint j]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.tendsto p.dfePoint).comp htend
    filter_upwards [(Metric.tendsto_nhds.mp hsj) η hη_pos] with t ht
    rw [Real.dist_eq, abs_lt] at ht
    linarith [ht.1]
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hev_all
  let T₀ : ℝ := max 0 T₁
  have hT₀_nonneg : 0 ≤ T₀ := le_max_left _ _
  have hy_feas := p.isForwardInvariant_feasibleRegion hy₀.1 hy_sol
  have hy_pos := p.isForwardInvariant_positiveInfectedRegion hy₀ hy_sol
  have hderiv_ge : ∀ s ∈ Set.Ici T₀,
      -(-C) * p.totalInfected (y s) ≤ p.totalInfectedDeriv (y s) := by
    intro s hs
    have hs0 : 0 ≤ s := hT₀_nonneg.trans hs
    have hIs : 0 ≤ p.totalInfected (y s) := (hy_pos s hs0).2.le
    rw [p.totalInfectedDeriv_eq, neg_neg, hC_def]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) hIs
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hβρpi_pos.le
    have hcoeff : 0 ≤ p.P j * (p.r j) ^ 2 := mul_nonneg (p.P_pos j).le (sq_nonneg _)
    calc p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) - η)
        ≤ p.P j * (p.r j) ^ 2 * redS (y s) j :=
          mul_le_mul_of_nonneg_left (hT₁ s ((le_max_right 0 T₁).trans hs) j) hcoeff
      _ = p.P j * redS (y s) j * (p.r j) ^ 2 := by ring
  have hexp_ge : ∀ t ≥ T₀,
      p.totalInfected (y T₀) * Real.exp (C * (t - T₀)) ≤ p.totalInfected (y t) := by
    intro t ht
    have h := Dynamics.Semigroup.mul_exp_neg_le_of_hasDerivWithinAt_ge
      (x := fun τ ↦ p.totalInfected (y τ)) (x' := fun τ ↦ p.totalInfectedDeriv (y τ))
      (t₀ := T₀) (a := -C)
      (fun s hs ↦
        (p.hasDerivAt_totalInfected_comp (hy_sol s (hT₀_nonneg.trans hs))).hasDerivWithinAt)
      hderiv_ge ht
    simpa only [neg_neg] using h
  have hIT₀_pos : 0 < p.totalInfected (y T₀) := (hy_pos T₀ hT₀_nonneg).2
  let t : ℝ := T₀ + (Real.log (2 / p.totalInfected (y T₀)) + 1) / C
  have ht_ge : T₀ ≤ t := by
    have hlog : 0 ≤ Real.log (2 / p.totalInfected (y T₀)) + 1 := by
      have hgt1 : 1 ≤ 2 / p.totalInfected (y T₀) := by
        rw [le_div_iff₀ hIT₀_pos]
        linarith [p.totalInfected_le_one_of_mem_feasibleRegion (hy_feas T₀ hT₀_nonneg)]
      linarith [Real.log_nonneg hgt1]
    have : 0 ≤ (Real.log (2 / p.totalInfected (y T₀)) + 1) / C := div_nonneg hlog hC_pos.le
    dsimp only [t]; linarith
  have h1 := hexp_ge t ht_ge
  have hle1 := p.totalInfected_le_one_of_mem_feasibleRegion (hy_feas t (hT₀_nonneg.trans ht_ge))
  have hexp_gt : 2 / p.totalInfected (y T₀) < Real.exp (C * (t - T₀)) := by
    have harg : Real.log (2 / p.totalInfected (y T₀)) < C * (t - T₀) := by
      have : t - T₀ = (Real.log (2 / p.totalInfected (y T₀)) + 1) / C := by dsimp only [t]; ring
      rw [this, mul_div_cancel₀ _ hC_pos.ne']
      linarith
    calc 2 / p.totalInfected (y T₀)
        = Real.exp (Real.log (2 / p.totalInfected (y T₀))) :=
            (Real.exp_log (div_pos two_pos hIT₀_pos)).symm
      _ < Real.exp (C * (t - T₀)) := Real.exp_lt_exp.mpr harg
  have hgt2 : 2 < p.totalInfected (y T₀) * Real.exp (C * (t - T₀)) := by
    have hmul := mul_lt_mul_of_pos_left hexp_gt hIT₀_pos
    rwa [mul_div_cancel₀ _ hIT₀_pos.ne'] at hmul
  linarith

private lemma hasDerivWithinAt_exp_mul_sub_Icc (a t₀ s : ℝ) (u : Set ℝ) :
    HasDerivWithinAt (fun τ ↦ Real.exp (a * (τ - t₀)))
      (a * Real.exp (a * (s - t₀))) u s := by
  have h1 : HasDerivAt (fun τ ↦ a * (τ - t₀)) a s := by
    simpa using ((hasDerivAt_id s).sub_const t₀).const_mul a
  exact ((Real.hasDerivAt_exp (a * (s - t₀))).comp s h1 |>.congr_deriv
    (mul_comm _ _)).hasDerivWithinAt

private lemma mul_exp_neg_le_of_hasDerivWithinAt_ge_on_Icc {x x' : ℝ → ℝ} {t₀ t₁ a : ℝ}
    (ht₀t₁ : t₀ ≤ t₁)
    (hx : ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt x (x' s) (Set.Icc t₀ t₁) s)
    (hge : ∀ s ∈ Set.Icc t₀ t₁, -a * x s ≤ x' s) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    x t₀ * Real.exp (-a * (t - t₀)) ≤ x t := by
  have hcont : ContinuousOn (fun u ↦ Real.exp (a * (u - t₀)) * (-x u)) (Set.Icc t₀ t₁) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      (fun s hs ↦ ((hx s hs).continuousWithinAt).neg)
  have hanti : AntitoneOn (fun u ↦ Real.exp (a * (u - t₀)) * (-x u)) (Set.Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hcont
      (f' := fun s ↦ Real.exp (a * (s - t₀)) * (-x' s - a * x s))
      ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ ((hasDerivWithinAt_exp_mul_sub_Icc a t₀ s (Set.Ioo t₀ t₁)).fun_mul
        ((hx s (Set.Ioo_subset_Icc_self hs)).mono Set.Ioo_subset_Icc_self).fun_neg).congr_deriv
          (by ring)
    · rw [interior_Icc]
      exact fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hge s (Set.Ioo_subset_Icc_self hs)])
  have hle_u := hanti ⟨le_rfl, ht₀t₁⟩ ht ht.1
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle_u
  have h1 : Real.exp (-a * (t - t₀)) * (Real.exp (a * (t - t₀)) * (-x t)) ≤
      Real.exp (-a * (t - t₀)) * (-x t₀) :=
    mul_le_mul_of_nonneg_left hle_u (Real.exp_pos _).le
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
    show -(a * (t - t₀)) = -a * (t - t₀) by ring] at h1
  linarith

/-- **Theorem 5 (Section 5)**: when `R₀ > 1`, the disease is uniformly persistent in `Γ*`, i.e.,
there exists `ε > 0` such that `liminf_{t → ∞} I(t) > ε` for every solution starting in `Γ*`. -/
theorem theorem5_uniform_persistence [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    ∃ ε > (0 : ℝ), ∀ y : ℝ → ReducedState m,
      y 0 ∈ p.positiveInfectedRegion → p.IsReducedSolution y →
      ε < Filter.liminf (fun t ↦ p.totalInfected (y t)) Filter.atTop := by
  let c : Fin m → ℝ := fun j ↦ p.β * p.ρ * Real.pi * (p.r j) ^ 2
  let θ : Fin m → ℝ := p.vaccRate
  have hc_pos (j : Fin m) : 0 < c j := by
    have hr := p.r_pos j; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
    dsimp only [c]; positivity
  have hβρpi_pos : 0 < p.β * p.ρ * Real.pi := mul_pos (mul_pos p.β_pos p.ρ_pos) Real.pi_pos
  obtain ⟨η, hη_pos, C, hC_pos, hC_def⟩ := p.exists_persistence_margin hR₀
  let B_ε : ℝ := ∑ j : Fin m,
    ((p.φ * c j) / (p.φ + θ j) ^ 2 + (p.φ / p.P j) / (p.φ + θ j) + 1 / p.P j)
  have hBε_pos : 0 < B_ε := by
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    have h1 : 0 < (p.φ * c j) / (p.φ + θ j) ^ 2 :=
      div_pos (mul_pos p.φ_pos (hc_pos j)) (sq_pos_of_pos (p.φ_add_vaccRate_pos j))
    have h2 : 0 < (p.φ / p.P j) / (p.φ + θ j) :=
      div_pos (div_pos p.φ_pos (p.P_pos j)) (p.φ_add_vaccRate_pos j)
    have h3 : 0 < 1 / p.P j := one_div_pos.mpr (p.P_pos j)
    linarith
  let ε₀ : ℝ := min (1 / 2) ((min (1 / 2) (η / 2)) / B_ε)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (by norm_num) (div_pos (lt_min (by norm_num) (half_pos hη_pos)) hBε_pos)
  have hterm_le (j : Fin m) :
      ((p.φ * c j) / (p.φ + θ j) ^ 2 + (p.φ / p.P j) / (p.φ + θ j) + 1 / p.P j) * ε₀ ≤
        min (1 / 2) (η / 2) := by
    have h1 : (p.φ * c j) / (p.φ + θ j) ^ 2 + (p.φ / p.P j) / (p.φ + θ j) + 1 / p.P j ≤ B_ε :=
      Finset.single_le_sum (f := fun k : Fin m ↦
        (p.φ * c k) / (p.φ + θ k) ^ 2 + (p.φ / p.P k) / (p.φ + θ k) + 1 / p.P k)
        (fun k _ ↦ by
          have hk1 : 0 ≤ (p.φ * c k) / (p.φ + θ k) ^ 2 :=
            div_nonneg (mul_nonneg p.φ_pos.le (hc_pos k).le) (sq_nonneg _)
          have hk2 : 0 ≤ (p.φ / p.P k) / (p.φ + θ k) :=
            div_nonneg (div_nonneg p.φ_pos.le (p.P_pos k).le) (p.φ_add_vaccRate_pos k).le
          have hk3 : 0 ≤ 1 / p.P k := one_div_nonneg.mpr (p.P_pos k).le
          linarith) (Finset.mem_univ j)
    calc ((p.φ * c j) / (p.φ + θ j) ^ 2 + (p.φ / p.P j) / (p.φ + θ j) + 1 / p.P j) * ε₀
        ≤ B_ε * ((min (1 / 2) (η / 2)) / B_ε) :=
          mul_le_mul h1 (min_le_right _ _) hε₀_pos.le hBε_pos.le
      _ = min (1 / 2) (η / 2) := mul_div_cancel₀ _ hBε_pos.ne'
  let d : Fin m → ℝ := fun j ↦ p.φ + θ j + c j * ε₀
  have hd_gt_φ (j : Fin m) : p.φ < d j := by
    have : 0 < θ j := p.vaccRate_pos j
    have : 0 < c j * ε₀ := mul_pos (hc_pos j) hε₀_pos
    dsimp only [d]; linarith
  have hd_pos (j : Fin m) : 0 < d j := p.φ_pos.trans (hd_gt_φ j)
  let s_target : Fin m → ℝ := fun j ↦ (p.φ - (p.φ / p.P j) * ε₀) / d j
  have hstarget_pos (j : Fin m) : 0 < s_target j := by
    have hP_le : (1 / p.P j) * ε₀ ≤ 1 / 2 := by
      have h1 : 0 < (p.φ * c j) / (p.φ + θ j) ^ 2 :=
        div_pos (mul_pos p.φ_pos (hc_pos j)) (sq_pos_of_pos (p.φ_add_vaccRate_pos j))
      have h2 : 0 < (p.φ / p.P j) / (p.φ + θ j) :=
        div_pos (div_pos p.φ_pos (p.P_pos j)) (p.φ_add_vaccRate_pos j)
      have h3 := (hterm_le j).trans (min_le_left _ _)
      nlinarith
    have hnum : 0 < p.φ - (p.φ / p.P j) * ε₀ := by
      have : (p.φ / p.P j) * ε₀ = p.φ * ((1 / p.P j) * ε₀) := by ring
      nlinarith [p.φ_pos]
    exact div_pos hnum (hd_pos j)
  have hstarget_lt_one (j : Fin m) : s_target j < 1 := by
    rw [div_lt_one (hd_pos j)]
    have : 0 ≤ (p.φ / p.P j) * ε₀ := mul_nonneg (div_nonneg p.φ_pos.le (p.P_pos j).le) hε₀_pos.le
    linarith [hd_gt_φ j]
  have hstarget_ge (j : Fin m) : p.φ / (p.φ + θ j) - η / 2 ≤ s_target j := by
    have hφθ : 0 < p.φ + θ j := p.φ_add_vaccRate_pos j
    have hφθ_sq : 0 < (p.φ + θ j) ^ 2 := sq_pos_of_pos hφθ
    have hdiff_eq : p.φ / (p.φ + θ j) - s_target j =
        (p.φ * c j * ε₀) / ((p.φ + θ j) * d j) + ((p.φ / p.P j) * ε₀) / d j := by
      have h1 : p.φ / (p.φ + θ j) - p.φ / d j = (p.φ * c j * ε₀) / ((p.φ + θ j) * d j) := by
        have hd_ne : p.φ + θ j + c j * ε₀ ≠ 0 := by
          have := hd_pos j; dsimp only [d] at this; exact this.ne'
        dsimp only [d]
        field_simp [hφθ.ne', hd_ne]
        ring
      have h2 : p.φ / d j - s_target j = ((p.φ / p.P j) * ε₀) / d j := by
        dsimp only [s_target]
        rw [sub_div]
        ring
      linarith
    have h1 : (p.φ * c j * ε₀) / ((p.φ + θ j) * d j) ≤ ((p.φ * c j) / (p.φ + θ j) ^ 2) * ε₀ := by
      have hprod : (p.φ + θ j) ^ 2 ≤ (p.φ + θ j) * d j := by
        have : p.φ + θ j ≤ d j := by
          have : 0 ≤ c j * ε₀ := mul_nonneg (hc_pos j).le hε₀_pos.le
          dsimp only [d]; linarith
        nlinarith
      have hnum_nonneg : 0 ≤ p.φ * c j * ε₀ :=
        mul_nonneg (mul_nonneg p.φ_pos.le (hc_pos j).le) hε₀_pos.le
      calc (p.φ * c j * ε₀) / ((p.φ + θ j) * d j)
          ≤ (p.φ * c j * ε₀) / (p.φ + θ j) ^ 2 :=
            div_le_div_of_nonneg_left hnum_nonneg hφθ_sq hprod
        _ = ((p.φ * c j) / (p.φ + θ j) ^ 2) * ε₀ := by ring
    have h2 : ((p.φ / p.P j) * ε₀) / d j ≤ ((p.φ / p.P j) / (p.φ + θ j)) * ε₀ := by
      have hle_d : p.φ + θ j ≤ d j := by
        have : 0 ≤ c j * ε₀ := mul_nonneg (hc_pos j).le hε₀_pos.le
        dsimp only [d]; linarith
      have hnum_nonneg : 0 ≤ (p.φ / p.P j) * ε₀ :=
        mul_nonneg (div_nonneg p.φ_pos.le (p.P_pos j).le) hε₀_pos.le
      calc ((p.φ / p.P j) * ε₀) / d j
          ≤ ((p.φ / p.P j) * ε₀) / (p.φ + θ j) :=
            div_le_div_of_nonneg_left hnum_nonneg hφθ hle_d
        _ = ((p.φ / p.P j) / (p.φ + θ j)) * ε₀ := by ring
    have h3 : 0 ≤ (1 / p.P j) * ε₀ := mul_nonneg (one_div_nonneg.mpr (p.P_pos j).le) hε₀_pos.le
    have hsum_le : ((p.φ * c j) / (p.φ + θ j) ^ 2 + (p.φ / p.P j) / (p.φ + θ j)) * ε₀ ≤ η / 2 := by
      linarith [(hterm_le j).trans (min_le_right _ _)]
    linarith
  let T_rec : ℝ := max 1 ((Real.log (2 / η) + 1) / p.φ)
  have hTrec_pos : 0 < T_rec := zero_lt_one.trans_le (le_max_left _ _)
  have hexp_Trec (j : Fin m) :
      p.φ / (p.φ + θ j) - η ≤ s_target j * (1 - Real.exp (-d j * T_rec)) := by
    have hexp_le : Real.exp (-d j * T_rec) ≤ η / 2 := by
      have harg : Real.log (2 / η) ≤ d j * T_rec := by
        have h1 : (Real.log (2 / η) + 1) / p.φ ≤ T_rec := le_max_right _ _
        have h2 : Real.log (2 / η) + 1 ≤ p.φ * T_rec := by
          linarith [(div_le_iff₀ p.φ_pos).mp h1, mul_comm T_rec p.φ]
        have h3 : p.φ * T_rec ≤ d j * T_rec :=
          mul_le_mul_of_nonneg_right (hd_gt_φ j).le hTrec_pos.le
        linarith
      calc Real.exp (-d j * T_rec)
          ≤ Real.exp (-Real.log (2 / η)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (2 / η)))⁻¹ := Real.exp_neg _
        _ = (2 / η)⁻¹ := by rw [Real.exp_log (div_pos two_pos hη_pos)]
        _ = η / 2 := by field_simp [hη_pos.ne']
    have hmul_le : s_target j * Real.exp (-d j * T_rec) ≤ 1 * (η / 2) :=
      mul_le_mul (hstarget_lt_one j).le hexp_le (Real.exp_pos _).le zero_le_one
    linarith [hstarget_ge j]
  let T_tot : ℝ := T_rec + (p.lam * T_rec) / C + 1
  have hTtot_gt : T_rec < T_tot := by
    have : 0 < (p.lam * T_rec) / C := div_pos (mul_pos p.lam_pos hTrec_pos) hC_pos
    dsimp only [T_tot]; linarith
  have hTtot_pos : 0 < T_tot := hTrec_pos.trans hTtot_gt
  refine ⟨(ε₀ * Real.exp (-p.lam * T_tot)) / 2, by positivity, fun y hy₀ hy_sol ↦ ?_⟩
  have hy_feas := p.isForwardInvariant_feasibleRegion hy₀.1 hy_sol
  have hy_pos := p.isForwardInvariant_positiveInfectedRegion hy₀ hy_sol
  have hrec_step : ∀ s ≥ (0 : ℝ),
      (∀ u ∈ Set.Icc s (s + T_rec), p.totalInfected (y u) ≤ ε₀) →
      ∀ j : Fin m, p.φ / (p.φ + θ j) - η ≤ redS (y (s + T_rec)) j := by
    intro s hs hI_le j
    have hderiv_s : ∀ u ∈ Set.Icc s (s + T_rec),
        -d j * (redS (y u) j - s_target j) ≤ redS (p.reducedSystemField (y u)) j := by
      intro u hu
      have hu0 : 0 ≤ u := hs.trans hu.1
      have hfeas_u := mem_feasibleRegion_iff.mp (hy_feas u hu0) j
      have hIu_le : p.totalInfected (y u) ≤ ε₀ := hI_le u hu
      have hi_le : redI (y u) j ≤ ε₀ / p.P j := by
        rw [le_div_iff₀ (p.P_pos j)]
        have hsingle : p.P j * redI (y u) j ≤ p.totalInfected (y u) := by
          rw [totalInfected_def]
          exact Finset.single_le_sum (fun k _ ↦
            mul_nonneg (p.P_pos k).le (mem_feasibleRegion_iff.mp (hy_feas u hu0) k).2.2.1)
            (Finset.mem_univ j)
        linarith
      have halg : -d j * (redS (y u) j - s_target j) =
          (p.φ - (p.φ / p.P j) * ε₀) - d j * redS (y u) j := by
        dsimp only [s_target]
        field_simp [(hd_pos j).ne']
        ring
      rw [halg, reducedSystemField_redS]
      have h1 : -(p.φ / p.P j) * ε₀ ≤ (p.lam - p.φ) * redI (y u) j := by
        have hlam_term : 0 ≤ p.lam * redI (y u) j := mul_nonneg p.lam_pos.le hfeas_u.2.2.1
        have hφ_term : -(p.φ / p.P j) * ε₀ ≤ -p.φ * redI (y u) j := by
          have := mul_le_mul_of_nonpos_left hi_le (neg_nonpos.mpr p.φ_pos.le)
          linarith [show -p.φ * (ε₀ / p.P j) = -(p.φ / p.P j) * ε₀ by ring]
        linarith
      have h2 : -d j * redS (y u) j ≤
          -redS (y u) j * c j * p.totalInfected (y u) -
            redS (y u) j * θ j - p.φ * redS (y u) j := by
        have hci_le : c j * p.totalInfected (y u) ≤ c j * ε₀ :=
          mul_le_mul_of_nonneg_left hIu_le (hc_pos j).le
        have hmul_le : redS (y u) j * (c j * p.totalInfected (y u)) ≤ redS (y u) j * (c j * ε₀) :=
          mul_le_mul_of_nonneg_left hci_le hfeas_u.1
        have hd_expand : d j * redS (y u) j =
            p.φ * redS (y u) j + redS (y u) j * θ j + redS (y u) j * (c j * ε₀) := by
          dsimp only [d]; ring
        linarith
      have hcθ_eq : redS (y u) j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected (y u) +
          redS (y u) j * p.vaccRate j =
          redS (y u) j * c j * p.totalInfected (y u) + redS (y u) j * θ j := by
        dsimp only [c, θ]; ring
      linarith
    have hgron := mul_exp_neg_le_of_hasDerivWithinAt_ge_on_Icc (t₀ := s) (t₁ := s + T_rec)
      (a := d j) (by linarith)
      (fun u hu ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).hasFDerivAt.comp_hasDerivAt u
        (hy_sol u (hs.trans hu.1))).sub_const (s_target j)).hasDerivWithinAt)
      hderiv_s ⟨by linarith, le_rfl⟩
    change (redS (y s) j - s_target j) * Real.exp (-d j * (s + T_rec - s)) ≤
      redS (y (s + T_rec)) j - s_target j at hgron
    have hs_nonneg : 0 ≤ redS (y s) j := (mem_feasibleRegion_iff.mp (hy_feas s hs) j).1
    have hsub_eq : s + T_rec - s = T_rec := by ring
    rw [hsub_eq] at hgron
    have hexp_pos : 0 < Real.exp (-d j * T_rec) := Real.exp_pos _
    have h3 : (0 - s_target j) * Real.exp (-d j * T_rec) ≤
        (redS (y s) j - s_target j) * Real.exp (-d j * T_rec) :=
      mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
    calc p.φ / (p.φ + θ j) - η
        ≤ s_target j * (1 - Real.exp (-d j * T_rec)) := hexp_Trec j
      _ = s_target j + (0 - s_target j) * Real.exp (-d j * T_rec) := by ring
      _ ≤ redS (y (s + T_rec)) j := by linarith
  have hrec_step_tot : ∀ s ≥ (0 : ℝ),
      (∀ τ ∈ Set.Icc s (s + T_tot), p.totalInfected (y τ) ≤ ε₀) →
      p.totalInfected (y s) * Real.exp C ≤ p.totalInfected (y (s + T_tot)) := by
    intro s hs hno
    have hs0 : 0 ≤ s := hs
    have hI1 : p.totalInfected (y s) * Real.exp (-p.lam * T_rec) ≤
        p.totalInfected (y (s + T_rec)) := by
      have h := mul_exp_neg_le_of_hasDerivWithinAt_ge_on_Icc (t₀ := s) (t₁ := s + T_rec)
        (a := p.lam) (by linarith)
        (fun u hu ↦ (p.hasDerivAt_totalInfected_comp (hy_sol u (hs0.trans hu.1))).hasDerivWithinAt)
        (fun u hu ↦ p.neg_lam_mul_le_totalInfectedDeriv (hy_feas u (hs0.trans hu.1)))
        ⟨by linarith, le_rfl⟩
      simpa only [add_sub_cancel_left] using h
    have hderiv_C : ∀ u ∈ Set.Icc (s + T_rec) (s + T_tot),
        -(-C) * p.totalInfected (y u) ≤ p.totalInfectedDeriv (y u) := by
      intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1, hs0, hTrec_pos]
      have hsub_ge : 0 ≤ u - T_rec := by linarith [hu.1, hs0]
      have hsub_le : ∀ w ∈ Set.Icc (u - T_rec) u, p.totalInfected (y w) ≤ ε₀ := by
        intro w hw
        exact hno w ⟨by linarith [hw.1, hu.1], hw.2.trans hu.2⟩
      have hrec_u := hrec_step (u - T_rec) hsub_ge
        (fun w hw ↦ hsub_le w (by simpa only [sub_add_cancel] using hw))
      rw [sub_add_cancel] at hrec_u
      rw [p.totalInfectedDeriv_eq, neg_neg, hC_def]
      refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (hy_pos u hu0).2.le
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hβρpi_pos.le
      have hcoeff_nonneg : 0 ≤ p.P j * (p.r j) ^ 2 := mul_nonneg (p.P_pos j).le (sq_nonneg _)
      calc p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + θ j) - η)
          ≤ p.P j * (p.r j) ^ 2 * redS (y u) j :=
            mul_le_mul_of_nonneg_left (hrec_u j) hcoeff_nonneg
        _ = p.P j * redS (y u) j * (p.r j) ^ 2 := by ring
    have hsub_le_tot : s + T_rec ≤ s + T_tot := by linarith
    have hI2 := mul_exp_neg_le_of_hasDerivWithinAt_ge_on_Icc
      (t₀ := s + T_rec) (t₁ := s + T_tot) (a := -C) hsub_le_tot
      (fun u hu ↦ by
        have hu0 : 0 ≤ u := by linarith [hu.1, hs0, hTrec_pos]
        exact (p.hasDerivAt_totalInfected_comp (hy_sol u hu0)).hasDerivWithinAt)
      hderiv_C ⟨hsub_le_tot, le_rfl⟩
    simp only [neg_neg, add_sub_add_left_eq_sub] at hI2
    have harg_eq : -p.lam * T_rec + C * (T_tot - T_rec) = C := by
      have : T_tot - T_rec = (p.lam * T_rec) / C + 1 := by dsimp only [T_tot]; ring
      rw [this, mul_add, mul_div_cancel₀ _ hC_pos.ne']
      ring
    calc p.totalInfected (y s) * Real.exp C
        = p.totalInfected (y s) * Real.exp (-p.lam * T_rec + C * (T_tot - T_rec)) := by
            rw [harg_eq]
      _ = (p.totalInfected (y s) * Real.exp (-p.lam * T_rec)) *
            Real.exp (C * (T_tot - T_rec)) := by rw [Real.exp_add, mul_assoc]
      _ ≤ p.totalInfected (y (s + T_rec)) * Real.exp (C * (T_tot - T_rec)) :=
            mul_le_mul_of_nonneg_right hI1 (Real.exp_pos _).le
      _ ≤ p.totalInfected (y (s + T_tot)) := hI2
  have hexists_t₀ : ∃ t₀ ≥ (0 : ℝ), ε₀ ≤ p.totalInfected (y t₀) := by
    by_contra hno
    push Not at hno
    have hpow : ∀ k : ℕ,
        p.totalInfected (y 0) * (Real.exp C) ^ k ≤ p.totalInfected (y ((k : ℝ) * T_tot)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_nonneg : 0 ≤ (k : ℝ) * T_tot := mul_nonneg (Nat.cast_nonneg k) hTtot_pos.le
        have hstep := hrec_step_tot ((k : ℝ) * T_tot) hk_nonneg fun τ hτ ↦
          (hno τ (hk_nonneg.trans hτ.1)).le
        have hidx : ((k + 1 : ℕ) : ℝ) * T_tot = (k : ℝ) * T_tot + T_tot := by
          push_cast; ring
        rw [hidx, pow_succ, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans hstep
    have hexp_gt1 : 1 < Real.exp C := Real.one_lt_exp_iff.mpr hC_pos
    have hstep_pos : 0 < p.totalInfected (y 0) * (Real.exp C - 1) :=
      mul_pos hy₀.2 (sub_pos.mpr hexp_gt1)
    let k : ℕ := Nat.ceil (2 / (p.totalInfected (y 0) * (Real.exp C - 1))) + 1
    have hk_gt : 2 / (p.totalInfected (y 0) * (Real.exp C - 1)) < (k : ℝ) := by
      dsimp only [k]
      push_cast
      linarith [Nat.le_ceil (2 / (p.totalInfected (y 0) * (Real.exp C - 1)))]
    have hbern : 1 + (k : ℝ) * (Real.exp C - 1) ≤ (Real.exp C) ^ k := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ Real.exp C - 1) k
      simpa only [add_sub_cancel] using this
    have hk_nonneg : 0 ≤ (k : ℝ) * T_tot := mul_nonneg (Nat.cast_nonneg k) hTtot_pos.le
    have hle1 := p.totalInfected_le_one_of_mem_feasibleRegion (hy_feas ((k : ℝ) * T_tot) hk_nonneg)
    have hgt2 : 2 < p.totalInfected (y 0) * (Real.exp C) ^ k := by
      have h1 : 2 < p.totalInfected (y 0) * ((k : ℝ) * (Real.exp C - 1)) := by
        have := (div_lt_iff₀ hstep_pos).mp hk_gt
        linarith [show (k : ℝ) * (p.totalInfected (y 0) * (Real.exp C - 1)) =
          p.totalInfected (y 0) * ((k : ℝ) * (Real.exp C - 1)) by ring]
      nlinarith [hpow k]
    linarith [hpow k]
  obtain ⟨t₀, ht₀_nonneg, ht₀_ge⟩ := hexists_t₀
  have hev_ge : ∀ᶠ t in Filter.atTop,
      ε₀ * Real.exp (-p.lam * T_tot) ≤ p.totalInfected (y t) := by
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    by_cases hit : ε₀ ≤ p.totalInfected (y t)
    · have hexp_le : Real.exp (-p.lam * T_tot) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [p.lam_pos, hTtot_pos])
      nlinarith
    · push Not at hit
      let A : Set ℝ := Set.Icc t₀ t ∩ (fun τ ↦ p.totalInfected (y τ)) ⁻¹' Set.Ici ε₀
      have hI_cont : ContinuousOn (fun τ ↦ p.totalInfected (y τ)) (Set.Icc t₀ t) :=
        fun s hs ↦ (p.hasDerivAt_totalInfected_comp
          (hy_sol s (ht₀_nonneg.trans hs.1))).continuousAt.continuousWithinAt
      obtain ⟨⟨hs₀_ge, hs₀_le⟩, hs₀_mem⟩ : sSup A ∈ A :=
        (hI_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
          ⟨t₀, ⟨le_rfl, ht⟩, ht₀_ge⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
      have hs₀_val : ε₀ ≤ p.totalInfected (y (sSup A)) := hs₀_mem
      have hs₀_lt_t : sSup A < t := by
        rcases eq_or_lt_of_le hs₀_le with h_eq | h_lt
        · rw [h_eq] at hs₀_val; linarith
        · exact h_lt
      have h_below : ∀ u ∈ Set.Ioc (sSup A) t, p.totalInfected (y u) < ε₀ := by
        intro u hu
        by_contra h_not
        push Not at h_not
        exact not_le_of_gt hu.1
          (le_csSup ⟨t, fun _ hs ↦ hs.1.2⟩ ⟨⟨hs₀_ge.trans hu.1.le, hu.2⟩, h_not⟩)
      have hs₀_le_eps : p.totalInfected (y (sSup A)) ≤ ε₀ := by
        have hcont_at : ContinuousAt (fun τ ↦ p.totalInfected (y τ)) (sSup A) :=
          (p.hasDerivAt_totalInfected_comp (hy_sol (sSup A) (ht₀_nonneg.trans hs₀_ge))).continuousAt
        have hev_nhds : ∀ᶠ u in nhdsWithin (sSup A) (Set.Ioi (sSup A)),
            p.totalInfected (y u) ≤ ε₀ := by
          filter_upwards [Ioo_mem_nhdsGT hs₀_lt_t] with u hu
          exact (h_below u ⟨hu.1, hu.2.le⟩).le
        exact le_of_tendsto hcont_at.continuousWithinAt hev_nhds
      have h_dur : t ≤ sSup A + T_tot := by
        by_contra h_far
        push Not at h_far
        have h_on_tot : ∀ u ∈ Set.Icc (sSup A) (sSup A + T_tot), p.totalInfected (y u) ≤ ε₀ := by
          intro u hu
          rcases eq_or_lt_of_le hu.1 with rfl | hgt
          · exact hs₀_le_eps
          · exact (h_below u ⟨hgt, hu.2.trans h_far.le⟩).le
        have hgrow := hrec_step_tot (sSup A) (ht₀_nonneg.trans hs₀_ge) h_on_tot
        have h_end_le : p.totalInfected (y (sSup A + T_tot)) ≤ ε₀ :=
          h_on_tot (sSup A + T_tot) ⟨by linarith, le_rfl⟩
        have hexp_gt1 : 1 < Real.exp C := Real.one_lt_exp_iff.mpr hC_pos
        nlinarith [hε₀_pos, hs₀_val]
      have h_gronwall := Dynamics.Semigroup.mul_exp_neg_le_of_hasDerivWithinAt_ge
        (x := fun τ ↦ p.totalInfected (y τ)) (x' := fun τ ↦ p.totalInfectedDeriv (y τ))
        (t₀ := sSup A) (a := p.lam)
        (fun s hs ↦ (p.hasDerivAt_totalInfected_comp
          (hy_sol s ((ht₀_nonneg.trans hs₀_ge).trans hs))).hasDerivWithinAt)
        (fun s hs ↦ p.neg_lam_mul_le_totalInfectedDeriv
          (hy_feas s ((ht₀_nonneg.trans hs₀_ge).trans hs)))
        hs₀_le
      have hexp_mono : Real.exp (-p.lam * T_tot) ≤ Real.exp (-p.lam * (t - sSup A)) :=
        Real.exp_le_exp.mpr (by nlinarith [p.lam_pos])
      calc ε₀ * Real.exp (-p.lam * T_tot)
          ≤ p.totalInfected (y (sSup A)) * Real.exp (-p.lam * T_tot) :=
            mul_le_mul_of_nonneg_right hs₀_val (Real.exp_pos _).le
        _ ≤ p.totalInfected (y (sSup A)) * Real.exp (-p.lam * (t - sSup A)) :=
            mul_le_mul_of_nonneg_left hexp_mono (hε₀_pos.le.trans hs₀_val)
        _ ≤ p.totalInfected (y t) := h_gronwall
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun t ↦ p.totalInfected (y t)) :=
    Filter.IsBoundedUnder.isCoboundedUnder_ge
      ⟨(1 : ℝ), Filter.eventually_map.mpr
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          p.totalInfected_le_one_of_mem_feasibleRegion (hy_feas t ht))⟩
  have hliminf := Dynamics.Semigroup.le_trajLiminf_of_eventually_le hcobdd hev_ge
  rw [Dynamics.Semigroup.trajLiminf_def] at hliminf
  exact (half_lt_self (mul_pos hε₀_pos (Real.exp_pos _))).trans_le hliminf

end ModelParams

end

end Papers.arxiv_1902_06393
