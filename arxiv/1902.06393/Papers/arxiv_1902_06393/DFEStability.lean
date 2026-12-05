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

public import PaperLib.Analysis.ODE.Chetaev
public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_1902_06393.InvarianceAndEquilibria

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Dynamics.Semigroup.Persistence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Local and Global Stability of the Disease-Free Equilibrium (Section 4.1)

This module formalizes Section 4.1 (Theorems 3 and 4) of `arXiv:1902.06393v1`:

1. Construction of the `2m × 2m` Jacobian matrix `J_{E₀}` (`dfeJacobian`) of the reduced system
   (Eq. (5)) at the disease-free equilibrium `E₀` (Eq. (7)), proof that `J_{E₀}`
   is the Fréchet derivative of `reducedSystemField` at `E₀`, and exact factorization of its
   characteristic polynomial (Section 4.1).
2. Spectral Hurwitz stability of `J_{E₀}` when `R₀ < 1`, existence of a strictly positive real
   eigenvalue `λ (R₀ - 1) > 0` when `R₀ > 1`, and nonlinear local asymptotic stability vs.
   nonlinear Lyapunov instability of `E₀` in both `Γ` and `ℝ^{2m}` (Theorem 3, Section 4.1).
3. Global asymptotic stability of `E₀` on the feasible region `Γ` when `R₀ < 1` and `λ ≤ φ`
   (Theorem 4, Section 4.1), proving the full statement via asymptotic comparison while
   exhibiting an explicit counterexample to the intermediate claim `s(r, t) ≤ φ / (φ + θ(r))`
   and `L'(t) ≤ 0` for all `t ≥ 0` in the paper's proof.

## Source correspondence

* Section 4.1 (`J_{E₀}` and characteristic equation): `dfeJacobian`,
  `hasFDerivAt_reducedSystemField_dfePoint`, and `charpoly_dfeJacobian`.
* Theorem 3 (Section 4.1): `isHurwitzStable_dfeJacobian_of_lt_one`,
  `exists_pos_eigenvalue_dfeJacobian_of_gt_one`, `not_isLyapunovStableIn_dfePoint_of_gt_one`,
  and `theorem2_dfe_local_stability_and_instability`.
* Theorem 4 (Section 4.1): `theorem3_dfe_global_asymptotic_stability` and
  `theorem3_proof_step_counterexample`.

## Formalization notes

In `arXiv:1902.06393v1` (Section 4.1, proof of Theorem 4), the intermediate claim that
`s(r, t) ≤ φ / (φ + θ(r))` for all `t ≥ 0` (and hence `L'(t) ≤ 0` along all trajectories in `Γ`)
fails when `s(r, 0) > φ / (φ + θ(r))`. Theorem 4 itself holds verbatim and is proved via the
asymptotic upper bound `limsup_{t → ∞} s(r, t) ≤ φ / (φ + θ(r))`. See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_1902_06393

open Finset Filter Matrix Metric Polynomial Set Topology
open scoped Polynomial

public section

namespace ModelParams

variable {m : ℕ} (p : ModelParams m)

/-! ### 1. Jacobian Matrix at `E₀` and Characteristic Polynomial -/

private noncomputable def dfeInfWeight (j : Fin m) : ℝ :=
  (p.φ / (p.φ + p.vaccRate j)) * p.β * p.ρ * Real.pi * (p.r j) ^ 2

private lemma transmissionCoeff_nonneg (j : Fin m) :
    0 ≤ p.β * p.ρ * Real.pi * (p.r j) ^ 2 := by
  have hr := p.r_pos j; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
  positivity

private lemma dfeInfWeight_pos [NeZero m] (j : Fin m) : 0 < p.dfeInfWeight j := by
  have hr := p.r_pos j; have hβ := p.β_pos; have hφ := p.φ_pos; have hρ := p.ρ_pos
  have hpi := Real.pi_pos; have hφθ := p.φ_add_vaccRate_pos j
  dsimp [dfeInfWeight]
  positivity

private lemma sum_P_mul_dfeInfWeight :
    ∑ j : Fin m, p.P j * p.dfeInfWeight j = p.lam * p.basicReprodNum := by
  rw [basicReprodNum_def, ← mul_assoc, mul_div_cancel₀ _ p.lam_pos.ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [dfeInfWeight]
  ring

/-- The `2m × 2m` Jacobian matrix `J_{E₀}` of the reduced system (Eq. (5)) at the
disease-free equilibrium `E₀` (Section 4.1). -/
noncomputable def dfeJacobian : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
    | Sum.inl i, Sum.inl j => if i = j then -(p.vaccRate i + p.φ) else 0
    | Sum.inl i, Sum.inr j =>
        (if i = j then p.lam - p.φ else 0) -
          (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr i, Sum.inr j =>
        (if i = j then -p.lam else 0) +
          (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j

theorem dfeJacobian_def :
    p.dfeJacobian = Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
      | Sum.inl i, Sum.inl j => if i = j then -(p.vaccRate i + p.φ) else 0
      | Sum.inl i, Sum.inr j =>
          (if i = j then p.lam - p.φ else 0) -
            (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr i, Sum.inr j =>
          (if i = j then -p.lam else 0) +
            (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j := by
  rfl

@[simp]
lemma dfeJacobian_inl_inl (i j : Fin m) :
    p.dfeJacobian (Sum.inl i) (Sum.inl j) = if i = j then -(p.vaccRate i + p.φ) else 0 := by
  rw [dfeJacobian_def]; rfl

@[simp]
lemma dfeJacobian_inl_inr (i j : Fin m) :
    p.dfeJacobian (Sum.inl i) (Sum.inr j) =
      (if i = j then p.lam - p.φ else 0) -
        (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j := by
  rw [dfeJacobian_def]; rfl

@[simp]
lemma dfeJacobian_inr_inl (i j : Fin m) :
    p.dfeJacobian (Sum.inr i) (Sum.inl j) = 0 := by
  rw [dfeJacobian_def]; rfl

@[simp]
lemma dfeJacobian_inr_inr (i j : Fin m) :
    p.dfeJacobian (Sum.inr i) (Sum.inr j) =
      (if i = j then -p.lam else 0) +
        (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j := by
  rw [dfeJacobian_def]; rfl

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    v = ∑ idx : ι, (v idx) • EuclideanSpace.single idx (1 : ℝ) := by
  ext k
  simp [Pi.single_apply, Finset.sum_apply]

/-- `reducedSystemField` has Fréchet derivative `Matrix.toEuclideanCLM p.dfeJacobian` at
`p.dfePoint`. -/
theorem hasFDerivAt_reducedSystemField_dfePoint :
    HasFDerivAt p.reducedSystemField
      (Matrix.toEuclideanCLM (𝕜 := ℝ) p.dfeJacobian) p.dfePoint := by
  let projS (j : Fin m) : ReducedState m →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)
  let projI (j : Fin m) : ReducedState m →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)
  let dI : ReducedState m →L[ℝ] ℝ := ∑ k : Fin m, p.P k • projI k
  have hdI : HasFDerivAt p.totalInfected dI p.dfePoint := by
    have heq : p.totalInfected = fun x : ReducedState m ↦ ∑ k : Fin m, p.P k * projI k x :=
      funext fun x ↦ totalInfected_def p x
    rw [heq]
    exact HasFDerivAt.fun_sum fun k _ ↦ (projI k).hasFDerivAt.const_smul (p.P k)
  have hmul (i : Fin m) : HasFDerivAt
      (fun x : ReducedState m ↦
        projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x)
      ((p.β * p.ρ * Real.pi * (p.r i) ^ 2) •
        (projS i p.dfePoint • dI + p.totalInfected p.dfePoint • projS i)) p.dfePoint := by
    convert ((projS i).hasFDerivAt.mul hdI).const_mul (p.β * p.ρ * Real.pi * (p.r i) ^ 2) using 1
    ext x
    simp only [Pi.mul_apply]
    ring
  have hcoord : ∀ idx : Fin m ⊕ Fin m,
      HasFDerivAt (fun x : ReducedState m ↦ p.reducedSystemField x idx)
        (∑ k : Fin m ⊕ Fin m, p.dfeJacobian idx k • EuclideanSpace.proj (𝕜 := ℝ) k)
        p.dfePoint := by
    intro idx
    rcases idx with i | i
    · have hs_dfe : (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)) p.dfePoint =
          p.φ / (p.φ + p.vaccRate i) := p.redS_dfePoint i
      have h1 : HasFDerivAt
          (fun x : ReducedState m ↦ p.lam * projI i x -
            projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x -
            projS i x * p.vaccRate i + p.φ * (1 - projS i x - projI i x))
          (p.lam • projI i -
            (p.β * p.ρ * Real.pi * (p.r i) ^ 2) •
              (projS i p.dfePoint • dI + p.totalInfected p.dfePoint • projS i) -
            p.vaccRate i • projS i + p.φ • (0 - projS i - projI i))
          p.dfePoint :=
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
      simp only [Fintype.sum_sum_type, add_apply, sub_apply, smul_apply, zero_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, dI, projS, projI,
        dfeJacobian_inl_inl, dfeJacobian_inl_inr, ite_mul, zero_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hs_dfe, totalInfected_dfePoint p, zero_mul, add_zero,
        Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun x _ ↦
        show p.β * p.ρ * Real.pi * p.r i ^ 2 *
            (p.φ / (p.φ + p.vaccRate i) *
              (p.P x * (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr x)) h)) =
          (p.φ / (p.φ + p.vaccRate i) * p.β * p.ρ * Real.pi * p.r i ^ 2 * p.P x) *
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr x)) h by ring]
      ring
    · have hs_dfe : (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)) p.dfePoint =
          p.φ / (p.φ + p.vaccRate i) := p.redS_dfePoint i
      have h1 : HasFDerivAt
          (fun x : ReducedState m ↦ (-p.lam) * projI i x +
            projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x)
          ((-p.lam) • projI i +
            (p.β * p.ρ * Real.pi * (p.r i) ^ 2) •
              (projS i p.dfePoint • dI + p.totalInfected p.dfePoint • projS i))
          p.dfePoint :=
        ((projI i).hasFDerivAt.const_mul (-p.lam)).add (hmul i)
      have heq : (fun x : ReducedState m ↦ p.reducedSystemField x (Sum.inr i)) =
          (fun x : ReducedState m ↦ (-p.lam) * projI i x +
            projS i x * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.totalInfected x) :=
        funext fun x ↦ reducedSystemField_redI p x i
      rw [heq]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp only [Fintype.sum_sum_type, add_apply, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_eq_mul, dI, projS, projI, dfeJacobian_inr_inl,
        dfeJacobian_inr_inr, zero_mul, Finset.sum_const_zero, zero_add, add_mul,
        Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hs_dfe, totalInfected_dfePoint p, zero_mul, add_zero,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hsum : HasFDerivAt
      (fun x : ReducedState m ↦
        ∑ idx : Fin m ⊕ Fin m, (p.reducedSystemField x idx) • EuclideanSpace.single idx (1 : ℝ))
      (∑ idx : Fin m ⊕ Fin m,
        (∑ k : Fin m ⊕ Fin m, p.dfeJacobian idx k • EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
          (EuclideanSpace.single idx (1 : ℝ)))
      p.dfePoint :=
    HasFDerivAt.fun_sum fun idx _ ↦ (hcoord idx).smul_const (EuclideanSpace.single idx (1 : ℝ))
  have hfield : p.reducedSystemField = fun x : ReducedState m ↦
      ∑ idx : Fin m ⊕ Fin m, (p.reducedSystemField x idx) • EuclideanSpace.single idx (1 : ℝ) :=
    funext fun x ↦ euclideanSpace_eq_sum_single (p.reducedSystemField x)
  rw [hfield]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have hlin : Matrix.toEuclideanCLM (𝕜 := ℝ) p.dfeJacobian h =
      ∑ idx : Fin m ⊕ Fin m, (Matrix.toEuclideanCLM (𝕜 := ℝ) p.dfeJacobian h idx) •
        EuclideanSpace.single idx (1 : ℝ) :=
    euclideanSpace_eq_sum_single (Matrix.toEuclideanCLM (𝕜 := ℝ) p.dfeJacobian h)
  rw [hlin]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1

private lemma det_smul_one_sub_vecMulVec_C [NeZero m] (a : ℝ) (u w : Fin m → ℝ) :
    ((Polynomial.X + Polynomial.C a) • (1 : Matrix (Fin m) (Fin m) ℝ[X]) -
      Matrix.vecMulVec (fun i ↦ Polynomial.C (u i)) (fun j ↦ Polynomial.C (w j))).det =
      (Polynomial.X + Polynomial.C a) ^ (m - 1) *
        (Polynomial.X + Polynomial.C a - Polynomial.C (u ⬝ᵥ w)) := by
  let K := FractionRing ℝ[X]
  let f : ℝ[X] →+* K := algebraMap ℝ[X] K
  have hf_inj : Function.Injective f := IsFractionRing.injective ℝ[X] K
  let q : K := f (Polynomial.X + Polynomial.C a)
  have hq_ne : q ≠ 0 := by
    intro h0
    have hX : Polynomial.X + Polynomial.C a = 0 := hf_inj (h0.trans (map_zero f).symm)
    have hdeg := congrArg Polynomial.natDegree hX
    simp at hdeg
  let uK : Fin m → K := fun i ↦ f (Polynomial.C (u i)) * q⁻¹
  let wK : Fin m → K := fun j ↦ f (Polynomial.C (w j))
  let D : Matrix (Fin m) (Fin m) ℝ[X] :=
    (Polynomial.X + Polynomial.C a) • (1 : Matrix (Fin m) (Fin m) ℝ[X]) -
      Matrix.vecMulVec (fun i ↦ Polynomial.C (u i)) (fun j ↦ Polynomial.C (w j))
  have hq_mul (i j : Fin m) :
      q * (f (Polynomial.C (u i)) * q⁻¹ * f (Polynomial.C (w j))) =
        f (Polynomial.C (u i)) * f (Polynomial.C (w j)) := by
    calc q * (f (Polynomial.C (u i)) * q⁻¹ * f (Polynomial.C (w j)))
      _ = (q * q⁻¹) * (f (Polynomial.C (u i)) * f (Polynomial.C (w j))) := by ring
      _ = f (Polynomial.C (u i)) * f (Polynomial.C (w j)) := by
          rw [mul_inv_cancel₀ hq_ne, one_mul]
  have hD_map : D.map f = q • (1 - Matrix.vecMulVec uK wK) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [D, q, uK, wK, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.vecMulVec_apply, smul_eq_mul, map_sub, map_mul, map_one]
      rw [mul_sub, mul_one, hq_mul i i]
    · simp only [D, q, uK, wK, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, Matrix.vecMulVec_apply, smul_eq_mul, mul_zero, zero_sub,
        map_neg, map_mul]
      rw [mul_neg, hq_mul i j]
  have hdot : wK ⬝ᵥ uK = f (Polynomial.C (u ⬝ᵥ w)) * q⁻¹ := by
    simp only [dotProduct, uK, wK, map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hdetK : f D.det =
      f ((Polynomial.X + Polynomial.C a) ^ (m - 1) *
        (Polynomial.X + Polynomial.C a - Polynomial.C (u ⬝ᵥ w))) := by
    rw [show f D.det = (D.map f).det from RingHom.map_det f D, hD_map, Matrix.det_smul,
      Fintype.card_fin, TauCeti.det_one_sub_vecMulVec, hdot]
    have hpow : q ^ m = q ^ (m - 1) * q := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    simp only [map_mul, map_pow, map_sub, q]
    rw [hpow, mul_assoc, mul_sub, mul_one, mul_comm q (f (Polynomial.C (u ⬝ᵥ w)) * q⁻¹),
      mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
  exact hf_inj hdetK

/-- Characteristic polynomial of the Jacobian `J_{E₀}` at the disease-free equilibrium
(Section 4.1): `χ_{J_{E₀}}(X) = (∏_{j=1}^m (X + θ(r_j) + φ)) (X + λ)^{m - 1} (X + λ(1 - R₀))`. -/
theorem charpoly_dfeJacobian [NeZero m] :
    p.dfeJacobian.charpoly =
      (∏ j : Fin m, (Polynomial.X + Polynomial.C (p.vaccRate j + p.φ))) *
        ((Polynomial.X + Polynomial.C p.lam) ^ (m - 1) *
          (Polynomial.X + Polynomial.C (p.lam * (1 - p.basicReprodNum)))) := by
  let A : Matrix (Fin m) (Fin m) ℝ[X] :=
    Matrix.diagonal fun j : Fin m ↦ Polynomial.X + Polynomial.C (p.vaccRate j + p.φ)
  let B : Matrix (Fin m) (Fin m) ℝ[X] :=
    Matrix.of fun i j : Fin m ↦
      -(Polynomial.C (if i = j then p.lam - p.φ else 0) -
        Polynomial.C (p.dfeInfWeight i * p.P j))
  let D : Matrix (Fin m) (Fin m) ℝ[X] :=
    (Polynomial.X + Polynomial.C p.lam) • (1 : Matrix (Fin m) (Fin m) ℝ[X]) -
      Matrix.vecMulVec (fun i ↦ Polynomial.C (p.dfeInfWeight i)) (fun j ↦ Polynomial.C (p.P j))
  have hchar : p.dfeJacobian.charmatrix = Matrix.fromBlocks A B 0 D := by
    refine Matrix.ext fun idx₁ idx₂ ↦ ?_
    rcases idx₁ with i | i <;> rcases idx₂ with j | j
    · simp only [Matrix.charmatrix, Matrix.fromBlocks_apply₁₁, A, Matrix.sub_apply,
        Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply,
        Sum.inl.injEq, dfeJacobian_inl_inl]
      split_ifs <;> simp only [map_add, map_neg, map_zero, sub_zero]; ring
    · simp only [Matrix.charmatrix, Matrix.fromBlocks_apply₁₂, B, Matrix.sub_apply,
        Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply,
        reduceCtorEq, ↓reduceIte, Matrix.of_apply, dfeJacobian_inl_inr, dfeInfWeight, zero_sub,
        map_sub]
    · simp only [Matrix.charmatrix, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply,
        Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply,
        reduceCtorEq, ↓reduceIte, Matrix.zero_apply, dfeJacobian_inr_inl, map_zero, sub_zero]
    · simp only [Matrix.charmatrix, Matrix.fromBlocks_apply₂₂, D, Matrix.sub_apply,
        Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply,
        Sum.inr.injEq, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        dfeJacobian_inr_inr, dfeInfWeight]
      split_ifs with hij
      · subst hij; simp only [mul_one, map_add, map_neg, map_mul]; ring
      · simp only [mul_zero, zero_sub, zero_add, map_mul]
  rw [Matrix.charpoly, hchar, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    det_smul_one_sub_vecMulVec_C]
  congr 2
  have hdot : p.dfeInfWeight ⬝ᵥ p.P = p.lam * p.basicReprodNum := by
    simp only [dotProduct, mul_comm (p.dfeInfWeight _)]
    exact p.sum_P_mul_dfeInfWeight
  rw [hdot, add_sub_assoc, ← map_sub]
  congr 2
  ring

/-! ### 2. Spectral Hurwitz Stability, Instability, and Theorem 3 -/

/-- When `R₀ < 1`, the Jacobian matrix `J_{E₀}` is Hurwitz stable (Section 4.1). -/
theorem isHurwitzStable_dfeJacobian_of_lt_one (hR₀ : p.basicReprodNum < 1) :
    p.dfeJacobian.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let S : ℂ := ∑ j : Fin m, (p.P j : ℂ) * v (Sum.inr j)
  have hrowI (i : Fin m) :
      (z + (p.lam : ℂ)) * v (Sum.inr i) = (p.dfeInfWeight i : ℂ) * S := by
    have h : ∑ x : Fin m ⊕ Fin m, ((p.dfeJacobian (Sum.inr i) x : ℝ) : ℂ) * v x =
        z * v (Sum.inr i) := congrFun hmv (Sum.inr i)
    simp only [Fintype.sum_sum_type, dfeJacobian_inr_inl, dfeJacobian_inr_inr,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add] at h
    have hsum : ∑ j : Fin m,
        (((if i = j then -p.lam else 0) +
          (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j : ℝ) : ℂ) *
          v (Sum.inr j) =
        -(p.lam : ℂ) * v (Sum.inr i) + (p.dfeInfWeight i : ℂ) * S := by
      have hterm (j : Fin m) :
          (((if i = j then -p.lam else 0) +
            (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j : ℝ) : ℂ) *
            v (Sum.inr j) =
          (if i = j then -(p.lam : ℂ) * v (Sum.inr j) else 0) +
            (p.dfeInfWeight i : ℂ) * ((p.P j : ℂ) * v (Sum.inr j)) := by
        split_ifs with hij
        · subst hij
          simp only [dfeInfWeight, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
          ring
        · simp only [zero_add, dfeInfWeight, Complex.ofReal_mul]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum, S]
    rw [hsum] at h; linear_combination -h
  by_cases hI_zero : ∀ j : Fin m, v (Sum.inr j) = 0
  · obtain ⟨i, hi⟩ : ∃ i : Fin m, v (Sum.inl i) ≠ 0 := by
      by_contra h_all; push Not at h_all
      exact hv (funext fun idx ↦ by rcases idx with j | j <;> simp [h_all, hI_zero])
    have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 i⟩
    have h : ∑ x : Fin m ⊕ Fin m, ((p.dfeJacobian (Sum.inl i) x : ℝ) : ℂ) * v x =
        z * v (Sum.inl i) := congrFun hmv (Sum.inl i)
    simp only [Fintype.sum_sum_type, dfeJacobian_inl_inl, hI_zero, mul_zero,
      Finset.sum_const_zero, add_zero] at h
    have hsum : ∑ j : Fin m,
        ((if i = j then -(p.vaccRate i + p.φ) else 0 : ℝ) : ℂ) * v (Sum.inl j) =
        -((p.vaccRate i + p.φ : ℝ) : ℂ) * v (Sum.inl i) := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simp
    rw [hsum] at h
    have hz : z = -((p.vaccRate i + p.φ : ℝ) : ℂ) := (mul_right_cancel₀ hi h).symm
    rw [hz, Complex.neg_re, Complex.ofReal_re]
    linarith [p.φ_add_vaccRate_pos i]
  · push Not at hI_zero
    obtain ⟨i, hi⟩ := hI_zero
    by_cases hS : S = 0
    · have h0 := hrowI i
      rw [hS, mul_zero, mul_eq_zero] at h0
      have hz : z = -(p.lam : ℂ) := eq_neg_of_add_eq_zero_left (h0.resolve_right hi)
      rw [hz, Complex.neg_re, Complex.ofReal_re]
      exact neg_lt_zero.mpr p.lam_pos
    · have hsumP : (z + (p.lam : ℂ)) * S =
          ((∑ j : Fin m, p.P j * p.dfeInfWeight j : ℝ) : ℂ) * S := by
        calc (z + (p.lam : ℂ)) * S
          _ = ∑ j : Fin m, (p.P j : ℂ) * ((z + (p.lam : ℂ)) * v (Sum.inr j)) := by
              simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin m, (p.P j : ℂ) * ((p.dfeInfWeight j : ℂ) * S) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hrowI j]
          _ = ((∑ j : Fin m, p.P j * p.dfeInfWeight j : ℝ) : ℂ) * S := by
              simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hzl : z + (p.lam : ℂ) = ((p.lam * p.basicReprodNum : ℝ) : ℂ) := by
        rw [p.sum_P_mul_dfeInfWeight] at hsumP; exact mul_right_cancel₀ hS hsumP
      have hz : z = ((p.lam * (p.basicReprodNum - 1) : ℝ) : ℂ) := by
        have h1 : z = ((p.lam * p.basicReprodNum : ℝ) : ℂ) - (p.lam : ℂ) := eq_sub_of_add_eq hzl
        rw [h1, ← Complex.ofReal_sub]; congr 1; ring
      rw [hz, Complex.ofReal_re]
      exact mul_neg_of_pos_of_neg p.lam_pos (sub_neg.mpr hR₀)

/-- When `R₀ > 1`, `J_{E₀}` admits the strictly positive real eigenvalue `μ = λ (R₀ - 1) > 0`
with an explicit eigenvector in `ReducedState m` (Section 4.1). -/
theorem exists_pos_eigenvalue_dfeJacobian_of_gt_one [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    ∃ (mu : ℝ) (v : ReducedState m),
      0 < mu ∧ v ≠ 0 ∧ Matrix.toEuclideanCLM (𝕜 := ℝ) p.dfeJacobian v = mu • v := by
  let mu : ℝ := p.lam * (p.basicReprodNum - 1)
  have hmu : 0 < mu := mul_pos p.lam_pos (sub_pos.mpr hR₀)
  let v : ReducedState m :=
    mkReducedState
      (fun j ↦ ((p.lam - p.φ) * p.dfeInfWeight j - p.dfeInfWeight j * (p.lam * p.basicReprodNum)) /
        (mu + p.vaccRate j + p.φ))
      (fun j ↦ p.dfeInfWeight j)
  have hv_ne : v ≠ 0 := by
    intro h0
    let j₀ : Fin m := Classical.arbitrary (Fin m)
    have hcoord := congrFun (congrArg WithLp.ofLp h0) (Sum.inr j₀)
    change p.dfeInfWeight j₀ = 0 at hcoord
    exact (p.dfeInfWeight_pos j₀).ne' hcoord
  have hsumP (i : Fin m) : ∑ j : Fin m,
      (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j *
        p.dfeInfWeight j =
      p.dfeInfWeight i * (p.lam * p.basicReprodNum) := by
    have : ∀ j : Fin m,
        (p.φ / (p.φ + p.vaccRate i)) * p.β * p.ρ * Real.pi * (p.r i) ^ 2 * p.P j *
          p.dfeInfWeight j =
        p.dfeInfWeight i * (p.P j * p.dfeInfWeight j) := fun j ↦ by
      dsimp [dfeInfWeight]; ring
    simp_rw [this, ← Finset.mul_sum, p.sum_P_mul_dfeInfWeight]
  refine ⟨mu, v, hmu, hv_ne, ?_⟩
  ext idx
  rw [Matrix.toEuclideanCLM_apply]
  change (p.dfeJacobian *ᵥ v.ofLp) idx = mu * v.ofLp idx
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hvI (j : Fin m) : v.ofLp (Sum.inr j) = p.dfeInfWeight j := rfl
  rcases idx with i | i
  · simp only [dfeJacobian_inl_inl, dfeJacobian_inl_inr, ite_mul, zero_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hvI, hsumP i]
    have hvS : v.ofLp (Sum.inl i) =
        ((p.lam - p.φ) * p.dfeInfWeight i - p.dfeInfWeight i * (p.lam * p.basicReprodNum)) /
          (mu + p.vaccRate i + p.φ) := rfl
    rw [hvS]
    have hden : mu + p.vaccRate i + p.φ ≠ 0 := by linarith [p.φ_add_vaccRate_pos i]
    field_simp [hden]; ring
  · simp only [dfeJacobian_inr_inl, dfeJacobian_inr_inr, zero_mul, Finset.sum_const_zero, zero_add,
      add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      hvI, hsumP i]
    dsimp [mu]; ring

private lemma totalInfected_nonneg_of_mem_feasibleRegion {x : ReducedState m}
    (hx : x ∈ feasibleRegion m) : 0 ≤ p.totalInfected x := by
  rw [totalInfected_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (p.P_pos k).le (mem_feasibleRegion_iff.mp hx k).2.2.1

/-- Nonlinear Lyapunov instability of `E₀` in `Γ` (and `ℝ^{2m}`) when `R₀ > 1`
(Theorem 3(2), Section 4.1): there exists `ε > 0` such that arbitrarily close to `E₀` inside
`Γ* ⊂ Γ`, some trajectory of Eq. (5) exits the `ε`-ball around `E₀` in finite time. -/
theorem not_isLyapunovStableIn_dfePoint_of_gt_one [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    ¬ ODE.IsLyapunovStableIn p.reducedSystemField (feasibleRegion m) p.dfePoint := by
  intro hstab
  have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
  let S_r2 : ℝ := ∑ j : Fin m, p.P j * (p.r j) ^ 2
  have hSr2_pos : 0 < S_r2 :=
    Finset.sum_pos (fun j _ ↦ mul_pos (p.P_pos j) (sq_pos_of_pos (p.r_pos j))) Finset.univ_nonempty
  have hR₀_gt : p.lam < p.β * p.ρ * Real.pi *
      ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j)) := by
    rw [basicReprodNum_def, div_mul_eq_mul_div, one_lt_div p.lam_pos] at hR₀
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
  have hC_pos : 0 < C := by
    have hsum : ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) - η) =
        (∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j))) - S_r2 * η := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S_r2]
    have hcancel : p.β * p.ρ * Real.pi * (S_r2 * η) = Δ / 2 := by
      calc p.β * p.ρ * Real.pi * (S_r2 * η)
          = ((2 * p.β * p.ρ * Real.pi * S_r2) * η) / 2 := by ring
        _ = Δ / 2 := by dsimp only [η]; rw [mul_div_cancel₀ _ (by positivity)]
    have hC_eq : C = Δ / 2 := by dsimp only [C]; rw [hsum, mul_sub, hcancel]; dsimp only [Δ]; ring
    linarith
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 η hη_pos
  let μ_max : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin m ↦ 1 - redS p.dfePoint j)
  have hμmax_pos : 0 < μ_max := by
    rw [Finset.lt_inf'_iff]
    intro j _
    rw [redS_dfePoint, sub_pos, div_lt_one (p.φ_add_vaccRate_pos j)]
    linarith [p.vaccRate_pos j]
  have hμmax_le (j : Fin m) : μ_max ≤ 1 - redS p.dfePoint j :=
    Finset.inf'_le (fun k : Fin m ↦ 1 - redS p.dfePoint k) (Finset.mem_univ j)
  have hμmax_le_one : μ_max ≤ 1 := by
    obtain ⟨j⟩ := Finset.univ_nonempty (α := Fin m)
    have hs0 : 0 ≤ redS p.dfePoint j := by
      rw [redS_dfePoint]; exact div_nonneg p.φ_pos.le (p.φ_add_vaccRate_pos j).le
    linarith [hμmax_le j]
  let μ : ℝ := min (μ_max / 2) (δ / (2 * (Real.sqrt m + 1)))
  have hμ_pos : 0 < μ := lt_min (half_pos hμmax_pos) (div_pos hδ (by positivity))
  have hμ_le_half : μ ≤ 1 / 2 := (min_le_left _ _).trans (by linarith)
  let y₀ : ReducedState m := mkReducedState (fun j ↦ redS p.dfePoint j) (fun _ ↦ μ)
  have hy₀_mem : y₀ ∈ feasibleRegion m := by
    rw [mem_feasibleRegion_iff]
    intro j
    have hsStar_pos : 0 < redS p.dfePoint j := by
      rw [redS_dfePoint]; exact div_pos p.φ_pos (p.φ_add_vaccRate_pos j)
    have hμj : μ ≤ 1 - redS p.dfePoint j :=
      (min_le_left _ _).trans (by linarith [hμmax_le j, hμmax_pos])
    simp only [y₀, redS_mkReducedState, redI_mkReducedState]
    exact ⟨hsStar_pos.le, by linarith, hμ_pos.le, by linarith, by linarith, by linarith⟩
  have hy₀_norm : ‖y₀ - p.dfePoint‖ < δ := by
    have hsq : ∑ idx : Fin m ⊕ Fin m, ‖(y₀ - p.dfePoint) idx‖ ^ 2 = (m : ℝ) * μ ^ 2 := by
      rw [Fintype.sum_sum_type]
      have h1 : ∑ j : Fin m, ‖(y₀ - p.dfePoint) (Sum.inl j)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hcoord : (y₀ - p.dfePoint) (Sum.inl j) = 0 := by
          change redS y₀ j - redS p.dfePoint j = 0
          simp [y₀]
        simp [hcoord]
      have h2 : ∑ j : Fin m, ‖(y₀ - p.dfePoint) (Sum.inr j)‖ ^ 2 = (m : ℝ) * μ ^ 2 := by
        have hterm (j : Fin m) : ‖(y₀ - p.dfePoint) (Sum.inr j)‖ ^ 2 = μ ^ 2 := by
          have hcoord : (y₀ - p.dfePoint) (Sum.inr j) = μ := by
            change redI y₀ j - redI p.dfePoint j = μ
            simp [y₀]
          rw [hcoord, Real.norm_eq_abs, abs_of_pos hμ_pos]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [h1, h2, zero_add]
    rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_mul (Nat.cast_nonneg m),
      Real.sqrt_sq hμ_pos.le]
    have hμ_lt : μ < δ / (Real.sqrt m + 1) := by
      calc μ ≤ δ / (2 * (Real.sqrt m + 1)) := min_le_right _ _
        _ < δ / (Real.sqrt m + 1) := by
            rw [div_lt_div_iff_of_pos_left hδ (by positivity) (by positivity)]
            linarith [Real.sqrt_nonneg m]
    calc Real.sqrt m * μ < (Real.sqrt m + 1) * (δ / (Real.sqrt m + 1)) := by
          nlinarith [Real.sqrt_nonneg m, hμ_pos]
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have hIy₀ : p.totalInfected y₀ = μ := by
    rw [totalInfected_def]
    calc ∑ j : Fin m, p.P j * redI y₀ j = ∑ j : Fin m, p.P j * μ :=
          Finset.sum_congr rfl fun j _ ↦ by simp [y₀]
      _ = (∑ j : Fin m, p.P j) * μ := (Finset.sum_mul _ _ _).symm
      _ = μ := by rw [p.P_sum, one_mul]
  obtain ⟨y, hy0, hy_feas, hy_sol, _⟩ := p.existsUnique_reducedSolution_on_Ici hy₀_mem
  let T : ℝ := (Real.log (2 / μ) + 1) / C
  have hT_pos : 0 < T := by
    have hgt1 : 1 ≤ 2 / μ := by rw [le_div_iff₀ hμ_pos]; linarith
    have hlog : 0 < Real.log (2 / μ) + 1 := by linarith [Real.log_nonneg hgt1]
    exact div_pos hlog hC_pos
  have hy_local : ODE.IsLocalForwardODESol p.reducedSystemField univ (y 0) T y :=
    (ODE.isGlobalForwardODESol_iff.mpr
      ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ (hy_sol t ht).hasDerivWithinAt⟩).restrict_Icc
      hT_pos.le
  have hy_ball : ∀ t ∈ Icc 0 T, ‖y t - p.dfePoint‖ < η :=
    hδ_stab T hT_pos.le y hy_local (hy0 ▸ hy₀_mem) (hy0 ▸ hy₀_norm)
  have hanti : AntitoneOn (fun s ↦ Real.exp (-C * s) * (-p.totalInfected (y s))) (Icc 0 T) := by
    have hI_deriv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivAt (fun τ ↦ p.totalInfected (y τ))
          (∑ j : Fin m, p.P j * redI (p.reducedSystemField (y s)) j) s := by
      intro s hs
      have heq : (fun τ ↦ p.totalInfected (y τ)) = fun τ ↦ ∑ j : Fin m, p.P j * redI (y τ) j :=
        funext fun τ ↦ totalInfected_def p (y τ)
      rw [heq]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).hasFDerivAt.comp_hasDerivAt s
        (hy_sol s hs)).const_mul (p.P j)
    have hI_cont : ContinuousOn (fun s ↦ Real.exp (-C * s) * (-p.totalInfected (y s))) (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (fun s hs ↦ ((hI_deriv s hs.1).continuousAt.continuousWithinAt).neg)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hI_cont
      (f' := fun s ↦ Real.exp (-C * s) *
        (C * p.totalInfected (y s) - ∑ j : Fin m, p.P j * redI (p.reducedSystemField (y s)) j))
      ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-C * τ)) (-C * Real.exp (-C * s)) s := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -C * τ) (-C) s := by
          simpa using (hasDerivAt_id s).const_mul (-C)
        exact (Real.hasDerivAt_exp (-C * s)).comp s hlin |>.congr_deriv (mul_comm _ _)
      have hprod := hexp_d.fun_mul (hI_deriv s hs0).fun_neg
      exact hprod.hasDerivWithinAt.congr_deriv (by ring)
    · rw [interior_Icc]
      intro s hs
      have hs_Icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      have hIs : 0 ≤ p.totalInfected (y s) :=
        p.totalInfected_nonneg_of_mem_feasibleRegion (hy_feas s hs_Icc.1)
      have hs_lower (j : Fin m) : p.φ / (p.φ + p.vaccRate j) - η ≤ redS (y s) j := by
        have hcoord : |redS (y s) j - redS p.dfePoint j| ≤ ‖y s - p.dfePoint‖ := by
          simpa [Real.norm_eq_abs, redS_apply] using
            PiLp.norm_apply_le (y s - p.dfePoint) (Sum.inl j)
        have hlt := hcoord.trans_lt (hy_ball s hs_Icc)
        rw [abs_lt, redS_dfePoint] at hlt
        linarith
      have hsum_eq : ∑ j : Fin m, p.P j * redI (p.reducedSystemField (y s)) j =
          (p.β * p.ρ * Real.pi * ∑ j : Fin m, p.P j * (p.r j) ^ 2 * redS (y s) j - p.lam) *
            p.totalInfected (y s) := by
        simp only [reducedSystemField_redI, totalInfected_def, mul_add, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [add_comm, sub_eq_add_neg]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum_ge : C * p.totalInfected (y s) ≤
          ∑ j : Fin m, p.P j * redI (p.reducedSystemField (y s)) j := by
        rw [hsum_eq]
        refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ p.lam) hIs
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        have hcoeff : 0 ≤ p.P j * (p.r j) ^ 2 := mul_nonneg (p.P_pos j).le (sq_nonneg _)
        calc p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) - η)
            ≤ p.P j * (p.r j) ^ 2 * redS (y s) j := mul_le_mul_of_nonneg_left (hs_lower j) hcoeff
          _ = p.P j * (p.r j) ^ 2 * redS (y s) j := rfl
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle_T := hanti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  simp only [mul_zero, Real.exp_zero, one_mul, hy0, hIy₀] at hle_T
  have hlower : μ * Real.exp (C * T) ≤ p.totalInfected (y T) := by
    have hmul := mul_le_mul_of_nonneg_left hle_T (Real.exp_pos (C * T)).le
    have hcancel : Real.exp (C * T) * (Real.exp (-C * T) * -p.totalInfected (y T)) =
        -p.totalInfected (y T) := by
      rw [← mul_assoc, ← Real.exp_add, show C * T + -C * T = 0 by ring, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    linarith
  have hupper : p.totalInfected (y T) ≤ 1 := by
    rw [totalInfected_def]
    calc ∑ j : Fin m, p.P j * redI (y T) j ≤ ∑ j : Fin m, p.P j * 1 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (mem_feasibleRegion_iff.mp (hy_feas T hT_pos.le) j).2.2.2.1
              (p.P_pos j).le
      _ = 1 := by simp [p.P_sum]
  have hexp_gt : 2 / μ < Real.exp (C * T) := by
    have harg : Real.log (2 / μ) < C * T := by
      have : C * T = Real.log (2 / μ) + 1 := by
        dsimp only [T]; exact mul_div_cancel₀ _ hC_pos.ne'
      linarith
    calc 2 / μ = Real.exp (Real.log (2 / μ)) := (Real.exp_log (div_pos two_pos hμ_pos)).symm
      _ < Real.exp (C * T) := Real.exp_lt_exp.mpr harg
  have hgt2 : 2 < μ * Real.exp (C * T) := by
    have hmul := mul_lt_mul_of_pos_left hexp_gt hμ_pos
    rwa [mul_div_cancel₀ _ hμ_pos.ne'] at hmul
  linarith

/-- Unconstrained nonlinear Lyapunov instability of `E₀` in `ℝ^{2m}` when `R₀ > 1`
(Theorem 3(2), Section 4.1). -/
theorem not_isLyapunovStable_dfePoint_of_gt_one [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    ¬ ODE.IsLyapunovStable p.reducedSystemField p.dfePoint :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn p.dfePoint_mem_feasibleRegion
    (p.not_isLyapunovStableIn_dfePoint_of_gt_one hR₀)

/-- **Theorem 3 (Section 4.1)**: Local stability and nonlinear instability of the disease-free
equilibrium `E₀` for the reduced system (Eq. (5)):
1. If `R₀ < 1`, then `E₀` is locally asymptotically stable (exponentially attracting within every
   prescribed ball around `E₀`).
2. If `R₀ > 1`, then `E₀` is nonlinearly Lyapunov unstable in `Γ` (and in `ℝ^{2m}`), both in the
   finite-horizon `ODE.IsLyapunovStableIn`/`ODE.IsLyapunovStable` sense and for global forward
   solutions `IsReducedSolution` in `Γ`. -/
theorem theorem2_dfe_local_stability_and_instability [NeZero m] :
    (p.basicReprodNum < 1 →
      ∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → ReducedState m, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (p.reducedSystemField (y t)) (Set.Ici 0) t) →
          ‖y 0 - p.dfePoint‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - p.dfePoint‖ < r ∧
            ‖y t - p.dfePoint‖ ≤ K * Real.exp (-α * t) * ‖y 0 - p.dfePoint‖) ∧
    (1 < p.basicReprodNum →
      ¬ ODE.IsLyapunovStableIn p.reducedSystemField (feasibleRegion m) p.dfePoint ∧
      ¬ ODE.IsLyapunovStable p.reducedSystemField p.dfePoint ∧
      ¬ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : ℝ → ReducedState m,
        y 0 ∈ feasibleRegion m → p.IsReducedSolution y →
        ‖y 0 - p.dfePoint‖ < δ → ∀ t ≥ (0 : ℝ), ‖y t - p.dfePoint‖ < ε) := by
  refine ⟨fun hR₀ r hr ↦ ?_, fun hR₀ ↦ ?_⟩
  · exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
      p.isReducedEquilibrium_dfePoint
      p.hasFDerivAt_reducedSystemField_dfePoint
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff p.dfeJacobian).mpr
        (p.isHurwitzStable_dfeJacobian_of_lt_one hR₀))
  · refine ⟨p.not_isLyapunovStableIn_dfePoint_of_gt_one hR₀,
      p.not_isLyapunovStable_dfePoint_of_gt_one hR₀, fun hstab ↦ ?_⟩
    apply p.not_isLyapunovStableIn_dfePoint_of_gt_one hR₀
    refine ⟨p.isReducedEquilibrium_dfePoint, p.dfePoint_mem_feasibleRegion, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε hε
    refine ⟨δ, hδ, fun T hT y hy_loc hy_feas hy₀ t ht ↦ ?_⟩
    obtain ⟨z, hz0, _, hz_sol, _⟩ := p.existsUnique_reducedSolution_on_Ici hy_feas
    have h_eq : EqOn y z (Icc 0 T) := ODE.eqOn_Icc_of_locallyLipschitzOn
      (p.contDiff_reducedSystemField.contDiffOn.locallyLipschitzOn convex_univ) hy_loc
      ((ODE.isGlobalForwardODESol_iff.mpr
        ⟨hz0, fun _ _ ↦ Set.mem_univ _, fun s hs ↦ (hz_sol s hs).hasDerivWithinAt⟩).restrict_Icc
        hT)
    have hzt := hδ_stab z (hz0 ▸ hy_feas) hz_sol (by rwa [hz0]) t ht.1
    rwa [h_eq ht]

/-! ### 3. Global Asymptotic Stability of `E₀` (Theorem 4, Section 4.1) -/

private lemma tendsto_const_mul_exp_neg_mul_zero {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-a * t)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  simpa [mul_zero] using hexp.const_mul C

/-- **Theorem 4 (Section 4.1)**: If `R₀ < 1` and `λ ≤ φ`, then the disease-free equilibrium `E₀`
is globally asymptotically stable in the feasible region `Γ`: it is locally asymptotically stable
and every trajectory of Eq. (5) starting in `Γ` converges to `E₀` as `t → ∞`. -/
theorem theorem3_dfe_global_asymptotic_stability [NeZero m]
    (hR₀ : p.basicReprodNum < 1) (hlamφ : p.lam ≤ p.φ) :
    (∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ReducedState m, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (p.reducedSystemField (y t)) (Set.Ici 0) t) →
        ‖y 0 - p.dfePoint‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - p.dfePoint‖ < r ∧
          ‖y t - p.dfePoint‖ ≤ K * Real.exp (-α * t) * ‖y 0 - p.dfePoint‖) ∧
    (∀ y : ℝ → ReducedState m, y 0 ∈ feasibleRegion m → p.IsReducedSolution y →
      Filter.Tendsto y Filter.atTop (nhds p.dfePoint)) := by
  refine ⟨p.theorem2_dfe_local_stability_and_instability.1 hR₀, fun y hy₀ hysol ↦ ?_⟩
  have hy_mem : ∀ t ∈ Set.Ici (0 : ℝ), y t ∈ feasibleRegion m :=
    p.isForwardInvariant_feasibleRegion hy₀ hysol
  have hs_upper : ∀ (j : Fin m) {t : ℝ}, 0 ≤ t →
      redS (y t) j - p.φ / (p.φ + p.vaccRate j) ≤
        (redS (y 0) j - p.φ / (p.φ + p.vaccRate j)) * Real.exp (-(p.φ + p.vaccRate j) * t) := by
    intro j t ht
    let sStar := p.φ / (p.φ + p.vaccRate j)
    let a := p.φ + p.vaccRate j
    have ha_ne : p.φ + p.vaccRate j ≠ 0 := (p.φ_add_vaccRate_pos j).ne'
    have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ redS (y u) j - sStar)
          (redS (p.reducedSystemField (y τ)) j) (Set.Ici 0) τ := by
      intro τ hτ
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).hasFDerivAt.comp_hasDerivAt τ
        (hysol τ hτ)).sub_const sStar
      exact h1.hasDerivWithinAt
    have hle : ∀ τ ∈ Set.Ici (0 : ℝ),
        redS (p.reducedSystemField (y τ)) j ≤ -a * (redS (y τ) j - sStar) := by
      intro τ hτ
      have hτ_mem := mem_feasibleRegion_iff.mp (hy_mem τ hτ) j
      have hI_nonneg := p.totalInfected_nonneg_of_mem_feasibleRegion (hy_mem τ hτ)
      have hinf_nonneg : 0 ≤
          redS (y τ) j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected (y τ) := by
        have hc := p.transmissionCoeff_nonneg j; have hs0 := hτ_mem.1
        nlinarith [mul_nonneg hs0 hc]
      have hlam_nonpos : (p.lam - p.φ) * redI (y τ) j ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlamφ) hτ_mem.2.2.1
      have halg : -a * (redS (y τ) j - sStar) = p.φ - a * redS (y τ) j := by
        dsimp [a, sStar]; field_simp [ha_ne]; ring
      rw [reducedSystemField_redS, halg]; dsimp [a]; linarith
    simpa [sub_zero, sStar, a] using
      Dynamics.Semigroup.le_mul_exp_neg_of_hasDerivWithinAt_le hderiv hle ht
  let C : ℝ := p.β * p.ρ * Real.pi * ∑ j : Fin m, p.P j * (p.r j) ^ 2
  have hC_pos : 0 < C := by
    have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
    exact mul_pos (by positivity) (Finset.sum_pos
      (fun j _ ↦ mul_pos (p.P_pos j) (sq_pos_of_pos (p.r_pos j))) Finset.univ_nonempty)
  let gap := p.lam - p.β * p.φ * p.ρ * Real.pi *
    ∑ j : Fin m, p.P j * ((p.r j) ^ 2 / (p.φ + p.vaccRate j))
  have hgap_pos : 0 < gap := by
    have hR := (mul_lt_iff_lt_one_right p.lam_pos).mpr hR₀
    rw [basicReprodNum_def, ← mul_assoc, mul_div_cancel₀ _ p.lam_pos.ne'] at hR
    dsimp [gap]; linarith
  let ε : ℝ := gap / (2 * C)
  have hε : 0 < ε := div_pos hgap_pos (by positivity)
  have hev_s : ∀ᶠ t in Filter.atTop,
      ∀ j : Fin m, redS (y t) j ≤ p.φ / (p.φ + p.vaccRate j) + ε := by
    rw [Filter.eventually_all]
    intro j
    have hlim := tendsto_const_mul_exp_neg_mul_zero (p.φ_add_vaccRate_pos j)
      (redS (y 0) j - p.φ / (p.φ + p.vaccRate j))
    filter_upwards [eventually_ge_atTop (0 : ℝ), (Metric.tendsto_nhds.mp hlim) ε hε] with t ht hd
    rw [Real.dist_eq, sub_zero, abs_lt] at hd
    linarith [hs_upper j ht, hd.2]
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_s
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hT_s : ∀ t ≥ T, ∀ j : Fin m, redS (y t) j ≤ p.φ / (p.φ + p.vaccRate j) + ε :=
    fun t ht ↦ hT₀ t ((le_max_left T₀ 0).trans ht)
  let κ : ℝ := p.lam - p.β * p.ρ * Real.pi *
    ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) + ε)
  have hκ : 0 < κ := by
    have hsum_split :
        p.β * p.ρ * Real.pi *
          ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) + ε) =
        p.β * p.φ * p.ρ * Real.pi *
          ∑ j : Fin m, p.P j * ((p.r j) ^ 2 / (p.φ + p.vaccRate j)) + C * ε := by
      dsimp [C]; simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      · rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    have hCε : C * ε = gap / 2 := by dsimp [ε]; field_simp [hC_pos.ne']
    dsimp [κ]; rw [hsum_split, hCε]; dsimp [gap] at hgap_pos ⊢; linarith
  have hI_deriv : ∀ τ ∈ Set.Ici T,
      HasDerivWithinAt (fun u ↦ p.totalInfected (y u))
        (∑ j : Fin m, p.P j * redI (p.reducedSystemField (y τ)) j) (Set.Ici T) τ := by
    intro τ hτ
    have heq : (fun u ↦ p.totalInfected (y u)) =
        fun u ↦ ∑ j : Fin m, p.P j * redI (y u) j := funext fun u ↦ totalInfected_def p (y u)
    rw [heq]
    refine (HasDerivAt.fun_sum fun j _ ↦ ?_).hasDerivWithinAt
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).hasFDerivAt.comp_hasDerivAt τ
      (hysol τ (hT_nonneg.trans hτ))).const_mul (p.P j)
  have hI_le : ∀ τ ∈ Set.Ici T,
      (∑ j : Fin m, p.P j * redI (p.reducedSystemField (y τ)) j) ≤
        -κ * p.totalInfected (y τ) := by
    intro τ hτ
    have hI0 := p.totalInfected_nonneg_of_mem_feasibleRegion (hy_mem τ (hT_nonneg.trans hτ))
    have hsum_eq : ∑ j : Fin m, p.P j * redI (p.reducedSystemField (y τ)) j =
        -p.lam * p.totalInfected (y τ) +
          (p.β * p.ρ * Real.pi * ∑ j : Fin m, p.P j * (p.r j) ^ 2 * redS (y τ) j) *
            p.totalInfected (y τ) := by
      simp only [reducedSystemField_redI, totalInfected_def, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_bound :
        p.β * p.ρ * Real.pi * ∑ j : Fin m, p.P j * (p.r j) ^ 2 * redS (y τ) j ≤
          p.β * p.ρ * Real.pi *
            ∑ j : Fin m, p.P j * (p.r j) ^ 2 * (p.φ / (p.φ + p.vaccRate j) + ε) := by
      have hβρπ : 0 ≤ p.β * p.ρ * Real.pi := by
        have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos; positivity
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hβρπ
      exact mul_le_mul_of_nonneg_left (hT_s τ hτ j)
        (mul_nonneg (p.P_pos j).le (sq_nonneg _))
    rw [hsum_eq]; dsimp [κ]; nlinarith
  have hI_tendsto : Filter.Tendsto (fun t ↦ p.totalInfected (y t)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_
      (tendsto_const_mul_exp_neg_mul_zero hκ (p.totalInfected (y T) * Real.exp (κ * T)))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact p.totalInfected_nonneg_of_mem_feasibleRegion (hy_mem t ht)
    · filter_upwards [eventually_ge_atTop T] with t ht
      have h1 := Dynamics.Semigroup.le_mul_exp_neg_of_hasDerivWithinAt_le hI_deriv hI_le ht
      have hexp : Real.exp (-κ * (t - T)) = Real.exp (κ * T) * Real.exp (-κ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp] at h1; linarith
  have hi_tendsto : ∀ j : Fin m, Filter.Tendsto (fun t ↦ redI (y t) j) Filter.atTop (nhds 0) := by
    intro j
    have hlim := hI_tendsto.div_const (p.P j)
    rw [zero_div] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (mem_feasibleRegion_iff.mp (hy_mem t ht) j).2.2.1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [le_div_iff₀' (p.P_pos j), totalInfected_def]
      exact Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (p.P_pos k).le (mem_feasibleRegion_iff.mp (hy_mem t ht) k).2.2.1)
        (Finset.mem_univ j)
  have hs_tendsto : ∀ j : Fin m,
      Filter.Tendsto (fun t ↦ redS (y t) j) Filter.atTop (nhds (redS p.dfePoint j)) := by
    intro j
    let d := p.φ + p.vaccRate j
    have hd : 0 < d := p.φ_add_vaccRate_pos j
    let c := d / p.φ
    let x : ℝ → ℝ := fun t ↦ c * redS (y t) j
    let g : ℝ → ℝ := fun t ↦ c * ((p.lam - p.φ) * redI (y t) j -
      redS (y t) j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected (y t))
    have hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (d * (1 - x t) + g t) (Set.Ici 0) t := by
      intro t ht
      refine (((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).hasFDerivAt.comp_hasDerivWithinAt t
        (hysol t ht).hasDerivWithinAt).const_mul c).congr_deriv ?_
      change c * redS (p.reducedSystemField (y t)) j = d * (1 - x t) + g t
      rw [reducedSystemField_redS]; dsimp [x, g, c, d]; field_simp [p.φ_pos.ne']; ring
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have hterm1 : Filter.Tendsto (fun t ↦ (p.lam - p.φ) * redI (y t) j)
          Filter.atTop (nhds 0) := by simpa using (hi_tendsto j).const_mul (p.lam - p.φ)
      have hterm2 : Filter.Tendsto
          (fun t ↦ redS (y t) j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected (y t))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa using hI_tendsto.const_mul (p.β * p.ρ * Real.pi * (p.r j) ^ 2))
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hmem := mem_feasibleRegion_iff.mp (hy_mem t ht) j
        have hI0 := p.totalInfected_nonneg_of_mem_feasibleRegion (hy_mem t ht)
        have hc := p.transmissionCoeff_nonneg j
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          have hs0 := hmem.1; nlinarith [mul_nonneg hs0 hc])]
        have hle1 : redS (y t) j * (p.β * p.ρ * Real.pi * (p.r j) ^ 2) ≤
            1 * (p.β * p.ρ * Real.pi * (p.r j) ^ 2) := mul_le_mul_of_nonneg_right hmem.2.1 hc
        nlinarith [mul_le_mul_of_nonneg_right hle1 hI0]
      simpa [g] using (hterm1.sub hterm2).const_mul c
    have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 1) :=
      Dynamics.Semigroup.tendsto_one_of_hasDerivWithinAt_linear_perturbed hd hx_deriv hg_tendsto
    have hmul := hx_tendsto.const_mul (p.φ / d)
    have hfun : (fun t ↦ (p.φ / d) * x t) = fun t ↦ redS (y t) j := by
      ext t; dsimp [x, c]; field_simp [p.φ_pos.ne', hd.ne']
    rwa [hfun, mul_one, ← redS_dfePoint p j] at hmul
  let e2 : ((Fin m ⊕ Fin m) → ℝ) ≃L[ℝ] ReducedState m :=
    (WithLp.linearEquiv 2 ℝ ((Fin m ⊕ Fin m) → ℝ)).toContinuousLinearEquiv.symm
  have hpi : Filter.Tendsto (fun t ↦ fun idx : Fin m ⊕ Fin m ↦ y t idx) Filter.atTop
      (nhds fun idx : Fin m ⊕ Fin m ↦ p.dfePoint idx) := by
    rw [tendsto_pi_nhds]
    intro idx
    rcases idx with j | j
    · exact hs_tendsto j
    · have hj := hi_tendsto j
      rwa [← redI_dfePoint p j] at hj
  have hcomp := e2.continuous.continuousAt.tendsto.comp hpi
  have heq_y : (⇑e2 ∘ fun t idx ↦ y t idx) = y := funext fun _ ↦ rfl
  have heq_pt : e2 (fun idx ↦ p.dfePoint idx) = p.dfePoint := rfl
  rwa [heq_y, heq_pt] at hcomp

end ModelParams

open ModelParams

/-- **Counterexample to the intermediate claim in the proof of Theorem 4 (`arXiv:1902.06393v1`,
Section 4.1)**: even when `R₀ < 1` and `λ ≤ φ`, a trajectory `y` in `Γ` starting with
`s(r, 0) > φ / (φ + θ(r))` violates both `s(r, t) ≤ φ / (φ + θ(r))` and `L'(t) ≤ 0` at `t = 0`. -/
theorem theorem3_proof_step_counterexample :
    ∃ (p : ModelParams 2) (y : ℝ → ReducedState 2),
      p.basicReprodNum < 1 ∧ p.lam ≤ p.φ ∧
      y 0 ∈ feasibleRegion 2 ∧ p.IsReducedSolution y ∧
      (∀ j : Fin 2, p.φ / (p.φ + p.vaccRate j) < redS (y 0) j) ∧
      0 < ∑ j : Fin 2, p.P j * redI (p.reducedSystemField (y 0)) j := by
  let p : ModelParams 2 :=
    { r := ![1, 2]
      P := ![1 / 2, 1 / 2]
      β := 7 / 50
      lam := 1
      φ := 1
      ρ := 1
      θ₀ := 9 / 10
      α := 0
      r_pos := fun j ↦ by fin_cases j <;> norm_num
      P_pos := fun j ↦ by fin_cases j <;> norm_num
      P_sum := by simp [Fin.sum_univ_two]; norm_num
      β_pos := by norm_num
      lam_pos := by norm_num
      φ_pos := by norm_num
      ρ_pos := by norm_num
      θ₀_pos := by norm_num
      θ₀_lt_one := by norm_num }
  have hvacc (j : Fin 2) : p.vaccRate j = 9 / 20 := by
    rw [ModelParams.vaccRate_def]
    simp only [p, Real.rpow_zero, mul_one, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases j <;> norm_num
  have hR₀ : p.basicReprodNum < 1 := by
    rw [ModelParams.basicReprodNum_def]
    simp only [Fin.sum_univ_two, hvacc]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith
  let y₀ : ReducedState 2 := mkReducedState (fun _ ↦ 99 / 100) (fun _ ↦ 1 / 100)
  have hy₀ : y₀ ∈ feasibleRegion 2 := by
    rw [mem_feasibleRegion_iff]
    intro j
    simp only [y₀, redS_mkReducedState, redI_mkReducedState]
    norm_num
  obtain ⟨y, hy0, _, hy_sol, _⟩ := p.existsUnique_reducedSolution_on_Ici hy₀
  refine ⟨p, y, hR₀, by simp [p], hy0 ▸ hy₀, hy_sol, fun j ↦ ?_, ?_⟩
  · rw [hy0, hvacc j]
    simp only [y₀, redS_mkReducedState, p]
    norm_num
  · rw [hy0]
    have hI : p.totalInfected y₀ = 1 / 100 := by
      rw [totalInfected_def]
      simp only [y₀, redI_mkReducedState, Fin.sum_univ_two, p,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    simp only [reducedSystemField_redI, hI, Fin.sum_univ_two, y₀, redS_mkReducedState,
      redI_mkReducedState, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    ring_nf
    linarith

end

end Papers.arxiv_1902_06393
