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

public import Papers.arxiv_1908_06720.BlockAlgebra

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Iteration Analysis of the Quantum Interior-Point Method

Formalization of the Newton linear system (`eq:Newton system`, `main.tex:308-327`), Monteiro–
Tsuchiya existence and uniqueness, commutative rescaling, Claims 2 and 4 (`main.tex:532-559`),
Lemmas 2, 3, 4, and 5 (`main.tex:563-683`), and Theorem 4 (`thm:main`, informal `main.tex:396-407`
and formal `main.tex:485-497`) from Kerenidis, Prakash, and Szilágyi, *Quantum algorithms for
Second-Order Cone Programming and Support Vector Machines* (`arXiv:1908.06720`).

## Main definitions

* `SOCP.IsNewtonSolution`: exact solution `(Δx, Δy, Δs)` of the linearized KKT Newton system
  `eq:Newton system`.
* `scaledX`, `scaledS`, `scaledDx`, `scaledDs`: commutatively rescaled iterates and increments.
* `newtonTheta`: Monteiro–Tsuchiya increment-bound parameter `Θ(η, σ, r)`.
* `qipmEta`, `qipmChi`, `qipmXi`, `qipmSigma`: standing QIPM constants `η = χ = 0.01`,
  `ξ = 0.001`, and `σ(r) = 1 - χ / √r`.

## Main results

* `newton_system_exists_unique`: self-contained proof of Monteiro–Tsuchiya Theorem 1 (existence
  and uniqueness of the Newton direction under `d(x, s, ν) ≤ η ν` with `η < 1/3` and full row
  rank of `A`).
* `claim2_preserved_under_scaling`, `scaled_error_bounds`, `claim4_dss_expression`.
* `lemma2_bounds_for_increment`, `lemma3_strict_feasibility`.
* `lemma4_central_path_sigma`, `lemma4_central_path_actual_gap`,
  `lemma4_central_path_alpha_interval`, and `lemma5_duality_gap_decrease`.
* `theorem4_per_iteration_correctness` and `theorem4_informal_per_iteration`.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace

/-- Exact solution `(Δx, Δy, Δs)` of the SOCP Newton system (`eq:Newton system`,
`main.tex:308-327`) at `(x, y, s)` with target centering `σ μ`. -/
@[expose] def SOCP.IsNewtonSolution {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m)
    (x : BlockSpace k) (y : EuclideanSpace ℝ (Fin m)) (s : BlockSpace k) (σ μ : ℝ)
    (dx : BlockSpace k) (dy : EuclideanSpace ℝ (Fin m)) (ds : BlockSpace k) : Prop :=
  Matrix.toEuclideanLin P.A dx = P.b - Matrix.toEuclideanLin P.A x ∧
  Matrix.toEuclideanLin P.A.transpose dy + ds =
    P.c - s - Matrix.toEuclideanLin P.A.transpose y ∧
  Matrix.toEuclideanLin (blockArw s) dx + Matrix.toEuclideanLin (blockArw x) ds =
    (σ * μ) • blockUnit k - blockMul x s

/-- Monteiro–Tsuchiya increment-bound constant
`Θ(η, σ, r) = 2 √(η² / 2 + (1 - σ)² r) / (1 - 3 η)` (`main.tex:570`). -/
@[expose] noncomputable def newtonTheta (η σ : ℝ) (r : ℕ) : ℝ :=
  2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ)) / (1 - 3 * η)

/-- Rescaled primal iterate `x' = T_{x⁻¹} x` (`main.tex:511`). -/
@[expose] noncomputable def scaledX {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) : BlockSpace k :=
  Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) x

/-- Rescaled dual slack `s' = μ⁻¹ T_x s` (`main.tex:511`). -/
@[expose] noncomputable def scaledS {r : ℕ} {k : Fin r → ℕ}
    (x s : BlockSpace k) (μ : ℝ) : BlockSpace k :=
  μ⁻¹ • Matrix.toEuclideanLin (blockSqrtQuadRep x) s

/-- Rescaled primal increment `Δx' = T_{x⁻¹} Δx` (`main.tex:516`). -/
@[expose] noncomputable def scaledDx {r : ℕ} {k : Fin r → ℕ}
    (x dx : BlockSpace k) : BlockSpace k :=
  Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) dx

/-- Rescaled dual slack increment `Δs' = μ⁻¹ T_x Δs` (`main.tex:516`). -/
@[expose] noncomputable def scaledDs {r : ℕ} {k : Fin r → ℕ}
    (x ds : BlockSpace k) (μ : ℝ) : BlockSpace k :=
  μ⁻¹ • Matrix.toEuclideanLin (blockSqrtQuadRep x) ds

/-- Central-path neighborhood parameter `η = 0.01` (`main.tex:486`). -/
@[expose] noncomputable def qipmEta : ℝ := 1 / 100

/-- Step-size parameter `χ = 0.01` (`main.tex:486`). -/
@[expose] noncomputable def qipmChi : ℝ := 1 / 100

/-- Scaled increment error budget `ξ = 0.001` (`main.tex:486`). -/
@[expose] noncomputable def qipmXi : ℝ := 1 / 1000

/-- Target duality-gap reduction factor `σ(r) = 1 - χ / √r` (`main.tex:530`). -/
@[expose] noncomputable def qipmSigma (r : ℕ) : ℝ := 1 - qipmChi / Real.sqrt (r : ℝ)

theorem scaledS_eq {r : ℕ} {k : Fin r → ℕ} (x s : BlockSpace k) (μ : ℝ) :
    scaledS x s μ = μ⁻¹ • Matrix.toEuclideanLin (blockSqrtQuadRep x) s := rfl

theorem scaledDx_eq {r : ℕ} {k : Fin r → ℕ} (x dx : BlockSpace k) :
    scaledDx x dx = Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) dx := rfl

theorem scaledDs_eq {r : ℕ} {k : Fin r → ℕ} (x ds : BlockSpace k) (μ : ℝ) :
    scaledDs x ds μ = μ⁻¹ • Matrix.toEuclideanLin (blockSqrtQuadRep x) ds := rfl

theorem qipmEta_eq : qipmEta = 1 / 100 := rfl

theorem qipmChi_eq : qipmChi = 1 / 100 := rfl

theorem qipmXi_eq : qipmXi = 1 / 1000 := rfl

theorem qipmSigma_eq (r : ℕ) : qipmSigma r = 1 - qipmChi / Real.sqrt (r : ℝ) := rfl

theorem scaledX_eq_unit {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) : scaledX x = blockUnit k :=
  blockSqrtQuadRep_apply_inv_self hx

theorem unscale_scaledDx {r : ℕ} {k : Fin r → ℕ} {x dx : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    Matrix.toEuclideanLin (blockSqrtQuadRep x) (scaledDx x dx) = dx := by
  unfold scaledDx
  rw [← toEuclideanLin_mul, blockSqrtQuadRep_mul_inv hx, toEuclideanLin_one]

theorem unscale_scaledDs {r : ℕ} {k : Fin r → ℕ} {x ds : BlockSpace k} {μ : ℝ} (hμ : μ ≠ 0)
    (hx : x ∈ productLorentzConeInterior k) :
    μ • Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) (scaledDs x ds μ) = ds := by
  unfold scaledDs
  rw [map_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul, ← toEuclideanLin_mul,
    blockSqrtQuadRep_inv_mul hx, toEuclideanLin_one]

/-! ### Newton System Existence and Uniqueness (Monteiro–Tsuchiya Theorem 1) -/

/-- Existence and uniqueness of the Newton system solution (`main.tex:397, 486, 498`) under strict
feasibility, `d(x, s, ν) ≤ η ν` with `η < 1 / 3`, and full row rank of `A`. -/
theorem newton_system_exists_unique {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m)
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k)
    {η ν : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 3) (hν : 0 < ν)
    (hd : centralPathDist x s ν ≤ η * ν)
    (hA : Function.Injective (Matrix.toEuclideanLin P.A.transpose)) (σ μ : ℝ) :
    ∃! sol : BlockSpace k × EuclideanSpace ℝ (Fin m) × BlockSpace k,
      P.IsNewtonSolution x y s σ μ sol.1 sol.2.1 sol.2.2 := by
  let L : (BlockSpace k × EuclideanSpace ℝ (Fin m) × BlockSpace k) →ₗ[ℝ]
      (BlockSpace k × EuclideanSpace ℝ (Fin m) × BlockSpace k) :=
    { toFun := fun p ↦
        (Matrix.toEuclideanLin P.A.transpose p.2.1 + p.2.2,
          Matrix.toEuclideanLin P.A p.1,
          Matrix.toEuclideanLin (blockArw s) p.1 + Matrix.toEuclideanLin (blockArw x) p.2.2)
      map_add' := fun ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ↦
        Prod.ext
          (by change Matrix.toEuclideanLin P.A.transpose (p2 + q2) + (p3 + q3) =
                (Matrix.toEuclideanLin P.A.transpose p2 + p3) +
                  (Matrix.toEuclideanLin P.A.transpose q2 + q3)
              rw [map_add]; abel)
          (Prod.ext
            (by change Matrix.toEuclideanLin P.A (p1 + q1) =
                  Matrix.toEuclideanLin P.A p1 + Matrix.toEuclideanLin P.A q1
                rw [map_add])
            (by change Matrix.toEuclideanLin (blockArw s) (p1 + q1) +
                  Matrix.toEuclideanLin (blockArw x) (p3 + q3) =
                  (Matrix.toEuclideanLin (blockArw s) p1 + Matrix.toEuclideanLin (blockArw x) p3) +
                  (Matrix.toEuclideanLin (blockArw s) q1 + Matrix.toEuclideanLin (blockArw x) q3)
                rw [map_add, map_add]; abel))
      map_smul' := fun c ⟨p1, p2, p3⟩ ↦
        Prod.ext
          (by change Matrix.toEuclideanLin P.A.transpose (c • p2) + c • p3 =
                c • (Matrix.toEuclideanLin P.A.transpose p2 + p3)
              rw [map_smul, smul_add])
          (Prod.ext
            (by change Matrix.toEuclideanLin P.A (c • p1) = c • Matrix.toEuclideanLin P.A p1
                rw [map_smul])
            (by change Matrix.toEuclideanLin (blockArw s) (c • p1) +
                  Matrix.toEuclideanLin (blockArw x) (c • p3) =
                  c • (Matrix.toEuclideanLin (blockArw s) p1 +
                    Matrix.toEuclideanLin (blockArw x) p3)
                rw [map_smul, map_smul, smul_add])) }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dx, dy, ds⟩ h0
    have h1 : Matrix.toEuclideanLin P.A.transpose dy + ds = 0 := congrArg Prod.fst h0
    have h2 : Matrix.toEuclideanLin P.A dx = 0 := congrArg (fun p ↦ p.2.1) h0
    have h3 : Matrix.toEuclideanLin (blockArw s) dx +
        Matrix.toEuclideanLin (blockArw x) ds = 0 := congrArg (fun p ↦ p.2.2) h0
    have horth : ⟪dx, ds⟫ = 0 := by
      have hds : ds = -Matrix.toEuclideanLin P.A.transpose dy := eq_neg_of_add_eq_zero_right h1
      rw [hds, inner_neg_right, real_inner_comm, inner_toEuclideanLin_transpose, h2,
        inner_zero_right, neg_zero]
    set dx' := Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) dx
    set ds' := Matrix.toEuclideanLin (blockSqrtQuadRep x) ds
    have horth' : ⟪dx', ds'⟫ = 0 := by
      rw [real_inner_comm, inner_blockSqrtQuadRep]
      change ⟪ds, Matrix.toEuclideanLin (blockSqrtQuadRep x)
        (Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) dx)⟫ = 0
      rw [← toEuclideanLin_mul, blockSqrtQuadRep_mul_inv hx, toEuclideanLin_one,
        real_inner_comm, horth]
    have hR : Matrix.toEuclideanLin (blockRxs x s) dx' + ds' = 0 := by
      have hmul := congrArg (Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹)) h3
      rw [map_zero, map_add] at hmul
      have hterm1 : Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹)
          (Matrix.toEuclideanLin (blockArw s) dx) =
          Matrix.toEuclideanLin (blockRxs x s) dx' := by
        have hdx_eq : dx = Matrix.toEuclideanLin (blockSqrtQuadRep x) dx' := by
          dsimp only [dx']
          rw [← toEuclideanLin_mul, blockSqrtQuadRep_mul_inv hx, toEuclideanLin_one]
        conv_lhs => rw [hdx_eq]
        rw [blockRxs_eq, ← toEuclideanLin_mul, ← toEuclideanLin_mul, ← toEuclideanLin_mul,
          Matrix.mul_assoc, Matrix.mul_assoc]
      have hterm2 : Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹)
          (Matrix.toEuclideanLin (blockArw x) ds) = ds' := by
        rw [← toEuclideanLin_mul, Matrix.mul_assoc, blockArw_inv_mul_self hx, Matrix.mul_one]
      rwa [hterm1, hterm2] at hmul
    have hds'_eq : ds' = -Matrix.toEuclideanLin (blockRxs x s) dx' :=
      eq_neg_of_add_eq_zero_right hR
    have hinner_R : ⟪dx', Matrix.toEuclideanLin (blockRxs x s) dx'⟫ = 0 := by
      rw [hds'_eq, inner_neg_right, neg_eq_zero] at horth'
      exact horth'
    have hbound := claim3_Rxs_bound hx hη0 (le_of_lt hν) hd
    have hdiff : Matrix.toEuclideanLin (blockRxs x s) dx' =
        ν • dx' + Matrix.toEuclideanLin (blockRxs x s - ν • 1) dx' := by
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, map_smul Matrix.toEuclideanLin,
        LinearMap.smul_apply, toEuclideanLin_one]
      abel
    have hpos : ν * (1 - 3 * η) * ‖dx'‖ ^ 2 ≤ 0 := by
      have hcs := abs_real_inner_le_norm dx' (Matrix.toEuclideanLin (blockRxs x s - ν • 1) dx')
      have hnorm_le := norm_toEuclideanLin_le (blockRxs x s - ν • 1) dx'
      have hge : -(3 * η * ν * ‖dx'‖ ^ 2) ≤
          ⟪dx', Matrix.toEuclideanLin (blockRxs x s - ν • 1) dx'⟫ := by
        have h1 : ‖Matrix.toEuclideanLin (blockRxs x s - ν • 1) dx'‖ ≤ 3 * η * ν * ‖dx'‖ :=
          hnorm_le.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
        have h2 : |⟪dx', Matrix.toEuclideanLin (blockRxs x s - ν • 1) dx'⟫| ≤
            3 * η * ν * ‖dx'‖ ^ 2 := by
          calc |⟪dx', Matrix.toEuclideanLin (blockRxs x s - ν • 1) dx'⟫|
              ≤ ‖dx'‖ * ‖Matrix.toEuclideanLin (blockRxs x s - ν • 1) dx'‖ := hcs
            _ ≤ ‖dx'‖ * (3 * η * ν * ‖dx'‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = 3 * η * ν * ‖dx'‖ ^ 2 := by ring
        linarith [(abs_le.mp h2).1]
      rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner_R
      linarith
    have hdx'0 : dx' = 0 := by
      have hcoeff : 0 < ν * (1 - 3 * η) := mul_pos hν (by linarith)
      have hsq0 : ‖dx'‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have hdx0 : dx = 0 := by
      have := congrArg (Matrix.toEuclideanLin (blockSqrtQuadRep x)) hdx'0
      dsimp only [dx'] at this
      rwa [← toEuclideanLin_mul, blockSqrtQuadRep_mul_inv hx, toEuclideanLin_one, map_zero] at this
    have hds'0 : ds' = 0 := by rw [hds'_eq, hdx'0, map_zero, neg_zero]
    have hds0 : ds = 0 := by
      have := congrArg (Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x))) hds'0
      dsimp only [ds'] at this
      rwa [← toEuclideanLin_mul, blockSqrtQuadRep_inv_mul hx, toEuclideanLin_one, map_zero] at this
    have hdy0 : dy = 0 := by
      rw [hds0, add_zero] at h1
      exact hA (by rwa [map_zero])
    exact Prod.ext hdx0 (Prod.ext hdy0 hds0)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  let rhs : BlockSpace k × EuclideanSpace ℝ (Fin m) × BlockSpace k :=
    (P.c - s - Matrix.toEuclideanLin P.A.transpose y,
      P.b - Matrix.toEuclideanLin P.A x,
      (σ * μ) • blockUnit k - blockMul x s)
  rcases hsurj rhs with ⟨sol, hsol⟩
  refine ⟨sol, ?_, ?_⟩
  · exact ⟨congrArg (fun p ↦ p.2.1) hsol, congrArg Prod.fst hsol, congrArg (fun p ↦ p.2.2) hsol⟩
  · intro sol' hsol'
    apply hinj
    rw [hsol]
    exact Prod.ext hsol'.2.1 (Prod.ext hsol'.1 hsol'.2.2)

/-! ### Rescaling, Claim 2, Scaled Error Bounds, and Claim 4 -/

/-- **Claim 2** (`claim:stuff preserved under scaling`, `main.tex:532-539`):
1. `dualityGap x' s' = 1`.
2. `d(x, s, μ) ≤ η μ ↔ ‖s' - e‖_F ≤ η` (for `μ = dualityGap x s > 0`).
3. `d(x, s, μ σ) = μ d(x', s', σ)` for all `σ`. -/
theorem claim2_preserved_under_scaling {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    {x s : BlockSpace k} (hx : x ∈ productLorentzConeInterior k)
    (hs : s ∈ productLorentzConeInterior k) (η : ℝ) :
    let μ := dualityGap x s
    dualityGap (scaledX x) (scaledS x s μ) = 1 ∧
    (centralPathDist x s μ ≤ η * μ ↔ blockFrobNorm (scaledS x s μ - blockUnit k) ≤ η) ∧
    (∀ σ : ℝ, centralPathDist x s (μ * σ) = μ * centralPathDist (scaledX x) (scaledS x s μ) σ) := by
  intro μ
  have hμ : 0 < μ := dualityGap_pos hr hx hs
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
  have hxs' : ⟪scaledX x, scaledS x s μ⟫ = (r : ℝ) := by
    rw [scaledX_eq_unit hx, scaledS, real_inner_smul_right, ← inner_blockSqrtQuadRep]
    have hTe : Matrix.toEuclideanLin (blockSqrtQuadRep x) (blockUnit k) = x := by
      apply blockSpace_ext; intro i
      rw [block_blockSqrtQuadRep_apply, block_blockUnit,
        sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior (hx i))]
    rw [hTe]
    have hgap : ⟪x, s⟫ = (r : ℝ) * μ := by dsimp only [μ]; rw [dualityGap_eq]; field_simp [hrne]
    rw [hgap]; field_simp [ne_of_gt hμ]
  have hdist : ∀ σ : ℝ, centralPathDist x s (μ * σ) =
      μ * blockFrobNorm (scaledS x s μ - σ • blockUnit k) := by
    intro σ
    rw [centralPathDist_eq, scaledS_eq]
    have heq : Matrix.toEuclideanLin (blockSqrtQuadRep x) s - (μ * σ) • blockUnit k =
        μ • (μ⁻¹ • Matrix.toEuclideanLin (blockSqrtQuadRep x) s - σ • blockUnit k) := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hμ), one_smul]
    rw [heq, blockFrobNorm_smul, abs_of_pos hμ]
  refine ⟨?_, ?_, ?_⟩
  · rw [dualityGap_eq, hxs', div_self hrne]
  · have h1 := hdist 1
    rw [mul_one, one_smul] at h1
    rw [h1, mul_comm η μ]
    exact mul_le_mul_iff_right₀ hμ
  · intro σ
    rw [hdist σ]
    congr 1
    rw [centralPathDist_eq, scaledX_eq_unit hx, blockSqrtQuadRep_unit, toEuclideanLin_one]

/-- Translation of unscaled Frobenius error bounds (`main.tex:488-489`) to scaled increment error
bounds `‖Δx' - Δx̄'‖_F ≤ ξ` and `‖Δs' - Δs̄'‖_F ≤ ξ` (`main.tex:520-528`). -/
theorem scaled_error_bounds {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    {x s dx dxHat ds dsHat : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) (hs : s ∈ productLorentzConeInterior k)
    {η ξ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hd : centralPathDist x s (dualityGap x s) ≤ η * dualityGap x s)
    (hdx : blockFrobNorm (dx - dxHat) ≤ ξ / matOpNorm (blockSqrtQuadRep (blockInv x)))
    (hds : blockFrobNorm (ds - dsHat) ≤ ξ / (2 * matOpNorm (blockSqrtQuadRep (blockInv s)))) :
    let μ := dualityGap x s
    blockFrobNorm (scaledDx x dx - scaledDx x dxHat) ≤ ξ ∧
    blockFrobNorm (scaledDs x ds μ - scaledDs x dsHat μ) ≤ ξ := by
  intro μ
  have hμ : 0 < μ := dualityGap_pos hr hx hs
  have hTxinv_pos : 0 < matOpNorm (blockSqrtQuadRep (blockInv x)) := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hx), blockSpecNorm_blockInv hr hx]
    exact inv_pos.mpr ((mem_productLorentzConeInterior_iff_blockMinEig_pos hr x).mp hx)
  have hTsinv_pos : 0 < matOpNorm (blockSqrtQuadRep (blockInv s)) := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hs), blockSpecNorm_blockInv hr hs]
    exact inv_pos.mpr ((mem_productLorentzConeInterior_iff_blockMinEig_pos hr s).mp hs)
  constructor
  · unfold scaledDx
    rw [← map_sub]
    calc blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) (dx - dxHat))
        ≤ matOpNorm (blockSqrtQuadRep (blockInv x)) * blockFrobNorm (dx - dxHat) :=
          blockFrobNorm_toEuclideanLin_le _ _
      _ ≤ matOpNorm (blockSqrtQuadRep (blockInv x)) *
            (ξ / matOpNorm (blockSqrtQuadRep (blockInv x))) :=
          mul_le_mul_of_nonneg_left hdx (le_of_lt hTxinv_pos)
      _ = ξ := mul_div_cancel₀ ξ (ne_of_gt hTxinv_pos)
  · unfold scaledDs
    rw [← smul_sub, ← map_sub, blockFrobNorm_smul, abs_of_pos (inv_pos.mpr hμ)]
    have hL1 := (lemma1_central_path_properties hx hs μ).2.2 hr η hη0 hd
    have hnorm_x : μ⁻¹ * matOpNorm (blockSqrtQuadRep x) ≤
        2 * matOpNorm (blockSqrtQuadRep (blockInv s)) := by
      rw [matOpNorm_blockSqrtQuadRep hx, matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hs)]
      have hsc : blockSpecNorm (μ⁻¹ • x) = μ⁻¹ * blockSpecNorm x := by
        rw [blockSpecNorm_smul, abs_of_pos (inv_pos.mpr hμ)]
      rw [← hsc]
      have h2 : (1 + η) * blockSpecNorm (blockInv s) ≤ 2 * blockSpecNorm (blockInv s) :=
        mul_le_mul_of_nonneg_right (by linarith) (blockSpecNorm_nonneg _)
      exact hL1.trans h2
    calc μ⁻¹ * blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep x) (ds - dsHat))
        ≤ μ⁻¹ * (matOpNorm (blockSqrtQuadRep x) * blockFrobNorm (ds - dsHat)) :=
          mul_le_mul_of_nonneg_left (blockFrobNorm_toEuclideanLin_le _ _)
            (inv_nonneg.mpr (le_of_lt hμ))
      _ = (μ⁻¹ * matOpNorm (blockSqrtQuadRep x)) * blockFrobNorm (ds - dsHat) := by ring
      _ ≤ (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) * blockFrobNorm (ds - dsHat) :=
          mul_le_mul_of_nonneg_right hnorm_x (blockFrobNorm_nonneg _)
      _ ≤ (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) *
            (ξ / (2 * matOpNorm (blockSqrtQuadRep (blockInv s)))) :=
          mul_le_mul_of_nonneg_left hds (mul_nonneg (by norm_num) (le_of_lt hTsinv_pos))
      _ = ξ := mul_div_cancel₀ ξ (mul_ne_zero two_ne_zero (ne_of_gt hTsinv_pos))

/-- **Claim 4** (`claim:dss expression`, `main.tex:554-559`):
`Δs' = σ e - s' - μ⁻¹ R_{xs} Δx'`. -/
theorem claim4_dss_expression {r m : ℕ} {k : Fin r → ℕ} {P : SOCP k m}
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds : BlockSpace k} {σ μ : ℝ}
    (hx : x ∈ productLorentzConeInterior k) (hμ : μ ≠ 0)
    (hsol : P.IsNewtonSolution x y s σ μ dx dy ds) :
    scaledDs x ds μ =
      σ • blockUnit k - scaledS x s μ -
        μ⁻¹ • Matrix.toEuclideanLin (blockRxs x s) (scaledDx x dx) := by
  have h3 := hsol.2.2
  have hmul := congrArg
    (fun v ↦ μ⁻¹ • Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹) v) h3
  have hinv_arw : (blockArw x)⁻¹ * blockArw x = 1 := blockArw_inv_mul_self hx
  have hterm1 : Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹)
      (Matrix.toEuclideanLin (blockArw s) dx) =
      Matrix.toEuclideanLin (blockRxs x s) (scaledDx x dx) := by
    conv_lhs => rw [← unscale_scaledDx (dx := dx) hx]
    rw [blockRxs_eq, ← toEuclideanLin_mul, ← toEuclideanLin_mul]
  have hterm2 : Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹)
      (Matrix.toEuclideanLin (blockArw x) ds) =
      Matrix.toEuclideanLin (blockSqrtQuadRep x) ds := by
    rw [← toEuclideanLin_mul, Matrix.mul_assoc, hinv_arw, Matrix.mul_one]
  have hArw_inv_e : Matrix.toEuclideanLin (blockArw x)⁻¹ (blockUnit k) = blockInv x := by
    have h1 : Matrix.toEuclideanLin (blockArw x) (blockInv x) = blockUnit k := by
      rw [blockArw_toEuclideanLin, blockMul_inv_self hx]
    rw [← h1, ← toEuclideanLin_mul, hinv_arw, toEuclideanLin_one]
  have hrhs1 : Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹) (blockUnit k) =
      blockUnit k := by
    rw [toEuclideanLin_mul, hArw_inv_e, blockSqrtQuadRep_apply_self_inv hx]
  have hrhs2 : Matrix.toEuclideanLin (blockSqrtQuadRep x * (blockArw x)⁻¹) (blockMul x s) =
      Matrix.toEuclideanLin (blockSqrtQuadRep x) s := by
    rw [← blockArw_toEuclideanLin, ← toEuclideanLin_mul, Matrix.mul_assoc, hinv_arw, Matrix.mul_one]
  simp only [map_add, map_sub, map_smul, hterm1, hterm2, hrhs1, hrhs2, smul_add, smul_sub,
    smul_smul] at hmul
  have hcancel : μ⁻¹ * (σ * μ) = σ := by field_simp [hμ]
  rw [hcancel] at hmul
  unfold scaledDs scaledS
  exact eq_sub_of_add_eq' hmul

/-! ### Lemma 2 (Increment Bounds) and Lemma 3 (Strict Feasibility) -/

/-- **Lemma 2** (`lemma:bounds for increment`, `main.tex:563-572`):
`‖Δx'‖_F ≤ Θ / √2` and `‖Δs'‖_F ≤ Θ √2`. -/
theorem lemma2_bounds_for_increment {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {P : SOCP k m}
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds : BlockSpace k} {η σ : ℝ}
    (hfeas : P.IsStrictlyFeasible x y s) (hη0 : 0 ≤ η) (hη : η < 1 / 3)
    (hd : centralPathDist x s (dualityGap x s) ≤ η * dualityGap x s)
    (hsol : P.IsNewtonSolution x y s σ (dualityGap x s) dx dy ds) :
    let μ := dualityGap x s
    blockFrobNorm (scaledDx x dx) ≤ newtonTheta η σ r / Real.sqrt 2 ∧
    blockFrobNorm (scaledDs x ds μ) ≤ newtonTheta η σ r * Real.sqrt 2 := by
  intro μ
  have hx : x ∈ productLorentzConeInterior k := hfeas.2.1
  have hs : s ∈ productLorentzConeInterior k := hfeas.2.2
  have hμ : 0 < μ := dualityGap_pos hr hx hs
  have horth_orig : ⟪dx, ds⟫ = 0 := by
    have hAdx : Matrix.toEuclideanLin P.A dx = 0 := by rw [hsol.1, hfeas.1.1.1, sub_self]
    have hds : ds = -Matrix.toEuclideanLin P.A.transpose dy := by
      have h2 := hsol.2.1
      rw [← hfeas.1.2.1] at h2
      have h0 : Matrix.toEuclideanLin P.A.transpose dy + ds = 0 := by
        rw [h2]; abel
      exact eq_neg_of_add_eq_zero_right h0
    rw [hds, inner_neg_right, real_inner_comm, inner_toEuclideanLin_transpose, hAdx,
      inner_zero_right, neg_zero]
  have horth : ⟪scaledDx x dx, scaledDs x ds μ⟫ = 0 := by
    unfold scaledDx scaledDs
    rw [real_inner_smul_right, real_inner_comm, inner_blockSqrtQuadRep]
    change μ⁻¹ * ⟪ds, Matrix.toEuclideanLin (blockSqrtQuadRep x)
      (Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) dx)⟫ = 0
    rw [← toEuclideanLin_mul, blockSqrtQuadRep_mul_inv hx, toEuclideanLin_one,
      real_inner_comm, horth_orig, mul_zero]
  have horth' : ⟪scaledDs x ds μ, scaledDx x dx⟫ = 0 := by
    rw [real_inner_comm]; exact horth
  have hsum_sq : blockFrobNorm (scaledDx x dx + scaledDs x ds μ) ^ 2 =
      blockFrobNorm (scaledDx x dx) ^ 2 + blockFrobNorm (scaledDs x ds μ) ^ 2 := by
    simp only [blockFrobNorm_eq_sqrt_two_mul_norm, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, horth, horth']
    ring
  have hdx_le_sum : blockFrobNorm (scaledDx x dx) ≤
      blockFrobNorm (scaledDx x dx + scaledDs x ds μ) := by
    have hsq : blockFrobNorm (scaledDx x dx) ^ 2 ≤
        blockFrobNorm (scaledDx x dx + scaledDs x ds μ) ^ 2 := by
      rw [hsum_sq]; linarith [sq_nonneg (blockFrobNorm (scaledDs x ds μ))]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (blockFrobNorm_nonneg _), abs_of_nonneg (blockFrobNorm_nonneg _)] at habs
  have hds_le_sum : blockFrobNorm (scaledDs x ds μ) ≤
      blockFrobNorm (scaledDx x dx + scaledDs x ds μ) := by
    have hsq : blockFrobNorm (scaledDs x ds μ) ^ 2 ≤
        blockFrobNorm (scaledDx x dx + scaledDs x ds μ) ^ 2 := by
      rw [hsum_sq]; linarith [sq_nonneg (blockFrobNorm (scaledDx x dx))]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (blockFrobNorm_nonneg _), abs_of_nonneg (blockFrobNorm_nonneg _)] at habs
  have hclaim4 := claim4_dss_expression hx (ne_of_gt hμ) hsol
  have hrewrite : scaledDx x dx + scaledDs x ds μ =
      (σ • blockUnit k - scaledS x s μ) +
        μ⁻¹ • Matrix.toEuclideanLin (μ • 1 - blockRxs x s) (scaledDx x dx) := by
    rw [hclaim4, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
      map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, toEuclideanLin_one,
      smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]
    abel
  have hR_bound : blockFrobNorm (μ⁻¹ • Matrix.toEuclideanLin (μ • 1 - blockRxs x s)
      (scaledDx x dx)) ≤ 3 * η * blockFrobNorm (scaledDx x dx) := by
    rw [blockFrobNorm_smul, abs_of_pos (inv_pos.mpr hμ)]
    have hneg : μ • (1 : Matrix (BlockIdx k) (BlockIdx k) ℝ) - blockRxs x s =
        -(blockRxs x s - μ • 1) := by abel
    have hnorm_neg : blockFrobNorm (Matrix.toEuclideanLin (-(blockRxs x s - μ • 1))
        (scaledDx x dx)) = blockFrobNorm (Matrix.toEuclideanLin (blockRxs x s - μ • 1)
          (scaledDx x dx)) := by
      rw [map_neg Matrix.toEuclideanLin, LinearMap.neg_apply, blockFrobNorm_neg]
    rw [hneg, hnorm_neg]
    have hC3 := claim3_Rxs_bound hx hη0 (le_of_lt hμ) hd
    calc μ⁻¹ * blockFrobNorm (Matrix.toEuclideanLin (blockRxs x s - μ • 1) (scaledDx x dx))
        ≤ μ⁻¹ * (matOpNorm (blockRxs x s - μ • 1) * blockFrobNorm (scaledDx x dx)) :=
          mul_le_mul_of_nonneg_left (blockFrobNorm_toEuclideanLin_le _ _)
            (inv_nonneg.mpr (le_of_lt hμ))
      _ ≤ μ⁻¹ * (3 * η * μ * blockFrobNorm (scaledDx x dx)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC3 (blockFrobNorm_nonneg _))
            (inv_nonneg.mpr (le_of_lt hμ))
      _ = 3 * η * blockFrobNorm (scaledDx x dx) := by field_simp [ne_of_gt hμ]
  have hrhs_bound : blockFrobNorm (σ • blockUnit k - scaledS x s μ) ≤
      Real.sqrt 2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ)) := by
    have hpyth := centralPathDist_sq_pythagoras (s := s) hr hx (μ * σ)
    have hC2 := claim2_preserved_under_scaling hr hx hs η
    have h1 : blockFrobNorm (σ • blockUnit k - scaledS x s μ) ^ 2 =
        blockFrobNorm (scaledS x s μ - blockUnit k) ^ 2 + 2 * (r : ℝ) * (1 - σ) ^ 2 := by
      have hsc_sig := hC2.2.2 σ
      have hsc_1 := hC2.2.2 1
      rw [mul_one] at hsc_1
      have h1a : centralPathDist (scaledX x) (scaledS x s μ) σ =
          blockFrobNorm (σ • blockUnit k - scaledS x s μ) := by
        rw [centralPathDist_eq, scaledX_eq_unit hx, blockSqrtQuadRep_unit, toEuclideanLin_one,
          blockFrobNorm_sub_rev]
      have h1b : centralPathDist (scaledX x) (scaledS x s μ) 1 =
          blockFrobNorm (scaledS x s μ - blockUnit k) := by
        rw [centralPathDist_eq, scaledX_eq_unit hx, blockSqrtQuadRep_unit, toEuclideanLin_one,
          one_smul]
      rw [hsc_sig, h1a, hsc_1, h1b] at hpyth
      have hμsq : μ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
      have hpyth' : μ ^ 2 * blockFrobNorm (σ • blockUnit k - scaledS x s μ) ^ 2 =
          μ ^ 2 * (blockFrobNorm (scaledS x s μ - blockUnit k) ^ 2 +
            2 * (r : ℝ) * (1 - σ) ^ 2) := by
        calc μ ^ 2 * blockFrobNorm (σ • blockUnit k - scaledS x s μ) ^ 2
            = (μ * blockFrobNorm (σ • blockUnit k - scaledS x s μ)) ^ 2 := by ring
          _ = (μ * blockFrobNorm (scaledS x s μ - blockUnit k)) ^ 2 +
                2 * (r : ℝ) * (μ - μ * σ) ^ 2 := hpyth
          _ = μ ^ 2 * (blockFrobNorm (scaledS x s μ - blockUnit k) ^ 2 +
                2 * (r : ℝ) * (1 - σ) ^ 2) := by ring
      exact mul_left_cancel₀ hμsq hpyth'
    have hs'_le : blockFrobNorm (scaledS x s μ - blockUnit k) ≤ η := hC2.2.1.mp hd
    have hsq_le : blockFrobNorm (σ • blockUnit k - scaledS x s μ) ^ 2 ≤
        (Real.sqrt 2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ))) ^ 2 := by
      have hnn : 0 ≤ η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ) :=
        add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
          (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg r))
      rw [h1, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hnn]
      have hsq' := pow_le_pow_left₀ (blockFrobNorm_nonneg _) hs'_le 2
      linarith
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (blockFrobNorm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))] at habs
  have hsum_bound : blockFrobNorm (scaledDx x dx + scaledDs x ds μ) ≤
      newtonTheta η σ r / Real.sqrt 2 := by
    have htri : blockFrobNorm (scaledDx x dx + scaledDs x ds μ) ≤
        Real.sqrt 2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ)) +
          3 * η * blockFrobNorm (scaledDx x dx + scaledDs x ds μ) := by
      calc blockFrobNorm (scaledDx x dx + scaledDs x ds μ)
          ≤ blockFrobNorm (σ • blockUnit k - scaledS x s μ) +
              blockFrobNorm (μ⁻¹ • Matrix.toEuclideanLin (μ • 1 - blockRxs x s)
                (scaledDx x dx)) := by rw [hrewrite]; exact blockFrobNorm_add_le _ _
        _ ≤ Real.sqrt 2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ)) +
              3 * η * blockFrobNorm (scaledDx x dx) := add_le_add hrhs_bound hR_bound
        _ ≤ Real.sqrt 2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ)) +
              3 * η * blockFrobNorm (scaledDx x dx + scaledDs x ds μ) := by
            gcongr
    have h13 : 0 < 1 - 3 * η := by linarith
    have hmul : (1 - 3 * η) * blockFrobNorm (scaledDx x dx + scaledDs x ds μ) ≤
        Real.sqrt 2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ)) := by linarith
    have hdiv := (le_div_iff₀' h13).mpr hmul
    have heq : Real.sqrt 2 * Real.sqrt (η ^ 2 / 2 + (1 - σ) ^ 2 * (r : ℝ)) / (1 - 3 * η) =
        newtonTheta η σ r / Real.sqrt 2 := by
      unfold newtonTheta
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hsq2, ne_of_gt h13]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [heq] at hdiv
  have htheta_nn : 0 ≤ newtonTheta η σ r :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv_le_mul : newtonTheta η σ r / Real.sqrt 2 ≤ newtonTheta η σ r * Real.sqrt 2 := by
    rw [div_le_iff₀ hsq2_pos]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  exact ⟨hdx_le_sum.trans hsum_bound, hds_le_sum.trans (hsum_bound.trans hdiv_le_mul)⟩

/-- Numeric upper bounds on `Θ / √2` and `Θ √2` at the standing QIPM constants `η = χ = 0.01`,
`σ = 1 - χ / √r` (`r ≥ 1`). -/
private theorem qipm_theta_bounds {r : ℕ} (hr : 0 < r) :
    newtonTheta qipmEta (qipmSigma r) r / Real.sqrt 2 ≤ 18 / 1000 ∧
    newtonTheta qipmEta (qipmSigma r) r * Real.sqrt 2 ≤ 36 / 1000 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsq : (1 - qipmSigma r) ^ 2 * (r : ℝ) = (1 / 100 : ℝ) ^ 2 := by
    unfold qipmSigma qipmChi
    have h1 : 1 - (1 - 1 / 100 / Real.sqrt (r : ℝ)) = 1 / 100 / Real.sqrt (r : ℝ) := by ring
    rw [h1, div_pow, Real.sq_sqrt (le_of_lt hrpos)]
    field_simp [ne_of_gt hrpos]
  have hval : newtonTheta qipmEta (qipmSigma r) r / Real.sqrt 2 =
      Real.sqrt 3 / 97 := by
    unfold newtonTheta qipmEta
    rw [hsq]
    have hinside : (1 / 100 : ℝ) ^ 2 / 2 + (1 / 100 : ℝ) ^ 2 = 3 / 20000 := by norm_num
    rw [hinside]
    have hsqrt : Real.sqrt (3 / 20000 : ℝ) = Real.sqrt 3 / (100 * Real.sqrt 2) := by
      have hsq_eq : Real.sqrt (3 / 20000 : ℝ) ^ 2 = (Real.sqrt 3 / (100 * Real.sqrt 2)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num)]
        norm_num
      exact (sq_eq_sq₀ (Real.sqrt_nonneg _)
        (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))).mp hsq_eq
    rw [hsqrt]
    have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsq2]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hsq3_le : Real.sqrt 3 ≤ 1746 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : newtonTheta qipmEta (qipmSigma r) r / Real.sqrt 2 ≤ 18 / 1000 := by
    rw [hval]; linarith
  have h2 : newtonTheta qipmEta (qipmSigma r) r * Real.sqrt 2 =
      2 * (newtonTheta qipmEta (qipmSigma r) r / Real.sqrt 2) := by
    have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsq2]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨h1, by linarith⟩

/-- **Lemma 3** (`l1`, `main.tex:574-591`): with `η = χ = 0.01`, `ξ = 0.001`, the updated scaled
iterates `x'_next = e + Δx̄'` and `s'_next = s' + Δs̄'` satisfy `λ_min ≥ 0.8`, hence belong to
`int ℒ`. -/
theorem lemma3_strict_feasibility {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {P : SOCP k m}
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds dx'Hat ds'Hat : BlockSpace k}
    (hfeas : P.IsStrictlyFeasible x y s)
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s)
    (hsol : P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) dx dy ds)
    (hdx_err : blockFrobNorm (scaledDx x dx - dx'Hat) ≤ qipmXi)
    (hds_err : blockFrobNorm (scaledDs x ds (dualityGap x s) - ds'Hat) ≤ qipmXi) :
    let μ := dualityGap x s
    let x'Next := blockUnit k + dx'Hat
    let s'Next := scaledS x s μ + ds'Hat
    (8 / 10 : ℝ) ≤ blockMinEig hr x'Next ∧
    (8 / 10 : ℝ) ≤ blockMinEig hr s'Next ∧
    x'Next ∈ productLorentzConeInterior k ∧
    s'Next ∈ productLorentzConeInterior k := by
  intro μ x'Next s'Next
  have hx := hfeas.2.1
  have hs := hfeas.2.2
  have hL2 := lemma2_bounds_for_increment hr hfeas (by norm_num [qipmEta]) (by norm_num [qipmEta])
    hd hsol
  have htb := qipm_theta_bounds hr
  have hdx'_le : blockFrobNorm (scaledDx x dx) ≤ 18 / 1000 := hL2.1.trans htb.1
  have hds'_le : blockFrobNorm (scaledDs x ds μ) ≤ 36 / 1000 := hL2.2.trans htb.2
  have hdxHat_le : blockFrobNorm dx'Hat ≤ 19 / 1000 := by
    have h1 : dx'Hat = scaledDx x dx + (dx'Hat - scaledDx x dx) := by abel
    calc blockFrobNorm dx'Hat
        ≤ blockFrobNorm (scaledDx x dx) + blockFrobNorm (dx'Hat - scaledDx x dx) := by
          conv_lhs => rw [h1]
          exact blockFrobNorm_add_le _ _
      _ = blockFrobNorm (scaledDx x dx) + blockFrobNorm (scaledDx x dx - dx'Hat) := by
          rw [blockFrobNorm_sub_rev]
      _ ≤ 18 / 1000 + 1 / 1000 := add_le_add hdx'_le (by simpa [qipmXi] using hdx_err)
      _ = 19 / 1000 := by norm_num
  have hdsHat_le : blockFrobNorm ds'Hat ≤ 37 / 1000 := by
    have h1 : ds'Hat = scaledDs x ds μ + (ds'Hat - scaledDs x ds μ) := by abel
    calc blockFrobNorm ds'Hat
        ≤ blockFrobNorm (scaledDs x ds μ) + blockFrobNorm (ds'Hat - scaledDs x ds μ) := by
          conv_lhs => rw [h1]
          exact blockFrobNorm_add_le _ _
      _ = blockFrobNorm (scaledDs x ds μ) + blockFrobNorm (scaledDs x ds μ - ds'Hat) := by
          rw [blockFrobNorm_sub_rev]
      _ ≤ 36 / 1000 + 1 / 1000 := add_le_add hds'_le (by simpa [qipmXi] using hds_err)
      _ = 37 / 1000 := by norm_num
  have hx_eig : (8 / 10 : ℝ) ≤ blockMinEig hr x'Next := by
    have h1 := blockMinEig_add_ge hr (blockUnit k) dx'Hat
    rw [blockMinEig_unit hr] at h1
    have h2 : blockSpecNorm dx'Hat ≤ 19 / 1000 :=
      (blockSpecNorm_le_blockFrobNorm _).trans hdxHat_le
    linarith
  have hs_eig : (8 / 10 : ℝ) ≤ blockMinEig hr s'Next := by
    have hs'_dist : blockFrobNorm (scaledS x s μ - blockUnit k) ≤ qipmEta :=
      (claim2_preserved_under_scaling hr hx hs qipmEta).2.1.mp hd
    have hs'_eig : 1 - qipmEta ≤ blockMinEig hr (scaledS x s μ) := by
      have h1 := blockMinEig_add_ge hr (blockUnit k) (scaledS x s μ - blockUnit k)
      have h2 : blockUnit k + (scaledS x s μ - blockUnit k) = scaledS x s μ := by abel
      rw [h2, blockMinEig_unit hr] at h1
      have h3 : blockSpecNorm (scaledS x s μ - blockUnit k) ≤ qipmEta :=
        (blockSpecNorm_le_blockFrobNorm _).trans hs'_dist
      linarith
    have h1 := blockMinEig_add_ge hr (scaledS x s μ) ds'Hat
    have h2 : blockSpecNorm ds'Hat ≤ 37 / 1000 :=
      (blockSpecNorm_le_blockFrobNorm _).trans hdsHat_le
    unfold qipmEta at hs'_eig
    linarith
  exact ⟨hx_eig, hs_eig,
    (mem_productLorentzConeInterior_iff_blockMinEig_pos hr _).mpr (by linarith),
    (mem_productLorentzConeInterior_iff_blockMinEig_pos hr _).mpr (by linarith)⟩

/-! ### Lemma 4 (Central Path Maintenance) and Lemma 5 (Duality Gap Decrease) -/

/-- Single-block quadratic Taylor error of Jordan inversion around the identity:
`‖e - d - (e + d)⁻¹‖_F² = λ₁⁴ / (1 + λ₁)² + λ₂⁴ / (1 + λ₂)²`. -/
private theorem frobNorm_unit_sub_inv_sq {k : ℕ} {d : LorentzSpace k} (hd : specNorm d < 1) :
    frobNorm (jordanUnit k - d - jordanInv (jordanUnit k + d)) ^ 2 =
      jordanEig1 d ^ 4 / (1 + jordanEig1 d) ^ 2 + jordanEig2 d ^ 4 / (1 + jordanEig2 d) ^ 2 := by
  have hspec := specNorm_eq_max_abs_eig d
  have h1lt : |jordanEig1 d| < 1 := lt_of_le_of_lt (by rw [hspec]; exact le_max_left _ _) hd
  have h2lt : |jordanEig2 d| < 1 := lt_of_le_of_lt (by rw [hspec]; exact le_max_right _ _) hd
  have h1pos : 0 < 1 + jordanEig1 d := by linarith [(abs_lt.mp h1lt).1]
  have h2pos : 0 < 1 + jordanEig2 d := by linarith [(abs_lt.mp h2lt).1]
  have he1 : jordanEig1 (jordanUnit k + d) = 1 + jordanEig1 d := by
    simp only [jordanEig1_eq_head_add_norm_tail, head_add, head_jordanUnit, tail_add,
      tail_jordanUnit, zero_add]; ring
  have he2 : jordanEig2 (jordanUnit k + d) = 1 + jordanEig2 d := by
    simp only [jordanEig2_eq_head_sub_norm_tail, head_add, head_jordanUnit, tail_add,
      tail_jordanUnit, zero_add]; ring
  have hq : lorentzForm (jordanUnit k + d) = (1 + jordanEig1 d) * (1 + jordanEig2 d) := by
    rw [lorentzForm_eq_mul_eigs, he1, he2]
  have hqpos : 0 < lorentzForm (jordanUnit k + d) := by rw [hq]; exact mul_pos h1pos h2pos
  rw [jordanInv_eq_closed_form (ne_of_gt hqpos), frobNorm_sq, norm_sq_eq_head_sq_add_tail_sq]
  simp only [head_sub, head_jordanUnit, head_smul, head_ofHeadTail, head_add,
    tail_sub, tail_jordanUnit, tail_smul, tail_ofHeadTail, tail_add, zero_add, zero_sub]
  have htail_vec : -tail d - (lorentzForm (jordanUnit k + d))⁻¹ • -tail d =
      ((lorentzForm (jordanUnit k + d))⁻¹ - 1) • tail d := by
    rw [smul_neg, sub_neg_eq_add, sub_smul, one_smul]; abel
  rw [htail_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq]
  rw [jordanEig1_eq_head_add_norm_tail] at h1pos ⊢
  rw [jordanEig2_eq_head_sub_norm_tail] at h2pos ⊢
  field_simp [ne_of_gt h1pos, ne_of_gt h2pos]
  ring

/-- Rank-`r` bound on `‖e - d - (e + d)⁻¹‖_F` (`main.tex:647-654`):
for `‖d‖_F < 1`, `‖e - d - (e + d)⁻¹‖_F ≤ ‖d‖_F² / (1 - ‖d‖_F)`. -/
private theorem blockFrobNorm_unit_sub_inv_le {r : ℕ} {k : Fin r → ℕ} {d : BlockSpace k}
    (hd : blockFrobNorm d < 1) :
    blockFrobNorm (blockUnit k - d - blockInv (blockUnit k + d)) ≤
      blockFrobNorm d ^ 2 / (1 - blockFrobNorm d) := by
  have h1d : 0 < 1 - blockFrobNorm d := by linarith
  have hsq : blockFrobNorm (blockUnit k - d - blockInv (blockUnit k + d)) ^ 2 ≤
      (blockFrobNorm d ^ 2 / (1 - blockFrobNorm d)) ^ 2 := by
    have hrhs : (blockFrobNorm d ^ 2 / (1 - blockFrobNorm d)) ^ 2 =
        ∑ i : Fin r, (blockFrobNorm d ^ 2 / (1 - blockFrobNorm d) ^ 2) *
          (jordanEig1 (block d i) ^ 2 + jordanEig2 (block d i) ^ 2) := by
      rw [← Finset.mul_sum, ← blockFrobNorm_sq_eq_sum_eigs_sq, div_pow]
      ring
    rw [blockFrobNorm_sq, hrhs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsi : specNorm (block d i) ≤ blockFrobNorm d :=
      (specNorm_block_le_blockSpecNorm d i).trans (blockSpecNorm_le_blockFrobNorm d)
    have h1lt : |jordanEig1 (block d i)| ≤ blockFrobNorm d := by
      have := specNorm_eq_max_abs_eig (block d i)
      exact (le_max_left _ _).trans (this ▸ hsi)
    have h2lt : |jordanEig2 (block d i)| ≤ blockFrobNorm d := by
      have := specNorm_eq_max_abs_eig (block d i)
      exact (le_max_right _ _).trans (this ▸ hsi)
    have h1den : 1 - blockFrobNorm d ≤ 1 + jordanEig1 (block d i) := by
      linarith [(abs_le.mp h1lt).1]
    have h2den : 1 - blockFrobNorm d ≤ 1 + jordanEig2 (block d i) := by
      linarith [(abs_le.mp h2lt).1]
    rw [block_sub, block_sub, block_blockUnit, block_blockInv, block_add, block_blockUnit,
      frobNorm_unit_sub_inv_sq (lt_of_le_of_lt hsi hd)]
    have hb1 : jordanEig1 (block d i) ^ 4 / (1 + jordanEig1 (block d i)) ^ 2 ≤
        blockFrobNorm d ^ 2 / (1 - blockFrobNorm d) ^ 2 * jordanEig1 (block d i) ^ 2 := by
      have hnum : jordanEig1 (block d i) ^ 2 ≤ blockFrobNorm d ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1lt 2
      have hden_sq : (1 - blockFrobNorm d) ^ 2 ≤ (1 + jordanEig1 (block d i)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt h1d) h1den 2
      rw [div_mul_eq_mul_div]
      calc jordanEig1 (block d i) ^ 4 / (1 + jordanEig1 (block d i)) ^ 2
          ≤ jordanEig1 (block d i) ^ 4 / (1 - blockFrobNorm d) ^ 2 :=
            div_le_div_of_nonneg_left (show 0 ≤ jordanEig1 (block d i) ^ 4 by
              have : jordanEig1 (block d i) ^ 4 = (jordanEig1 (block d i) ^ 2) ^ 2 := by ring
              rw [this]; exact sq_nonneg _) (pow_pos h1d 2) hden_sq
        _ ≤ blockFrobNorm d ^ 2 * jordanEig1 (block d i) ^ 2 / (1 - blockFrobNorm d) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have : jordanEig1 (block d i) ^ 4 =
                jordanEig1 (block d i) ^ 2 * jordanEig1 (block d i) ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
    have hb2 : jordanEig2 (block d i) ^ 4 / (1 + jordanEig2 (block d i)) ^ 2 ≤
        blockFrobNorm d ^ 2 / (1 - blockFrobNorm d) ^ 2 * jordanEig2 (block d i) ^ 2 := by
      have hnum : jordanEig2 (block d i) ^ 2 ≤ blockFrobNorm d ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2lt 2
      have hden_sq : (1 - blockFrobNorm d) ^ 2 ≤ (1 + jordanEig2 (block d i)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt h1d) h2den 2
      rw [div_mul_eq_mul_div]
      calc jordanEig2 (block d i) ^ 4 / (1 + jordanEig2 (block d i)) ^ 2
          ≤ jordanEig2 (block d i) ^ 4 / (1 - blockFrobNorm d) ^ 2 :=
            div_le_div_of_nonneg_left (show 0 ≤ jordanEig2 (block d i) ^ 4 by
              have : jordanEig2 (block d i) ^ 4 = (jordanEig2 (block d i) ^ 2) ^ 2 := by ring
              rw [this]; exact sq_nonneg _) (pow_pos h1d 2) hden_sq
        _ ≤ blockFrobNorm d ^ 2 * jordanEig2 (block d i) ^ 2 / (1 - blockFrobNorm d) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have : jordanEig2 (block d i) ^ 4 =
                jordanEig2 (block d i) ^ 2 * jordanEig2 (block d i) ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
    linarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (blockFrobNorm_nonneg _),
    abs_of_nonneg (div_nonneg (sq_nonneg _) (le_of_lt h1d))] at habs

/-- Core central-path distance estimate at any target `σ̄ = 1 - α / √r` (`0 ≤ α ≤ 1/100`):
`d(x'_next, s'_next, σ̄) ≤ 1.019 * (0.00511 + √2 * (0.01 - α))`. -/
private theorem centralPathDist_scaled_bound {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    {P : SOCP k m} {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds dx'Hat ds'Hat : BlockSpace k}
    (hfeas : P.IsStrictlyFeasible x y s)
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s)
    (hsol : P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) dx dy ds)
    (hdx_err : blockFrobNorm (scaledDx x dx - dx'Hat) ≤ qipmXi)
    (hds_err : blockFrobNorm (scaledDs x ds (dualityGap x s) - ds'Hat) ≤ qipmXi)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ qipmChi) :
    let μ := dualityGap x s
    let x'Next := blockUnit k + dx'Hat
    let s'Next := scaledS x s μ + ds'Hat
    let σBar := 1 - α / Real.sqrt (r : ℝ)
    centralPathDist x'Next s'Next σBar ≤
      (1019 / 1000 : ℝ) * (511 / 100000 + Real.sqrt 2 * (qipmChi - α)) := by
  intro μ x'Next s'Next σBar
  have hx := hfeas.2.1
  have hs := hfeas.2.2
  have hμ : 0 < μ := dualityGap_pos hr hx hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hsqr1 : 1 ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hL2 := lemma2_bounds_for_increment hr hfeas (by norm_num [qipmEta]) (by norm_num [qipmEta])
    hd hsol
  have htb := qipm_theta_bounds hr
  have hdx'_le : blockFrobNorm (scaledDx x dx) ≤ 18 / 1000 := hL2.1.trans htb.1
  have hdxHat_le : blockFrobNorm dx'Hat ≤ 19 / 1000 := by
    have h1 : dx'Hat = scaledDx x dx + (dx'Hat - scaledDx x dx) := by abel
    calc blockFrobNorm dx'Hat
        ≤ blockFrobNorm (scaledDx x dx) + blockFrobNorm (dx'Hat - scaledDx x dx) := by
          conv_lhs => rw [h1]
          exact blockFrobNorm_add_le _ _
      _ = blockFrobNorm (scaledDx x dx) + blockFrobNorm (scaledDx x dx - dx'Hat) := by
          rw [blockFrobNorm_sub_rev]
      _ ≤ 18 / 1000 + 1 / 1000 := add_le_add hdx'_le (by simpa [qipmXi] using hdx_err)
      _ = 19 / 1000 := by norm_num
  have hL3 := lemma3_strict_feasibility hr hfeas hd hsol hdx_err hds_err
  have hx'Next_int : x'Next ∈ productLorentzConeInterior k := hL3.2.2.1
  have hTx'_le : matOpNorm (blockSqrtQuadRep x'Next) ≤ 1019 / 1000 := by
    rw [matOpNorm_blockSqrtQuadRep hx'Next_int]
    calc blockSpecNorm (blockUnit k + dx'Hat)
        ≤ blockSpecNorm (blockUnit k) + blockSpecNorm dx'Hat := blockSpecNorm_add_le _ _
      _ = 1 + blockSpecNorm dx'Hat := by rw [blockSpecNorm_unit hr]
      _ ≤ 1 + blockFrobNorm dx'Hat := by linarith [blockSpecNorm_le_blockFrobNorm dx'Hat]
      _ ≤ 1019 / 1000 := by linarith
  have hfactor : Matrix.toEuclideanLin (blockSqrtQuadRep x'Next) s'Next - σBar • blockUnit k =
      Matrix.toEuclideanLin (blockSqrtQuadRep x'Next) (s'Next - σBar • blockInv x'Next) := by
    rw [map_sub, map_smul, blockSqrtQuadRep_apply_self_inv hx'Next_int]
  set z := s'Next - σBar • blockInv x'Next
  set z1 := scaledS x s μ + ds'Hat - σBar • blockUnit k + dx'Hat
  set z2 := (σBar - 1) • dx'Hat
  set z3 := σBar • (blockUnit k - dx'Hat - blockInv x'Next)
  have hz_split : z = z1 + z2 + z3 := by
    dsimp only [z, z1, z2, z3, s'Next]
    rw [sub_smul σBar 1 dx'Hat, one_smul, smul_sub, smul_sub]
    abel
  have hz1_le : blockFrobNorm z1 ≤ 254 / 100000 + Real.sqrt 2 * (qipmChi - α) := by
    have hsplit : z1 =
        ((scaledS x s μ + scaledDs x ds μ - σBar • blockUnit k + scaledDx x dx) +
          (ds'Hat - scaledDs x ds μ)) + (dx'Hat - scaledDx x dx) := by
      dsimp only [z1]; abel
    have hclaim4 := claim4_dss_expression hx (ne_of_gt hμ) hsol
    have hcore : scaledS x s μ + scaledDs x ds μ - σBar • blockUnit k + scaledDx x dx =
        ((α - qipmChi) / Real.sqrt (r : ℝ)) • blockUnit k +
          μ⁻¹ • Matrix.toEuclideanLin (μ • 1 - blockRxs x s) (scaledDx x dx) := by
      rw [hclaim4, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
        map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, toEuclideanLin_one,
        smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]
      dsimp only [σBar, qipmSigma]
      have hsc : (1 - qipmChi / Real.sqrt (r : ℝ)) • blockUnit k -
          (1 - α / Real.sqrt (r : ℝ)) • blockUnit k =
          ((α - qipmChi) / Real.sqrt (r : ℝ)) • blockUnit k := by
        rw [← sub_smul]; congr 1; ring
      calc scaledS x s μ +
            ((1 - qipmChi / Real.sqrt (r : ℝ)) • blockUnit k - scaledS x s μ -
              μ⁻¹ • Matrix.toEuclideanLin (blockRxs x s) (scaledDx x dx)) -
            (1 - α / Real.sqrt (r : ℝ)) • blockUnit k + scaledDx x dx
          = ((1 - qipmChi / Real.sqrt (r : ℝ)) • blockUnit k -
              (1 - α / Real.sqrt (r : ℝ)) • blockUnit k) +
            (scaledDx x dx - μ⁻¹ • Matrix.toEuclideanLin (blockRxs x s) (scaledDx x dx)) := by
              abel
        _ = ((α - qipmChi) / Real.sqrt (r : ℝ)) • blockUnit k +
            (scaledDx x dx - μ⁻¹ • Matrix.toEuclideanLin (blockRxs x s) (scaledDx x dx)) := by
              rw [hsc]
    have hterm_e : blockFrobNorm (((α - qipmChi) / Real.sqrt (r : ℝ)) • blockUnit k) =
        Real.sqrt 2 * (qipmChi - α) := by
      rw [blockFrobNorm_smul, blockFrobNorm_unit, abs_div, abs_of_pos (Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr hr)), abs_of_nonpos (by linarith),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hne : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
      field_simp [hne]
      ring
    have hterm_R : blockFrobNorm (μ⁻¹ • Matrix.toEuclideanLin (μ • 1 - blockRxs x s)
        (scaledDx x dx)) ≤ 54 / 100000 := by
      rw [blockFrobNorm_smul, abs_of_pos (inv_pos.mpr hμ)]
      have hneg : μ • (1 : Matrix (BlockIdx k) (BlockIdx k) ℝ) - blockRxs x s =
          -(blockRxs x s - μ • 1) := by abel
      rw [hneg, map_neg Matrix.toEuclideanLin, LinearMap.neg_apply, blockFrobNorm_neg]
      have hC3 := claim3_Rxs_bound hx (by norm_num [qipmEta]) (le_of_lt hμ) hd
      calc μ⁻¹ * blockFrobNorm (Matrix.toEuclideanLin (blockRxs x s - μ • 1) (scaledDx x dx))
          ≤ μ⁻¹ * (matOpNorm (blockRxs x s - μ • 1) * blockFrobNorm (scaledDx x dx)) :=
            mul_le_mul_of_nonneg_left (blockFrobNorm_toEuclideanLin_le _ _)
              (inv_nonneg.mpr (le_of_lt hμ))
        _ ≤ μ⁻¹ * (3 * qipmEta * μ * (18 / 1000)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hC3 hdx'_le (blockFrobNorm_nonneg _)
                (by unfold qipmEta; linarith))
              (inv_nonneg.mpr (le_of_lt hμ))
        _ = 54 / 100000 := by unfold qipmEta; field_simp [ne_of_gt hμ]; norm_num
    have htri1 := blockFrobNorm_add_le
      ((scaledS x s μ + scaledDs x ds μ - σBar • blockUnit k + scaledDx x dx) +
        (ds'Hat - scaledDs x ds μ)) (dx'Hat - scaledDx x dx)
    have htri2 := blockFrobNorm_add_le
      (scaledS x s μ + scaledDs x ds μ - σBar • blockUnit k + scaledDx x dx)
      (ds'Hat - scaledDs x ds μ)
    have htri3 := blockFrobNorm_add_le (((α - qipmChi) / Real.sqrt (r : ℝ)) • blockUnit k)
      (μ⁻¹ • Matrix.toEuclideanLin (μ • 1 - blockRxs x s) (scaledDx x dx))
    rw [← hsplit] at htri1
    rw [← hcore] at htri3
    rw [hterm_e] at htri3
    rw [blockFrobNorm_sub_rev ds'Hat] at htri2
    rw [blockFrobNorm_sub_rev dx'Hat] at htri1
    unfold qipmXi at hdx_err hds_err
    linarith
  have hz2_le : blockFrobNorm z2 ≤ 19 / 100000 := by
    dsimp only [z2, σBar]
    rw [blockFrobNorm_smul]
    have hcoeff : |1 - α / Real.sqrt (r : ℝ) - 1| ≤ 1 / 100 := by
      have h1 : 1 - α / Real.sqrt (r : ℝ) - 1 = -(α / Real.sqrt (r : ℝ)) := by ring
      rw [h1, abs_neg, abs_of_nonneg (div_nonneg hα0 (Real.sqrt_nonneg _))]
      calc α / Real.sqrt (r : ℝ) ≤ α / 1 := div_le_div_of_nonneg_left hα0 zero_lt_one hsqr1
        _ = α := div_one α
        _ ≤ 1 / 100 := hα1
    calc |1 - α / Real.sqrt (r : ℝ) - 1| * blockFrobNorm dx'Hat
        ≤ (1 / 100) * (19 / 1000) :=
          mul_le_mul hcoeff hdxHat_le (blockFrobNorm_nonneg _) (by norm_num)
      _ = 19 / 100000 := by norm_num
  have hz3_le : blockFrobNorm z3 ≤ 238 / 100000 := by
    have hσBar_nn : 0 ≤ σBar := by
      dsimp only [σBar]
      have : α / Real.sqrt (r : ℝ) ≤ 1 / 100 :=
        (div_le_div_of_nonneg_left hα0 zero_lt_one hsqr1).trans (by rw [div_one]; exact hα1)
      linarith
    have hσBar_le1 : σBar ≤ 1 := by
      dsimp only [σBar]; linarith [div_nonneg hα0 (Real.sqrt_nonneg (r : ℝ))]
    have hu_int : blockUnit k + scaledDx x dx ∈ productLorentzConeInterior k := by
      rw [mem_productLorentzConeInterior_iff_blockMinEig_pos hr]
      have h1 := blockMinEig_add_ge hr (blockUnit k) (scaledDx x dx)
      rw [blockMinEig_unit hr] at h1
      have h2 := (blockSpecNorm_le_blockFrobNorm (scaledDx x dx)).trans hdx'_le
      linarith
    have hu_eig : 982 / 1000 ≤ blockMinEig hr (blockUnit k + scaledDx x dx) := by
      have h1 := blockMinEig_add_ge hr (blockUnit k) (scaledDx x dx)
      rw [blockMinEig_unit hr] at h1
      have h2 := (blockSpecNorm_le_blockFrobNorm (scaledDx x dx)).trans hdx'_le
      linarith
    have hv_eig : 981 / 1000 ≤ blockMinEig hr x'Next := by
      have h1 := blockMinEig_add_ge hr (blockUnit k) dx'Hat
      rw [blockMinEig_unit hr] at h1
      have h2 := (blockSpecNorm_le_blockFrobNorm dx'Hat).trans hdxHat_le
      linarith
    have hinv_diff : blockFrobNorm (blockInv (blockUnit k + scaledDx x dx) - blockInv x'Next) ≤
        105 / 100000 := by
      have h1 := blockFrobNorm_inv_sub_le hu_int hx'Next_int
      have hsu : blockSpecNorm (blockInv (blockUnit k + scaledDx x dx)) ≤ 102 / 100 := by
        rw [blockSpecNorm_blockInv hr hu_int]
        calc (blockMinEig hr (blockUnit k + scaledDx x dx))⁻¹ ≤ (982 / 1000 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) hu_eig
          _ ≤ 102 / 100 := by norm_num
      have hsv : blockSpecNorm (blockInv x'Next) ≤ 102 / 100 := by
        rw [blockSpecNorm_blockInv hr hx'Next_int]
        calc (blockMinEig hr x'Next)⁻¹ ≤ (981 / 1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hv_eig
          _ ≤ 102 / 100 := by norm_num
      have hsub : (blockUnit k + scaledDx x dx) - x'Next = scaledDx x dx - dx'Hat := by
        dsimp only [x'Next]; abel
      rw [hsub] at h1
      calc blockFrobNorm (blockInv (blockUnit k + scaledDx x dx) - blockInv x'Next)
          ≤ blockSpecNorm (blockInv (blockUnit k + scaledDx x dx)) *
              blockSpecNorm (blockInv x'Next) * blockFrobNorm (scaledDx x dx - dx'Hat) := h1
        _ ≤ (102 / 100) * (102 / 100) * (1 / 1000) := by
            refine mul_le_mul (mul_le_mul hsu hsv (blockSpecNorm_nonneg _) (by norm_num))
              (by simpa [qipmXi] using hdx_err) (blockFrobNorm_nonneg _) (by norm_num)
        _ ≤ 105 / 100000 := by norm_num
    have hquad : blockFrobNorm (blockUnit k - scaledDx x dx -
        blockInv (blockUnit k + scaledDx x dx)) ≤ 33 / 100000 := by
      have h1 := blockFrobNorm_unit_sub_inv_le (lt_of_le_of_lt hdx'_le (by norm_num))
      have hnum : blockFrobNorm (scaledDx x dx) ^ 2 ≤ (18 / 1000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (blockFrobNorm_nonneg _) hdx'_le 2
      have hden : (982 / 1000 : ℝ) ≤ 1 - blockFrobNorm (scaledDx x dx) := by linarith
      calc blockFrobNorm (blockUnit k - scaledDx x dx - blockInv (blockUnit k + scaledDx x dx))
          ≤ blockFrobNorm (scaledDx x dx) ^ 2 / (1 - blockFrobNorm (scaledDx x dx)) := h1
        _ ≤ (18 / 1000) ^ 2 / (982 / 1000) :=
            div_le_div₀ (by norm_num) hnum (by norm_num) hden
        _ ≤ 33 / 100000 := by norm_num
    have hsplit3 : blockUnit k - dx'Hat - blockInv x'Next =
        ((blockUnit k - scaledDx x dx - blockInv (blockUnit k + scaledDx x dx)) +
          (scaledDx x dx - dx'Hat)) +
        (blockInv (blockUnit k + scaledDx x dx) - blockInv x'Next) := by abel
    have hinner3 : blockFrobNorm (blockUnit k - dx'Hat - blockInv x'Next) ≤ 238 / 100000 := by
      have ha1 := blockFrobNorm_add_le
        ((blockUnit k - scaledDx x dx - blockInv (blockUnit k + scaledDx x dx)) +
          (scaledDx x dx - dx'Hat))
        (blockInv (blockUnit k + scaledDx x dx) - blockInv x'Next)
      have ha2 := blockFrobNorm_add_le
        (blockUnit k - scaledDx x dx - blockInv (blockUnit k + scaledDx x dx))
        (scaledDx x dx - dx'Hat)
      rw [← hsplit3] at ha1
      unfold qipmXi at hdx_err
      linarith
    dsimp only [z3]
    rw [blockFrobNorm_smul, abs_of_nonneg hσBar_nn]
    calc σBar * blockFrobNorm (blockUnit k - dx'Hat - blockInv x'Next)
        ≤ 1 * (238 / 100000) :=
          mul_le_mul hσBar_le1 hinner3 (blockFrobNorm_nonneg _) zero_le_one
      _ = 238 / 100000 := one_mul _
  have hz_le : blockFrobNorm z ≤ 511 / 100000 + Real.sqrt 2 * (qipmChi - α) := by
    have ha1 := blockFrobNorm_add_le (z1 + z2) z3
    have ha2 := blockFrobNorm_add_le z1 z2
    rw [← hz_split] at ha1
    linarith
  rw [centralPathDist_eq, hfactor]
  calc blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep x'Next) z)
      ≤ matOpNorm (blockSqrtQuadRep x'Next) * blockFrobNorm z :=
        blockFrobNorm_toEuclideanLin_le _ _
    _ ≤ (1019 / 1000) * (511 / 100000 + Real.sqrt 2 * (qipmChi - α)) :=
        mul_le_mul hTx'_le hz_le (blockFrobNorm_nonneg _) (by norm_num)

/-- **Lemma 4 (at `α = χ`, i.e., `σ̄ = σ`)** (`lemma:we stay on central path`, `main.tex:596-664`):
`d(x'_next, s'_next, σ) ≤ 0.00521 < η σ`. -/
theorem lemma4_central_path_sigma {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {P : SOCP k m}
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds dx'Hat ds'Hat : BlockSpace k}
    (hfeas : P.IsStrictlyFeasible x y s)
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s)
    (hsol : P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) dx dy ds)
    (hdx_err : blockFrobNorm (scaledDx x dx - dx'Hat) ≤ qipmXi)
    (hds_err : blockFrobNorm (scaledDs x ds (dualityGap x s) - ds'Hat) ≤ qipmXi) :
    let μ := dualityGap x s
    let x'Next := blockUnit k + dx'Hat
    let s'Next := scaledS x s μ + ds'Hat
    centralPathDist x'Next s'Next (qipmSigma r) ≤ 521 / 100000 ∧
    centralPathDist x'Next s'Next (qipmSigma r) < qipmEta * qipmSigma r := by
  intro μ x'Next s'Next
  have h := centralPathDist_scaled_bound hr hfeas hd hsol hdx_err hds_err
    (α := qipmChi) (by norm_num [qipmChi]) le_rfl
  rw [sub_self, mul_zero, add_zero] at h
  have h1 : centralPathDist x'Next s'Next (qipmSigma r) ≤ 521 / 100000 := by
    change centralPathDist x'Next s'Next (qipmSigma r) ≤ _ at h
    linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hsqr1 : 1 ≤ Real.sqrt (r : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hsig : 99 / 100 ≤ qipmSigma r := by
    unfold qipmSigma qipmChi
    have : (1 / 100 : ℝ) / Real.sqrt (r : ℝ) ≤ 1 / 100 := by
      calc (1 / 100 : ℝ) / Real.sqrt (r : ℝ) ≤ (1 / 100) / 1 :=
            div_le_div_of_nonneg_left (by norm_num) zero_lt_one hsqr1
        _ = 1 / 100 := div_one _
    linarith
  exact ⟨h1, by unfold qipmEta; linarith⟩

/-- **Lemma 4 (sharp interval repair)**: for any `α ∈ [0.007, 0.01]` and `σ̄ = 1 - α / √r`,
`d(x'_next, s'_next, σ̄) < η σ̄`. -/
theorem lemma4_central_path_alpha_interval {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {P : SOCP k m}
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds dx'Hat ds'Hat : BlockSpace k}
    (hfeas : P.IsStrictlyFeasible x y s)
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s)
    (hsol : P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) dx dy ds)
    (hdx_err : blockFrobNorm (scaledDx x dx - dx'Hat) ≤ qipmXi)
    (hds_err : blockFrobNorm (scaledDs x ds (dualityGap x s) - ds'Hat) ≤ qipmXi)
    {α : ℝ} (hα_lo : 7 / 1000 ≤ α) (hα_hi : α ≤ qipmChi) :
    let μ := dualityGap x s
    let x'Next := blockUnit k + dx'Hat
    let s'Next := scaledS x s μ + ds'Hat
    let σBar := 1 - α / Real.sqrt (r : ℝ)
    centralPathDist x'Next s'Next σBar < qipmEta * σBar := by
  intro μ x'Next s'Next σBar
  have h := centralPathDist_scaled_bound hr hfeas hd hsol hdx_err hds_err
    (by linarith) hα_hi
  have hsq2_le : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hdiff_le : qipmChi - α ≤ 3 / 1000 := by unfold qipmChi; linarith
  have hdiff_nn : 0 ≤ qipmChi - α := by linarith
  have hmul : Real.sqrt 2 * (qipmChi - α) ≤ (1415 / 1000) * (3 / 1000) :=
    mul_le_mul hsq2_le hdiff_le hdiff_nn (by norm_num)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hsqr1 : 1 ≤ Real.sqrt (r : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hσBar : 99 / 100 ≤ σBar := by
    dsimp only [σBar]
    have : α / Real.sqrt (r : ℝ) ≤ 1 / 100 :=
      (div_le_div_of_nonneg_left (by linarith) zero_lt_one hsqr1).trans
        (by rw [div_one]; exact hα_hi)
    linarith
  unfold qipmEta
  linarith

/-- **Lemma 5** (`gap`, `main.tex:666-683`, repaired from equality to sharp two-sided inequality):
the scaled duality gap satisfies
`1 - 0.014 / √r ≤ (1 / r) ⟨x'_next, s'_next⟩ ≤ 1 - 0.005 / √r`. -/
theorem lemma5_duality_gap_decrease {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {P : SOCP k m}
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds dx'Hat ds'Hat : BlockSpace k}
    (hfeas : P.IsStrictlyFeasible x y s)
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s)
    (hsol : P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) dx dy ds)
    (hdx_err : blockFrobNorm (scaledDx x dx - dx'Hat) ≤ qipmXi)
    (hds_err : blockFrobNorm (scaledDs x ds (dualityGap x s) - ds'Hat) ≤ qipmXi) :
    let μ := dualityGap x s
    let x'Next := blockUnit k + dx'Hat
    let s'Next := scaledS x s μ + ds'Hat
    1 - 14 / 1000 / Real.sqrt (r : ℝ) ≤ dualityGap x'Next s'Next ∧
    dualityGap x'Next s'Next ≤ 1 - 5 / 1000 / Real.sqrt (r : ℝ) := by
  intro μ x'Next s'Next
  have hL3 := lemma3_strict_feasibility hr hfeas hd hsol hdx_err hds_err
  have hL4 := (lemma4_central_path_sigma hr hfeas hd hsol hdx_err hds_err).1
  have hL1 := (lemma1_central_path_properties hL3.2.2.1 hL3.2.2.2 (qipmSigma r)).1
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsqr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : |dualityGap x'Next s'Next - qipmSigma r| ≤
      521 / 100000 / (Real.sqrt 2 * Real.sqrt (r : ℝ)) := by
    have h1 : |dualityGap x'Next s'Next - qipmSigma r| =
        |⟪x'Next, s'Next⟫ - (r : ℝ) * qipmSigma r| / (r : ℝ) := by
      rw [dualityGap_eq, show ⟪x'Next, s'Next⟫ / (r : ℝ) - qipmSigma r =
        (⟪x'Next, s'Next⟫ - (r : ℝ) * qipmSigma r) / (r : ℝ) by field_simp [ne_of_gt hrpos],
        abs_div, abs_of_pos hrpos]
    rw [h1]
    calc |⟪x'Next, s'Next⟫ - (r : ℝ) * qipmSigma r| / (r : ℝ)
        ≤ Real.sqrt ((r : ℝ) / 2) * centralPathDist x'Next s'Next (qipmSigma r) / (r : ℝ) :=
          div_le_div_of_nonneg_right hL1 (le_of_lt hrpos)
      _ ≤ Real.sqrt ((r : ℝ) / 2) * (521 / 100000) / (r : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL4 (Real.sqrt_nonneg _))
            (le_of_lt hrpos)
      _ = 521 / 100000 / (Real.sqrt 2 * Real.sqrt (r : ℝ)) := by
          rw [Real.sqrt_div (le_of_lt hrpos)]
          have hrr : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hrpos)
          field_simp [ne_of_gt hrpos, ne_of_gt hsqr_pos, ne_of_gt hsq2_pos]
          nlinarith
  have hnum : (521 / 100000 : ℝ) / Real.sqrt 2 ≤ 4 / 1000 := by
    rw [div_le_iff₀ hsq2_pos]
    have hsq2_ge : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hdev : |dualityGap x'Next s'Next - qipmSigma r| ≤ 4 / 1000 / Real.sqrt (r : ℝ) := by
    calc |dualityGap x'Next s'Next - qipmSigma r|
        ≤ (521 / 100000 / Real.sqrt 2) / Real.sqrt (r : ℝ) := by
          simpa [div_div, mul_assoc] using hdiv
      _ ≤ 4 / 1000 / Real.sqrt (r : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hsqr_pos)
  have habs := abs_le.mp hdev
  unfold qipmSigma qipmChi at habs
  have hstep_pos : 0 ≤ 1 / 1000 / Real.sqrt (r : ℝ) := div_nonneg (by norm_num) (le_of_lt hsqr_pos)
  have hlo : 1 - 14 / 1000 / Real.sqrt (r : ℝ) =
      1 - 1 / 100 / Real.sqrt (r : ℝ) - 4 / 1000 / Real.sqrt (r : ℝ) := by ring
  have hhi : 1 - 6 / 1000 / Real.sqrt (r : ℝ) =
      1 - 1 / 100 / Real.sqrt (r : ℝ) + 4 / 1000 / Real.sqrt (r : ℝ) := by ring
  have hhi2 : 1 - 6 / 1000 / Real.sqrt (r : ℝ) ≤ 1 - 5 / 1000 / Real.sqrt (r : ℝ) := by
    have : (1 - 5 / 1000 / Real.sqrt (r : ℝ)) - (1 - 6 / 1000 / Real.sqrt (r : ℝ)) =
        1 / 1000 / Real.sqrt (r : ℝ) := by ring
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 4 (at actual scaled duality gap `σ̄ = dualityGap x'_next s'_next`)**:
by Pythagorean projection onto `e`, `d(x'_next, s'_next, σ̄) ≤ d(x'_next, s'_next, σ) < η σ̄`. -/
theorem lemma4_central_path_actual_gap {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {P : SOCP k m}
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s dx : BlockSpace k}
    {dy : EuclideanSpace ℝ (Fin m)} {ds dx'Hat ds'Hat : BlockSpace k}
    (hfeas : P.IsStrictlyFeasible x y s)
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s)
    (hsol : P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) dx dy ds)
    (hdx_err : blockFrobNorm (scaledDx x dx - dx'Hat) ≤ qipmXi)
    (hds_err : blockFrobNorm (scaledDs x ds (dualityGap x s) - ds'Hat) ≤ qipmXi) :
    let μ := dualityGap x s
    let x'Next := blockUnit k + dx'Hat
    let s'Next := scaledS x s μ + ds'Hat
    let σBar := dualityGap x'Next s'Next
    centralPathDist x'Next s'Next σBar < qipmEta * σBar := by
  intro μ x'Next s'Next σBar
  have hL3 := lemma3_strict_feasibility hr hfeas hd hsol hdx_err hds_err
  have hL4 := (lemma4_central_path_sigma hr hfeas hd hsol hdx_err hds_err).1
  have hL5 := (lemma5_duality_gap_decrease hr hfeas hd hsol hdx_err hds_err).1
  have hpyth := centralPathDist_sq_pythagoras (s := s'Next) hr hL3.2.2.1 (qipmSigma r)
  have hdist_le : centralPathDist x'Next s'Next σBar ≤
      centralPathDist x'Next s'Next (qipmSigma r) := by
    have hsq : centralPathDist x'Next s'Next σBar ^ 2 ≤
        centralPathDist x'Next s'Next (qipmSigma r) ^ 2 := by
      have hnn : 0 ≤ 2 * (r : ℝ) * (σBar - qipmSigma r) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r)) (sq_nonneg _)
      dsimp only [σBar] at hnn ⊢
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (show 0 ≤ centralPathDist x'Next s'Next σBar from blockFrobNorm_nonneg _),
      abs_of_nonneg (show 0 ≤ centralPathDist x'Next s'Next (qipmSigma r) from
        blockFrobNorm_nonneg _)] at habs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hsqr1 : 1 ≤ Real.sqrt (r : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hσBar_lo : 986 / 1000 ≤ σBar := by
    have : (14 / 1000 : ℝ) / Real.sqrt (r : ℝ) ≤ 14 / 1000 :=
      (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hsqr1).trans (by rw [div_one])
    linarith
  unfold qipmEta
  linarith

/-! ### Theorem 4: Per-Iteration Correctness (Formal and Informal) -/

/-- **Theorem 4 (formal)** (`main.tex:485-497`): under strict feasibility, full row rank of `A`,
`d(x, s, μ) ≤ η μ` (`η = χ = 0.01`, `ξ = 0.001`), and `σ = 1 - χ / √r`, the Newton system has a
unique solution `(Δx, Δy, Δs)`, and any approximate increments `(Δx̄, Δs̄)` satisfying the Theorem 4
error bounds yield `x_next, s_next ∈ int ℒ` with `d(x_next, s_next, μ̄) ≤ η μ̄` and
`μ̄ = (1 - α / √r) μ` for `0.005 ≤ α ≤ 0.014` (in particular `μ̄ ≤ (1 - 0.005 / √r) μ`). -/
theorem theorem4_per_iteration_correctness {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    (P : SOCP k m) {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s : BlockSpace k}
    (hfeas : P.IsStrictlyFeasible x y s)
    (hA : Function.Injective (Matrix.toEuclideanLin P.A.transpose))
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s) :
    let μ := dualityGap x s
    (∃! sol : BlockSpace k × EuclideanSpace ℝ (Fin m) × BlockSpace k,
      P.IsNewtonSolution x y s (qipmSigma r) μ sol.1 sol.2.1 sol.2.2) ∧
    (∀ (dx : BlockSpace k) (dy : EuclideanSpace ℝ (Fin m)) (ds dxHat dsHat : BlockSpace k),
      P.IsNewtonSolution x y s (qipmSigma r) μ dx dy ds →
      blockFrobNorm (dx - dxHat) ≤ qipmXi / matOpNorm (blockSqrtQuadRep (blockInv x)) →
      blockFrobNorm (ds - dsHat) ≤ qipmXi / (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) →
      let xNext := x + dxHat
      let sNext := s + dsHat
      let μBar := dualityGap xNext sNext
      xNext ∈ productLorentzConeInterior k ∧
      sNext ∈ productLorentzConeInterior k ∧
      centralPathDist xNext sNext μBar ≤ qipmEta * μBar ∧
      ∃ α : ℝ, (5 / 1000 : ℝ) ≤ α ∧ α ≤ 14 / 1000 ∧
        μBar = (1 - α / Real.sqrt (r : ℝ)) * μ) := by
  intro μ
  have hx := hfeas.2.1
  have hs := hfeas.2.2
  have hμ : 0 < μ := dualityGap_pos hr hx hs
  refine ⟨newton_system_exists_unique P hx (by norm_num [qipmEta]) (by norm_num [qipmEta])
    hμ hd hA (qipmSigma r) μ, ?_⟩
  intro dx dy ds dxHat dsHat hsol hdx hds xNext sNext μBar
  have herr := scaled_error_bounds hr hx hs (by norm_num [qipmEta]) (by norm_num [qipmEta])
    hd hdx hds
  have hL3 := lemma3_strict_feasibility hr hfeas hd hsol herr.1 herr.2
  have hL4 := lemma4_central_path_actual_gap hr hfeas hd hsol herr.1 herr.2
  have hL5 := lemma5_duality_gap_decrease hr hfeas hd hsol herr.1 herr.2
  set x'Next := blockUnit k + scaledDx x dxHat
  set s'Next := scaledS x s μ + scaledDs x dsHat μ
  have hxNext_eq : xNext = Matrix.toEuclideanLin (blockSqrtQuadRep x) x'Next := by
    dsimp only [xNext, x'Next]
    rw [map_add, unscale_scaledDx hx]
    congr 1
    apply blockSpace_ext; intro i
    rw [block_blockSqrtQuadRep_apply, block_blockUnit,
      sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior (hx i))]
  have hsNext_eq : sNext = μ • Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) s'Next := by
    dsimp only [sNext, s'Next]
    rw [map_add, smul_add, unscale_scaledDs (ne_of_gt hμ) hx]
    congr 1
    unfold scaledS
    rw [map_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hμ), one_smul, ← toEuclideanLin_mul,
      blockSqrtQuadRep_inv_mul hx, toEuclideanLin_one]
  have hxNext_int : xNext ∈ productLorentzConeInterior k := by
    rw [hxNext_eq]; exact blockSqrtQuadRep_maps_interior hx hL3.2.2.1
  have hsNext_int : sNext ∈ productLorentzConeInterior k := by
    rw [hsNext_eq]
    intro i
    rw [block_smul, mem_lorentzConeInterior_iff, head_smul, tail_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hμ]
    exact mul_lt_mul_of_pos_left
      (mem_lorentzConeInterior_iff.mp
        (blockSqrtQuadRep_maps_interior (blockInv_mem_interior hx) hL3.2.2.2 i)) hμ
  have hμBar_eq : μBar = dualityGap x'Next s'Next * μ := by
    dsimp only [μBar]
    rw [dualityGap_eq, dualityGap_eq, hxNext_eq, hsNext_eq, real_inner_smul_right,
      inner_blockSqrtQuadRep, ← toEuclideanLin_mul, blockSqrtQuadRep_mul_inv hx,
      toEuclideanLin_one]
    ring
  have hdist_unscaled : centralPathDist xNext sNext μBar ≤ qipmEta * μBar := by
    rw [hxNext_eq, hsNext_eq, hμBar_eq, mul_comm (dualityGap x'Next s'Next) μ,
      centralPathDist_scale_invariant hx hL3.2.2.1 hμ (dualityGap x'Next s'Next)]
    have hlt := mul_lt_mul_of_pos_left hL4 hμ
    linarith
  refine ⟨hxNext_int, hsNext_int, hdist_unscaled,
    (1 - dualityGap x'Next s'Next) * Real.sqrt (r : ℝ), ?_, ?_, ?_⟩
  · have hsqr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
    have h1 : 5 / 1000 / Real.sqrt (r : ℝ) ≤ 1 - dualityGap x'Next s'Next := by linarith [hL5.2]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsqr_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hsqr_pos)] at h2
  · have hsqr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
    have h1 : 1 - dualityGap x'Next s'Next ≤ 14 / 1000 / Real.sqrt (r : ℝ) := by linarith [hL5.1]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsqr_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hsqr_pos)] at h2
  · have hsqr_ne : Real.sqrt (r : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
    rw [mul_div_cancel_right₀ _ hsqr_ne, sub_sub_cancel, hμBar_eq]

/-- **Theorem 4 (informal)** (`thm:main`, `main.tex:396-407`): if `(x, y, s)` is strictly feasible
with `d(x, s, μ) ≤ η μ` and at distance at least `δ > 0` from the boundary of `ℒ` (i.e.,
`δ ≤ λ_min(x)` and `δ ≤ λ_min(s)`), then with constants `ξ' = 1 / 2000` and `α = 1 / 200`, any
`ξ' δ`-accurate Frobenius approximation `(Δx̄, Δs̄)` preserves strict feasibility and central-path
closeness while decreasing the duality gap to at most `(1 - α / √r) μ`. -/
theorem theorem4_informal_per_iteration {r m : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    (P : SOCP k m) {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s : BlockSpace k}
    {δ : ℝ} (hfeas : P.IsStrictlyFeasible x y s)
    (hA : Function.Injective (Matrix.toEuclideanLin P.A.transpose))
    (hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s)
    (hδ0 : 0 < δ) (hδx : δ ≤ blockMinEig hr x) (hδs : δ ≤ blockMinEig hr s) :
    ∃ (ξ' α : ℝ), 0 < ξ' ∧ 0 < α ∧
      (∃! sol : BlockSpace k × EuclideanSpace ℝ (Fin m) × BlockSpace k,
        P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) sol.1 sol.2.1 sol.2.2) ∧
      (∀ (dx : BlockSpace k) (dy : EuclideanSpace ℝ (Fin m)) (ds dxHat dsHat : BlockSpace k),
        P.IsNewtonSolution x y s (qipmSigma r) (dualityGap x s) dx dy ds →
        blockFrobNorm (dx - dxHat) ≤ ξ' * δ →
        blockFrobNorm (ds - dsHat) ≤ ξ' * δ →
        let xNext := x + dxHat
        let sNext := s + dsHat
        let μBar := dualityGap xNext sNext
        xNext ∈ productLorentzConeInterior k ∧
        sNext ∈ productLorentzConeInterior k ∧
        centralPathDist xNext sNext μBar ≤ qipmEta * μBar ∧
        μBar ≤ (1 - α / Real.sqrt (r : ℝ)) * dualityGap x s) := by
  refine ⟨1 / 2000, 5 / 1000, by norm_num, by norm_num, ?_⟩
  have hT4 := theorem4_per_iteration_correctness hr P hfeas hA hd
  refine ⟨hT4.1, ?_⟩
  intro dx dy ds dxHat dsHat hsol hdx hds xNext sNext μBar
  have hx := hfeas.2.1
  have hs := hfeas.2.2
  have hμ : 0 < dualityGap x s := dualityGap_pos hr hx hs
  have hdx' : blockFrobNorm (dx - dxHat) ≤ qipmXi / matOpNorm (blockSqrtQuadRep (blockInv x)) := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hx), blockSpecNorm_blockInv hr hx,
      div_inv_eq_mul]
    unfold qipmXi
    linarith
  have hds' : blockFrobNorm (ds - dsHat) ≤
      qipmXi / (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hs), blockSpecNorm_blockInv hr hs,
      div_eq_mul_inv, mul_inv, inv_inv]
    unfold qipmXi
    linarith
  rcases hT4.2 dx dy ds dxHat dsHat hsol hdx' hds' with ⟨hx', hs', hd', α, hα_lo, _, hμ_eq⟩
  refine ⟨hx', hs', hd', ?_⟩
  dsimp only [μBar, xNext, sNext]
  rw [hμ_eq]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hμ)
  have hdiv : (5 / 1000 : ℝ) / Real.sqrt (r : ℝ) ≤ α / Real.sqrt (r : ℝ) :=
    div_le_div_of_nonneg_right hα_lo (Real.sqrt_nonneg _)
  linarith

end Papers.arxiv_1908_06720
