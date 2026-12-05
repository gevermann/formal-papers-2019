module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1904_08715.MittagLefflerMatrix
public import Papers.arxiv_1904_08715.Preliminaries
public import Papers.arxiv_1904_08715.TrajectoryAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Frenet Apparatus for Diagonal Fractional Trajectories

Formalizes Section 5, Case `(1)` (`lines 659–708`) of Madhuri Patil and Sachin Bhalekar,
*Analysis of solution trajectories of linear fractional order systems* (`arXiv:1904.08715`,
`1.tex`), establishing the closed-form solutions, real
Mittag-Leffler power-kernel derivatives, speed, curvature, unit tangent, unit normal, linear
transformation relations, and equal-eigenvalue specialization $\lambda_1 = \lambda_2 = \lambda$ for
${}_0^C\mathrm{D}_t^\alpha X(t) = A X(t)$ ($0 < \alpha < 1$) with
$A = \begin{bmatrix} \lambda_1 & 0 \\ 0 & \lambda_2 \end{bmatrix}$ and for $Y(t)$ with
$Y(0) = X(t_1)$.

## Main declarations

- **Diagonal matrix and trajectories** (`EuclideanGeometry`, `Matrix`): `diagMat2`,
  `diagMat2_def`, `diagMat2_apply`, `diagMat2_zero_zero`, `diagMat2_zero_one`,
  `diagMat2_one_zero`, `diagMat2_one_one`, `diagMat2_det`, `smul_diagMat2`, `frenetDiagTraj`,
  `frenetDiagTraj_def`, `frenetDiagTraj_zero`, `frenetDiagTraj_eq`,
  `caputoDeriv_frenetDiagTraj`, `contDiffAt_frenetDiagTraj`, `frenetDiagRestartTraj`,
  `frenetDiagRestartTraj_def`, `frenetDiagRestartTraj_zero`, `frenetDiagRestartTraj_eq_mulVec`,
  `frenetDiagRestartTraj_eq`, `caputoDeriv_frenetDiagRestartTraj`,
  `contDiffAt_frenetDiagRestartTraj`.
- **Real derivative formulas and auxiliary $u_1$**: `hasDerivAt_real_mittagLefflerOne_rpow`,
  `hasDerivAt_real_mul_rpow_mittagLeffler`, `frenetDiagF`, `frenetDiagF_def`, `frenetDiagDF`,
  `frenetDiagDF_def`, `frenetDiagU1`, `frenetDiagU1_def`, `frenetDiagU1_self`.
- **Frenet apparatus and equal-eigenvalue specialization**: `curveSpeed_frenetDiagTraj`,
  `curveSpeed_frenetDiagRestartTraj`, `planarCurvature_frenetDiagTraj`,
  `planarCurvature_frenetDiagRestartTraj`, `planarCurvature_frenetDiagRestartTraj_eq_mul`,
  `planarUnitTangent_frenetDiagTraj`, `planarUnitTangent_frenetDiagRestartTraj`,
  `planarUnitTangent_frenetDiagRestartTraj_eq_mulVec`, `planarUnitNormal_frenetDiagTraj`,
  `planarUnitNormal_frenetDiagRestartTraj`, `planarUnitNormal_frenetDiagRestartTraj_eq_mulVec`,
  `curveSpeed_frenetDiagRestartTraj_of_eq`, `planarUnitTangent_frenetDiagRestartTraj_of_eq`,
  `planarUnitNormal_frenetDiagRestartTraj_of_eq`, `planarCurvature_frenetDiagTraj_of_eq`,
  `planarCurvature_frenetDiagRestartTraj_of_eq`.

## Source correspondence

- `1.tex`, Section 5, Case `(1)`:
  - Diagonal system $X(t)$ and restarted trajectory $Y(t)$ (`lines 659–664`): `diagMat2`,
    `frenetDiagTraj`, `frenetDiagTraj_eq`, `caputoDeriv_frenetDiagTraj`,
    `contDiffAt_frenetDiagTraj`, `frenetDiagRestartTraj`, `frenetDiagRestartTraj_eq`,
    `frenetDiagRestartTraj_eq_mulVec`, `caputoDeriv_frenetDiagRestartTraj`,
    `contDiffAt_frenetDiagRestartTraj`.
  - Speeds $\nu_1(t), \nu_2(t)$ (`lines 665–669`): `curveSpeed_frenetDiagTraj`,
    `curveSpeed_frenetDiagRestartTraj`.
  - Auxiliary $u_1(t)$ and curvatures $\kappa_1(t), \kappa_2(t)$ (`lines 670–678`):
    `hasDerivAt_real_mittagLefflerOne_rpow`, `hasDerivAt_real_mul_rpow_mittagLeffler`,
    `frenetDiagF`, `frenetDiagDF`, `frenetDiagU1`, `planarCurvature_frenetDiagTraj`,
    `planarCurvature_frenetDiagRestartTraj`, `planarCurvature_frenetDiagRestartTraj_eq_mul`.
  - Unit tangents $T_1(t), T_2(t)$ and unit normals $N_1(t), N_2(t)$ (`lines 679–704`):
    `planarUnitTangent_frenetDiagTraj`, `planarUnitTangent_frenetDiagRestartTraj`,
    `planarUnitTangent_frenetDiagRestartTraj_eq_mulVec`, `planarUnitNormal_frenetDiagTraj`,
    `planarUnitNormal_frenetDiagRestartTraj`, `planarUnitNormal_frenetDiagRestartTraj_eq_mulVec`.
  - Equal-eigenvalue specialization $\lambda_1 = \lambda_2 = \lambda$ (`lines 705–707`):
    `curveSpeed_frenetDiagRestartTraj_of_eq`, `planarUnitTangent_frenetDiagRestartTraj_of_eq`,
    `planarUnitNormal_frenetDiagRestartTraj_of_eq`, `planarCurvature_frenetDiagTraj_of_eq`,
    `planarCurvature_frenetDiagRestartTraj_of_eq`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_1904_08715

open EuclideanGeometry Matrix

section DiagonalMatrix

/-- Canonical $2 \times 2$ real diagonal matrix
$\mathrm{diag}(\lambda_1, \lambda_2) = \begin{bmatrix} \lambda_1 & 0 \\ 0 & \lambda_2 \end{bmatrix}$
with real eigenvalues $\lambda_1, \lambda_2$. -/
def diagMat2 (lam₁ lam₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![lam₁, lam₂]

/-- Definitional unfolding of `diagMat2`. -/
theorem diagMat2_def (lam₁ lam₂ : ℝ) :
    diagMat2 lam₁ lam₂ = Matrix.diagonal ![lam₁, lam₂] := rfl

/-- Entry formula for `diagMat2`. -/
theorem diagMat2_apply (lam₁ lam₂ : ℝ) (i j : Fin 2) :
    diagMat2 lam₁ lam₂ i j = Matrix.diagonal ![lam₁, lam₂] i j := rfl

@[simp, grind =] theorem diagMat2_zero_zero (lam₁ lam₂ : ℝ) : diagMat2 lam₁ lam₂ 0 0 = lam₁ := rfl
@[simp, grind =] theorem diagMat2_zero_one (lam₁ lam₂ : ℝ) : diagMat2 lam₁ lam₂ 0 1 = 0 := rfl
@[simp, grind =] theorem diagMat2_one_zero (lam₁ lam₂ : ℝ) : diagMat2 lam₁ lam₂ 1 0 = 0 := rfl
@[simp, grind =] theorem diagMat2_one_one (lam₁ lam₂ : ℝ) : diagMat2 lam₁ lam₂ 1 1 = lam₂ := rfl

/-- Determinant of `diagMat2 lam₁ lam₂` is $\lambda_1 \lambda_2$. -/
@[simp] theorem diagMat2_det (lam₁ lam₂ : ℝ) :
    (diagMat2 lam₁ lam₂).det = lam₁ * lam₂ := by
  rw [Matrix.det_fin_two]
  simp only [diagMat2_zero_zero, diagMat2_one_one, diagMat2_zero_one, diagMat2_one_zero]
  ring

/-- Scalar multiplication identity $s \cdot \mathrm{diag}(\lambda_1, \lambda_2) =
\mathrm{diag}(s \lambda_1, s \lambda_2)$. -/
@[simp] theorem smul_diagMat2 (s lam₁ lam₂ : ℝ) :
    s • diagMat2 lam₁ lam₂ = diagMat2 (s * lam₁) (s * lam₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]

end DiagonalMatrix

section Helpers

private lemma smul_diagMat2_eq_diagonal (s lam₁ lam₂ : ℝ) :
    s • diagMat2 lam₁ lam₂ = Matrix.diagonal ![lam₁ * s, lam₂ * s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagMat2_def, smul_eq_mul, mul_comm]

private lemma toLp_diagMat2_mulVec_pair (d₁ d₂ x₀ x₁ : ℝ) :
    WithLp.toLp 2 ((diagMat2 d₁ d₂).mulVec ![x₀, x₁]) =
      WithLp.toLp 2 ![x₀ * d₁, x₁ * d₂] := by
  ext i
  fin_cases i <;> (simp [diagMat2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

private lemma mittagLefflerOne_smul_diagMat2_rpow {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ s : ℝ) :
    mittagLefflerOne α ((s ^ α) • diagMat2 lam₁ lam₂) =
      diagMat2 (Real.mittagLefflerOne α (lam₁ * s ^ α))
        (Real.mittagLefflerOne α (lam₂ * s ^ α)) := by
  rw [smul_diagMat2_eq_diagonal, mittagLefflerOne_diagonal hα]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  rw [show (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
      ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply],
    show WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
  exact (hf.smul_const _).add (hg.smul_const _)

end Helpers

section Trajectories

/-- Planar trajectory $X(t) = E_\alpha(t^\alpha A) [c_1, c_2]^T$ in $\mathbb{R}^2$ of the
homogeneous linear Caputo fractional system with $A = \mathrm{diag}(\lambda_1, \lambda_2)$. -/
noncomputable def frenetDiagTraj (α lam₁ lam₂ c₁ c₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol α (diagMat2 lam₁ lam₂) ![c₁, c₂] t)

/-- Definitional unfolding of `frenetDiagTraj`. -/
theorem frenetDiagTraj_def (α lam₁ lam₂ c₁ c₂ t : ℝ) :
    frenetDiagTraj α lam₁ lam₂ c₁ c₂ t =
      WithLp.toLp 2 (linearFDESol α (diagMat2 lam₁ lam₂) ![c₁, c₂] t) := rfl

/-- Initial value $X(0) = [c_1, c_2]^T$ of `frenetDiagTraj` for $\alpha > 0$. -/
@[simp] theorem frenetDiagTraj_zero {α : ℝ} (hα : 0 < α) (lam₁ lam₂ c₁ c₂ : ℝ) :
    frenetDiagTraj α lam₁ lam₂ c₁ c₂ 0 = WithLp.toLp 2 ![c₁, c₂] := by
  rw [frenetDiagTraj_def, linearFDESol_zero hα]

/-- Closed-form coordinate representation of `frenetDiagTraj` for $\alpha > 0$:
$X(t) = [c_1 E_\alpha(\lambda_1 t^\alpha),\, c_2 E_\alpha(\lambda_2 t^\alpha)]^T$. -/
theorem frenetDiagTraj_eq {α : ℝ} (hα : 0 < α) (lam₁ lam₂ c₁ c₂ t : ℝ) :
    frenetDiagTraj α lam₁ lam₂ c₁ c₂ t =
      WithLp.toLp 2
        ![c₁ * Real.mittagLefflerOne α (lam₁ * t ^ α),
          c₂ * Real.mittagLefflerOne α (lam₂ * t ^ α)] := by
  rw [frenetDiagTraj_def, linearFDESol_def, mittagLefflerOne_smul_diagMat2_rpow hα,
    toLp_diagMat2_mulVec_pair]

/-- For $0 < \alpha < 1$ and $t > 0$, `frenetDiagTraj` solves
${}_0^C\mathrm{D}_t^\alpha X(t) = \mathrm{diag}(\lambda_1, \lambda_2)\, X(t)$. -/
theorem caputoDeriv_frenetDiagTraj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam₁ lam₂ c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t =
      WithLp.toLp 2
        ((diagMat2 lam₁ lam₂).mulVec (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ t))) := by
  rw [show frenetDiagTraj α lam₁ lam₂ c₁ c₂ = fun s ↦
      (WithLp.toLp 2 (linearFDESol α (diagMat2 lam₁ lam₂) ![c₁, c₂] s) :
        EuclideanSpace ℝ (Fin 2)) from funext (frenetDiagTraj_def α lam₁ lam₂ c₁ c₂)]
  exact caputoDeriv_toLp_linearFDESol hα0 hα1 (diagMat2 lam₁ lam₂) ![c₁, c₂] ht

/-- For $\alpha > 0$ and $t > 0$, `frenetDiagTraj` is $C^2$ at $t$. -/
theorem contDiffAt_frenetDiagTraj {α : ℝ} (hα : 0 < α) (lam₁ lam₂ c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t := by
  have hml : ContDiff ℝ 2 (Real.mittagLefflerOne α) :=
    (Real.contDiff_mittagLefflerOne hα).of_le (by norm_num)
  have hrpow : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ α) t :=
    (Real.contDiffAt_rpow_const_of_ne ht.ne').of_le le_top
  have hml₁ : ContDiffAt ℝ 2 (fun r : ℝ ↦ Real.mittagLefflerOne α (lam₁ * r ^ α)) t :=
    hml.contDiffAt.comp t (contDiffAt_const.mul hrpow)
  have hml₂ : ContDiffAt ℝ 2 (fun r : ℝ ↦ Real.mittagLefflerOne α (lam₂ * r ^ α)) t :=
    hml.contDiffAt.comp t (contDiffAt_const.mul hrpow)
  rw [show frenetDiagTraj α lam₁ lam₂ c₁ c₂ = fun r ↦
      (c₁ * Real.mittagLefflerOne α (lam₁ * r ^ α)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (c₂ * Real.mittagLefflerOne α (lam₂ * r ^ α)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
    ext r i
    rw [frenetDiagTraj_eq hα lam₁ lam₂ c₁ c₂ r]
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
  exact ((contDiffAt_const.mul hml₁).smul contDiffAt_const).add
    ((contDiffAt_const.mul hml₂).smul contDiffAt_const)

/-- Restarted planar trajectory $Y(t) = E_\alpha(t^\alpha A) X(t_1)$ in $\mathbb{R}^2$ with
$A = \mathrm{diag}(\lambda_1, \lambda_2)$ and $Y(0) = X(t_1)$. -/
noncomputable def frenetDiagRestartTraj (α lam₁ lam₂ c₁ c₂ t₁ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol α (diagMat2 lam₁ lam₂)
    (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ t₁)) t)

/-- Definitional unfolding of `frenetDiagRestartTraj`. -/
theorem frenetDiagRestartTraj_def (α lam₁ lam₂ c₁ c₂ t₁ t : ℝ) :
    frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ t =
      WithLp.toLp 2 (linearFDESol α (diagMat2 lam₁ lam₂)
        (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ t₁)) t) := rfl

/-- Initial value $Y(0) = X(t_1)$ of `frenetDiagRestartTraj` for $\alpha > 0$. -/
@[simp] theorem frenetDiagRestartTraj_zero {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) :
    frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ 0 =
      frenetDiagTraj α lam₁ lam₂ c₁ c₂ t₁ := by
  rw [frenetDiagRestartTraj_def, linearFDESol_zero hα, WithLp.toLp_ofLp]

/-- Linear transformation law
$Y(t) = \mathrm{diag}(E_\alpha(\lambda_1 t_1^\alpha), E_\alpha(\lambda_2 t_1^\alpha)) X(t)$
for $\alpha > 0$. -/
theorem frenetDiagRestartTraj_eq_mulVec {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ t : ℝ) :
    frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ t =
      WithLp.toLp 2
        ((diagMat2 (Real.mittagLefflerOne α (lam₁ * t₁ ^ α))
            (Real.mittagLefflerOne α (lam₂ * t₁ ^ α))).mulVec
          (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ t))) := by
  rw [frenetDiagRestartTraj_def, frenetDiagTraj_def, frenetDiagTraj_def,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    linearFDESol_def, linearFDESol_def, linearFDESol_def, Matrix.mulVec_mulVec,
    mittagLefflerOne_smul_commute, ← Matrix.mulVec_mulVec,
    mittagLefflerOne_smul_diagMat2_rpow hα]

/-- Closed-form coordinate representation of `frenetDiagRestartTraj` for $\alpha > 0$:
$Y(t) = [c_1 E_\alpha(\lambda_1 t_1^\alpha) E_\alpha(\lambda_1 t^\alpha),\,
c_2 E_\alpha(\lambda_2 t_1^\alpha) E_\alpha(\lambda_2 t^\alpha)]^T$. -/
theorem frenetDiagRestartTraj_eq {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ t : ℝ) :
    frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ t =
      WithLp.toLp 2
        ![c₁ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
            Real.mittagLefflerOne α (lam₁ * t ^ α),
          c₂ * Real.mittagLefflerOne α (lam₂ * t₁ ^ α) *
            Real.mittagLefflerOne α (lam₂ * t ^ α)] := by
  rw [frenetDiagRestartTraj_eq_mulVec hα, frenetDiagTraj_eq hα, WithLp.ofLp_toLp,
    toLp_diagMat2_mulVec_pair]
  ext i
  fin_cases i <;> simp <;> ring

/-- For $0 < \alpha < 1$ and $t > 0$, `frenetDiagRestartTraj` solves
${}_0^C\mathrm{D}_t^\alpha Y(t) = \mathrm{diag}(\lambda_1, \lambda_2)\, Y(t)$. -/
theorem caputoDeriv_frenetDiagRestartTraj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      WithLp.toLp 2
        ((diagMat2 lam₁ lam₂).mulVec
          (WithLp.ofLp (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ t))) := by
  rw [show frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ = fun s ↦
      (WithLp.toLp 2 (linearFDESol α (diagMat2 lam₁ lam₂)
        (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ t₁)) s) :
        EuclideanSpace ℝ (Fin 2)) from funext (frenetDiagRestartTraj_def α lam₁ lam₂ c₁ c₂ t₁)]
  exact caputoDeriv_toLp_linearFDESol hα0 hα1 (diagMat2 lam₁ lam₂) _ ht

/-- For $\alpha > 0$ and $t > 0$, `frenetDiagRestartTraj` is $C^2$ at $t$. -/
theorem contDiffAt_frenetDiagRestartTraj {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t := by
  let D := diagMat2 (Real.mittagLefflerOne α (lam₁ * t₁ ^ α))
    (Real.mittagLefflerOne α (lam₂ * t₁ ^ α))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin D).toContinuousLinearMap
  rw [show frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ =
      fun s ↦ L (frenetDiagTraj α lam₁ lam₂ c₁ c₂ s) from by
    ext s i
    rw [frenetDiagRestartTraj_eq_mulVec hα lam₁ lam₂ c₁ c₂ t₁ s]
    simp [L, D, Matrix.toLpLin_apply]]
  exact L.contDiff.contDiffAt.comp t (contDiffAt_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht)

end Trajectories

section DerivativesAndAuxiliary

/-- Real Mittag-Leffler power-kernel derivative on $(0, \infty)$ for $\alpha > 0$:
$\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(\lambda t^\alpha) =
\lambda t^{\alpha - 1} E_{\alpha, \alpha}(\lambda t^\alpha)$. -/
theorem hasDerivAt_real_mittagLefflerOne_rpow {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ Real.mittagLefflerOne α (lam * r ^ α))
      (lam * t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α)) t :=
  Real.hasDerivAt_mittagLefflerOne_mul_rpow hα lam ht

/-- Second real Mittag-Leffler power-kernel derivative on $(0, \infty)$ for $\alpha > 0$:
$\frac{\mathrm{d}}{\mathrm{d}t}
\bigl(\lambda t^{\alpha - 1} E_{\alpha, \alpha}(\lambda t^\alpha)\bigr) =
\lambda t^{\alpha - 2} E_{\alpha, \alpha - 1}(\lambda t^\alpha)$. -/
theorem hasDerivAt_real_mul_rpow_mittagLeffler {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ lam * r ^ (α - 1) * Real.mittagLeffler α α (lam * r ^ α))
      (lam * t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α)) t := by
  have hd := (Real.hasDerivAt_rpow_mul_prabhakar hα α 1 lam ht).const_mul lam
  rw [show (fun r : ℝ ↦ lam * (r ^ (α - 1) * Real.prabhakar α α 1 (lam * r ^ α))) =
      fun r : ℝ ↦ lam * r ^ (α - 1) * Real.mittagLeffler α α (lam * r ^ α) from by
    ext r; rw [Real.prabhakar_one_gamma]; ring] at hd
  refine hd.congr_deriv ?_
  rw [Real.prabhakar_one_gamma]; ring

/-- First-derivative factor $\lambda t^{\alpha - 1} E_{\alpha, \alpha}(\lambda t^\alpha)$ of the
real Mittag-Leffler kernel $E_\alpha(\lambda t^\alpha)$. -/
noncomputable def frenetDiagF (α lam t : ℝ) : ℝ :=
  lam * t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α)

/-- Definitional unfolding of `frenetDiagF`. -/
theorem frenetDiagF_def (α lam t : ℝ) :
    frenetDiagF α lam t = lam * t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α) := rfl

/-- Second-derivative factor $\lambda t^{\alpha - 2} E_{\alpha, \alpha - 1}(\lambda t^\alpha)$ of
the real Mittag-Leffler kernel $E_\alpha(\lambda t^\alpha)$. -/
noncomputable def frenetDiagDF (α lam t : ℝ) : ℝ :=
  lam * t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α)

/-- Definitional unfolding of `frenetDiagDF`. -/
theorem frenetDiagDF_def (α lam t : ℝ) :
    frenetDiagDF α lam t =
      lam * t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α) := rfl

/-- Auxiliary Wronskian factor
$u_1(t) = f_1(t) f_2'(t) - f_2(t) f_1'(t)$ where
$f_i(t) = \lambda_i t^{\alpha - 1} E_{\alpha, \alpha}(\lambda_i t^\alpha)$. -/
noncomputable def frenetDiagU1 (α lam₁ lam₂ t : ℝ) : ℝ :=
  frenetDiagF α lam₁ t * frenetDiagDF α lam₂ t -
    frenetDiagF α lam₂ t * frenetDiagDF α lam₁ t

/-- Definitional unfolding of `frenetDiagU1`. -/
theorem frenetDiagU1_def (α lam₁ lam₂ t : ℝ) :
    frenetDiagU1 α lam₁ lam₂ t =
      frenetDiagF α lam₁ t * frenetDiagDF α lam₂ t -
        frenetDiagF α lam₂ t * frenetDiagDF α lam₁ t := rfl

/-- When $\lambda_1 = \lambda_2 = \lambda$, the auxiliary Wronskian factor $u_1(t)$ vanishes
identically. -/
@[simp] theorem frenetDiagU1_self (α lam t : ℝ) :
    frenetDiagU1 α lam lam t = 0 :=
  sub_self _

end DerivativesAndAuxiliary

section FrenetApparatus

private lemma hasDerivAt_frenetDiagTraj_coords {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 0)
        (c₁ * frenetDiagF α lam₁ t) t ∧
      HasDerivAt (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 1)
        (c₂ * frenetDiagF α lam₂ t) t := by
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 0) =
        fun s ↦ c₁ * Real.mittagLefflerOne α (lam₁ * s ^ α) from by
      ext s; rw [frenetDiagTraj_eq hα]; simp]
    exact (hasDerivAt_real_mittagLefflerOne_rpow hα lam₁ ht).const_mul c₁
  · rw [show (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 1) =
        fun s ↦ c₂ * Real.mittagLefflerOne α (lam₂ * s ^ α) from by
      ext s; rw [frenetDiagTraj_eq hα]; simp]
    exact (hasDerivAt_real_mittagLefflerOne_rpow hα lam₂ ht).const_mul c₂

private lemma hasDerivAt_frenetDiagRestartTraj_coords {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ s 0)
        (c₁ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α) * frenetDiagF α lam₁ t) t ∧
      HasDerivAt (fun s ↦ frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ s 1)
        (c₂ * Real.mittagLefflerOne α (lam₂ * t₁ ^ α) * frenetDiagF α lam₂ t) t := by
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ s 0) =
        fun s ↦ (c₁ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α)) *
          Real.mittagLefflerOne α (lam₁ * s ^ α) from by
      ext s; rw [frenetDiagRestartTraj_eq hα]; simp]
    exact (hasDerivAt_real_mittagLefflerOne_rpow hα lam₁ ht).const_mul _
  · rw [show (fun s ↦ frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ s 1) =
        fun s ↦ (c₂ * Real.mittagLefflerOne α (lam₂ * t₁ ^ α)) *
          Real.mittagLefflerOne α (lam₂ * s ^ α) from by
      ext s; rw [frenetDiagRestartTraj_eq hα]; simp]
    exact (hasDerivAt_real_mittagLefflerOne_rpow hα lam₂ ht).const_mul _

/-- Speed formula $\nu_1(t) = \sqrt{(c_1 \lambda_1 t^{\alpha - 1}
E_{\alpha, \alpha}(\lambda_1 t^\alpha))^2 + (c_2 \lambda_2 t^{\alpha - 1}
E_{\alpha, \alpha}(\lambda_2 t^\alpha))^2}$ for $\alpha > 0$ and $t > 0$. -/
theorem curveSpeed_frenetDiagTraj {α : ℝ} (hα : 0 < α) (lam₁ lam₂ c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t =
      Real.sqrt
        ((c₁ * (lam₁ * t ^ (α - 1) * Real.mittagLeffler α α (lam₁ * t ^ α))) ^ 2 +
          (c₂ * (lam₂ * t ^ (α - 1) * Real.mittagLeffler α α (lam₂ * t ^ α))) ^ 2) := by
  have hd := hasDerivAt_frenetDiagTraj_coords hα lam₁ lam₂ c₁ c₂ ht
  rw [curveSpeed_fin_two_eq_sqrt
      ((contDiffAt_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht).differentiableAt (by norm_num)),
    hd.1.deriv, hd.2.deriv, frenetDiagF_def, frenetDiagF_def]

/-- Speed formula $\nu_2(t) = \sqrt{(c_1 E_\alpha(\lambda_1 t_1^\alpha) \lambda_1 t^{\alpha - 1}
E_{\alpha, \alpha}(\lambda_1 t^\alpha))^2 + (c_2 E_\alpha(\lambda_2 t_1^\alpha) \lambda_2
t^{\alpha - 1} E_{\alpha, \alpha}(\lambda_2 t^\alpha))^2}$ for $\alpha > 0$ and $t > 0$. -/
theorem curveSpeed_frenetDiagRestartTraj {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      Real.sqrt
        ((c₁ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
            (lam₁ * t ^ (α - 1) * Real.mittagLeffler α α (lam₁ * t ^ α))) ^ 2 +
          (c₂ * Real.mittagLefflerOne α (lam₂ * t₁ ^ α) *
            (lam₂ * t ^ (α - 1) * Real.mittagLeffler α α (lam₂ * t ^ α))) ^ 2) := by
  have hd := hasDerivAt_frenetDiagRestartTraj_coords hα lam₁ lam₂ c₁ c₂ t₁ ht
  rw [curveSpeed_fin_two_eq_sqrt
      ((contDiffAt_frenetDiagRestartTraj hα lam₁ lam₂ c₁ c₂ t₁ ht).differentiableAt
        (by norm_num)),
    hd.1.deriv, hd.2.deriv, frenetDiagF_def, frenetDiagF_def]

/-- Curvature formula $\kappa_1(t) = \lvert c_1 c_2 u_1(t) / \nu_1(t)^3 \rvert$ for
$\alpha > 0$ and $t > 0$. -/
theorem planarCurvature_frenetDiagTraj {α : ℝ} (hα : 0 < α) (lam₁ lam₂ c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarCurvature (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t =
      |c₁ * c₂ * frenetDiagU1 α lam₁ lam₂ t /
        curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t ^ 3| := by
  have hd := hasDerivAt_frenetDiagTraj_coords hα lam₁ lam₂ c₁ c₂ ht
  have hev0 : deriv (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 0) =ᶠ[𝓝 t]
      fun s ↦ c₁ * frenetDiagF α lam₁ s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
      using (hasDerivAt_frenetDiagTraj_coords hα lam₁ lam₂ c₁ c₂ hs).1.deriv
  have hev1 : deriv (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 1) =ᶠ[𝓝 t]
      fun s ↦ c₂ * frenetDiagF α lam₂ s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
      using (hasDerivAt_frenetDiagTraj_coords hα lam₁ lam₂ c₁ c₂ hs).2.deriv
  have hd2_0 : deriv (deriv (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 0)) t =
      c₁ * frenetDiagDF α lam₁ t := by
    rw [hev0.deriv_eq]
    exact ((hasDerivAt_real_mul_rpow_mittagLeffler hα lam₁ ht).const_mul c₁).deriv
  have hd2_1 : deriv (deriv (fun s ↦ frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 1)) t =
      c₂ * frenetDiagDF α lam₂ t := by
    rw [hev1.deriv_eq]
    exact ((hasDerivAt_real_mul_rpow_mittagLeffler hα lam₂ ht).const_mul c₂).deriv
  rw [planarCurvature_eq_abs_det_div_cube (contDiffAt_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht),
    hd.1.deriv, hd.2.deriv, hd2_0, hd2_1, abs_div,
    abs_of_nonneg (pow_nonneg (curveSpeed_nonneg _ _) 3), frenetDiagU1_def]
  congr 2
  ring

/-- Curvature formula $\kappa_2(t) = \lvert c_1 c_2 E_\alpha(\lambda_1 t_1^\alpha)
E_\alpha(\lambda_2 t_1^\alpha) u_1(t) / \nu_2(t)^3 \rvert$ for $\alpha > 0$ and $t > 0$. -/
theorem planarCurvature_frenetDiagRestartTraj {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    planarCurvature (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      |c₁ * c₂ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
          Real.mittagLefflerOne α (lam₂ * t₁ ^ α) * frenetDiagU1 α lam₁ lam₂ t /
        curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t ^ 3| := by
  let D := diagMat2 (Real.mittagLefflerOne α (lam₁ * t₁ ^ α))
    (Real.mittagLefflerOne α (lam₂ * t₁ ^ α))
  have hY : frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ =
      fun s ↦ WithLp.toLp 2 (D.mulVec (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ s))) :=
    funext fun s ↦ frenetDiagRestartTraj_eq_mulVec hα lam₁ lam₂ c₁ c₂ t₁ s
  rw [hY, planarCurvature_mulVec_curve D (contDiffAt_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht),
    planarCurvature_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht]
  set ν₁ := curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t
  set ν₂ := curveSpeed
    (fun s ↦ WithLp.toLp 2 (D.mulVec (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ s)))) t
  have hdet : |D.det| = |Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
      Real.mittagLefflerOne α (lam₂ * t₁ ^ α)| := by
    simp [D]
  rw [hdet]
  by_cases hν₁ : ν₁ = 0
  · have hdX : deriv (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t = 0 := by
      dsimp only [ν₁] at hν₁
      exact norm_eq_zero.mp (by rwa [curveSpeed_def] at hν₁)
    have hν₂ : ν₂ = 0 := by
      dsimp only [ν₂]
      rw [curveSpeed_def,
        deriv_mulVec_curve D
          ((contDiffAt_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht).differentiableAt (by norm_num)),
        hdX]
      simp
    simp [hν₁, hν₂]
  · change |Real.mittagLefflerOne α (lam₁ * t₁ ^ α) * Real.mittagLefflerOne α (lam₂ * t₁ ^ α)| *
        (ν₁ ^ 3 / ν₂ ^ 3) *
        |c₁ * c₂ * frenetDiagU1 α lam₁ lam₂ t / ν₁ ^ 3| =
      |c₁ * c₂ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
          Real.mittagLefflerOne α (lam₂ * t₁ ^ α) * frenetDiagU1 α lam₁ lam₂ t / ν₂ ^ 3|
    rw [← abs_of_nonneg (div_nonneg (pow_nonneg (curveSpeed_nonneg _ _) 3)
        (pow_nonneg (curveSpeed_nonneg _ _) 3)),
      ← abs_mul, ← abs_mul]
    congr 1
    field_simp [hν₁]
    ring

/-- Curvature scaling relation $\kappa_2(t) = \lvert E_\alpha(\lambda_1 t_1^\alpha)
E_\alpha(\lambda_2 t_1^\alpha) \nu_1(t)^3 / \nu_2(t)^3 \rvert\, \kappa_1(t)$ for $\alpha > 0$,
$t > 0$, and $\nu_1(t) \neq 0$. -/
theorem planarCurvature_frenetDiagRestartTraj_eq_mul {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hν₁ : curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t ≠ 0) :
    planarCurvature (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      |Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
          Real.mittagLefflerOne α (lam₂ * t₁ ^ α) *
          curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t ^ 3 /
        curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t ^ 3| *
        planarCurvature (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t := by
  rw [planarCurvature_frenetDiagRestartTraj hα lam₁ lam₂ c₁ c₂ t₁ ht,
    planarCurvature_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht, ← abs_mul]
  congr 1
  field_simp [pow_ne_zero 3 hν₁]

/-- Unit tangent vector $T_1(t)$ of $X(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitTangent_frenetDiagTraj {α : ℝ} (hα : 0 < α) (lam₁ lam₂ c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarUnitTangent (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t =
      (curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t)⁻¹ •
        WithLp.toLp 2
          ![c₁ * (lam₁ * t ^ (α - 1) * Real.mittagLeffler α α (lam₁ * t ^ α)),
            c₂ * (lam₂ * t ^ (α - 1) * Real.mittagLeffler α α (lam₂ * t ^ α))] := by
  have hd := hasDerivAt_frenetDiagTraj_coords hα lam₁ lam₂ c₁ c₂ ht
  have hv := (hasDerivAt_toLp_fin2 hd.1 hd.2).deriv
  rw [show (fun s ↦ WithLp.toLp 2
      ![frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 0, frenetDiagTraj α lam₁ lam₂ c₁ c₂ s 1]) =
      frenetDiagTraj α lam₁ lam₂ c₁ c₂ from by ext s i; fin_cases i <;> rfl] at hv
  rw [planarUnitTangent_def, ← curveSpeed_def, hv, frenetDiagF_def, frenetDiagF_def]

/-- Unit tangent vector $T_2(t)$ of $Y(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitTangent_frenetDiagRestartTraj {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    planarUnitTangent (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      (curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t)⁻¹ •
        WithLp.toLp 2
          ![c₁ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
              (lam₁ * t ^ (α - 1) * Real.mittagLeffler α α (lam₁ * t ^ α)),
            c₂ * Real.mittagLefflerOne α (lam₂ * t₁ ^ α) *
              (lam₂ * t ^ (α - 1) * Real.mittagLeffler α α (lam₂ * t ^ α))] := by
  have hd := hasDerivAt_frenetDiagRestartTraj_coords hα lam₁ lam₂ c₁ c₂ t₁ ht
  have hv := (hasDerivAt_toLp_fin2 hd.1 hd.2).deriv
  rw [show (fun s ↦ WithLp.toLp 2
      ![frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ s 0,
        frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ s 1]) =
      frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ from by ext s i; fin_cases i <;> rfl] at hv
  rw [planarUnitTangent_def, ← curveSpeed_def, hv, frenetDiagF_def, frenetDiagF_def]

/-- Linear transformation law
$T_2(t) = \frac{\nu_1(t)}{\nu_2(t)}
\mathrm{diag}(E_\alpha(\lambda_1 t_1^\alpha), E_\alpha(\lambda_2 t_1^\alpha)) T_1(t)$
for $\alpha > 0$, $t > 0$, and $\nu_2(t) \neq 0$. -/
theorem planarUnitTangent_frenetDiagRestartTraj_eq_mulVec {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hν₂ : curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t ≠ 0) :
    planarUnitTangent (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      (curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t /
        curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t) •
        WithLp.toLp 2
          ((diagMat2 (Real.mittagLefflerOne α (lam₁ * t₁ ^ α))
              (Real.mittagLefflerOne α (lam₂ * t₁ ^ α))).mulVec
            (WithLp.ofLp (planarUnitTangent (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t))) := by
  by_cases hν₁ : curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t = 0
  · have hdX : deriv (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t = 0 :=
      norm_eq_zero.mp (by rwa [curveSpeed_def] at hν₁)
    have hT₁ : planarUnitTangent (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t = 0 := by
      simp [planarUnitTangent_def, hdX]
    rw [hν₁, hT₁, zero_div, zero_smul]
    have hY : frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ =
        fun s ↦ WithLp.toLp 2
          ((diagMat2 (Real.mittagLefflerOne α (lam₁ * t₁ ^ α))
              (Real.mittagLefflerOne α (lam₂ * t₁ ^ α))).mulVec
            (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ s))) :=
      funext fun s ↦ frenetDiagRestartTraj_eq_mulVec hα lam₁ lam₂ c₁ c₂ t₁ s
    have hdY : deriv (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t = 0 := by
      rw [hY, deriv_mulVec_curve _
        ((contDiffAt_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht).differentiableAt (by norm_num)),
        hdX]
      simp
    simp [planarUnitTangent_def, hdY]
  · rw [planarUnitTangent_frenetDiagRestartTraj hα lam₁ lam₂ c₁ c₂ t₁ ht,
      planarUnitTangent_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hν₁, hν₂]

/-- Unit normal vector $N_1(t)$ of $X(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitNormal_frenetDiagTraj {α : ℝ} (hα : 0 < α) (lam₁ lam₂ c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarUnitNormal (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t =
      (curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t)⁻¹ •
        WithLp.toLp 2
          ![-(c₂ * (lam₂ * t ^ (α - 1) * Real.mittagLeffler α α (lam₂ * t ^ α))),
            c₁ * (lam₁ * t ^ (α - 1) * Real.mittagLeffler α α (lam₁ * t ^ α))] := by
  rw [planarUnitNormal_def, planarUnitTangent_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht, rot90_smul]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Unit normal vector $N_2(t)$ of $Y(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitNormal_frenetDiagRestartTraj {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    planarUnitNormal (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      (curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t)⁻¹ •
        WithLp.toLp 2
          ![-(c₂ * Real.mittagLefflerOne α (lam₂ * t₁ ^ α) *
              (lam₂ * t ^ (α - 1) * Real.mittagLeffler α α (lam₂ * t ^ α))),
            c₁ * Real.mittagLefflerOne α (lam₁ * t₁ ^ α) *
              (lam₁ * t ^ (α - 1) * Real.mittagLeffler α α (lam₁ * t ^ α))] := by
  rw [planarUnitNormal_def, planarUnitTangent_frenetDiagRestartTraj hα lam₁ lam₂ c₁ c₂ t₁ ht,
    rot90_smul]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Linear transformation law
$N_2(t) = \frac{\nu_1(t)}{\nu_2(t)}
\mathrm{diag}(E_\alpha(\lambda_2 t_1^\alpha), E_\alpha(\lambda_1 t_1^\alpha)) N_1(t)$
for $\alpha > 0$, $t > 0$, and $\nu_2(t) \neq 0$. -/
theorem planarUnitNormal_frenetDiagRestartTraj_eq_mulVec {α : ℝ} (hα : 0 < α)
    (lam₁ lam₂ c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hν₂ : curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t ≠ 0) :
    planarUnitNormal (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t =
      (curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t /
        curveSpeed (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t) •
        WithLp.toLp 2
          ((diagMat2 (Real.mittagLefflerOne α (lam₂ * t₁ ^ α))
              (Real.mittagLefflerOne α (lam₁ * t₁ ^ α))).mulVec
            (WithLp.ofLp (planarUnitNormal (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t))) := by
  by_cases hν₁ : curveSpeed (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t = 0
  · have hdX : deriv (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t = 0 :=
      norm_eq_zero.mp (by rwa [curveSpeed_def] at hν₁)
    have hN₁ : planarUnitNormal (frenetDiagTraj α lam₁ lam₂ c₁ c₂) t = 0 := by
      simp [planarUnitNormal_def, planarUnitTangent_def, hdX]
    rw [hν₁, hN₁, zero_div, zero_smul]
    have hY : frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁ =
        fun s ↦ WithLp.toLp 2
          ((diagMat2 (Real.mittagLefflerOne α (lam₁ * t₁ ^ α))
              (Real.mittagLefflerOne α (lam₂ * t₁ ^ α))).mulVec
            (WithLp.ofLp (frenetDiagTraj α lam₁ lam₂ c₁ c₂ s))) :=
      funext fun s ↦ frenetDiagRestartTraj_eq_mulVec hα lam₁ lam₂ c₁ c₂ t₁ s
    have hdY : deriv (frenetDiagRestartTraj α lam₁ lam₂ c₁ c₂ t₁) t = 0 := by
      rw [hY, deriv_mulVec_curve _
        ((contDiffAt_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht).differentiableAt (by norm_num)),
        hdX]
      simp
    simp [planarUnitNormal_def, planarUnitTangent_def, hdY]
  · rw [planarUnitNormal_frenetDiagRestartTraj hα lam₁ lam₂ c₁ c₂ t₁ ht,
      planarUnitNormal_frenetDiagTraj hα lam₁ lam₂ c₁ c₂ ht]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hν₁, hν₂]

end FrenetApparatus

section EqualEigenvalueSpecialization

/-- Equal-eigenvalue speed specialization: when $\lambda_1 = \lambda_2 = \lambda$ and
$0 < \alpha < 1$, $\nu_2(t) = E_\alpha(\lambda t_1^\alpha)\, \nu_1(t)$ for $t > 0$. -/
theorem curveSpeed_frenetDiagRestartTraj_of_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    curveSpeed (frenetDiagRestartTraj α lam lam c₁ c₂ t₁) t =
      Real.mittagLefflerOne α (lam * t₁ ^ α) *
        curveSpeed (frenetDiagTraj α lam lam c₁ c₂) t := by
  rw [curveSpeed_frenetDiagRestartTraj hα0 lam lam c₁ c₂ t₁ ht,
    curveSpeed_frenetDiagTraj hα0 lam lam c₁ c₂ ht]
  set w := Real.mittagLefflerOne α (lam * t₁ ^ α)
  set f := lam * t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α)
  have hw_pos : 0 < w := mittagLefflerOne_pos_of_lt_one hα0 hα1 (lam * t₁ ^ α)
  rw [show (c₁ * w * f) ^ 2 + (c₂ * w * f) ^ 2 = w ^ 2 * ((c₁ * f) ^ 2 + (c₂ * f) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw_pos.le]

/-- Equal-eigenvalue unit-tangent invariance: when $\lambda_1 = \lambda_2 = \lambda$,
$0 < \alpha < 1$, $t > 0$, and $\nu_1(t) > 0$, $T_2(t) = T_1(t)$. -/
theorem planarUnitTangent_frenetDiagRestartTraj_of_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hν₁ : 0 < curveSpeed (frenetDiagTraj α lam lam c₁ c₂) t) :
    planarUnitTangent (frenetDiagRestartTraj α lam lam c₁ c₂ t₁) t =
      planarUnitTangent (frenetDiagTraj α lam lam c₁ c₂) t := by
  set w := Real.mittagLefflerOne α (lam * t₁ ^ α)
  have hw_pos : 0 < w := mittagLefflerOne_pos_of_lt_one hα0 hα1 (lam * t₁ ^ α)
  have hν₂_eq : curveSpeed (frenetDiagRestartTraj α lam lam c₁ c₂ t₁) t =
      w * curveSpeed (frenetDiagTraj α lam lam c₁ c₂) t :=
    curveSpeed_frenetDiagRestartTraj_of_eq hα0 hα1 lam c₁ c₂ t₁ ht
  have hν₂_ne : curveSpeed (frenetDiagRestartTraj α lam lam c₁ c₂ t₁) t ≠ 0 := by
    rw [hν₂_eq]
    exact (mul_pos hw_pos hν₁).ne'
  rw [planarUnitTangent_frenetDiagRestartTraj_eq_mulVec hα0 lam lam c₁ c₂ t₁ ht hν₂_ne, hν₂_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hw_pos.ne'] <;>
    rfl

/-- Equal-eigenvalue unit-normal invariance: when $\lambda_1 = \lambda_2 = \lambda$,
$0 < \alpha < 1$, $t > 0$, and $\nu_1(t) > 0$, $N_2(t) = N_1(t)$. -/
theorem planarUnitNormal_frenetDiagRestartTraj_of_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hν₁ : 0 < curveSpeed (frenetDiagTraj α lam lam c₁ c₂) t) :
    planarUnitNormal (frenetDiagRestartTraj α lam lam c₁ c₂ t₁) t =
      planarUnitNormal (frenetDiagTraj α lam lam c₁ c₂) t := by
  rw [planarUnitNormal_def, planarUnitNormal_def,
    planarUnitTangent_frenetDiagRestartTraj_of_eq hα0 hα1 lam c₁ c₂ t₁ ht hν₁]

/-- Equal-eigenvalue curvature vanishing for $X(t)$: when $\lambda_1 = \lambda_2 = \lambda$ and
$\alpha > 0$, $\kappa_1(t) = 0$ for $t > 0$. -/
theorem planarCurvature_frenetDiagTraj_of_eq {α : ℝ} (hα : 0 < α)
    (lam c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    planarCurvature (frenetDiagTraj α lam lam c₁ c₂) t = 0 := by
  rw [planarCurvature_frenetDiagTraj hα lam lam c₁ c₂ ht, frenetDiagU1_self]
  simp

/-- Equal-eigenvalue curvature vanishing for $Y(t)$: when $\lambda_1 = \lambda_2 = \lambda$ and
$\alpha > 0$, $\kappa_2(t) = 0$ for $t > 0$. -/
theorem planarCurvature_frenetDiagRestartTraj_of_eq {α : ℝ} (hα : 0 < α)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    planarCurvature (frenetDiagRestartTraj α lam lam c₁ c₂ t₁) t = 0 := by
  rw [planarCurvature_frenetDiagRestartTraj hα lam lam c₁ c₂ t₁ ht, frenetDiagU1_self]
  simp

end EqualEigenvalueSpecialization

end Papers.arxiv_1904_08715
