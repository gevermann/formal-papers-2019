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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Frenet Apparatus for Repeated-Eigenvalue Jordan Fractional Trajectories

Formalizes Section 5, Case `(2)` (`lines 710–759`) of Madhuri Patil and Sachin Bhalekar,
*Analysis of solution trajectories of linear fractional order systems* (`arXiv:1904.08715`,
`1.tex`), establishing the closed-form solutions, Mittag-Leffler
derivative series, speed, curvature, unit tangent, and unit normal for
${}_0^C\mathrm{D}_t^\alpha X(t) = A X(t)$ ($0 < \alpha < 1$) with the $2 \times 2$ Jordan block
$A = \begin{bmatrix} \lambda & 1 \\ 0 & \lambda \end{bmatrix}$ and for the restarted trajectory
$Y(t)$ with $Y(0) = X(t_1)$, together with counterexamples for two printed formula discrepancies.

## Main declarations

- **Trajectories** (`EuclideanGeometry`): `frenetJordanTraj`, `frenetJordanTraj_def`,
  `frenetJordanTraj_zero`, `frenetJordanTraj_eq`, `caputoDeriv_frenetJordanTraj`,
  `contDiffAt_frenetJordanTraj`, `frenetJordanRestartTraj`, `frenetJordanRestartTraj_def`,
  `frenetJordanRestartTraj_zero`, `frenetJordanRestartTraj_eq_mulVec`,
  `frenetJordanRestartTraj_eq`, `caputoDeriv_frenetJordanRestartTraj`,
  `contDiffAt_frenetJordanRestartTraj`.
- **Derivative series and $u_2$** (`EuclideanGeometry`): `frenetJordanG1Series`,
  `frenetJordanG1Series_def`, `summable_frenetJordanG1Series`, `hasSum_frenetJordanG1Series`,
  `frenetJordanG1Series_eq`, `frenetJordanG2Series`, `frenetJordanG2Series_def`,
  `summable_frenetJordanG2Series`, `hasSum_frenetJordanG2Series`, `frenetJordanG2Series_eq`,
  `frenetJordanDG1Series`, `frenetJordanDG1Series_def`, `summable_frenetJordanDG1Series`,
  `hasSum_frenetJordanDG1Series`, `frenetJordanDG1Series_eq`, `frenetJordanDG2Series`,
  `frenetJordanDG2Series_def`, `summable_frenetJordanDG2Series`, `hasSum_frenetJordanDG2Series`,
  `frenetJordanDG2Series_eq`, `frenetJordanU2`, `frenetJordanU2_def`,
  `hasDerivAt_frenetJordanG1Series`, `hasDerivAt_frenetJordanG2Series`.
- **Frenet apparatus and errata** (`EuclideanGeometry`): `curveSpeed_frenetJordanTraj`,
  `planarCurvature_frenetJordanTraj`, `planarUnitTangent_frenetJordanTraj`,
  `planarUnitNormal_frenetJordanTraj`, `curveSpeed_frenetJordanRestartTraj`,
  `planarCurvature_frenetJordanRestartTraj_eq_mul`,
  `planarUnitTangent_frenetJordanRestartTraj_eq`,
  `planarUnitNormal_frenetJordanRestartTraj_eq`,
  `frenetJordan_paper_g2_index_counterexample`,
  `frenetJordan_paper_kappa2_power_counterexample`.

## Source correspondence

- `1.tex`, Section 5, Case `(2)`:
  - Trajectory $X(t)$ (`lines 710–716`): `frenetJordanTraj`, `frenetJordanTraj_eq`,
    `caputoDeriv_frenetJordanTraj`, `contDiffAt_frenetJordanTraj`.
  - Derivative series and $u_2(t)$ (`lines 718–727`): `frenetJordanG1Series`,
    `frenetJordanG2Series`, `frenetJordanDG1Series`, `frenetJordanDG2Series`,
    `frenetJordanU2`, `hasDerivAt_frenetJordanG1Series`, `hasDerivAt_frenetJordanG2Series`.
  - Frenet apparatus of $X(t)$ (`lines 718–735`): `curveSpeed_frenetJordanTraj`,
    `planarCurvature_frenetJordanTraj`, `planarUnitTangent_frenetJordanTraj`,
    `planarUnitNormal_frenetJordanTraj`.
  - Restarted trajectory $Y(t)$ and its Frenet apparatus (`lines 737–759`):
    `frenetJordanRestartTraj`, `frenetJordanRestartTraj_eq_mulVec`,
    `frenetJordanRestartTraj_eq`, `curveSpeed_frenetJordanRestartTraj`,
    `planarCurvature_frenetJordanRestartTraj_eq_mul`,
    `planarUnitTangent_frenetJordanRestartTraj_eq`,
    `planarUnitNormal_frenetJordanRestartTraj_eq`.

## Formalization notes

- In `1.tex`, Section 5, Case `(2)` (`lines 720–758`), the series
  for $\frac{\mathrm{d}}{\mathrm{d}t}\bigl(\frac{t^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda
  t^\alpha)\bigr)$ is written starting at $n = 1$ instead of $n = 0$, omitting the leading term
  $t^{\alpha - 1}/\Gamma(\alpha)$ (`frenetJordan_paper_g2_index_counterexample`).
- In `1.tex`, Section 5, Case `(2)` (`line 752`), the curvature
  scaling formula for the restarted trajectory is printed as
  $\kappa_2 = \lvert (\nu_1(t)^3 / \nu_2(t)^3) E_\alpha(\lambda t_1^\alpha) \rvert \kappa_1$
  with the first power of $E_\alpha(\lambda t_1^\alpha)$ instead of
  $(E_\alpha(\lambda t_1^\alpha))^2 = \det E_\alpha(t_1^\alpha A)$
  (`planarCurvature_frenetJordanRestartTraj_eq_mul`,
  `frenetJordan_paper_kappa2_power_counterexample`).
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_1904_08715

open EuclideanGeometry Matrix

section Helpers

private lemma inv_Gamma_sub_one_eq_div {s : ℝ} (hs : 0 < s) :
    (Real.Gamma (s - 1))⁻¹ = (s - 1) / Real.Gamma s := by
  by_cases hs1 : s = 1
  · subst hs1; simp [Real.Gamma_zero]
  · have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    have hstep : Real.Gamma s = (s - 1) * Real.Gamma (s - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one hne
    have hGs1 : Real.Gamma (s - 1) ≠ 0 := fun h0 ↦ hGs (by rw [hstep, h0, mul_zero])
    rw [hstep]; field_simp [hne, hGs1]

private lemma ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma rpow_mul_pow_real {p α t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ p * (t ^ α) ^ n = t ^ (p + α * (n : ℝ)) := by
  rw [← Real.rpow_natCast (t ^ α) n, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  rw [show (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
      ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply],
    show WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
  exact (hf.smul_const _).add (hg.smul_const _)

end Helpers

section Trajectories

/-- Planar trajectory $X(t) = E_\alpha(t^\alpha A) [c_1, c_2]^T$ in $\mathbb{R}^2$ of the
homogeneous linear Caputo fractional system with $A = \mathrm{jordanMat2}(\lambda)$. -/
noncomputable def frenetJordanTraj (α lam c₁ c₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol α (jordanMat2 lam) ![c₁, c₂] t)

/-- Definitional unfolding of `frenetJordanTraj`. -/
theorem frenetJordanTraj_def (α lam c₁ c₂ t : ℝ) :
    frenetJordanTraj α lam c₁ c₂ t =
      WithLp.toLp 2 (linearFDESol α (jordanMat2 lam) ![c₁, c₂] t) := rfl

/-- Initial value $X(0) = [c_1, c_2]^T$ of `frenetJordanTraj` for $\alpha > 0$. -/
@[simp] theorem frenetJordanTraj_zero {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ) :
    frenetJordanTraj α lam c₁ c₂ 0 = WithLp.toLp 2 ![c₁, c₂] := by
  rw [frenetJordanTraj_def, linearFDESol_zero hα]

/-- Closed-form coordinate representation of `frenetJordanTraj` for $\alpha > 0$:
$X(t) = [c_1 E_\alpha(\lambda t^\alpha) + c_2 \frac{t^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda
t^\alpha),\, c_2 E_\alpha(\lambda t^\alpha)]^T$. -/
theorem frenetJordanTraj_eq {α : ℝ} (hα : 0 < α) (lam c₁ c₂ t : ℝ) :
    frenetJordanTraj α lam c₁ c₂ t =
      WithLp.toLp 2
        ![c₁ * Real.mittagLefflerOne α (lam * t ^ α) +
            c₂ * (t ^ α / α) * Real.mittagLeffler α α (lam * t ^ α),
          c₂ * Real.mittagLefflerOne α (lam * t ^ α)] := by
  ext i
  rw [frenetJordanTraj_def, linearFDESol_def, mittagLefflerOne_smul_jordanMat2 hα lam (t ^ α)]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, one_ne_zero, zero_mul, zero_add] <;> ring

/-- For $0 < \alpha < 1$ and $t > 0$, `frenetJordanTraj` solves
${}_0^C\mathrm{D}_t^\alpha X(t) = \mathrm{jordanMat2}(\lambda)\, X(t)$. -/
theorem caputoDeriv_frenetJordanTraj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (frenetJordanTraj α lam c₁ c₂) t =
      WithLp.toLp 2
        ((jordanMat2 lam).mulVec (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ t))) := by
  rw [show frenetJordanTraj α lam c₁ c₂ = fun s ↦
      (WithLp.toLp 2 (linearFDESol α (jordanMat2 lam) ![c₁, c₂] s) :
        EuclideanSpace ℝ (Fin 2)) from funext (frenetJordanTraj_def α lam c₁ c₂)]
  exact caputoDeriv_toLp_linearFDESol hα0 hα1 (jordanMat2 lam) ![c₁, c₂] ht

/-- For $\alpha > 0$ and $t > 0$, `frenetJordanTraj` is $C^2$ at $t$. -/
theorem contDiffAt_frenetJordanTraj {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (frenetJordanTraj α lam c₁ c₂) t := by
  have hrpow : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ α) t :=
    (Real.contDiffAt_rpow_const_of_ne ht.ne').of_le le_top
  have hlam : ContDiffAt ℝ 2 (fun r : ℝ ↦ lam * r ^ α) t :=
    (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ lam) t).mul hrpow
  have he1 : ContDiffAt ℝ 2 (fun r : ℝ ↦ Real.mittagLefflerOne α (lam * r ^ α)) t :=
    ((Real.contDiff_mittagLefflerOne hα).of_le (by norm_cast)).contDiffAt.comp t hlam
  have he2 : ContDiffAt ℝ 2 (fun r : ℝ ↦ Real.mittagLeffler α α (lam * r ^ α)) t :=
    ((Real.contDiff_mittagLeffler hα α).of_le (by norm_cast)).contDiffAt.comp t hlam
  have hc1 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ c₁) t := contDiffAt_const
  have hc2 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ c₂) t := contDiffAt_const
  have hterm : ContDiffAt ℝ 2
      (fun r : ℝ ↦ c₁ * Real.mittagLefflerOne α (lam * r ^ α) +
        c₂ * (r ^ α / α) * Real.mittagLeffler α α (lam * r ^ α)) t :=
    (hc1.mul he1).add ((hc2.mul (hrpow.div_const α)).mul he2)
  rw [show frenetJordanTraj α lam c₁ c₂ = fun r ↦
      (c₁ * Real.mittagLefflerOne α (lam * r ^ α) +
        c₂ * (r ^ α / α) * Real.mittagLeffler α α (lam * r ^ α)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (c₂ * Real.mittagLefflerOne α (lam * r ^ α)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
    ext r i; rw [frenetJordanTraj_eq hα lam c₁ c₂ r]
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
  exact (hterm.smul contDiffAt_const).add ((hc2.mul he1).smul contDiffAt_const)

/-- Restarted planar trajectory $Y(t) = E_\alpha(t^\alpha A) X(t_1)$ in $\mathbb{R}^2$ with
$A = \mathrm{jordanMat2}(\lambda)$ and $Y(0) = X(t_1)$. -/
noncomputable def frenetJordanRestartTraj (α lam c₁ c₂ t₁ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol α (jordanMat2 lam)
    (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ t₁)) t)

/-- Definitional unfolding of `frenetJordanRestartTraj`. -/
theorem frenetJordanRestartTraj_def (α lam c₁ c₂ t₁ t : ℝ) :
    frenetJordanRestartTraj α lam c₁ c₂ t₁ t =
      WithLp.toLp 2 (linearFDESol α (jordanMat2 lam)
        (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ t₁)) t) := rfl

/-- Initial value $Y(0) = X(t_1)$ of `frenetJordanRestartTraj` for $\alpha > 0$. -/
@[simp] theorem frenetJordanRestartTraj_zero {α : ℝ} (hα : 0 < α) (lam c₁ c₂ t₁ : ℝ) :
    frenetJordanRestartTraj α lam c₁ c₂ t₁ 0 = frenetJordanTraj α lam c₁ c₂ t₁ := by
  rw [frenetJordanRestartTraj_def, linearFDESol_zero hα]

/-- Linear transformation law $Y(t) = E_\alpha(t_1^\alpha \mathrm{jordanMat2}(\lambda))\, X(t)$. -/
theorem frenetJordanRestartTraj_eq_mulVec (α lam c₁ c₂ t₁ t : ℝ) :
    frenetJordanRestartTraj α lam c₁ c₂ t₁ t =
      WithLp.toLp 2 ((mittagLefflerOne α ((t₁ ^ α) • jordanMat2 lam)).mulVec
        (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ t))) := by
  rw [frenetJordanRestartTraj_def, frenetJordanTraj_def, frenetJordanTraj_def,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    linearFDESol_def, linearFDESol_def, linearFDESol_def,
    Matrix.mulVec_mulVec, mittagLefflerOne_smul_commute, ← Matrix.mulVec_mulVec]

/-- Closed-form coordinate representation of `frenetJordanRestartTraj` for $\alpha > 0$. -/
theorem frenetJordanRestartTraj_eq {α : ℝ} (hα : 0 < α) (lam c₁ c₂ t₁ t : ℝ) :
    let e₁ : ℝ := Real.mittagLefflerOne α (lam * t₁ ^ α)
    let e₂ : ℝ := Real.mittagLeffler α α (lam * t₁ ^ α)
    let f₁ : ℝ := Real.mittagLefflerOne α (lam * t ^ α)
    let f₂ : ℝ := Real.mittagLeffler α α (lam * t ^ α)
    frenetJordanRestartTraj α lam c₁ c₂ t₁ t =
      WithLp.toLp 2
        ![(c₁ * e₁ + c₂ * (t₁ ^ α / α) * e₂) * f₁ + c₂ * (t ^ α / α) * e₁ * f₂,
          c₂ * e₁ * f₁] := by
  dsimp only
  have hx₁ : WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ t₁) =
      ![c₁ * Real.mittagLefflerOne α (lam * t₁ ^ α) +
          c₂ * (t₁ ^ α / α) * Real.mittagLeffler α α (lam * t₁ ^ α),
        c₂ * Real.mittagLefflerOne α (lam * t₁ ^ α)] := by
    rw [frenetJordanTraj_eq hα lam c₁ c₂ t₁]
  have hx₂ := congrArg WithLp.ofLp (frenetJordanTraj_eq hα lam
    (c₁ * Real.mittagLefflerOne α (lam * t₁ ^ α) +
      c₂ * (t₁ ^ α / α) * Real.mittagLeffler α α (lam * t₁ ^ α))
    (c₂ * Real.mittagLefflerOne α (lam * t₁ ^ α)) t)
  rw [frenetJordanTraj_def, WithLp.ofLp_toLp] at hx₂
  rw [frenetJordanRestartTraj_def, hx₁, hx₂]
  ext i
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; ring
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one]

/-- For $0 < \alpha < 1$ and $t > 0$, `frenetJordanRestartTraj` solves
${}_0^C\mathrm{D}_t^\alpha Y(t) = \mathrm{jordanMat2}(\lambda)\, Y(t)$. -/
theorem caputoDeriv_frenetJordanRestartTraj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (frenetJordanRestartTraj α lam c₁ c₂ t₁) t =
      WithLp.toLp 2 ((jordanMat2 lam).mulVec
        (WithLp.ofLp (frenetJordanRestartTraj α lam c₁ c₂ t₁ t))) := by
  rw [show frenetJordanRestartTraj α lam c₁ c₂ t₁ = fun s ↦
      (WithLp.toLp 2 (linearFDESol α (jordanMat2 lam)
        (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ t₁)) s) :
        EuclideanSpace ℝ (Fin 2)) from funext (frenetJordanRestartTraj_def α lam c₁ c₂ t₁)]
  exact caputoDeriv_toLp_linearFDESol hα0 hα1 (jordanMat2 lam) _ ht

/-- For $\alpha > 0$ and $t > 0$, `frenetJordanRestartTraj` is $C^2$ at $t$. -/
theorem contDiffAt_frenetJordanRestartTraj {α : ℝ} (hα : 0 < α) (lam c₁ c₂ t₁ : ℝ)
    {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 2 (frenetJordanRestartTraj α lam c₁ c₂ t₁) t := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (mittagLefflerOne α ((t₁ ^ α) • jordanMat2 lam))).toContinuousLinearMap
  rw [show frenetJordanRestartTraj α lam c₁ c₂ t₁ =
      fun s ↦ L (frenetJordanTraj α lam c₁ c₂ s) from by
    ext s i; rw [frenetJordanRestartTraj_eq_mulVec α lam c₁ c₂ t₁ s]
    simp [L, Matrix.toLpLin_apply]]
  exact L.contDiff.contDiffAt.comp t (contDiffAt_frenetJordanTraj hα lam c₁ c₂ ht)

end Trajectories

section DerivativeSeries

/-- First derivative series $g_1(t) = \sum_{n=0}^\infty \lambda^{n+1} t^{\alpha(n+1) - 1} /
\Gamma(\alpha(n+1))$ for $\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(\lambda t^\alpha)$. -/
noncomputable def frenetJordanG1Series (α lam t : ℝ) : ℝ :=
  ∑' n : ℕ, lam ^ (n + 1) * t ^ (α * ((n + 1 : ℕ) : ℝ) - 1) /
    Real.Gamma (α * ((n + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `frenetJordanG1Series`. -/
theorem frenetJordanG1Series_def (α lam t : ℝ) :
    frenetJordanG1Series α lam t =
      ∑' n : ℕ, lam ^ (n + 1) * t ^ (α * ((n + 1 : ℕ) : ℝ) - 1) /
        Real.Gamma (α * ((n + 1 : ℕ) : ℝ)) := rfl

/-- Second derivative series $g_2(t) = \frac{1}{\alpha} \sum_{n=0}^\infty \lambda^n (\alpha n +
\alpha) t^{\alpha n + \alpha - 1} / \Gamma(\alpha n + \alpha)$ for
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(\frac{t^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda
t^\alpha)\bigr)$. -/
noncomputable def frenetJordanG2Series (α lam t : ℝ) : ℝ :=
  (1 / α) * ∑' n : ℕ, lam ^ n * (α * (n : ℝ) + α) * t ^ (α * (n : ℝ) + α - 1) /
    Real.Gamma (α * (n : ℝ) + α)

/-- Definitional unfolding of `frenetJordanG2Series`. -/
theorem frenetJordanG2Series_def (α lam t : ℝ) :
    frenetJordanG2Series α lam t =
      (1 / α) * ∑' n : ℕ, lam ^ n * (α * (n : ℝ) + α) * t ^ (α * (n : ℝ) + α - 1) /
        Real.Gamma (α * (n : ℝ) + α) := rfl

/-- Second-derivative series $g_1'(t) = \sum_{n=0}^\infty \lambda^{n+1} (\alpha(n+1) - 1)
t^{\alpha(n+1) - 2} / \Gamma(\alpha(n+1))$. -/
noncomputable def frenetJordanDG1Series (α lam t : ℝ) : ℝ :=
  ∑' n : ℕ, lam ^ (n + 1) * (α * ((n + 1 : ℕ) : ℝ) - 1) *
    t ^ (α * ((n + 1 : ℕ) : ℝ) - 2) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `frenetJordanDG1Series`. -/
theorem frenetJordanDG1Series_def (α lam t : ℝ) :
    frenetJordanDG1Series α lam t =
      ∑' n : ℕ, lam ^ (n + 1) * (α * ((n + 1 : ℕ) : ℝ) - 1) *
        t ^ (α * ((n + 1 : ℕ) : ℝ) - 2) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ)) := rfl

/-- Second-derivative series $g_2'(t) = \frac{1}{\alpha} \sum_{n=0}^\infty \lambda^n (\alpha n +
\alpha)(\alpha n + \alpha - 1) t^{\alpha n + \alpha - 2} / \Gamma(\alpha n + α)$. -/
noncomputable def frenetJordanDG2Series (α lam t : ℝ) : ℝ :=
  (1 / α) * ∑' n : ℕ, lam ^ n * (α * (n : ℝ) + α) * (α * (n : ℝ) + α - 1) *
    t ^ (α * (n : ℝ) + α - 2) / Real.Gamma (α * (n : ℝ) + α)

/-- Definitional unfolding of `frenetJordanDG2Series`. -/
theorem frenetJordanDG2Series_def (α lam t : ℝ) :
    frenetJordanDG2Series α lam t =
      (1 / α) * ∑' n : ℕ, lam ^ n * (α * (n : ℝ) + α) * (α * (n : ℝ) + α - 1) *
        t ^ (α * (n : ℝ) + α - 2) / Real.Gamma (α * (n : ℝ) + α) := rfl

/-- Wronskian numerator $u_2(t) = g_2(t) g_1'(t) - g_2'(t) g_1(t)$ entering $\kappa_1(t)$. -/
noncomputable def frenetJordanU2 (α lam t : ℝ) : ℝ :=
  frenetJordanG2Series α lam t * frenetJordanDG1Series α lam t -
    frenetJordanDG2Series α lam t * frenetJordanG1Series α lam t

/-- Definitional unfolding of `frenetJordanU2`. -/
theorem frenetJordanU2_def (α lam t : ℝ) :
    frenetJordanU2 α lam t =
      frenetJordanG2Series α lam t * frenetJordanDG1Series α lam t -
        frenetJordanDG2Series α lam t * frenetJordanG1Series α lam t := rfl

/-- Series convergence of `frenetJordanG1Series` to
$\lambda t^{\alpha - 1} E_{\alpha,\alpha}(\lambda t^\alpha)$ for $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetJordanG1Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ lam ^ (n + 1) * t ^ (α * ((n + 1 : ℕ) : ℝ) - 1) /
        Real.Gamma (α * ((n + 1 : ℕ) : ℝ)))
      (lam * t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α)) := by
  refine ((Real.hasSum_mittagLeffler hα α (lam * t ^ α)).mul_left (lam * t ^ (α - 1))).congr_fun
    fun n ↦ ?_
  have hpow : t ^ (α - 1) * (t ^ α) ^ n = t ^ (α * ((n + 1 : ℕ) : ℝ) - 1) := by
    rw [rpow_mul_pow_real ht n]; congr 1; push_cast; ring
  rw [mul_pow, pow_succ', show α * (n : ℝ) + α = α * ((n + 1 : ℕ) : ℝ) by push_cast; ring, ← hpow]
  ring

/-- Summability of `frenetJordanG1Series` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetJordanG1Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ lam ^ (n + 1) * t ^ (α * ((n + 1 : ℕ) : ℝ) - 1) /
      Real.Gamma (α * ((n + 1 : ℕ) : ℝ)) :=
  (hasSum_frenetJordanG1Series hα lam ht).summable

/-- Closed-form evaluation $g_1(t) = \lambda t^{\alpha - 1} E_{\alpha,\alpha}(\lambda t^\alpha)$
for $\alpha > 0$ and $t > 0$. -/
theorem frenetJordanG1Series_eq {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    frenetJordanG1Series α lam t = lam * t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α) :=
  (hasSum_frenetJordanG1Series hα lam ht).tsum_eq

/-- Inner series convergence for `frenetJordanG2Series` when $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetJordanG2Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ lam ^ n * (α * (n : ℝ) + α) * t ^ (α * (n : ℝ) + α - 1) /
        Real.Gamma (α * (n : ℝ) + α))
      (α * t ^ (α - 1) * Real.prabhakar α α 2 (lam * t ^ α)) := by
  refine ((Real.hasSum_prabhakar hα α 2 (lam * t ^ α)).mul_left (α * t ^ (α - 1))).congr_fun
    fun n ↦ ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpow : t ^ (α - 1) * (t ^ α) ^ n = t ^ (α * (n : ℝ) + α - 1) := by
    rw [rpow_mul_pow_real ht n]; congr 1; ring
  rw [ascPochhammer_eval_two, mul_pow, ← hpow]
  field_simp [hfac]
  push_cast
  ring

/-- Summability of the series in `frenetJordanG2Series` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetJordanG2Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ lam ^ n * (α * (n : ℝ) + α) * t ^ (α * (n : ℝ) + α - 1) /
      Real.Gamma (α * (n : ℝ) + α) :=
  (hasSum_frenetJordanG2Series hα lam ht).summable

/-- Closed-form evaluation $g_2(t) = t^{\alpha - 1} E_{\alpha,\alpha}^2(\lambda t^\alpha)$
for $\alpha > 0$ and $t > 0$. -/
theorem frenetJordanG2Series_eq {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    frenetJordanG2Series α lam t = t ^ (α - 1) * Real.prabhakar α α 2 (lam * t ^ α) := by
  rw [frenetJordanG2Series_def, (hasSum_frenetJordanG2Series hα lam ht).tsum_eq]
  field_simp [hα.ne']

/-- Series convergence of `frenetJordanDG1Series` to
$\lambda t^{\alpha - 2} E_{\alpha,\alpha - 1}(\lambda t^\alpha)$ for $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetJordanDG1Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ lam ^ (n + 1) * (α * ((n + 1 : ℕ) : ℝ) - 1) *
        t ^ (α * ((n + 1 : ℕ) : ℝ) - 2) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ)))
      (lam * t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α)) := by
  refine ((Real.hasSum_mittagLeffler hα (α - 1) (lam * t ^ α)).mul_left
    (lam * t ^ (α - 2))).congr_fun fun n ↦ ?_
  have hs_pos : 0 < α * ((n + 1 : ℕ) : ℝ) := mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hpow : t ^ (α - 2) * (t ^ α) ^ n = t ^ (α * ((n + 1 : ℕ) : ℝ) - 2) := by
    rw [rpow_mul_pow_real ht n]; congr 1; push_cast; ring
  have hG : (Real.Gamma (α * (n : ℝ) + (α - 1)))⁻¹ =
      (α * ((n + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ)) := by
    rw [show α * (n : ℝ) + (α - 1) = α * ((n + 1 : ℕ) : ℝ) - 1 by push_cast; ring,
      inv_Gamma_sub_one_eq_div hs_pos]
  simp only [div_eq_mul_inv]
  rw [mul_pow, hG, div_eq_mul_inv, pow_succ', ← hpow]
  ring

/-- Summability of `frenetJordanDG1Series` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetJordanDG1Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ lam ^ (n + 1) * (α * ((n + 1 : ℕ) : ℝ) - 1) *
      t ^ (α * ((n + 1 : ℕ) : ℝ) - 2) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ)) :=
  (hasSum_frenetJordanDG1Series hα lam ht).summable

/-- Closed-form evaluation $g_1'(t) = \lambda t^{\alpha - 2} E_{\alpha,\alpha - 1}(\lambda
t^\alpha)$ for $\alpha > 0$ and $t > 0$. -/
theorem frenetJordanDG1Series_eq {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    frenetJordanDG1Series α lam t =
      lam * t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α) :=
  (hasSum_frenetJordanDG1Series hα lam ht).tsum_eq

/-- Inner series convergence for `frenetJordanDG2Series` when $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetJordanDG2Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ lam ^ n * (α * (n : ℝ) + α) * (α * (n : ℝ) + α - 1) *
        t ^ (α * (n : ℝ) + α - 2) / Real.Gamma (α * (n : ℝ) + α))
      (α * t ^ (α - 2) * Real.prabhakar α (α - 1) 2 (lam * t ^ α)) := by
  refine ((Real.hasSum_prabhakar hα (α - 1) 2 (lam * t ^ α)).mul_left
    (α * t ^ (α - 2))).congr_fun fun n ↦ ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hs_pos : 0 < α * (n : ℝ) + α := by positivity
  have hpow : t ^ (α - 2) * (t ^ α) ^ n = t ^ (α * (n : ℝ) + α - 2) := by
    rw [rpow_mul_pow_real ht n]; congr 1; ring
  have hG : (Real.Gamma (α * (n : ℝ) + (α - 1)))⁻¹ =
      (α * (n : ℝ) + α - 1) / Real.Gamma (α * (n : ℝ) + α) := by
    rw [show α * (n : ℝ) + (α - 1) = α * (n : ℝ) + α - 1 by ring,
      inv_Gamma_sub_one_eq_div hs_pos]
  simp only [div_eq_mul_inv, mul_inv]
  rw [ascPochhammer_eval_two, mul_pow, hG, div_eq_mul_inv, ← hpow]
  field_simp [hfac]
  push_cast
  ring

/-- Summability of the series in `frenetJordanDG2Series` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetJordanDG2Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ lam ^ n * (α * (n : ℝ) + α) * (α * (n : ℝ) + α - 1) *
      t ^ (α * (n : ℝ) + α - 2) / Real.Gamma (α * (n : ℝ) + α) :=
  (hasSum_frenetJordanDG2Series hα lam ht).summable

/-- Closed-form evaluation $g_2'(t) = t^{\alpha - 2} E_{\alpha,\alpha - 1}^2(\lambda t^\alpha)$
for $\alpha > 0$ and $t > 0$. -/
theorem frenetJordanDG2Series_eq {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    frenetJordanDG2Series α lam t = t ^ (α - 2) * Real.prabhakar α (α - 1) 2 (lam * t ^ α) := by
  rw [frenetJordanDG2Series_def, (hasSum_frenetJordanDG2Series hα lam ht).tsum_eq]
  field_simp [hα.ne']

private lemma hasDerivAt_mittagLefflerOne_rpow {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ Real.mittagLefflerOne α (lam * r ^ α))
      (frenetJordanG1Series α lam t) t := by
  rw [frenetJordanG1Series_eq hα lam ht]
  exact Real.hasDerivAt_mittagLefflerOne_mul_rpow hα lam ht

private lemma alpha_mul_prabhakar_two {α : ℝ} (hα : 0 < α) (x : ℝ) :
    α * Real.prabhakar α α 2 x =
      Real.mittagLeffler α α x + Real.mittagLeffler α (α - 1) x := by
  have h1 := Real.hasSum_mittagLeffler hα α x
  have h2 := Real.hasSum_mittagLeffler hα (α - 1) x
  have h3 := (Real.hasSum_prabhakar hα α 2 x).mul_left α
  refine h3.unique ((h1.add h2).congr_fun fun n ↦ ?_)
  have hsn : 0 < α * (n : ℝ) + α := by positivity
  have hGn : Real.Gamma (α * (n : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos hsn).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hGsub : (Real.Gamma (α * (n : ℝ) + (α - 1)))⁻¹ =
      (α * (n : ℝ) + α - 1) / Real.Gamma (α * (n : ℝ) + α) := by
    rw [show α * (n : ℝ) + (α - 1) = α * (n : ℝ) + α - 1 by ring,
      inv_Gamma_sub_one_eq_div hsn]
  rw [ascPochhammer_eval_two]
  simp only [div_eq_mul_inv]
  rw [hGsub]
  push_cast
  field_simp [hGn, hfac]
  ring

private lemma hasDerivAt_rpow_div_mul_mittagLeffler {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ (r ^ α / α) * Real.mittagLeffler α α (lam * r ^ α))
      (frenetJordanG2Series α lam t) t := by
  have hd := Real.hasDerivAt_rpow_mul_prabhakar hα α 1 lam ht
  simp only [Real.prabhakar_one_gamma] at hd
  have hraw : HasDerivAt
      (fun r : ℝ ↦ α⁻¹ * (r * (r ^ (α - 1) * Real.mittagLeffler α α (lam * r ^ α))))
      (α⁻¹ * (1 * (t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α)) +
        t * (t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α)))) t :=
    ((hasDerivAt_id t).mul hd).const_mul α⁻¹
  have hprod : HasDerivAt (fun r : ℝ ↦ (r ^ α / α) * Real.mittagLeffler α α (lam * r ^ α))
      (α⁻¹ * (1 * (t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α)) +
        t * (t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α)))) t := by
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hpowr : r * r ^ (α - 1) = r ^ α := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr, add_sub_cancel]
    calc (r ^ α / α) * Real.mittagLeffler α α (lam * r ^ α)
        = α⁻¹ * ((r * r ^ (α - 1)) * Real.mittagLeffler α α (lam * r ^ α)) := by
          rw [hpowr]; ring
      _ = α⁻¹ * (r * (r ^ (α - 1) * Real.mittagLeffler α α (lam * r ^ α))) := by ring
  refine hprod.congr_deriv ?_
  rw [frenetJordanG2Series_eq hα lam ht]
  have hpow : t * t ^ (α - 2) = t ^ (α - 1) := by
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hstep : t * (t ^ (α - 2) * Real.mittagLeffler α (α - 1) (lam * t ^ α)) =
      t ^ (α - 1) * Real.mittagLeffler α (α - 1) (lam * t ^ α) := by
    rw [← mul_assoc, hpow]
  rw [one_mul, hstep]
  have hml := alpha_mul_prabhakar_two hα (lam * t ^ α)
  calc α⁻¹ * (t ^ (α - 1) * Real.mittagLeffler α α (lam * t ^ α) +
        t ^ (α - 1) * Real.mittagLeffler α (α - 1) (lam * t ^ α))
      = α⁻¹ * (t ^ (α - 1) * (Real.mittagLeffler α α (lam * t ^ α) +
          Real.mittagLeffler α (α - 1) (lam * t ^ α))) := by ring
    _ = α⁻¹ * (t ^ (α - 1) * (α * Real.prabhakar α α 2 (lam * t ^ α))) := by rw [← hml]
    _ = t ^ (α - 1) * Real.prabhakar α α 2 (lam * t ^ α) := by
        field_simp [hα.ne']

/-- Derivative of `frenetJordanG1Series α lam` at $t > 0$ equals `frenetJordanDG1Series α lam t`
for $\alpha > 0$. -/
theorem hasDerivAt_frenetJordanG1Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frenetJordanG1Series α lam) (frenetJordanDG1Series α lam t) t := by
  rw [frenetJordanDG1Series_eq hα lam ht, mul_assoc]
  have hd := (Real.hasDerivAt_rpow_mul_prabhakar hα α 1 lam ht).const_mul lam
  simp only [Real.prabhakar_one_gamma] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  rw [frenetJordanG1Series_eq hα lam hr, mul_assoc]

/-- Derivative of `frenetJordanG2Series α lam` at $t > 0$ equals `frenetJordanDG2Series α lam t`
for $\alpha > 0$. -/
theorem hasDerivAt_frenetJordanG2Series {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frenetJordanG2Series α lam) (frenetJordanDG2Series α lam t) t := by
  rw [frenetJordanDG2Series_eq hα lam ht]
  refine (Real.hasDerivAt_rpow_mul_prabhakar hα α 2 lam ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact frenetJordanG2Series_eq hα lam hr

end DerivativeSeries

section FrenetApparatus

private lemma hasDerivAt_frenetJordanTraj_coords {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 0)
        (c₁ * frenetJordanG1Series α lam t + c₂ * frenetJordanG2Series α lam t) t ∧
      HasDerivAt (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 1)
        (c₂ * frenetJordanG1Series α lam t) t := by
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 0) = fun s ↦
        c₁ * Real.mittagLefflerOne α (lam * s ^ α) +
          c₂ * ((s ^ α / α) * Real.mittagLeffler α α (lam * s ^ α)) from by
      ext s; rw [frenetJordanTraj_eq hα lam c₁ c₂ s]; simp [mul_assoc]]
    exact ((hasDerivAt_mittagLefflerOne_rpow hα lam ht).const_mul c₁).add
      ((hasDerivAt_rpow_div_mul_mittagLeffler hα lam ht).const_mul c₂)
  · rw [show (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 1) = fun s ↦
        c₂ * Real.mittagLefflerOne α (lam * s ^ α) from by
      ext s; rw [frenetJordanTraj_eq hα lam c₁ c₂ s]; simp]
    exact (hasDerivAt_mittagLefflerOne_rpow hα lam ht).const_mul c₂

/-- Speed formula $\nu_1(t) = \sqrt{(c_1^2 + c_2^2) g_1(t)^2 + c_2^2 g_2(t)^2 + 2 c_1 c_2
g_1(t) g_2(t)}$ for $\alpha > 0$ and $t > 0$. -/
theorem curveSpeed_frenetJordanTraj {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    curveSpeed (frenetJordanTraj α lam c₁ c₂) t =
      Real.sqrt ((c₁ ^ 2 + c₂ ^ 2) * frenetJordanG1Series α lam t ^ 2 +
        c₂ ^ 2 * frenetJordanG2Series α lam t ^ 2 +
        2 * c₁ * c₂ * frenetJordanG1Series α lam t * frenetJordanG2Series α lam t) := by
  have hd := hasDerivAt_frenetJordanTraj_coords hα lam c₁ c₂ ht
  rw [curveSpeed_fin_two_eq_sqrt
      ((contDiffAt_frenetJordanTraj hα lam c₁ c₂ ht).differentiableAt (by norm_num)),
    hd.1.deriv, hd.2.deriv]
  congr 1
  ring

/-- Curvature formula $\kappa_1(t) = \lvert c_2^2 u_2(t) / \nu_1(t)^3 \rvert$ for $\alpha > 0$
and $t > 0$. -/
theorem planarCurvature_frenetJordanTraj {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarCurvature (frenetJordanTraj α lam c₁ c₂) t =
      |c₂ ^ 2 * frenetJordanU2 α lam t /
        curveSpeed (frenetJordanTraj α lam c₁ c₂) t ^ 3| := by
  have hd := hasDerivAt_frenetJordanTraj_coords hα lam c₁ c₂ ht
  have hev0 : deriv (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 0) =ᶠ[𝓝 t] fun s ↦
      c₁ * frenetJordanG1Series α lam s + c₂ * frenetJordanG2Series α lam s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
      using (hasDerivAt_frenetJordanTraj_coords hα lam c₁ c₂ hs).1.deriv
  have hev1 : deriv (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 1) =ᶠ[𝓝 t] fun s ↦
      c₂ * frenetJordanG1Series α lam s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
      using (hasDerivAt_frenetJordanTraj_coords hα lam c₁ c₂ hs).2.deriv
  have hd2_0 : deriv (deriv (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 0)) t =
      c₁ * frenetJordanDG1Series α lam t + c₂ * frenetJordanDG2Series α lam t := by
    rw [hev0.deriv_eq]
    exact (((hasDerivAt_frenetJordanG1Series hα lam ht).const_mul c₁).add
      ((hasDerivAt_frenetJordanG2Series hα lam ht).const_mul c₂)).deriv
  have hd2_1 : deriv (deriv (fun s ↦ frenetJordanTraj α lam c₁ c₂ s 1)) t =
      c₂ * frenetJordanDG1Series α lam t := by
    rw [hev1.deriv_eq]
    exact ((hasDerivAt_frenetJordanG1Series hα lam ht).const_mul c₂).deriv
  rw [planarCurvature_eq_abs_det_div_cube (contDiffAt_frenetJordanTraj hα lam c₁ c₂ ht),
    hd.1.deriv, hd.2.deriv, hd2_0, hd2_1, abs_div,
    abs_of_nonneg (pow_nonneg (curveSpeed_nonneg _ _) 3), frenetJordanU2_def]
  congr 2
  ring

/-- Unit tangent vector $T_1(t)$ of $X(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitTangent_frenetJordanTraj {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarUnitTangent (frenetJordanTraj α lam c₁ c₂) t =
      (curveSpeed (frenetJordanTraj α lam c₁ c₂) t)⁻¹ •
        WithLp.toLp 2 ![c₁ * frenetJordanG1Series α lam t + c₂ * frenetJordanG2Series α lam t,
          c₂ * frenetJordanG1Series α lam t] := by
  have hd := hasDerivAt_frenetJordanTraj_coords hα lam c₁ c₂ ht
  have hv := (hasDerivAt_toLp_fin2 hd.1 hd.2).deriv
  rw [show (fun s ↦ WithLp.toLp 2
      ![frenetJordanTraj α lam c₁ c₂ s 0, frenetJordanTraj α lam c₁ c₂ s 1]) =
      frenetJordanTraj α lam c₁ c₂ from by ext s i; fin_cases i <;> rfl] at hv
  rw [planarUnitTangent_def, ← curveSpeed_def, hv]

/-- Unit normal vector $N_1(t)$ of $X(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitNormal_frenetJordanTraj {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarUnitNormal (frenetJordanTraj α lam c₁ c₂) t =
      (curveSpeed (frenetJordanTraj α lam c₁ c₂) t)⁻¹ •
        WithLp.toLp 2 ![-c₂ * frenetJordanG1Series α lam t,
          c₁ * frenetJordanG1Series α lam t + c₂ * frenetJordanG2Series α lam t] := by
  rw [planarUnitNormal_def, planarUnitTangent_frenetJordanTraj hα lam c₁ c₂ ht, rot90_smul]
  congr 1; ext i; fin_cases i
  · simp [neg_mul]
  · simp

/-- Expanded speed formula $\nu_2(t)$ for the restarted trajectory $Y(t)$ when $\alpha > 0$,
$t_1 \ge 0$, and $t > 0$. -/
theorem curveSpeed_frenetJordanRestartTraj {α : ℝ} (hα : 0 < α) (lam c₁ c₂ : ℝ)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {t : ℝ} (ht : 0 < t) :
    let e₁ : ℝ := Real.mittagLefflerOne α (lam * t₁ ^ α)
    let e₂ : ℝ := Real.mittagLeffler α α (lam * t₁ ^ α)
    let g₁ : ℝ := frenetJordanG1Series α lam t
    let g₂ : ℝ := frenetJordanG2Series α lam t
    curveSpeed (frenetJordanRestartTraj α lam c₁ c₂ t₁) t =
      Real.sqrt (e₁ ^ 2 * ((c₁ ^ 2 + c₂ ^ 2) * g₁ ^ 2 + c₂ ^ 2 * g₂ ^ 2 +
          2 * c₁ * c₂ * g₁ * g₂) +
        (t₁ ^ α / α) * e₂ * e₁ * g₁ * (2 * c₁ * c₂ * g₁ + 2 * c₂ ^ 2 * g₂) +
        (c₂ ^ 2 * t₁ ^ (2 * α) / α ^ 2) * e₂ ^ 2 * g₁ ^ 2) := by
  dsimp only
  have hd := hasDerivAt_frenetJordanTraj_coords hα lam c₁ c₂ ht
  have hY : frenetJordanRestartTraj α lam c₁ c₂ t₁ = fun s ↦
      WithLp.toLp 2 ((mittagLefflerOne α ((t₁ ^ α) • jordanMat2 lam)).mulVec
        (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ s))) :=
    funext (frenetJordanRestartTraj_eq_mulVec α lam c₁ c₂ t₁)
  have hdY : deriv (frenetJordanRestartTraj α lam c₁ c₂ t₁) t =
      WithLp.toLp 2 ((mittagLefflerOne α ((t₁ ^ α) • jordanMat2 lam)).mulVec
        (WithLp.ofLp (deriv (frenetJordanTraj α lam c₁ c₂) t))) := by
    rw [hY]
    exact deriv_mulVec_curve _
      ((contDiffAt_frenetJordanTraj hα lam c₁ c₂ ht).differentiableAt (by norm_num))
  have hdiff : DifferentiableAt ℝ (frenetJordanTraj α lam c₁ c₂) t :=
    (contDiffAt_frenetJordanTraj hα lam c₁ c₂ ht).differentiableAt (by norm_num)
  have hpow2 : (t₁ ^ α) ^ 2 = t₁ ^ (2 * α) := by
    rw [← Real.rpow_natCast (t₁ ^ α) 2, ← Real.rpow_mul ht₁, Nat.cast_two, mul_comm]
  rw [curveSpeed_def, hdY, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    mittagLefflerOne_smul_jordanMat2 hα lam (t₁ ^ α)]
  simp only [Fin.isValue, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_add,
    deriv_fin_two_apply_zero hdiff, deriv_fin_two_apply_one hdiff, hd.1.deriv, hd.2.deriv]
  congr 1
  rw [← hpow2]
  field_simp [hα.ne']
  ring

/-- Repaired curvature scaling law
$\kappa_2(t) = \lvert (\nu_1(t)^3 / \nu_2(t)^3) (E_\alpha(\lambda t_1^\alpha))^2 \rvert \kappa_1(t)$
for $\alpha > 0$ and $t > 0$. -/
theorem planarCurvature_frenetJordanRestartTraj_eq_mul {α : ℝ} (hα : 0 < α)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    let ν₁ := curveSpeed (frenetJordanTraj α lam c₁ c₂) t
    let ν₂ := curveSpeed (frenetJordanRestartTraj α lam c₁ c₂ t₁) t
    planarCurvature (frenetJordanRestartTraj α lam c₁ c₂ t₁) t =
      |(ν₁ ^ 3 / ν₂ ^ 3) * Real.mittagLefflerOne α (lam * t₁ ^ α) ^ 2| *
        planarCurvature (frenetJordanTraj α lam c₁ c₂) t := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := mittagLefflerOne α ((t₁ ^ α) • jordanMat2 lam)
  have hY : frenetJordanRestartTraj α lam c₁ c₂ t₁ = fun s ↦
      WithLp.toLp 2 (M.mulVec (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ s))) :=
    funext (frenetJordanRestartTraj_eq_mulVec α lam c₁ c₂ t₁)
  have hdet : M.det = Real.mittagLefflerOne α (lam * t₁ ^ α) ^ 2 := by
    dsimp only [M]
    rw [mittagLefflerOne_smul_jordanMat2 hα lam (t₁ ^ α), Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, ↓reduceIte,
      one_ne_zero, mul_zero, sub_zero, sq]
  rw [hY, planarCurvature_mulVec_curve M (contDiffAt_frenetJordanTraj hα lam c₁ c₂ ht),
    hdet, abs_mul]
  congr 1
  rw [abs_of_nonneg (div_nonneg (pow_nonneg (curveSpeed_nonneg _ _) 3)
    (pow_nonneg (curveSpeed_nonneg _ _) 3)), mul_comm]

/-- Unit tangent vector $T_2(t)$ of $Y(t)$ in terms of $T_1(t)$ and
$V(t) = ((c_2 / \alpha) g_1(t), 0)$ when $\alpha > 0$, $t > 0$, and $\nu_1(t) \ne 0$. -/
theorem planarUnitTangent_frenetJordanRestartTraj_eq {α : ℝ} (hα : 0 < α)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hν₁ : curveSpeed (frenetJordanTraj α lam c₁ c₂) t ≠ 0) :
    let ν₁ := curveSpeed (frenetJordanTraj α lam c₁ c₂) t
    let ν₂ := curveSpeed (frenetJordanRestartTraj α lam c₁ c₂ t₁) t
    let V : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(c₂ / α) * frenetJordanG1Series α lam t, 0]
    planarUnitTangent (frenetJordanRestartTraj α lam c₁ c₂ t₁) t =
      (ν₁ * Real.mittagLefflerOne α (lam * t₁ ^ α) / ν₂) •
        planarUnitTangent (frenetJordanTraj α lam c₁ c₂) t +
      (t₁ ^ α * Real.mittagLeffler α α (lam * t₁ ^ α) / ν₂) • V := by
  dsimp only
  have hd := hasDerivAt_frenetJordanTraj_coords hα lam c₁ c₂ ht
  have hdiff : DifferentiableAt ℝ (frenetJordanTraj α lam c₁ c₂) t :=
    (contDiffAt_frenetJordanTraj hα lam c₁ c₂ ht).differentiableAt (by norm_num)
  have hY : frenetJordanRestartTraj α lam c₁ c₂ t₁ = fun s ↦
      WithLp.toLp 2 ((mittagLefflerOne α ((t₁ ^ α) • jordanMat2 lam)).mulVec
        (WithLp.ofLp (frenetJordanTraj α lam c₁ c₂ s))) :=
    funext (frenetJordanRestartTraj_eq_mulVec α lam c₁ c₂ t₁)
  have hdY : deriv (frenetJordanRestartTraj α lam c₁ c₂ t₁) t =
      Real.mittagLefflerOne α (lam * t₁ ^ α) • deriv (frenetJordanTraj α lam c₁ c₂) t +
        (t₁ ^ α * Real.mittagLeffler α α (lam * t₁ ^ α)) •
          WithLp.toLp 2 ![(c₂ / α) * frenetJordanG1Series α lam t, 0] := by
    rw [hY, deriv_mulVec_curve _ hdiff, mittagLefflerOne_smul_jordanMat2 hα lam (t₁ ^ α)]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        deriv_fin_two_apply_zero hdiff, deriv_fin_two_apply_one hdiff, hd.2.deriv]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        deriv_fin_two_apply_one hdiff, hd.2.deriv]
  have hdX_T : deriv (frenetJordanTraj α lam c₁ c₂) t =
      curveSpeed (frenetJordanTraj α lam c₁ c₂) t •
        planarUnitTangent (frenetJordanTraj α lam c₁ c₂) t := by
    rw [curveSpeed_def]
    exact deriv_eq_norm_smul_planarUnitTangent
      (norm_ne_zero_iff.mp (by rwa [← curveSpeed_def]))
  rw [planarUnitTangent_def, ← curveSpeed_def, hdY, hdX_T]
  simp only [smul_add, smul_smul]
  congr 1
  · exact congrArg (· • planarUnitTangent (frenetJordanTraj α lam c₁ c₂) t) (by ring)
  · exact congrArg (· • WithLp.toLp 2 ![(c₂ / α) * frenetJordanG1Series α lam t, 0]) (by ring)

/-- Unit normal vector $N_2(t)$ of $Y(t)$ in terms of $N_1(t)$ and
$W(t) = (0, (c_2 / \alpha) g_1(t))$ when $\alpha > 0$, $t > 0$, and $\nu_1(t) \ne 0$. -/
theorem planarUnitNormal_frenetJordanRestartTraj_eq {α : ℝ} (hα : 0 < α)
    (lam c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hν₁ : curveSpeed (frenetJordanTraj α lam c₁ c₂) t ≠ 0) :
    let ν₁ := curveSpeed (frenetJordanTraj α lam c₁ c₂) t
    let ν₂ := curveSpeed (frenetJordanRestartTraj α lam c₁ c₂ t₁) t
    let W : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![0, (c₂ / α) * frenetJordanG1Series α lam t]
    planarUnitNormal (frenetJordanRestartTraj α lam c₁ c₂ t₁) t =
      (ν₁ * Real.mittagLefflerOne α (lam * t₁ ^ α) / ν₂) •
        planarUnitNormal (frenetJordanTraj α lam c₁ c₂) t +
      (t₁ ^ α * Real.mittagLeffler α α (lam * t₁ ^ α) / ν₂) • W := by
  dsimp only
  have hrotVW : rot90 (WithLp.toLp 2 ![(c₂ / α) * frenetJordanG1Series α lam t, 0]) =
      WithLp.toLp 2 ![0, (c₂ / α) * frenetJordanG1Series α lam t] := by
    ext i; fin_cases i <;> simp
  rw [planarUnitNormal_def,
    planarUnitTangent_frenetJordanRestartTraj_eq hα lam c₁ c₂ t₁ ht hν₁,
    rot90_add, rot90_smul, rot90_smul, ← planarUnitNormal_def, hrotVW]

end FrenetApparatus

section ErrataCounterexamples

/-- Erratum 1 counterexample (`1.tex` line 720): for every $\alpha > 0$ (in particular
$0 < \alpha < 1$), at $\lambda = 0$, $c_1 = 0$, $c_2 = 1$, $t = 1$, the true speed is
$\nu_1(1) = \Gamma(\alpha)^{-1} > 0$, whereas truncating the $g_2$ summation lower limit to
$n = 1$ yields $0$. -/
theorem frenetJordan_paper_g2_index_counterexample {α : ℝ} (hα0 : 0 < α) :
    let g₁ := frenetJordanG1Series α 0 1
    let g₂_trunc := (1 / α) * ∑' n : ℕ, (0 : ℝ) ^ (n + 1) *
      (α * ((n + 1 : ℕ) : ℝ) + α) * (1 : ℝ) ^ (α * ((n + 1 : ℕ) : ℝ) + α - 1) /
      Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + α)
    curveSpeed (frenetJordanTraj α 0 0 1) 1 = (Real.Gamma α)⁻¹ ∧
      0 < (Real.Gamma α)⁻¹ ∧
      Real.sqrt (((0 : ℝ) ^ 2 + 1 ^ 2) * g₁ ^ 2 + 1 ^ 2 * g₂_trunc ^ 2 +
        2 * 0 * 1 * g₁ * g₂_trunc) = 0 ∧
      Real.sqrt (((0 : ℝ) ^ 2 + 1 ^ 2) * g₁ ^ 2 + 1 ^ 2 * g₂_trunc ^ 2 +
        2 * 0 * 1 * g₁ * g₂_trunc) ≠ curveSpeed (frenetJordanTraj α 0 0 1) 1 := by
  dsimp only
  have hg₁ : frenetJordanG1Series α 0 1 = 0 := by
    rw [frenetJordanG1Series_def]
    have h0 : (fun n : ℕ ↦ (0 : ℝ) ^ (n + 1) * (1 : ℝ) ^ (α * ((n + 1 : ℕ) : ℝ) - 1) /
        Real.Gamma (α * ((n + 1 : ℕ) : ℝ))) = fun _ ↦ 0 := by
      ext n; simp [zero_pow (Nat.succ_ne_zero n)]
    rw [h0, tsum_zero]
  have hg₂ : frenetJordanG2Series α 0 1 = (Real.Gamma α)⁻¹ := by
    rw [frenetJordanG2Series_def, tsum_eq_single 0]
    · simp only [Nat.cast_zero, pow_zero, one_mul, mul_zero, zero_add, Real.one_rpow, mul_one]
      field_simp [hα0.ne']
    · intro n hn
      simp [zero_pow hn]
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hspeed : curveSpeed (frenetJordanTraj α 0 0 1) 1 = (Real.Gamma α)⁻¹ := by
    rw [curveSpeed_frenetJordanTraj hα0 0 0 1 zero_lt_one, hg₁, hg₂]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, mul_zero,
      zero_mul, one_mul, zero_add, add_zero, inv_pow, Real.sqrt_inv]
    rw [Real.sqrt_sq hG_pos.le]
  have htrunc : (1 / α) * ∑' n : ℕ, (0 : ℝ) ^ (n + 1) *
      (α * ((n + 1 : ℕ) : ℝ) + α) * (1 : ℝ) ^ (α * ((n + 1 : ℕ) : ℝ) + α - 1) /
      Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + α) = 0 := by
    have h0 : (fun n : ℕ ↦ (0 : ℝ) ^ (n + 1) *
        (α * ((n + 1 : ℕ) : ℝ) + α) * (1 : ℝ) ^ (α * ((n + 1 : ℕ) : ℝ) + α - 1) /
        Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + α)) = fun _ ↦ 0 := by
      ext n; simp [zero_pow (Nat.succ_ne_zero n)]
    rw [h0, tsum_zero, mul_zero]
  have hbad : Real.sqrt (((0 : ℝ) ^ 2 + 1 ^ 2) * frenetJordanG1Series α 0 1 ^ 2 +
      1 ^ 2 * ((1 / α) * ∑' n : ℕ, (0 : ℝ) ^ (n + 1) *
        (α * ((n + 1 : ℕ) : ℝ) + α) * (1 : ℝ) ^ (α * ((n + 1 : ℕ) : ℝ) + α - 1) /
        Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + α)) ^ 2 +
      2 * 0 * 1 * frenetJordanG1Series α 0 1 *
        ((1 / α) * ∑' n : ℕ, (0 : ℝ) ^ (n + 1) *
          (α * ((n + 1 : ℕ) : ℝ) + α) * (1 : ℝ) ^ (α * ((n + 1 : ℕ) : ℝ) + α - 1) /
          Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + α))) = 0 := by
    rw [hg₁, htrunc]
    norm_num
  exact ⟨hspeed, inv_pos.mpr hG_pos, hbad, by rw [hbad, hspeed]; exact (inv_pos.mpr hG_pos).ne⟩

/-- Erratum 2 counterexample (`1.tex` line 752): for every $\alpha > 0$ (in particular
$0 < \alpha < 1$), at $\lambda = 1$, $c_1 = 0$, $c_2 = 1$, $t_1 = 1$, there exists $t > 0$ with
$\nu_1(t) > 0$, $\nu_2(t) > 0$, and $\kappa_1(t) > 0$ at which $\kappa_2(t)$ differs from the
printed formula using $E_\alpha(1)$ instead of $E_\alpha(1)^2$. -/
theorem frenetJordan_paper_kappa2_power_counterexample {α : ℝ} (hα0 : 0 < α) :
    ∃ t > 0,
      let ν₁ := curveSpeed (frenetJordanTraj α 1 0 1) t
      let ν₂ := curveSpeed (frenetJordanRestartTraj α 1 0 1 1) t
      let κ₁ := planarCurvature (frenetJordanTraj α 1 0 1) t
      let κ₂ := planarCurvature (frenetJordanRestartTraj α 1 0 1 1) t
      0 < ν₁ ∧ 0 < ν₂ ∧ 0 < κ₁ ∧
        κ₂ ≠ |(ν₁ ^ 3 / ν₂ ^ 3) * Real.mittagLefflerOne α 1| * κ₁ := by
  have hE1_gt : 1 < Real.mittagLefflerOne α 1 := by
    rw [Real.mittagLefflerOne_def]
    have hs := Real.hasSum_mittagLeffler hα0 1 1
    have hsum_le := hs.summable.sum_le_tsum ({0, 1} : Finset ℕ) (fun n _ ↦
      div_nonneg (pow_nonneg zero_le_one n) (Real.Gamma_pos_of_pos (by positivity)).le)
    rw [Finset.sum_pair zero_ne_one, hs.tsum_eq] at hsum_le
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, Real.Gamma_one, div_one,
      Nat.cast_one, mul_one] at hsum_le
    linarith [one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity : 0 < α + 1))]
  let ϕ : ℝ → ℝ := fun τ ↦
    Real.prabhakar α α 2 τ * Real.mittagLeffler α (α - 1) τ -
      Real.prabhakar α (α - 1) 2 τ * Real.mittagLeffler α α τ
  have hϕ0 : ϕ 0 = 0 := by
    dsimp only [ϕ]
    rw [Real.prabhakar_zero, Real.mittagLeffler_zero, Real.prabhakar_zero, Real.mittagLeffler_zero]
    ring
  have hd1 : HasDerivAt (fun τ ↦ Real.prabhakar α α 2 τ * Real.mittagLeffler α (α - 1) τ)
      ((2 * Real.prabhakar α (α + α) 3 0) * Real.mittagLeffler α (α - 1) 0 +
        Real.prabhakar α α 2 0 * Real.prabhakar α (α + (α - 1)) 2 0) 0 := by
    refine ((Real.hasDerivAt_prabhakar hα0 α 2 0).mul
      (Real.hasDerivAt_mittagLeffler hα0 (α - 1) 0)).congr_deriv ?_
    norm_num
  have hd2 : HasDerivAt (fun τ ↦ Real.prabhakar α (α - 1) 2 τ * Real.mittagLeffler α α τ)
      ((2 * Real.prabhakar α (α + (α - 1)) 3 0) * Real.mittagLeffler α α 0 +
        Real.prabhakar α (α - 1) 2 0 * Real.prabhakar α (α + α) 2 0) 0 := by
    refine ((Real.hasDerivAt_prabhakar hα0 (α - 1) 2 0).mul
      (Real.hasDerivAt_mittagLeffler hα0 α 0)).congr_deriv ?_
    norm_num
  have hϕ_deriv : HasDerivAt ϕ (-α / (Real.Gamma α * Real.Gamma (2 * α))) 0 := by
    refine (hd1.sub hd2).congr_deriv ?_
    rw [Real.prabhakar_zero, Real.mittagLeffler_zero, Real.prabhakar_zero,
      Real.prabhakar_zero, Real.prabhakar_zero, Real.mittagLeffler_zero,
      Real.prabhakar_zero, Real.prabhakar_zero,
      show α + α = 2 * α by ring, show α + (α - 1) = 2 * α - 1 by ring,
      inv_Gamma_sub_one_eq_div hα0, inv_Gamma_sub_one_eq_div (by positivity : 0 < 2 * α)]
    have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
    have hG2a : Real.Gamma (2 * α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hGa, hG2a]
    ring
  have hderiv_neg : -α / (Real.Gamma α * Real.Gamma (2 * α)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hα0)
      (mul_pos (Real.Gamma_pos_of_pos hα0) (Real.Gamma_pos_of_pos (by positivity)))
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp hϕ_deriv.tendsto_slope_zero
    (|-α / (Real.Gamma α * Real.Gamma (2 * α))| / 2) (half_pos (abs_pos.mpr hderiv_neg.ne))
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim
  let τ : ℝ := δ / 2
  have hτ_pos : 0 < τ := half_pos hδ_pos
  have hϕ_neg : ϕ τ < 0 := by
    have hmem : τ ∈ ({0} : Set ℝ)ᶜ := hτ_pos.ne'
    have hdist : dist τ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact half_lt_self hδ_pos
    have hclose := hδ hmem hdist
    rw [Real.dist_eq, abs_of_neg hderiv_neg] at hclose
    simp only [smul_eq_mul, zero_add, hϕ0, sub_zero, inv_mul_eq_div] at hclose
    have hquot : ϕ τ / τ < 0 := by linarith [(abs_lt.mp hclose).2]
    exact (div_neg_iff.mp hquot).resolve_left (fun h ↦ by linarith [h.2, hτ_pos]) |>.1
  let t : ℝ := τ ^ (1 / α)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hτ_pos (1 / α)
  have ht_rpow : t ^ α = τ := by
    dsimp only [t]; rw [← Real.rpow_mul hτ_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hg₁_pos : 0 < frenetJordanG1Series α 1 t := by
    rw [frenetJordanG1Series_eq hα0 1 ht_pos, one_mul, one_mul, ht_rpow]
    exact mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.mittagLeffler_pos hα0 hα0 hτ_pos.le)
  have hν₁_pos : 0 < curveSpeed (frenetJordanTraj α 1 0 1) t := by
    rw [curveSpeed_frenetJordanTraj hα0 1 0 1 ht_pos]
    refine Real.sqrt_pos.mpr ?_
    have h1 : 0 < ((0 : ℝ) ^ 2 + 1 ^ 2) * frenetJordanG1Series α 1 t ^ 2 := by positivity
    have h2 : 0 ≤ 1 ^ 2 * frenetJordanG2Series α 1 t ^ 2 := by positivity
    linarith [show 2 * (0 : ℝ) * 1 * frenetJordanG1Series α 1 t *
      frenetJordanG2Series α 1 t = 0 by ring]
  have hν₂_pos : 0 < curveSpeed (frenetJordanRestartTraj α 1 0 1 1) t := by
    rw [curveSpeed_frenetJordanRestartTraj hα0 1 0 1 zero_le_one ht_pos]
    refine Real.sqrt_pos.mpr ?_
    have hE1_pos : 0 < Real.mittagLefflerOne α (1 * (1 : ℝ) ^ α) := by
      simpa using zero_lt_one.trans hE1_gt
    have ht1 : (1 : ℝ) ^ α = 1 := Real.one_rpow α
    have hsum : Real.mittagLefflerOne α (1 * (1 : ℝ) ^ α) ^ 2 *
          (((0 : ℝ) ^ 2 + 1 ^ 2) * frenetJordanG1Series α 1 t ^ 2 +
            1 ^ 2 * frenetJordanG2Series α 1 t ^ 2 +
            2 * 0 * 1 * frenetJordanG1Series α 1 t * frenetJordanG2Series α 1 t) +
        (1 : ℝ) ^ α / α * Real.mittagLeffler α α (1 * (1 : ℝ) ^ α) *
          Real.mittagLefflerOne α (1 * (1 : ℝ) ^ α) * frenetJordanG1Series α 1 t *
          (2 * 0 * 1 * frenetJordanG1Series α 1 t +
            2 * 1 ^ 2 * frenetJordanG2Series α 1 t) +
        1 ^ 2 * (1 : ℝ) ^ (2 * α) / α ^ 2 *
          Real.mittagLeffler α α (1 * (1 : ℝ) ^ α) ^ 2 * frenetJordanG1Series α 1 t ^ 2 =
        (Real.mittagLefflerOne α (1 * (1 : ℝ) ^ α) * frenetJordanG2Series α 1 t +
          (1 / α) * Real.mittagLeffler α α (1 * (1 : ℝ) ^ α) *
            frenetJordanG1Series α 1 t) ^ 2 +
        (Real.mittagLefflerOne α (1 * (1 : ℝ) ^ α) * frenetJordanG1Series α 1 t) ^ 2 := by
      rw [ht1, Real.one_rpow]
      ring
    rw [hsum]
    have hpos2 : 0 < (Real.mittagLefflerOne α (1 * (1 : ℝ) ^ α) *
        frenetJordanG1Series α 1 t) ^ 2 := pow_pos (mul_pos hE1_pos hg₁_pos) 2
    linarith [sq_nonneg (Real.mittagLefflerOne α (1 * (1 : ℝ) ^ α) *
      frenetJordanG2Series α 1 t +
      (1 / α) * Real.mittagLeffler α α (1 * (1 : ℝ) ^ α) * frenetJordanG1Series α 1 t)]
  have hu₂_ne : frenetJordanU2 α 1 t ≠ 0 := by
    rw [frenetJordanU2_def, frenetJordanG2Series_eq hα0 1 ht_pos,
      frenetJordanDG1Series_eq hα0 1 ht_pos, frenetJordanDG2Series_eq hα0 1 ht_pos,
      frenetJordanG1Series_eq hα0 1 ht_pos, one_mul, one_mul, one_mul, ht_rpow]
    have hfac : t ^ (α - 1) * Real.prabhakar α α 2 τ *
          (t ^ (α - 2) * Real.mittagLeffler α (α - 1) τ) -
        t ^ (α - 2) * Real.prabhakar α (α - 1) 2 τ *
          (t ^ (α - 1) * Real.mittagLeffler α α τ) =
        (t ^ (α - 1) * t ^ (α - 2)) * ϕ τ := by
      dsimp only [ϕ]
      ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos ht_pos _).ne'
      (Real.rpow_pos_of_pos ht_pos _).ne') hϕ_neg.ne
  have hκ₁_pos : 0 < planarCurvature (frenetJordanTraj α 1 0 1) t := by
    rw [planarCurvature_frenetJordanTraj hα0 1 0 1 ht_pos]
    exact abs_pos.mpr (div_ne_zero (by simpa using hu₂_ne) (pow_ne_zero 3 hν₁_pos.ne'))
  refine ⟨t, ht_pos, hν₁_pos, hν₂_pos, hκ₁_pos, ?_⟩
  rw [planarCurvature_frenetJordanRestartTraj_eq_mul hα0 1 0 1 1 ht_pos]
  have ht1 : (1 : ℝ) ^ α = 1 := Real.one_rpow α
  rw [ht1, mul_one]
  set ν₁ := curveSpeed (frenetJordanTraj α 1 0 1) t
  set ν₂ := curveSpeed (frenetJordanRestartTraj α 1 0 1 1) t
  set κ₁ := planarCurvature (frenetJordanTraj α 1 0 1) t
  have hE1_pos : 0 < Real.mittagLefflerOne α 1 := zero_lt_one.trans hE1_gt
  have hpos1 : 0 ≤ (ν₁ ^ 3 / ν₂ ^ 3) * Real.mittagLefflerOne α 1 ^ 2 := by positivity
  have hpos2 : 0 ≤ (ν₁ ^ 3 / ν₂ ^ 3) * Real.mittagLefflerOne α 1 := by positivity
  rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
  intro hEq
  have hcancel : (ν₁ ^ 3 / ν₂ ^ 3) * Real.mittagLefflerOne α 1 ^ 2 =
      (ν₁ ^ 3 / ν₂ ^ 3) * Real.mittagLefflerOne α 1 :=
    mul_right_cancel₀ hκ₁_pos.ne' hEq
  have hratio_ne : ν₁ ^ 3 / ν₂ ^ 3 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 hν₁_pos.ne') (pow_ne_zero 3 hν₂_pos.ne')
  have hE_sq : Real.mittagLefflerOne α 1 ^ 2 = Real.mittagLefflerOne α 1 :=
    mul_left_cancel₀ hratio_ne hcancel
  nlinarith

end ErrataCounterexamples

end Papers.arxiv_1904_08715
