module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, Nguyen Ngoc Tu, "Error bounds
   in normal approximation for the squared-length of total spin in the mean field classical
   $N$-vector models", arXiv:1903.02216, https://arxiv.org/abs/1903.02216, DOI:
   https://doi.org/10.1214/19-ECP218. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_02216.Concentration
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Free-Energy Potential and Hubbard–Stratonovich Reduction

This module establishes the radial free-energy potential
$$\Phi_\beta(r) = \frac{r^2}{2} - \log Z_{\mathrm{vMF}}(\sqrt{\beta} r),$$
its quadratic lower and upper bounds around the unique global minimizer $r_0 = b / \sqrt{\beta} > 0$
in the supercritical phase $\beta > N \ge 2$, and the Hubbard–Stratonovich Gaussian-Gibbs
marginal identity reducing Gaussian perturbations of $\frac{\sqrt{\beta}}{n} S_n(\sigma)$ to the
one-dimensional free-energy density.

## Source correspondence

* Appendix, Lemma A.1: `freeEnergyPotential`,
  `freeEnergyPotential_quad_bounds`, `gibbs_gaussian_radial_integral`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise Real

namespace Papers.arxiv_1903_02216

/-! ### Radial von Mises–Fisher Partition Function and Free-Energy Potential -/

section FreeEnergyPotential

/-- Canonical unit axis vector $e_0 \in \mathbb{S}^{N-1}$ for $N \ge 1$. -/
@[expose] def unitAxis (N : ℕ) [NeZero N] : SpherePoint N :=
  ⟨EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩

/-- Radial profile $t \mapsto Z_{\mathrm{vMF}}(t e_0)$ of the von Mises–Fisher partition
function. -/
@[expose] def radialVmfPartition (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  vmfPartition N (t • (unitAxis N : VecN N))

/-- Unfolding identity for `radialVmfPartition`. -/
theorem radialVmfPartition_def (N : ℕ) [NeZero N] (t : ℝ) :
    radialVmfPartition N t = vmfPartition N (t • (unitAxis N : VecN N)) :=
  rfl

private lemma radialVmfPartition_pos (N : ℕ) [NeZero N] (t : ℝ) :
    0 < radialVmfPartition N t :=
  vmfPartition_pos N _

private lemma vmfPartition_eq_radialVmfPartition {N : ℕ} [NeZero N] (hN : 2 ≤ N) (v : VecN N) :
    vmfPartition N v = radialVmfPartition N ‖v‖ := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, radialVmfPartition, zero_smul]
  · set κ := ‖v‖
    have hκ : 0 < κ := norm_pos_iff.mpr hv
    let u : SpherePoint N := ⟨κ⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ.le),
        inv_mul_cancel₀ hκ.ne']⟩
    have hv_eq : v = κ • (u : VecN N) := by
      change v = κ • (κ⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    have hg : Continuous fun s : ℝ ↦ Real.exp (κ * s) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have h1 := integral_sphereUniformMeasure_inner_unit hN u hg
    have h2 := integral_sphereUniformMeasure_inner_unit hN (unitAxis N) hg
    have h1' : (∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), v⟫_ℝ ∂sphereUniformMeasure N) =
        ∫ x : SpherePoint N, Real.exp (κ * ⟪(x : VecN N), (u : VecN N)⟫_ℝ)
          ∂sphereUniformMeasure N := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hv_eq, inner_smul_right]
    have h2' : (∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), κ • (unitAxis N : VecN N)⟫_ℝ
          ∂sphereUniformMeasure N) =
        ∫ x : SpherePoint N, Real.exp (κ * ⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ)
          ∂sphereUniformMeasure N := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_right]
    have hrad_def : radialVmfPartition N ‖v‖ =
        vmfPartition N (κ • (unitAxis N : VecN N)) := rfl
    rw [hrad_def, vmfPartition_def, vmfPartition_def, h1', h2', h1, h2]

private lemma hasDerivAt_radialVmfPartition {N : ℕ} [NeZero N] (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialVmfPartition N) (radialVmfPartition N t * besselRatio N t) t := by
  let u := unitAxis N
  let F : ℝ → SpherePoint N → ℝ := fun s x ↦ Real.exp (s * ⟪(x : VecN N), (u : VecN N)⟫_ℝ)
  let F' : ℝ → SpherePoint N → ℝ := fun s x ↦
    ⟪(x : VecN N), (u : VecN N)⟫_ℝ * Real.exp (s * ⟪(x : VecN N), (u : VecN N)⟫_ℝ)
  have hrad_eq : radialVmfPartition N =
      fun s ↦ ∫ x : SpherePoint N, F s x ∂sphereUniformMeasure N := by
    funext s
    rw [radialVmfPartition, vmfPartition_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [inner_smul_right, mul_comm]
  rw [hrad_eq]
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := t) (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦ (by
      dsimp only [F]; fun_prop : Continuous (F s)).aestronglyMeasurable)
    ((by dsimp only [F]; fun_prop : Continuous (F t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (by dsimp only [F']; fun_prop : Continuous (F' t)).aestronglyMeasurable
    (bound := fun _ ↦ Real.exp (|t| + 1))
    (by
      refine Eventually.of_forall fun x ↦ ?_
      intro s hs
      dsimp only [F']
      have hs_le : |s| ≤ |t| + 1 := by
        have hd : |s - t| < 1 := by simpa [Real.dist_eq] using hs
        calc |s| = |(s - t) + t| := by ring_nf
          _ ≤ |s - t| + |t| := abs_add_le _ _
          _ ≤ |t| + 1 := by linarith
      have hinner_abs : |⟪(x : VecN N), (u : VecN N)⟫_ℝ| ≤ 1 := by
        calc |⟪(x : VecN N), (u : VecN N)⟫_ℝ|
            ≤ ‖(x : VecN N)‖ * ‖(u : VecN N)‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere u, mul_one]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |⟪(x : VecN N), (u : VecN N)⟫_ℝ| * Real.exp (s * ⟪(x : VecN N), (u : VecN N)⟫_ℝ)
          ≤ 1 * Real.exp (|s| * |⟪(x : VecN N), (u : VecN N)⟫_ℝ|) := by
            refine mul_le_mul hinner_abs (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le zero_le_one
            exact (le_abs_self _).trans (by rw [abs_mul])
        _ ≤ Real.exp (|t| + 1) := by
            rw [one_mul, Real.exp_le_exp]
            calc |s| * |⟪(x : VecN N), (u : VecN N)⟫_ℝ| ≤ |s| * 1 :=
                  mul_le_mul_of_nonneg_left hinner_abs (abs_nonneg _)
              _ ≤ |t| + 1 := by linarith)
    (integrable_const (μ := sphereUniformMeasure N) _)
    (Eventually.of_forall fun x s _ ↦ by
      dsimp only [F, F']
      have h1 : HasDerivAt (fun r : ℝ ↦ r * ⟪(x : VecN N), (u : VecN N)⟫_ℝ)
          ⟪(x : VecN N), (u : VecN N)⟫_ℝ s := by
        simpa using (hasDerivAt_id s).mul_const ⟪(x : VecN N), (u : VecN N)⟫_ℝ
      simpa [mul_comm] using h1.exp)
  have hmom := integral_vmfMeasure_coe hN (t • (u : VecN N))
  have hnorm_tu : ‖t • (u : VecN N)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere u, mul_one]
  have hinner_mom : ⟪∫ x : SpherePoint N, (x : VecN N) ∂vmfMeasure N (t • (u : VecN N)),
      (u : VecN N)⟫_ℝ = besselRatio N t := by
    rw [hmom, hnorm_tu, Real.besselIRatioDiv_eq_div (besselOrder N) ht.ne', inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, besselRatio_def]
    field_simp [ht.ne']
  rw [real_inner_comm (u : VecN N)
      (∫ x : SpherePoint N, (x : VecN N) ∂vmfMeasure N (t • (u : VecN N))),
    ← integral_inner ((continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))) (u : VecN N), integral_vmfMeasure] at hinner_mom
  have hnum_eq : (∫ x : SpherePoint N, F' t x ∂sphereUniformMeasure N) =
      radialVmfPartition N t * besselRatio N t := by
    have hcongr : (fun x : SpherePoint N ↦ F' t x) =
        fun x : SpherePoint N ↦
          Real.exp ⟪(x : VecN N), t • (u : VecN N)⟫_ℝ * ⟪(u : VecN N), (x : VecN N)⟫_ℝ := by
      funext x
      dsimp only [F']
      rw [inner_smul_right, real_inner_comm (u : VecN N) (x : VecN N)]
      ring
    rw [hcongr]
    have hdiv := (div_eq_iff (radialVmfPartition_pos N t).ne').mp hinner_mom
    simpa [radialVmfPartition, mul_comm] using hdiv
  convert hderiv.2 using 1
  rw [← hrad_eq]
  exact hnum_eq.symm

/-- One-dimensional free-energy potential
$\Phi_\beta(r) = \frac{r^2}{2} - \log Z_{\mathrm{vMF}}(\sqrt{\beta} r)$. -/
@[expose] def freeEnergyPotential (N : ℕ) [NeZero N] (β r : ℝ) : ℝ :=
  r ^ 2 / 2 - Real.log (radialVmfPartition N (Real.sqrt β * r))

/-- Definitional unfolding of `freeEnergyPotential`. -/
theorem freeEnergyPotential_def (N : ℕ) [NeZero N] (β r : ℝ) :
    freeEnergyPotential N β r =
      r ^ 2 / 2 - Real.log (radialVmfPartition N (Real.sqrt β * r)) := rfl

private lemma continuous_radialVmfPartition (N : ℕ) [NeZero N] :
    Continuous (radialVmfPartition N) :=
  (continuous_vmfPartition N).comp (continuous_id.smul continuous_const)

private lemma continuous_freeEnergyPotential (N : ℕ) [NeZero N] (β : ℝ) :
    Continuous (freeEnergyPotential N β) :=
  ((continuous_pow 2).div_const 2).sub
    (((continuous_radialVmfPartition N).comp (continuous_const.mul continuous_id)).log
      fun _ ↦ (radialVmfPartition_pos N _).ne')

private lemma hasDerivAt_freeEnergyPotential {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (freeEnergyPotential N β)
      (r - Real.sqrt β * besselRatio N (Real.sqrt β * r)) r := by
  have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
    convert ((hasDerivAt_pow 2 r).div_const 2) using 1
    ring
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.sqrt β * x) (Real.sqrt β) r := by
    simpa using (hasDerivAt_id r).const_mul (Real.sqrt β)
  have hrad := (hasDerivAt_radialVmfPartition hN (mul_pos hsq hr)).comp r hlin
  have hlog := hrad.log (radialVmfPartition_pos N _).ne'
  dsimp only [Function.comp] at hlog
  have hsimp : (radialVmfPartition N (Real.sqrt β * r) *
      besselRatio N (Real.sqrt β * r) * Real.sqrt β) /
      radialVmfPartition N (Real.sqrt β * r) =
      Real.sqrt β * besselRatio N (Real.sqrt β * r) := by
    field_simp [(radialVmfPartition_pos N _).ne']
  rw [hsimp] at hlog
  exact h1.sub hlog

private lemma hasDerivAt_deriv_freeEnergyPotential {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) {r : ℝ} (_hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ x - Real.sqrt β * besselRatio N (Real.sqrt β * x))
      (1 - β * deriv (besselRatio N) (Real.sqrt β * r)) r := by
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.sqrt β * x) (Real.sqrt β) r := by
    simpa using (hasDerivAt_id r).const_mul (Real.sqrt β)
  have hf : HasDerivAt (besselRatio N) (deriv (besselRatio N) (Real.sqrt β * r))
      (Real.sqrt β * r) :=
    (Real.analyticAt_besselIRatio hν1 _).differentiableAt.hasDerivAt
  have hcomp := (hf.comp r hlin).const_mul (Real.sqrt β)
  have hsub := (hasDerivAt_id r).sub hcomp
  convert hsub using 1
  · ext x; simp
  · have hsq_mul : Real.sqrt β * (Real.sqrt β * deriv (besselRatio N) (Real.sqrt β * r)) =
        β * deriv (besselRatio N) (Real.sqrt β * r) := by
      calc Real.sqrt β * (Real.sqrt β * deriv (besselRatio N) (Real.sqrt β * r))
          = (Real.sqrt β * Real.sqrt β) * deriv (besselRatio N) (Real.sqrt β * r) := by ring
        _ = β * deriv (besselRatio N) (Real.sqrt β * r) := by rw [Real.mul_self_sqrt hβ.le]
    linarith

/-- Quadratic lower and upper bounds on $\Phi_\beta(r) - \Phi_\beta(r_0)$ around the unique
global minimum $r_0 = b / \sqrt{\beta} > 0$. -/
lemma freeEnergyPotential_quad_bounds {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let _ : NeZero N := ⟨by omega⟩
    let r₀ := spontaneousMag hN hβ / Real.sqrt β
    ∃ κ : ℝ, 0 < κ ∧
      (∀ r : ℝ, 0 ≤ r →
        κ * (r - r₀) ^ 2 ≤ freeEnergyPotential N β r - freeEnergyPotential N β r₀) ∧
      (∀ r ∈ Icc r₀ (r₀ + 1),
        freeEnergyPotential N β r - freeEnergyPotential N β r₀ ≤ (1 / 2) * (r - r₀) ^ 2) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  set r₀ := b / Real.sqrt β
  have hr₀ : 0 < r₀ := div_pos hb hsq
  have hsq_r₀ : Real.sqrt β * r₀ = b := mul_div_cancel₀ b hsq.ne'
  let Φ := freeEnergyPotential N β
  let Φ' : ℝ → ℝ := fun r ↦ r - Real.sqrt β * besselRatio N (Real.sqrt β * r)
  let Φ'' : ℝ → ℝ := fun r ↦ 1 - β * deriv (besselRatio N) (Real.sqrt β * r)
  have hΦ'_r₀ : Φ' r₀ = 0 := by
    dsimp only [Φ']
    rw [hsq_r₀]
    have hb_eq : b = β * besselRatio N b := spontaneousMag_eq hN hβ
    calc r₀ - Real.sqrt β * besselRatio N b
        = (b - (Real.sqrt β * Real.sqrt β) * besselRatio N b) / Real.sqrt β := by
          dsimp only [r₀]; field_simp [hsq.ne']
      _ = (b - β * besselRatio N b) / Real.sqrt β := by rw [Real.mul_self_sqrt hβ_pos.le]
      _ = 0 := by rw [← hb_eq, sub_self, zero_div]
  have hc₀_pos : 0 < Φ'' r₀ := by
    dsimp only [Φ'']
    rw [hsq_r₀]
    exact one_sub_beta_mul_deriv_besselRatio_pos hN hβ
  -- Sign of `Φ'` on `(0, r₀)` and `(r₀, ∞)`:
  have hΦ'_neg : ∀ r ∈ Ioo 0 r₀, Φ' r < 0 := by
    intro r ⟨hr_pos, hr_lt⟩
    dsimp only [Φ']
    set x := Real.sqrt β * r
    have hx_pos : 0 < x := mul_pos hsq hr_pos
    have hx_lt : x < b := by rw [← hsq_r₀]; exact mul_lt_mul_of_pos_left hr_lt hsq
    have hanti := strictAntiOn_besselRatio_div_Ioi hN hx_pos hb hx_lt
    dsimp only at hanti
    have hfb : besselRatio N b / b = β⁻¹ := by
      have hb_eq : b = β * besselRatio N b := spontaneousMag_eq hN hβ
      field_simp [hb.ne', hβ_pos.ne']
      linarith
    rw [hfb, lt_div_iff₀ hx_pos] at hanti
    have hmul2 : r < Real.sqrt β * besselRatio N x := by
      have h1 : Real.sqrt β * (β⁻¹ * x) < Real.sqrt β * besselRatio N x :=
        mul_lt_mul_of_pos_left hanti hsq
      have h2 : Real.sqrt β * (β⁻¹ * x) = r := by
        dsimp only [x]
        calc Real.sqrt β * (β⁻¹ * (Real.sqrt β * r))
            = (Real.sqrt β * Real.sqrt β) * β⁻¹ * r := by ring
          _ = β * β⁻¹ * r := by rw [Real.mul_self_sqrt hβ_pos.le]
          _ = r := by field_simp [hβ_pos.ne']
      linarith
    linarith
  have hΦ'_pos : ∀ r ∈ Ioi r₀, 0 < Φ' r := by
    intro r hr_gt
    dsimp only [Φ']
    have hr_pos : 0 < r := hr₀.trans hr_gt
    set x := Real.sqrt β * r
    have hx_pos : 0 < x := mul_pos hsq hr_pos
    have hx_gt : b < x := by rw [← hsq_r₀]; exact mul_lt_mul_of_pos_left hr_gt hsq
    have hanti := strictAntiOn_besselRatio_div_Ioi hN hb hx_pos hx_gt
    dsimp only at hanti
    have hfb : besselRatio N b / b = β⁻¹ := by
      have hb_eq : b = β * besselRatio N b := spontaneousMag_eq hN hβ
      field_simp [hb.ne', hβ_pos.ne']
      linarith
    rw [hfb, div_lt_iff₀ hx_pos] at hanti
    have hmul : β * besselRatio N x < x := by
      calc β * besselRatio N x < β * (β⁻¹ * x) := mul_lt_mul_of_pos_left hanti hβ_pos
        _ = x := by field_simp [hβ_pos.ne']
    have hmul2 : Real.sqrt β * besselRatio N x < r := by
      have : Real.sqrt β * (Real.sqrt β * besselRatio N x) < Real.sqrt β * r := by
        calc Real.sqrt β * (Real.sqrt β * besselRatio N x)
            = (Real.sqrt β * Real.sqrt β) * besselRatio N x := by ring
          _ = β * besselRatio N x := by rw [Real.mul_self_sqrt hβ_pos.le]
          _ < x := hmul
          _ = Real.sqrt β * r := rfl
      exact lt_of_mul_lt_mul_left this hsq.le
    linarith
  -- Local quadratic lower bound near `r₀` from `HasDerivAt Φ' (Φ'' r₀) r₀`.
  have hΦ'_deriv := hasDerivAt_deriv_freeEnergyPotential hN hβ_pos hr₀
  rw [hasDerivAt_iff_tendsto_slope] at hΦ'_deriv
  have hev := (Metric.tendsto_nhds.mp hΦ'_deriv (Φ'' r₀ / 2) (by linarith))
  rw [nhdsWithin, Filter.Eventually, mem_inf_principal, Metric.mem_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hev
  set δ := min (δ₀ / 2) (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_r₀ : δ < r₀ := (min_le_right _ _).trans_lt (by linarith)
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hΦ'_cont : Continuous Φ' := continuous_id.sub
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun r ↦
      (Real.analyticAt_besselIRatio hν1 (Real.sqrt β * r)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt))
  have hlocal : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ),
      (Φ'' r₀ / 4) * (r - r₀) ^ 2 ≤ Φ r - Φ r₀ := by
    intro r ⟨hr1, hr2⟩
    have hΦ'_bound : ∀ t ∈ Icc (r₀ - δ) (r₀ + δ),
        (Φ'' r₀ / 2) * |t - r₀| ≤ |Φ' t| := by
      intro t ⟨ht1, ht2⟩
      rcases eq_or_ne t r₀ with rfl | hne
      · simp [hΦ'_r₀]
      · have ht_ball : t ∈ Metric.ball r₀ δ₀ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : δ ≤ δ₀ / 2 := min_le_left _ _
          constructor <;> linarith
        have hslope := hδ₀_sub ht_ball hne
        simp only [mem_ofPred_eq, Real.dist_eq, slope_def_field] at hslope
        have hslope' : |(t - r₀)⁻¹ * Φ' t - Φ'' r₀| < Φ'' r₀ / 2 := by
          convert hslope using 2
          dsimp only [Φ', Φ''] at hΦ'_r₀ ⊢
          rw [hΦ'_r₀]
          ring
        have habs := abs_sub_abs_le_abs_sub (Φ'' r₀) ((t - r₀)⁻¹ * Φ' t)
        rw [abs_sub_comm (Φ'' r₀) ((t - r₀)⁻¹ * Φ' t)] at habs
        have h1 : Φ'' r₀ / 2 ≤ |(t - r₀)⁻¹ * Φ' t| := by
          rw [abs_of_pos hc₀_pos] at habs
          dsimp only [Φ', Φ''] at hslope' habs ⊢
          have hsub : (1 - β * deriv (besselRatio N) (Real.sqrt β * r₀)) -
              |(t - r₀)⁻¹ * (t - Real.sqrt β * besselRatio N (Real.sqrt β * t))| <
              (1 - β * deriv (besselRatio N) (Real.sqrt β * r₀)) / 2 :=
            habs.trans_lt hslope'
          linarith
        rw [abs_mul, abs_inv] at h1
        have htr : 0 < |t - r₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
        calc (Φ'' r₀ / 2) * |t - r₀|
            ≤ (|t - r₀|⁻¹ * |Φ' t|) * |t - r₀| := mul_le_mul_of_nonneg_right h1 htr.le
          _ = |Φ' t| := by field_simp [htr.ne']
    rcases le_or_gt r₀ r with hge | hlt
    · -- Integrate `Φ' t ≥ (Φ'' r₀ / 2) * (t - r₀)` from `r₀` to `r`.
      have hdiff_on : ∀ t ∈ uIcc r₀ r, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
        rw [uIcc_of_le hge] at ht
        exact hasDerivAt_freeEnergyPotential hN hβ_pos (hr₀.trans_le ht.1)
      have hint1 : IntervalIntegrable Φ' volume r₀ r := hΦ'_cont.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ (Φ'' r₀ / 2) * (t - r₀)) volume r₀ r :=
        (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on hint1
      have hquad_int : (∫ t in r₀..r, (Φ'' r₀ / 2) * (t - r₀)) =
          (Φ'' r₀ / 4) * (r - r₀) ^ 2 := by
        have hanti : ∀ t ∈ uIcc r₀ r,
            HasDerivAt (fun x : ℝ ↦ (Φ'' r₀ / 4) * (x - r₀) ^ 2) ((Φ'' r₀ / 2) * (t - r₀)) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ ↦ x - r₀) 1 t := (hasDerivAt_id t).sub_const r₀
          convert (h1.fun_pow 2).const_mul (Φ'' r₀ / 4) using 1
          simp only [Nat.cast_ofNat]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint2]
        ring
      rw [← hftc, ← hquad_int]
      refine intervalIntegral.integral_mono_on hge hint2 hint1 fun t ht ↦ ?_
      have hb1 := hΦ'_bound t ⟨by linarith [ht.1], ht.2.trans hr2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hb1
      have hΦ'_nn : 0 ≤ Φ' t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt'
        · rw [hΦ'_r₀]
        · exact (hΦ'_pos t hgt').le
      rwa [abs_of_nonneg hΦ'_nn] at hb1
    · -- Integrate `-Φ' t ≥ (Φ'' r₀ / 2) * (r₀ - t)` from `r` to `r₀`.
      have hdiff_on : ∀ t ∈ uIcc r r₀, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
        rw [uIcc_of_le hlt.le] at ht
        exact hasDerivAt_freeEnergyPotential hN hβ_pos ((by linarith : 0 < r).trans_le ht.1)
      have hint1 : IntervalIntegrable Φ' volume r r₀ := hΦ'_cont.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ (Φ'' r₀ / 2) * (t - r₀)) volume r r₀ :=
        (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on hint1
      have hquad_int : (∫ t in r..r₀, (Φ'' r₀ / 2) * (t - r₀)) =
          -((Φ'' r₀ / 4) * (r - r₀) ^ 2) := by
        have hanti : ∀ t ∈ uIcc r r₀,
            HasDerivAt (fun x : ℝ ↦ (Φ'' r₀ / 4) * (x - r₀) ^ 2) ((Φ'' r₀ / 2) * (t - r₀)) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ ↦ x - r₀) 1 t := (hasDerivAt_id t).sub_const r₀
          convert (h1.fun_pow 2).const_mul (Φ'' r₀ / 4) using 1
          simp only [Nat.cast_ofNat]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint2]
        ring
      have hmono := intervalIntegral.integral_mono_on hlt.le hint1 hint2 fun t ht ↦ ?_
      · linarith [hftc, hquad_int, hmono]
      · have hb1 := hΦ'_bound t ⟨hr1.trans ht.1, by linarith [ht.2]⟩
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hb1
        have hΦ'_np : Φ' t ≤ 0 := by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt'
          · rw [hΦ'_r₀]
          · exact (hΦ'_neg t ⟨(by linarith : 0 < r).trans_le ht.1, hlt'⟩).le
        rw [abs_of_nonpos hΦ'_np] at hb1
        linarith
  -- Monotonicity of `Φ` on `[0, r₀]` and `[r₀, ∞)`.
  have hΦ_anti : AntitoneOn Φ (Icc 0 r₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r₀)
      (continuous_freeEnergyPotential N β).continuousOn ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (hasDerivAt_freeEnergyPotential hN hβ_pos hr.1).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hasDerivAt_freeEnergyPotential hN hβ_pos hr.1).deriv]
      exact (hΦ'_neg r hr).le
  have hΦ_mono : MonotoneOn Φ (Ici r₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici r₀)
      (continuous_freeEnergyPotential N β).continuousOn ?_ ?_
    · intro r hr
      rw [interior_Ici] at hr
      exact (hasDerivAt_freeEnergyPotential hN hβ_pos
        (hr₀.trans hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hasDerivAt_freeEnergyPotential hN hβ_pos (hr₀.trans hr)).deriv]
      exact (hΦ'_pos r hr).le
  -- Upper bound `(1 / 2) * (r - r₀) ^ 2` on `[r₀, r₀ + 1]`.
  have hf_mono : MonotoneOn (besselRatio N) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (Real.analyticAt_besselIRatio hν1 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (Real.analyticAt_besselIRatio hν1 x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact (besselRatio_deriv_bounds hN hx).1.le
  have hupper : ∀ r ∈ Icc r₀ (r₀ + 1), Φ r - Φ r₀ ≤ (1 / 2) * (r - r₀) ^ 2 := by
    intro r ⟨hr1, _⟩
    have hdiff_on : ∀ t ∈ uIcc r₀ r, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
      rw [uIcc_of_le hr1] at ht
      exact hasDerivAt_freeEnergyPotential hN hβ_pos (hr₀.trans_le ht.1)
    have hint1 : IntervalIntegrable Φ' volume r₀ r := hΦ'_cont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t - r₀) volume r₀ r :=
      (continuous_id.sub continuous_const).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on hint1
    have hquad_int : (∫ t in r₀..r, (t - r₀)) = (1 / 2) * (r - r₀) ^ 2 := by
      have hanti : ∀ t ∈ uIcc r₀ r,
          HasDerivAt (fun x : ℝ ↦ (1 / 2) * (x - r₀) ^ 2) (t - r₀) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ ↦ x - r₀) 1 t := (hasDerivAt_id t).sub_const r₀
        convert (h1.fun_pow 2).const_mul (1 / 2 : ℝ) using 1
        simp only [Nat.cast_ofNat]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint2]
      ring
    rw [← hftc, ← hquad_int]
    refine intervalIntegral.integral_mono_on hr1 hint1 hint2 fun t ht ↦ ?_
    dsimp only [Φ']
    have hf_le : besselRatio N (Real.sqrt β * r₀) ≤ besselRatio N (Real.sqrt β * t) :=
      hf_mono (mul_nonneg hsq.le hr₀.le) (mul_nonneg hsq.le (hr₀.trans_le ht.1).le)
        (mul_le_mul_of_nonneg_left ht.1 hsq.le)
    have hmul_le : Real.sqrt β * besselRatio N (Real.sqrt β * r₀) ≤
        Real.sqrt β * besselRatio N (Real.sqrt β * t) :=
      mul_le_mul_of_nonneg_left hf_le hsq.le
    dsimp only [Φ'] at hΦ'_r₀
    linarith
  -- Coercive tail for `r ≥ R_max`.
  set R_max := max (r₀ + δ + 1) (r₀ + 4 * Real.sqrt β + 2 * |Φ r₀| + 4)
  have htail : ∀ r : ℝ, R_max ≤ r → (1 / 4 : ℝ) * (r - r₀) ^ 2 ≤ Φ r - Φ r₀ := by
    intro r hr
    have hr_pos : 0 < r := (by positivity : 0 < r₀ + δ + 1).trans_le ((le_max_left _ _).trans hr)
    have hr_b : r₀ + 4 * Real.sqrt β + 2 * |Φ r₀| + 4 ≤ r := (le_max_right _ _).trans hr
    have hrad_le : radialVmfPartition N (Real.sqrt β * r) ≤ Real.exp (Real.sqrt β * r) := by
      rw [radialVmfPartition, vmfPartition_def]
      calc ∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), (Real.sqrt β * r) • (unitAxis N : VecN N)⟫_ℝ
            ∂sphereUniformMeasure N
          ≤ ∫ _ : SpherePoint N, Real.exp (Real.sqrt β * r) ∂sphereUniformMeasure N := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
              (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
            rw [Real.exp_le_exp, inner_smul_right]
            have h1 : ⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ ≤ 1 := by
              calc ⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ
                  ≤ ‖(x : VecN N)‖ * ‖(unitAxis N : VecN N)‖ := real_inner_le_norm _ _
                _ = 1 := by
                    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (unitAxis N), mul_one]
            nlinarith [mul_nonneg hsq.le hr_pos.le]
        _ = Real.exp (Real.sqrt β * r) := by simp
    have hlog_le : Real.log (radialVmfPartition N (Real.sqrt β * r)) ≤ Real.sqrt β * r :=
      (Real.log_le_log (radialVmfPartition_pos N _) hrad_le).trans_eq (Real.log_exp _)
    have hΦ_ge : r ^ 2 / 2 - Real.sqrt β * r ≤ Φ r := by
      dsimp only [Φ, freeEnergyPotential]; linarith
    have habs_r₀ : Φ r₀ ≤ |Φ r₀| := le_abs_self _
    have habs_nn : 0 ≤ |Φ r₀| := abs_nonneg _
    have hsq_le : (r - r₀) ^ 2 ≤ r ^ 2 := by
      have h1 : 0 ≤ r - r₀ := by linarith
      have h2 : r - r₀ ≤ r := by linarith
      nlinarith
    have hr4 : 4 ≤ r := by linarith
    nlinarith
  -- Compact intermediate region `K = [0, r₀ - δ] ∪ [r₀ + δ, R_max]`.
  let K : Set ℝ := Icc 0 (r₀ - δ) ∪ Icc (r₀ + δ) R_max
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, Or.inl ⟨le_rfl, by linarith⟩⟩
  let q : ℝ → ℝ := fun r ↦ (Φ r - Φ r₀) / (r - r₀) ^ 2
  have hq_cont : ContinuousOn q K := by
    refine ContinuousOn.div ((continuous_freeEnergyPotential N β).sub continuous_const).continuousOn
      ((continuous_id.sub continuous_const).pow 2).continuousOn fun r hr h0 ↦ ?_
    have hne : r - r₀ = 0 := sq_eq_zero_iff.mp h0
    rcases hr with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
  obtain ⟨r_min, hr_min_mem, hr_min⟩ := hK_comp.exists_isMinOn hK_ne hq_cont
  have hq_pos : 0 < q r_min := by
    dsimp only [q]
    have hden_pos : 0 < (r_min - r₀) ^ 2 := by
      rcases hr_min_mem with ⟨_, h1⟩ | ⟨h1, _⟩ <;> exact sq_pos_of_ne_zero (by linarith)
    refine div_pos ?_ hden_pos
    rcases hr_min_mem with ⟨h0, h1⟩ | ⟨h1, _⟩
    · have h1' : Φ (r₀ - δ) ≤ Φ r_min :=
        hΦ_anti ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h1
      have hloc_δ := hlocal (r₀ - δ) ⟨le_rfl, by linarith⟩
      have hpos_δ : 0 < (Φ'' r₀ / 4) * ((r₀ - δ) - r₀) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
      linarith
    · have h1' : Φ (r₀ + δ) ≤ Φ r_min :=
        hΦ_mono (by linarith : r₀ ≤ r₀ + δ) (by linarith : r₀ ≤ r_min) h1
      have hloc_δ := hlocal (r₀ + δ) ⟨by linarith, le_rfl⟩
      have hpos_δ : 0 < (Φ'' r₀ / 4) * ((r₀ + δ) - r₀) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
      linarith
  refine ⟨min (Φ'' r₀ / 4) (min (1 / 4) (q r_min)),
    lt_min (by linarith) (lt_min (by norm_num) hq_pos), ?_, hupper⟩
  intro r hr_nn
  by_cases hloc_mem : r ∈ Icc (r₀ - δ) (r₀ + δ)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hlocal r hloc_mem)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hloc_mem
    by_cases htail_mem : R_max ≤ r
    · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (sq_nonneg _)).trans (htail r htail_mem)
    · have hrK : r ∈ K := by
        rcases hloc_mem with hlt1 | hgt2
        · exact Or.inl ⟨hr_nn, hlt1.le⟩
        · exact Or.inr ⟨hgt2.le, le_of_not_ge htail_mem⟩
      have hq_le : q r_min ≤ q r := hr_min hrK
      have hden_nn : 0 ≤ (r - r₀) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hq_le hden_nn
      have hne : r - r₀ ≠ 0 := by
        rcases hrK with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
      dsimp only [q] at hmul
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hne)] at hmul
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (sq_nonneg _)).trans hmul

end FreeEnergyPotential

/-! ### Hubbard–Stratonovich Marginal Identity -/

section HubbardStratonovich

private lemma integrable_finset_sum_pi {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pi {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_pi s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Second moment of the squared Euclidean norm under the standard Gaussian measure on
$\mathbb{R}^N$. -/
lemma integral_stdGaussian_norm_sq (N : ℕ) :
    ∫ z : VecN N, ‖z‖ ^ 2 ∂stdGaussian (VecN N) = (N : ℝ) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  have hpi : stdGaussian (VecN N) =
      (Measure.pi fun _ : Fin N ↦ γ₁).map (WithLp.toLp 2) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin N)).symm
  rw [hpi, integral_map (f := fun z : VecN N ↦ ‖z‖ ^ 2) (φ := WithLp.toLp 2)
    (WithLp.measurable_toLp 2 (Fin N → ℝ)).aemeasurable
    (continuous_norm.pow 2).aestronglyMeasurable]
  have hnorm_sum : (fun x : Fin N → ℝ ↦ ‖(WithLp.toLp 2 x : VecN N)‖ ^ 2) =
      fun x : Fin N → ℝ ↦ ∑ i : Fin N, x i ^ 2 := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_sum]
  have hint_coord : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun x : Fin N → ℝ ↦ x i ^ 2) (Measure.pi fun _ : Fin N ↦ γ₁) := by
    intro i _
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ γ₁) i
    have hsq_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2)
        ((Measure.pi fun _ : Fin N ↦ γ₁).map (Function.eval i)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable
    refine (integrable_map_measure hsq_meas (measurable_pi_apply i).aemeasurable).mp ?_
    rw [hmp.map_eq]
    simpa [γ₁] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [integral_finset_sum_pi _ hint_coord]
  have heach : ∀ i : Fin N,
      (∫ x : Fin N → ℝ, x i ^ 2 ∂Measure.pi fun _ : Fin N ↦ γ₁) = 1 := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ γ₁) i
    have hmap_int : (∫ t : ℝ, t ^ 2 ∂((Measure.pi fun _ : Fin N ↦ γ₁).map (Function.eval i))) =
        ∫ x : Fin N → ℝ, x i ^ 2 ∂Measure.pi fun _ : Fin N ↦ γ₁ :=
      integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable
    rw [hmp.map_eq] at hmap_int
    rw [← hmap_int]
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)] at hvar
    simp only [id_eq, Pi.pow_apply] at hvar
    rw [integral_id_gaussianReal] at hvar
    simpa [γ₁] using hvar
  simp [heach]

/-- Product-measure factorization of the exponential linear functional over `k` independent
uniformly distributed unit vectors in $\mathbb{S}^{N-1}$. -/
private lemma integral_exp_inner_uniformSpinMeasure {N : ℕ} [NeZero N] (w : VecN N) :
    ∀ k : ℕ,
      ∫ σ : SpinConfig N k, Real.exp ⟪w, totalSpin σ⟫_ℝ ∂uniformSpinMeasure N k =
        (vmfPartition N w) ^ k
  | 0 => by
      have : IsProbabilityMeasure (uniformSpinMeasure N 0) := by
        rw [uniformSpinMeasure_def]; infer_instance
      have h0 : ∀ σ : SpinConfig N 0, Real.exp ⟪w, totalSpin σ⟫_ℝ = 1 := fun σ ↦ by
        simp [totalSpin_def]
      simp [h0]
  | k + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ SpherePoint N) 0
      have hmp : MeasurePreserving e (uniformSpinMeasure N (k + 1))
          ((sphereUniformMeasure N).prod (uniformSpinMeasure N k)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ sphereUniformMeasure N) 0
      have hmp_symm : MeasurePreserving e.symm
          ((sphereUniformMeasure N).prod (uniformSpinMeasure N k))
          (uniformSpinMeasure N (k + 1)) := hmp.symm
      rw [← hmp_symm.integral_comp' (fun σ : SpinConfig N (k + 1) ↦ Real.exp ⟪w, totalSpin σ⟫_ℝ)]
      have hcongr : (fun p : SpherePoint N × SpinConfig N k ↦
          Real.exp ⟪w, totalSpin (e.symm p)⟫_ℝ) =
          fun p : SpherePoint N × SpinConfig N k ↦
            Real.exp ⟪(p.1 : VecN N), w⟫_ℝ * Real.exp ⟪w, totalSpin p.2⟫_ℝ := by
        funext ⟨x, σ'⟩
        have hsum : totalSpin (e.symm (x, σ')) = (x : VecN N) + totalSpin σ' := by
          rw [totalSpin_def, totalSpin_def, Fin.sum_univ_succ]
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hsum, inner_add_right, Real.exp_add, real_inner_comm w (x : VecN N)]
      rw [hcongr]
      have hi1 : Integrable (fun x : SpherePoint N ↦ Real.exp ⟪(x : VecN N), w⟫_ℝ)
          (sphereUniformMeasure N) :=
        (Real.continuous_exp.comp
          (continuous_subtype_val.inner continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun σ' : SpinConfig N k ↦ Real.exp ⟪w, totalSpin σ'⟫_ℝ)
          (uniformSpinMeasure N k) :=
        (Real.continuous_exp.comp
          (continuous_const.inner
            (continuous_totalSpin (N := N) (n := k)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_prod_mul (fun x : SpherePoint N ↦ Real.exp ⟪(x : VecN N), w⟫_ℝ)
        (fun σ' : SpinConfig N k ↦ Real.exp ⟪w, totalSpin σ'⟫_ℝ),
        ← vmfPartition_def, integral_exp_inner_uniformSpinMeasure w k, pow_succ']

/-- Scaling and translating a Lebesgue integral on `VecN N` by $z \mapsto c^{-1} z + m$ for
$c > 0$. -/
private lemma integral_vecN_inv_smul_add {N : ℕ} {c : ℝ} (hc : 0 < c) (m : VecN N)
    {f : VecN N → ℝ} (hf : Continuous f) :
    (∫ z : VecN N, f (c⁻¹ • z + m)) = c ^ N * ∫ y : VecN N, f y := by
  have hadd : (∫ z : VecN N, f (c⁻¹ • z + m)) = ∫ z : VecN N, f (c⁻¹ • (z + c • m)) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    congr 1
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [hadd, integral_add_right_eq_self (fun z : VecN N ↦ f (c⁻¹ • z)) (c • m)]
  have hsmul := Measure.addHaar_smul (volume : Measure (VecN N)) c
  have hfinrank : Module.finrank ℝ (VecN N) = N := finrank_euclideanSpace_fin
  have hmap : (volume : Measure (VecN N)).map (fun y : VecN N ↦ c⁻¹ • y) =
      ENNReal.ofReal (c ^ N) • (volume : Measure (VecN N)) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul c⁻¹).measurable hs, smul_apply, smul_eq_mul]
    have hpre : (fun y : VecN N ↦ c⁻¹ • y) ⁻¹' s = c • s := by
      ext y
      simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    rw [hpre, hsmul, hfinrank, abs_of_nonneg (pow_nonneg hc.le N)]
  rw [← integral_map (continuous_const_smul c⁻¹).measurable.aemeasurable hf.aestronglyMeasurable,
    hmap, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hc.le N), smul_eq_mul]

/-- Integrability of $(1 + \|y\|^2) e^{-a \|y\|^2}$ on `VecN N` for $a > 0$. -/
lemma integrable_one_add_norm_sq_mul_exp_neg_sq (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : VecN N ↦ (1 + ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2)) := by
  let v : NNReal := ⟨(2 * a)⁻¹, by positivity⟩
  have hv : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero]
    exact inv_ne_zero (by positivity)
  let γ₁ : Measure ℝ := gaussianReal 0 v
  have h1d_zero : Integrable (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) := by
    have hbase : Integrable (fun _ : ℝ ↦ (1 : ℝ)) γ₁ := integrable_const 1
    dsimp only [γ₁] at hbase
    rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def,
      integrable_withDensity_iff
        (by fun_prop : Measurable fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v x))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hbase
    have hconst : (0 : ℝ) < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    have hv_coe : (v : ℝ) = (2 * a)⁻¹ := rfl
    have hcongr : (fun t : ℝ ↦ (1 : ℝ) * (ENNReal.ofReal (gaussianPDFReal 0 v t)).toReal) =
        fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-a * t ^ 2) := by
      funext t
      rw [one_mul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v t), gaussianPDFReal_def]
      dsimp only
      congr 2
      rw [sub_zero, hv_coe]
      field_simp [ha.ne']
    rw [hcongr] at hbase
    exact (hbase.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))).congr
      (Eventually.of_forall fun t ↦ by field_simp [hconst.ne'])
  have h1d_sq : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t ^ 2)) := by
    have hbase : Integrable (fun t : ℝ ↦ t ^ 2) γ₁ :=
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    dsimp only [γ₁] at hbase
    rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def,
      integrable_withDensity_iff
        (by fun_prop : Measurable fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v x))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hbase
    have hconst : (0 : ℝ) < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    have hv_coe : (v : ℝ) = (2 * a)⁻¹ := rfl
    have hcongr : (fun t : ℝ ↦ t ^ 2 * (ENNReal.ofReal (gaussianPDFReal 0 v t)).toReal) =
        fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (t ^ 2 * Real.exp (-a * t ^ 2)) := by
      funext t
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v t), gaussianPDFReal_def]
      dsimp only
      have hexp : -(t - 0) ^ 2 / (2 * (v : ℝ)) = -a * t ^ 2 := by
        rw [sub_zero, hv_coe]
        field_simp [ha.ne']
      rw [hexp]
      ring
    rw [hcongr] at hbase
    exact (hbase.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))).congr
      (Eventually.of_forall fun t ↦ by field_simp [hconst.ne'])
  let e := MeasurableEquiv.toLp 2 (Fin N → ℝ)
  have hmp : MeasurePreserving e.symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin N)).symm
  have hgoal_eq : (fun y : VecN N ↦ (1 + ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2)) =
      ((fun x : Fin N → ℝ ↦ (1 + ‖e x‖ ^ 2) * Real.exp (-a * ‖e x‖ ^ 2)) ∘ e.symm) := by
    funext y
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  rw [hgoal_eq, hmp.integrable_comp_emb e.symm.measurableEmbedding]
  have hcongr : (fun x : Fin N → ℝ ↦ (1 + ‖e x‖ ^ 2) * Real.exp (-a * ‖e x‖ ^ 2)) =
      fun x : Fin N → ℝ ↦ (∏ i : Fin N, Real.exp (-a * x i ^ 2)) +
        ∑ j : Fin N, (∏ i : Fin N, if i = j then x i ^ 2 * Real.exp (-a * x i ^ 2)
          else Real.exp (-a * x i ^ 2)) := by
    funext x
    simp only [e, MeasurableEquiv.coe_toLp, EuclideanSpace.real_norm_sq_eq]
    have hexp_prod : Real.exp (-a * ∑ i : Fin N, x i ^ 2) =
        ∏ i : Fin N, Real.exp (-a * x i ^ 2) := by
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hexp_prod, add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : (∏ i : Fin N, if i = j then x i ^ 2 * Real.exp (-a * x i ^ 2)
        else Real.exp (-a * x i ^ 2)) =
        (∏ i : Fin N, if i = j then x i ^ 2 else 1) * (∏ i : Fin N, Real.exp (-a * x i ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, Finset.prod_ite_eq']
    simp
  rw [hcongr]
  refine Integrable.add ?_ ?_
  · exact Integrable.fintype_prod (f := fun (_ : Fin N) (t : ℝ) ↦ Real.exp (-a * t ^ 2))
      fun _ ↦ h1d_zero
  · refine integrable_finset_sum_pi _ fun j _ ↦ ?_
    refine Integrable.fintype_prod (f := fun (i : Fin N) (t : ℝ) ↦
      if i = j then t ^ 2 * Real.exp (-a * t ^ 2) else Real.exp (-a * t ^ 2)) fun i ↦ ?_
    split_ifs
    · exact h1d_sq
    · exact h1d_zero

/-- Hubbard–Stratonovich marginal identity: for any continuous radial test function $g$ with
at most quadratic growth, integrating $g(\|n^{-1/2} Z + \frac{\sqrt{\beta}}{n} S_n(\sigma)\|)$
over $Z \sim \mathcal{N}(0, I_N)$ and $\sigma \sim P_{n,\beta}$ produces the one-dimensional
free-energy weight $\exp(-n \Phi_\beta(\|y\|))$. -/
lemma gibbs_gaussian_radial_integral {N n : ℕ} [NeZero N] [NeZero n] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {Cg : ℝ} (hg_bound : ∀ r : ℝ, |g r| ≤ Cg * (1 + r ^ 2)) :
    let K := ((2 * Real.pi) ^ (-(N : ℝ) / 2) * (Real.sqrt (n : ℝ)) ^ N) /
      partitionFunction N n β
    (∫ σ : SpinConfig N n,
      (∫ z : VecN N,
        g ‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖
        ∂stdGaussian (VecN N))
      ∂gibbsMeasure N n β) =
      K * ∫ y : VecN N, g ‖y‖ * Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖)) := by
  intro K
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  let cπ : ℝ := (2 * Real.pi) ^ (-(N : ℝ) / 2)
  have hcπ_pos : 0 < cπ := by dsimp only [cπ]; positivity
  -- Step 1: Rewrite inner Gaussian expectation via Lebesgue density and `z ↦ (√n)⁻¹ z + m`.
  have hinner : ∀ σ : SpinConfig N n,
      (∫ z : VecN N,
        g ‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖
        ∂stdGaussian (VecN N)) =
      (cπ * (Real.sqrt (n : ℝ)) ^ N) * ∫ y : VecN N, g ‖y‖ * Real.exp
        (-(Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2) := by
    intro σ
    let m : VecN N := (Real.sqrt β / (n : ℝ)) • totalSpin σ
    rw [_root_.TauCeti.Probability.stdGaussian_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr1 : (fun z : VecN N ↦
        (ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin N) : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / 2))).toReal •
          g ‖(Real.sqrt (n : ℝ))⁻¹ • z + m‖) =
        fun z : VecN N ↦
          cπ * (g ‖(Real.sqrt (n : ℝ))⁻¹ • z + m‖ *
            Real.exp (-(Real.sqrt (n : ℝ) * ‖((Real.sqrt (n : ℝ))⁻¹ • z + m) - m‖) ^ 2 / 2)) := by
      funext z
      have hcancel : Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * ‖z‖) = ‖z‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hsqn.ne', one_mul]
      rw [Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqn.le), hcancel]
      dsimp only [cπ]
      ring
    rw [hcongr1, integral_const_mul]
    have hf_cont : Continuous fun y : VecN N ↦
        g ‖y‖ * Real.exp (-(Real.sqrt (n : ℝ) * ‖y - m‖) ^ 2 / 2) :=
      (hg_cont.comp continuous_norm).mul (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_id.sub continuous_const).norm).pow 2).neg.div_const
          2))
    rw [integral_vecN_inv_smul_add hsqn m hf_cont]
    ring
  simp_rw [hinner]
  -- Step 2: Expand `gibbsMeasure N n β` and swap the `σ` and `y` integrals via Fubini.
  have hZ_pos : 0 < partitionFunction N n β := partitionFunction_pos N n β
  have hdens_meas : Measurable fun σ : SpinConfig N n ↦
      ENNReal.ofReal (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_hamiltonian)).div_const _).measurable
  rw [gibbsMeasure_def, integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let F : SpinConfig N n → VecN N → ℝ := fun σ y ↦
    K * (g ‖y‖ * Real.exp (-β * hamiltonian σ -
      (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2))
  have hcongr2 : (fun σ : SpinConfig N n ↦
      (ENNReal.ofReal (Real.exp (-β * hamiltonian σ) / partitionFunction N n β)).toReal •
        ((cπ * (Real.sqrt (n : ℝ)) ^ N) * ∫ y : VecN N, g ‖y‖ * Real.exp
          (-(Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2))) =
      fun σ : SpinConfig N n ↦ ∫ y : VecN N, F σ y := by
    funext σ
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F, K, cπ]
    have hexp_sub : Real.exp (-β * hamiltonian σ -
        (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2) =
        Real.exp (-β * hamiltonian σ) *
          Real.exp
            (-(Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_div]
    rw [hexp_sub]
    ring
  rw [hcongr2]
  let C_dom : ℝ := |K| * |Cg| * Real.exp ((n : ℝ) * β)
  have hF_cont : Continuous (Function.uncurry F) := by
    have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
    have hH_cont : Continuous (@hamiltonian N n) := continuous_hamiltonian
    have hg_y : Continuous fun p : SpinConfig N n × VecN N ↦ g ‖p.2‖ :=
      hg_cont.comp (continuous_norm.comp continuous_snd)
    have hdiff_p : Continuous fun p : SpinConfig N n × VecN N ↦
        p.2 - (Real.sqrt β / (n : ℝ)) • totalSpin p.1 :=
      continuous_snd.sub ((continuous_const (y := Real.sqrt β / (n : ℝ))).smul
        (hS_cont.comp continuous_fst))
    have hexp_p : Continuous fun p : SpinConfig N n × VecN N ↦
        Real.exp (-β * hamiltonian p.1 -
          (Real.sqrt (n : ℝ) * ‖p.2 - (Real.sqrt β / (n : ℝ)) • totalSpin p.1‖) ^ 2 / 2) :=
      Real.continuous_exp.comp ((continuous_const.mul (hH_cont.comp continuous_fst)).sub
        (((continuous_const.mul hdiff_p.norm).pow 2).div_const 2))
    exact continuous_const.mul (hg_y.mul hexp_p)
  have hF_dom : ∀ (σ : SpinConfig N n) (y : VecN N),
      ‖F σ y‖ ≤ C_dom * ((1 + ‖y‖ ^ 2) * Real.exp (-((n : ℝ) / 4) * ‖y‖ ^ 2)) := by
    intro σ y
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hm_norm : ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ≤ Real.sqrt β := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (Real.sqrt β / (n : ℝ)) * ‖totalSpin σ‖
          ≤ (Real.sqrt β / (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (norm_totalSpin_le σ) (by positivity)
        _ = Real.sqrt β := div_mul_cancel₀ _ hn_pos.ne'
    have hquad_lower : ((n : ℝ) / 4) * ‖y‖ ^ 2 - (n : ℝ) * β / 2 ≤
        (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2 := by
      have hpar : ‖y‖ ^ 2 ≤ 2 * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ^ 2 +
          2 * ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ^ 2 := by
        have heq : y = (y - (Real.sqrt β / (n : ℝ)) • totalSpin σ) +
            (Real.sqrt β / (n : ℝ)) • totalSpin σ := by abel
        calc ‖y‖ ^ 2 = ‖(y - (Real.sqrt β / (n : ℝ)) • totalSpin σ) +
                (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ^ 2 := by conv_lhs => rw [heq]
          _ ≤ (‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ +
                ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 := by
                gcongr; exact norm_add_le _ _
          _ ≤ 2 * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ^ 2 +
                2 * ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ^ 2 := by
                nlinarith [sq_nonneg (‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ -
                  ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖)]
      have hm_sq : ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ^ 2 ≤ β := by
        nlinarith [norm_nonneg ((Real.sqrt β / (n : ℝ)) • totalSpin σ), Real.sq_sqrt hβ.le]
      have hmul_sq : (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 =
          (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
      rw [hmul_sq]
      nlinarith
    have hH_le : -β * hamiltonian σ ≤ (n : ℝ) * β / 2 := by
      rw [neg_mul_hamiltonian_eq hn β σ]
      have hS_sq : ‖totalSpin σ‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (totalSpin σ), norm_totalSpin_le σ]
      calc (β / (2 * (n : ℝ))) * ‖totalSpin σ‖ ^ 2
          ≤ (β / (2 * (n : ℝ))) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hS_sq (by positivity)
        _ = (n : ℝ) * β / 2 := by field_simp [hn_pos.ne']
    have hexp_le : Real.exp (-β * hamiltonian σ -
        (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2) ≤
        Real.exp ((n : ℝ) * β) * Real.exp (-((n : ℝ) / 4) * ‖y‖ ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hCg_nn : 0 ≤ Cg := by
      have h0 := hg_bound 0
      have h0' : 0 ≤ |g 0| := abs_nonneg _
      nlinarith
    calc |K| * (|g ‖y‖| * Real.exp (-β * hamiltonian σ -
          (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2))
        ≤ |K| * ((Cg * (1 + ‖y‖ ^ 2)) *
            (Real.exp ((n : ℝ) * β) * Real.exp (-((n : ℝ) / 4) * ‖y‖ ^ 2))) := by
          gcongr
          exact hg_bound ‖y‖
      _ = C_dom * ((1 + ‖y‖ ^ 2) * Real.exp (-((n : ℝ) / 4) * ‖y‖ ^ 2)) := by
          dsimp only [C_dom]
          rw [abs_of_nonneg hCg_nn]
          ring
  have hF_int : Integrable (Function.uncurry F) ((uniformSpinMeasure N n).prod volume) := by
    have : IsProbabilityMeasure (uniformSpinMeasure N n) := by
      rw [uniformSpinMeasure_def]; infer_instance
    refine ((integrable_const (1 : ℝ)).mul_prod
      ((integrable_one_add_norm_sq_mul_exp_neg_sq N (a := (n : ℝ) / 4) (by positivity)).const_mul
        C_dom)).mono'
      hF_cont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    simpa [Function.uncurry] using hF_dom p.1 p.2
  rw [integral_integral_swap hF_int]
  have hy_eval : ∀ y : VecN N,
      (∫ σ : SpinConfig N n, F σ y ∂uniformSpinMeasure N n) =
        K * (g ‖y‖ * Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))) := by
    intro y
    dsimp only [F]
    have hexp_split : ∀ σ : SpinConfig N n,
        Real.exp (-β * hamiltonian σ -
          (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2) =
        Real.exp (-((n : ℝ) / 2) * ‖y‖ ^ 2) *
          Real.exp ⟪Real.sqrt β • y, totalSpin σ⟫_ℝ := by
      intro σ
      rw [← Real.exp_add]
      congr 1
      rw [neg_mul_hamiltonian_eq hn β σ, mul_pow, Real.sq_sqrt hn_pos.le, norm_sub_sq_real,
        norm_smul, Real.norm_of_nonneg (by positivity), inner_smul_right, inner_smul_left,
        RCLike.conj_to_real]
      have hsqβ_mul : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
      field_simp [hn_pos.ne']
      nlinarith [hsqβ_mul, real_inner_self_eq_norm_sq (totalSpin σ)]
    have hcongr3 : (fun σ : SpinConfig N n ↦
        K * (g ‖y‖ * Real.exp (-β * hamiltonian σ -
          (Real.sqrt (n : ℝ) * ‖y - (Real.sqrt β / (n : ℝ)) • totalSpin σ‖) ^ 2 / 2))) =
        fun σ : SpinConfig N n ↦
          (K * (g ‖y‖ * Real.exp (-((n : ℝ) / 2) * ‖y‖ ^ 2))) *
            Real.exp ⟪Real.sqrt β • y, totalSpin σ⟫_ℝ := by
      funext σ
      rw [hexp_split σ]
      ring
    rw [hcongr3, integral_const_mul, integral_exp_inner_uniformSpinMeasure (Real.sqrt β • y) n,
      vmfPartition_eq_radialVmfPartition hN, norm_smul, Real.norm_of_nonneg hsqβ.le]
    have hpow_exp : (radialVmfPartition N (Real.sqrt β * ‖y‖)) ^ n =
        Real.exp ((n : ℝ) * Real.log (radialVmfPartition N (Real.sqrt β * ‖y‖))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (radialVmfPartition_pos N _), mul_comm]
    rw [hpow_exp, ← mul_assoc, ← mul_assoc, mul_assoc (K * g ‖y‖), ← Real.exp_add]
    congr 2
    dsimp only [freeEnergyPotential]
    ring
  simp_rw [hy_eval]
  rw [integral_const_mul]

end HubbardStratonovich

end Papers.arxiv_1903_02216
