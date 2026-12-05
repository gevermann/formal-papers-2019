module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayvant Patade, Sachin Bhalekar, "A new
   class of special functions arising from the solution of differential equations involving
   multiple proportional delays", arXiv:1902.03405, https://arxiv.org/abs/1902.03405. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Papers.arxiv_1902_03405.TimeDepDelayDef

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1902_03405.TimeDepDelayODE
import TauCeti.Analysis.ODE.Gronwall

/-!
# Spectral Gap, Fundamental Kernel, and Duhamel Representation for Linear Delay Equations

Spectral-gap abscissa estimates, Bromwich fundamental-solution kernels, and Lerch–Duhamel
variation-of-constants representations for autonomous linear multiple-delay differential equations
$$y'(t) = \sum_{i=0}^{n} a_i\, y(t - \tau_i^*),$$
supporting the frozen-delay exponential stability and asymptotic stability results in Section 4 of
J. Patade and S. Bhalekar, *"A new class of special functions arising from the solution of
differential equations involving multiple proportional delays"* (`arXiv:1902.03405`, dated
2019-02-09, under standard Lean axioms).

## Main declarations

* **Characteristic quasipolynomial and spectral gap**:
  `Papers.arxiv_1902_03405.delayCharPoly`, `Papers.arxiv_1902_03405.delayCharPolyReal`,
  `Papers.arxiv_1902_03405.exists_abscissa_neg_of_roots_re_neg`.
* **Entire divided exponential kernel and Bromwich transforms**:
  `Papers.arxiv_1902_03405.delayExpKernel`,
  `Papers.arxiv_1902_03405.bromwichKernelTransform`,
  `Papers.arxiv_1902_03405.bromwichHomogTransform`,
  `Papers.arxiv_1902_03405.hasHalfPlaneDecay_bromwichKernelTransform`,
  `Papers.arxiv_1902_03405.hasHalfPlaneDecay_bromwichHomogTransform`.
* **Fundamental kernel and homogeneous linear flow**:
  `Papers.arxiv_1902_03405.linearFrozenKernel`,
  `Papers.arxiv_1902_03405.linearFrozenKernelExt`,
  `Papers.arxiv_1902_03405.linearFrozenHomogSol`,
  `Papers.arxiv_1902_03405.exists_exp_decay_linearFrozenKernel`,
  `Papers.arxiv_1902_03405.exists_exp_decay_linearFrozenHomogSol`.
* **Duhamel representation and linear exponential stability**:
  `Papers.arxiv_1902_03405.duhamel_rep_of_inhomog_linear`,
  `Papers.arxiv_1902_03405.linear_frozen_exp_decay`,
  `Papers.arxiv_1902_03405.isAsympStable_linear_frozen`,
  `Papers.arxiv_1902_03405.linear_frozen_witness_n2`.

## Source correspondence

* `main.tex` (, `arXiv:1902.03405`):
  Spectral-gap, Bromwich fundamental-kernel, and Duhamel stability engine underlying the
  frozen-delay characteristic-root hypothesis in Section 4.

## Formalization Notes

None in this linear delay kernel module (Section 4 finite-time stability counterexamples and
repairs live in `Papers.arxiv-1902.03405.Stability`).
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_1902_03405

/-! ### 1. Characteristic Quasipolynomial and Spectral Gap -/

/-- Characteristic quasipolynomial
$\Delta(z) = z - \sum_{i=0}^{n} a_i e^{-z \tau_i^*}$ of the linear constant-delay equation
$y'(t) = \sum_{i=0}^{n} a_i y(t - \tau_i^*)$. -/
noncomputable def delayCharPoly {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) : ℂ :=
  z - ∑ i : Fin (n + 1), (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ))

/-- Definitional unfolding of `delayCharPoly`. -/
lemma delayCharPoly_def {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) :
    delayCharPoly a τStar z =
      z - ∑ i : Fin (n + 1), (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ)) :=
  rfl

/-- Schwarz conjugate symmetry of `delayCharPoly`. -/
lemma delayCharPoly_conj {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) :
    delayCharPoly a τStar (star z) = star (delayCharPoly a τStar z) := by
  change delayCharPoly a τStar (starRingEnd ℂ z) = starRingEnd ℂ (delayCharPoly a τStar z)
  simp only [delayCharPoly_def, map_sub, map_sum, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg]

/-- `delayCharPoly a τStar` is entire on `ℂ`. -/
lemma differentiable_delayCharPoly {n : ℕ} (a τStar : Fin (n + 1) → ℝ) :
    Differentiable ℂ (delayCharPoly a τStar) := by
  have hfn : delayCharPoly a τStar = fun z : ℂ ↦
      z - ∑ i : Fin (n + 1), (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ)) :=
    funext (delayCharPoly_def a τStar)
  rw [hfn]
  refine differentiable_id.sub (Differentiable.fun_sum fun i _ ↦ ?_)
  exact ((differentiable_id.neg.mul_const (τStar i : ℂ)).cexp).const_mul (a i : ℂ)

/-- `delayCharPoly a τStar` is continuous on `ℂ`. -/
lemma continuous_delayCharPoly {n : ℕ} (a τStar : Fin (n + 1) → ℝ) :
    Continuous (delayCharPoly a τStar) :=
  (differentiable_delayCharPoly a τStar).continuous

/-- Real specialization of the characteristic quasipolynomial:
$s - \sum_{i=0}^{n} a_i e^{-s \tau_i^*}$. -/
noncomputable def delayCharPolyReal {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (s : ℝ) : ℝ :=
  s - ∑ i : Fin (n + 1), a i * Real.exp (-s * τStar i)

/-- Definitional unfolding of `delayCharPolyReal`. -/
lemma delayCharPolyReal_def {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (s : ℝ) :
    delayCharPolyReal a τStar s = s - ∑ i : Fin (n + 1), a i * Real.exp (-s * τStar i) :=
  rfl

/-- Complex embedding of `delayCharPolyReal`. -/
lemma ofReal_delayCharPolyReal {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (s : ℝ) :
    ((delayCharPolyReal a τStar s : ℝ) : ℂ) = delayCharPoly a τStar (s : ℂ) := by
  simp only [delayCharPolyReal_def, delayCharPoly_def]
  push_cast
  rfl

/-- **Spectral-gap theorem for retarded characteristic quasipolynomials**: if all delays
`τStar i ≥ 0` and every complex root of `delayCharPoly a τStar` has strictly negative real part,
then there exist `σStar < 0` and `c > 0` such that on `{z : ℂ | σStar ≤ z.re}`,
`delayCharPoly a τStar z ≠ 0` and `c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖`. -/
theorem exists_abscissa_neg_of_roots_re_neg {n : ℕ} (a τStar : Fin (n + 1) → ℝ)
    (hτ : ∀ i, 0 ≤ τStar i) (hroots : ∀ z : ℂ, delayCharPoly a τStar z = 0 → z.re < 0) :
    ∃ σStar < 0, ∃ c > 0, ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖ := by
  let M : ℝ := (∑ i : Fin (n + 1), |a i| * Real.exp (τStar i)) + 1
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ ∑ i : Fin (n + 1), |a i| * Real.exp (τStar i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    linarith
  have hlarge : ∀ z : ℂ, -1 ≤ z.re → 2 * M < ‖z‖ →
      (1 / 4 : ℝ) * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖ := by
    intro z hre hnorm
    have hsum_le : ‖∑ i : Fin (n + 1), (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ))‖ ≤ M := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ ?_).trans (by dsimp [M]; linarith))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-z * (τStar i : ℂ)).re = -z.re * τStar i by simp [Complex.mul_re]]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hτ i])) (abs_nonneg _)
    have htri := norm_sub_norm_le z (∑ i, (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ)))
    rw [← delayCharPoly_def] at htri
    linarith
  let K : Set ℂ := {z : ℂ | -1 ≤ z.re ∧ ‖z‖ ≤ 2 * M}
  have hK_compact : IsCompact K := by
    rw [show K = {z : ℂ | -1 ≤ z.re} ∩ Metric.closedBall (0 : ℂ) (2 * M) by ext z; simp [K]]
    exact (isCompact_closedBall (0 : ℂ) (2 * M)).inter_left
      (isClosed_le continuous_const Complex.continuous_re)
  let Z : Set ℂ := K ∩ {z : ℂ | delayCharPoly a τStar z = 0}
  have hZ_compact : IsCompact Z :=
    hK_compact.inter_right (isClosed_eq (continuous_delayCharPoly a τStar) continuous_const)
  have hσ_exists : ∃ σStar : ℝ, -1 ≤ σStar ∧ σStar < 0 ∧
      ∀ z ∈ K, σStar ≤ z.re → delayCharPoly a τStar z ≠ 0 := by
    by_cases hZ : Z.Nonempty
    · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
        hZ_compact.exists_isMaxOn hZ Complex.continuous_re.continuousOn
      have hz₀_re_neg : z₀.re < 0 := hroots z₀ hz₀_mem.2
      refine ⟨z₀.re / 2, by linarith [hz₀_mem.1.1], by linarith, fun z hzK hz_ge hz0 ↦ ?_⟩
      have hz_le : z.re ≤ z₀.re := hz₀_max ⟨hzK, hz0⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hZ
      refine ⟨-1, le_rfl, by norm_num, fun z hzK _ hz0 ↦ ?_⟩
      have hzZ : z ∈ Z := ⟨hzK, hz0⟩; rw [hZ] at hzZ; exact hzZ
  obtain ⟨σStar, hσ_ge, hσ_lt, hσ_ne⟩ := hσ_exists
  let K' : Set ℂ := {z : ℂ | σStar ≤ z.re ∧ ‖z‖ ≤ 2 * M}
  have hK'_compact : IsCompact K' := by
    rw [show K' = {z : ℂ | σStar ≤ z.re} ∩ Metric.closedBall (0 : ℂ) (2 * M) by ext z; simp [K']]
    exact (isCompact_closedBall (0 : ℂ) (2 * M)).inter_left
      (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨z₁, hz₁_mem, hz₁_min⟩ := hK'_compact.exists_isMinOn
    ⟨0, show (0 : ℂ) ∈ K' from
      ⟨by simpa only [Complex.zero_re] using hσ_lt.le,
       by simpa only [norm_zero] using show (0 : ℝ) ≤ 2 * M by linarith⟩⟩
    (continuous_delayCharPoly a τStar).norm.continuousOn
  have hm_pos : 0 < ‖delayCharPoly a τStar z₁‖ :=
    norm_pos_iff.mpr (hσ_ne z₁ ⟨hσ_ge.trans hz₁_mem.1, hz₁_mem.2⟩ hz₁_mem.1)
  let c : ℝ := min (1 / 4 : ℝ) (‖delayCharPoly a τStar z₁‖ / (1 + 2 * M))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hm_pos (by positivity))
  refine ⟨σStar, hσ_lt, c, hc_pos, fun z hz ↦ ?_⟩
  have hbound : c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖ := by
    by_cases hnorm : ‖z‖ ≤ 2 * M
    · calc c * (1 + ‖z‖) ≤ (‖delayCharPoly a τStar z₁‖ / (1 + 2 * M)) * (1 + 2 * M) :=
            mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
        _ = ‖delayCharPoly a τStar z₁‖ := div_mul_cancel₀ _ (by positivity)
        _ ≤ ‖delayCharPoly a τStar z‖ := hz₁_min ⟨hz, hnorm⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (hlarge z (hσ_ge.trans hz) (not_le.mp hnorm))
  exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc_pos (by positivity)) hbound), hbound⟩

/-! ### 2. Entire Divided Exponential Kernel and `HasHalfPlaneDecay` -/

/-- Entire divided exponential kernel
$\Phi_\tau(z) = \sum_{k=0}^\infty \frac{(-1)^k \tau^{k+1}}{(k+1)!} z^k =
\int_0^\tau e^{-z u}\,du$, satisfying $z \Phi_\tau(z) = 1 - e^{-z \tau}$. -/
noncomputable def delayExpKernel (τ : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * (τ : ℂ) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) * z ^ k

/-- Definitional unfolding of `delayExpKernel`. -/
lemma delayExpKernel_def (τ : ℝ) (z : ℂ) :
    delayExpKernel τ z =
      ∑' k : ℕ, (-1 : ℂ) ^ k * (τ : ℂ) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) * z ^ k :=
  rfl

/-- Summability of the power series defining `delayExpKernel`. -/
lemma summable_delayExpKernel (τ : ℝ) (z : ℂ) :
    Summable fun k : ℕ ↦
      (-1 : ℂ) ^ k * (τ : ℂ) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) * z ^ k := by
  refine ((Real.summable_pow_div_factorial (|τ| * ‖z‖)).mul_left |τ|).of_norm_bounded fun k ↦ ?_
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
  have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine (by gcongr : |τ| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) * ‖z‖ ^ k ≤
    |τ| ^ (k + 1) / (Nat.factorial k : ℝ) * ‖z‖ ^ k).trans_eq ?_
  rw [pow_succ', mul_pow]; ring

/-- Algebraic identity $z \Phi_\tau(z) = 1 - e^{-z \tau}$ for all $z \in \mathbb{C}$. -/
lemma mul_delayExpKernel (τ : ℝ) (z : ℂ) :
    z * delayExpKernel τ z = 1 - Complex.exp (-z * (τ : ℂ)) := by
  rw [delayExpKernel_def, ← (summable_delayExpKernel τ z).tsum_mul_left]
  have hexp : Complex.exp (-z * (τ : ℂ)) =
      1 + ∑' k : ℕ, (-z * (τ : ℂ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only; rw [(NormedSpace.expSeries_div_summable (-z * (τ : ℂ))).tsum_eq_zero_add]; simp
  rw [hexp, show 1 - (1 + ∑' k : ℕ, (-z * (τ : ℂ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) =
    -∑' k : ℕ, (-z * (τ : ℂ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) by ring, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [mul_pow, show (-z : ℂ) = (-1 : ℂ) * z by ring, mul_pow, pow_succ, pow_succ]; ring

/-- Value of `delayExpKernel` at $z = 0$. -/
@[simp]
lemma delayExpKernel_zero (τ : ℝ) : delayExpKernel τ 0 = (τ : ℂ) := by
  rw [delayExpKernel_def, (summable_delayExpKernel τ 0).tsum_eq_zero_add]
  simp [zero_pow (Nat.succ_ne_zero _)]

/-- Integral representation $\Phi_\tau(z) = \int_0^\tau e^{-z u}\,du$ for all
$\tau \in \mathbb{R}$ and $z \in \mathbb{C}$. -/
lemma delayExpKernel_eq_integral (τ : ℝ) (z : ℂ) :
    delayExpKernel τ z = ∫ u in (0 : ℝ)..τ, Complex.exp (-z * (u : ℂ)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hd : ∀ u ∈ uIcc (0 : ℝ) τ,
        HasDerivAt (fun r : ℝ ↦ -Complex.exp (-z * (r : ℂ)) / z)
          (Complex.exp (-z * (u : ℂ))) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -z * (r : ℂ)) (-z) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z)
      convert (hlin.cexp.neg).div_const z using 1; field_simp [hz]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.intervalIntegrable (by fun_prop) 0 τ)),
      show -Complex.exp (-z * (τ : ℂ)) / z - -Complex.exp (-z * ((0 : ℝ) : ℂ)) / z =
        (1 - Complex.exp (-z * (τ : ℂ))) / z by simp [sub_div]; ring,
      ← mul_delayExpKernel τ z, mul_div_cancel_left₀ _ hz]

/-- `delayExpKernel τ` is entire on `ℂ`. -/
lemma differentiable_delayExpKernel (τ : ℝ) : Differentiable ℂ (delayExpKernel τ) := by
  intro z₀
  rw [show delayExpKernel τ = fun z : ℂ ↦ ∫ u in (0 : ℝ)..τ, Complex.exp (-z * (u : ℂ)) from
    funext (delayExpKernel_eq_integral τ)]
  let F : ℂ → ℝ → ℂ := fun z u ↦ Complex.exp (-z * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z u ↦ -(u : ℂ) * Complex.exp (-z * (u : ℂ))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (a := 0) (b := τ) (F := F) (F' := F') (x₀ := z₀) (s := Metric.ball z₀ 1)
    (bound := fun _ ↦ |τ| * Real.exp ((‖z₀‖ + 1) * |τ|)) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (by fun_prop : Continuous (F z)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F z₀)).intervalIntegrable 0 τ)
    (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
    (Eventually.of_forall fun u hu z hz ↦ ?_) intervalIntegrable_const
    (Eventually.of_forall fun u _ z _ ↦ ?_)).2.differentiableAt
  · have hu_le : |u| ≤ |τ| := by
      have hm := uIoc_subset_uIcc hu; rw [uIcc_eq_union] at hm
      rcases hm with h | h
      · exact abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg τ)).trans h.1, h.2.trans (le_abs_self τ)⟩
      · exact abs_le.mpr ⟨(neg_abs_le τ).trans h.1, h.2.trans (abs_nonneg τ)⟩
    have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have htri := norm_le_norm_add_norm_sub z₀ z; rw [norm_sub_rev] at htri
      linarith [show dist z z₀ < 1 from Metric.mem_ball.mp hz, dist_eq_norm z z₀]
    have hre_le : (-z * (u : ℂ)).re ≤ (‖z₀‖ + 1) * |τ| := by
      rw [show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
      calc -z.re * u ≤ |-z.re * u| := le_abs_self _
        _ = |z.re| * |u| := by rw [abs_mul, abs_neg]
        _ ≤ ‖z‖ * |τ| := mul_le_mul (Complex.abs_re_le_norm z) hu_le (abs_nonneg _) (norm_nonneg _)
        _ ≤ (‖z₀‖ + 1) * |τ| := mul_le_mul_of_nonneg_right hz_le (abs_nonneg _)
    calc ‖F' z u‖ = |u| * Real.exp (-z * (u : ℂ)).re := by
          simp [F', Complex.norm_real, Complex.norm_exp]
      _ ≤ |τ| * Real.exp ((‖z₀‖ + 1) * |τ|) :=
          mul_le_mul hu_le (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (abs_nonneg _)
  · exact ((by simpa using (hasDerivAt_id z).neg.mul_const (u : ℂ) :
      HasDerivAt (fun w : ℂ ↦ -w * (u : ℂ)) (-(u : ℂ)) z).cexp).congr_deriv (by simp [F']; ring)

/-- Schwarz conjugate symmetry of `delayExpKernel`. -/
lemma delayExpKernel_conj (τ : ℝ) (z : ℂ) :
    delayExpKernel τ (star z) = star (delayExpKernel τ z) := by
  change delayExpKernel τ (starRingEnd ℂ z) = starRingEnd ℂ (delayExpKernel τ z)
  simp only [delayExpKernel_def, Complex.conj_tsum, map_mul, map_div₀, map_pow, map_neg,
    map_one, Complex.conj_ofReal, map_natCast]

/-- Real integral evaluation of `delayExpKernel` on `ℝ`. -/
lemma delayExpKernel_ofReal (τ s : ℝ) :
    delayExpKernel τ (s : ℂ) = ((∫ u in (0 : ℝ)..τ, Real.exp (-s * u) : ℝ) : ℂ) := by
  rw [delayExpKernel_eq_integral,
    show (fun u : ℝ ↦ Complex.exp (-(s : ℂ) * (u : ℂ))) = fun u : ℝ ↦ ((Real.exp (-s * u) : ℝ) : ℂ)
      from funext fun u ↦ by push_cast; rfl]
  simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-s * u)).intervalIntegrable (μ := volume) 0 τ))

/-- Uniform boundedness of `delayExpKernel τ` on closed right half-planes for `τ ≥ 0`. -/
lemma exists_bound_delayExpKernel_halfPlane {τ : ℝ} (hτ : 0 ≤ τ) (σ₁ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, σ₁ ≤ z.re → ‖delayExpKernel τ z‖ ≤ B := by
  refine ⟨τ * Real.exp (|σ₁| * τ), mul_nonneg hτ (Real.exp_pos _).le, fun z hz ↦ ?_⟩
  rw [delayExpKernel_eq_integral]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (|σ₁| * τ))
    fun u hu ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hτ]; ring)
  rw [uIoc_of_le hτ] at hu
  rw [Complex.norm_exp, show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_neg hz) hu.1.le).trans
    ((mul_le_mul_of_nonneg_right (neg_le_abs σ₁) hu.1.le).trans
      (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))))

/-- Frequency-domain Bromwich transform of the damped fundamental kernel:
$1 / \Delta(z) - 1 / (z + 1)$. -/
noncomputable def bromwichKernelTransform {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) : ℂ :=
  1 / delayCharPoly a τStar z - 1 / (z + 1)

/-- Definitional unfolding of `bromwichKernelTransform`. -/
lemma bromwichKernelTransform_def {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) :
    bromwichKernelTransform a τStar z = 1 / delayCharPoly a τStar z - 1 / (z + 1) :=
  rfl

/-- Schwarz conjugate symmetry of `bromwichKernelTransform`. -/
lemma bromwichKernelTransform_conj {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) :
    bromwichKernelTransform a τStar (star z) = star (bromwichKernelTransform a τStar z) := by
  change bromwichKernelTransform a τStar (starRingEnd ℂ z) =
    starRingEnd ℂ (bromwichKernelTransform a τStar z)
  simp only [bromwichKernelTransform_def, map_sub, map_div₀, map_one, map_add]
  rw [show starRingEnd ℂ (delayCharPoly a τStar z) = delayCharPoly a τStar (starRingEnd ℂ z) from
    (delayCharPoly_conj a τStar z).symm]

/-- Common-denominator form of `bromwichKernelTransform`. -/
lemma bromwichKernelTransform_eq {n : ℕ} (a τStar : Fin (n + 1) → ℝ) {z : ℂ}
    (hΔ : delayCharPoly a τStar z ≠ 0) (hz1 : z + 1 ≠ 0) :
    bromwichKernelTransform a τStar z =
      (1 + ∑ i : Fin (n + 1), (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ))) /
        ((z + 1) * delayCharPoly a τStar z) := by
  rw [bromwichKernelTransform_def, div_sub_div _ _ hΔ hz1,
    mul_comm (delayCharPoly a τStar z) (z + 1)]
  congr 1; rw [delayCharPoly_def]; ring

/-- Frequency-domain Bromwich transform of the damped homogeneous linear solution:
$(1 + \sum_i a_i \Phi_{\tau_i^*}(z)) / \Delta(z) - 1 / (z + 1)$. -/
noncomputable def bromwichHomogTransform {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) : ℂ :=
  (1 + ∑ i : Fin (n + 1), (a i : ℂ) * delayExpKernel (τStar i) z) / delayCharPoly a τStar z -
    1 / (z + 1)

/-- Definitional unfolding of `bromwichHomogTransform`. -/
lemma bromwichHomogTransform_def {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) :
    bromwichHomogTransform a τStar z =
      (1 + ∑ i : Fin (n + 1), (a i : ℂ) * delayExpKernel (τStar i) z) /
        delayCharPoly a τStar z - 1 / (z + 1) :=
  rfl

/-- Schwarz conjugate symmetry of `bromwichHomogTransform`. -/
lemma bromwichHomogTransform_conj {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (z : ℂ) :
    bromwichHomogTransform a τStar (star z) = star (bromwichHomogTransform a τStar z) := by
  change bromwichHomogTransform a τStar (starRingEnd ℂ z) =
    starRingEnd ℂ (bromwichHomogTransform a τStar z)
  simp only [bromwichHomogTransform_def, map_sub, map_div₀, map_add, map_one, map_sum, map_mul,
    Complex.conj_ofReal]
  rw [show starRingEnd ℂ (delayCharPoly a τStar z) = delayCharPoly a τStar (starRingEnd ℂ z) from
    (delayCharPoly_conj a τStar z).symm]
  simp_rw [show ∀ i : Fin (n + 1), starRingEnd ℂ (delayExpKernel (τStar i) z) =
    delayExpKernel (τStar i) (starRingEnd ℂ z) from fun i ↦ (delayExpKernel_conj (τStar i) z).symm]

/-- Common-denominator form of `bromwichHomogTransform`. -/
lemma bromwichHomogTransform_eq {n : ℕ} (a τStar : Fin (n + 1) → ℝ) {z : ℂ}
    (hΔ : delayCharPoly a τStar z ≠ 0) (hz1 : z + 1 ≠ 0) :
    bromwichHomogTransform a τStar z =
      (1 + ∑ i : Fin (n + 1), (a i : ℂ) * (1 + delayExpKernel (τStar i) z)) /
        ((z + 1) * delayCharPoly a τStar z) := by
  rw [bromwichHomogTransform_def, div_sub_div _ _ hΔ hz1,
    mul_comm (delayCharPoly a τStar z) (z + 1), mul_one]
  congr 1
  rw [delayCharPoly_def, add_mul, one_mul, Finset.sum_mul]
  have hsum1 : ∑ i : Fin (n + 1), (a i : ℂ) * delayExpKernel (τStar i) z * (z + 1) =
      ∑ i : Fin (n + 1),
        (a i : ℂ) * (delayExpKernel (τStar i) z + z * delayExpKernel (τStar i) z) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum1, show z + 1 + ∑ i, (a i : ℂ) * (delayExpKernel (τStar i) z +
      z * delayExpKernel (τStar i) z) -
      (z - ∑ i, (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ))) =
    1 + ∑ i, (a i : ℂ) * (delayExpKernel (τStar i) z +
      (z * delayExpKernel (τStar i) z + Complex.exp (-z * (τStar i : ℂ)))) by
    simp only [mul_add, Finset.sum_add_distrib]; ring]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_delayExpKernel, sub_add_cancel, add_comm]

private lemma norm_add_one_ge_of_re {z : ℂ} (hz : -1 / 2 ≤ z.re) :
    (1 / 6 : ℝ) * (1 + ‖z‖) ≤ ‖z + 1‖ ∧ z + 1 ≠ 0 := by
  have hz_re : 1 / 2 ≤ (z + 1).re := by simp; linarith
  have hbound : (1 / 6 : ℝ) * (1 + ‖z‖) ≤ ‖z + 1‖ := by
    by_cases hnorm : ‖z‖ ≤ 2
    · exact (by linarith : (1 / 6 : ℝ) * (1 + ‖z‖) ≤ 1 / 2).trans
        (hz_re.trans (Complex.re_le_norm (z + 1)))
    · have htri : ‖z‖ - 1 ≤ ‖z + 1‖ := by
        simpa only [norm_neg, sub_neg_eq_add, norm_one] using norm_sub_norm_le z (-1)
      linarith [not_le.mp hnorm]
  exact ⟨hbound, norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hbound)⟩

private lemma norm_add_one_mul_delayCharPoly_ge {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c : ℝ} (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    {z : ℂ} (hz : max σStar (-1 / 2) ≤ z.re) :
    delayCharPoly a τStar z ≠ 0 ∧ z + 1 ≠ 0 ∧
      (c / 6) * (1 + ‖z‖) ^ 2 ≤ ‖(z + 1) * delayCharPoly a τStar z‖ := by
  obtain ⟨hΔ, hc_le⟩ := hgap z ((le_max_left σStar (-1 / 2)).trans hz)
  obtain ⟨h1_le, hz1⟩ := norm_add_one_ge_of_re ((le_max_right σStar (-1 / 2)).trans hz)
  refine ⟨hΔ, hz1, ?_⟩
  rw [norm_mul]
  calc (c / 6) * (1 + ‖z‖) ^ 2 = ((1 / 6 : ℝ) * (1 + ‖z‖)) * (c * (1 + ‖z‖)) := by ring
    _ ≤ ‖z + 1‖ * ‖delayCharPoly a τStar z‖ :=
        mul_le_mul h1_le hc_le (by positivity) (norm_nonneg _)

/-- `bromwichKernelTransform a τStar` satisfies `HasHalfPlaneDecay (max σStar (-1 / 2)) 0`. -/
theorem hasHalfPlaneDecay_bromwichKernelTransform {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖) :
    HasHalfPlaneDecay (max σStar (-1 / 2)) 0 (bromwichKernelTransform a τStar) := by
  refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
  · rw [show bromwichKernelTransform a τStar = fun z : ℂ ↦ 1 / delayCharPoly a τStar z - 1 / (z + 1)
      from funext (bromwichKernelTransform_def a τStar)]
    exact ((differentiableOn_const 1).div (differentiable_delayCharPoly a τStar).differentiableOn
      fun z hz ↦ (hgap z ((le_max_left _ _).trans (Set.mem_ofPred.mp hz).le)).1).sub
      ((differentiableOn_const 1).div (differentiable_id.add_const 1).differentiableOn
        fun z hz ↦ (norm_add_one_ge_of_re ((le_max_right _ _).trans (Set.mem_ofPred.mp hz).le)).2)
  · let B : ℝ := 1 + ∑ i : Fin (n + 1), |a i| * Real.exp (-σ₁ * τStar i)
    have hB_nn : 0 ≤ B := add_nonneg zero_le_one
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    refine ⟨6 * B / c, by positivity, fun z hz ↦ ?_⟩
    obtain ⟨hΔ, hz1, hden⟩ := norm_add_one_mul_delayCharPoly_ge hc hgap (hσ₁.le.trans hz)
    rw [bromwichKernelTransform_eq a τStar hΔ hz1, norm_div]
    have hnum : ‖1 + ∑ i : Fin (n + 1), (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ))‖ ≤ B := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_one]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-z * (τStar i : ℂ)).re = -z.re * τStar i by simp [Complex.mul_re]]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hτ i])) (abs_nonneg _)
    calc ‖1 + ∑ i, (a i : ℂ) * Complex.exp (-z * (τStar i : ℂ))‖ /
          ‖(z + 1) * delayCharPoly a τStar z‖
        ≤ B / ((c / 6) * (1 + ‖z‖) ^ 2) := div_le_div₀ hB_nn hnum (by positivity) hden
      _ = (6 * B / c) / (1 + ‖z‖) ^ (0 + 2) := by
          have hc0 : c ≠ 0 := hc.ne'
          have h1z : 1 + ‖z‖ ≠ 0 := by positivity
          field_simp

/-- `bromwichHomogTransform a τStar` satisfies `HasHalfPlaneDecay (max σStar (-1 / 2)) 0`. -/
theorem hasHalfPlaneDecay_bromwichHomogTransform {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖) :
    HasHalfPlaneDecay (max σStar (-1 / 2)) 0 (bromwichHomogTransform a τStar) := by
  refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
  · rw [show bromwichHomogTransform a τStar = fun z : ℂ ↦
        (1 + ∑ i : Fin (n + 1), (a i : ℂ) * delayExpKernel (τStar i) z) /
          delayCharPoly a τStar z - 1 / (z + 1) from funext (bromwichHomogTransform_def a τStar)]
    refine (((differentiable_const (1 : ℂ)).add (Differentiable.fun_sum fun i _ ↦
      (differentiable_delayExpKernel (τStar i)).const_mul (a i : ℂ))).differentiableOn.div
      (differentiable_delayCharPoly a τStar).differentiableOn
      fun z hz ↦ (hgap z ((le_max_left _ _).trans (Set.mem_ofPred.mp hz).le)).1).sub
      ((differentiableOn_const 1).div (differentiable_id.add_const 1).differentiableOn
        fun z hz ↦ (norm_add_one_ge_of_re ((le_max_right _ _).trans (Set.mem_ofPred.mp hz).le)).2)
  · choose B_exp hB_exp_nn hB_exp_bd using fun i ↦ exists_bound_delayExpKernel_halfPlane (hτ i) σ₁
    let B : ℝ := 1 + ∑ i : Fin (n + 1), |a i| * (1 + B_exp i)
    have hB_nn : 0 ≤ B := add_nonneg zero_le_one
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by linarith [hB_exp_nn i]))
    refine ⟨6 * B / c, by positivity, fun z hz ↦ ?_⟩
    obtain ⟨hΔ, hz1, hden⟩ := norm_add_one_mul_delayCharPoly_ge hc hgap (hσ₁.le.trans hz)
    rw [bromwichHomogTransform_eq a τStar hΔ hz1, norm_div]
    have hnum : ‖1 + ∑ i : Fin (n + 1), (a i : ℂ) * (1 + delayExpKernel (τStar i) z)‖ ≤ B := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_one]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (by simpa only [norm_one] using add_le_add le_rfl (hB_exp_bd i z hz))) (abs_nonneg _)
    calc ‖1 + ∑ i, (a i : ℂ) * (1 + delayExpKernel (τStar i) z)‖ /
          ‖(z + 1) * delayCharPoly a τStar z‖
        ≤ B / ((c / 6) * (1 + ‖z‖) ^ 2) := div_le_div₀ hB_nn hnum (by positivity) hden
      _ = (6 * B / c) / (1 + ‖z‖) ^ (0 + 2) := by
          field_simp [hc.ne', (by positivity : 1 + ‖z‖ ≠ 0)]

/-! ### 3. Fundamental Kernel and Homogeneous Linear Flow -/

/-- Causal fundamental solution kernel $K(t)$ for $y'(t) = \sum_i a_i y(t - \tau_i^*)$
obtained by Bromwich inversion of $1 / \Delta(z) = 1 / (z + 1) + (1 / \Delta(z) - 1 / (z + 1))$,
vanishing for $t < 0$. -/
noncomputable def linearFrozenKernel {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ t : ℝ) : ℝ :=
  if t < 0 then 0 else Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichKernelTransform a τStar) t

/-- Definitional unfolding of `linearFrozenKernel`. -/
lemma linearFrozenKernel_def {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ t : ℝ) :
    linearFrozenKernel a τStar σ t =
      if t < 0 then 0
      else Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichKernelTransform a τStar) t := rfl

/-- Continuous extension $K_{\mathrm{ext}}(t)$ of the fundamental kernel to all of $\mathbb{R}$,
agreeing with `linearFrozenKernel` on $[0, \infty)$. -/
noncomputable def linearFrozenKernelExt {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ t : ℝ) : ℝ :=
  Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichKernelTransform a τStar) t

/-- Definitional unfolding of `linearFrozenKernelExt`. -/
lemma linearFrozenKernelExt_def {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ t : ℝ) :
    linearFrozenKernelExt a τStar σ t =
      Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichKernelTransform a τStar) t := rfl

/-- Homogeneous solution $y_{\mathrm{hom}}(t)$ of $y'(t) = \sum_i a_i y(t - \tau_i^*)$ with
constant history $y(t) = y_0$ for $t \le 0$. -/
noncomputable def linearFrozenHomogSol {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ y₀ t : ℝ) : ℝ :=
  if t ≤ 0 then y₀
  else y₀ * (Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichHomogTransform a τStar) t)

/-- Definitional unfolding of `linearFrozenHomogSol`. -/
lemma linearFrozenHomogSol_def {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ y₀ t : ℝ) :
    linearFrozenHomogSol a τStar σ y₀ t =
      if t ≤ 0 then y₀
      else y₀ * (Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichHomogTransform a τStar) t) := rfl

/-- Vanishing of `linearFrozenKernel` for negative times `t < 0`. -/
lemma linearFrozenKernel_of_neg {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ : ℝ) {t : ℝ}
    (ht : t < 0) : linearFrozenKernel a τStar σ t = 0 := by simp [linearFrozenKernel_def, ht]

/-- Agreement of `linearFrozenKernel` with `linearFrozenKernelExt` for `t ≥ 0`. -/
lemma linearFrozenKernel_of_nonneg {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : linearFrozenKernel a τStar σ t = linearFrozenKernelExt a τStar σ t := by
  simp [linearFrozenKernel_def, linearFrozenKernelExt_def, not_lt.mpr ht]

/-- Constant history value of `linearFrozenHomogSol` for `t ≤ 0`. -/
lemma linearFrozenHomogSol_of_nonpos {n : ℕ} (a τStar : Fin (n + 1) → ℝ) (σ y₀ : ℝ) {t : ℝ}
    (ht : t ≤ 0) : linearFrozenHomogSol a τStar σ y₀ t = y₀ := by
  simp [linearFrozenHomogSol_def, ht]

/-- Bromwich formula for `linearFrozenHomogSol` on `[0, ∞)` under spectral-gap hypotheses. -/
lemma linearFrozenHomogSol_of_nonneg {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c σ y₀ : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hσ : max σStar (-1 / 2) < σ) {t : ℝ} (ht : 0 ≤ t) :
    linearFrozenHomogSol a τStar σ y₀ t =
      y₀ * (Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichHomogTransform a τStar) t) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [linearFrozenHomogSol_of_nonpos a τStar σ y₀ le_rfl,
      bromwichHalfPlaneReal_eq_zero_of_nonpos
        (hasHalfPlaneDecay_bromwichHomogTransform hτ hc hgap) hσ le_rfl]; simp
  · simp [linearFrozenHomogSol_def, not_le.mpr hpos]

/-- Continuity of `linearFrozenKernelExt a τStar σ` on all of `ℝ`. -/
lemma continuous_linearFrozenKernelExt {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c σ : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hσ : max σStar (-1 / 2) < σ) :
    Continuous (linearFrozenKernelExt a τStar σ) := by
  rw [show linearFrozenKernelExt a τStar σ =
    fun t : ℝ ↦ Real.exp (-t) + bromwichHalfPlaneReal σ (bromwichKernelTransform a τStar) t
    from funext (linearFrozenKernelExt_def a τStar σ)]
  exact (Real.continuous_exp.comp continuous_neg).add
    (continuous_bromwichHalfPlaneReal (hasHalfPlaneDecay_bromwichKernelTransform hτ hc hgap) hσ)

/-- Continuity of `linearFrozenKernel a τStar σ` on `[0, ∞)`. -/
lemma continuousOn_linearFrozenKernel {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c σ : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hσ : max σStar (-1 / 2) < σ) :
    ContinuousOn (linearFrozenKernel a τStar σ) (Ici 0) :=
  (continuous_linearFrozenKernelExt hτ hc hgap hσ).continuousOn.congr fun _ ht ↦
    linearFrozenKernel_of_nonneg a τStar σ ht

/-- Continuity of `linearFrozenHomogSol a τStar σ y₀` on all of `ℝ`. -/
lemma continuous_linearFrozenHomogSol {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c σ : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hσ : max σStar (-1 / 2) < σ) (y₀ : ℝ) :
    Continuous (linearFrozenHomogSol a τStar σ y₀) := by
  have hH := hasHalfPlaneDecay_bromwichHomogTransform hτ hc hgap
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 from Iic_union_Ici.symm]
  exact (continuousOn_const.congr fun t ht ↦
      linearFrozenHomogSol_of_nonpos a τStar σ y₀ ht).union_of_isClosed
    ((continuous_const.mul ((Real.continuous_exp.comp continuous_neg).add
      (continuous_bromwichHalfPlaneReal hH hσ))).continuousOn.congr
      fun _ ht ↦ linearFrozenHomogSol_of_nonneg hτ hc hgap hσ ht) isClosed_Iic isClosed_Ici

/-- Exponential decay of `linearFrozenKernel a τStar 1` at rate
$\gamma = -\max(\sigma^*, -1/2) / 2 > 0$. -/
theorem exists_exp_decay_linearFrozenKernel {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖) :
    let γ : ℝ := -(max σStar (-1 / 2)) / 2
    0 < γ ∧ ∃ C_K > 0, ∀ t ≥ 0, |linearFrozenKernel a τStar 1 t| ≤ C_K * Real.exp (-γ * t) := by
  let σ₀ : ℝ := max σStar (-1 / 2)
  have hσ₀_neg : σ₀ < 0 := max_lt hσStar (by norm_num)
  have hσ₀_ge : -1 / 2 ≤ σ₀ := le_max_right _ _
  let γ : ℝ := -σ₀ / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_le1 : γ ≤ 1 := by dsimp [γ]; linarith
  have hσ₁_gt : σ₀ < -γ := by dsimp [γ]; linarith
  have hσ_gt : σ₀ < 1 := hσ₀_neg.trans zero_lt_one
  have hK := hasHalfPlaneDecay_bromwichKernelTransform hτ hc hgap
  obtain ⟨C, hC_nn, hC_bd⟩ := hK.bound hσ₁_gt
  refine ⟨hγ_pos, 1 + C / 2, by positivity, fun t ht ↦ ?_⟩
  rw [linearFrozenKernel_of_nonneg a τStar 1 ht, linearFrozenKernelExt_def]
  have hbrom : |bromwichHalfPlaneReal 1 (bromwichKernelTransform a τStar) t| ≤
      (C / 2) * Real.exp (-γ * t) := by
    have hre : |bromwichHalfPlaneReal 1 (bromwichKernelTransform a τStar) t| ≤
        ‖bromwichHalfPlane 1 (bromwichKernelTransform a τStar) t‖ := by
      rw [bromwichHalfPlaneReal_def]; exact Complex.abs_re_le_norm _
    exact hre.trans (norm_bromwichHalfPlane_le hK hσ_gt hσ₁_gt hC_nn hC_bd t)
  calc |Real.exp (-t) + bromwichHalfPlaneReal 1 (bromwichKernelTransform a τStar) t|
      ≤ Real.exp (-t) + |bromwichHalfPlaneReal 1 (bromwichKernelTransform a τStar) t| := by
        simpa only [abs_of_pos (Real.exp_pos (-t))] using abs_add_le (Real.exp (-t))
          (bromwichHalfPlaneReal 1 (bromwichKernelTransform a τStar) t)
    _ ≤ Real.exp (-γ * t) + (C / 2) * Real.exp (-γ * t) :=
        add_le_add (Real.exp_le_exp.mpr (by nlinarith)) hbrom
    _ = (1 + C / 2) * Real.exp (-γ * t) := by ring

/-- Exponential decay of `linearFrozenHomogSol a τStar 1 y₀` at rate
$\gamma = -\max(\sigma^*, -1/2) / 2 > 0$. -/
theorem exists_exp_decay_linearFrozenHomogSol {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖) :
    let γ : ℝ := -(max σStar (-1 / 2)) / 2
    0 < γ ∧ ∃ C_lin ≥ 1, ∀ y₀ t : ℝ, 0 ≤ t →
      |linearFrozenHomogSol a τStar 1 y₀ t| ≤ C_lin * |y₀| * Real.exp (-γ * t) := by
  let σ₀ : ℝ := max σStar (-1 / 2)
  have hσ₀_neg : σ₀ < 0 := max_lt hσStar (by norm_num)
  have hσ₀_ge : -1 / 2 ≤ σ₀ := le_max_right _ _
  let γ : ℝ := -σ₀ / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_le1 : γ ≤ 1 := by dsimp [γ]; linarith
  have hσ₁_gt : σ₀ < -γ := by dsimp [γ]; linarith
  have hσ_gt : σ₀ < 1 := hσ₀_neg.trans zero_lt_one
  have hH := hasHalfPlaneDecay_bromwichHomogTransform hτ hc hgap
  obtain ⟨C, hC_nn, hC_bd⟩ := hH.bound hσ₁_gt
  refine ⟨hγ_pos, 1 + C / 2, by linarith, fun y₀ t ht ↦ ?_⟩
  rw [linearFrozenHomogSol_of_nonneg hτ hc hgap hσ_gt ht, abs_mul]
  have hbrom : |bromwichHalfPlaneReal 1 (bromwichHomogTransform a τStar) t| ≤
      (C / 2) * Real.exp (-γ * t) := by
    have hre : |bromwichHalfPlaneReal 1 (bromwichHomogTransform a τStar) t| ≤
        ‖bromwichHalfPlane 1 (bromwichHomogTransform a τStar) t‖ := by
      rw [bromwichHalfPlaneReal_def]; exact Complex.abs_re_le_norm _
    exact hre.trans (norm_bromwichHalfPlane_le hH hσ_gt hσ₁_gt hC_nn hC_bd t)
  have hbracket : |Real.exp (-t) + bromwichHalfPlaneReal 1 (bromwichHomogTransform a τStar) t| ≤
      (1 + C / 2) * Real.exp (-γ * t) := by
    calc |Real.exp (-t) + bromwichHalfPlaneReal 1 (bromwichHomogTransform a τStar) t|
        ≤ Real.exp (-t) + |bromwichHalfPlaneReal 1 (bromwichHomogTransform a τStar) t| := by
          simpa only [abs_of_pos (Real.exp_pos (-t))] using abs_add_le (Real.exp (-t))
            (bromwichHalfPlaneReal 1 (bromwichHomogTransform a τStar) t)
      _ ≤ Real.exp (-γ * t) + (C / 2) * Real.exp (-γ * t) :=
          add_le_add (Real.exp_le_exp.mpr (by nlinarith)) hbrom
      _ = (1 + C / 2) * Real.exp (-γ * t) := by ring
  exact (mul_le_mul_of_nonneg_left hbracket (abs_nonneg _)).trans_eq (by ring)

private lemma integrableOn_exp_neg_mul_exp_neg {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (-t)) (Ioi 0) := by
  have heq : (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (-t)) =
      fun t : ℝ ↦ Real.exp (-(s + 1) * t) := by ext t; rw [← Real.exp_add]; congr 1; ring
  rw [heq]; exact integrableOn_exp_mul_Ioi (by linarith) 0

private lemma integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) = r⁻¹ := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hr.ne']

private lemma integral_Ioi_exp_neg_mul_exp_neg {s : ℝ} (hs : -1 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.exp (-t) = (s + 1)⁻¹ := by
  have heq : (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (-t)) =
      fun t : ℝ ↦ Real.exp (-(s + 1) * t) := by ext t; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_Ioi_exp_neg_mul (by linarith)]

/-- Laplace integrability of `linearFrozenKernel a τStar 1` against `exp (-s * t)` for
`s > max σStar (-1 / 2)`. -/
lemma integrableOn_exp_neg_mul_linearFrozenKernel {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c s : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hs : max σStar (-1 / 2) < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * linearFrozenKernel a τStar 1 t) (Ioi 0) := by
  have hK := hasHalfPlaneDecay_bromwichKernelTransform hτ hc hgap
  have hσ_gt : max σStar (-1 / 2) < 1 := (max_lt hσStar (by norm_num)).trans zero_lt_one
  have hs1 : -1 < s := by linarith [(le_max_right σStar (-1 / 2)).trans_lt hs]
  refine ((integrableOn_exp_neg_mul_exp_neg hs1).add
    (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hK hσ_gt hs)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  rw [linearFrozenKernel_of_nonneg a τStar 1 ht.le, linearFrozenKernelExt_def]; ring

/-- Real Laplace transform of `linearFrozenKernel a τStar 1`:
$\int_0^\infty e^{-s t} K(t)\,dt = 1 / \Delta(s)$ for all $s > \max(\sigma^*, -1/2)$. -/
theorem integral_Ioi_exp_neg_mul_linearFrozenKernel_eq {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c s : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hs : max σStar (-1 / 2) < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * linearFrozenKernel a τStar 1 t) =
      (delayCharPolyReal a τStar s)⁻¹ := by
  have hK := hasHalfPlaneDecay_bromwichKernelTransform hτ hc hgap
  have hσ_gt : max σStar (-1 / 2) < 1 := (max_lt hσStar (by norm_num)).trans zero_lt_one
  have hs1 : -1 < s := by linarith [(le_max_right σStar (-1 / 2)).trans_lt hs]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ Real.exp (-s * t) * linearFrozenKernel a τStar 1 t)
      (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (-t) +
        Real.exp (-s * t) * bromwichHalfPlaneReal 1 (bromwichKernelTransform a τStar) t)
      (Ioi 0) := fun t ht ↦ by
    dsimp only; rw [linearFrozenKernel_of_nonneg a τStar 1 ht.le, linearFrozenKernelExt_def]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add (integrableOn_exp_neg_mul_exp_neg hs1)
      (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hK hσ_gt hs),
    integral_Ioi_exp_neg_mul_exp_neg hs1,
    integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hK hσ_gt hs]
  have hreal : bromwichKernelTransform a τStar (s : ℂ) =
      (((delayCharPolyReal a τStar s)⁻¹ - (s + 1)⁻¹ : ℝ) : ℂ) := by
    rw [bromwichKernelTransform_def, ← ofReal_delayCharPolyReal]; push_cast; simp only [one_div]
  rw [hreal, Complex.ofReal_re]; ring

/-- Laplace integrability of `linearFrozenHomogSol a τStar 1 y₀` against `exp (-s * t)` for
`s > max σStar (-1 / 2)`. -/
lemma integrableOn_exp_neg_mul_linearFrozenHomogSol {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c s : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hs : max σStar (-1 / 2) < s) (y₀ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * linearFrozenHomogSol a τStar 1 y₀ t) (Ioi 0) := by
  have hH := hasHalfPlaneDecay_bromwichHomogTransform hτ hc hgap
  have hσ_gt : max σStar (-1 / 2) < 1 := (max_lt hσStar (by norm_num)).trans zero_lt_one
  have hs1 : -1 < s := by linarith [(le_max_right σStar (-1 / 2)).trans_lt hs]
  refine IntegrableOn.congr_fun
    (((integrableOn_exp_neg_mul_exp_neg hs1).add
      (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hH hσ_gt hs)).const_mul y₀)
    (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  rw [linearFrozenHomogSol_of_nonneg hτ hc hgap hσ_gt ht.le]; ring

/-- Real Laplace transform of `linearFrozenHomogSol a τStar 1 y₀` for
$s > \max(\sigma^*, -1/2)$. -/
theorem integral_Ioi_exp_neg_mul_linearFrozenHomogSol_eq {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c s : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hs : max σStar (-1 / 2) < s) (y₀ : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * linearFrozenHomogSol a τStar 1 y₀ t) =
      y₀ * (1 + ∑ i : Fin (n + 1), a i * (delayExpKernel (τStar i) (s : ℂ)).re) /
        delayCharPolyReal a τStar s := by
  have hH := hasHalfPlaneDecay_bromwichHomogTransform hτ hc hgap
  have hσ_gt : max σStar (-1 / 2) < 1 := (max_lt hσStar (by norm_num)).trans zero_lt_one
  have hs1 : -1 < s := by linarith [(le_max_right σStar (-1 / 2)).trans_lt hs]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ Real.exp (-s * t) * linearFrozenHomogSol a τStar 1 y₀ t)
      (fun t : ℝ ↦ y₀ * (Real.exp (-s * t) * Real.exp (-t) +
        Real.exp (-s * t) * bromwichHalfPlaneReal 1 (bromwichHomogTransform a τStar) t))
      (Ioi 0) := fun t ht ↦ by
    dsimp only; rw [linearFrozenHomogSol_of_nonneg hτ hc hgap hσ_gt ht.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_add (integrableOn_exp_neg_mul_exp_neg hs1)
      (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hH hσ_gt hs),
    integral_Ioi_exp_neg_mul_exp_neg hs1,
    integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hH hσ_gt hs]
  have hreal_exp : ∀ i : Fin (n + 1),
      delayExpKernel (τStar i) (s : ℂ) = (((delayExpKernel (τStar i) (s : ℂ)).re : ℝ) : ℂ) :=
    fun i ↦ by rw [delayExpKernel_ofReal, Complex.ofReal_re]
  have hreal : bromwichHomogTransform a τStar (s : ℂ) =
      (((1 + ∑ i : Fin (n + 1), a i * (delayExpKernel (τStar i) (s : ℂ)).re) /
        delayCharPolyReal a τStar s - (s + 1)⁻¹ : ℝ) : ℂ) := by
    rw [bromwichHomogTransform_def, ← ofReal_delayCharPolyReal]
    conv_lhs => arg 1; arg 1; arg 2; arg 2; ext i; rw [hreal_exp i]
    push_cast; simp only [one_div]
  rw [hreal, Complex.ofReal_re]; ring

/-! ### 4. Duhamel Representation and Linear Exponential Stability -/

private lemma continuous_of_const_nonpos_continuousOn_nonneg {z : ℝ → ℝ} {z₀ : ℝ}
    (hz_init : ∀ t ≤ 0, z t = z₀) (hz_cont : ContinuousOn z (Ici 0)) : Continuous z := by
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 from Iic_union_Ici.symm]
  exact (continuousOn_const.congr fun t ht ↦ hz_init t ht).union_of_isClosed hz_cont
    isClosed_Iic isClosed_Ici

private lemma exists_exp_bound_of_inhomog_linear {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {z₀ B Mh : ℝ} {z h : ℝ → ℝ} (hτ : ∀ i, 0 ≤ τStar i)
    (hz_init : ∀ t ≤ 0, z t = z₀) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((∑ i : Fin (n + 1), a i * z (t - τStar i)) + h t) (Ici 0) t)
    (hh_cont : ContinuousOn h (Ici 0)) (hMh : 0 ≤ Mh)
    (hh_bd : ∀ t ≥ 0, |h t| ≤ Mh * Real.exp (B * t)) :
    ∃ Cz Bz : ℝ, 0 ≤ Cz ∧ 0 ≤ Bz ∧ ∀ t ≥ 0, |z t| ≤ Cz * Real.exp (Bz * t) := by
  have hz_all : Continuous z := continuous_of_const_nonpos_continuousOn_nonneg hz_init hz_cont
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  let A : ℝ := ∑ i : Fin (n + 1), |a i|
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨|z₀| + A * |z₀| + Mh, A + B₀ + 1, by positivity, by positivity, fun T hT ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ (∑ i : Fin (n + 1), a i * z (u - τStar i)) + h u
  have hg_cont : ContinuousOn g (Ici 0) :=
    (by fun_prop : Continuous fun u : ℝ ↦ ∑ i : Fin (n + 1), a i * z (u - τStar i)).continuousOn.add
      hh_cont
  let C : ℝ := |z₀| + A * |z₀| * T + Mh * T * Real.exp (B₀ * T)
  have hgron_hyp : ∀ t ∈ Icc (0 : ℝ) T, |z t| ≤ C + A * ∫ v in (0 : ℝ)..t, |z v| := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hz_cont.mono Icc_subset_Ici_self)
      (fun u hu ↦ (hz_deriv u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1) |>.hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hzt_eq : z t = z₀ + ∫ u in (0 : ℝ)..t, g u := by rw [hz_init 0 le_rfl] at hftc; linarith
    have hdelay_int : ∀ i : Fin (n + 1),
        ∫ u in (0 : ℝ)..t, |z (u - τStar i)| ≤ |z₀| * T + ∫ v in (0 : ℝ)..t, |z v| := by
      intro i
      have hcd : Continuous fun u : ℝ ↦ |z (u - τStar i)| := by fun_prop
      have hcv : Continuous fun v : ℝ ↦ |z v| := by fun_prop
      by_cases hle : t ≤ τStar i
      · have hcongr : ∫ u in (0 : ℝ)..t, |z (u - τStar i)| = ∫ _ in (0 : ℝ)..t, |z₀| :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le ht.1] at hu; rw [hz_init (u - τStar i) (by linarith [hu.2])]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t |z₀|]
        linarith [mul_le_mul_of_nonneg_left ht.2 (abs_nonneg z₀),
          intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun v _ ↦ abs_nonneg (z v))]
      · push Not at hle
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcd.intervalIntegrable (μ := volume) 0 (τStar i))
          (hcd.intervalIntegrable (μ := volume) (τStar i) t)]
        have hleft : ∫ u in (0 : ℝ)..τStar i, |z (u - τStar i)| ≤ |z₀| * T := by
          have hcongr : ∫ u in (0 : ℝ)..τStar i, |z (u - τStar i)| =
              ∫ _ in (0 : ℝ)..τStar i, |z₀| :=
            intervalIntegral.integral_congr fun u hu ↦ by
              rw [uIcc_of_le (hτ i)] at hu; rw [hz_init (u - τStar i) (by linarith [hu.2])]
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            mul_comm (τStar i) |z₀|]
          exact mul_le_mul_of_nonneg_left (hle.le.trans ht.2) (abs_nonneg _)
        have hright : ∫ u in τStar i..t, |z (u - τStar i)| ≤ ∫ v in (0 : ℝ)..t, |z v| := by
          rw [intervalIntegral.integral_comp_sub_right (fun v ↦ |z v|) (τStar i), sub_self]
          linarith [intervalIntegral.integral_add_adjacent_intervals
              (hcv.intervalIntegrable (μ := volume) 0 (t - τStar i))
              (hcv.intervalIntegrable (μ := volume) (t - τStar i) t),
            intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t (hτ i))
              (fun v _ ↦ abs_nonneg (z v))]
        linarith
    have hh_int : ∫ u in (0 : ℝ)..t, |h u| ≤ Mh * T * Real.exp (B₀ * T) := by
      have hle := intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hh_cont.mono Icc_subset_Ici_self).abs.integrableOn_Icc)
        (intervalIntegrable_const (μ := volume) (c := Mh * Real.exp (B₀ * T))) fun u hu ↦
          (hh_bd u hu.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_right (le_max_left B 0) hu.1).trans
              (mul_le_mul_of_nonneg_left (hu.2.trans ht.2) hB₀_nn))) hMh)
      refine hle.trans ?_; rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      nlinarith [ht.2, mul_nonneg hMh (Real.exp_pos (B₀ * T)).le]
    have hg_split : ∫ u in (0 : ℝ)..t, g u =
        (∑ i : Fin (n + 1), a i * ∫ u in (0 : ℝ)..t, z (u - τStar i)) + ∫ u in (0 : ℝ)..t, h u := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u ↦ ∑ i, a i * z (u - τStar i)).intervalIntegrable
          (μ := volume) 0 t)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hh_cont.mono Icc_subset_Ici_self).integrableOn_Icc),
        intervalIntegral.integral_finsetSum fun i _ ↦
          (by fun_prop : Continuous fun u ↦ a i * z (u - τStar i)).intervalIntegrable
            (μ := volume) 0 t]
      simp_rw [intervalIntegral.integral_const_mul]
    have hsum_abs : |∑ i : Fin (n + 1), a i * ∫ u in (0 : ℝ)..t, z (u - τStar i)| ≤
        A * (|z₀| * T + ∫ v in (0 : ℝ)..t, |z v|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        calc ∑ i, |a i * ∫ u in (0 : ℝ)..t, z (u - τStar i)|
            = ∑ i, |a i| * |∫ u in (0 : ℝ)..t, z (u - τStar i)| := by simp_rw [abs_mul]
          _ ≤ ∑ i, |a i| * (|z₀| * T + ∫ v in (0 : ℝ)..t, |z v|) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                ((show |∫ u in (0 : ℝ)..t, z (u - τStar i)| ≤
                    ∫ u in (0 : ℝ)..t, |z (u - τStar i)| from by
                  rw [← Real.norm_eq_abs]; exact (intervalIntegral.norm_integral_le_integral_norm
                    ht.1).trans_eq (by simp [Real.norm_eq_abs])).trans (hdelay_int i))
                (abs_nonneg _)
          _ = A * (|z₀| * T + ∫ v in (0 : ℝ)..t, |z v|) := (Finset.sum_mul _ _ _).symm
    have hh_abs : |∫ u in (0 : ℝ)..t, h u| ≤ Mh * T * Real.exp (B₀ * T) :=
      le_trans (by rw [← Real.norm_eq_abs]; exact (intervalIntegral.norm_integral_le_integral_norm
        ht.1).trans_eq (by simp [Real.norm_eq_abs])) hh_int
    calc |z t| = |z₀ + ∫ u in (0 : ℝ)..t, g u| := by rw [hzt_eq]
      _ ≤ |z₀| + |∫ u in (0 : ℝ)..t, g u| := abs_add_le _ _
      _ ≤ |z₀| + (|∑ i, a i * ∫ u in (0 : ℝ)..t, z (u - τStar i)| + |∫ u in (0 : ℝ)..t, h u|) := by
          rw [hg_split]; gcongr; exact abs_add_le _ _
      _ ≤ |z₀| + (A * (|z₀| * T + ∫ v in (0 : ℝ)..t, |z v|) + Mh * T * Real.exp (B₀ * T)) := by
          gcongr
      _ = C + A * ∫ v in (0 : ℝ)..t, |z v| := by dsimp [C]; ring
  have hgron : |z T| ≤ C * Real.exp (A * T) := by
    simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral
      (hz_cont.mono Icc_subset_Ici_self).abs hA_nn hgron_hyp T ⟨hT, le_rfl⟩
  have hT_exp : T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have h1_le : 1 ≤ Real.exp ((B₀ + 1) * T) := Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hT)
  have hT_expB : T ≤ Real.exp ((B₀ + 1) * T) := hT_exp.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hT_expB2 : T * Real.exp (B₀ * T) ≤ Real.exp ((B₀ + 1) * T) :=
    (mul_le_mul_of_nonneg_right hT_exp (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hC_le : C ≤ (|z₀| + A * |z₀| + Mh) * Real.exp ((B₀ + 1) * T) := by
    dsimp [C]
    calc |z₀| + A * |z₀| * T + Mh * T * Real.exp (B₀ * T)
        ≤ |z₀| * Real.exp ((B₀ + 1) * T) + (A * |z₀|) * Real.exp ((B₀ + 1) * T) +
            Mh * Real.exp ((B₀ + 1) * T) :=
          add_le_add (add_le_add (le_mul_of_one_le_right (abs_nonneg _) h1_le)
            (mul_le_mul_of_nonneg_left hT_expB (by positivity)))
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT_expB2 hMh)
      _ = (|z₀| + A * |z₀| + Mh) * Real.exp ((B₀ + 1) * T) := by ring
  calc |z T| ≤ C * Real.exp (A * T) := hgron
    _ ≤ ((|z₀| + A * |z₀| + Mh) * Real.exp ((B₀ + 1) * T)) * Real.exp (A * T) :=
        mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    _ = (|z₀| + A * |z₀| + Mh) * Real.exp ((A + B₀ + 1) * T) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma setIntegral_Ioi_add_right {f : ℝ → ℝ} (c : ℝ) :
    ∫ t in Ioi c, f t = ∫ u in Ioi (0 : ℝ), f (u + c) := by
  have himg : (fun u : ℝ ↦ u + c) '' Ioi (0 : ℝ) = Ioi c := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ by linarith, fun ht ↦ ⟨t - c, by linarith, by ring⟩⟩
  rw [← himg]
  exact (measurePreserving_add_right volume c).setIntegral_image_emb
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding f (Ioi 0)

private lemma integrableOn_Ioi_add_right_iff {f : ℝ → ℝ} (c : ℝ) :
    IntegrableOn (fun u ↦ f (u + c)) (Ioi 0) ↔ IntegrableOn f (Ioi c) := by
  have himg : (fun u : ℝ ↦ u + c) '' Ioi (0 : ℝ) = Ioi c := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ by linarith, fun ht ↦ ⟨t - c, by linarith, by ring⟩⟩
  have h1 := (measurePreserving_add_right volume c).integrableOn_image (s := Ioi (0 : ℝ))
    (f := f) (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  rw [himg] at h1; exact h1.symm

private lemma laplace_inhomog_linear_eq {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {z₀ B Mh Cz Bz s : ℝ} {z h : ℝ → ℝ} (hτ : ∀ i, 0 ≤ τStar i)
    (hz_init : ∀ t ≤ 0, z t = z₀) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((∑ i : Fin (n + 1), a i * z (t - τStar i)) + h t) (Ici 0) t)
    (hh_cont : ContinuousOn h (Ici 0))
    (hh_bd : ∀ t ≥ 0, |h t| ≤ Mh * Real.exp (B * t))
    (hz_bd : ∀ t ≥ 0, |z t| ≤ Cz * Real.exp (Bz * t))
    (hs_Bz : Bz < s) (hs_B : B < s) (hΔ : delayCharPolyReal a τStar s ≠ 0) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * z t) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-s * t) * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t) =
        (z₀ * (1 + ∑ i : Fin (n + 1), a i * (delayExpKernel (τStar i) (s : ℂ)).re) +
          ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * h t) / delayCharPolyReal a τStar s := by
  have hz_all : Continuous z := continuous_of_const_nonpos_continuousOn_nonneg hz_init hz_cont
  have hz_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * z t) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (by linarith : -(s - Bz) < 0) 0).const_mul Cz).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hz_all.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-s * t) * |z t| ≤ Real.exp (-s * t) * (Cz * Real.exp (Bz * t)) :=
              mul_le_mul_of_nonneg_left (hz_bd t ht.le) (Real.exp_pos _).le
          _ = Cz * Real.exp (-(s - Bz) * t) := by
              rw [← mul_assoc, mul_comm (Real.exp (-s * t)) Cz, mul_assoc, ← Real.exp_add]
              congr 2; ring)
  have hh_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * h t) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (by linarith : -(s - B) < 0) 0).const_mul Mh).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((hh_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-s * t) * |h t| ≤ Real.exp (-s * t) * (Mh * Real.exp (B * t)) :=
              mul_le_mul_of_nonneg_left (hh_bd t ht.le) (Real.exp_pos _).le
          _ = Mh * Real.exp (-(s - B) * t) := by
              rw [← mul_assoc, mul_comm (Real.exp (-s * t)) Mh, mul_assoc, ← Real.exp_add]
              congr 2; ring)
  have hshift_int : ∀ i : Fin (n + 1),
      IntegrableOn (fun t ↦ Real.exp (-s * t) * z (t - τStar i)) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z (t - τStar i)) =
          z₀ * (delayExpKernel (τStar i) (s : ℂ)).re +
            Real.exp (-s * τStar i) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t := by
    intro i
    have hIoc : IntegrableOn (fun t ↦ Real.exp (-s * t) * z (t - τStar i)) (Ioc 0 (τStar i)) :=
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hshift_eq : (fun u : ℝ ↦ Real.exp (-s * (u + τStar i)) * z (u + τStar i - τStar i)) =
        fun u : ℝ ↦ Real.exp (-s * τStar i) * (Real.exp (-s * u) * z u) := by
      ext u; rw [add_sub_cancel_right, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hIoi_τ : IntegrableOn (fun t ↦ Real.exp (-s * t) * z (t - τStar i)) (Ioi (τStar i)) := by
      rw [← integrableOn_Ioi_add_right_iff (τStar i), hshift_eq]; exact hz_int.const_mul _
    refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi (hτ i)]; exact hIoc.union hIoi_τ, ?_⟩
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi (hτ i)]
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi_τ]
    have h1 : ∫ t in Ioc (0 : ℝ) (τStar i), Real.exp (-s * t) * z (t - τStar i) =
        z₀ * (delayExpKernel (τStar i) (s : ℂ)).re := by
      have hcongr : Set.EqOn (fun t ↦ Real.exp (-s * t) * z (t - τStar i))
          (fun t ↦ Real.exp (-s * t) * z₀) (Ioc 0 (τStar i)) := fun t ht ↦ by
        dsimp only; rw [hz_init (t - τStar i) (by linarith [ht.2])]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le (hτ i),
        intervalIntegral.integral_mul_const, mul_comm, delayExpKernel_ofReal, Complex.ofReal_re]
    have h2 : ∫ t in Ioi (τStar i), Real.exp (-s * t) * z (t - τStar i) =
        Real.exp (-s * τStar i) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t := by
      rw [setIntegral_Ioi_add_right (τStar i), hshift_eq, integral_const_mul]
    rw [h1, h2]
  let g : ℝ → ℝ := fun t ↦ (∑ i : Fin (n + 1), a i * z (t - τStar i)) + h t
  let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * z t
  let f' : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * g t - s * (Real.exp (-s * t) * z t)
  have hsum_int : IntegrableOn (fun t ↦ ∑ i : Fin (n + 1), a i *
      (Real.exp (-s * t) * z (t - τStar i))) (Ioi 0) :=
    integrable_finsetSum _ fun i _ ↦ (hshift_int i).1.const_mul _
  have hg_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) := by
    refine (hsum_int.add hh_int).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, g, mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hf'_int : IntegrableOn f' (Ioi 0) := hg_int.sub (hz_int.const_mul s)
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : Bz - s < 0))).const_mul Cz)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * T) * |z T| ≤ Real.exp (-s * T) * (Cz * Real.exp (Bz * T)) :=
          mul_le_mul_of_nonneg_left (hz_bd T hT) (Real.exp_pos _).le
      _ = Cz * Real.exp ((Bz - s) * T) := by
          rw [← mul_assoc, mul_comm (Real.exp (-s * T)) Cz, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hIBP_ev : ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, f' t = f T - z₀ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivWithinAt f (f' t) (Ioi t) t := fun t ht ↦ by
      have hzd : HasDerivAt z (g t) t := (hz_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      have hed : HasDerivAt (fun r : ℝ ↦ Real.exp (-s * r)) (-s * Real.exp (-s * t)) t :=
        ((hasDerivAt_id t).const_mul (-s)).exp.congr_deriv (by simp; ring)
      exact ((hed.mul hzd).congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt
    simpa [f, hz_init 0 le_rfl] using intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (by fun_prop : Continuous f).continuousOn hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hf'_int.mono_set Ioc_subset_Ioi_self))
  have hf'_eq : ∫ t in Ioi (0 : ℝ), f' t = -z₀ :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hf'_int tendsto_id)
      ((hf_tend.sub_const z₀).congr' (hIBP_ev.mono fun _ h ↦ h.symm) |>.trans (by simp))
  have hf'_split : ∫ t in Ioi (0 : ℝ), f' t =
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * g t) -
        s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t := by
    dsimp only [f']; rw [integral_sub hg_int (hz_int.const_mul s), integral_const_mul]
  have hg_eval : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * g t =
      (∑ i : Fin (n + 1), a i * (z₀ * (delayExpKernel (τStar i) (s : ℂ)).re +
        Real.exp (-s * τStar i) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t)) +
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * h t := by
    have hcongr : Set.EqOn (fun t ↦ Real.exp (-s * t) * g t)
        (fun t ↦ (∑ i : Fin (n + 1), a i * (Real.exp (-s * t) * z (t - τStar i))) +
          Real.exp (-s * t) * h t) (Ioi 0) := fun t _ ↦ by
      dsimp only [g]; rw [mul_add, Finset.mul_sum]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add hsum_int hh_int,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ (hshift_int i).1.const_mul _]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_const_mul, (hshift_int i).2]
  have hlin : delayCharPolyReal a τStar s * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t) =
      z₀ * (1 + ∑ i : Fin (n + 1), a i * (delayExpKernel (τStar i) (s : ℂ)).re) +
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * h t := by
    rw [delayCharPolyReal_def, sub_mul, Finset.sum_mul]
    have hs1 : ∑ i : Fin (n + 1), a i * (z₀ * (delayExpKernel (τStar i) (s : ℂ)).re +
        Real.exp (-s * τStar i) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t) =
        z₀ * (∑ i : Fin (n + 1), a i * (delayExpKernel (τStar i) (s : ℂ)).re) +
          ∑ i : Fin (n + 1),
            a i * Real.exp (-s * τStar i) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * z t := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs1] at hg_eval; linarith [hf'_eq, hf'_split, hg_eval]
  refine ⟨hz_int, hh_int, ?_⟩
  rw [eq_div_iff hΔ, mul_comm]; exact hlin

private lemma continuousOn_conv_linearFrozenKernel {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c : ℝ} (hτ : ∀ i, 0 ≤ τStar i) (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, linearFrozenKernel a τStar 1 (t - u) * h u)
      (Ici 0) := by
  have hσ_gt : max σStar (-1 / 2) < 1 := (max_lt hσStar (by norm_num)).trans zero_lt_one
  let K := linearFrozenKernel a τStar 1
  let Kext := linearFrozenKernelExt a τStar 1
  have hK_cont : Continuous Kext := continuous_linearFrozenKernelExt hτ hc hgap hσ_gt
  have hK_meas : Measurable K := by
    have hfn : K = fun r : ℝ ↦ if r < 0 then 0 else Kext r := by
      ext r; by_cases hr : r < 0
      · simp [K, linearFrozenKernel_of_neg a τStar 1 hr, hr]
      · simp [K, linearFrozenKernel_of_nonneg a τStar 1 (not_lt.mp hr), Kext, hr]
    rw [hfn]; exact Measurable.ite measurableSet_Iio measurable_const hK_cont.measurable
  intro t₀ ht₀
  let T : ℝ := t₀ + 1
  have hT_nn : 0 ≤ T := by dsimp [T]; linarith [mem_Ici.mp ht₀]
  have hmem : Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] t₀ := mem_nhdsWithin.mpr
    ⟨Iio T, isOpen_Iio, mem_Iio.mpr (by dsimp [T]; linarith), fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hIcc_eq : Set.EqOn
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, K (t - u) * h u)
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..T, K (t - u) * h u) (Icc 0 T) := by
    intro t ht
    have h1 : IntervalIntegrable (fun u ↦ K (t - u) * h u) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have hK_t : Continuous fun u : ℝ ↦ Kext (t - u) :=
        hK_cont.comp (continuous_const.sub continuous_id)
      exact ((hK_t.continuousOn.mul (hh_cont.mono Icc_subset_Ici_self)).congr fun u hu ↦ by
        dsimp only [K, Kext]
        rw [linearFrozenKernel_of_nonneg a τStar 1 (by linarith [hu.2])]; rfl).integrableOn_Icc
    have h2 : IntervalIntegrable (fun u ↦ K (t - u) * h u) volume t T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
        ((integrableOn_zero (s := Ioc t T) (μ := volume)).congr_fun
          (fun u hu ↦ by simp [K, linearFrozenKernel_of_neg a τStar 1 (sub_neg.mpr hu.1)])
          measurableSet_Ioc)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hzero : ∫ u in t..T, K (t - u) * h u = 0 := by
      rw [intervalIntegral.integral_of_le ht.2]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        simp [K, linearFrozenKernel_of_neg a τStar 1 (sub_neg.mpr hu.1)]
    linarith
  refine ContinuousWithinAt.congr ?_ hIcc_eq (hIcc_eq ⟨ht₀, by dsimp [T]; linarith⟩)
  obtain ⟨MK, hMK⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) hK_cont.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) (hh_cont.mono Icc_subset_Ici_self)
  have hsub : uIoc 0 T ⊆ Ici 0 := by
    rw [uIoc_of_le hT_nn]; exact Ioc_subset_Icc_self.trans Icc_subset_Ici_self
  have hh_meas : AEStronglyMeasurable h (volume.restrict (uIoc 0 T)) :=
    (hh_cont.mono hsub).aestronglyMeasurable measurableSet_uIoc
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ max MK 0 * max Mh 0) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact ((hK_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hh_meas
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le hT_nn] at hu
    have hu_icc : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
    have hK_le : |K (t - u)| ≤ max MK 0 := by
      dsimp only [K]; by_cases htu : t - u < 0
      · rw [linearFrozenKernel_of_neg a τStar 1 htu, abs_zero]; exact le_max_right _ _
      · rw [linearFrozenKernel_of_nonneg a τStar 1 (not_lt.mp htu)]
        exact (hMK (t - u) ⟨by linarith [ht.1, hu_icc.2], by linarith [ht.2, hu_icc.1]⟩).trans
          (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hK_le ((hMh u hu_icc).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₀)] with u hu _
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hev : (fun t ↦ K (t - u) * h u) =ᶠ[𝓝[Icc 0 T] t₀] fun t ↦ Kext (t - u) * h u := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
        dsimp only [K, Kext]
        rw [linearFrozenKernel_of_nonneg a τStar 1 (sub_nonneg.mpr (mem_Ioi.mp ht).le)]
      exact ((hK_cont.comp (continuous_id.sub continuous_const)).mul
        continuous_const).continuousWithinAt.congr_of_eventuallyEq hev
        (by simp [K, Kext, linearFrozenKernel_of_nonneg a τStar 1 (sub_nonneg.mpr hlt.le)])
    · have hev : (fun t ↦ K (t - u) * h u) =ᶠ[𝓝[Icc 0 T] t₀] fun _ ↦ 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
        simp [K, linearFrozenKernel_of_neg a τStar 1 (sub_neg.mpr (mem_Iio.mp ht))]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (by simp [K, linearFrozenKernel_of_neg a τStar 1 (sub_neg.mpr hgt)])

private lemma laplace_conv_linearFrozenKernel_eq {n : ℕ} {a τStar : Fin (n + 1) → ℝ}
    {σStar c B Mh s : ℝ} {h : ℝ → ℝ} (hτ : ∀ i, 0 ≤ τStar i)
    (hσStar : σStar < 0) (hc : 0 < c)
    (hgap : ∀ z : ℂ, σStar ≤ z.re →
      delayCharPoly a τStar z ≠ 0 ∧ c * (1 + ‖z‖) ≤ ‖delayCharPoly a τStar z‖)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_bd : ∀ t ≥ 0, |h t| ≤ Mh * Real.exp (B * t))
    (hs_B : B < s) (hs_pos : 0 < s) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        ∫ u in (0 : ℝ)..t, linearFrozenKernel a τStar 1 (t - u) * h u) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        ∫ u in (0 : ℝ)..t, linearFrozenKernel a τStar 1 (t - u) * h u) =
        (delayCharPolyReal a τStar s)⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * h u := by
  have hσ_gt : max σStar (-1 / 2) < 1 := (max_lt hσStar (by norm_num)).trans zero_lt_one
  have hs_gt : max σStar (-1 / 2) < s := (max_lt hσStar (by norm_num)).trans hs_pos
  obtain ⟨hγ_pos, C_K, hCK_pos, hK_bd⟩ := exists_exp_decay_linearFrozenKernel hτ hσStar hc hgap
  let γ : ℝ := -(max σStar (-1 / 2)) / 2
  have hγ_pos' : 0 < γ := hγ_pos
  let Kext := linearFrozenKernelExt a τStar 1
  have hK_ext_cont : Continuous Kext := continuous_linearFrozenKernelExt hτ hc hgap hσ_gt
  have hK_meas : Measurable (linearFrozenKernel a τStar 1) := by
    rw [show linearFrozenKernel a τStar 1 = fun r : ℝ ↦ if r < 0 then 0 else Kext r from
      funext fun r ↦ by
        by_cases hr : r < 0
        · simp [linearFrozenKernel_of_neg a τStar 1 hr, hr]
        · simp [linearFrozenKernel_of_nonneg a τStar 1 (not_lt.mp hr), Kext, hr]]
    exact Measurable.ite measurableSet_Iio measurable_const hK_ext_cont.measurable
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let Φ : ℝ → ℝ → ℝ := fun t u ↦ Real.exp (-s * t) * (linearFrozenKernel a τStar 1 (t - u) * h u)
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod μ) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-s * p.1)).aestronglyMeasurable).mul
      (((hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        ((hh_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).comp_snd)
  have hK_int := integrableOn_exp_neg_mul_linearFrozenKernel hτ hσStar hc hgap hs_gt
  have hK_lap := integral_Ioi_exp_neg_mul_linearFrozenKernel_eq hτ hσStar hc hgap hs_gt
  have hΦ_u_int : ∀ u ∈ Ioi (0 : ℝ), Integrable (fun t ↦ Φ t u) μ ∧
      (∫ t in Ioi (0 : ℝ), Φ t u) =
        (Real.exp (-s * u) * h u) * (delayCharPolyReal a τStar s)⁻¹ ∧
      (∫ t in Ioi (0 : ℝ), ‖Φ t u‖) ≤ (C_K / (s + γ)) * (Real.exp (-s * u) * |h u|) := by
    intro u hu
    have hIoc_ae : (fun t ↦ Φ t u) =ᵐ[volume.restrict (Ioc 0 u)] 0 := by
      have hmem : ∀ᵐ t ∂(volume.restrict (Ioc 0 u)), t ∈ Ioo 0 u := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hmem] with t ht
      simp [Φ, linearFrozenKernel_of_neg a τStar 1 (sub_neg.mpr ht.2)]
    have hIoc_int : IntegrableOn (fun t ↦ Φ t u) (Ioc 0 u) volume :=
      (integrable_zero _ _ _).congr hIoc_ae.symm
    have hshift_Φ : (fun r : ℝ ↦ Φ (r + u) u) = fun r : ℝ ↦
        (Real.exp (-s * u) * h u) * (Real.exp (-s * r) * linearFrozenKernel a τStar 1 r) := by
      ext r; dsimp only [Φ]; rw [add_sub_cancel_right]
      rw [show Real.exp (-s * (r + u)) = Real.exp (-s * u) * Real.exp (-s * r) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    have hIoi_int : IntegrableOn (fun t ↦ Φ t u) (Ioi u) volume := by
      rw [← integrableOn_Ioi_add_right_iff u, hshift_Φ]; exact hK_int.const_mul _
    have hIoi0_int : Integrable (fun t ↦ Φ t u) μ := by
      change IntegrableOn (fun t ↦ Φ t u) (Ioi 0) volume
      rw [← Ioc_union_Ioi_eq_Ioi hu.le]; exact hIoc_int.union hIoi_int
    refine ⟨hIoi0_int, ?_, ?_⟩
    · rw [← Ioc_union_Ioi_eq_Ioi hu.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hIoc_int hIoi_int, integral_congr_ae hIoc_ae]
      simp only [Pi.zero_apply, integral_zero, zero_add]
      rw [setIntegral_Ioi_add_right u, hshift_Φ, integral_const_mul, hK_lap]
    · have hIoc_norm_ae : (fun t ↦ ‖Φ t u‖) =ᵐ[volume.restrict (Ioc 0 u)] 0 :=
        hIoc_ae.mono fun t ht ↦ by simp [ht]
      rw [← Ioc_union_Ioi_eq_Ioi hu.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hIoc_int.norm hIoi_int.norm, integral_congr_ae hIoc_norm_ae]
      simp only [Pi.zero_apply, integral_zero, zero_add]
      rw [setIntegral_Ioi_add_right u]
      have hle_int := setIntegral_mono_on ((integrableOn_Ioi_add_right_iff u).mpr hIoi_int.norm)
        (((integrableOn_exp_mul_Ioi (by linarith : -(s + γ) < 0) 0).const_mul _).const_mul _)
        measurableSet_Ioi fun r hr ↦ by
          dsimp only [Φ]; rw [add_sub_cancel_right, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), show Real.exp (-s * (r + u)) =
            Real.exp (-s * u) * Real.exp (-s * r) by rw [← Real.exp_add]; congr 1; ring]
          calc Real.exp (-s * u) * Real.exp (-s * r) * (|linearFrozenKernel a τStar 1 r| * |h u|)
              = (Real.exp (-s * u) * |h u|) *
                  (Real.exp (-s * r) * |linearFrozenKernel a τStar 1 r|) := by ring
            _ ≤ (Real.exp (-s * u) * |h u|) * (Real.exp (-s * r) * (C_K * Real.exp (-γ * r))) := by
                gcongr; exact hK_bd r hr.le
            _ = (Real.exp (-s * u) * |h u|) * (C_K * Real.exp (-(s + γ) * r)) := by
                congr 1; rw [← mul_assoc, mul_comm (Real.exp (-s * r)) C_K, mul_assoc,
                  ← Real.exp_add]; congr 2; ring
      refine hle_int.trans_eq ?_
      rw [integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_mul (by linarith)]; ring
  have hΦ_prod_int : Integrable (Function.uncurry Φ) (μ.prod μ) := by
    rw [integrable_prod_iff' hΦ_meas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ (hΦ_u_int u hu).1, ?_⟩
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(s - B) < 0) 0).const_mul
        ((C_K / (s + γ)) * Mh)).mono' (hΦ_meas.prod_swap.norm).integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hsγ_nn : 0 ≤ C_K / (s + γ) := div_nonneg hCK_pos.le (by linarith)
    refine (hΦ_u_int u hu).2.2.trans ?_
    calc (C_K / (s + γ)) * (Real.exp (-s * u) * |h u|)
        ≤ (C_K / (s + γ)) * (Real.exp (-s * u) * (Mh * Real.exp (B * u))) := by
          gcongr; exact hh_bd u hu.le
      _ = (C_K / (s + γ)) * Mh * Real.exp (-(s - B) * u) := by
          rw [show Real.exp (-s * u) * (Mh * Real.exp (B * u)) =
            Mh * (Real.exp (-s * u) * Real.exp (B * u)) by ring, ← Real.exp_add]; ring_nf
  have h_left_eq : ∀ t ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), Φ t u =
      Real.exp (-s * t) * ∫ u in (0 : ℝ)..t, linearFrozenKernel a τStar 1 (t - u) * h u := by
    intro t ht
    have hIoc_int : IntegrableOn (fun u ↦ Φ t u) (Ioc 0 t) volume := by
      have hcongr : Set.EqOn
          (fun u ↦ Real.exp (-s * t) * (Kext (t - u) * h u)) (fun u ↦ Φ t u) (Ioc 0 t) :=
        fun u hu ↦ by
          dsimp only [Φ]; rw [linearFrozenKernel_of_nonneg a τStar 1 (by linarith [hu.2])]
      have hcont : ContinuousOn (fun u ↦ Real.exp (-s * t) * (Kext (t - u) * h u)) (Icc 0 t) :=
        continuousOn_const.mul
          ((hK_ext_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
            (hh_cont.mono Icc_subset_Ici_self))
      exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun hcongr measurableSet_Ioc
    have hIoi_0 : (fun u ↦ Φ t u) =ᵐ[volume.restrict (Ioi t)] 0 :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        simp [Φ, linearFrozenKernel_of_neg a τStar 1 (sub_neg.mpr hu)]
    have hIoi_int : IntegrableOn (fun u ↦ Φ t u) (Ioi t) volume :=
      (integrable_zero _ _ _).congr hIoi_0.symm
    rw [← Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hIoc_int hIoi_int, integral_congr_ae hIoi_0]
    simp only [Pi.zero_apply, integral_zero, add_zero]
    rw [← intervalIntegral.integral_of_le ht.le]
    dsimp only [Φ]; rw [intervalIntegral.integral_const_mul]
  have hrhs_eq : ∫ u, ∫ t, Φ t u ∂μ ∂μ =
      (delayCharPolyReal a τStar s)⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * h u := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ by
      dsimp only; rw [(hΦ_u_int u hu).2.1, mul_comm] :
      Set.EqOn (fun u ↦ ∫ t, Φ t u ∂μ)
        (fun u ↦ (delayCharPolyReal a τStar s)⁻¹ * (Real.exp (-s * u) * h u)) (Ioi 0)),
      integral_const_mul]
  exact ⟨IntegrableOn.congr_fun hΦ_prod_int.integral_prod_left h_left_eq measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi h_left_eq).symm.trans
      ((integral_integral_swap hΦ_prod_int).trans hrhs_eq)⟩

/-- **Duhamel variation-of-constants representation** for inhomogeneous linear constant-delay
differential equations $z'(t) = \sum_{i=0}^{n} a_i z(t - \tau_i^*) + h(t)$ with constant initial
history $z(t) = z_0$ ($t \le 0$), assuming $\tau_i^* \ge 0$ and all characteristic roots have
$\mathrm{Re}(w) < 0$. -/
theorem duhamel_rep_of_inhomog_linear {n : ℕ} {a τStar : Fin (n + 1) → ℝ} {z₀ : ℝ}
    {z h : ℝ → ℝ} (hτ : ∀ i, 0 ≤ τStar i)
    (hroots : ∀ w : ℂ, delayCharPoly a τStar w = 0 → w.re < 0)
    (hz_init : ∀ t ≤ 0, z t = z₀) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((∑ i : Fin (n + 1), a i * z (t - τStar i)) + h t) (Ici 0) t)
    (hh_cont : ContinuousOn h (Ici 0))
    (hh_growth : ∃ B Mh : ℝ, 0 ≤ Mh ∧ ∀ t ≥ 0, |h t| ≤ Mh * Real.exp (B * t)) :
    ∀ t ≥ 0, z t = linearFrozenHomogSol a τStar 1 z₀ t +
      ∫ u in (0 : ℝ)..t, linearFrozenKernel a τStar 1 (t - u) * h u := by
  obtain ⟨σStar, hσStar, c, hc, hgap⟩ := exists_abscissa_neg_of_roots_re_neg a τStar hτ hroots
  obtain ⟨B, Mh, hMh_nn, hh_bd⟩ := hh_growth
  obtain ⟨Cz, Bz, _, _, hz_bd⟩ :=
    exists_exp_bound_of_inhomog_linear hτ hz_init hz_cont hz_deriv hh_cont hMh_nn hh_bd
  let rhs : ℝ → ℝ := fun t ↦ linearFrozenHomogSol a τStar 1 z₀ t +
    ∫ u in (0 : ℝ)..t, linearFrozenKernel a τStar 1 (t - u) * h u
  let s₀ : ℝ := max (max Bz B) 0 + 1
  have hs₀_gt : ∀ s ≥ s₀, Bz < s ∧ B < s ∧ 0 < s ∧ max σStar (-1 / 2) < s := fun s hs ↦
    ⟨by dsimp [s₀] at hs; linarith [le_max_left Bz B, le_max_left (max Bz B) 0],
     by dsimp [s₀] at hs; linarith [le_max_right Bz B, le_max_left (max Bz B) 0],
     by dsimp [s₀] at hs; linarith [le_max_right (max Bz B) 0],
     (max_lt hσStar (by norm_num)).trans
       (by dsimp [s₀] at hs; linarith [le_max_right (max Bz B) 0])⟩
  have hΔ_ne : ∀ s ≥ s₀, delayCharPolyReal a τStar s ≠ 0 := fun s hs ↦ by
    have hne := (hgap (s : ℂ) (hσStar.trans (hs₀_gt s hs).2.2.1).le).1
    rwa [← ofReal_delayCharPolyReal, Complex.ofReal_ne_zero] at hne
  have hz_s₀ := laplace_inhomog_linear_eq hτ hz_init hz_cont hz_deriv hh_cont
    hh_bd hz_bd (hs₀_gt s₀ le_rfl).1 (hs₀_gt s₀ le_rfl).2.1 (hΔ_ne s₀ le_rfl)
  have hrhs_s₀_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * rhs t) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_linearFrozenHomogSol hτ hσStar hc hgap
        (hs₀_gt s₀ le_rfl).2.2.2 z₀).add
      (laplace_conv_linearFrozenKernel_eq hτ hσStar hc hgap hh_cont hh_bd
        (hs₀_gt s₀ le_rfl).2.1 (hs₀_gt s₀ le_rfl).2.2.1).1).congr_fun
      (fun t _ ↦ by simp only [Pi.add_apply, rhs]; ring) measurableSet_Ioi
  have hlap_eq : ∀ s ≥ s₀,
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * z t =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * rhs t := by
    intro s hs; obtain ⟨hs_Bz, hs_B, hs_pos, hs_gt⟩ := hs₀_gt s hs
    have hz_s := laplace_inhomog_linear_eq hτ hz_init hz_cont hz_deriv hh_cont
      hh_bd hz_bd hs_Bz hs_B (hΔ_ne s hs)
    have hconv := laplace_conv_linearFrozenKernel_eq hτ hσStar hc hgap hh_cont hh_bd hs_B hs_pos
    have hcongr : Set.EqOn (fun t ↦ Real.exp (-(s * t)) * rhs t)
        (fun t ↦ Real.exp (-s * t) * linearFrozenHomogSol a τStar 1 z₀ t +
          Real.exp (-s * t) *
            ∫ u in (0 : ℝ)..t, linearFrozenKernel a τStar 1 (t - u) * h u) (Ioi 0) :=
      fun t _ ↦ by dsimp [rhs]; rw [neg_mul]; ring
    rw [show ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * z t =
        (z₀ * (1 + ∑ i : Fin (n + 1), a i * (delayExpKernel (τStar i) (s : ℂ)).re) +
          ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * h t) / delayCharPolyReal a τStar s from
        by simpa only [neg_mul] using hz_s.2.2,
      setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add (integrableOn_exp_neg_mul_linearFrozenHomogSol hτ hσStar hc hgap hs_gt z₀)
        hconv.1,
      integral_Ioi_exp_neg_mul_linearFrozenHomogSol_eq hτ hσStar hc hgap hs_gt z₀, hconv.2]; ring
  have hlerch := eq_of_laplace_eq_of_continuousOn (hz_cont.mono Ioi_subset_Ici_self)
    ((show ContinuousOn rhs (Ici 0) from
      (continuous_linearFrozenHomogSol hτ hc hgap
        ((max_lt hσStar (by norm_num)).trans zero_lt_one) z₀).continuousOn.add
        (continuousOn_conv_linearFrozenKernel hτ hσStar hc hgap hh_cont)).mono Ioi_subset_Ici_self)
    (by simpa only [neg_mul] using hz_s₀.1) (by simpa only [neg_mul] using hrhs_s₀_int) hlap_eq
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [hz_init 0 le_rfl, linearFrozenHomogSol_of_nonpos a τStar 1 z₀ le_rfl]
  · exact hlerch hpos

/-- **Exponential stability of the linear constant-delay equation**: if all delays `τconst i ≥ 0`
and all roots of `delayCharPoly a (Fin.cons 0 τconst)` have strictly negative real part, then
there exist `C ≥ 1` and `γ > 0` (independent of `t₀, y₀, yStar, y`) such that every global
solution satisfies `|y x - yStar| ≤ C * |y₀ - yStar| * exp (-γ * (x - t₀))` for all `x ≥ t₀`. -/
theorem linear_frozen_exp_decay {n : ℕ} (a : Fin (n + 1) → ℝ) (τconst : Fin n → ℝ)
    (hτ : ∀ i, 0 ≤ τconst i)
    (hroots : ∀ w : ℂ, delayCharPoly a (Fin.cons 0 τconst) w = 0 → w.re < 0) :
    ∃ C ≥ 1, ∃ γ > 0, ∀ t₀ y₀ yStar y,
      IsGlobalTimeDepDelaySol (fun u ↦ ∑ j : Fin (n + 1), a j * (u j - yStar))
        (fun i _ ↦ τconst i) t₀ y₀ y →
      ∀ x ≥ t₀, |y x - yStar| ≤ C * |y₀ - yStar| * Real.exp (-γ * (x - t₀)) := by
  let τStar : Fin (n + 1) → ℝ := Fin.cons 0 τconst
  have hτStar : ∀ j : Fin (n + 1), 0 ≤ τStar j := Fin.cases le_rfl hτ
  obtain ⟨σStar, hσStar, c, hc, hgap⟩ := exists_abscissa_neg_of_roots_re_neg a τStar hτStar hroots
  obtain ⟨hγ_pos, C, hC_ge1, hC_bd⟩ := exists_exp_decay_linearFrozenHomogSol hτStar hσStar hc hgap
  refine ⟨C, hC_ge1, -(max σStar (-1 / 2)) / 2, hγ_pos, fun t₀ y₀ yStar y hy x hx ↦ ?_⟩
  let z : ℝ → ℝ := fun t ↦ y (t₀ + t) - yStar
  have hz_init : ∀ t ≤ 0, z t = y₀ - yStar := fun t ht ↦ by dsimp [z]; rw [hy.init (by linarith)]
  have hz_cont : ContinuousOn z (Ici 0) :=
    (hy.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ by simp [mem_Ici.mp ht]).sub continuousOn_const
  have hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((∑ j : Fin (n + 1), a j * z (t - τStar j)) + 0) (Ici 0) t := by
    intro t ht
    have hcomp := (hy.hasDerivWithinAt (by simp [mem_Ici.mp ht] : t₀ + t ∈ Ici t₀)).comp t
      (((hasDerivAt_id t).const_add t₀).hasDerivWithinAt (s := Ici 0))
      (fun s hs ↦ by simp [mem_Ici.mp hs])
    have hsub : HasDerivWithinAt z
        (∑ j : Fin (n + 1), a j * (delayState (fun i _ ↦ τconst i) y (t₀ + t) j - yStar))
        (Ici 0) t := by simpa [z, mul_one] using hcomp.sub_const yStar
    have hsum_eq :
        ∑ j : Fin (n + 1), a j * (delayState (fun i _ ↦ τconst i) y (t₀ + t) j - yStar) =
          (∑ j : Fin (n + 1), a j * z (t - τStar j)) + 0 := by
      rw [add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ Fin.cases ?_ (fun i ↦ ?_) j <;>
        simp [z, τStar, add_sub_assoc]
    rwa [hsum_eq] at hsub
  have hduh := duhamel_rep_of_inhomog_linear hτStar hroots hz_init hz_cont hz_deriv
    continuousOn_const ⟨0, 0, le_rfl, fun _ _ ↦ by simp⟩ (x - t₀) (sub_nonneg.mpr hx)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hduh
  rw [← show z (x - t₀) = y x - yStar by dsimp [z]; ring_nf, hduh]
  exact hC_bd (y₀ - yStar) (x - t₀) (sub_nonneg.mpr hx)

/-- **Asymptotic stability of the linear constant-delay equation**: if all delays `τconst i ≥ 0`
and all roots of `delayCharPoly a (Fin.cons 0 τconst)` have strictly negative real part, then
`y'(t) = ∑ j, a j * (y(t - τ_j) - yStar)` is asymptotically stable at `yStar` on `[t₀, ∞)`. -/
theorem isAsympStable_linear_frozen {n : ℕ} (a : Fin (n + 1) → ℝ) (τconst : Fin n → ℝ)
    (t₀ yStar : ℝ) (hτ : ∀ i, 0 ≤ τconst i)
    (hroots : ∀ w : ℂ, delayCharPoly a (Fin.cons 0 τconst) w = 0 → w.re < 0) :
    IsAsympStable (fun u ↦ ∑ j : Fin (n + 1), a j * (u j - yStar))
      (fun i _ ↦ τconst i) t₀ yStar := by
  let g : (Fin (n + 1) → ℝ) → ℝ := fun u ↦ ∑ j : Fin (n + 1), a j * (u j - yStar)
  have hg_lip : ∀ u v : Fin (n + 1) → ℝ, |g u - g v| ≤ ∑ j : Fin (n + 1), |a j| * |u j - v j| :=
    fun u v ↦ by
      dsimp [g]; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [show a j * (u j - yStar) - a j * (v j - yStar) = a j * (u j - v j) by ring, abs_mul]
  obtain ⟨C, hC, γ, hγ, hdecay⟩ := linear_frozen_exp_decay a τconst hτ hroots
  refine ⟨⟨by simp, fun ε hε ↦ ⟨ε / C, div_pos hε (by linarith), fun y₀ hy₀ ↦ ⟨?_, ?_⟩⟩⟩,
    1, zero_lt_one, fun y₀ _ y hy ↦ ?_⟩
  · obtain ⟨y, hy_sol, _⟩ := exists_unique_globalSol_of_lipschitz (fun j ↦ abs_nonneg (a j))
      hg_lip (fun i _ _ ↦ hτ i) (fun _ ↦ continuousOn_const) (t₀ := t₀) (y₀ := y₀)
    exact ⟨y, hy_sol⟩
  · intro y hy x hx
    have hexp_le : Real.exp (-γ * (x - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx))
    calc |y x - yStar| ≤ C * |y₀ - yStar| * Real.exp (-γ * (x - t₀)) := hdecay t₀ y₀ yStar y hy x hx
      _ ≤ C * |y₀ - yStar| * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < C * (ε / C) := by rw [mul_one]; exact mul_lt_mul_of_pos_left hy₀ (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (show Tendsto
        (fun x : ℝ ↦ C * |y₀ - yStar| * Real.exp (γ * t₀) * Real.exp (-γ * x)) atTop (𝓝 0) from by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -γ < 0))).const_mul
        (C * |y₀ - yStar| * Real.exp (γ * t₀)))
    filter_upwards [eventually_ge_atTop t₀] with x hx
    have hexp_split : Real.exp (-γ * (x - t₀)) = Real.exp (γ * t₀) * Real.exp (-γ * x) := by
      rw [← Real.exp_add]; congr 1; ring
    simpa only [Real.norm_eq_abs, abs_abs, hexp_split, mul_assoc] using hdecay t₀ y₀ yStar y hy x hx

/-- Concrete $n = 2$ witness with $a = (-4, 1, 1)$ and delays $\tau^* = (0, 1, 2)$, verifying
that all characteristic roots have strictly negative real part, the frozen linear equation is
asymptotically stable at every equilibrium `yStar`, and every global solution decays
exponentially. -/
theorem linear_frozen_witness_n2 (t₀ yStar : ℝ) :
    (∀ w : ℂ, delayCharPoly (![-4, 1, 1] : Fin 3 → ℝ)
      (Fin.cons 0 (![1, 2] : Fin 2 → ℝ)) w = 0 → w.re < 0) ∧
    IsAsympStable (fun u ↦ ∑ j : Fin 3, (![-4, 1, 1] : Fin 3 → ℝ) j * (u j - yStar))
      (fun i _ ↦ (![1, 2] : Fin 2 → ℝ) i) t₀ yStar ∧
    (∃ C ≥ 1, ∃ γ > 0, ∀ y₀ y,
      IsGlobalTimeDepDelaySol
        (fun u ↦ ∑ j : Fin 3, (![-4, 1, 1] : Fin 3 → ℝ) j * (u j - yStar))
        (fun i _ ↦ (![1, 2] : Fin 2 → ℝ) i) t₀ y₀ y →
      ∀ x ≥ t₀, |y x - yStar| ≤ C * |y₀ - yStar| * Real.exp (-γ * (x - t₀))) := by
  let a : Fin 3 → ℝ := ![-4, 1, 1]
  let τconst : Fin 2 → ℝ := ![1, 2]
  have hτ : ∀ i : Fin 2, 0 ≤ τconst i := fun i ↦ by fin_cases i <;> norm_num [τconst]
  have hroots : ∀ w : ℂ, delayCharPoly a (Fin.cons 0 τconst) w = 0 → w.re < 0 := by
    intro w hw; by_contra! hre
    rw [delayCharPoly_def, Fin.sum_univ_three] at hw
    have hw_eq : w + 4 = Complex.exp (-w * 1) + Complex.exp (-w * 2) := by
      rw [show a 0 = -4 from rfl, show a 1 = 1 from rfl, show a 2 = 1 from rfl,
        show (Fin.cons 0 τconst : Fin 3 → ℝ) 0 = 0 by simp,
        show (Fin.cons 0 τconst : Fin 3 → ℝ) 1 = 1 by simp [τconst],
        show (Fin.cons 0 τconst : Fin 3 → ℝ) 2 = 2 by simp [τconst]] at hw
      simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, Complex.ofReal_one] at hw
      linear_combination hw
    have hnorm_lhs : 4 ≤ ‖w + 4‖ :=
      (show (4 : ℝ) ≤ (w + 4).re by simp; linarith).trans (Complex.re_le_norm (w + 4))
    have hnorm_rhs : ‖Complex.exp (-w * 1) + Complex.exp (-w * 2)‖ ≤ 2 :=
      (norm_add_le _ _).trans ((add_le_add
        (show ‖Complex.exp (-w * 1)‖ ≤ 1 from by
          rw [mul_one, Complex.norm_exp, Complex.neg_re]
          exact Real.exp_le_one_iff.mpr (by linarith))
        (show ‖Complex.exp (-w * 2)‖ ≤ 1 from by
          rw [Complex.norm_exp, show (-w * (2 : ℂ)).re = -2 * w.re by simp [mul_comm]]
          exact Real.exp_le_one_iff.mpr (by linarith))).trans (by norm_num))
    rw [hw_eq] at hnorm_lhs; linarith
  obtain ⟨C, hC, γ, hγ, hdecay⟩ := linear_frozen_exp_decay a τconst hτ hroots
  exact ⟨hroots, isAsympStable_linear_frozen a τconst t₀ yStar hτ hroots,
    ⟨C, hC, γ, hγ, fun y₀ y hy x hx ↦ hdecay t₀ y₀ yStar y hy x hx⟩⟩
end Papers.arxiv_1902_03405
