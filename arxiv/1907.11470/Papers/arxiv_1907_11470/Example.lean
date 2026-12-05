module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_11470.DirichletSineCosine
public import Papers.arxiv_1907_11470.LaplaceResolvent
public import Papers.arxiv_1907_11470.InhomogeneousStrong
public import Papers.arxiv_1907_11470.SemilinearExistence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semilinear Hilfer Fractional PDE Example and Infinite-Dimensional Realizations on $L^2[0,\pi]$

Concrete Nemytskii sine nonlinearity $\eta(t, \omega)(x) = t \sin(\omega(x))$ on the real Hilbert
space $X = L^2([0, \pi], \mathbb{R})$, verification of Hypotheses `(H3)`, `(H4)`, `(H5)`, `(H6)`,
and `(H7)`, mild existence and uniqueness for the semilinear Hilfer fractional partial differential
equation on $(0, T] \times [0, \pi]$, and infinite-dimensional non-zero realizations of the
abstract linear, Laplace-resolvent, and inhomogeneous strong solution results for
`arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of fractional evolution equations
involving Hilfer fractional derivative of order $1 < \gamma < 2$ and type $0 \leq \delta \leq 1$*),
proved under standard Lean axioms.

## Main declarations

- `memLp_exampleSineFun`, `exampleSineNonlinear`, `coeFn_exampleSineNonlinear`,
  `norm_exampleSineNonlinear_le`, `norm_exampleSineNonlinear_sub_le`,
  `lipschitzWith_exampleSineNonlinear`: Nemytskii sine nonlinearity
  $\eta(t, \omega) = t \sin(\omega)$ on `DirichletIntervalL2` and its $L^2$ bounds.
- `isCaratheodoryNonlinear_exampleSineNonlinear`, `exampleMajorant`,
  `setIntegral_exampleMajorant_Ioc`, `hasMajorantOnWeightedBall_exampleSineNonlinear`,
  `hasMncBound_exampleSineNonlinear`, `hasWeightedLipschitzOnBall_exampleSineNonlinear`:
  verification of `(H3)`, `(H4)`, `(H6)`, and `(H7)` across all $1 < \gamma < 2$ and
  $0 \leq \delta \leq 1$.
- `exampleRadius`, `hasRadiusBound_exampleRadius`, `isSemilinearMildSolution_exampleSineCLM_iff`,
  `exists_mildSolution_exampleHilferPDE`, `existsUnique_mildSolution_exampleHilferPDE`,
  `eqOn_of_mildSolution_exampleHilferPDE`: explicit ball radius `exampleRadius` and mild existence
  and uniqueness for the Dirichlet Hilfer fractional PDE.
- `not_finiteDimensional_dirichletIntervalL2`, `piSineL2_ne_zero`,
  `dirichletSecondDerivOp_piSineL2_mem_domain`,
  `isHomogeneousStrongSolution_exampleCosineCLM_piSineL2`, `hasExpCosineBound_exampleCosineCLM`,
  `resolvent_dirichletSecondDerivOp_eq_opLaplaceCLM`,
  `associatedSineFamilyVal_exampleCosineCLM`, `isTwoTermMildSolution_exampleCosine_add_sine`,
  `isTwoTermMildSolution_exampleCosine_add_sine_piSineL2`, `exampleStrongForcing`,
  `isInhomogeneousStrongSolution_exampleLinearSol`: infinite-dimensionality and non-zero linear and
  inhomogeneous strong realizations on `DirichletIntervalL2`.

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 6, lines 826–845, Eqs. (6.1)–(6.3)).

## Formalization notes

In `arXiv:1907.11470` line 845, the displayed radius expression writes `|` in place of `+`, omits
the horizon factors $T$, $T^{1 - \delta(2 - \gamma)}$, and $\frac{\sqrt{\pi}}{2} T^2 =
\int_0^T \sqrt{\pi}\, s\,\mathrm{d}s$, and writes $\Gamma(\gamma + \delta(2 - \gamma))$ for
$\Gamma(\gamma + \delta(2 - \gamma) - 1)$; `exampleRadius` supplies the exact `HasRadiusBound`
radius across all $T > 0$.
-/

@[expose] public section

namespace Papers.arxiv_1907_11470

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Real Topology

local instance instIsFiniteMeasureRestrictIccPiExample :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) Real.pi)) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

/-! ### Part 1: Nemytskii Sine Nonlinearity $\eta(t, \omega) = t \sin(\omega)$ on $L^2[0,\pi]$ -/

section SineNonlinearity

/-- Square-integrability of $x \mapsto t \sin(\omega(x))$ on $[0, \pi]$ for every $t \in \mathbb{R}$
and $\omega \in L^2([0, \pi], \mathbb{R})$. -/
theorem memLp_exampleSineFun (t : ℝ) (w : DirichletIntervalL2) :
    MemLp (fun x : ℝ ↦ t * Real.sin ((w : ℝ → ℝ) x)) 2 (volume.restrict (Icc 0 Real.pi)) :=
  MemLp.of_bound
    ((Real.continuous_sin.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).const_mul t) |t|
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _))
/-- Nemytskii sine nonlinearity $\eta(t, \omega)(x) = t \sin(\omega(x))$ on
`DirichletIntervalL2` $= L^2([0, \pi], \mathbb{R})$. -/
noncomputable def exampleSineNonlinear (t : ℝ) (w : DirichletIntervalL2) : DirichletIntervalL2 :=
  (memLp_exampleSineFun t w).toLp (fun x ↦ t * Real.sin ((w : ℝ → ℝ) x))
lemma exampleSineNonlinear_def (t : ℝ) (w : DirichletIntervalL2) :
    exampleSineNonlinear t w =
      (memLp_exampleSineFun t w).toLp (fun x ↦ t * Real.sin ((w : ℝ → ℝ) x)) := rfl
/-- Almost-everywhere representative identity for `exampleSineNonlinear t w` on $[0, \pi]$. -/
theorem coeFn_exampleSineNonlinear (t : ℝ) (w : DirichletIntervalL2) :
    (exampleSineNonlinear t w : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 Real.pi)]
      fun x ↦ t * Real.sin ((w : ℝ → ℝ) x) :=
  (memLp_exampleSineFun t w).coeFn_toLp
@[simp, grind =] theorem exampleSineNonlinear_zero_left (w : DirichletIntervalL2) :
    exampleSineNonlinear 0 w = 0 := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_exampleSineNonlinear 0 w,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Icc 0 Real.pi))] with x h₁ h₂
  rw [h₁, h₂, zero_mul, Pi.zero_apply]
@[simp, grind =] theorem exampleSineNonlinear_zero_right (t : ℝ) :
    exampleSineNonlinear t 0 = 0 := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_exampleSineNonlinear t 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Icc 0 Real.pi))] with x h₁ h₂
  rw [h₁, h₂, Pi.zero_apply, Real.sin_zero, mul_zero]
/-- Time-factorization `exampleSineNonlinear t w = t • exampleSineNonlinear 1 w` in
$L^2([0, \pi], \mathbb{R})$. -/
theorem exampleSineNonlinear_eq_smul (t : ℝ) (w : DirichletIntervalL2) :
    exampleSineNonlinear t w = t • exampleSineNonlinear 1 w := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_exampleSineNonlinear t w, Lp.coeFn_smul t (exampleSineNonlinear 1 w),
    coeFn_exampleSineNonlinear 1 w] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, one_mul]
/-- $L^2$ norm bound $\|\eta(t, \omega)\|_{L^2[0,\pi]} \le \sqrt{\pi}\, |t|$ for all
$t \in \mathbb{R}$ and $\omega \in L^2([0, \pi], \mathbb{R})$. -/
theorem norm_exampleSineNonlinear_le (t : ℝ) (w : DirichletIntervalL2) :
    ‖exampleSineNonlinear t w‖ ≤ Real.sqrt Real.pi * |t| := by
  have hsq : ‖exampleSineNonlinear t w‖ ^ 2 ≤ (Real.sqrt Real.pi * |t|) ^ 2 := by
    rw [exampleSineNonlinear_def, MemLp.norm_toLp_sq]
    have hbd : ∀ x : ℝ, ‖t * Real.sin ((w : ℝ → ℝ) x)‖ ^ 2 ≤ |t| ^ 2 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg |t|)
        (by nlinarith [Real.abs_sin_le_one ((w : ℝ → ℝ) x), abs_nonneg (Real.sin ((w : ℝ → ℝ) x))])
    calc (∫ x in Icc 0 Real.pi, ‖t * Real.sin ((w : ℝ → ℝ) x)‖ ^ 2)
        ≤ ∫ _ in Icc 0 Real.pi, |t| ^ 2 :=
          integral_mono ((memLp_exampleSineFun t w).integrable_norm_pow two_ne_zero)
            (integrable_const _) hbd
      _ = Real.pi * |t| ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le Real.pi_pos.le, sub_zero, smul_eq_mul]
      _ = (Real.sqrt Real.pi * |t|) ^ 2 := by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
  rwa [sq_le_sq, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))] at hsq
/-- $L^2$ Lipschitz difference bound
$\|\eta(t, w_1) - \eta(t, w_2)\|_{L^2[0,\pi]} \le |t|\, \|w_1 - w_2\|_{L^2[0,\pi]}$. -/
theorem norm_exampleSineNonlinear_sub_le (t : ℝ) (w₁ w₂ : DirichletIntervalL2) :
    ‖exampleSineNonlinear t w₁ - exampleSineNonlinear t w₂‖ ≤ |t| * ‖w₁ - w₂‖ := by
  let d := exampleSineNonlinear t w₁ - exampleSineNonlinear t w₂
  have hsq : ‖d‖ ^ 2 ≤ (|t| * ‖w₁ - w₂‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq d, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq (w₁ - w₂),
      ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp d).integrable_norm_pow two_ne_zero)
      (((Lp.memLp (w₁ - w₂)).integrable_norm_pow two_ne_zero).const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (exampleSineNonlinear t w₁) (exampleSineNonlinear t w₂),
      coeFn_exampleSineNonlinear t w₁, coeFn_exampleSineNonlinear t w₂,
      Lp.coeFn_sub w₁ w₂] with x hsub h₁ h₂ hw
    change ‖(d : ℝ → ℝ) x‖ ^ 2 ≤ |t| ^ 2 * ‖((w₁ - w₂ : DirichletIntervalL2) : ℝ → ℝ) x‖ ^ 2
    have hpt : ‖(d : ℝ → ℝ) x‖ ≤ |t| * ‖((w₁ - w₂ : DirichletIntervalL2) : ℝ → ℝ) x‖ := by
      rw [hsub, Pi.sub_apply, h₁, h₂, hw, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg t)
    nlinarith [hpt, norm_nonneg ((d : ℝ → ℝ) x),
      mul_nonneg (abs_nonneg t) (norm_nonneg (((w₁ - w₂ : DirichletIntervalL2) : ℝ → ℝ) x))]
  rwa [sq_le_sq, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] at hsq
/-- Global $|t|$-Lipschitz continuity of `exampleSineNonlinear t` on `DirichletIntervalL2`. -/
theorem lipschitzWith_exampleSineNonlinear (t : ℝ) :
    LipschitzWith ‖t‖₊ (exampleSineNonlinear t) :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs] using norm_exampleSineNonlinear_sub_le t w₁ w₂
/-- Carathéodory regularity `(H3)` of `exampleSineNonlinear` on $(0, T] \times L^2([0, \pi])$. -/
theorem isCaratheodoryNonlinear_exampleSineNonlinear (T : ℝ) :
    IsCaratheodoryNonlinear T exampleSineNonlinear :=
  ⟨fun t _ ↦ (lipschitzWith_exampleSineNonlinear t).continuous, fun w ↦
    ((continuous_id.smul (continuous_const (y := exampleSineNonlinear 1 w))).congr
      fun t ↦ (exampleSineNonlinear_eq_smul t w).symm).aestronglyMeasurable⟩
/-- Integrable scalar majorant $m(t) = \sqrt{\pi}\, |t|$ for `exampleSineNonlinear`. -/
noncomputable def exampleMajorant (t : ℝ) : ℝ := Real.sqrt Real.pi * |t|
lemma exampleMajorant_def (t : ℝ) : exampleMajorant t = Real.sqrt Real.pi * |t| := rfl
@[simp, grind =] theorem exampleMajorant_zero : exampleMajorant 0 = 0 := by
  simp [exampleMajorant_def]
/-- Nonnegativity of `exampleMajorant t` for all $t \in \mathbb{R}$. -/
theorem exampleMajorant_nonneg (t : ℝ) : 0 ≤ exampleMajorant t :=
  mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg t)
/-- Closed-form integral $\int_{(0, T]} \sqrt{\pi}\, |s|\,\mathrm{d}s = \frac{\sqrt{\pi}}{2} T^2$
for $0 \le T$. -/
theorem setIntegral_exampleMajorant_Ioc {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Ioc 0 T, exampleMajorant s) = Real.sqrt Real.pi * T ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_congr (g := fun s ↦ Real.sqrt Real.pi * s) fun s hs ↦ by
      rw [uIcc_of_le hT] at hs; rw [exampleMajorant_def, abs_of_nonneg hs.1],
    intervalIntegral.integral_const_mul, integral_id]
  ring
/-- Integrable majorant condition `(H4)` for `exampleSineNonlinear` with majorant
`exampleMajorant` on every weighted ball $B_r^Y((0, T])$. -/
theorem hasMajorantOnWeightedBall_exampleSineNonlinear (γ δ T r : ℝ) :
    HasMajorantOnWeightedBall γ δ T r exampleMajorant exampleSineNonlinear :=
  ⟨(continuous_const.mul continuous_abs : Continuous exampleMajorant).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self,
    .of_forall exampleMajorant_nonneg,
    fun ω _ ↦ .of_forall fun t ↦ norm_exampleSineNonlinear_le t (ω t)⟩
/-- Measure-of-noncompactness linear growth condition `(H6)` for `exampleSineNonlinear` on $(0, T]$
with constant $k = T$ ($0 \le T$). -/
theorem hasMncBound_exampleSineNonlinear {T : ℝ} (hT : 0 ≤ T) :
    HasMncBound T T exampleSineNonlinear := by
  refine ⟨hT, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro D hD
  refine (Metric.hausdorffNoncompactness_image_le_of_lipschitz
    (lipschitzWith_exampleSineNonlinear t) hD).trans ?_
  rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos ht.1]
  exact mul_le_mul_of_nonneg_right ht.2 (Metric.hausdorffNoncompactness_nonneg D)
/-- Weighted Lipschitz condition `(H7)` for `exampleSineNonlinear` across all $1 < \gamma < 2$,
$\delta \ge 0$, $T > 0$, and $r \in \mathbb{R}$, with Lipschitz constant
$k = T^{\gamma + \delta(2 - \gamma) - 1} > 0$. -/
theorem hasWeightedLipschitzOnBall_exampleSineNonlinear {γ δ T : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hT : 0 < T) (r : ℝ) :
    HasWeightedLipschitzOnBall γ δ T r (T ^ (γ + δ * (2 - γ) - 1)) exampleSineNonlinear := by
  have hsin_pos : 0 < γ + δ * (2 - γ) - 1 := by
    simpa only [hilferSinExp_def] using hilferSinExp_pos hγ₁ hγ₂ hδ₀
  refine ⟨Real.rpow_pos_of_pos hT _, fun ω hω v hv t ht ↦ ?_⟩
  have hsub_mem : MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 T (ω - v) := hω.1.sub hv.1
  have hwt := norm_rpow_smul_le_weightedContinuousNorm hsub_mem ht
  rw [sub_zero, Pi.sub_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
    ← hilferWeightedNorm_def] at hwt
  have ht_decomp : t = t ^ (γ + δ * (2 - γ) - 1) * t ^ ((1 - δ) * (2 - γ)) := by
    rw [← Real.rpow_add ht.1, show (γ + δ * (2 - γ) - 1) + (1 - δ) * (2 - γ) = 1 by ring,
      Real.rpow_one]
  calc ‖exampleSineNonlinear t (ω t) - exampleSineNonlinear t (v t)‖
      ≤ |t| * ‖ω t - v t‖ := norm_exampleSineNonlinear_sub_le t (ω t) (v t)
    _ = t ^ (γ + δ * (2 - γ) - 1) * (t ^ ((1 - δ) * (2 - γ)) * ‖ω t - v t‖) := by
        rw [abs_of_pos ht.1]; linear_combination ‖ω t - v t‖ * ht_decomp
    _ ≤ t ^ (γ + δ * (2 - γ) - 1) * hilferWeightedNorm γ δ T (ω - v) :=
        mul_le_mul_of_nonneg_left hwt (Real.rpow_nonneg ht.1.le _)
    _ ≤ T ^ (γ + δ * (2 - γ) - 1) * hilferWeightedNorm γ δ T (ω - v) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 hsin_pos.le)
          (weightedContinuousNorm_nonneg _ _ _ _)
end SineNonlinearity

/-! ### Part 2: Explicit Radius Bound and Semilinear Hilfer FPDE Solvability & Uniqueness -/
section SemilinearExamplePDE
/-- Explicit positive ball radius $r > 0$ on $Y = C_{(1 - \delta)(2 - \gamma)}([0, T];
L^2([0, \pi], \mathbb{R}))$ satisfying `HasRadiusBound` for `exampleMajorant`. -/
noncomputable def exampleRadius (γ δ T M : ℝ) (ω₁ ω₂ : DirichletIntervalL2) : ℝ :=
  max 1 (M * ‖ω₁‖ + M * T / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ +
    M * Real.Gamma (γ + δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) / Real.Gamma γ *
      (Real.sqrt Real.pi * T ^ 2 / 2))
lemma exampleRadius_def (γ δ T M : ℝ) (ω₁ ω₂ : DirichletIntervalL2) :
    exampleRadius γ δ T M ω₁ ω₂ =
      max 1 (M * ‖ω₁‖ + M * T / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ +
        M * Real.Gamma (γ + δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) / Real.Gamma γ *
          (Real.sqrt Real.pi * T ^ 2 / 2)) := rfl
/-- Strict positivity of `exampleRadius γ δ T M ω₁ ω₂`. -/
theorem exampleRadius_pos (γ δ T M : ℝ) (ω₁ ω₂ : DirichletIntervalL2) :
    0 < exampleRadius γ δ T M ω₁ ω₂ :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)
/-- Radius compatibility condition `(H5)` (`HasRadiusBound`) for `exampleRadius` and
`exampleMajorant` whenever $0 \le T$. -/
theorem hasRadiusBound_exampleRadius (γ δ : ℝ) {T : ℝ} (hT : 0 ≤ T) (M : ℝ)
    (ω₁ ω₂ : DirichletIntervalL2) :
    HasRadiusBound γ δ T M (exampleRadius γ δ T M ω₁ ω₂) ω₁ ω₂ exampleMajorant := by
  refine ⟨exampleRadius_pos γ δ T M ω₁ ω₂, ?_⟩
  rw [setIntegral_exampleMajorant_Ioc hT, exampleRadius_def]
  exact le_max_right _ _
/-- Equivalence between `IsSemilinearMildSolution` stated with the spectral sine series
`exampleSineCLM γ δ` and with `associatedSineCLM (exampleCosineCLM γ δ)`. -/
theorem isSemilinearMildSolution_exampleSineCLM_iff {γ δ T : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    {ω₁ ω₂ : DirichletIntervalL2} {η : ℝ → DirichletIntervalL2 → DirichletIntervalL2}
    {ω : ℝ → DirichletIntervalL2} :
    IsSemilinearMildSolution T (exampleCosineCLM γ δ) (exampleSineCLM γ δ)
        (propagatorPCLM γ δ (exampleCosineCLM γ δ)) ω₁ ω₂ η ω ↔
      IsSemilinearMildSolution T (exampleCosineCLM γ δ)
        (associatedSineCLM (exampleCosineCLM γ δ))
        (propagatorPCLM γ δ (exampleCosineCLM γ δ)) ω₁ ω₂ η ω := by
  refine and_congr_right' (and_congr_right' (forall₂_congr fun t ht ↦ ?_))
  rw [associatedSineCLM_exampleCosineCLM hγ₁ hγ₂ hδ₀ ht.1.le]
/-- **Mild-solution existence for the Dirichlet Hilfer fractional PDE** on
$L^2([0, \pi], \mathbb{R})$ with nonlinearity $\eta(t, \omega) = t \sin(\omega)$ via
measure-of-noncompactness fixed-point theory across all $1 < \gamma < 2$, $0 \le \delta \le 1$,
$T > 0$, and initial data $\omega_1, \omega_2 \in L^2([0, \pi], \mathbb{R})$. -/
theorem exists_mildSolution_exampleHilferPDE {γ δ T : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    (ω₁ ω₂ : DirichletIntervalL2) :
    ∃ M > 0, HasCosineGrowthBound γ δ M (exampleCosineCLM γ δ) ∧
      ∃ ω ∈ hilferWeightedBall γ δ T (exampleRadius γ δ T M ω₁ ω₂),
        IsSemilinearMildSolution T (exampleCosineCLM γ δ) (exampleSineCLM γ δ)
          (propagatorPCLM γ δ (exampleCosineCLM γ δ)) ω₁ ω₂ exampleSineNonlinear ω := by
  obtain ⟨M, hM_pos, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
  let r := exampleRadius γ δ T M ω₁ ω₂
  obtain ⟨ω, hω_ball, hω_sol⟩ := exists_semilinearMildSolution_of_mnc hγ₁ hγ₂ hδ₀ hδ₁ hT
    (isFractionalCosineFamily_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁) hH1
    (continuousOn_propagatorPCLM_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁)
    (isCaratheodoryNonlinear_exampleSineNonlinear T)
    (hasMajorantOnWeightedBall_exampleSineNonlinear γ δ T r)
    (hasRadiusBound_exampleRadius γ δ hT.le M ω₁ ω₂)
    (hasMncBound_exampleSineNonlinear hT.le)
  exact ⟨M, hM_pos, hH1, ω, hω_ball,
    (isSemilinearMildSolution_exampleSineCLM_iff hγ₁ hγ₂ hδ₀).mpr hω_sol⟩
/-- **Mild-solution existence and uniqueness for the Dirichlet Hilfer fractional PDE** on
$B_r^Y((0, T])$ in $L^2([0, \pi], \mathbb{R})$ with $\eta(t, \omega) = t \sin(\omega)$ across all
$1 < \gamma < 2$, $0 \le \delta \le 1$, $T > 0$, and $\omega_1, \omega_2 \in L^2([0, \pi])$. -/
theorem existsUnique_mildSolution_exampleHilferPDE {γ δ T : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    (ω₁ ω₂ : DirichletIntervalL2) :
    ∃ M > 0, HasCosineGrowthBound γ δ M (exampleCosineCLM γ δ) ∧
      ∃ ω ∈ hilferWeightedBall γ δ T (exampleRadius γ δ T M ω₁ ω₂),
        IsSemilinearMildSolution T (exampleCosineCLM γ δ) (exampleSineCLM γ δ)
          (propagatorPCLM γ δ (exampleCosineCLM γ δ)) ω₁ ω₂ exampleSineNonlinear ω ∧
        ∀ v ∈ hilferWeightedBall γ δ T (exampleRadius γ δ T M ω₁ ω₂),
          IsSemilinearMildSolution T (exampleCosineCLM γ δ) (exampleSineCLM γ δ)
            (propagatorPCLM γ δ (exampleCosineCLM γ δ)) ω₁ ω₂ exampleSineNonlinear v →
            EqOn v ω (Ioc 0 T) := by
  obtain ⟨M, hM_pos, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
  let r := exampleRadius γ δ T M ω₁ ω₂
  obtain ⟨ω, hω_ball, hω_sol, huniq⟩ := existsUnique_semilinearMildSolution_of_lipschitz
    hγ₁ hγ₂ hδ₀ hδ₁ hT
    (isFractionalCosineFamily_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁) hH1
    (isCaratheodoryNonlinear_exampleSineNonlinear T)
    (hasMajorantOnWeightedBall_exampleSineNonlinear γ δ T r)
    (hasRadiusBound_exampleRadius γ δ hT.le M ω₁ ω₂)
    (hasWeightedLipschitzOnBall_exampleSineNonlinear hγ₁ hγ₂ hδ₀ hT r)
  refine ⟨M, hM_pos, hH1, ω, hω_ball,
    (isSemilinearMildSolution_exampleSineCLM_iff hγ₁ hγ₂ hδ₀).mpr hω_sol, fun v hv hv_sol ↦ ?_⟩
  exact huniq v hv ((isSemilinearMildSolution_exampleSineCLM_iff hγ₁ hγ₂ hδ₀).mp hv_sol)
/-- Global uniqueness of mild solutions to the Dirichlet Hilfer fractional PDE in the full weighted
space `MemHilferWeightedSpace γ δ T` on $(0, T]$. -/
theorem eqOn_of_mildSolution_exampleHilferPDE {γ δ T : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    {ω₁ ω₂ : DirichletIntervalL2} {ω v : ℝ → DirichletIntervalL2}
    (hω_sp : MemHilferWeightedSpace γ δ T ω) (hv_sp : MemHilferWeightedSpace γ δ T v)
    (hω_sol : IsSemilinearMildSolution T (exampleCosineCLM γ δ) (exampleSineCLM γ δ)
      (propagatorPCLM γ δ (exampleCosineCLM γ δ)) ω₁ ω₂ exampleSineNonlinear ω)
    (hv_sol : IsSemilinearMildSolution T (exampleCosineCLM γ δ) (exampleSineCLM γ δ)
      (propagatorPCLM γ δ (exampleCosineCLM γ δ)) ω₁ ω₂ exampleSineNonlinear v) :
    EqOn v ω (Ioc 0 T) := by
  obtain ⟨M, _, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
  let r₀ := exampleRadius γ δ T M ω₁ ω₂
  let R := max r₀ (max (hilferWeightedNorm γ δ T ω) (hilferWeightedNorm γ δ T v))
  have hr₀ := hasRadiusBound_exampleRadius γ δ hT.le M ω₁ ω₂
  have hH5 : HasRadiusBound γ δ T M R ω₁ ω₂ exampleMajorant :=
    ⟨hr₀.1.trans_le (le_max_left _ _), hr₀.2.trans (le_max_left _ _)⟩
  obtain ⟨u, _, _, huniq⟩ := existsUnique_semilinearMildSolution_of_lipschitz hγ₁ hγ₂ hδ₀ hδ₁ hT
    (isFractionalCosineFamily_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁) hH1
    (isCaratheodoryNonlinear_exampleSineNonlinear T)
    (hasMajorantOnWeightedBall_exampleSineNonlinear γ δ T R) hH5
    (hasWeightedLipschitzOnBall_exampleSineNonlinear hγ₁ hγ₂ hδ₀ hT R)
  have hω_u := huniq ω ⟨hω_sp, (le_max_left _ _).trans (le_max_right _ _)⟩
    ((isSemilinearMildSolution_exampleSineCLM_iff hγ₁ hγ₂ hδ₀).mp hω_sol)
  have hv_u := huniq v ⟨hv_sp, (le_max_right _ _).trans (le_max_right _ _)⟩
    ((isSemilinearMildSolution_exampleSineCLM_iff hγ₁ hγ₂ hδ₀).mp hv_sol)
  exact hv_u.trans hω_u.symm
end SemilinearExamplePDE

/-! ### Part 3: Infinite-Dimensionality and Linear / Inhomogeneous Realizations on $L^2[0,\pi]$ -/
section InfiniteDimensionalRealizations
/-- `DirichletIntervalL2` $= L^2([0, \pi], \mathbb{R})$ is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_dirichletIntervalL2 :
    ¬ FiniteDimensional ℝ DirichletIntervalL2 := by
  intro hfin
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ DirichletIntervalL2 := by
    simpa [Cardinal.mk_nat] using orthonormal_piSineL2.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ DirichletIntervalL2)
/-- Every normalized Dirichlet sine eigenmode $e_n$ is non-zero in $L^2([0, \pi], \mathbb{R})$. -/
theorem piSineL2_ne_zero (n : ℕ) : piSineL2 n ≠ 0 := orthonormal_piSineL2.ne_zero n
/-- Iterated-domain membership $e_n \in D(\mathcal{A}^2)$ for every Dirichlet sine mode
`piSineL2 n`. -/
theorem dirichletSecondDerivOp_piSineL2_mem_domain (n : ℕ) :
    dirichletSecondDerivOp ⟨piSineL2 n, piSineL2_mem_dirichletSecondDerivOp n⟩ ∈
      dirichletSecondDerivOp.domain := by
  rw [dirichletSecondDerivOp_piSineL2]
  exact Submodule.smul_mem _ _ (piSineL2_mem_dirichletSecondDerivOp n)
private lemma linearPMap_mem_and_apply_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B₁ B₂ : E →ₗ.[ℝ] E} (hB : B₁ = B₂) {v w : E}
    (hv : v ∈ B₂.domain) (hw : B₂ ⟨v, hv⟩ = w) :
    ∃ hv₁ : v ∈ B₁.domain, B₁ ⟨v, hv₁⟩ = w := by subst hB; exact ⟨hv, hw⟩
private lemma exists_mem_Ioo_ne_zero_of_tendsto_hilferCompanionIntegral
    {γ δ T : ℝ} {x : DirichletIntervalL2} {ω : ℝ → DirichletIntervalL2}
    (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) (hT : 0 < T) (hx : x ≠ 0)
    (hlim : Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x)) :
    ∃ t ∈ Ioo 0 T, ω t ≠ 0 := by
  by_contra! hzero
  have hcomp_zero : ∀ t ∈ Ioo 0 T, hilferCompanionIntegral γ δ ω t = 0 := fun t ht ↦ by
    rcases hδ₁.eq_or_lt with rfl | hδ_lt
    · rw [hilferCompanionIntegral_one_right, hzero t ht]
    · rw [hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt, riemannLiouvilleIntegral_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [hzero s ⟨hs.1, hs.2.trans ht.2⟩, smul_zero]
  have hlim0 : Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT hT) fun t ht ↦
      (hcomp_zero t ht).symm)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hx (tendsto_nhds_unique hlim hlim0)
/-- Non-zero infinite-dimensional homogeneous strong solution trajectory
$t \mapsto C_{\gamma, \delta}(t) e_n$ on $L^2([0, \pi], \mathbb{R})$ for every mode $n \in
\mathbb{N}$, $1 < \gamma < 2$, and $0 \le \delta \le 1$. -/
theorem isHomogeneousStrongSolution_exampleCosineCLM_piSineL2 {γ δ : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    IsHomogeneousStrongSolution γ δ dirichletSecondDerivOp (piSineL2 n)
      (fun t ↦ exampleCosineCLM γ δ t (piSineL2 n)) ∧
    ∃ t > 0, exampleCosineCLM γ δ t (piSineL2 n) ≠ 0 := by
  have hgen := fractionalCosineGenerator_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁
  obtain ⟨hx, hAx_eq⟩ := linearPMap_mem_and_apply_of_eq hgen
    (piSineL2_mem_dirichletSecondDerivOp n) (dirichletSecondDerivOp_piSineL2 n)
  have hAx : fractionalCosineGenerator γ δ (exampleCosineCLM γ δ) ⟨piSineL2 n, hx⟩ ∈
      (fractionalCosineGenerator γ δ (exampleCosineCLM γ δ)).domain := by
    rw [hAx_eq]; exact Submodule.smul_mem _ _ hx
  have hsol : IsHomogeneousStrongSolution γ δ dirichletSecondDerivOp (piSineL2 n)
      (fun t ↦ exampleCosineCLM γ δ t (piSineL2 n)) :=
    hgen ▸ isHomogeneousStrongSolution_cosine_of_mem_domain_sq hγ₁ hγ₂ hδ₀ hδ₁
      (isFractionalCosineFamily_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁) hx hAx
  obtain ⟨t, ht, hne⟩ := exists_mem_Ioo_ne_zero_of_tendsto_hilferCompanionIntegral
    hγ₂ hδ₁ zero_lt_one (piSineL2_ne_zero n) hsol.2.2.2.2.1
  exact ⟨hsol, t, ht.1, hne⟩
/-- Exponential Laplace admissibility `HasExpCosineBound 0 M (exampleCosineCLM γ δ)` deduced from
`HasCosineGrowthBound γ δ M (exampleCosineCLM γ δ)` for $\gamma < 2$ and $\delta \le 1$. -/
theorem hasExpCosineBound_exampleCosineCLM {γ δ M : ℝ} (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1)
    (hH1 : HasCosineGrowthBound γ δ M (exampleCosineCLM γ δ)) :
    HasExpCosineBound 0 M (exampleCosineCLM γ δ) := by
  refine ⟨hH1.pos, fun t ht ↦ ?_⟩
  have hrpow : t ^ (γ + δ * (2 - γ) - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht (hilferCosExp_nonpos hγ₂ hδ₁)
  calc ‖exampleCosineCLM γ δ t‖
      ≤ M * t ^ (γ + δ * (2 - γ) - 2) := hH1.norm_le (zero_lt_one.trans_le ht)
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hrpow hH1.pos.le
    _ = M * Real.exp (0 * t) := by simp
/-- Infinite-dimensional Laplace resolvent representation for `dirichletSecondDerivOp` at every
$\lambda > 0$ using canonical `LinearPMap.IsResolventAt` and `LinearPMap.resolvent`, together with
non-vanishing on the fundamental mode `piSineL2 0`. -/
theorem resolvent_dirichletSecondDerivOp_eq_opLaplaceCLM {γ δ lam : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hlam : 0 < lam) :
    dirichletSecondDerivOp.IsResolventAt (lam ^ γ)
      (lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM (exampleCosineCLM γ δ) lam) ∧
    dirichletSecondDerivOp.resolvent (lam ^ γ) =
      lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM (exampleCosineCLM γ δ) lam ∧
    opLaplaceCLM (exampleCosineCLM γ δ) lam (piSineL2 0) ≠ 0 := by
  obtain ⟨M, _, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
  have hC := isFractionalCosineFamily_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁
  have hInt := integrableOn_exp_smul_cosine hγ₁ hγ₂ hδ₀ hC
    (hasExpCosineBound_exampleCosineCLM hγ₂ hδ₁ hH1) (by simpa using hlam)
  have hisRes := isResolventAt_opLaplaceCLM hγ₁ hγ₂ hδ₀ hC hlam hInt
  rw [fractionalCosineGenerator_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁] at hisRes
  refine ⟨hisRes, LinearPMap.resolvent_eq_of_isResolventAt hisRes, fun hzero ↦ ?_⟩
  have heq := hisRes.smul_sub_apply (piSineL2 0)
  have hsub_zero : (⟨(lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM (exampleCosineCLM γ δ) lam)
      (piSineL2 0), hisRes.mem_domain (piSineL2 0)⟩ : dirichletSecondDerivOp.domain) = 0 := by
    ext; simp [hzero]
  rw [hsub_zero, dirichletSecondDerivOp.map_zero, sub_zero, smul_apply, hzero,
    smul_zero, smul_zero] at heq
  exact piSineL2_ne_zero 0 heq.symm
/-- Agreement of `associatedSineFamilyVal (exampleCosineCLM γ δ) t` with `exampleSineCLM γ δ t`
for every $t \in \mathbb{R}$. -/
theorem associatedSineFamilyVal_exampleCosineCLM {γ δ : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (t : ℝ) (y : DirichletIntervalL2) :
    associatedSineFamilyVal (exampleCosineCLM γ δ) t y = exampleSineCLM γ δ t y := by
  rcases le_or_gt t 0 with ht | ht
  · rw [associatedSineFamilyVal_def, Ioc_eq_empty (not_lt.mpr ht), Measure.restrict_empty,
      integral_zero_measure, exampleSineCLM_of_nonpos γ δ ht, zero_apply]
  · obtain ⟨M, _, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
    have hcont : ∀ x : DirichletIntervalL2, ContinuousOn (fun s ↦ exampleCosineCLM γ δ s x)
        (Ioi 0) := fun x ↦ (isHilferSolutionOperator_exampleCosineCLM hγ₁ hγ₂ hδ₀).1 x
    rw [← associatedSineCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 ht y,
      associatedSineCLM_exampleCosineCLM hγ₁ hγ₂ hδ₀ ht.le]
/-- Two-datum homogeneous mild solution $t \mapsto C_{\gamma, \delta}(t) x +
S_{\gamma, \delta}(t) y$ on $L^2([0, \pi], \mathbb{R})$ for all $x, y \in L^2([0, \pi])$. -/
theorem isTwoTermMildSolution_exampleCosine_add_sine {γ δ : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (x y : DirichletIntervalL2) :
    IsTwoTermMildSolution γ δ dirichletSecondDerivOp x y
      (fun t ↦ exampleCosineCLM γ δ t x + exampleSineCLM γ δ t y) := by
  have hsol := isTwoTermMildSolution_cosine_add_sine hγ₁ hγ₂ hδ₀
    (isFractionalCosineFamily_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁) x y
  rw [fractionalCosineGenerator_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁] at hsol
  simpa only [associatedSineFamilyVal_exampleCosineCLM hγ₁ hγ₂ hδ₀] using hsol
/-- Non-zero infinite-dimensional two-datum mild solution trajectory on $L^2([0, \pi], \mathbb{R})$
for the orthogonal Dirichlet modes $(e_0, e_1)$. -/
theorem isTwoTermMildSolution_exampleCosine_add_sine_piSineL2 {γ δ : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsTwoTermMildSolution γ δ dirichletSecondDerivOp (piSineL2 0) (piSineL2 1)
      (fun t ↦ exampleCosineCLM γ δ t (piSineL2 0) + exampleSineCLM γ δ t (piSineL2 1)) ∧
    ∃ t > 0, exampleCosineCLM γ δ t (piSineL2 0) + exampleSineCLM γ δ t (piSineL2 1) ≠ 0 := by
  refine ⟨isTwoTermMildSolution_exampleCosine_add_sine hγ₁ hγ₂ hδ₀ hδ₁ (piSineL2 0) (piSineL2 1),
    ?_⟩
  obtain ⟨_, t, ht_pos, hne⟩ :=
    isHomogeneousStrongSolution_exampleCosineCLM_piSineL2 hγ₁ hγ₂ hδ₀ hδ₁ 0
  refine ⟨t, ht_pos, fun hsum ↦ hne ?_⟩
  refine piSineBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hcoord : piSineBasis.repr
        (exampleCosineCLM γ δ t (piSineL2 0) + exampleSineCLM γ δ t (piSineL2 1)) 0 = 0 := by
      rw [hsum, piSineBasis_repr_apply, inner_zero_right]
    rwa [map_add, lp.coeFn_add, Pi.add_apply,
      piSineBasis_repr_exampleSineCLM hγ₁ hγ₂ ht_pos (piSineL2 1) 0,
      piSineBasis_repr_apply (piSineL2 1) 0,
      orthonormal_piSineL2.2 zero_ne_one, mul_zero, add_zero] at hcoord
  · rw [piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ ht_pos (piSineL2 0) n,
      piSineBasis_repr_apply (piSineL2 0) n,
      orthonormal_piSineL2.2 hn0, mul_zero]
/-- Companion-integrated fundamental-mode forcing
$\eta_{\gamma, \delta}(t) = \widetilde{I}_{0^+}^{\delta(2 - \gamma)} (s \mapsto e_0)(t)$ on
$L^2([0, \pi], \mathbb{R})$. -/
noncomputable def exampleStrongForcing (γ δ : ℝ) : ℝ → DirichletIntervalL2 :=
  unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 (fun _ ↦ piSineL2 0)
lemma exampleStrongForcing_def (γ δ : ℝ) :
    exampleStrongForcing γ δ =
      unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 (fun _ ↦ piSineL2 0) := rfl
/-- Non-zero infinite-dimensional classical inhomogeneous strong solution on $(0, T]$ in
$L^2([0, \pi], \mathbb{R})$ with non-zero initial data $(e_0, e_1)$ and forcing
`exampleStrongForcing γ δ`. -/
theorem isInhomogeneousStrongSolution_exampleLinearSol {γ δ T : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T) :
    IsInhomogeneousStrongSolution γ δ T dirichletSecondDerivOp (piSineL2 0) (piSineL2 1)
      (exampleStrongForcing γ δ)
      (inhomogeneousLinearSol γ δ (exampleCosineCLM γ δ) (piSineL2 0) (piSineL2 1)
        (exampleStrongForcing γ δ)) ∧
    ∃ t ∈ Ioo 0 T,
      inhomogeneousLinearSol γ δ (exampleCosineCLM γ δ) (piSineL2 0) (piSineL2 1)
        (exampleStrongForcing γ δ) t ≠ 0 := by
  have hgen := fractionalCosineGenerator_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁
  obtain ⟨hx, hAx_eq⟩ := linearPMap_mem_and_apply_of_eq hgen
    (piSineL2_mem_dirichletSecondDerivOp 0) (dirichletSecondDerivOp_piSineL2 0)
  have hAx : fractionalCosineGenerator γ δ (exampleCosineCLM γ δ) ⟨piSineL2 0, hx⟩ ∈
      (fractionalCosineGenerator γ δ (exampleCosineCLM γ δ)).domain := by
    rw [hAx_eq]; exact Submodule.smul_mem _ _ hx
  obtain ⟨hy, _⟩ := linearPMap_mem_and_apply_of_eq hgen
    (piSineL2_mem_dirichletSecondDerivOp 1) (dirichletSecondDerivOp_piSineL2 1)
  have hsol : IsInhomogeneousStrongSolution γ δ T dirichletSecondDerivOp (piSineL2 0) (piSineL2 1)
      (exampleStrongForcing γ δ)
      (inhomogeneousLinearSol γ δ (exampleCosineCLM γ δ) (piSineL2 0) (piSineL2 1)
        (exampleStrongForcing γ δ)) :=
    hgen ▸ isInhomogeneousStrongSolution_inhomogeneousLinearSol hγ₁ hγ₂ hδ₀ hδ₁
      (isFractionalCosineFamily_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁) hT hx hAx hy
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      continuousOn_const (fun _ _ ↦ ⟨hx, hAx_eq⟩) rfl
  exact ⟨hsol, exists_mem_Ioo_ne_zero_of_tendsto_hilferCompanionIntegral
    hγ₂ hδ₁ hT (piSineL2_ne_zero 0) hsol.2.2.2.1⟩

end InfiniteDimensionalRealizations

end Papers.arxiv_1907_11470
