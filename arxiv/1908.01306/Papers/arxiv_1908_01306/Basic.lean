module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Motamedinezhad, Rahim Kargar, "A note
   on the paper "Tang et al. [Bull Iran Math Soc (2019) doi:10.1007/s41980-019-00262-y]"",
   arXiv:1908.01306, https://arxiv.org/abs/1908.01306. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Cosine-Starlike Classes and Basic Analytic Properties (`arXiv:1908.01306`)

Formalizes the foundational definitions and structural observations of Motamedinezhad and Kargar's
note on cosine-starlike functions:

- Tang et al.'s class $\mathcal{S}^*_c$ (`tangCosStarlike`) of normalized analytic functions with
  $z g'(z) / g(z) \prec 1 + \cos z$, its emptiness (`not_tangCosStarlike`,
  `tangCosStarlike_eq_empty`), and the vacuity of Tang et al.'s Theorem A
  (`theoremA_tang_vacuous`).
- Motamedinezhad and Kargar's corrected class $\mathbf{S}^*_c$ (`cosStarlike`) with
  $z g'(z) / g(z) \prec \cos z$, Carathéodory positivity of $\cos$ on the unit disc
  (`re_cos_pos_of_mem_ball`, `cos_ne_zero_of_mem_ball`, `isNormalizedCaratheodory_cos`), and
  starlikeness/univalence consequences (`cosStarlike.isStarlikeOfOrder_zero`,
  `cosStarlike.isSchlicht`, `cosStarlike.deriv_ne_zero`, `cosStarlike.dslope_ne_zero`,
  `cosStarlike_id`).
- An explicit non-identity witness `cosStarlikeWitness` in `cosStarlike` via the entire
  antiderivative `cosIntegralAntideriv` of $(\cos z - 1)/z$, proving
  `cosStarlike_cosStarlikeWitness` and `not_eqOn_cosStarlikeWitness_id`.
- Non-univalence of $\cos$ on the open unit disc (`not_injOn_cos_ball`).

## Main declarations

- `tangCosStarlike`, `tangCosStarlike_def`, `tangCosStarlike_iff`, `not_tangCosStarlike`,
  `tangCosStarlike_eq_empty`, `theoremA_tang_vacuous`.
- `cosStarlike`, `cosStarlike_def`, `cosStarlike_iff`, `re_cos_pos_of_mem_ball`,
  `cos_ne_zero_of_mem_ball`, `isNormalizedCaratheodory_cos`.
- `cosStarlike.isNormalizedAnalytic`, `cosStarlike.isSubordinate`,
  `cosStarlike.isStarlikeOfOrder_zero`, `cosStarlike.isSchlicht`, `cosStarlike.deriv_ne_zero`,
  `cosStarlike.dslope_ne_zero`, `cosStarlike_id`.
- `cosIntegralAntideriv`, `cosIntegralAntideriv_def`, `cosIntegralAntideriv_zero`,
  `differentiable_cosIntegralAntideriv`, `mul_deriv_cosIntegralAntideriv`.
- `cosStarlikeWitness`, `cosStarlikeWitness_def`, `cosStarlikeWitness_apply`,
  `cosStarlikeWitness_zero`, `differentiable_cosStarlikeWitness`,
  `deriv_cosStarlikeWitness_zero`, `isNormalizedAnalytic_cosStarlikeWitness`,
  `dslope_cosStarlikeWitness_zero`, `logDerivNormalized_cosStarlikeWitness`,
  `cosStarlike_cosStarlikeWitness`, `not_eqOn_cosStarlikeWitness_id`.
- `not_injOn_cos_ball`.

## Source correspondence

In `Tang-MMM-RK.tex` (`arXiv:1908.01306`):

- Section 1, definition of $\mathcal{S}^*_c$, Theorem A, and emptiness remark:
  `tangCosStarlike`, `not_tangCosStarlike`, `tangCosStarlike_eq_empty`, `theoremA_tang_vacuous`.
- Section 2, Definition 2.1 ($\mathbf{S}^*_c$), univalence remark, and identity witness:
  `cosStarlike`, `re_cos_pos_of_mem_ball`, `cos_ne_zero_of_mem_ball`,
  `isNormalizedCaratheodory_cos`, `cosStarlike.isStarlikeOfOrder_zero`, `cosStarlike.isSchlicht`,
  `cosStarlike.deriv_ne_zero`, `cosStarlike.dslope_ne_zero`, `cosStarlike_id`,
  `cosIntegralAntideriv`, `cosStarlikeWitness`, `cosStarlike_cosStarlikeWitness`,
  `not_eqOn_cosStarlikeWitness_id`, `not_injOn_cos_ball`.

## Formalization Notes

Motamedinezhad and Kargar remark after Definition 2.1 that $\cos z$ is univalent in $\Delta$; in
fact $\cos$ is even ($\cos(-1/2) = \cos(1/2)$) and fails injectivity on $\Delta$, formalized in
`not_injOn_cos_ball`. Subordination $z g'(z)/g(z) \prec \cos z$ and the Carathéodory positivity of
$\cos$ on $\Delta$ (`isNormalizedCaratheodory_cos`) remain valid without univalence of $\cos$.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_1908_01306

/-! ### Tang et al.'s candidate class $\mathcal{S}^*_c$ and vacuity -/

section TangClass

/-- Tang et al.'s candidate cosine-starlike class $\mathcal{S}^*_c$: functions `g` in
`Complex.IsMaMindaStarlike (fun z ↦ 1 + Complex.cos z)`. -/
def tangCosStarlike (g : ℂ → ℂ) : Prop :=
  Complex.IsMaMindaStarlike (fun z ↦ 1 + Complex.cos z) g

/-- Definitional characterization of `tangCosStarlike`. -/
theorem tangCosStarlike_def {g : ℂ → ℂ} :
    tangCosStarlike g ↔ Complex.IsMaMindaStarlike (fun z ↦ 1 + Complex.cos z) g := Iff.rfl

/-- Simp characterization of `tangCosStarlike`. -/
@[simp, grind =]
theorem tangCosStarlike_iff {g : ℂ → ℂ} :
    tangCosStarlike g ↔ Complex.IsMaMindaStarlike (fun z ↦ 1 + Complex.cos z) g := Iff.rfl

/-- Tang et al.'s class `tangCosStarlike` is empty: for every `g : ℂ → ℂ`,
`Complex.logDerivNormalized g 0 = 1`, whereas subordination to `z ↦ 1 + Complex.cos z` forces
`Complex.logDerivNormalized g 0 = 1 + Complex.cos (ω 0) = 2` since `ω 0 = 0`. -/
theorem not_tangCosStarlike (g : ℂ → ℂ) : ¬ tangCosStarlike g := by
  intro hg
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (tangCosStarlike_iff.mp hg).isSubordinate
  have h0 := heq (Metric.mem_ball_self one_pos)
  rw [Complex.logDerivNormalized_zero, Function.comp_apply, hω.map_zero, Complex.cos_zero] at h0
  norm_num at h0

/-- The set of all functions belonging to `tangCosStarlike` is empty. -/
theorem tangCosStarlike_eq_empty : {g : ℂ → ℂ | tangCosStarlike g} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_tangCosStarlike

/-- Tang et al.'s majorization claim for `tangCosStarlike` holds vacuously because
`tangCosStarlike` has no inhabitants (`not_tangCosStarlike`). -/
theorem theoremA_tang_vacuous {f g : ℂ → ℂ} :
    Complex.IsNormalizedAnalytic f →
    tangCosStarlike g →
    (∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) ∧
      Set.EqOn f (fun z ↦ ψ z * g z) (Metric.ball 0 1)) →
    ∀ {r₀ : ℝ}, 0 < r₀ → (1 - r₀ ^ 2) * (1 - Real.cosh r₀) - 2 * r₀ = 0 →
    (∀ r : ℝ, 0 < r → (1 - r ^ 2) * (1 - Real.cosh r) - 2 * r = 0 → r₀ ≤ r) →
    ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → ‖z‖ ≤ r₀ →
    ‖deriv f z‖ ≤ ‖deriv g z‖ :=
  fun _ hg _ _ _ _ _ _ _ ↦ False.elim (not_tangCosStarlike g hg)

end TangClass

/-! ### Motamedinezhad–Kargar class $\mathbf{S}^*_c$ and Carathéodory positivity of $\cos$ -/

section CosStarlike

/-- Motamedinezhad and Kargar's corrected cosine-starlike class $\mathbf{S}^*_c$: functions `g`
in `Complex.IsMaMindaStarlike Complex.cos`. -/
def cosStarlike (g : ℂ → ℂ) : Prop :=
  Complex.IsMaMindaStarlike Complex.cos g

/-- Definitional characterization of `cosStarlike`. -/
theorem cosStarlike_def {g : ℂ → ℂ} :
    cosStarlike g ↔ Complex.IsMaMindaStarlike Complex.cos g := Iff.rfl

/-- Simp characterization of `cosStarlike`. -/
@[simp, grind =]
theorem cosStarlike_iff {g : ℂ → ℂ} :
    cosStarlike g ↔ Complex.IsMaMindaStarlike Complex.cos g := Iff.rfl

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, the complex cosine has strictly positive real part. -/
theorem re_cos_pos_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (Complex.cos z).re := by
  have hz_le : |z.re| ≤ 1 :=
    (Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.mp hz).le
  have hcos_pos : 0 < Real.cos z.re := Real.cos_pos_of_le_one hz_le
  have hcosh_pos : 0 < Real.cosh z.im := Real.cosh_pos z.im
  have hre : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    rw [Complex.cos_eq]
    simp [Complex.cos_ofReal_re]
  rw [hre]
  exact mul_pos hcos_pos hcosh_pos

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `Complex.cos z ≠ 0`. -/
theorem cos_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.cos z ≠ 0 :=
  fun h0 ↦ by simpa [h0] using re_cos_pos_of_mem_ball hz

/-- `Complex.cos` belongs to the normalized Carathéodory class
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_cos : Complex.IsNormalizedCaratheodory Complex.cos := by
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  exact ⟨⟨Complex.differentiable_cos.differentiableOn,
    fun _ hz ↦ (re_cos_pos_of_mem_ball hz).le⟩, Complex.cos_zero⟩

/-- Every function in `cosStarlike` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem cosStarlike.isNormalizedAnalytic {g : ℂ → ℂ} (hg : cosStarlike g) :
    Complex.IsNormalizedAnalytic g :=
  (cosStarlike_iff.mp hg).isNormalizedAnalytic

/-- Every function in `cosStarlike` satisfies
`Complex.IsSubordinate (Complex.logDerivNormalized g) Complex.cos`. -/
theorem cosStarlike.isSubordinate {g : ℂ → ℂ} (hg : cosStarlike g) :
    Complex.IsSubordinate (Complex.logDerivNormalized g) Complex.cos :=
  (cosStarlike_iff.mp hg).isSubordinate

/-- Every function in `cosStarlike` is starlike of order `0`. -/
theorem cosStarlike.isStarlikeOfOrder_zero {g : ℂ → ℂ} (hg : cosStarlike g) :
    Complex.IsStarlikeOfOrder 0 g :=
  (cosStarlike_iff.mp hg).isStarlikeOfOrder_zero isNormalizedCaratheodory_cos

/-- Every function in `cosStarlike` belongs to `Complex.IsSchlicht`. -/
theorem cosStarlike.isSchlicht {g : ℂ → ℂ} (hg : cosStarlike g) : Complex.IsSchlicht g :=
  (cosStarlike_iff.mp hg).isSchlicht isNormalizedCaratheodory_cos

/-- Every function in `cosStarlike` has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem cosStarlike.deriv_ne_zero {g : ℂ → ℂ} (hg : cosStarlike g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv g z ≠ 0 :=
  (cosStarlike_iff.mp hg).deriv_ne_zero isNormalizedCaratheodory_cos hz

/-- Every function in `cosStarlike` has nonvanishing difference quotient `dslope g 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem cosStarlike.dslope_ne_zero {g : ℂ → ℂ} (hg : cosStarlike g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope g 0 z ≠ 0 :=
  (cosStarlike_iff.mp hg).dslope_ne_zero hz

/-- The identity map belongs to `cosStarlike`. -/
theorem cosStarlike_id : cosStarlike id :=
  Complex.isMaMindaStarlike_id_of_map_zero_eq_one Complex.cos_zero

end CosStarlike

/-! ### Explicit non-identity witness in $\mathbf{S}^*_c$ -/

section NonIdentityWitness

private noncomputable def cosAntiderivCoeff (k : ℕ) : ℂ :=
  if Even k ∧ k ≠ 0 then (-1 : ℂ) ^ (k / 2) / ((k : ℂ) * (k.factorial : ℂ)) else 0

private lemma cosAntiderivCoeff_two_mul_add_two (n : ℕ) :
    cosAntiderivCoeff (2 * n + 2) =
      (-1 : ℂ) ^ (n + 1) / (((2 * n + 2 : ℕ) : ℂ) * ((2 * n + 2).factorial : ℂ)) := by
  have hev : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have hdiv : (2 * n + 2) / 2 = n + 1 := by omega
  simp [cosAntiderivCoeff, hev, hdiv]

private lemma cosAntiderivCoeff_eq_zero_of_notMem_range {k : ℕ}
    (hk : k ∉ Set.range (fun n : ℕ ↦ 2 * n + 2)) : cosAntiderivCoeff k = 0 := by
  rw [cosAntiderivCoeff]
  split_ifs with h
  · exfalso
    obtain ⟨m, hm⟩ := h.1
    have hm0 : m ≠ 0 := by
      intro h0
      subst h0
      exact h.2 (by omega)
    refine hk ⟨m - 1, ?_⟩
    dsimp only
    omega
  · rfl

private lemma radius_cosAntiderivCoeff :
    (FormalMultilinearSeries.ofScalars ℂ cosAntiderivCoeff).radius = ⊤ := by
  refine eq_top_iff.mpr ((NormedSpace.expSeries_radius_eq_top ℂ ℂ).symm.trans_le ?_)
  refine FormalMultilinearSeries.radius_le_of_le fun k ↦ ?_
  rw [NormedSpace.expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm,
    FormalMultilinearSeries.ofScalars_norm, norm_inv, RCLike.norm_natCast]
  rw [cosAntiderivCoeff]
  split_ifs with hk
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk.2
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, RCLike.norm_natCast,
      RCLike.norm_natCast, one_div, inv_le_inv₀ (mul_pos (by linarith) hfac) hfac]
    exact le_mul_of_one_le_left hfac.le hk1
  · simp

/-- Entire antiderivative of $(\cos z - 1)/z$ vanishing at `0`:
`∑' n, ((-1)^(n+1) / ((2*n+2) * (2*n+2)!)) * z^(2*n+2)`. -/
noncomputable def cosIntegralAntideriv (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((-1 : ℂ) ^ (n + 1) /
    (((2 * n + 2 : ℕ) : ℂ) * ((2 * n + 2).factorial : ℂ))) * z ^ (2 * n + 2)

/-- Definitional formula for `cosIntegralAntideriv`. -/
theorem cosIntegralAntideriv_def :
    cosIntegralAntideriv = fun z ↦ ∑' n : ℕ, ((-1 : ℂ) ^ (n + 1) /
      (((2 * n + 2 : ℕ) : ℂ) * ((2 * n + 2).factorial : ℂ))) * z ^ (2 * n + 2) := by
  ext z
  rw [cosIntegralAntideriv]

/-- `cosIntegralAntideriv` vanishes at `0`. -/
@[simp]
theorem cosIntegralAntideriv_zero : cosIntegralAntideriv 0 = 0 := by
  simp [cosIntegralAntideriv]

private lemma cosIntegralAntideriv_eq_ofScalarsSum (z : ℂ) :
    cosIntegralAntideriv z =
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) cosAntiderivCoeff z := by
  let p := FormalMultilinearSeries.ofScalars ℂ cosAntiderivCoeff
  have hz : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [radius_cosAntiderivCoeff, Metric.mem_eball]
    exact edist_lt_top z 0
  have hsum : HasSum (fun k : ℕ ↦ cosAntiderivCoeff k * z ^ k)
      (FormalMultilinearSeries.ofScalarsSum (E := ℂ) cosAntiderivCoeff z) := by
    refine (p.hasSum hz).congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 2) :=
    fun a b (h : 2 * a + 2 = 2 * b + 2) ↦ by omega
  have hsub : HasSum (fun n : ℕ ↦ cosAntiderivCoeff (2 * n + 2) * z ^ (2 * n + 2))
      (FormalMultilinearSeries.ofScalarsSum (E := ℂ) cosAntiderivCoeff z) :=
    (hinj.hasSum_iff fun k hk ↦ by
      rw [cosAntiderivCoeff_eq_zero_of_notMem_range hk, zero_mul]).mpr hsum
  have heq : cosIntegralAntideriv z =
      ∑' n : ℕ, cosAntiderivCoeff (2 * n + 2) * z ^ (2 * n + 2) := by
    rw [cosIntegralAntideriv]
    congr 1 with n
    rw [cosAntiderivCoeff_two_mul_add_two]
  rw [heq, hsub.tsum_eq]

private lemma hasFPowerSeriesOnBall_cosIntegralAntideriv :
    HasFPowerSeriesOnBall cosIntegralAntideriv
      (FormalMultilinearSeries.ofScalars ℂ cosAntiderivCoeff) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ cosAntiderivCoeff
  have hp : HasFPowerSeriesOnBall
      (FormalMultilinearSeries.ofScalarsSum (E := ℂ) cosAntiderivCoeff) p 0 ⊤ :=
    radius_cosAntiderivCoeff ▸
      p.hasFPowerSeriesOnBall (radius_cosAntiderivCoeff ▸ WithTop.top_pos)
  exact hp.congr fun z _ ↦ (cosIntegralAntideriv_eq_ofScalarsSum z).symm

/-- `cosIntegralAntideriv` is entire (complex differentiable everywhere on `ℂ`). -/
theorem differentiable_cosIntegralAntideriv : Differentiable ℂ cosIntegralAntideriv :=
  fun z ↦ (hasFPowerSeriesOnBall_cosIntegralAntideriv.analyticAt_of_mem
    (Metric.mem_eball.mpr (edist_lt_top z 0))).differentiableAt

/-- Differential identity `z * deriv cosIntegralAntideriv z = Complex.cos z - 1` for all
`z : ℂ`. -/
theorem mul_deriv_cosIntegralAntideriv (z : ℂ) :
    z * deriv cosIntegralAntideriv z = Complex.cos z - 1 := by
  have hd_eq : deriv cosIntegralAntideriv z =
      ∑' k : ℕ, (k : ℂ) * cosAntiderivCoeff k * z ^ (k - 1) := by
    have h := hasFPowerSeriesOnBall_cosIntegralAntideriv.iteratedDeriv_eq_tsum_descFactorial_mul_pow
      (y := z) (by simp) 1
    rw [iteratedDeriv_one] at h
    simpa [Nat.descFactorial_one] using h
  let R : ℝ := max 1 ‖z‖
  have hR1 : 1 ≤ R := le_max_left 1 ‖z‖
  have hRz : ‖z‖ ≤ R := le_max_right 1 ‖z‖
  have hsumm : Summable (fun k : ℕ ↦ (k : ℂ) * cosAntiderivCoeff k * z ^ (k - 1)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • R ^ k)
      (NormedSpace.expSeries_summable' R) fun k ↦ ?_
    rw [smul_eq_mul, norm_mul, norm_mul, norm_pow]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hpow : ‖z‖ ^ (k - 1) ≤ R ^ k :=
        (pow_le_pow_left₀ (norm_nonneg z) hRz (k - 1)).trans
          (pow_le_pow_right₀ hR1 (Nat.sub_le k 1))
      have hcoeff : ‖(k : ℂ)‖ * ‖cosAntiderivCoeff k‖ ≤ (k.factorial : ℝ)⁻¹ := by
        rw [cosAntiderivCoeff]
        split_ifs with hev
        · have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
          rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul,
            RCLike.norm_natCast, RCLike.norm_natCast, div_eq_mul_inv, mul_inv, one_mul]
          have hmul : (k : ℝ) * ((k : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) = (k.factorial : ℝ)⁻¹ := by
            rw [← mul_assoc, mul_inv_cancel₀ hkr, one_mul]
          rw [hmul]
        · simp
      exact mul_le_mul hcoeff hpow (pow_nonneg (norm_nonneg z) _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hhas : HasSum (fun k : ℕ ↦ z * ((k : ℂ) * cosAntiderivCoeff k * z ^ (k - 1)))
      (z * deriv cosIntegralAntideriv z) := by
    rw [hd_eq]
    exact hsumm.hasSum.mul_left z
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 2) :=
    fun a b (h : 2 * a + 2 = 2 * b + 2) ↦ by omega
  have hhas_sub : HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ (n + 1) * z ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℂ))
      (z * deriv cosIntegralAntideriv z) := by
    have hhas' : HasSum (fun k : ℕ ↦ (k : ℂ) * cosAntiderivCoeff k * z ^ k)
        (z * deriv cosIntegralAntideriv z) := by
      refine hhas.congr_fun fun k ↦ ?_
      rcases k with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hhas_comp := (hinj.hasSum_iff fun k hk ↦ by
      rw [cosAntiderivCoeff_eq_zero_of_notMem_range hk, mul_zero, zero_mul]).mpr hhas'
    refine hhas_comp.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [cosAntiderivCoeff_two_mul_add_two]
    have hne : (((2 * n + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 2 * n + 2 = 2 * (n + 1) by omega] at hne ⊢
    field_simp [hne]
  have hcos_sub : HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ (n + 1) * z ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℂ))
      (Complex.cos z - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_cos z)
    simpa [Finset.sum_range_one, mul_add] using h
  exact hhas_sub.unique hcos_sub

/-- Explicit non-identity witness in `cosStarlike`, given by
$g(z) = z \exp(\int_0^z (\cos t - 1)/t \, dt)$. -/
noncomputable def cosStarlikeWitness (z : ℂ) : ℂ :=
  z * Complex.exp (cosIntegralAntideriv z)

/-- Definitional formula for `cosStarlikeWitness`. -/
theorem cosStarlikeWitness_def :
    cosStarlikeWitness = fun z ↦ z * Complex.exp (cosIntegralAntideriv z) := by
  ext z
  rw [cosStarlikeWitness]

/-- Pointwise evaluation formula for `cosStarlikeWitness`. -/
@[simp, grind =]
theorem cosStarlikeWitness_apply (z : ℂ) :
    cosStarlikeWitness z = z * Complex.exp (cosIntegralAntideriv z) := by
  rw [cosStarlikeWitness]

/-- `cosStarlikeWitness` vanishes at `0`. -/
theorem cosStarlikeWitness_zero : cosStarlikeWitness 0 = 0 := by simp

/-- `cosStarlikeWitness` is complex differentiable on `ℂ`. -/
theorem differentiable_cosStarlikeWitness : Differentiable ℂ cosStarlikeWitness :=
  differentiable_id.mul differentiable_cosIntegralAntideriv.cexp

/-- `cosStarlikeWitness` satisfies `deriv cosStarlikeWitness 0 = 1`. -/
theorem deriv_cosStarlikeWitness_zero : deriv cosStarlikeWitness 0 = 1 := by
  have hd : HasDerivAt cosIntegralAntideriv (deriv cosIntegralAntideriv 0) 0 :=
    (differentiable_cosIntegralAntideriv 0).hasDerivAt
  have hprod := (hasDerivAt_id' (0 : ℂ)).fun_mul hd.cexp
  rw [← cosStarlikeWitness_def] at hprod
  simpa [cosIntegralAntideriv_zero] using hprod.deriv

/-- `cosStarlikeWitness` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_cosStarlikeWitness :
    Complex.IsNormalizedAnalytic cosStarlikeWitness :=
  Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiable_cosStarlikeWitness.differentiableOn, cosStarlikeWitness_zero,
      deriv_cosStarlikeWitness_zero⟩

/-- Throughout `ℂ`, `dslope cosStarlikeWitness 0 z = Complex.exp (cosIntegralAntideriv z)`. -/
theorem dslope_cosStarlikeWitness_zero (z : ℂ) :
    dslope cosStarlikeWitness 0 z = Complex.exp (cosIntegralAntideriv z) := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same, deriv_cosStarlikeWitness_zero, cosIntegralAntideriv_zero, Complex.exp_zero]
  · rw [dslope_of_ne _ hz, slope_def_field, cosStarlikeWitness_zero, sub_zero, sub_zero,
      cosStarlikeWitness_apply, mul_div_cancel_left₀ _ hz]

/-- Throughout `ℂ`, `Complex.logDerivNormalized cosStarlikeWitness z = Complex.cos z`. -/
theorem logDerivNormalized_cosStarlikeWitness (z : ℂ) :
    Complex.logDerivNormalized cosStarlikeWitness z = Complex.cos z := by
  have hdslope_fun : dslope cosStarlikeWitness 0 =
      fun w ↦ Complex.exp (cosIntegralAntideriv w) :=
    funext dslope_cosStarlikeWitness_zero
  have hd_ant : HasDerivAt cosIntegralAntideriv (deriv cosIntegralAntideriv z) z :=
    (differentiable_cosIntegralAntideriv z).hasDerivAt
  have hd_dslope : deriv (dslope cosStarlikeWitness 0) z =
      Complex.exp (cosIntegralAntideriv z) * deriv cosIntegralAntideriv z := by
    rw [hdslope_fun]
    exact hd_ant.cexp.deriv
  rw [Complex.logDerivNormalized_def, hd_dslope, dslope_cosStarlikeWitness_zero]
  have hexp : Complex.exp (cosIntegralAntideriv z) ≠ 0 := Complex.exp_ne_zero _
  calc
    1 + z * (Complex.exp (cosIntegralAntideriv z) * deriv cosIntegralAntideriv z) /
        Complex.exp (cosIntegralAntideriv z)
      = 1 + z * deriv cosIntegralAntideriv z := by field_simp [hexp]
    _ = 1 + (Complex.cos z - 1) := by rw [mul_deriv_cosIntegralAntideriv z]
    _ = Complex.cos z := by ring

/-- `cosStarlikeWitness` belongs to Motamedinezhad and Kargar's cosine-starlike class
`cosStarlike` (with subordination Schwarz map `id`). -/
theorem cosStarlike_cosStarlikeWitness : cosStarlike cosStarlikeWitness := by
  refine cosStarlike_iff.mpr (Complex.isMaMindaStarlike_iff.mpr
    ⟨isNormalizedAnalytic_cosStarlikeWitness, fun z _ ↦ ?_, ?_⟩)
  · rw [dslope_cosStarlikeWitness_zero]
    exact Complex.exp_ne_zero _
  · refine Complex.isSubordinate_iff.mpr ⟨id, Complex.isSchwarzMap_id, fun z _ ↦ ?_⟩
    rw [Function.comp_apply, id_eq, logDerivNormalized_cosStarlikeWitness z]

/-- `cosStarlikeWitness` does not agree with `id` on `Metric.ball (0 : ℂ) 1`. -/
theorem not_eqOn_cosStarlikeWitness_id :
    ¬ Set.EqOn cosStarlikeWitness id (Metric.ball (0 : ℂ) 1) := by
  intro heq
  have hz0 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hval : cosStarlikeWitness (1 / 2 : ℂ) = 1 / 2 := heq hz0
  have hderiv : deriv cosStarlikeWitness (1 / 2 : ℂ) = 1 := by
    have hev : cosStarlikeWitness =ᶠ[𝓝 (1 / 2 : ℂ)] id :=
      heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz0)
    rw [hev.deriv_eq, deriv_id]
  have hlog := Complex.logDerivNormalized_eq_mul_deriv_div
    (differentiable_cosStarlikeWitness (1 / 2 : ℂ)) cosStarlikeWitness_zero
    (by norm_num) (by rw [hval]; norm_num)
  rw [hval, hderiv, logDerivNormalized_cosStarlikeWitness] at hlog
  have hcos1 : Complex.cos (1 / 2 : ℂ) = 1 := by
    rw [show (1 / 2 : ℂ) * 1 / (1 / 2 : ℂ) = 1 by norm_num] at hlog
    exact hlog
  have hcos_real : Real.cos (1 / 2 : ℝ) = 1 := by
    have hre := congrArg Complex.re hcos1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.cos_ofReal_re,
      Complex.one_re] at hre
    exact hre
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_le_one (by norm_num) (by norm_num)
  have hsq := Real.sin_sq_add_cos_sq (1 / 2 : ℝ)
  rw [hcos_real] at hsq
  nlinarith [sq_pos_of_pos hsin_pos]

end NonIdentityWitness

/-! ### Non-univalence of $\cos$ on the unit disc -/

section NonUnivalenceCos

/-- The complex cosine is not injective on `Metric.ball (0 : ℂ) 1`, since
`Complex.cos (1 / 2) = Complex.cos (-1 / 2)`. -/
theorem not_injOn_cos_ball : ¬ Set.InjOn Complex.cos (Metric.ball (0 : ℂ) 1) := by
  intro hinj
  have h1 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h2 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have heq : Complex.cos (1 / 2 : ℂ) = Complex.cos (-1 / 2 : ℂ) := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cos_neg]
  have hcontra := hinj h1 h2 heq
  norm_num at hcontra

end NonUnivalenceCos

end Papers.arxiv_1908_01306
