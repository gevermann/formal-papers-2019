module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Matthias Kawski, "Weak
   Measure-Valued Solutions of a Nonlinear Hyperbolic Conservation Law", arXiv:1903.00797
   (2019-12-26 revision; journal version SIAM J. Math. Anal., 2021,
   DOI: https://doi.org/10.1137/19m1309109), https://arxiv.org/abs/1903.00797. Original preprint
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1903_00797.WeakChainRule

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weak Solutions: Uniqueness, Equivalence, and Regularity (`arXiv:1903.00797`, Sections 4.3–4.4)

Develops the uniqueness, equivalence, and regularity theory for measure-valued weak solutions from
Sections 4.3–4.4 of Gong and Kawski (`arXiv:1903.00797`):
1. Cubic Hermite `C^1` backward-transport test functions (`hermiteCutoff`) approximating
   `Iic`-indicators via dominated convergence (`finiteMeasure_eq_of_hermiteCutoff_integral_eq`),
   and **Theorem 4.4** (`IsWeakSolution.isLagrangianSolution`,
   `isLagrangianSolution_iff_isWeakSolution`, `IsWeakSolution.eq_lagrangianSolution`,
   `isWeakSolution_unique`, `existsUnique_isWeakSolution`).
2. Weak-solution transfers of preservation of zero singular continuous part (Lemma 3.5),
   **Theorem 4.10** time continuity in `phiSeminorm`, **Theorem 4.15** short-time `phiSeminorm`
   continuity in initial data, and the mixed Lebesgue-plus-atomic joint non-vacuity benchmark
   (`weakSolution_joint_nonvacuity_benchmark`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Uniqueness and equivalence (Theorem 4.4)**: `IsWeakSolution.isLagrangianSolution`,
  `isLagrangianSolution_iff_isWeakSolution`, `IsWeakSolution.eq_lagrangianSolution`,
  `isWeakSolution_unique`, `existsUnique_isWeakSolution`.
- **Weak-solution regularity and non-vacuity benchmark**:
  `IsWeakSolution.hasZeroSingularContinuousPart`, `IsWeakSolution.phiSeminorm_continuous`,
  `IsWeakSolution.exists_pos_phiSeminorm_lt`, `weakSolution_joint_nonvacuity_benchmark`.

## Source correspondence

`JGMK-Dec24.tex` (Sections 4.3–4.4, lines 1903–2503):
- Theorem 4.4 (lines 1903–1981):
  `IsWeakSolution.isLagrangianSolution`, `isLagrangianSolution_iff_isWeakSolution`,
  `IsWeakSolution.eq_lagrangianSolution`, `isWeakSolution_unique`, `existsUnique_isWeakSolution`.
- Section 4.4, Theorem 4.10, and Theorem 4.15 (lines 2080–2502):
  `IsWeakSolution.phiSeminorm_continuous`, `IsWeakSolution.exists_pos_phiSeminorm_lt`,
  `weakSolution_joint_nonvacuity_benchmark`.

## Implementation notes

In the proof of Theorem 4.4 (`JGMK-Dec24.tex`, lines 1924, 1949), the text writes
`φ₀ ∈ C₀¹(0, 1)` (which vanishes at `0` and misses boundary influx near `t = τ`), whereas `C^1`
functions supported in `(-∞, 1)` are required and supplied here via cubic Hermite ramps
`hermiteCutoff`; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Cubic Hermite backward transport, uniqueness, and Theorem 4.4 -/

section UniquenessWeak

private def hermiteStep (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else if y < 1 then 3 * y ^ 2 - 2 * y ^ 3 else 1

private def hermiteStepDeriv (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else if y < 1 then 6 * y * (1 - y) else 0

private lemma hermiteStep_of_nonpos {y : ℝ} (hy : y ≤ 0) : hermiteStep y = 0 := by
  simp [hermiteStep, hy]

private lemma hermiteStep_of_one_le {y : ℝ} (hy : 1 ≤ y) : hermiteStep y = 1 := by
  simp [hermiteStep, show ¬ y ≤ 0 by linarith, show ¬ y < 1 by linarith]

private lemma hermiteStep_mem_Icc (y : ℝ) : hermiteStep y ∈ Icc (0 : ℝ) 1 := by
  dsimp [hermiteStep]
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < y := lt_of_not_ge h0
    refine ⟨?_, ?_⟩
    · have hfact : 3 * y ^ 2 - 2 * y ^ 3 = y ^ 2 * (3 - 2 * y) := by ring
      rw [hfact]; exact mul_nonneg (sq_nonneg y) (by linarith)
    · have hfact : 1 - (3 * y ^ 2 - 2 * y ^ 3) = (1 - y) ^ 2 * (1 + 2 * y) := by ring
      linarith [mul_nonneg (sq_nonneg (1 - y)) (by linarith : 0 ≤ 1 + 2 * y)]
  · exact ⟨zero_le_one, le_rfl⟩

private lemma continuous_hermiteStepDeriv : Continuous hermiteStepDeriv := by
  have heq : hermiteStepDeriv =
      fun y ↦ if y ≤ 0 then 0 else if y ≤ 1 then 6 * y * (1 - y) else 0 := by
    ext y; dsimp [hermiteStepDeriv]
    by_cases hy0 : y ≤ 0
    · simp [hy0]
    · by_cases hy1 : y < 1
      · simp [hy0, hy1, hy1.le]
      · have hge : 1 ≤ y := not_lt.mp hy1
        rcases hge.eq_or_lt with rfl | hgt
        · simp [hy0]
        · simp [hy0, hy1, hgt.not_ge]
  rw [heq]
  refine Continuous.if_le continuous_const
    (Continuous.if_le ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id))
      continuous_const continuous_id continuous_const fun y hy ↦ by rw [hy]; ring)
    continuous_id continuous_const fun y hy ↦ by
      simp [hy]

private lemma hasDerivAt_hermiteStep (y : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv y) y := by
  let poly : ℝ → ℝ := fun z ↦ 3 * z ^ 2 - 2 * z ^ 3
  have hpoly (z : ℝ) : HasDerivAt poly (6 * z * (1 - z)) z := by
    have h2 : HasDerivAt (fun w : ℝ ↦ 3 * w ^ 2) (3 * (2 * z ^ 1)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (3 : ℝ)
    have h3 : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 3) (2 * (3 * z ^ 2)) z := by
      simpa using (hasDerivAt_pow 3 z).const_mul (2 : ℝ)
    convert h2.sub h3 using 1; ring
  rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · have hev : hermiteStep =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hy0) fun z hz ↦ hermiteStep_of_nonpos hz.le
    rw [show hermiteStepDeriv y = 0 by simp [hermiteStepDeriv, hy0.le]]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show hermiteStepDeriv 0 = 0 by simp [hermiteStepDeriv]]
    have hL : HasDerivWithinAt hermiteStep 0 (Iic (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun z hz ↦ hermiteStep_of_nonpos hz) (hermiteStep_of_nonpos le_rfl)
    have hR : HasDerivWithinAt hermiteStep 0 (Ici (0 : ℝ)) 0 := by
      have hp := (hpoly 0).hasDerivWithinAt (s := Ici (0 : ℝ))
      rw [show 6 * (0 : ℝ) * (1 - 0) = 0 by ring] at hp
      refine hp.congr_of_eventuallyEq ?_ (by dsimp [hermiteStep, poly]; norm_num)
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (isOpen_Iio.mem_nhds zero_lt_one)]
        with z ⟨hz0, hz1⟩
      rcases hz0.eq_or_lt with rfl | hzpos
      · dsimp [hermiteStep, poly]; norm_num
      · change z < 1 at hz1
        simp [hermiteStep, poly, hzpos.not_ge, hz1]
    have hu := hL.union hR
    rw [Iic_union_Ici] at hu
    exact hu.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hev : hermiteStep =ᶠ[𝓝 y] poly := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hy0, hy1⟩] with z hz
        simp [hermiteStep, poly, hz.1.not_ge, hz.2]
      rw [show hermiteStepDeriv y = 6 * y * (1 - y) by simp [hermiteStepDeriv, hy0.not_ge, hy1]]
      exact (hpoly y).congr_of_eventuallyEq hev
    · rw [show hermiteStepDeriv 1 = 0 by simp [hermiteStepDeriv]]
      have hL : HasDerivWithinAt hermiteStep 0 (Iic (1 : ℝ)) 1 := by
        have hp := (hpoly 1).hasDerivWithinAt (s := Iic (1 : ℝ))
        rw [show 6 * (1 : ℝ) * (1 - 1) = 0 by ring] at hp
        refine hp.congr_of_eventuallyEq ?_ (by dsimp [hermiteStep, poly]; norm_num)
        filter_upwards [inter_mem_nhdsWithin (Iic (1 : ℝ)) (isOpen_Ioi.mem_nhds zero_lt_one)]
          with z ⟨hz1, hz0⟩
        rcases hz1.eq_or_lt with rfl | hzlt1
        · dsimp [hermiteStep, poly]; norm_num
        · change 0 < z at hz0
          simp [hermiteStep, poly, hz0.not_ge, hzlt1]
      have hR : HasDerivWithinAt hermiteStep 0 (Ici (1 : ℝ)) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (1 : ℝ)).congr
          (fun z hz ↦ hermiteStep_of_one_le hz) (hermiteStep_of_one_le le_rfl)
      have hu := hL.union hR
      rw [Iic_union_Ici] at hu
      exact hu.hasDerivAt Filter.univ_mem
    · have hev : hermiteStep =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy1) fun z hz ↦ hermiteStep_of_one_le hz.le
      rw [show hermiteStepDeriv y = 0 by simp [hermiteStepDeriv, hy1.not_gt]]
      exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev

private lemma abs_hermiteStepDeriv_le (y : ℝ) : |hermiteStepDeriv y| ≤ 2 := by
  dsimp [hermiteStepDeriv]
  split_ifs with h0 h1
  · norm_num
  · have hnn : 0 ≤ 6 * y * (1 - y) := mul_nonneg (mul_nonneg (by norm_num) (not_le.mp h0).le)
      (sub_nonneg.mpr h1.le)
    rw [abs_of_nonneg hnn]
    nlinarith [sq_nonneg (y - 1 / 2)]
  · norm_num

private lemma lipschitzWith_hermiteStep : LipschitzWith 2 hermiteStep :=
  lipschitzWith_of_nnNorm_deriv_le (fun y ↦ (hasDerivAt_hermiteStep y).differentiableAt)
    fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_hermiteStep y).deriv]
      exact abs_hermiteStepDeriv_le y

private def hermiteCutoff (c b x : ℝ) : ℝ :=
  1 - hermiteStep ((x - c) / (b - c))

private def hermiteCutoffDeriv (c b x : ℝ) : ℝ :=
  -(b - c)⁻¹ * hermiteStepDeriv ((x - c) / (b - c))

private lemma hermiteCutoff_of_le {c b x : ℝ} (hcb : c < b) (hx : x ≤ c) :
    hermiteCutoff c b x = 1 := by
  have hle : (x - c) / (b - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr hcb).le
  simp [hermiteCutoff, hermiteStep_of_nonpos hle]

private lemma hermiteCutoff_of_ge {c b x : ℝ} (hcb : c < b) (hx : b ≤ x) :
    hermiteCutoff c b x = 0 := by
  have hge : 1 ≤ (x - c) / (b - c) := (one_le_div (sub_pos.mpr hcb)).mpr (by linarith)
  simp [hermiteCutoff, hermiteStep_of_one_le hge]

private lemma hermiteCutoff_mem_Icc (c b x : ℝ) : hermiteCutoff c b x ∈ Icc (0 : ℝ) 1 := by
  have hm := hermiteStep_mem_Icc ((x - c) / (b - c))
  exact ⟨sub_nonneg.mpr hm.2, sub_le_self 1 hm.1⟩

private lemma hasDerivAt_hermiteCutoff (c b x : ℝ) :
    HasDerivAt (hermiteCutoff c b) (hermiteCutoffDeriv c b x) x := by
  have haff : HasDerivAt (fun y ↦ (y - c) / (b - c)) (b - c)⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const c).div_const (b - c)
  have hcomp := (hasDerivAt_hermiteStep ((x - c) / (b - c))).comp x haff
  have hsub : HasDerivAt (hermiteCutoff c b)
      (0 - hermiteStepDeriv ((x - c) / (b - c)) * (b - c)⁻¹) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hcomp
  refine hsub.congr_deriv ?_
  dsimp [hermiteCutoffDeriv]; ring

private lemma continuous_hermiteCutoffDeriv (c b : ℝ) : Continuous (hermiteCutoffDeriv c b) :=
  continuous_const.mul (continuous_hermiteStepDeriv.comp
    ((continuous_id.sub continuous_const).div_const _))

private lemma lipschitzWith_hermiteCutoff {c b : ℝ} (hcb : c < b) :
    LipschitzWith ⟨2 / (b - c), by positivity⟩ (hermiteCutoff c b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := lipschitzWith_hermiteStep.dist_le_mul ((x - c) / (b - c)) ((y - c) / (b - c))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at h1
  change |hermiteCutoff c b x - hermiteCutoff c b y| ≤ (2 / (b - c)) * |x - y|
  have heq1 : hermiteCutoff c b x - hermiteCutoff c b y =
      -(hermiteStep ((x - c) / (b - c)) - hermiteStep ((y - c) / (b - c))) := by
    dsimp [hermiteCutoff]; ring
  have heq2 : (x - c) / (b - c) - (y - c) / (b - c) = (x - y) / (b - c) := by
    have hne : b - c ≠ 0 := (sub_pos.mpr hcb).ne'
    field_simp; ring
  rw [heq1, abs_neg]
  rw [heq2, abs_div, abs_of_pos (sub_pos.mpr hcb)] at h1
  calc |hermiteStep ((x - c) / (b - c)) - hermiteStep ((y - c) / (b - c))|
      ≤ 2 * (|x - y| / (b - c)) := h1
    _ = (2 / (b - c)) * |x - y| := by ring

private lemma abs_min_sub_min_le (a x y : ℝ) : |min x a - min y a| ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · simpa [abs_sub_comm] using this y x (le_of_not_ge hle)
  have hmin : min x a ≤ min y a := min_le_min_right a hle
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmin),
    abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hle)]
  rcases le_total x a with hxa | hxa <;> rcases le_total y a with hya | hya
  · rw [min_eq_left hxa, min_eq_left hya]
  · rw [min_eq_left hxa, min_eq_right hya]; linarith
  · rw [min_eq_right hxa, min_eq_left hya]; linarith
  · rw [min_eq_right hxa, min_eq_right hya]; linarith

private lemma isWeakTestFunction_hermiteTransport {T : ℝ} (hT : 0 ≤ T)
    (ξhat : C(Icc (0 : ℝ) T, ℝ)) (hξ_mono : Monotone (IccExtend hT ξhat))
    (hξ_lip : LipschitzWith 1 (IccExtend hT ξhat)) (τ : Icc (0 : ℝ) T)
    {c b : ℝ} (hcb : c < b) (hb1 : b < 1) :
    IsWeakTestFunction T
      (fun t x ↦
        hermiteCutoff c b (IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat (min t (τ : ℝ)) + x)) := by
  let arg (t x : ℝ) : ℝ := IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat (min t (τ : ℝ)) + x
  refine ⟨fun t _ ↦ ?_, fun t _ x _ ↦ ?_, ?_,
    ⟨⟨2 / (b - c), by positivity⟩, fun x _ ↦ ?_⟩⟩
  · refine hermiteCutoff_of_ge hcb ?_
    have hle := hξ_mono (min_le_right t (τ : ℝ))
    linarith
  · have hd : HasDerivAt (fun y ↦ hermiteCutoff c b (arg t y))
        (hermiteCutoffDeriv c b (arg t x)) x := by
      have ha : HasDerivAt (fun y ↦ arg t y) 1 x :=
        (hasDerivAt_id x).const_add (IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat (min t (τ : ℝ)))
      have hc := (hasDerivAt_hermiteCutoff c b (arg t x)).comp x ha
      simpa only [Function.comp_def, mul_one] using hc
    exact hd.hasDerivWithinAt.differentiableWithinAt
  · have hcont : Continuous (fun p : ℝ × ℝ ↦ hermiteCutoffDeriv c b (arg p.1 p.2)) :=
      (continuous_hermiteCutoffDeriv c b).comp
        ((continuous_const.sub ((ξhat.IccExtend hT).continuous.comp
          (continuous_fst.min continuous_const))).add continuous_snd)
    refine hcont.continuousOn.congr ?_
    intro p hp
    have hd : HasDerivAt (fun y ↦ hermiteCutoff c b (arg p.1 y))
        (hermiteCutoffDeriv c b (arg p.1 p.2)) p.2 := by
      have ha : HasDerivAt (fun y ↦ arg p.1 y) 1 p.2 :=
        (hasDerivAt_id p.2).const_add
          (IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat (min p.1 (τ : ℝ)))
      have hc := (hasDerivAt_hermiteCutoff c b (arg p.1 p.2)).comp p.2 ha
      simpa only [Function.comp_def, mul_one] using hc
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one p.2 hp.2)
  · refine LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ ?_
    have h1 := (lipschitzWith_hermiteCutoff hcb).dist_le_mul (arg t₁ x) (arg t₂ x)
    rw [Real.dist_eq, Real.dist_eq] at h1
    change |hermiteCutoff c b (arg t₁ x) - hermiteCutoff c b (arg t₂ x)| ≤
      (2 / (b - c)) * |t₁ - t₂|
    have hdiff : arg t₁ x - arg t₂ x =
        IccExtend hT ξhat (min t₂ (τ : ℝ)) - IccExtend hT ξhat (min t₁ (τ : ℝ)) := by
      dsimp [arg]; ring
    have h2 : |arg t₁ x - arg t₂ x| ≤ |t₁ - t₂| := by
      rw [hdiff]
      have hl := hξ_lip.dist_le_mul (min t₂ (τ : ℝ)) (min t₁ (τ : ℝ))
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hl
      exact hl.trans (by rw [abs_sub_comm t₁]; exact abs_min_sub_min_le (τ : ℝ) t₂ t₁)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two (sub_pos.mpr hcb).le))

private lemma hermiteCutoff_continuous (c b : ℝ) : Continuous (hermiteCutoff c b) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_hermiteCutoff c b z).continuousAt

private lemma hermiteCutoff_indicator_eq {c b x : ℝ} (hcb : c < b) (hb1 : b < 1) (hx0 : 0 ≤ x) :
    (Ico (0 : ℝ) 1).indicator (hermiteCutoff c b) x = hermiteCutoff c b x := by
  by_cases hx1 : x < 1
  · exact indicator_of_mem (s := Ico (0 : ℝ) 1) ⟨hx0, hx1⟩ _
  · rw [indicator_of_notMem (s := Ico (0 : ℝ) 1) (fun h ↦ hx1 h.2),
      hermiteCutoff_of_ge hcb (hb1.le.trans (not_lt.mp hx1))]

private lemma abs_hermiteCutoff_le_one (c b y : ℝ) : |hermiteCutoff c b y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hermiteCutoff_mem_Icc c b y).1], (hermiteCutoff_mem_Icc c b y).2⟩

private lemma one_div_two_add_two_lt (n : ℕ) :
    1 - 1 / ((n : ℝ) + 2) < 1 - 1 / (2 * ((n : ℝ) + 2)) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  linarith [one_div_lt_one_div_of_lt hpos (by linarith : (n : ℝ) + 2 < 2 * ((n : ℝ) + 2))]

private lemma hermite_eq_univ_of_integral_eq {m₁ m₂ : Measure ℝ} [IsFiniteMeasure m₁]
    [IsFiniteMeasure m₂] (hm1 : m₁ (Ico (0 : ℝ) 1)ᶜ = 0) (hm2 : m₂ (Ico (0 : ℝ) 1)ᶜ = 0)
    (heq : ∀ c b : ℝ, c < b → b < 1 →
      (∫ y : ℝ, hermiteCutoff c b y ∂m₁) = ∫ y : ℝ, hermiteCutoff c b y ∂m₂) :
    m₁ Set.univ = m₂ Set.univ := by
  let seq : ℕ → ℝ → ℝ := fun n y ↦
    hermiteCutoff (1 - 1 / ((n : ℝ) + 2)) (1 - 1 / (2 * ((n : ℝ) + 2))) y
  have h_tend (m : Measure ℝ) [IsFiniteMeasure m] (hm : m (Ico (0 : ℝ) 1)ᶜ = 0) :
      Tendsto (fun n ↦ ∫ y : ℝ, seq n y ∂m) atTop (𝓝 (m.real Set.univ)) := by
    have h1 : m.real Set.univ = ∫ _ : ℝ, (1 : ℝ) ∂m := by
      rw [integral_const, smul_eq_mul, mul_one]
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hermiteCutoff_continuous _ _).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_hermiteCutoff_le_one _ _ y) ?_
    filter_upwards [ae_iff.mpr hm] with y hy
    have hn_ev : ∀ᶠ n : ℕ in atTop, y ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      have hy1 : y < 1 - 0 := by linarith [hy.2]
      filter_upwards [(tendsto_const_nhds.sub ht).eventually (eventually_gt_nhds hy1)] with n hn
      exact hn.le
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn_ev] with n hn
    exact (hermiteCutoff_of_le (one_div_two_add_two_lt n) hn).symm
  have hreal := tendsto_nhds_unique
    ((h_tend m₁ hm1).congr fun n ↦ heq _ _ (one_div_two_add_two_lt n) (by
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
      linarith))
    (h_tend m₂ hm2)
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top m₁ _) (measure_ne_top m₂ _)] at hreal

private lemma finiteMeasure_eq_of_hermiteCutoff_integral_eq
    {ν₁ ν₂ : FiniteMeasure (Ico (0 : ℝ) 1)}
    (hherm : ∀ c b : ℝ, c < b → b < 1 →
      (∫ x : Ico (0 : ℝ) 1, hermiteCutoff c b (x : ℝ) ∂(ν₁ : Measure _)) =
        ∫ x : Ico (0 : ℝ) 1, hermiteCutoff c b (x : ℝ) ∂(ν₂ : Measure _)) :
    ν₁ = ν₂ := by
  let m₁ : Measure ℝ := (ν₁ : Measure (Ico (0 : ℝ) 1)).map Subtype.val
  let m₂ : Measure ℝ := (ν₂ : Measure (Ico (0 : ℝ) 1)).map Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hm_int_eq (c b : ℝ) (hcb : c < b) (hb1 : b < 1) :
      (∫ y : ℝ, hermiteCutoff c b y ∂m₁) = ∫ y : ℝ, hermiteCutoff c b y ∂m₂ := by
    rw [integral_map measurable_subtype_coe.aemeasurable
        (hermiteCutoff_continuous c b).aestronglyMeasurable,
      integral_map measurable_subtype_coe.aemeasurable
        (hermiteCutoff_continuous c b).aestronglyMeasurable]
    exact hherm c b hcb hb1
  have hm_supp (ν : FiniteMeasure (Ico (0 : ℝ) 1)) :
      (ν : Measure (Ico (0 : ℝ) 1)).map Subtype.val (Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Ico.compl]
    simp
  have h_univ : m₁ Set.univ = m₂ Set.univ :=
    hermite_eq_univ_of_integral_eq (hm_supp ν₁) (hm_supp ν₂) hm_int_eq
  refine FiniteMeasure.toMeasure_injective
    (hemb.map_injective (Measure.ext_of_Iic m₁ m₂ fun d ↦ ?_))
  by_cases hd0 : d < 0
  · have h_null (ν : FiniteMeasure (Ico (0 : ℝ) 1)) :
        (ν : Measure (Ico (0 : ℝ) 1)).map Subtype.val (Iic d) = 0 := by
      rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic]
      have hemp : (Subtype.val ⁻¹' Iic d : Set (Ico (0 : ℝ) 1)) = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]; linarith [x.2.1]
      rw [hemp, measure_empty]
    rw [h_null ν₁, h_null ν₂]
  · by_cases hd1 : 1 ≤ d
    · have h_all (ν : FiniteMeasure (Ico (0 : ℝ) 1)) :
          (ν : Measure (Ico (0 : ℝ) 1)).map Subtype.val (Iic d) =
            (ν : Measure (Ico (0 : ℝ) 1)).map Subtype.val Set.univ := by
        rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic,
          Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
        congr 1; ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact x.2.2.le.trans hd1
      rw [h_all ν₁, h_all ν₂, h_univ]
    · have hd_lt1 : d < 1 := not_le.mp hd1
      let seq : ℕ → ℝ → ℝ := fun n y ↦ hermiteCutoff d (d + (1 - d) / ((n : ℝ) + 2)) y
      have h_tend (m : Measure ℝ) [IsFiniteMeasure m] :
          Tendsto (fun n ↦ ∫ y : ℝ, seq n y ∂m) atTop (𝓝 (m.real (Iic d))) := by
        rw [← integral_indicator_one measurableSet_Iic]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (hermiteCutoff_continuous _ _).measurable.aestronglyMeasurable)
          (integrable_const _)
          (fun n ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs]; exact abs_hermiteCutoff_le_one _ _ y)
          (ae_of_all _ fun y ↦ ?_)
        by_cases hyd : y ≤ d
        · rw [indicator_of_mem hyd, Pi.one_apply]
          refine tendsto_const_nhds.congr fun n ↦ (hermiteCutoff_of_le ?_ hyd).symm
          linarith [show (0 : ℝ) < (1 - d) / ((n : ℝ) + 2) by positivity]
        · rw [indicator_of_notMem hyd]
          have hn_ev : ∀ᶠ n : ℕ in atTop, d + (1 - d) / ((n : ℝ) + 2) ≤ y := by
            have ht : Tendsto (fun n : ℕ ↦ (1 - d) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
            have hlt : d + 0 < y := by linarith [not_le.mp hyd]
            filter_upwards
              [(tendsto_const_nhds.add ht).eventually (eventually_lt_nhds hlt)]
              with n hn
            exact hn.le
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hn_ev] with n hn
          exact (hermiteCutoff_of_ge
            (by linarith [show (0 : ℝ) < (1 - d) / ((n : ℝ) + 2) by positivity]) hn).symm
      have heq_seq (n : ℕ) : (∫ y : ℝ, seq n y ∂m₁) = ∫ y : ℝ, seq n y ∂m₂ := by
        have hlt : (1 - d) / ((n : ℝ) + 2) < 1 - d :=
          div_lt_self (sub_pos.mpr hd_lt1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact hm_int_eq _ _ (by linarith [show (0 : ℝ) < (1 - d) / ((n : ℝ) + 2) by positivity])
          (by linarith)
      have hreal := tendsto_nhds_unique ((h_tend m₁).congr heq_seq) (h_tend m₂)
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top m₁ _) (measure_ne_top m₂ _)] at hreal

/-- Every measure-valued weak solution of the nonlocal conservation law is a Lagrangian
solution. -/
theorem IsWeakSolution.isLagrangianSolution {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hρ : IsWeakSolution α T ρ₀ μ ρ) :
    IsLagrangianSolution α T ρ₀ μ ρ := by
  by_cases hT : 0 ≤ T
  · set W := totalLoadCurve ρ
    have hg_meas : AEStronglyMeasurable (fun s ↦ α (max 0 (W s))) (volume.restrict (Icc 0 T)) :=
      (hα.continuousOn.comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left 0 _).comp_aestronglyMeasurable hρ.1.aestronglyMeasurable
    have hg_int : IntervalIntegrable (fun s ↦ α (W s)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine Integrable.of_bound
        ((hg_meas.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr
          (ae_of_all _ fun s ↦ by dsimp only; rw [max_eq_right (totalLoadCurve_nonneg ρ s)]))
        1 (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hα.pos (totalLoadCurve_nonneg ρ s))]
      exact hα.le_one (totalLoadCurve_nonneg ρ s)
    have hprim := intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
    rw [uIcc_of_le hT] at hprim
    let ξhat : C(Icc (0 : ℝ) T, ℝ) :=
      ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), α (W s),
        hprim.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    have hξ0 : ξhat ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by simp [ξhat]
    have hξ_sub {s t : Icc (0 : ℝ) T} (hst : (s : ℝ) ≤ t) :
        0 ≤ ξhat t - ξhat s ∧ ξhat t - ξhat s ≤ (t : ℝ) - s := by
      dsimp [ξhat]
      have hi_t : IntervalIntegrable (fun u ↦ α (W u)) volume 0 (t : ℝ) :=
        hg_int.mono_set (by rw [uIcc_of_le t.2.1, uIcc_of_le hT]; exact Icc_subset_Icc_right t.2.2)
      have hi_s : IntervalIntegrable (fun u ↦ α (W u)) volume 0 (s : ℝ) :=
        hg_int.mono_set (by rw [uIcc_of_le s.2.1, uIcc_of_le hT]; exact Icc_subset_Icc_right s.2.2)
      have hi_st : IntervalIntegrable (fun u ↦ α (W u)) volume (s : ℝ) (t : ℝ) :=
        hg_int.mono_set (by rw [uIcc_of_le hst, uIcc_of_le hT]; exact Icc_subset_Icc s.2.1 t.2.2)
      rw [intervalIntegral.integral_interval_sub_left hi_t hi_s]
      refine ⟨?_, ?_⟩
      · simpa using intervalIntegral.integral_mono_on hst intervalIntegrable_const hi_st
          fun u _ ↦ (hα.pos (totalLoadCurve_nonneg ρ u)).le
      · simpa using intervalIntegral.integral_mono_on hst hi_st intervalIntegrable_const
          fun u _ ↦ hα.le_one (totalLoadCurve_nonneg ρ u)
    have hξ_mono : Monotone ξhat := fun s t hst ↦ by linarith [(hξ_sub hst).1]
    have hIcc_mono : Monotone (IccExtend hT ξhat) := by
      intro x y hxy; exact hξ_mono (max_le_max_left 0 (min_le_min_left T hxy))
    have hIcc_lip : LipschitzWith 1 (IccExtend hT ξhat) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul]
      wlog hle : x ≤ y generalizing x y
      · simpa [dist_comm] using this y x (le_of_not_ge hle)
      let px := projIcc 0 T hT x; let py := projIcc 0 T hT y
      have hpxy : (px : ℝ) ≤ py := max_le_max_left 0 (min_le_min_left T hle)
      have hgap : (py : ℝ) - px ≤ y - x := by
        change max 0 (min T y) - max 0 (min T x) ≤ y - x
        have hmin : min T y - min T x ≤ y - x := by
          rcases le_total T x with hx | hx <;> rcases le_total T y with hy | hy
          · rw [min_eq_left hx, min_eq_left hy]; linarith
          · rw [min_eq_left hx, min_eq_right hy]; linarith
          · rw [min_eq_right hx, min_eq_left hy]; linarith
          · rw [min_eq_right hx, min_eq_right hy]
        have hmax : max 0 (min T y) - max 0 (min T x) ≤ min T y - min T x := by
          have hxy' : min T x ≤ min T y := min_le_min_left T hle
          rcases le_total 0 (min T x) with hx | hx <;> rcases le_total 0 (min T y) with hy | hy
          · rw [max_eq_right hx, max_eq_right hy]
          · rw [max_eq_right hx, max_eq_left hy]; linarith
          · rw [max_eq_left hx, max_eq_right hy]; linarith
          · rw [max_eq_left hx, max_eq_left hy]; linarith
        exact hmax.trans hmin
      obtain ⟨h1, h2⟩ := hξ_sub hpxy
      change |ξhat px - ξhat py| ≤ |x - y|
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h2.trans hgap
    have h0e : IccExtend hT ξhat 0 = 0 := by
      rw [IccExtend_of_mem hT ξhat (left_mem_Icc.mpr hT), hξ0]
    have hae_deriv : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        HasDerivAt (IccExtend hT ξhat) (α (W t)) t := by
      have hldt := hg_int.ae_hasDerivAt_integral
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hldt, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
        compl_mem_ae_iff.mpr (measure_singleton T)] with t ht hne0 hneT htIcc
      have htIoo : t ∈ Ioo (0 : ℝ) T :=
        ⟨lt_of_le_of_ne htIcc.1 (Ne.symm hne0), lt_of_le_of_ne htIcc.2 hneT⟩
      have hd := ht (uIcc_of_le hT ▸ htIcc) 0 (uIcc_of_le hT ▸ left_mem_Icc.mpr hT)
      exact hd.congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioo_mem_nhds htIoo.1 htIoo.2) fun x hx ↦ by
          rw [IccExtend_of_mem hT ξhat (Ioo_subset_Icc_self hx)]; rfl
    let Xhat : ℝ → ℝ → ℝ → ℝ := fun t r x₀ ↦ x₀ + IccExtend hT ξhat t - IccExtend hT ξhat r
    have hXhat_semiflow : IsSemiflowOf T (fun t _ ↦ α (W t)) Xhat := by
      refine ⟨fun r _ t ht x₀ hx₀ ↦ by linarith [hIcc_mono ht.1],
        fun r hr x₀ _ ↦ ⟨?_, by simp [Xhat], ?_⟩⟩
      · exact (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ ↦ by
          simpa [Xhat, Real.dist_eq, add_sub_assoc] using
            hIcc_lip.dist_le_mul t₁ t₂).lipschitzOnWith.absolutelyContinuousOnInterval
      · filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hr.1) le_rfl) hae_deriv]
          with t ht
        have hd : HasDerivAt (fun s ↦ Xhat s r x₀) (α (W t)) t := by
          simpa [Xhat] using ((hasDerivAt_const t x₀).add ht).sub_const (IccExtend hT ξhat r)
        exact hd.hasDerivWithinAt
    refine ⟨Xhat, hXhat_semiflow, fun τ ↦ ?_⟩
    have hX_meas (t : ℝ) :
        Continuous (fun x₀ : Ico (0 : ℝ) 1 ↦ Xhat t 0 (x₀ : ℝ)) ∧
          Continuous (fun s : Ioc (0 : ℝ) T ↦ Xhat t (s : ℝ) 0) :=
      ⟨by simp_rw [show (fun x₀ : Ico (0 : ℝ) 1 ↦ Xhat t 0 (x₀ : ℝ)) =
            fun x₀ : Ico (0 : ℝ) 1 ↦ (x₀ : ℝ) + IccExtend hT ξhat t by
          ext x₀; rw [show Xhat t 0 (x₀ : ℝ) = (x₀ : ℝ) + IccExtend hT ξhat t -
            IccExtend hT ξhat 0 from rfl, h0e, sub_zero]]
          exact continuous_subtype_val.add continuous_const,
       by simp_rw [show (fun s : Ioc (0 : ℝ) T ↦ Xhat t (s : ℝ) 0) =
            fun s : Ioc (0 : ℝ) T ↦ IccExtend hT ξhat t - IccExtend hT ξhat (s : ℝ) by
          ext s; rw [show Xhat t (s : ℝ) 0 = 0 + IccExtend hT ξhat t -
            IccExtend hT ξhat (s : ℝ) from rfl, zero_add]]
          exact continuous_const.sub ((ξhat.IccExtend hT).continuous.comp continuous_subtype_val)⟩
    refine finiteMeasure_eq_of_hermiteCutoff_integral_eq fun c b hcb hb1 ↦ ?_
    let φ (t x : ℝ) : ℝ :=
      hermiteCutoff c b (IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat (min t (τ : ℝ)) + x)
    have hφ := isWeakTestFunction_hermiteTransport hT ξhat hIcc_mono hIcc_lip τ hcb hb1
    have hweak := hρ.integral_eq τ hφ
    have h_zero_dbl :
        (∫ t in Ioc (0 : ℝ) (τ : ℝ), ∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ φ s (x : ℝ)) (Icc 0 T) t +
            α (W t) * derivWithin (φ t) (Icc 0 1) (x : ℝ))
          ∂(extendMeasureCurve ρ t)) = 0 := by
      rcases (τ.2.1).eq_or_lt with hτ0 | hτpos
      · simp [← hτ0]
      · rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        have hae_sub := ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc_right τ.2.2)) le_rfl) hae_deriv
        have hae_zero : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) τ)),
            (∫ x : Ico (0 : ℝ) 1,
              (derivWithin (fun s ↦ φ s (x : ℝ)) (Icc 0 T) t +
                α (W t) * derivWithin (φ t) (Icc 0 1) (x : ℝ))
              ∂(extendMeasureCurve ρ t)) = 0 := by
          filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_Ioo
          have ht_T : t ∈ Ioo (0 : ℝ) T := ⟨ht_Ioo.1, ht_Ioo.2.trans_le τ.2.2⟩
          have hinner (x : Ico (0 : ℝ) 1) :
              derivWithin (fun s ↦ φ s (x : ℝ)) (Icc 0 T) t +
                α (W t) * derivWithin (φ t) (Icc 0 1) (x : ℝ) = 0 := by
            have hdt_arg : HasDerivAt
                (fun s ↦ IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat (min s (τ : ℝ)) + x)
                (-α (W t)) t := by
              have hev : (fun s ↦ IccExtend hT ξhat (τ : ℝ) -
                  IccExtend hT ξhat (min s (τ : ℝ)) + x) =ᶠ[𝓝 t]
                  fun s ↦ IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat s + x := by
                filter_upwards [isOpen_Iio.mem_nhds ht_Ioo.2] with s hs
                rw [min_eq_left hs.le]
              have hd : HasDerivAt (fun s ↦ IccExtend hT ξhat (τ : ℝ) -
                  IccExtend hT ξhat s + x) (-α (W t)) t := by
                simpa using ((hasDerivAt_const t _).sub ht_deriv).add_const (x : ℝ)
              exact hd.congr_of_eventuallyEq hev
            have hdt_phi : HasDerivAt (fun s ↦ φ s (x : ℝ))
                (hermiteCutoffDeriv c b (IccExtend hT ξhat (τ : ℝ) -
                  IccExtend hT ξhat (min t (τ : ℝ)) + x) * (-α (W t))) t := by
              have hc := (hasDerivAt_hermiteCutoff c b (IccExtend hT ξhat (τ : ℝ) -
                IccExtend hT ξhat (min t (τ : ℝ)) + x)).comp t hdt_arg
              simpa only [Function.comp_def] using hc
            have hdx_phi : HasDerivAt (φ t)
                (hermiteCutoffDeriv c b (IccExtend hT ξhat (τ : ℝ) -
                  IccExtend hT ξhat (min t (τ : ℝ)) + x)) (x : ℝ) := by
              have ha : HasDerivAt (fun y ↦ IccExtend hT ξhat (τ : ℝ) -
                  IccExtend hT ξhat (min t (τ : ℝ)) + y) 1 (x : ℝ) :=
                (hasDerivAt_id (x : ℝ)).const_add
                  (IccExtend hT ξhat (τ : ℝ) - IccExtend hT ξhat (min t (τ : ℝ)))
              have hc := (hasDerivAt_hermiteCutoff c b (IccExtend hT ξhat (τ : ℝ) -
                IccExtend hT ξhat (min t (τ : ℝ)) + x)).comp (x : ℝ) ha
              simpa only [Function.comp_def, mul_one] using hc
            rw [hdt_phi.hasDerivWithinAt.derivWithin
                (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds ht_T.1 ht_T.2)),
              hdx_phi.hasDerivWithinAt.derivWithin
                (uniqueDiffOn_Icc zero_lt_one (x : ℝ) (Ico_subset_Icc_self x.2))]
            ring
          simp_rw [hinner, integral_zero]
        rw [integral_congr_ae hae_zero, integral_zero]
    have h_rhs_pf :
        (∫ x : Ico (0 : ℝ) 1, hermiteCutoff c b (x : ℝ)
            ∂(pushforwardState Xhat ρ₀ μ τ : Measure _)) =
          (∫ x₀ : Ico (0 : ℝ) 1,
            (Ico (0 : ℝ) 1).indicator (hermiteCutoff c b) (Xhat τ 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) +
          ∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (τ : ℝ)},
            (Ico (0 : ℝ) 1).indicator (hermiteCutoff c b) (Xhat τ (s : ℝ) 0) ∂(μ : Measure _) :=
      pushforwardState_integral_coe (hX_meas τ).1.measurable.aemeasurable
        (hX_meas τ).2.measurable.aemeasurable
        ((hermiteCutoff_continuous c b).comp continuous_subtype_val).measurable
        fun x _ ↦ by
          rw [abs_of_nonneg (hermiteCutoff_mem_Icc c b x).1]
          exact (hermiteCutoff_mem_Icc c b x).2
    have h_eq1 :
        (∫ x : Ico (0 : ℝ) 1, φ (τ : ℝ) (x : ℝ) ∂(ρ τ : Measure _)) =
          ∫ x : Ico (0 : ℝ) 1, hermiteCutoff c b (x : ℝ) ∂(ρ τ : Measure _) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [φ])
    have h_eq2 :
        (∫ x₀ : Ico (0 : ℝ) 1, φ 0 (x₀ : ℝ) ∂(ρ₀ : Measure _)) =
          ∫ x₀ : Ico (0 : ℝ) 1,
            (Ico (0 : ℝ) 1).indicator (hermiteCutoff c b) (Xhat τ 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _) :=
      integral_congr_ae (ae_of_all _ fun x₀ ↦ by
        dsimp only
        have hX0 : 0 ≤ Xhat τ 0 (x₀ : ℝ) := by
          have hle := hIcc_mono τ.2.1; rw [h0e] at hle; dsimp [Xhat]; linarith [x₀.2.1]
        rw [hermiteCutoff_indicator_eq hcb hb1 hX0]
        dsimp [φ, Xhat]; rw [min_eq_left τ.2.1, h0e, sub_zero, add_comm (x₀ : ℝ), sub_zero])
    have h_eq3 :
        (∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (τ : ℝ)},
            φ (s : ℝ) 0 ∂(μ : Measure _)) =
          ∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (τ : ℝ)},
            (Ico (0 : ℝ) 1).indicator (hermiteCutoff c b) (Xhat τ (s : ℝ) 0) ∂(μ : Measure _) :=
      setIntegral_congr_fun (measurableSet_Iic.preimage measurable_subtype_coe) fun s hs ↦ by
        have hXs0 : 0 ≤ Xhat τ (s : ℝ) 0 := by have hle := hIcc_mono hs; dsimp [Xhat]; linarith
        rw [hermiteCutoff_indicator_eq hcb hb1 hXs0]
        dsimp [φ, Xhat]; rw [min_eq_left hs, zero_add, add_zero]
    rw [h_zero_dbl, zero_add, h_eq1, h_eq2, h_eq3] at hweak
    linarith [hweak, h_rhs_pf]
  · exact ⟨fun t r x₀ ↦ x₀ + (t - r),
      ⟨fun r hr ↦ False.elim (hT (hr.1.trans hr.2)), fun r hr ↦ False.elim (hT (hr.1.trans hr.2))⟩,
      fun τ ↦ False.elim (hT (τ.2.1.trans τ.2.2))⟩

/-- Equivalence between Lagrangian solutions and measure-valued weak solutions. -/
theorem isLagrangianSolution_iff_isWeakSolution {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)} :
    IsLagrangianSolution α T ρ₀ μ ρ ↔ IsWeakSolution α T ρ₀ μ ρ :=
  ⟨fun h ↦ h.isWeakSolution hα, fun h ↦ h.isLagrangianSolution hα⟩

/-- Every measure-valued weak solution coincides on `[0, T]` with the global
`lagrangianSolution`. -/
theorem IsWeakSolution.eq_lagrangianSolution {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)} (hρ : IsWeakSolution α T ρ₀ μ ρ) :
    ρ = lagrangianSolution hα hT ρ₀ μ :=
  lagrangianSolution_unique hα hT (hρ.isLagrangianSolution hα)

/-- Uniqueness of measure-valued weak solutions on `[0, T]`. -/
theorem isWeakSolution_unique {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ρ₁ ρ₂ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hρ₁ : IsWeakSolution α T ρ₀ μ ρ₁) (hρ₂ : IsWeakSolution α T ρ₀ μ ρ₂) :
    ρ₁ = ρ₂ :=
  (hρ₁.eq_lagrangianSolution hα hT).trans (hρ₂.eq_lagrangianSolution hα hT).symm

/-- Global existence and uniqueness of measure-valued weak solutions on `[0, T]`. -/
theorem existsUnique_isWeakSolution {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∃! ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1), IsWeakSolution α T ρ₀ μ ρ :=
  ⟨lagrangianSolution hα hT ρ₀ μ, lagrangianSolution_isWeakSolution hα hT ρ₀ μ,
    fun _ hρ ↦ hρ.eq_lagrangianSolution hα hT⟩

end UniquenessWeak

/-! ### 2. Regularity transfers to weak solutions and joint non-vacuity benchmark -/

section WeakRegularity

attribute [local instance] Measure.Subtype.measureSpace

/-- Preservation of zero singular continuous part along any measure-valued weak solution when `ρ₀`
and `μ` have zero singular continuous part. -/
theorem IsWeakSolution.hasZeroSingularContinuousPart {α : ℝ → ℝ} {L T : ℝ}
    (hα : IsVelocityLaw α L) (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hρ : IsWeakSolution α T ρ₀ μ ρ) (hρ₀ : HasZeroSingularContinuousPart ρ₀)
    (hμ : HasZeroSingularContinuousPart μ) (t : Icc (0 : ℝ) T) :
    HasZeroSingularContinuousPart (ρ t) := by
  rw [hρ.eq_lagrangianSolution hα hT]
  exact lagrangianSolution_hasZeroSingularContinuousPart hα hT hρ₀ hμ t

/-- Every measure-valued weak solution `t ↦ ρ_t` is continuous in time under the hat-weighted
seminorm `phiSeminorm`. -/
theorem IsWeakSolution.phiSeminorm_continuous {α : ℝ → ℝ} {L T : ℝ}
    (hα : IsVelocityLaw α L) (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hρ : IsWeakSolution α T ρ₀ μ ρ) :
    ∀ t₀ : Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t : Icc (0 : ℝ) T, |(t : ℝ) - t₀| < δ →
      phiSeminorm
        ((ρ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (ρ t₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  rw [hρ.eq_lagrangianSolution hα hT]
  exact phiSeminorm_lagrangianSolution_continuous hα hT ρ₀ μ

/-- Small-time almost continuity in initial data under `phiSeminorm` for any two weak solutions
sharing the boundary influx `μ`. -/
theorem IsWeakSolution.exists_pos_phiSeminorm_lt {α : ℝ → ℝ} {L T : ℝ}
    (hα : IsVelocityLaw α L) (hT : 0 ≤ T) {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ρ₀ ρ₁ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {ρ ρ' : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hρ : IsWeakSolution α T ρ₀ μ ρ) (hρ' : IsWeakSolution α T ρ₁ μ ρ')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ τ > 0, ∀ t : Icc (0 : ℝ) T,
      phiSeminorm ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (ρ₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < δ →
      (t : ℝ) < τ →
      phiSeminorm
        ((ρ' t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (ρ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  rw [hρ.eq_lagrangianSolution hα hT, hρ'.eq_lagrangianSolution hα hT]
  exact exists_pos_phiSeminorm_lagrangianSolution_lt hα hT μ ρ₀ ρ₁ hε

/-- Joint non-vacuity benchmark for weak solutions: the unique global solution
`Φ = lagrangianSolution ... benchmarkMixedState benchmarkMixedInflux` simultaneously satisfies
`IsLagrangianSolution` and `IsWeakSolution` on `[0, 2]`, is unique among all weak solutions,
preserves `HasZeroSingularContinuousPart`, and realizes both time continuity and small-time almost
continuity in initial data under `phiSeminorm` against the distinct mixed initial state
`ρ₁ = benchmarkMixedState + finiteDiracIco 0` (which satisfies `phiSeminorm (ρ₁ - ρ₀) = 0 < δ` for
every `δ > 0`). -/
theorem weakSolution_joint_nonvacuity_benchmark :
    let ρ₁ := benchmarkMixedState + finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩
    let Φ := lagrangianSolution isVelocityLaw_canonicalVelocity
      (by norm_num : (0 : ℝ) ≤ 2) benchmarkMixedState benchmarkMixedInflux
    let Φ₁ := lagrangianSolution isVelocityLaw_canonicalVelocity
      (by norm_num : (0 : ℝ) ≤ 2) ρ₁ benchmarkMixedInflux
    IsLagrangianSolution canonicalVelocity 2 benchmarkMixedState benchmarkMixedInflux Φ ∧
      IsWeakSolution canonicalVelocity 2 benchmarkMixedState benchmarkMixedInflux Φ ∧
      (∀ Ψ, IsWeakSolution canonicalVelocity 2 benchmarkMixedState benchmarkMixedInflux Ψ →
        Ψ = Φ) ∧
      (∀ t : Icc (0 : ℝ) 2, HasZeroSingularContinuousPart (Φ t)) ∧
      (∀ t₀ : Icc (0 : ℝ) 2, ∀ ε > 0, ∃ δ > 0, ∀ t : Icc (0 : ℝ) 2, |(t : ℝ) - t₀| < δ →
        phiSeminorm
          ((Φ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
            (Φ t₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∃ τ > 0, ∀ t : Icc (0 : ℝ) 2,
        phiSeminorm ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < δ →
        (t : ℝ) < τ →
        phiSeminorm
          ((Φ₁ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
            (Φ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε) := by
  intro ρ₁ Φ Φ₁
  have hL : IsLagrangianSolution canonicalVelocity 2 benchmarkMixedState benchmarkMixedInflux Φ :=
    lagrangianSolution_spec isVelocityLaw_canonicalVelocity (by norm_num)
      benchmarkMixedState benchmarkMixedInflux
  have hW : IsWeakSolution canonicalVelocity 2 benchmarkMixedState benchmarkMixedInflux Φ :=
    hL.isWeakSolution isVelocityLaw_canonicalVelocity
  have hW₁ : IsWeakSolution canonicalVelocity 2 ρ₁ benchmarkMixedInflux Φ₁ :=
    lagrangianSolution_isWeakSolution isVelocityLaw_canonicalVelocity (by norm_num)
      ρ₁ benchmarkMixedInflux
  refine ⟨hL, hW, fun Ψ hΨ ↦ hΨ.eq_lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num),
    fun t ↦ hW.hasZeroSingularContinuousPart isVelocityLaw_canonicalVelocity (by norm_num)
      regularity_joint_nonvacuity_benchmark.2.2.1
      regularity_joint_nonvacuity_benchmark.2.2.2.1 t,
    hW.phiSeminorm_continuous isVelocityLaw_canonicalVelocity (by norm_num),
    fun ε hε ↦ hW.exists_pos_phiSeminorm_lt isVelocityLaw_canonicalVelocity (by norm_num) hW₁ hε⟩

end WeakRegularity

end Papers.arxiv_1903_00797
