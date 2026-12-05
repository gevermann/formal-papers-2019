module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Staerman, Pavlo Mozharovskyi, and Stephan Clémençon, "The Area of the Convex Hull of
Sampled Curves: a Robust Functional Statistical Depth Measure", arXiv:1910.04085 (v1, 2019),
https://arxiv.org/abs/1910.04085v1. Original paper copyright (c) 2019 Guillaume Staerman, Pavlo
Mozharovskyi, and Stephan Clémençon, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1910_04085.Counterexamples

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Non-Maximality at the Center Counterexamples for ACH Functional Depth

This module proves that neither the degree-`2` population ACH depth `achDepth 2`
nor the average population ACH depth `avgAchDepth 2` satisfies maximality at the
center of symmetry `IsMaximalAtCenterDepth` (Proposition 3.1, Appendix A.5.1,
 of Staerman, Mozharovskyi, and Clémençon, `arXiv:1910.04085v1`):

- `not_isMaximalAtCenterDepth_achDepth_two`
- `not_isMaximalAtCenterDepth_avgAchDepth_two`

Both results are witnessed by a non-atomic (`NullSingletonClass`) probability distribution
`symmWProb` on `Curve` that is centrally symmetric around `0`
(`IsPointSymmetricAround symmWProb 0`) yet achieves strictly greater depth at the W-shaped curve
`wCurve` than at `0`.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v1`).

- Proposition 3.1, Appendix A.5.1 (`Maximality at the center`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1910_04085

/-! ### W-Shaped Curve and Piecewise Convex Envelope -/

private noncomputable def wCurve : Curve where
  toFun t := 1 / 2 + abs (1 - 4 * |(t : ℝ) - 1 / 2|) / 2
  continuous_toFun := continuous_const.add
    (((continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.sub continuous_const).abs)).abs).div_const 2)

@[simp]
private lemma wCurve_apply (t : Set.Icc (0 : ℝ) 1) :
    wCurve t = 1 / 2 + abs (1 - 4 * |(t : ℝ) - 1 / 2|) / 2 :=
  rfl

private noncomputable def loW (t : ℝ) : ℝ := max (1 - 2 * t) (max (1 / 2) (2 * t - 1))

private lemma convexOn_Icc_loW : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) loW := by
  have haff (m q : ℝ) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ m * t + q) :=
    ⟨convex_Icc 0 1, fun t₁ _ t₂ _ a b _ _ hab ↦ le_of_eq (by
      simp only [smul_eq_mul]
      calc m * (a * t₁ + b * t₂) + q
          = m * (a * t₁ + b * t₂) + (a + b) * q := by rw [hab, one_mul]
        _ = a * (m * t₁ + q) + b * (m * t₂ + q) := by ring)⟩
  have hfun : loW =
      ((fun t ↦ (-2) * t + 1) ⊔ ((fun _ ↦ (1 / 2 : ℝ)) ⊔ (fun t ↦ 2 * t + (-1)))) := by
    ext t
    change max (1 - 2 * t) (max (1 / 2) (2 * t - 1)) =
      max ((-2) * t + 1) (max (1 / 2) (2 * t + (-1)))
    ring_nf
  rw [hfun]
  exact (haff (-2) 1).sup ((convexOn_const (1 / 2) (convex_Icc 0 1)).sup (haff 2 (-1)))

private lemma continuous_loW : Continuous loW :=
  ((continuous_const.sub (continuous_const.mul continuous_id)).max
    (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)))

private lemma loW_le_wCurve (t : Set.Icc (0 : ℝ) 1) : loW (t : ℝ) ≤ wCurve t := by
  have h1 : 1 / 2 - (t : ℝ) ≤ |(t : ℝ) - 1 / 2| := by
    rw [← neg_sub (t : ℝ) (1 / 2)]
    exact neg_le_abs _
  have h2 : (t : ℝ) - 1 / 2 ≤ |(t : ℝ) - 1 / 2| := le_abs_self _
  have h3 : 4 * |(t : ℝ) - 1 / 2| - 1 ≤ abs (1 - 4 * |(t : ℝ) - 1 / 2|) := by
    rw [← neg_sub 1 (4 * |(t : ℝ) - 1 / 2|)]
    exact neg_le_abs _
  refine max_le ?_ (max_le ?_ ?_) <;> simp only [wCurve_apply]
  · linarith
  · linarith [abs_nonneg (1 - 4 * |(t : ℝ) - 1 / 2|)]
  · linarith

private lemma wCurve_le_one (t : Set.Icc (0 : ℝ) 1) : wCurve t ≤ 1 := by
  have ht : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have h0 : 0 ≤ |(t : ℝ) - 1 / 2| := abs_nonneg _
  have habs : abs (1 - 4 * |(t : ℝ) - 1 / 2|) ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [wCurve_apply]
  linarith

private lemma loW_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : loW t ≤ 1 :=
  max_le (by linarith [ht.1]) (max_le (by norm_num) (by linarith [ht.2]))

private lemma integral_Icc_one_sub_loW :
    ∫ t in Set.Icc (0 : ℝ) 1, (1 - loW t) = 3 / 8 := by
  let f : ℝ → ℝ := fun t ↦ 1 - loW t
  have hf_cont : Continuous f := continuous_const.sub continuous_loW
  have h01 : ∫ t in (0 : ℝ)..(1 / 4), f t =
      (2 * ((1 / 4) * (1 / 4) / 2) + 0 * (1 / 4)) - (2 * (0 * 0 / 2) + 0 * 0) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    have hm1 : max (1 / 2 : ℝ) (2 * t - 1) ≤ 1 - 2 * t := max_le (by linarith [ht.2])
      (by linarith [ht.2])
    simp only [f, loW, max_eq_left hm1]
    ring
  have h13 : ∫ t in (1 / 4 : ℝ)..(3 / 4), f t =
      (0 * ((3 / 4) * (3 / 4) / 2) + (1 / 2) * (3 / 4)) -
      (0 * ((1 / 4) * (1 / 4) / 2) + (1 / 2) * (1 / 4)) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    have hm1 : (2 * t - 1 : ℝ) ≤ 1 / 2 := by linarith [ht.2]
    have hm2 : (1 - 2 * t : ℝ) ≤ 1 / 2 := by linarith [ht.1]
    simp only [f, loW, max_eq_left hm1, max_eq_right hm2]
    ring
  have h34 : ∫ t in (3 / 4 : ℝ)..1, f t =
      (-2 * (1 * 1 / 2) + 2 * 1) - (-2 * ((3 / 4) * (3 / 4) / 2) + 2 * (3 / 4)) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    have hm1 : (1 / 2 : ℝ) ≤ 2 * t - 1 := by linarith [ht.1]
    have hm2 : 1 - 2 * t ≤ 2 * t - 1 := by linarith [ht.1]
    simp only [f, loW, max_eq_right hm1, max_eq_right hm2]
    ring
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.continuousOn.intervalIntegrable (a := (0 : ℝ)) (b := 1 / 4))
    (hf_cont.continuousOn.intervalIntegrable (a := (1 / 4 : ℝ)) (b := 3 / 4))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.continuousOn.intervalIntegrable (a := (0 : ℝ)) (b := 3 / 4))
    (hf_cont.continuousOn.intervalIntegrable (a := (3 / 4 : ℝ)) (b := 1))
  change ∫ t in Set.Icc (0 : ℝ) 1, f t = 3 / 8
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← hadj2, ← hadj1, h01, h13, h34]
  norm_num

private lemma volumeReal_wUpper_le {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) {δ₁ δ₂ : ℝ}
    (hxs : ∀ k : Fin j, ∃ δ, δ₁ ≤ δ ∧ δ ≤ δ₂ ∧
      ∀ t : Set.Icc (0 : ℝ) 1, xs k t = wCurve t + δ) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      3 / 8 + (δ₂ - δ₁) := by
  let lo : ℝ → ℝ := fun t ↦ loW t + δ₁
  let hi : ℝ → ℝ := fun _ ↦ 1 + δ₂
  have hlo_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) lo :=
    convexOn_Icc_loW.add (convexOn_const δ₁ (convex_Icc 0 1))
  have hle : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) := by
    refine volumeReal_hullGraphBody_le_integral hj xs
      (continuous_loW.add continuous_const).measurable
      measurable_const hlo_conv (concaveOn_const (1 + δ₂) (convex_Icc 0 1)) ?_ ?_
      (continuous_loW.add continuous_const).continuousOn.integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
    · intro k t
      obtain ⟨δ, h1, _, hk⟩ := hxs k
      dsimp only [lo]
      linarith [loW_le_wCurve t, hk t]
    · intro k t
      obtain ⟨δ, _, h2, hk⟩ := hxs k
      dsimp only [hi]
      linarith [wCurve_le_one t, hk t]
  have hint : ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) = 3 / 8 + (δ₂ - δ₁) := by
    have hfun : (fun t : ℝ ↦ hi t - lo t) = fun t ↦ (1 - loW t) + (δ₂ - δ₁) := by
      ext t
      dsimp only [lo, hi]
      ring
    rw [hfun, integral_add (f := fun t ↦ 1 - loW t) (g := fun _ ↦ δ₂ - δ₁)
      (continuous_const.sub continuous_loW).continuousOn.integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne)), integral_Icc_one_sub_loW]
    simp
  exact hle.trans_eq hint

private lemma volumeReal_wLower_le {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) {δ₁ δ₂ : ℝ}
    (hxs : ∀ k : Fin j, ∃ δ, δ₁ ≤ δ ∧ δ ≤ δ₂ ∧
      ∀ t : Set.Icc (0 : ℝ) 1, xs k t = -(wCurve t + δ)) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      3 / 8 + (δ₂ - δ₁) := by
  let lo : ℝ → ℝ := fun _ ↦ -1 - δ₂
  let hi : ℝ → ℝ := fun t ↦ -loW t - δ₁
  have hhi_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) hi := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    simp only [hi, smul_eq_mul]
    have hpt : loW (a * t₁ + b * t₂) ≤ a * loW t₁ + b * loW t₂ := by
      simpa only [smul_eq_mul] using convexOn_Icc_loW.2 ht₁ ht₂ ha hb hab
    calc a * (-loW t₁ - δ₁) + b * (-loW t₂ - δ₁)
        = -(a * loW t₁ + b * loW t₂) - (a + b) * δ₁ := by ring
      _ ≤ -loW (a * t₁ + b * t₂) - (a + b) * δ₁ := sub_le_sub_right (neg_le_neg hpt) _
      _ = -loW (a * t₁ + b * t₂) - δ₁ := by rw [hab, one_mul]
  have hle : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) := by
    refine volumeReal_hullGraphBody_le_integral hj xs measurable_const
      (continuous_loW.neg.sub continuous_const).measurable
      (convexOn_const (-1 - δ₂) (convex_Icc 0 1)) hhi_conc ?_ ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (continuous_loW.neg.sub continuous_const).continuousOn.integrableOn_Icc
    · intro k t
      obtain ⟨δ, _, h2, hk⟩ := hxs k
      dsimp only [lo]
      linarith [wCurve_le_one t, hk t]
    · intro k t
      obtain ⟨δ, h1, _, hk⟩ := hxs k
      dsimp only [hi]
      linarith [loW_le_wCurve t, hk t]
  have hint : ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) = 3 / 8 + (δ₂ - δ₁) := by
    have hfun : (fun t : ℝ ↦ hi t - lo t) = fun t ↦ (1 - loW t) + (δ₂ - δ₁) := by
      ext t
      dsimp only [lo, hi]
      ring
    rw [hfun, integral_add (f := fun t ↦ 1 - loW t) (g := fun _ ↦ δ₂ - δ₁)
      (continuous_const.sub continuous_loW).continuousOn.integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne)), integral_Icc_one_sub_loW]
    simp
  exact hle.trans_eq hint

private lemma loW_affine_mem_convexHull {S : Set (EuclideanSpace ℝ (Fin 2))}
    {y0 y1 : ℝ} (h0 : planePt 0 y0 ∈ convexHull ℝ S)
    (h14 : planePt (1 / 4) y1 ∈ convexHull ℝ S)
    (h34 : planePt (3 / 4) y1 ∈ convexHull ℝ S)
    (h1 : planePt 1 y0 ∈ convexHull ℝ S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    planePt t (y1 + (y0 - y1) * (2 * loW t - 1)) ∈ convexHull ℝ S := by
  rcases le_total t (1 / 4) with ht14 | ht14
  · have hm : max (1 / 2 : ℝ) (2 * t - 1) ≤ 1 - 2 * t := max_le (by linarith) (by linarith)
    have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 4 * t)
      (by linarith : 4 * t ≤ 1) h0 h14
    convert hseg using 2
    · ring
    · simp only [loW, max_eq_left hm]; ring
  · rcases le_total t (3 / 4) with ht34 | ht34
    · have hm1 : (2 * t - 1 : ℝ) ≤ 1 / 2 := by linarith
      have hm2 : (1 - 2 * t : ℝ) ≤ 1 / 2 := by linarith
      have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 2 * (t - 1 / 4))
        (by linarith : 2 * (t - 1 / 4) ≤ 1) h14 h34
      convert hseg using 2
      · ring
      · simp only [loW, max_eq_left hm1, max_eq_right hm2]; ring
    · have hm1 : (1 / 2 : ℝ) ≤ 2 * t - 1 := by linarith
      have hm2 : (1 - 2 * t : ℝ) ≤ 2 * t - 1 := by linarith
      have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 4 * (t - 3 / 4))
        (by linarith : 4 * (t - 3 / 4) ≤ 1) h34 h1
      convert hseg using 2
      · ring
      · simp only [loW, max_eq_right hm1, max_eq_right hm2]; ring

private lemma le_volumeReal_wUpper {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) (k : Fin j) (δ : ℝ)
    (hk : ∀ t : Set.Icc (0 : ℝ) 1, xs k t = wCurve t + δ) :
    3 / 8 ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : planePt 0 (1 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp; norm_num)
  have h14 : planePt (1 / 4) (1 / 2 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp; norm_num)
  have h34 : planePt (3 / 4) (1 / 2 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨3 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp; norm_num)
  have h1 : planePt 1 (1 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp; norm_num)
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ loW (p 0) + δ ≤ p 1 ∧ p 1 ≤ 1 + δ}
  have hsub : R ⊆ (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [R]
    refine verticalBand_subset_hullGraphBody hj xs
      (lo := fun t ↦ loW t + δ) (hi := fun _ ↦ 1 + δ) ?_ ?_
    · rintro t ⟨ht0, ht1⟩
      have hmem := loW_affine_mem_convexHull h0 h14 h34 h1 ht0 ht1
      convert hmem using 2; ring
    · rintro t ⟨ht0, ht1⟩
      have hseg := planePt_seg_mem_convexHull ht0 ht1 h0 h1
      convert hseg using 2 <;> ring
  have hvol_R : volume.real R = 3 / 8 := by
    have hvol_eq : volume.real {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ loW (p 0) + δ ≤ p 1 ∧ p 1 ≤ 1 + δ} = 3 / 8 := by
      rw [EuclideanSpace.volumeReal_region_Icc (lo := fun t ↦ loW t + δ) (hi := fun _ ↦ 1 + δ)
        (continuous_loW.add continuous_const).measurable measurable_const
        (fun t ht ↦ by linarith [loW_le_one ht])
        (continuous_loW.add continuous_const).continuousOn.integrableOn_Icc
        (integrableOn_const (hs := measure_Icc_lt_top.ne))]
      have hfun : (fun t : ℝ ↦ (1 + δ) - (loW t + δ)) = fun t ↦ 1 - loW t := by ext t; ring
      rw [hfun, integral_Icc_one_sub_loW]
    exact hvol_eq
  exact hvol_R ▸ measureReal_mono hsub (hullGraphBody hj xs).isCompact.measure_ne_top

private lemma le_volumeReal_wLower {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) (k : Fin j) (δ : ℝ)
    (hk : ∀ t : Set.Icc (0 : ℝ) 1, xs k t = -(wCurve t + δ)) :
    3 / 8 ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : planePt 0 (-1 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  have h14 : planePt (1 / 4) (-1 / 2 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  have h34 : planePt (3 / 4) (-1 / 2 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨3 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  have h1 : planePt 1 (-1 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ -1 - δ ≤ p 1 ∧ p 1 ≤ -loW (p 0) - δ}
  have hsub : R ⊆ (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [R]
    refine verticalBand_subset_hullGraphBody hj xs
      (lo := fun _ ↦ -1 - δ) (hi := fun t ↦ -loW t - δ) ?_ ?_
    · rintro t ⟨ht0, ht1⟩
      have hseg := planePt_seg_mem_convexHull ht0 ht1 h0 h1
      convert hseg using 2 <;> ring
    · rintro t ⟨ht0, ht1⟩
      have hmem := loW_affine_mem_convexHull h0 h14 h34 h1 ht0 ht1
      convert hmem using 2; ring
  have hvol_R : volume.real R = 3 / 8 := by
    have hvol_eq : volume.real {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ -1 - δ ≤ p 1 ∧ p 1 ≤ -loW (p 0) - δ} = 3 / 8 := by
      rw [EuclideanSpace.volumeReal_region_Icc (lo := fun _ ↦ -1 - δ) (hi := fun t ↦ -loW t - δ)
        measurable_const (continuous_loW.neg.sub continuous_const).measurable
        (fun t ht ↦ by linarith [loW_le_one ht])
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (continuous_loW.neg.sub continuous_const).continuousOn.integrableOn_Icc]
      have hfun : (fun t : ℝ ↦ (-loW t - δ) - (-1 - δ)) = fun t ↦ 1 - loW t := by ext t; ring
      rw [hfun, integral_Icc_one_sub_loW]
    exact hvol_eq
  exact hvol_R ▸ measureReal_mono hsub (hullGraphBody hj xs).isCompact.measure_ne_top

/-! ### Uniform `[0, 1]` Split-Integral Helpers -/

private lemma uniformIcc01_null_half :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
      {u | u ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u ∉ Set.Ioc (1 / 2 : ℝ) 1} = 0 := by
  have hsub : {u | u ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u ∉ Set.Ioc (1 / 2 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆
      {(1 / 2 : ℝ)} := by
    intro u ⟨⟨hu0, hu1⟩, huIcc⟩
    rw [Set.mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hu0 ⟨huIcc.1, hlt⟩
    · exact hu1 ⟨hgt, huIcc.2⟩
  rw [uniformIccProb_apply zero_lt_one, measure_mono_null hsub (measure_singleton _), mul_zero]

private lemma uniformIcc01_half_left :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ) (Set.Ico 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  have hinter : Set.Ico (0 : ℝ) (1 / 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (1 / 2) :=
    Set.inter_eq_left.mpr fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
  rw [uniformIccProb_apply zero_lt_one, hinter, Real.volume_Ico]
  norm_num

private lemma uniformIcc01_half_right :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ) (Set.Ioc (1 / 2) 1) = ENNReal.ofReal (1 / 2) := by
  have hinter : Set.Ioc (1 / 2 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2) 1 :=
    Set.inter_eq_left.mpr fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
  rw [uniformIccProb_apply zero_lt_one, hinter, Real.volume_Ioc]
  norm_num

private lemma integrable_uniformIcc_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : Set ℝ) (hs : MeasurableSet s) (c : ℝ) :
    Integrable (s.indicator (fun _ ↦ c)) μ :=
  (integrable_indicator_iff hs).mpr (integrable_const c).integrableOn

private lemma integral_uniformIcc01_le_of_split {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ u : ℝ, 0 ≤ f u) (hf_le : ∀ u : ℝ, f u ≤ 1) {c₀ c₁ : ℝ}
    (hc0 : ∀ u ∈ Set.Ico (0 : ℝ) (1 / 2), f u ≤ c₀)
    (hc1 : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) 1, f u ≤ c₁) :
    ∫ u : ℝ, f u ∂(uniformIccProb 0 1 zero_lt_one : Measure ℝ) ≤ (c₀ + c₁) / 2 := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let E : Set ℝ := {u | u ∉ A₀ ∧ u ∉ A₁}
  have hE_meas : MeasurableSet E := measurableSet_Ico.compl.inter measurableSet_Ioc.compl
  let g : ℝ → ℝ := fun u ↦
    A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u + E.indicator (fun _ ↦ 1) u
  have hfg : ∀ u : ℝ, f u ≤ g u := fun u ↦ by
    by_cases hu0 : u ∈ A₀
    · have hu1 : u ∉ A₁ := fun h ↦ by linarith [hu0.2, h.1]
      have huE : u ∉ E := fun h ↦ h.1 hu0
      simp only [g, Set.indicator_of_mem hu0, Set.indicator_of_notMem hu1,
        Set.indicator_of_notMem huE, add_zero]
      exact hc0 u hu0
    · by_cases hu1 : u ∈ A₁
      · have huE : u ∉ E := fun h ↦ h.2 hu1
        simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_mem hu1,
          Set.indicator_of_notMem huE, zero_add, add_zero]
        exact hc1 u hu1
      · have huE : u ∈ E := ⟨hu0, hu1⟩
        simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_notMem hu1,
          Set.indicator_of_mem huE, zero_add]
        exact hf_le u
  have hint_f : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hf_nonneg u], hf_le u⟩)
  have hint_0 := integrable_uniformIcc_const (μ := μ) A₀ measurableSet_Ico c₀
  have hint_1 := integrable_uniformIcc_const (μ := μ) A₁ measurableSet_Ioc c₁
  have hint_E := integrable_uniformIcc_const (μ := μ) E hE_meas (1 : ℝ)
  have hmono : ∫ u, f u ∂μ ≤
      ∫ u, ((A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u) +
        E.indicator (fun _ ↦ 1) u) ∂μ :=
    integral_mono hint_f ((hint_0.add hint_1).add hint_E) hfg
  rw [integral_add (f := fun u ↦ A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u)
      (g := E.indicator (fun _ ↦ 1)) (hint_0.add hint_1) hint_E,
    integral_add (f := A₀.indicator (fun _ ↦ c₀)) (g := A₁.indicator (fun _ ↦ c₁)) hint_0 hint_1,
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ioc,
    integral_indicator hE_meas, setIntegral_const, setIntegral_const, setIntegral_const,
    Measure.real, Measure.real, Measure.real, uniformIcc01_half_left,
    uniformIcc01_half_right, uniformIcc01_null_half] at hmono
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_zero, zero_mul, add_zero] at hmono
  linarith

private lemma le_integral_uniformIcc01_of_split {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ u : ℝ, 0 ≤ f u) (hf_le : ∀ u : ℝ, f u ≤ 1) {c₀ c₁ : ℝ}
    (hc0 : ∀ u ∈ Set.Ico (0 : ℝ) (1 / 2), c₀ ≤ f u)
    (hc1 : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) 1, c₁ ≤ f u) :
    (c₀ + c₁) / 2 ≤ ∫ u : ℝ, f u ∂(uniformIccProb 0 1 zero_lt_one : Measure ℝ) := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let g : ℝ → ℝ := fun u ↦ A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u
  have hgf : ∀ u : ℝ, g u ≤ f u := fun u ↦ by
    by_cases hu0 : u ∈ A₀
    · have hu1 : u ∉ A₁ := fun h ↦ by linarith [hu0.2, h.1]
      simp only [g, Set.indicator_of_mem hu0, Set.indicator_of_notMem hu1, add_zero]
      exact hc0 u hu0
    · by_cases hu1 : u ∈ A₁
      · simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_mem hu1, zero_add]
        exact hc1 u hu1
      · simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_notMem hu1, add_zero]
        exact hf_nonneg u
  have hint_f : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hf_nonneg u], hf_le u⟩)
  have hint_0 := integrable_uniformIcc_const (μ := μ) A₀ measurableSet_Ico c₀
  have hint_1 := integrable_uniformIcc_const (μ := μ) A₁ measurableSet_Ioc c₁
  have hmono : ∫ u, (A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u) ∂μ ≤
      ∫ u, f u ∂μ :=
    integral_mono (hint_0.add hint_1) hint_f hgf
  rw [integral_add (f := A₀.indicator (fun _ ↦ c₀)) (g := A₁.indicator (fun _ ↦ c₁)) hint_0 hint_1,
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    uniformIcc01_half_left, uniformIcc01_half_right] at hmono
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmono
  linarith

private noncomputable def pi2Rect (P Q : Set ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun k : Fin 2 ↦ if k = 0 then P else Q)

private lemma pi2Rect_mem_iff (P Q : Set ℝ) (u : Fin 2 → ℝ) :
    u ∈ pi2Rect P Q ↔ u 0 ∈ P ∧ u 1 ∈ Q := by
  simp only [pi2Rect, Set.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> simp [h0, h1]⟩

private lemma measurableSet_pi2Rect {P Q : Set ℝ} (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    MeasurableSet (pi2Rect P Q) :=
  MeasurableSet.univ_pi fun k ↦ by fin_cases k <;> simp [hP, hQ]

private lemma pi2Rect_real {P Q : Set ℝ}
    (hP : (uniformIccProb 0 1 zero_lt_one : Measure ℝ) P = ENNReal.ofReal (1 / 2))
    (hQ : (uniformIccProb 0 1 zero_lt_one : Measure ℝ) Q = ENNReal.ofReal (1 / 2)) :
    (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))).real (pi2Rect P Q) =
      1 / 4 := by
  rw [Measure.real, pi2Rect, Measure.pi_pi, Fin.prod_univ_two]
  simp [hP, hQ]
  norm_num

private noncomputable def split2DStep (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₀₀) u +
  (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₀₁) u +
  (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₁₀) u +
  (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₁₁) u

private lemma integrable_pi2Rect_const {P Q : Set ℝ} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (c : ℝ) :
    Integrable ((pi2Rect P Q).indicator (fun _ ↦ c))
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
  (integrable_indicator_iff (measurableSet_pi2Rect hP hQ)).mpr (integrable_const c).integrableOn

private lemma integrable_split2DStep (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) :
    Integrable (split2DStep c₀₀ c₀₁ c₁₀ c₁₁)
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
  (((integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2)) (Q := Set.Ico (0 : ℝ) (1 / 2))
      measurableSet_Ico measurableSet_Ico c₀₀).add
    (integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2)) (Q := Set.Ioc (1 / 2 : ℝ) 1)
      measurableSet_Ico measurableSet_Ioc c₀₁)).add
    (integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1) (Q := Set.Ico (0 : ℝ) (1 / 2))
      measurableSet_Ioc measurableSet_Ico c₁₀)).add
    (integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1) (Q := Set.Ioc (1 / 2 : ℝ) 1)
      measurableSet_Ioc measurableSet_Ioc c₁₁)

private lemma integral_split2DStep (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) :
    ∫ u : Fin 2 → ℝ, split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u
      ∂Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ)) =
      (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4 := by
  let f00 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₀₀)
  let f01 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₀₁)
  let f10 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₁₀)
  let f11 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₁₁)
  have hi00 : Integrable f00
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2))
      (Q := Set.Ico (0 : ℝ) (1 / 2)) measurableSet_Ico measurableSet_Ico c₀₀
  have hi01 : Integrable f01
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2))
      (Q := Set.Ioc (1 / 2 : ℝ) 1) measurableSet_Ico measurableSet_Ioc c₀₁
  have hi10 : Integrable f10
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1)
      (Q := Set.Ico (0 : ℝ) (1 / 2)) measurableSet_Ioc measurableSet_Ico c₁₀
  have hi11 : Integrable f11
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1)
      (Q := Set.Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc measurableSet_Ioc c₁₁
  have hfun : split2DStep c₀₀ c₀₁ c₁₀ c₁₁ = fun u ↦ ((f00 u + f01 u) + f10 u) + f11 u := rfl
  rw [hfun,
    integral_add (f := fun u ↦ (f00 u + f01 u) + f10 u) (g := f11)
      ((hi00.add hi01).add hi10) hi11,
    integral_add (f := fun u ↦ f00 u + f01 u) (g := f10) (hi00.add hi01) hi10,
    integral_add (f := f00) (g := f01) hi00 hi01]
  simp only [f00, f01, f10, f11,
    integral_indicator (measurableSet_pi2Rect measurableSet_Ico measurableSet_Ico),
    integral_indicator (measurableSet_pi2Rect measurableSet_Ico measurableSet_Ioc),
    integral_indicator (measurableSet_pi2Rect measurableSet_Ioc measurableSet_Ico),
    integral_indicator (measurableSet_pi2Rect measurableSet_Ioc measurableSet_Ioc),
    setIntegral_const, smul_eq_mul,
    pi2Rect_real uniformIcc01_half_left uniformIcc01_half_left,
    pi2Rect_real uniformIcc01_half_left uniformIcc01_half_right,
    pi2Rect_real uniformIcc01_half_right uniformIcc01_half_left,
    pi2Rect_real uniformIcc01_half_right uniformIcc01_half_right]
  ring

private lemma split2DStep_eq_of_mem {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ} {u : Fin 2 → ℝ}
    (hu0 : u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hu1 : u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u =
      if u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) then
        (if u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) then c₀₀ else c₀₁)
      else (if u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) then c₁₀ else c₁₁) := by
  let A₀ := Set.Ico (0 : ℝ) (1 / 2)
  let A₁ := Set.Ioc (1 / 2 : ℝ) 1
  rcases hu0 with h0 | h0 <;> rcases hu1 with h1 | h1
  · have hn0 : u 0 ∉ A₁ := fun h ↦ by linarith [h0.2, h.1]
    have hn1 : u 1 ∉ A₁ := fun h ↦ by linarith [h1.2, h.1]
    have m00 : u ∈ pi2Rect A₀ A₀ := (pi2Rect_mem_iff A₀ A₀ u).mpr ⟨h0, h1⟩
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ hn1 ((pi2Rect_mem_iff A₀ A₁ u).mp h).2
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₀ u).mp h).1
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₁ u).mp h).1
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 h0 h1 ⊢
    rw [Set.indicator_of_mem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h0),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1)]
    ring
  · have hn0 : u 0 ∉ A₁ := fun h ↦ by linarith [h0.2, h.1]
    have hn1 : u 1 ∉ A₀ := fun h ↦ by linarith [h1.1, h.2]
    have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ hn1 ((pi2Rect_mem_iff A₀ A₀ u).mp h).2
    have m01 : u ∈ pi2Rect A₀ A₁ := (pi2Rect_mem_iff A₀ A₁ u).mpr ⟨h0, h1⟩
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₀ u).mp h).1
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₁ u).mp h).1
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 h0 hn1 ⊢
    rw [Set.indicator_of_notMem m00, Set.indicator_of_mem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h0),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn1 hp)]
    ring
  · have hn0 : u 0 ∉ A₀ := fun h ↦ by linarith [h0.1, h.2]
    have hn1 : u 1 ∉ A₁ := fun h ↦ by linarith [h1.2, h.1]
    have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).1
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₁ u).mp h).1
    have m10 : u ∈ pi2Rect A₁ A₀ := (pi2Rect_mem_iff A₁ A₀ u).mpr ⟨h0, h1⟩
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ hn1 ((pi2Rect_mem_iff A₁ A₁ u).mp h).2
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 hn0 h1 ⊢
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_mem m10, Set.indicator_of_notMem m11,
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn0 hp),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1)]
    ring
  · have hn0 : u 0 ∉ A₀ := fun h ↦ by linarith [h0.1, h.2]
    have hn1 : u 1 ∉ A₀ := fun h ↦ by linarith [h1.1, h.2]
    have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).1
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₁ u).mp h).1
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ hn1 ((pi2Rect_mem_iff A₁ A₀ u).mp h).2
    have m11 : u ∈ pi2Rect A₁ A₁ := (pi2Rect_mem_iff A₁ A₁ u).mpr ⟨h0, h1⟩
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 hn0 hn1 ⊢
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_mem m11,
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn0 hp),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn1 hp)]
    ring

private lemma split2DStep_eq_zero_of_not_mem {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ} {u : Fin 2 → ℝ}
    (hu : (u 0 ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u 0 ∉ Set.Ioc (1 / 2 : ℝ) 1) ∨
      (u 1 ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u 1 ∉ Set.Ioc (1 / 2 : ℝ) 1)) :
    split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u = 0 := by
  let A₀ := Set.Ico (0 : ℝ) (1 / 2)
  let A₁ := Set.Ioc (1 / 2 : ℝ) 1
  rcases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ h0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).1
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ h0 ((pi2Rect_mem_iff A₀ A₁ u).mp h).1
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ h1 ((pi2Rect_mem_iff A₁ A₀ u).mp h).1
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ h1 ((pi2Rect_mem_iff A₁ A₁ u).mp h).1
    dsimp only [split2DStep]
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11]
    ring
  · have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ h0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).2
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ h1 ((pi2Rect_mem_iff A₀ A₁ u).mp h).2
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ h0 ((pi2Rect_mem_iff A₁ A₀ u).mp h).2
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ h1 ((pi2Rect_mem_iff A₁ A₁ u).mp h).2
    dsimp only [split2DStep]
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11]
    ring

private lemma integral_uniformIcc01_pi2_le_of_split {F : (Fin 2 → ℝ) → ℝ}
    (hF_meas : Measurable F) (hF_nonneg : ∀ u, 0 ≤ F u) (hF_le : ∀ u, F u ≤ 1)
    {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (h00 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → F u ≤ c₀₀)
    (h01 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → F u ≤ c₀₁)
    (h10 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → F u ≤ c₁₀)
    (h11 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → F u ≤ c₁₁) :
    ∫ u : Fin 2 → ℝ, F u
      ∂Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ)) ≤
      (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4 := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let E : Set ℝ := {u | u ∉ A₀ ∧ u ∉ A₁}
  have hE_meas : MeasurableSet E := measurableSet_Ico.compl.inter measurableSet_Ioc.compl
  let E2 : Set (Fin 2 → ℝ) := pi2Rect E Set.univ ∪ pi2Rect Set.univ E
  have hE2_meas : MeasurableSet E2 :=
    (measurableSet_pi2Rect hE_meas MeasurableSet.univ).union
      (measurableSet_pi2Rect MeasurableSet.univ hE_meas)
  have hE2_null : ν E2 = 0 := by
    have h1 : ν (pi2Rect E Set.univ) = 0 := by
      dsimp only [ν, pi2Rect]
      rw [Measure.pi_pi, Fin.prod_univ_two]
      change μ E * μ Set.univ = 0
      rw [uniformIcc01_null_half, zero_mul]
    have h2 : ν (pi2Rect Set.univ E) = 0 := by
      dsimp only [ν, pi2Rect]
      rw [Measure.pi_pi, Fin.prod_univ_two]
      change μ Set.univ * μ E = 0
      rw [uniformIcc01_null_half, mul_zero]
    exact measure_union_null h1 h2
  have hFg : ∀ u, F u ≤ split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u + E2.indicator (fun _ ↦ 1) u := by
    intro u
    by_cases hE_u : u ∈ E2
    · have hbad : (u 0 ∉ A₀ ∧ u 0 ∉ A₁) ∨ (u 1 ∉ A₀ ∧ u 1 ∉ A₁) := by
        simpa only [E2, E, Set.mem_union, pi2Rect_mem_iff, Set.mem_univ, and_true, true_and,
          Set.mem_ofPred_eq] using hE_u
      rw [split2DStep_eq_zero_of_not_mem hbad, Set.indicator_of_mem hE_u, zero_add]
      exact hF_le u
    · have hgood : (u 0 ∈ A₀ ∨ u 0 ∈ A₁) ∧ (u 1 ∈ A₀ ∨ u 1 ∈ A₁) := by
        have h' := hE_u
        simp only [E2, E, Set.mem_union, pi2Rect_mem_iff, Set.mem_univ, and_true, true_and,
          Set.mem_ofPred_eq] at h'
        tauto
      rw [Set.indicator_of_notMem hE_u, add_zero, split2DStep_eq_of_mem hgood.1 hgood.2]
      split_ifs with h0 h1 h1
      · exact h00 u h0 h1
      · exact h01 u h0 (hgood.2.resolve_left h1)
      · exact h10 u (hgood.1.resolve_left h0) h1
      · exact h11 u (hgood.1.resolve_left h0) (hgood.2.resolve_left h1)
  have hint_F : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hF_nonneg u], hF_le u⟩)
  have hint_E2 : Integrable (E2.indicator (fun _ ↦ (1 : ℝ))) ν :=
    (integrable_indicator_iff hE2_meas).mpr (integrable_const (1 : ℝ)).integrableOn
  have hmono : ∫ u, F u ∂ν ≤
      ∫ u, (split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u + E2.indicator (fun _ ↦ (1 : ℝ)) u) ∂ν :=
    integral_mono hint_F ((integrable_split2DStep c₀₀ c₀₁ c₁₀ c₁₁).add hint_E2) hFg
  rw [integral_add (f := split2DStep c₀₀ c₀₁ c₁₀ c₁₁)
      (g := E2.indicator (fun _ ↦ (1 : ℝ)))
      (integrable_split2DStep c₀₀ c₀₁ c₁₀ c₁₁) hint_E2,
    integral_split2DStep, integral_indicator hE2_meas, setIntegral_const] at hmono
  have hreal0 : (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))).real
      E2 = 0 := by
    rw [Measure.real, show (Measure.pi (fun _ : Fin 2 ↦
      (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) E2 = ν E2 from rfl, hE2_null,
      ENNReal.toReal_zero]
  change ∫ u, F u ∂ν ≤ (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4
  rw [smul_eq_mul, hreal0, zero_mul, add_zero] at hmono
  exact hmono

private lemma le_integral_uniformIcc01_pi2_of_split {F : (Fin 2 → ℝ) → ℝ}
    (hF_meas : Measurable F) (hF_nonneg : ∀ u, 0 ≤ F u) (hF_le : ∀ u, F u ≤ 1)
    {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (h00 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → c₀₀ ≤ F u)
    (h01 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → c₀₁ ≤ F u)
    (h10 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → c₁₀ ≤ F u)
    (h11 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → c₁₁ ≤ F u) :
    (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4 ≤
      ∫ u : Fin 2 → ℝ, F u
        ∂Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ)) := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  have hgF : ∀ u, split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u ≤ F u := by
    intro u
    by_cases hgood : (u 0 ∈ A₀ ∨ u 0 ∈ A₁) ∧ (u 1 ∈ A₀ ∨ u 1 ∈ A₁)
    · rw [split2DStep_eq_of_mem hgood.1 hgood.2]
      split_ifs with h0 h1 h1
      · exact h00 u h0 h1
      · exact h01 u h0 (hgood.2.resolve_left h1)
      · exact h10 u (hgood.1.resolve_left h0) h1
      · exact h11 u (hgood.1.resolve_left h0) (hgood.2.resolve_left h1)
    · have hbad : (u 0 ∉ A₀ ∧ u 0 ∉ A₁) ∨ (u 1 ∉ A₀ ∧ u 1 ∉ A₁) := by tauto
      rw [split2DStep_eq_zero_of_not_mem hbad]
      exact hF_nonneg u
  have hint_F : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hF_nonneg u], hF_le u⟩)
  have hmono := integral_mono (integrable_split2DStep c₀₀ c₀₁ c₁₀ c₁₁) hint_F hgF
  rwa [integral_split2DStep] at hmono

/-! ### Non-Atomic Point-Symmetric Distribution Witnessing Non-Maximality at `0` -/

private noncomputable def symmDelta (u : ℝ) : ℝ := (1 / 200 : ℝ) * (2 * u - 1 / 2)

private lemma symmDelta_mem_Icc (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -1 / 400 ≤ symmDelta u ∧ symmDelta u ≤ 1 / 400 := by
  dsimp [symmDelta]
  constructor <;> linarith

private noncomputable def symmWMap (u : ℝ) : Curve :=
  if u ≤ 1 / 2 then wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDelta u)
  else -(wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDelta (1 - u)))

private lemma symmWMap_apply_le {u : ℝ} (hu : u ≤ 1 / 2) (t : Set.Icc (0 : ℝ) 1) :
    symmWMap u t = wCurve t + symmDelta u := by
  simp only [symmWMap, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hu),
    ContinuousMap.add_apply, ContinuousMap.const_apply]

private lemma symmWMap_apply_gt {u : ℝ} (hu : 1 / 2 < u) (t : Set.Icc (0 : ℝ) 1) :
    symmWMap u t = -(wCurve t + symmDelta (1 - u)) := by
  simp only [symmWMap, ite_eq_right_iff.mpr fun hp ↦ False.elim ((not_le.mpr hu) hp),
    ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]

private lemma symmWMap_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : Set.Icc (0 : ℝ) 1) :
    -1 - 1 / 400 ≤ symmWMap u t ∧ symmWMap u t ≤ 1 + 1 / 400 := by
  have hlo : (1 / 2 : ℝ) ≤ wCurve t := by
    simp only [wCurve_apply]
    linarith [abs_nonneg (1 - 4 * |(t : ℝ) - 1 / 2|)]
  have hhi : wCurve t ≤ 1 := wCurve_le_one t
  rcases lt_or_ge (1 / 2) u with hu | hu
  · obtain ⟨hd1, hd2⟩ := symmDelta_mem_Icc (1 - u) (by linarith) (by linarith)
    rw [symmWMap_apply_gt hu]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hd1, hd2⟩ := symmDelta_mem_Icc u hu0 hu
    rw [symmWMap_apply_le hu]
    exact ⟨by linarith, by linarith⟩

private lemma continuous_constCurve {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun u : ℝ ↦ ContinuousMap.const (Set.Icc (0 : ℝ) 1) (g u)) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.continuous_iff.mp hg u₀ ε hε
  refine ⟨δ, hδ, fun {u} hdu ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro _
  simpa only [ContinuousMap.const_apply] using hu u hdu

private lemma measurable_symmWMap : Measurable symmWMap := by
  have hd1 : Continuous symmDelta :=
    continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
  have hd2 : Continuous (fun u : ℝ ↦ symmDelta (1 - u)) :=
    hd1.comp (continuous_const.sub continuous_id)
  have hc1 : Continuous (fun u : ℝ ↦
      wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDelta u)) :=
    continuous_const.add (continuous_constCurve hd1)
  have hc2 : Continuous (fun u : ℝ ↦
      -(wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDelta (1 - u)))) :=
    (continuous_const.add (continuous_constCurve hd2)).neg
  exact Measurable.piecewise measurableSet_Iic hc1.measurable hc2.measurable

private lemma injOn_symmWMap : Set.InjOn symmWMap (Set.Icc (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hw0 : wCurve t₀ = 1 := by simp [t₀]; norm_num
  have hval : symmWMap u₁ t₀ = symmWMap u₂ t₀ := DFunLike.congr_fun heq t₀
  rcases lt_or_ge (1 / 2) u₁ with h1 | h1 <;> rcases lt_or_ge (1 / 2) u₂ with h2 | h2
  · rw [symmWMap_apply_gt h1, symmWMap_apply_gt h2, hw0] at hval
    dsimp [symmDelta] at hval; linarith
  · rw [symmWMap_apply_gt h1, symmWMap_apply_le h2, hw0] at hval
    obtain ⟨hd1, _⟩ := symmDelta_mem_Icc (1 - u₁) (by linarith [hu₁.2]) (by linarith [hu₁.1])
    obtain ⟨hd2, _⟩ := symmDelta_mem_Icc u₂ hu₂.1 h2
    linarith
  · rw [symmWMap_apply_le h1, symmWMap_apply_gt h2, hw0] at hval
    obtain ⟨hd1, _⟩ := symmDelta_mem_Icc u₁ hu₁.1 h1
    obtain ⟨hd2, _⟩ := symmDelta_mem_Icc (1 - u₂) (by linarith [hu₂.2]) (by linarith [hu₂.1])
    linarith
  · rw [symmWMap_apply_le h1, symmWMap_apply_le h2, hw0] at hval
    dsimp [symmDelta] at hval; linarith

private noncomputable def symmWProb : ProbabilityMeasure Curve :=
  mapProb (uniformIccProb 0 1 zero_lt_one) symmWMap measurable_symmWMap

private lemma nullSingletonClass_symmWProb : NullSingletonClass (symmWProb : Measure Curve) :=
  nullSingletonClass_mapProb_Icc zero_lt_one symmWMap measurable_symmWMap injOn_symmWMap

private lemma uniformIccProb_map_one_sub :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ).map (fun u : ℝ ↦ 1 - u) =
      (uniformIccProb 0 1 zero_lt_one : Measure ℝ) := by
  let φ : ℝ → ℝ := fun u ↦ 1 - u
  have hφ_meas : Measurable φ := measurable_const.sub measurable_id
  ext s hs
  rw [Measure.map_apply hφ_meas hs, uniformIccProb_apply zero_lt_one,
    uniformIccProb_apply zero_lt_one]
  congr 1
  have hpre : φ ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) = (φ ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1 := by
    ext u
    simp only [φ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [← hpre, ← Measure.map_apply hφ_meas (hs.inter measurableSet_Icc),
    Measure.map_apply hφ_meas (hs.inter measurableSet_Icc)]
  let u : Set ℝ := s ∩ Set.Icc (0 : ℝ) 1
  let L : ℝ →ₗ[ℝ] ℝ := -LinearMap.id
  have himg : L '' (φ ⁻¹' u) = (-1 : ℝ) +ᵥ u := by
    ext y
    simp only [L, φ, LinearMap.neg_apply, LinearMap.id_apply, Set.mem_image, Set.mem_preimage,
      Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨1 - x, hx, by ring⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨1 - z, by simpa [sub_sub_cancel] using hz, by ring⟩
  have hdet : |LinearMap.det L| = 1 := by
    have hsmul : L = (-1 : ℝ) • LinearMap.id := LinearMap.ext fun x ↦ by simp [L]
    rw [hsmul, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
      abs_neg, abs_one]
  have hvol := Measure.addHaar_image_linearMap (volume : Measure ℝ) L (φ ⁻¹' u)
  rw [himg, measure_vadd, hdet, ENNReal.ofReal_one, one_mul] at hvol
  exact hvol.symm

private lemma isPointSymmetricAround_symmWProb : IsPointSymmetricAround symmWProb 0 := by
  rw [isPointSymmetricAround_def]
  apply Subtype.ext
  change (pushforwardProb (centralReflect 0) (continuous_centralReflect 0) symmWProb :
      Measure Curve) = (symmWProb : Measure Curve)
  rw [coe_pushforwardProb, symmWProb, coe_mapProb,
    Measure.map_map (continuous_centralReflect 0).measurable measurable_symmWMap]
  have hae : (fun u : ℝ ↦ centralReflect 0 (symmWMap u)) =ᵐ[(uniformIccProb 0 1 zero_lt_one :
      Measure ℝ)] (fun u : ℝ ↦ symmWMap (1 - u)) := by
    dsimp only [Filter.EventuallyEq]
    rw [ae_iff]
    have hsub : {u : ℝ | ¬ centralReflect 0 (symmWMap u) = symmWMap (1 - u)} ⊆ {(1 / 2 : ℝ)} := by
      intro u hu
      rw [Set.mem_singleton_iff]
      by_contra hne
      apply hu
      ext t
      rw [centralReflect_apply, ContinuousMap.zero_apply, mul_zero, zero_sub]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [symmWMap_apply_le hlt.le, symmWMap_apply_gt (by linarith : 1 / 2 < 1 - u)]
        dsimp [symmDelta]
        ring
      · rw [symmWMap_apply_gt hgt, symmWMap_apply_le (by linarith : 1 - u ≤ 1 / 2)]
        dsimp [symmDelta]
        ring
    refine measure_mono_null hsub ?_
    rw [uniformIccProb_apply zero_lt_one, measure_mono_null Set.inter_subset_left
      (measure_singleton _), mul_zero]
  let φ : ℝ → ℝ := fun u ↦ 1 - u
  have hφ_meas : Measurable φ := measurable_const.sub measurable_id
  change Measure.map (fun u : ℝ ↦ centralReflect 0 (symmWMap u))
      (uniformIccProb 0 1 zero_lt_one : Measure ℝ) = _
  rw [Measure.map_congr hae]
  change Measure.map (symmWMap ∘ φ) (uniformIccProb 0 1 zero_lt_one : Measure ℝ) = _
  rw [← Measure.map_map measurable_symmWMap hφ_meas, uniformIccProb_map_one_sub]

private lemma le_volumeReal_symmW_zero {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    (k m : Fin j) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hk : xs k = symmWMap u) (hm : xs m = 0) :
    399 / 400 ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hm0 : planePt 0 0 ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs m tZero rfl (by simp [hm])
  have hm1 : planePt 1 0 ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs m tOne rfl (by simp [hm])
  rcases lt_or_ge (1 / 2) u with hu | hu
  · obtain ⟨hd1, hd2⟩ := symmDelta_mem_Icc (1 - u) (by linarith) (by linarith)
    have hk0 : planePt 0 (-(1 + symmDelta (1 - u))) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tZero rfl
        (by rw [hk, symmWMap_apply_gt hu]; simp [tZero]; norm_num)
    have hk1 : planePt 1 (-(1 + symmDelta (1 - u))) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tOne rfl
        (by rw [hk, symmWMap_apply_gt hu]; simp [tOne]; norm_num)
    have h := volumeReal_subrect_le_hullGraphBody hj xs hk0 hk1 hm0 hm1
      (by linarith) (by norm_num : (-399 / 400 : ℝ) ≤ 0) le_rfl
    linarith
  · obtain ⟨hd1, hd2⟩ := symmDelta_mem_Icc u hu0 hu
    have hk0 : planePt 0 (1 + symmDelta u) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tZero rfl
        (by rw [hk, symmWMap_apply_le hu]; simp [tZero]; norm_num)
    have hk1 : planePt 1 (1 + symmDelta u) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tOne rfl
        (by rw [hk, symmWMap_apply_le hu]; simp [tOne]; norm_num)
    have h := volumeReal_subrect_le_hullGraphBody hj xs hm0 hm1 hk0 hk1
      le_rfl (by norm_num : (0 : ℝ) ≤ 399 / 400) (by linarith)
    linarith

private lemma volumeReal_symmW_le_box {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    (hxs : ∀ k : Fin j, xs k = wCurve ∨ ∃ u ∈ Set.Icc (0 : ℝ) 1, xs k = symmWMap u) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤ 401 / 200 := by
  have hle := volumeReal_hullGraphBody_le_integral hj xs measurable_const measurable_const
    (convexOn_const (-1 - 1 / 400) (convex_Icc 0 1))
    (concaveOn_const (1 + 1 / 400) (convex_Icc 0 1))
    (fun k t ↦ by
      rcases hxs k with hk | ⟨u, hu, hk⟩
      · rw [hk]; simp only [wCurve_apply]; linarith [abs_nonneg (1 - 4 * |(t : ℝ) - 1 / 2|)]
      · rw [hk]; exact (symmWMap_bounds hu.1 hu.2 t).1)
    (fun k t ↦ by
      rcases hxs k with hk | ⟨u, hu, hk⟩
      · rw [hk]; linarith [wCurve_le_one t]
      · rw [hk]; exact (symmWMap_bounds hu.1 hu.2 t).2)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hint : ∫ _t in Set.Icc (0 : ℝ) 1, ((1 + 1 / 400 : ℝ) - (-1 - 1 / 400)) = 401 / 200 := by
    simp; norm_num
  exact hle.trans_eq hint

private lemma achKernel_symmW_zero_single_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    achKernel 1 0 (fun _ : Fin 1 ↦ symmWMap u) ≤ 50 / 133 := by
  rw [achKernel_def, dite_eq_left (le_refl 1)]
  have hnum : volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ symmWMap u) :
      Set (EuclideanSpace ℝ (Fin 2))) ≤ 3 / 8 := by
    rcases lt_or_ge (1 / 2) u with hu | hu
    · obtain ⟨hd1, hd2⟩ := symmDelta_mem_Icc (1 - u) (by linarith) (by linarith)
      have h := volumeReal_wLower_le (le_refl 1) (fun _ : Fin 1 ↦ symmWMap u)
        (δ₁ := symmDelta (1 - u)) (δ₂ := symmDelta (1 - u))
        fun _ ↦ ⟨symmDelta (1 - u), le_rfl, le_rfl, fun t ↦ symmWMap_apply_gt hu t⟩
      linarith
    · obtain ⟨hd1, hd2⟩ := symmDelta_mem_Icc u hu0 hu
      have h := volumeReal_wUpper_le (le_refl 1) (fun _ : Fin 1 ↦ symmWMap u)
        (δ₁ := symmDelta u) (δ₂ := symmDelta u)
        fun _ ↦ ⟨symmDelta u, le_rfl, le_rfl, fun t ↦ symmWMap_apply_le hu t⟩
      linarith
  have hden : 399 / 400 ≤ volume.real (hullGraphBody (by decide : 1 ≤ 2)
      (appendCurve (fun _ : Fin 1 ↦ symmWMap u) 0) : Set (EuclideanSpace ℝ (Fin 2))) :=
    le_volumeReal_symmW_zero (by decide) _ 0 1 hu0 hu1 rfl rfl
  calc volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ symmWMap u) :
        Set (EuclideanSpace ℝ (Fin 2))) /
        volume.real (hullGraphBody (by decide : 1 ≤ 2)
          (appendCurve (fun _ : Fin 1 ↦ symmWMap u) 0) : Set (EuclideanSpace ℝ (Fin 2)))
      ≤ (3 / 8) / (399 / 400) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
    _ = 50 / 133 := by norm_num

private lemma achDepth_symmWProb_zero_one : achDepth 1 0 symmWProb ≤ 50 / 133 := by
  rw [symmWProb, achDepth_mapProb_one]
  refine integral_uniformIcc01_le_of_split
    ((measurable_achKernel 1 0).comp (measurable_pi_iff.mpr fun _ ↦ measurable_symmWMap))
    (fun u ↦ achKernel_nonneg 1 0 _) (fun u ↦ achKernel_le_one 1 0 _)
    (fun u hu ↦ achKernel_symmW_zero_single_le hu.1 (by linarith [hu.2]))
    (fun u hu ↦ achKernel_symmW_zero_single_le (by linarith [hu.1]) hu.2) |>.trans_eq
      (by norm_num)

private lemma achDepth_symmWProb_zero_two : achDepth 2 0 symmWProb ≤ 29 / 42 := by
  rw [symmWProb, achDepth_mapProb_two]
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦ achKernel 2 0 ![symmWMap (u 0), symmWMap (u 1)]
  have hF_meas : Measurable F := (measurable_achKernel 2 0).comp
    (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> exact measurable_symmWMap.comp (measurable_pi_apply _))
  have hdiag : ∀ (u₀ u₁ : ℝ), (u₀ ≤ 1 / 2 ∧ u₁ ≤ 1 / 2) ∨ (1 / 2 < u₀ ∧ 1 / 2 < u₁) →
      0 ≤ u₀ → u₀ ≤ 1 → 0 ≤ u₁ → u₁ ≤ 1 →
      achKernel 2 0 ![symmWMap u₀, symmWMap u₁] ≤ 8 / 21 := by
    intro u₀ u₁ hsame hu00 hu01 hu10 hu11
    rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2)]
    have hnum : volume.real (hullGraphBody (by decide : 1 ≤ 2) ![symmWMap u₀, symmWMap u₁] :
        Set (EuclideanSpace ℝ (Fin 2))) ≤ 19 / 50 := by
      rcases hsame with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have h := volumeReal_wUpper_le (by decide : 1 ≤ 2) ![symmWMap u₀, symmWMap u₁]
          (δ₁ := -1 / 400) (δ₂ := 1 / 400) fun k ↦ by
            fin_cases k
            · exact ⟨symmDelta u₀, (symmDelta_mem_Icc u₀ hu00 h0).1,
                (symmDelta_mem_Icc u₀ hu00 h0).2, symmWMap_apply_le h0⟩
            · exact ⟨symmDelta u₁, (symmDelta_mem_Icc u₁ hu10 h1).1,
                (symmDelta_mem_Icc u₁ hu10 h1).2, symmWMap_apply_le h1⟩
        linarith
      · have h := volumeReal_wLower_le (by decide : 1 ≤ 2) ![symmWMap u₀, symmWMap u₁]
          (δ₁ := -1 / 400) (δ₂ := 1 / 400) fun k ↦ by
            fin_cases k
            · exact ⟨symmDelta (1 - u₀), (symmDelta_mem_Icc (1 - u₀) (by linarith) (by linarith)).1,
                (symmDelta_mem_Icc (1 - u₀) (by linarith) (by linarith)).2,
                symmWMap_apply_gt h0⟩
            · exact ⟨symmDelta (1 - u₁), (symmDelta_mem_Icc (1 - u₁) (by linarith) (by linarith)).1,
                (symmDelta_mem_Icc (1 - u₁) (by linarith) (by linarith)).2,
                symmWMap_apply_gt h1⟩
        linarith
    have hden : 399 / 400 ≤ volume.real (hullGraphBody (by decide : 1 ≤ 3)
        (appendCurve ![symmWMap u₀, symmWMap u₁] 0) : Set (EuclideanSpace ℝ (Fin 2))) :=
      le_volumeReal_symmW_zero (by decide) _ 0 2 hu00 hu01 rfl rfl
    calc volume.real (hullGraphBody (by decide : 1 ≤ 2) ![symmWMap u₀, symmWMap u₁] :
          Set (EuclideanSpace ℝ (Fin 2))) /
          volume.real (hullGraphBody (by decide : 1 ≤ 3)
            (appendCurve ![symmWMap u₀, symmWMap u₁] 0) : Set (EuclideanSpace ℝ (Fin 2)))
        ≤ (19 / 50) / (399 / 400) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
      _ = 8 / 21 := by norm_num
  have hint := integral_uniformIcc01_pi2_le_of_split hF_meas
    (fun u ↦ achKernel_nonneg 2 0 _) (fun u ↦ achKernel_le_one 2 0 _)
    (fun u h0 h1 ↦ hdiag (u 0) (u 1) (Or.inl ⟨h0.2.le, h1.2.le⟩) h0.1 (by linarith [h0.2])
      h1.1 (by linarith [h1.2]))
    (fun u _ _ ↦ achKernel_le_one 2 0 _)
    (fun u _ _ ↦ achKernel_le_one 2 0 _)
    (fun u h0 h1 ↦ hdiag (u 0) (u 1) (Or.inr ⟨h0.1, h1.1⟩) (by linarith [h0.1]) h0.2
      (by linarith [h1.1]) h1.2)
  exact hint.trans_eq (by norm_num)

private lemma symmW_kernel_wCurve_ge {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {a b : ℝ} (ha_pos : 0 < a)
    (hnum : a ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))))
    (hden : volume.real (hullGraphBody (Nat.le_succ_of_le hj) (appendCurve xs wCurve) :
      Set (EuclideanSpace ℝ (Fin 2))) ≤ b) :
    a / b ≤ achKernel j wCurve xs := by
  rw [achKernel_def, dite_eq_left hj]
  have hden_pos : 0 < volume.real (hullGraphBody (Nat.le_succ_of_le hj) (appendCurve xs wCurve) :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    ha_pos.trans_le (hnum.trans (ConvexBody.volumeReal_mono (hullGraphBody_le_appendCurve hj _ _)))
  exact div_le_div₀ (ha_pos.le.trans hnum) hnum hden_pos hden

private lemma achKernel_symmW_wCurve_single_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (if u ≤ 1 / 2 then (75 / 76 : ℝ) else 75 / 401) ≤
      achKernel 1 wCurve (fun _ : Fin 1 ↦ symmWMap u) := by
  split_ifs with hu
  · refine (by norm_num : (75 / 76 : ℝ) = (3 / 8) / (19 / 50)).trans_le
      (symmW_kernel_wCurve_ge (le_refl 1) _ (by norm_num)
        (le_volumeReal_wUpper (le_refl 1) _ 0 (symmDelta u) (symmWMap_apply_le hu)) ?_)
    have h := volumeReal_wUpper_le (by decide : 1 ≤ 2)
      (appendCurve (fun _ : Fin 1 ↦ symmWMap u) wCurve) (δ₁ := -1 / 400) (δ₂ := 1 / 400)
      fun k ↦ by
        fin_cases k
        · exact ⟨symmDelta u, (symmDelta_mem_Icc u hu0 hu).1, (symmDelta_mem_Icc u hu0 hu).2,
            symmWMap_apply_le hu⟩
        · exact ⟨0, by norm_num, by norm_num, fun t ↦ by simp [appendCurve_def, Fin.snoc]⟩
    linarith
  · have hgt : 1 / 2 < u := lt_of_not_ge hu
    refine (by norm_num : (75 / 401 : ℝ) = (3 / 8) / (401 / 200)).trans_le
      (symmW_kernel_wCurve_ge (le_refl 1) _ (by norm_num)
        (le_volumeReal_wLower (le_refl 1) _ 0 (symmDelta (1 - u))
          (symmWMap_apply_gt hgt)) ?_)
    refine volumeReal_symmW_le_box (by decide) _ fun k ↦ ?_
    fin_cases k
    · exact Or.inr ⟨u, ⟨hu0, hu1⟩, rfl⟩
    · exact Or.inl rfl

private lemma achDepth_symmWProb_wCurve_one :
    (75 / 76 + 75 / 401 : ℝ) / 2 ≤ achDepth 1 wCurve symmWProb := by
  rw [symmWProb, achDepth_mapProb_one]
  refine le_integral_uniformIcc01_of_split
    ((measurable_achKernel 1 wCurve).comp (measurable_pi_iff.mpr fun _ ↦ measurable_symmWMap))
    (fun u ↦ achKernel_nonneg 1 wCurve _) (fun u ↦ achKernel_le_one 1 wCurve _)
    (fun u hu ↦ by
      have h := achKernel_symmW_wCurve_single_ge hu.1 (by linarith [hu.2])
      split_ifs at h with hle
      · exact h
      · exact absurd hu.2.le hle)
    (fun u hu ↦ by
      have h := achKernel_symmW_wCurve_single_ge (by linarith [hu.1]) hu.2
      split_ifs at h with hle
      · exact absurd hle (not_le.mpr hu.1)
      · exact h)

private lemma le_volumeReal_symmW_mixed {u₀ u₁ : ℝ}
    (hu00 : 0 ≤ u₀) (hu01 : u₀ ≤ 1 / 2) (hu10 : 1 / 2 < u₁) (hu11 : u₁ ≤ 1) :
    399 / 200 ≤ volume.real (hullGraphBody (by decide : 1 ≤ 2) ![symmWMap u₀, symmWMap u₁] :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  obtain ⟨hd01, _⟩ := symmDelta_mem_Icc u₀ hu00 hu01
  obtain ⟨hd11, _⟩ := symmDelta_mem_Icc (1 - u₁) (by linarith) (by linarith)
  have h0_top : planePt 0 (1 + symmDelta u₀) ∈
      convexHull ℝ (hullGraphSet ![symmWMap u₀, symmWMap u₁]) :=
    planePt_mem_convexHull_hullGraphSet _ 0 tZero rfl
      (by simp [symmWMap_apply_le hu01]; norm_num)
  have h1_top : planePt 1 (1 + symmDelta u₀) ∈
      convexHull ℝ (hullGraphSet ![symmWMap u₀, symmWMap u₁]) :=
    planePt_mem_convexHull_hullGraphSet _ 0 tOne rfl
      (by simp [symmWMap_apply_le hu01]; norm_num)
  have h0_bot : planePt 0 (-(1 + symmDelta (1 - u₁))) ∈
      convexHull ℝ (hullGraphSet ![symmWMap u₀, symmWMap u₁]) :=
    planePt_mem_convexHull_hullGraphSet _ 1 tZero rfl
      (by simp [symmWMap_apply_gt hu10]; norm_num)
  have h1_bot : planePt 1 (-(1 + symmDelta (1 - u₁))) ∈
      convexHull ℝ (hullGraphSet ![symmWMap u₀, symmWMap u₁]) :=
    planePt_mem_convexHull_hullGraphSet _ 1 tOne rfl
      (by simp [symmWMap_apply_gt hu10]; norm_num)
  have h := volumeReal_subrect_le_hullGraphBody (by decide : 1 ≤ 2) ![symmWMap u₀, symmWMap u₁]
    h0_bot h1_bot h0_top h1_top
    (by linarith) (by norm_num : (-399 / 400 : ℝ) ≤ 399 / 400) (by linarith)
  linarith

private lemma achDepth_symmWProb_wCurve_two :
    (75 / 76 + 399 / 401 + 399 / 401 + 75 / 401 : ℝ) / 4 ≤ achDepth 2 wCurve symmWProb := by
  rw [symmWProb, achDepth_mapProb_two]
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦ achKernel 2 wCurve ![symmWMap (u 0), symmWMap (u 1)]
  have hF_meas : Measurable F := (measurable_achKernel 2 wCurve).comp
    (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> exact measurable_symmWMap.comp (measurable_pi_apply _))
  have hden_box : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ ≤ 1 → 0 ≤ u₁ → u₁ ≤ 1 →
      volume.real (hullGraphBody (by decide : 1 ≤ 3)
        (appendCurve ![symmWMap u₀, symmWMap u₁] wCurve) :
        Set (EuclideanSpace ℝ (Fin 2))) ≤ 401 / 200 := by
    intro u₀ u₁ hu00 hu01 hu10 hu11
    refine volumeReal_symmW_le_box (by decide) _ fun k ↦ ?_
    fin_cases k
    · exact Or.inr ⟨u₀, ⟨hu00, hu01⟩, rfl⟩
    · exact Or.inr ⟨u₁, ⟨hu10, hu11⟩, rfl⟩
    · exact Or.inl rfl
  have h00 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (75 / 76 : ℝ) ≤ F u := by
    intro u h0 h1
    refine (by norm_num : (75 / 76 : ℝ) = (3 / 8) / (19 / 50)).trans_le
      (symmW_kernel_wCurve_ge (by decide : 1 ≤ 2) _ (by norm_num)
        (le_volumeReal_wUpper (by decide : 1 ≤ 2) _ 0 (symmDelta (u 0))
          (symmWMap_apply_le h0.2.le)) ?_)
    have h := volumeReal_wUpper_le (by decide : 1 ≤ 3)
      (appendCurve ![symmWMap (u 0), symmWMap (u 1)] wCurve) (δ₁ := -1 / 400) (δ₂ := 1 / 400)
      fun k ↦ by
        fin_cases k
        · exact ⟨symmDelta (u 0), (symmDelta_mem_Icc (u 0) h0.1 h0.2.le).1,
            (symmDelta_mem_Icc (u 0) h0.1 h0.2.le).2, symmWMap_apply_le h0.2.le⟩
        · exact ⟨symmDelta (u 1), (symmDelta_mem_Icc (u 1) h1.1 h1.2.le).1,
            (symmDelta_mem_Icc (u 1) h1.1 h1.2.le).2, symmWMap_apply_le h1.2.le⟩
        · exact ⟨0, by norm_num, by norm_num, fun t ↦ by simp [appendCurve_def, Fin.snoc]⟩
    linarith
  have h01 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 →
      (399 / 401 : ℝ) ≤ F u := by
    intro u h0 h1
    exact (by norm_num : (399 / 401 : ℝ) = (399 / 200) / (401 / 200)).trans_le
      (symmW_kernel_wCurve_ge (by decide : 1 ≤ 2) _ (by norm_num)
        (le_volumeReal_symmW_mixed h0.1 h0.2.le h1.1 h1.2)
        (hden_box (u 0) (u 1) h0.1 (by linarith [h0.2]) (by linarith [h1.1]) h1.2))
  have h10 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (399 / 401 : ℝ) ≤ F u := by
    intro u h0 h1
    dsimp [F]
    rw [achKernel_two_swap]
    exact (by norm_num : (399 / 401 : ℝ) = (399 / 200) / (401 / 200)).trans_le
      (symmW_kernel_wCurve_ge (by decide : 1 ≤ 2) _ (by norm_num)
        (le_volumeReal_symmW_mixed h1.1 h1.2.le h0.1 h0.2)
        (hden_box (u 1) (u 0) h1.1 (by linarith [h1.2]) (by linarith [h0.1]) h0.2))
  have h11 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 →
      (75 / 401 : ℝ) ≤ F u := by
    intro u h0 h1
    exact (by norm_num : (75 / 401 : ℝ) = (3 / 8) / (401 / 200)).trans_le
      (symmW_kernel_wCurve_ge (by decide : 1 ≤ 2) _ (by norm_num)
        (le_volumeReal_wLower (by decide : 1 ≤ 2) _ 0 (symmDelta (1 - u 0))
          (symmWMap_apply_gt h0.1))
        (hden_box (u 0) (u 1) (by linarith [h0.1]) h0.2 (by linarith [h1.1]) h1.2))
  exact le_integral_uniformIcc01_pi2_of_split hF_meas
    (fun u ↦ achKernel_nonneg 2 wCurve _) (fun u ↦ achKernel_le_one 2 wCurve _) h00 h01 h10 h11

/-- Degree-`2` population ACH depth `achDepth 2` does not satisfy `IsMaximalAtCenterDepth`
(Proposition 3.1, Appendix A.5.1, ): the non-atomic distribution `symmWProb` is
point-symmetric around `0`, yet `achDepth 2 0 symmWProb < achDepth 2 wCurve symmWProb`. -/
theorem not_isMaximalAtCenterDepth_achDepth_two : ¬ IsMaximalAtCenterDepth (achDepth 2) := by
  intro hmax
  rw [isMaximalAtCenterDepth_def] at hmax
  have hsup := hmax symmWProb 0 nullSingletonClass_symmWProb isPointSymmetricAround_symmWProb
  have hbdd : BddAbove (Set.range fun x : Curve ↦ achDepth 2 x symmWProb) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact achDepth_le_one 2 x symmWProb
  have hle : achDepth 2 wCurve symmWProb ≤ achDepth 2 0 symmWProb :=
    hsup ▸ le_csSup hbdd (Set.mem_range_self wCurve)
  have h0 := achDepth_symmWProb_zero_two
  have hw := achDepth_symmWProb_wCurve_two
  linarith

/-- Average population ACH depth `avgAchDepth 2` does not satisfy `IsMaximalAtCenterDepth`
(Proposition 3.1, Appendix A.5.1, ): for the non-atomic point-symmetric
distribution `symmWProb` around `0`,
`avgAchDepth 2 0 symmWProb < avgAchDepth 2 wCurve symmWProb`. -/
theorem not_isMaximalAtCenterDepth_avgAchDepth_two : ¬ IsMaximalAtCenterDepth (avgAchDepth 2) := by
  intro hmax
  rw [isMaximalAtCenterDepth_def] at hmax
  have hsup := hmax symmWProb 0 nullSingletonClass_symmWProb isPointSymmetricAround_symmWProb
  have hbdd : BddAbove (Set.range fun x : Curve ↦ avgAchDepth 2 x symmWProb) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact avgAchDepth_le_one 2 x symmWProb
  have hle : avgAchDepth 2 wCurve symmWProb ≤ avgAchDepth 2 0 symmWProb :=
    hsup ▸ le_csSup hbdd (Set.mem_range_self wCurve)
  have havg0 : avgAchDepth 2 0 symmWProb ≤ (50 / 133 + 29 / 42) / 2 := by
    rw [avgAchDepth_def, show Finset.Icc 1 2 = insert 1 {2} from rfl]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    linarith [achDepth_symmWProb_zero_one, achDepth_symmWProb_zero_two]
  have havgw : ((75 / 76 + 75 / 401 : ℝ) / 2 +
      (75 / 76 + 399 / 401 + 399 / 401 + 75 / 401) / 4) / 2 ≤
      avgAchDepth 2 wCurve symmWProb := by
    rw [avgAchDepth_def, show Finset.Icc 1 2 = insert 1 {2} from rfl]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    linarith [achDepth_symmWProb_wCurve_one, achDepth_symmWProb_wCurve_two]
  linarith

end Papers.arxiv_1910_04085

end
