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

public import Papers.arxiv_1903_00797.ShortTime

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Shifted Influx, Two-Parameter Pushforward Semigroup, and Zero Singular Continuous Part

Develops the auxiliary infrastructure for global Lagrangian solutions of nonlocal scalar
conservation laws on `[0, T]` (`arXiv:1903.00797`, Sections 3.3–3.4):
1. Preservation of `HasZeroSingularContinuousPart` under bi-Lipschitz characteristic pushforwards
   (`hasZeroSingularContinuousPart_pushforwardState`, Lemma 3.5).
2. Time-shifted boundary influx `shiftInflux` on `(0, T - r]` and its cumulative/atomic properties.
3. Two-parameter pushforward state `pushforwardStateFrom` and its semigroup composition law
   (`pushforwardStateFrom_eq_shift`, `pushforwardStateFrom_comp`,
   `pushforwardStateFrom_comp_of_monotone`, Lemma 3.9).

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Zero singular continuous part**: `hasZeroSingularContinuousPart_pushforwardState`.
- **Shifted influx & two-parameter pushforward**: `shiftInflux`, `shiftInflux_toMeasure`,
  `shiftInflux_apply_real`, `influxMass_shiftInflux`, `influxMass_shiftInflux_le`,
  `cumulativeInflux_shiftInflux`, `cumulativeInflux_shiftInflux_eq_sub`,
  `hasZeroSingularContinuousPart_shiftInflux`, `pushforwardStateFrom`,
  `pushforwardStateFrom_toMeasure`, `pushforwardStateFrom_apply_real`,
  `pushforwardStateFrom_zero_eq`, `pushforwardStateFrom_eq_shift`, `pushforwardStateFrom_comp`,
  `pushforwardStateFrom_comp_of_monotone`.

## Source correspondence

`JGMK-Dec24.tex` (Sections 3.3–3.4, lines 1147–1280, 1549–1659):
- Lemma 3.5 (lines 1147–1197): `hasZeroSingularContinuousPart_pushforwardState`.
- Section 3.3, item `(P6)` (lines 1272–1276): `shiftInflux`, `influxMass_shiftInflux`,
  `cumulativeInflux_shiftInflux_eq_sub`, `hasZeroSingularContinuousPart_shiftInflux`.
- Section 3.4, equation (3.41) and Lemma 3.9 (lines 1549–1659):
  `pushforwardStateFrom`, `pushforwardStateFrom_eq_shift`, `pushforwardStateFrom_comp`,
  `pushforwardStateFrom_comp_of_monotone`.

## Implementation notes

See `README.md` (`## Formalization Notes`, Minor Proof-Level Typographical Notes) for the minor
proof-level slips in Section 3.3 item `(P6)` (lines 1275–1276) and the non-reentry check in
Lemma 3.9 (lines 1621–1623, 1642–1645).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Preservation of zero singular continuous part under bi-Lipschitz pushforwards -/

section ZeroSingularContinuousPart

attribute [local instance] Measure.Subtype.measureSpace

private lemma volume_subtype {s : Set ℝ} (hs : MeasurableSet s) {E : Set s} (hE : MeasurableSet E) :
    volume E = volume (Subtype.val '' E) := by
  rw [Measure.Subtype.volume_def, Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ h ↦ (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr h) volume hE]

private instance instNullSingletonVolumeIco :
    NullSingletonClass (volume : Measure (Ico (0 : ℝ) 1)) :=
  ⟨fun x ↦ by rw [volume_subtype measurableSet_Ico (measurableSet_singleton x), image_singleton,
    measure_singleton]⟩

private instance instSigmaFiniteVolumeIco : SigmaFinite (volume : Measure (Ico (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume : Measure (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top⟩
  infer_instance

private instance instNullSingletonVolumeIoc (T : ℝ) :
    NullSingletonClass (volume : Measure (Ioc (0 : ℝ) T)) :=
  ⟨fun x ↦ by rw [volume_subtype measurableSet_Ioc (measurableSet_singleton x), image_singleton,
    measure_singleton]⟩

private instance instSigmaFiniteVolumeIoc (T : ℝ) :
    SigmaFinite (volume : Measure (Ioc (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume : Measure (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.Subtype.volume_univ measurableSet_Ioc.nullMeasurableSet, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  infer_instance

private lemma volume_preimage_bilipschitz_eq_zero {T t vMin : ℝ} (h0T : 0 ≤ T) (hv : 0 < vMin)
    {ξ : ℝ → ℝ}
    (hξ : ∀ s₁ ∈ Icc (0 : ℝ) T, ∀ s₂ ∈ Icc (0 : ℝ) T, s₁ ≤ s₂ → vMin * (s₂ - s₁) ≤ ξ s₂ - ξ s₁)
    {E' : Set ℝ} (hvol : volume E' = 0) :
    volume (Subtype.val '' {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t ∧ ξ t - ξ (s : ℝ) ∈ E'}) = 0 := by
  let g : ℝ → ℝ := fun s ↦ if s < 0 then ξ t - ξ 0 - vMin * s else if s ≤ T then ξ t - ξ s
    else ξ t - ξ T - vMin * (s - T)
  have hanti_diff {s₁ s₂ : ℝ} (hle : s₁ ≤ s₂) : vMin * (s₂ - s₁) ≤ g s₁ - g s₂ := by
    dsimp only [g]; split_ifs with h1 h2 h3 h4 h5 h6
    · nlinarith
    · nlinarith [hξ 0 ⟨le_rfl, h0T⟩ s₂ ⟨le_of_not_gt h2, h3⟩ (le_of_not_gt h2)]
    · nlinarith [hξ 0 ⟨le_rfl, h0T⟩ T ⟨h0T, le_rfl⟩ h0T]
    · linarith
    · linarith [hξ s₁ ⟨le_of_not_gt h1, h4⟩ s₂ ⟨le_of_not_gt h5, h6⟩ hle]
    · nlinarith [hξ s₁ ⟨le_of_not_gt h1, h4⟩ T ⟨h0T, le_rfl⟩ h4]
    · linarith
    · linarith
    · nlinarith
  have hanti : AntilipschitzWith ⟨vMin⁻¹, inv_nonneg.mpr hv.le⟩ g := by
    refine AntilipschitzWith.of_le_mul_dist fun s₁ s₂ ↦ ?_
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · simpa [dist_comm] using this s₂ s₁ (le_of_not_ge hle)
    have hdiff := hanti_diff hle; have hpos : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hle
    change |s₁ - s₂| ≤ vMin⁻¹ * |g s₁ - g s₂|
    rw [abs_sub_comm, abs_of_nonneg hpos, abs_of_nonneg ((mul_nonneg hv.le hpos).trans hdiff)]
    exact (le_inv_mul_iff₀ hv).mpr hdiff
  have hnull : volume (g ⁻¹' E') = 0 := by
    have hle := hanti.hausdorffMeasure_preimage_le (d := 1) zero_le_one E'
    rw [hausdorffMeasure_real, hvol, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
  refine measure_mono_null (fun y ⟨s, hs, hy⟩ ↦ ?_) hnull
  subst hy; change g (s : ℝ) ∈ E'; simp only [g, not_lt.mpr s.2.1.le, ↓reduceIte, s.2.2]; exact hs.2

private lemma null_disjoint_of_pushforward_singletons {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y]
    {mX : Measure X} {mY : Measure Y} [IsFiniteMeasure mX] [IsFiniteMeasure mY]
    {F : Set X} {E : Set Y} (hdisjE : Disjoint E (Measure.positiveSingletons mY))
    (hmap : ∀ x ∈ F, ∃ y ∈ E, mX.real {x} ≤ mY.real {y}) :
    Disjoint F (Measure.positiveSingletons mX) :=
  Set.disjoint_left.mpr fun x hx hx_pos ↦ let ⟨y, hyE, hle⟩ := hmap x hx
    Set.disjoint_left.mp hdisjE hyE <| by
      rw [Measure.mem_positiveSingletons_iff] at hx_pos ⊢
      have hpos : 0 < mX.real {x} :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff).mp hx_pos))
      exact fun h0 ↦ (hpos.trans_le hle).ne' ((measureReal_eq_zero_iff).mpr h0)

/-- Pushforward along a bi-Lipschitz characteristic semiflow preserves the condition of having zero
singular continuous part with respect to Lebesgue measure. -/
theorem hasZeroSingularContinuousPart_pushforwardState {T t vMin : ℝ} (h0T : 0 ≤ T)
    (hv : 0 < vMin) {ξ : ℝ → ℝ}
    (hξ : ∀ s₁ ∈ Icc (0 : ℝ) T, ∀ s₂ ∈ Icc (0 : ℝ) T, s₁ ≤ s₂ →
      vMin * (s₂ - s₁) ≤ ξ s₂ - ξ s₁ ∧ ξ s₂ - ξ s₁ ≤ s₂ - s₁)
    {X : ℝ → ℝ → ℝ → ℝ}
    (hX₀ : ∀ x₀ : Ico (0 : ℝ) 1, X t 0 (x₀ : ℝ) = (x₀ : ℝ) + ξ t)
    (hXμ : ∀ s : Ioc (0 : ℝ) T, (s : ℝ) ≤ t → X t (s : ℝ) 0 = ξ t - ξ (s : ℝ))
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    (hρ₀ : HasZeroSingularContinuousPart ρ₀) (hμ : HasZeroSingularContinuousPart μ) :
    HasZeroSingularContinuousPart (pushforwardState X ρ₀ μ t) := by
  have hξ_cont : ContinuousOn ξ (Icc (0 : ℝ) T) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [NNReal.coe_one, one_mul]; wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
      · simpa [dist_comm] using this s₂ hs₂ s₁ hs₁ (le_of_not_ge hle)
      obtain ⟨h1, h2⟩ := hξ s₁ hs₁ s₂ hs₂ hle; change |ξ s₁ - ξ s₂| ≤ |s₁ - s₂|
      rw [abs_sub_comm, abs_of_nonneg ((mul_nonneg hv.le (sub_nonneg.mpr hle)).trans h1),
        abs_sub_comm s₁, abs_of_nonneg (sub_nonneg.mpr hle)]; exact h2).continuousOn
  have hx_meas : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _) := by
    rw [show (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) = fun x₀ : Ico (0 : ℝ) 1 ↦ (x₀ : ℝ) + ξ t
      from funext hX₀]
    exact (continuous_subtype_val.add continuous_const).measurable.aemeasurable
  have hξ_sub_cont : Continuous fun s : Ioc (0 : ℝ) T ↦ ξ t - ξ (s : ℝ) := continuous_const.sub
    (hξ_cont.comp_continuous continuous_subtype_val fun s ↦ Ioc_subset_Icc_self s.2)
  have hs_meas : AEMeasurable (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
      ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t}) :=
    hξ_sub_cont.measurable.aemeasurable.congr <| by
      filter_upwards [ae_restrict_mem (measurableSet_Iic.preimage measurable_subtype_coe)]
        with s hs using (hXμ s hs).symm
  rw [hasZeroSingularContinuousPart_iff_forall_null_disjoint]; intro E hE hvolE hdisjE
  have hE'_meas : MeasurableSet (Subtype.val '' E) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hE
  have hvolE' : volume (Subtype.val '' E) = 0 := by rwa [← volume_subtype measurableSet_Ico hE]
  let F₁ : Set (Ico (0 : ℝ) 1) := {x₀ | (x₀ : ℝ) + ξ t ∈ Subtype.val '' E}
  let F₂ : Set (Ioc (0 : ℝ) T) := {s | (s : ℝ) ≤ t ∧ ξ t - ξ (s : ℝ) ∈ Subtype.val '' E}
  have hF₁_meas : MeasurableSet F₁ :=
    hE'_meas.preimage (continuous_subtype_val.add continuous_const).measurable
  have hF₂_meas : MeasurableSet F₂ :=
    (measurableSet_Iic.preimage measurable_subtype_coe).inter
      (hE'_meas.preimage hξ_sub_cont.measurable)
  have hvolF₁ : volume F₁ = 0 := by
    rw [volume_subtype measurableSet_Ico hF₁_meas]
    have hpre : volume ((fun x : ℝ ↦ x + ξ t) ⁻¹' (Subtype.val '' E)) = 0 := by
      rw [measure_preimage_add_right, hvolE']
    exact measure_mono_null (fun y ⟨x₀, hx₀, hy⟩ ↦ by
      change y + ξ t ∈ Subtype.val '' E; rw [← hy]; exact hx₀) hpre
  have hvolF₂ : volume F₂ = 0 := by
    rw [volume_subtype measurableSet_Ioc hF₂_meas]
    exact volume_preimage_bilipschitz_eq_zero h0T hv
      (fun s₁ hs₁ s₂ hs₂ hle ↦ (hξ s₁ hs₁ s₂ hs₂ hle).1) hvolE'
  have hdisjF₁ : Disjoint F₁ (Measure.positiveSingletons (ρ₀ : Measure _)) :=
    null_disjoint_of_pushforward_singletons hdisjE fun x₀ ⟨y, hyE, hy_eq⟩ ↦ ⟨y, hyE, by
      rw [pushforwardState_apply_real hx_meas hs_meas (measurableSet_singleton y)]
      have hm : x₀ ∈ {x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' ({y} : Set _)} := by
        simp [hX₀ x₀, hy_eq]
      linarith [measureReal_mono (μ := (ρ₀ : Measure _)) (singleton_subset_iff.mpr hm),
        measureReal_nonneg (μ := (μ : Measure _))
          (s := {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t ∧ X t (s : ℝ) 0 ∈ Subtype.val '' ({y} : Set _)})]⟩
  have hdisjF₂ : Disjoint F₂ (Measure.positiveSingletons (μ : Measure _)) :=
    null_disjoint_of_pushforward_singletons hdisjE fun s ⟨hs1, y, hyE, hy_eq⟩ ↦ ⟨y, hyE, by
      rw [pushforwardState_apply_real hx_meas hs_meas (measurableSet_singleton y)]
      have hm : s ∈ {r : Ioc (0 : ℝ) T |
          (r : ℝ) ≤ t ∧ X t (r : ℝ) 0 ∈ Subtype.val '' ({y} : Set _)} := by
        simp [hs1, hXμ s hs1, hy_eq]
      linarith [measureReal_mono (μ := (μ : Measure _)) (singleton_subset_iff.mpr hm),
        measureReal_nonneg (μ := (ρ₀ : Measure _))
          (s := {x₀ : Ico (0 : ℝ) 1 | X t 0 (x₀ : ℝ) ∈ Subtype.val '' ({y} : Set _)})]⟩
  have hρ₀F₁ := (hasZeroSingularContinuousPart_iff_forall_null_disjoint ρ₀).mp hρ₀ F₁ hF₁_meas
    hvolF₁ hdisjF₁
  have hμF₂ := (hasZeroSingularContinuousPart_iff_forall_null_disjoint μ).mp hμ F₂ hF₂_meas
    hvolF₂ hdisjF₂
  refine (measureReal_eq_zero_iff).mp ?_
  rw [pushforwardState_apply_real hx_meas hs_meas hE,
    show {x₀ : Ico (0 : ℝ) 1 | X t 0 (x₀ : ℝ) ∈ Subtype.val '' E} = F₁ by ext x₀; simp [F₁, hX₀ x₀],
    show {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t ∧ X t (s : ℝ) 0 ∈ Subtype.val '' E} = F₂ by
      ext s; exact and_congr_right fun hs ↦ by simp [hXμ s hs],
    (measureReal_eq_zero_iff).mpr hρ₀F₁, (measureReal_eq_zero_iff).mpr hμF₂, add_zero]

end ZeroSingularContinuousPart

/-! ### 2. Shifted boundary influx and two-parameter pushforward semigroup -/

section ShiftedInfluxAndSemigroup

attribute [local instance] Measure.Subtype.measureSpace

/-- Time-shifted boundary influx `μ^r` on `(0, T - r]`, obtained by restricting `μ` to `(r, T]` and
translating backward by `r`. -/
def shiftInflux {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (r : ℝ) :
    FiniteMeasure (Ioc (0 : ℝ) (T - r)) :=
  let m : Measure ℝ := Measure.map (fun s : Ioc (0 : ℝ) T ↦ (s : ℝ) - r)
    ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | r < (s : ℝ)})
  have : IsFiniteMeasure m := Measure.isFiniteMeasure_map _ _
  ⟨Measure.comap (Subtype.val : Ioc (0 : ℝ) (T - r) → ℝ) m, inferInstance⟩

/-- Underlying `Measure` of `shiftInflux μ r`. -/
theorem shiftInflux_toMeasure {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (r : ℝ) :
    (shiftInflux μ r : Measure (Ioc (0 : ℝ) (T - r))) =
      Measure.comap (Subtype.val : Ioc (0 : ℝ) (T - r) → ℝ)
        (Measure.map (fun s : Ioc (0 : ℝ) T ↦ (s : ℝ) - r)
          ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | r < (s : ℝ)})) := rfl

/-- Evaluation of `shiftInflux μ r` on any Borel subset `E ⊆ (0, T - r]`. -/
theorem shiftInflux_apply_real {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (r : ℝ)
    {E : Set (Ioc (0 : ℝ) (T - r))} (hE : MeasurableSet E) :
    (shiftInflux μ r : Measure (Ioc (0 : ℝ) (T - r))).real E =
      (μ : Measure (Ioc (0 : ℝ) T)).real
        {s : Ioc (0 : ℝ) T | (s : ℝ) - r ∈ Subtype.val '' E} := by
  have hemb : MeasurableEmbedding (Subtype.val : Ioc (0 : ℝ) (T - r) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have hE' : MeasurableSet (Subtype.val '' E) := hemb.measurableSet_image.mpr hE
  have hcut : MeasurableSet {s : Ioc (0 : ℝ) T | r < (s : ℝ)} :=
    measurableSet_Ioi.preimage measurable_subtype_coe
  have hshift_meas : Measurable (fun s : Ioc (0 : ℝ) T ↦ (s : ℝ) - r) :=
    measurable_subtype_coe.sub measurable_const
  rw [shiftInflux_toMeasure, measureReal_def,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ hE,
    ← measureReal_def, map_measureReal_apply hshift_meas hE', measureReal_restrict_apply' hcut]
  congr 1; ext s; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_left_iff_imp]
  rintro ⟨u, _, hu⟩; linarith [u.2.1]

/-- Total mass of `shiftInflux μ r` equals `influxMass μ - cumulativeInflux μ r`. -/
theorem influxMass_shiftInflux {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (r : ℝ) :
    influxMass (shiftInflux μ r) = influxMass μ - cumulativeInflux μ r := by
  have hmeas : MeasurableSet {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ r} :=
    measurableSet_Iic.preimage measurable_subtype_coe
  rw [influxMass_def, shiftInflux_apply_real μ r MeasurableSet.univ, influxMass_def,
    cumulativeInflux_def, ← measureReal_sdiff (subset_univ _) hmeas]
  congr 1; ext s
  simp only [mem_ofPred_eq, mem_image, mem_univ, true_and, Subtype.exists, mem_Ioc, Set.mem_sdiff,
    not_le]
  exact ⟨fun ⟨a, ha, has⟩ ↦ by linarith [ha.1],
    fun h ↦ ⟨(s : ℝ) - r, ⟨by linarith, by linarith [s.2.2]⟩, rfl⟩⟩

/-- Shifting an influx measure never increases its total mass. -/
theorem influxMass_shiftInflux_le {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (r : ℝ) :
    influxMass (shiftInflux μ r) ≤ influxMass μ := by
  rw [influxMass_shiftInflux]; linarith [cumulativeInflux_nonneg μ r]

/-- Cumulative influx of `shiftInflux μ r` up to `u` equals the mass of `μ` on `(r, r + u]`. -/
theorem cumulativeInflux_shiftInflux {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (r u : ℝ) :
    cumulativeInflux (shiftInflux μ r) u =
      (μ : Measure (Ioc (0 : ℝ) T)).real {s : Ioc (0 : ℝ) T | r < (s : ℝ) ∧ (s : ℝ) ≤ r + u} := by
  have hmeas : MeasurableSet {v : Ioc (0 : ℝ) (T - r) | (v : ℝ) ≤ u} :=
    measurableSet_Iic.preimage measurable_subtype_coe
  rw [cumulativeInflux_def, shiftInflux_apply_real μ r hmeas]
  congr 1; ext s
  simp only [mem_ofPred_eq, mem_image, Subtype.exists, mem_Ioc]
  refine ⟨fun ⟨v, hv, hv_le, hvs⟩ ↦ ⟨by linarith [hv.1], by linarith⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  exact ⟨(s : ℝ) - r, ⟨by linarith, by linarith [s.2.2]⟩, by linarith, rfl⟩

/-- For `0 ≤ u`,
`cumulativeInflux (shiftInflux μ r) u = cumulativeInflux μ (r + u) - cumulativeInflux μ r`. -/
theorem cumulativeInflux_shiftInflux_eq_sub {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    cumulativeInflux (shiftInflux μ r) u = cumulativeInflux μ (r + u) - cumulativeInflux μ r := by
  have hmeas : MeasurableSet {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ r} :=
    measurableSet_Iic.preimage measurable_subtype_coe
  have hsub : {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ r} ⊆ {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ r + u} :=
    fun s hs ↦ show (s : ℝ) ≤ r + u by linarith [show (s : ℝ) ≤ r from hs]
  rw [cumulativeInflux_shiftInflux, cumulativeInflux_def, cumulativeInflux_def,
    ← measureReal_sdiff hsub hmeas]
  congr 1; ext s; simp [Set.mem_sdiff, and_comm]

/-- Time-shifting preserves the zero singular continuous part property of a boundary influx. -/
theorem hasZeroSingularContinuousPart_shiftInflux {T : ℝ} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    (hμ : HasZeroSingularContinuousPart μ) (r : ℝ) :
    HasZeroSingularContinuousPart (shiftInflux μ r) := by
  rw [hasZeroSingularContinuousPart_iff_forall_null_disjoint]
  intro E hE hvolE hdisjE
  have hE'_meas : MeasurableSet (Subtype.val '' E) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hE
  have hvolE' : volume (Subtype.val '' E) = 0 := by rwa [← volume_subtype measurableSet_Ioc hE]
  let F : Set (Ioc (0 : ℝ) T) := {s | (s : ℝ) - r ∈ Subtype.val '' E}
  have hF_meas : MeasurableSet F :=
    hE'_meas.preimage (measurable_subtype_coe.sub measurable_const)
  have hvolF : volume F = 0 := by
    rw [volume_subtype measurableSet_Ioc hF_meas]
    have hpre : volume ((fun x : ℝ ↦ x - r) ⁻¹' (Subtype.val '' E)) = 0 := by
      simpa [sub_eq_add_neg] using
        (measure_preimage_add_right volume (-r) (Subtype.val '' E)).trans hvolE'
    exact measure_mono_null (fun y ⟨s, hs, hy⟩ ↦ by
      change y - r ∈ Subtype.val '' E; rw [← hy]; exact hs) hpre
  have hdisjF : Disjoint F (Measure.positiveSingletons (μ : Measure _)) :=
    null_disjoint_of_pushforward_singletons hdisjE fun s ⟨u, huE, hu_eq⟩ ↦ ⟨u, huE, by
      rw [shiftInflux_apply_real μ r (measurableSet_singleton u)]
      have hm : s ∈ {w : Ioc (0 : ℝ) T | (w : ℝ) - r ∈ Subtype.val '' ({u} : Set _)} := by
        simp [hu_eq]
      exact measureReal_mono (singleton_subset_iff.mpr hm)⟩
  have hμF := (hasZeroSingularContinuousPart_iff_forall_null_disjoint μ).mp hμ F hF_meas
    hvolF hdisjF
  exact (measureReal_eq_zero_iff).mp <| by
    rw [shiftInflux_apply_real μ r hE, (measureReal_eq_zero_iff).mpr hμF]

/-- Two-parameter pushforward state on `[0, 1)` at time `t` from intermediate time `r` with state
`ρ_r` and boundary influx `μ|_{(r, t]}`. -/
def pushforwardStateFrom {T : ℝ} (X : ℝ → ℝ → ℝ → ℝ) (r t : ℝ)
    (ρ_r : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    FiniteMeasure (Ico (0 : ℝ) 1) :=
  let m₁ : Measure ℝ := Measure.map (fun x₀ : Ico (0 : ℝ) 1 ↦ X t r (x₀ : ℝ)) (ρ_r : Measure _)
  let m₂ : Measure ℝ := Measure.map (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
    ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | r < (s : ℝ) ∧ (s : ℝ) ≤ t})
  have : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure m₂ := Measure.isFiniteMeasure_map _ _
  ⟨Measure.comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ) (m₁ + m₂), inferInstance⟩

/-- Underlying `Measure` of `pushforwardStateFrom X r t ρ_r μ`. -/
theorem pushforwardStateFrom_toMeasure {T : ℝ} (X : ℝ → ℝ → ℝ → ℝ) (r t : ℝ)
    (ρ_r : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    (pushforwardStateFrom X r t ρ_r μ : Measure (Ico (0 : ℝ) 1)) =
      Measure.comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ)
        (Measure.map (fun x₀ : Ico (0 : ℝ) 1 ↦ X t r (x₀ : ℝ)) (ρ_r : Measure _) +
          Measure.map (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
            ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | r < (s : ℝ) ∧ (s : ℝ) ≤ t})) := rfl

/-- Evaluation of `pushforwardStateFrom` on any Borel subset `E ⊆ [0, 1)`. -/
theorem pushforwardStateFrom_apply_real {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ} {r t : ℝ}
    {ρ_r : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    (hx : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X t r (x₀ : ℝ)) (ρ_r : Measure _))
    (hs : AEMeasurable (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
      ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | r < (s : ℝ) ∧ (s : ℝ) ≤ t}))
    {E : Set (Ico (0 : ℝ) 1)} (hE : MeasurableSet E) :
    (pushforwardStateFrom X r t ρ_r μ : Measure (Ico (0 : ℝ) 1)).real E =
      (ρ_r : Measure (Ico (0 : ℝ) 1)).real
        {x₀ : Ico (0 : ℝ) 1 | X t r (x₀ : ℝ) ∈ Subtype.val '' E} +
      (μ : Measure (Ioc (0 : ℝ) T)).real
        {s : Ioc (0 : ℝ) T | r < (s : ℝ) ∧ (s : ℝ) ≤ t ∧ X t (s : ℝ) 0 ∈ Subtype.val '' E} := by
  have hemb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hE' : MeasurableSet (Subtype.val '' E) := hemb.measurableSet_image.mpr hE
  let m₁ : Measure ℝ := Measure.map (fun x₀ : Ico (0 : ℝ) 1 ↦ X t r (x₀ : ℝ)) (ρ_r : Measure _)
  let m₂ : Measure ℝ := Measure.map (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
    ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | r < (s : ℝ) ∧ (s : ℝ) ≤ t})
  have : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure m₂ := Measure.isFiniteMeasure_map _ _
  have hcut : MeasurableSet {s : Ioc (0 : ℝ) T | r < (s : ℝ) ∧ (s : ℝ) ≤ t} :=
    (measurableSet_Ioi.preimage measurable_subtype_coe).inter
      (measurableSet_Iic.preimage measurable_subtype_coe)
  rw [pushforwardStateFrom_toMeasure, measureReal_def,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs' ↦ hemb.measurableSet_image.mpr hs') (m₁ + m₂) hE,
    ← measureReal_def, measureReal_add_apply, map_measureReal_apply_of_aemeasurable hx hE',
    map_measureReal_apply_of_aemeasurable hs hE', measureReal_restrict_apply' hcut]
  congr 2; ext s; simp [and_left_comm, and_comm, and_assoc]

/-- Starting at `r = 0`, `pushforwardStateFrom X 0 t ρ₀ μ` coincides with `pushforwardState`. -/
@[simp, grind =]
theorem pushforwardStateFrom_zero_eq {T : ℝ} (X : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    pushforwardStateFrom X 0 t ρ₀ μ = pushforwardState X ρ₀ μ t := by
  ext E hE
  have hset : {s : Ioc (0 : ℝ) T | (0 : ℝ) < (s : ℝ) ∧ (s : ℝ) ≤ t} =
      {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t} := by ext s; exact and_iff_right s.2.1
  rw [pushforwardStateFrom_toMeasure, pushforwardState_toMeasure, hset]

/-- Pushing forward from `r` to `r + u` with influx `μ` coincides with pushing forward from `0` to
`u` along the time-shifted flow with shifted influx `shiftInflux μ r`. -/
theorem pushforwardStateFrom_eq_shift {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ} {r u : ℝ}
    {ρ_r : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    (hx : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X (r + u) r (x₀ : ℝ)) (ρ_r : Measure _))
    (hs : Measurable fun τ : ℝ ↦ X (r + u) τ 0) :
    pushforwardStateFrom X r (r + u) ρ_r μ =
      pushforwardState (fun u₁ u₂ x ↦ X (r + u₁) (r + u₂) x) ρ_r (shiftInflux μ r) u := by
  have hx' : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X (r + u) (r + 0) (x₀ : ℝ)) (ρ_r : Measure _) :=
    by simpa only [add_zero] using hx
  have hs₂ : Measurable fun v : Ioc (0 : ℝ) (T - r) ↦ X (r + u) (r + (v : ℝ)) 0 :=
    hs.comp (measurable_const.add measurable_subtype_coe)
  ext E hE
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [pushforwardStateFrom_apply_real hx (hs.comp measurable_subtype_coe).aemeasurable hE,
    pushforwardState_apply_real hx' hs₂.aemeasurable hE]
  simp only [add_zero]; congr 1
  have hmeas_v : MeasurableSet
      {v : Ioc (0 : ℝ) (T - r) | (v : ℝ) ≤ u ∧ X (r + u) (r + (v : ℝ)) 0 ∈ Subtype.val '' E} := by
    have hE' := (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hE
    exact (measurableSet_Iic.preimage measurable_subtype_coe).inter (hE'.preimage hs₂)
  rw [shiftInflux_apply_real μ r hmeas_v]; congr 1; ext s
  simp only [mem_ofPred_eq, mem_image, Subtype.exists, mem_Ioc]
  exact ⟨fun ⟨hrs, hsu, hsE⟩ ↦ ⟨(s : ℝ) - r, ⟨by linarith, by linarith [s.2.2]⟩,
      ⟨by linarith, by simpa only [add_sub_cancel] using hsE⟩, rfl⟩,
    fun ⟨v, hv, ⟨hvu, hvE⟩, hvs⟩ ↦ ⟨by linarith [hv.1], by linarith,
      by rwa [show r + v = (s : ℝ) by linarith] at hvE⟩⟩

/-- Semigroup composition property for the two-parameter pushforward state under flow semigroup,
nonnegativity, and non-reentry hypotheses. -/
theorem pushforwardStateFrom_comp {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ} {r s t : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t)
    (ρ_r : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (hXts : Measurable (fun x : Ico (0 : ℝ) 1 ↦ X t s (x : ℝ)))
    (hXsr : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X s r (x₀ : ℝ)) (ρ_r : Measure _))
    (hXtr : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X t r (x₀ : ℝ)) (ρ_r : Measure _))
    (hXsμ : AEMeasurable (fun τ : Ioc (0 : ℝ) T ↦ X s (τ : ℝ) 0)
      ((μ : Measure _).restrict {τ : Ioc (0 : ℝ) T | r < (τ : ℝ) ∧ (τ : ℝ) ≤ s}))
    (hXtμ : AEMeasurable (fun τ : Ioc (0 : ℝ) T ↦ X t (τ : ℝ) 0)
      ((μ : Measure _).restrict {τ : Ioc (0 : ℝ) T | r < (τ : ℝ) ∧ (τ : ℝ) ≤ t}))
    (hsemi_x : ∀ x₀ : Ico (0 : ℝ) 1, X t s (X s r (x₀ : ℝ)) = X t r (x₀ : ℝ))
    (hnn_x : ∀ x₀ : Ico (0 : ℝ) 1, 0 ≤ X s r (x₀ : ℝ))
    (hre_x : ∀ x₀ : Ico (0 : ℝ) 1, 1 ≤ X s r (x₀ : ℝ) → 1 ≤ X t r (x₀ : ℝ))
    (hsemi_τ : ∀ τ : Ioc (0 : ℝ) T, r < (τ : ℝ) → (τ : ℝ) ≤ s →
      X t s (X s (τ : ℝ) 0) = X t (τ : ℝ) 0)
    (hnn_τ : ∀ τ : Ioc (0 : ℝ) T, r < (τ : ℝ) → (τ : ℝ) ≤ s → 0 ≤ X s (τ : ℝ) 0)
    (hre_τ : ∀ τ : Ioc (0 : ℝ) T, r < (τ : ℝ) → (τ : ℝ) ≤ s →
      1 ≤ X s (τ : ℝ) 0 → 1 ≤ X t (τ : ℝ) 0) :
    pushforwardStateFrom X s t (pushforwardStateFrom X r s ρ_r μ) μ =
      pushforwardStateFrom X r t ρ_r μ := by
  let S (a b : ℝ) : Set (Ioc (0 : ℝ) T) := {τ | a < (τ : ℝ) ∧ (τ : ℝ) ≤ b}
  have hSm (a b : ℝ) : MeasurableSet (S a b) :=
    (measurableSet_Ioi.preimage measurable_subtype_coe).inter
      (measurableSet_Iic.preimage measurable_subtype_coe)
  have hsub_st : S s t ⊆ S r t := fun _ h ↦ ⟨lt_of_le_of_lt hrs h.1, h.2⟩
  have hXtμ₂ : AEMeasurable (fun τ : Ioc (0 : ℝ) T ↦ X t (τ : ℝ) 0)
      ((μ : Measure _).restrict (S s t)) := hXtμ.mono_measure (Measure.restrict_mono hsub_st le_rfl)
  ext E hE
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  have hE'_meas : MeasurableSet (Subtype.val '' E) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hE
  let F : Set (Ico (0 : ℝ) 1) := {x | X t s (x : ℝ) ∈ Subtype.val '' E}
  have hF_meas : MeasurableSet F := hE'_meas.preimage hXts
  have hF_img (y : ℝ) : y ∈ Subtype.val '' F ↔ y ∈ Ico (0 : ℝ) 1 ∧ X t s y ∈ Subtype.val '' E :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.2, hx⟩, fun ⟨hy, hyE⟩ ↦ ⟨⟨y, hy⟩, hyE, rfl⟩⟩
  rw [pushforwardStateFrom_apply_real hXts.aemeasurable hXtμ₂ hE,
    pushforwardStateFrom_apply_real hXsr hXsμ hF_meas,
    pushforwardStateFrom_apply_real hXtr hXtμ hE]
  have hx_set : {x₀ : Ico (0 : ℝ) 1 | X s r (x₀ : ℝ) ∈ Subtype.val '' F} =
      {x₀ : Ico (0 : ℝ) 1 | X t r (x₀ : ℝ) ∈ Subtype.val '' E} := by
    ext x₀; simp only [mem_ofPred_eq, hF_img, hsemi_x x₀]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hnn_x x₀, ?_⟩, h⟩⟩
    by_contra hge; rcases h with ⟨y, _, hy⟩; linarith [y.2.2, hre_x x₀ (le_of_not_gt hge)]
  have hτ_set : {τ : Ioc (0 : ℝ) T | r < (τ : ℝ) ∧ (τ : ℝ) ≤ s ∧
        X s (τ : ℝ) 0 ∈ Subtype.val '' F} =
      {τ : Ioc (0 : ℝ) T | r < (τ : ℝ) ∧ (τ : ℝ) ≤ s ∧ X t (τ : ℝ) 0 ∈ Subtype.val '' E} := by
    ext τ; simp only [mem_ofPred_eq, hF_img]
    refine ⟨fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, by rwa [← hsemi_τ τ h1 h2]⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    refine ⟨h1, h2, ⟨hnn_τ τ h1 h2, ?_⟩, by rwa [hsemi_τ τ h1 h2]⟩
    by_contra hge; rcases h3 with ⟨y, _, hy⟩; linarith [y.2.2, hre_τ τ h1 h2 (le_of_not_gt hge)]
  rw [hx_set, hτ_set, add_assoc]; congr 1
  let A : Set (Ioc (0 : ℝ) T) := {τ | X t (τ : ℝ) 0 ∈ Subtype.val '' E}
  have hS_union : S r s ∪ S s t = S r t := by
    ext τ; simp only [S, mem_union, mem_ofPred_eq]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ (le_or_gt (τ : ℝ) s).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩)⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hst⟩
    · exact ⟨lt_of_le_of_lt hrs h1, h2⟩
  have hres : (μ : Measure _).restrict (S r t) =
      (μ : Measure _).restrict (S r s) + (μ : Measure _).restrict (S s t) := by
    rw [← hS_union, Measure.restrict_union
      (Set.disjoint_left.mpr fun _ (h1 : _ < _ ∧ _ ≤ s) (h2 : s < _ ∧ _ ≤ _) ↦
        not_lt.mpr h1.2 h2.1) (hSm s t)]
  have hadd := congrArg (fun m : Measure (Ioc (0 : ℝ) T) ↦ m.real A) hres
  rw [measureReal_add_apply, measureReal_restrict_apply' (hSm r t),
    measureReal_restrict_apply' (hSm r s), measureReal_restrict_apply' (hSm s t)] at hadd
  have hA_eq (a b : ℝ) : A ∩ S a b =
      {τ : Ioc (0 : ℝ) T | a < (τ : ℝ) ∧ (τ : ℝ) ≤ b ∧ X t (τ : ℝ) 0 ∈ Subtype.val '' E} := by
    ext τ; exact ⟨fun ⟨hA, h1, h2⟩ ↦ ⟨h1, h2, hA⟩, fun ⟨h1, h2, hA⟩ ↦ ⟨hA, h1, h2⟩⟩
  rw [hA_eq r s, hA_eq s t, hA_eq r t] at hadd; exact hadd.symm

/-- Specialization of `pushforwardStateFrom_comp` to translation semiflows
`X t' r' x = x + ξ t' - ξ r'` generated by a monotone curve `ξ` on `[0, T]`. -/
theorem pushforwardStateFrom_comp_of_monotone {T r s t : ℝ} {ξ : ℝ → ℝ}
    (hξ : MonotoneOn ξ (Icc (0 : ℝ) T)) (h0r : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (ρ_r : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    pushforwardStateFrom (fun t' r' x ↦ x + ξ t' - ξ r') s t
        (pushforwardStateFrom (fun t' r' x ↦ x + ξ t' - ξ r') r s ρ_r μ) μ =
      pushforwardStateFrom (fun t' r' x ↦ x + ξ t' - ξ r') r t ρ_r μ := by
  have hξ_sub_meas : Measurable fun τ : Ioc (0 : ℝ) T ↦ ξ (τ : ℝ) :=
    Monotone.measurable fun τ₁ τ₂ hle ↦
      hξ (Ioc_subset_Icc_self τ₁.2) (Ioc_subset_Icc_self τ₂.2) hle
  have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨h0r.trans hrs, hst.trans htT⟩
  have hξ_rs : ξ r ≤ ξ s := hξ ⟨h0r, (hrs.trans hst).trans htT⟩ hsIcc hrs
  have hξ_st : ξ s ≤ ξ t := hξ hsIcc ⟨h0r.trans (hrs.trans hst), htT⟩ hst
  refine pushforwardStateFrom_comp hrs hst ρ_r μ
    ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable
    ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable.aemeasurable
    ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable.aemeasurable
    ((measurable_const.add measurable_const).sub hξ_sub_meas).aemeasurable
    ((measurable_const.add measurable_const).sub hξ_sub_meas).aemeasurable
    (fun _ ↦ by ring) (fun x₀ ↦ by linarith [x₀.2.1]) (fun _ h ↦ by linarith)
    (fun _ _ _ ↦ by ring) (fun τ _ hτs ↦ by linarith [hξ (Ioc_subset_Icc_self τ.2) hsIcc hτs])
    (fun _ _ _ h ↦ by linarith)

end ShiftedInfluxAndSemigroup

end Papers.arxiv_1903_00797
