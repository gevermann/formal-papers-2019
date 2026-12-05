module

public import Papers.arxiv_1906_03309.OptimalMaps
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Examples for Backward Martingale Optimal Transport (`arXiv:1906.03309`, §5)

Formalizes §5 (`Kyle-one-period.tex` lines 1382–1571, `\label{ex:1}`, `\label{ex:2}`,
`\label{ex:3}`) of Kramkov–Xu (`arXiv:1906.03309`):
- `example_1` (`\label{ex:1}`): linear optimal map and unique optimal plan/dual line for
  zero-mean square-integrable `Y = (Y₁, Y₂)` with linear conditional expectations on one-dimensional
  linear combinations.
- `nu2`, `example_2_plan`, `example_2_map` (`\label{ex:2}`): discrete three-point marginal where
  the optimal plan attains `-4 / 9` while the infimum over admissible maps `X ∈ 𝒳(Y)` is `-1 / 3`.
- `example_3` (`\label{ex:3}`): atomless target marginal `law Y` where optimal plan and map
  infimum values coincide, a unique optimal plan exists, yet no optimal map exists.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 0. Shared Private Helpers -/

private abbrev R2 := ℝ × ℝ

private abbrev R4 := R2 × R2

private abbrev comapM {Ω α : Type*} [MeasurableSpace α] (f : Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap f inferInstance

private theorem hasFiniteMoment_of_memLp_id {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
    (h : MemLp (id : Z → Z) 2 μ) : TauCeti.HasFiniteMoment 2 μ :=
  TauCeti.hasFiniteMoment_def.2 ⟨0, h.congr_eNorm measurable_edist_right.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩

private theorem hasFiniteMoment_map_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → R2} (hYm : Measurable Y) (hY : MemLp Y 2 P) :
    TauCeti.HasFiniteMoment 2 (P.map Y) :=
  hasFiniteMoment_of_memLp_id
    ((memLp_map_measure_iff measurable_id.aestronglyMeasurable hYm.aemeasurable).2 hY)

private theorem memLp_two_prod {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Ω → E} {g : Ω → F}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ (f ω, g ω)) 2 P :=
  (hf.norm.add hg.norm).mono' (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))

/-! ### 1. Example 1: Linear Optimal Map (`ex:1`) -/

section Example1

private theorem isMaximalMonotoneSet_line {l : ℝ} (hl : 0 < l) :
    IsMaximalMonotoneSet {x : R2 | x.2 = l * x.1} := by
  rw [isMaximalMonotoneSet_iff_pointwise]
  refine ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ ?_⟩
  · rw [cost_apply, show r.2 = l * r.1 from hr, show s.2 = l * s.1 from hs]
    nlinarith [sq_nonneg (r.1 - s.1)]
  · change z.2 = l * z.1
    set δ : ℝ := (z.2 - l * z.1) / (2 * l)
    have hc := hz (z.1 + δ, l * (z.1 + δ)) rfl
    rw [cost_apply, show (z.1 - (z.1 + δ)) * (z.2 - l * (z.1 + δ)) =
      -((z.2 - l * z.1) ^ 2 / (4 * l)) from by dsimp only [δ]; field_simp [hl.ne']; ring] at hc
    have hsq0 : (z.2 - l * z.1) ^ 2 = 0 := le_antisymm (by
      have h := mul_le_mul_of_nonneg_right (show (z.2 - l * z.1) ^ 2 / (4 * l) ≤ 0 by linarith)
        (show 0 ≤ 4 * l by positivity)
      rwa [div_mul_cancel₀ _ (by positivity : 4 * l ≠ 0), zero_mul] at h) (sq_nonneg _)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)

private theorem example_1_phiG_line {l : ℝ} (hl : 0 < l) (y : R2) :
    let u : R2 := ((1 / 2 : ℝ) * y.1 + (1 / (2 * l)) * y.2,
      (l / 2 : ℝ) * y.1 + (1 / 2) * y.2)
    u ∈ {x : R2 | x.2 = l * x.1} ∧
      phiG {x : R2 | x.2 = l * x.1} y = (cost u y : EReal) ∧
      ∀ x ∈ {x : R2 | x.2 = l * x.1}, phiG {x : R2 | x.2 = l * x.1} y = (cost x y : EReal) →
        x = u := by
  dsimp only
  let G : Set R2 := {x : R2 | x.2 = l * x.1}
  let u : R2 := ((1 / 2 : ℝ) * y.1 + (1 / (2 * l)) * y.2, (l / 2 : ℝ) * y.1 + (1 / 2) * y.2)
  have huG : u ∈ G := by
    change (l / 2 : ℝ) * y.1 + (1 / 2) * y.2 = l * ((1 / 2 : ℝ) * y.1 + (1 / (2 * l)) * y.2)
    field_simp [hl.ne']
  have hdiff (x : R2) (hx : x ∈ G) : cost x y - cost u y = l * (x.1 - u.1) ^ 2 := by
    rw [cost_apply, cost_apply, show x.2 = l * x.1 from hx]; dsimp only [u]; field_simp [hl.ne']
    ring
  have hphi : phiG G y = (cost u y : EReal) := by
    refine le_antisymm (phiG_le_cost huG) (le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 ?_)
    linarith [hdiff x hx, mul_nonneg hl.le (sq_nonneg (x.1 - u.1))]
  refine ⟨huG, hphi, fun x hx hxe ↦ ?_⟩
  rw [hphi, EReal.coe_eq_coe_iff] at hxe
  have hsq : l * (x.1 - u.1) ^ 2 = 0 := by linarith [hdiff x hx]
  have hx1 : x.1 = u.1 := sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hsq).resolve_left hl.ne'))
  exact Prod.ext hx1 (by rw [show x.2 = l * x.1 from hx, show u.2 = l * u.1 from huG, hx1])

private theorem support_subset_of_ae {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : Measure Z} {S : Set Z} (hS : IsClosed S) (hae : ∀ᵐ x ∂μ, x ∈ S) :
    μ.support ⊆ S := fun x hx ↦ by_contra fun hn ↦
  ((Measure.mem_support_iff_forall x).1 hx Sᶜ (hS.isOpen_compl.mem_nhds hn)).ne' (ae_iff.1 hae)

private theorem fst_mem_support_of_mem_support {γ : Measure R4} {z : R4}
    (hz : z ∈ γ.support) : z.1 ∈ γ.fst.support := (Measure.mem_support_iff_forall z.1).2
  fun _U hU ↦ let ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hU
  ((Measure.mem_support_iff_forall z).1 hz (Prod.fst ⁻¹' V)
    ((hVo.preimage continuous_fst).mem_nhds hzV)).trans_le
    ((Measure.map_apply measurable_fst hVo.measurableSet).symm ▸ measure_mono hVU)

/-- **Example 1 (`\label{ex:1}`, Linear optimal map)**: for zero-mean square-integrable
`Y = (Y₁, Y₂)` whose coordinate conditional expectations given any linear combination
`Z = a₁ Y₁ + a₂ Y₂` are linear projections `(E[Yᵢ Z] / E[Z²]) Z`, the line `x₂ = (σ₂ / σ₁) x₁`
is a dual maximizer, the pushforward of `(X, Y)` is the unique optimal plan, and `X` is the
unique optimal map. -/
theorem example_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P)
    (hmean1 : ∫ ω, (Y ω).1 ∂P = 0) (hmean2 : ∫ ω, (Y ω).2 ∂P = 0)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hvar1 : ∫ ω, (Y ω).1 ^ 2 ∂P = σ₁ ^ 2) (hvar2 : ∫ ω, (Y ω).2 ^ 2 ∂P = σ₂ ^ 2)
    (hlin1 : ∀ a₁ a₂ : ℝ,
      let Z : Ω → ℝ := fun ω ↦ a₁ * (Y ω).1 + a₂ * (Y ω).2
      P[(fun ω ↦ (Y ω).1) | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
        fun ω ↦ ((∫ ω', (Y ω').1 * Z ω' ∂P) / (∫ ω', Z ω' ^ 2 ∂P)) * Z ω)
    (hlin2 : ∀ a₁ a₂ : ℝ,
      let Z : Ω → ℝ := fun ω ↦ a₁ * (Y ω).1 + a₂ * (Y ω).2
      P[(fun ω ↦ (Y ω).2) | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
        fun ω ↦ ((∫ ω', (Y ω').2 * Z ω' ∂P) / (∫ ω', Z ω' ^ 2 ∂P)) * Z ω) :
    let l : ℝ := σ₂ / σ₁
    let G : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.2 = l * x.1}
    let X : Ω → ℝ × ℝ := fun ω ↦
      ((1 / 2 : ℝ) * (Y ω).1 + (1 / (2 * l)) * (Y ω).2,
        (l / 2 : ℝ) * (Y ω).1 + (1 / 2) * (Y ω).2)
    IsDualMaximizer (P.map Y) G ∧
      (IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X ω, Y ω))) ∧
        ∀ γ', IsOptimalPlan (P.map Y) γ' → γ' = P.map (fun ω ↦ (X ω, Y ω))) ∧
      (IsOptimalMap P Y X ∧ ∀ X', IsOptimalMap P Y X' → X' =ᵐ[P] X) := by
  dsimp only
  set l : ℝ := σ₂ / σ₁
  have hl : 0 < l := div_pos hσ₂ hσ₁
  set G : Set R2 := {x : R2 | x.2 = l * x.1}
  have hG : IsMaximalMonotoneSet G := isMaximalMonotoneSet_line hl
  let f : R2 → R2 := fun y ↦
    ((1 / 2 : ℝ) * y.1 + (1 / (2 * l)) * y.2, (l / 2 : ℝ) * y.1 + (1 / 2) * y.2)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_meas : Measurable f := hf_cont.measurable
  set X : Ω → R2 := fun ω ↦ f (Y ω)
  have hXm : Measurable X := hf_meas.comp hYm
  have hY1_lp : MemLp (fun ω ↦ (Y ω).1) 2 P := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hY
  have hY2_lp : MemLp (fun ω ↦ (Y ω).2) 2 P := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hY
  let Z : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (Y ω).1 + (1 / (2 * l)) * (Y ω).2
  have hZm : Measurable Z := by dsimp only [Z]; fun_prop
  have hZ_lp : MemLp Z 2 P := (hY1_lp.const_mul (1 / 2)).add (hY2_lp.const_mul (1 / (2 * l)))
  have hX2_eq : ∀ ω, (X ω).2 = l * Z ω := fun ω ↦ by
    dsimp only [X, f, Z]; field_simp [hl.ne']
  have hX_lp : MemLp X 2 P := memLp_two_prod hZ_lp
    ((hZ_lp.const_mul l).ae_eq (ae_of_all P fun ω ↦ (hX2_eq ω).symm))
  have hcomap : comapM X = comapM Z := by
    let φ : ℝ → R2 := fun t ↦ (t, l * t)
    have hφ_meas : Measurable φ := by dsimp only [φ]; fun_prop
    have hX_eq_φZ : X = φ ∘ Z := funext fun ω ↦ Prod.ext rfl (hX2_eq ω)
    have hZ_eq_fstX : Z = Prod.fst ∘ X := rfl
    refine le_antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
      rw [hX_eq_φZ, Set.preimage_comp]
      exact MeasurableSpace.measurableSet_comap.2 ⟨φ ⁻¹' t, hφ_meas ht, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
      rw [hZ_eq_fstX, Set.preimage_comp]
      exact MeasurableSpace.measurableSet_comap.2 ⟨Prod.fst ⁻¹' t, measurable_fst ht, rfl⟩
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := hZ_lp.integrable_sq
  have hY1sq_int : Integrable (fun ω ↦ (Y ω).1 ^ 2) P := hY1_lp.integrable_sq
  have hY2sq_int : Integrable (fun ω ↦ (Y ω).2 ^ 2) P := hY2_lp.integrable_sq
  have hY12_int : Integrable (fun ω ↦ (Y ω).1 * (Y ω).2) P := hY1_lp.integrable_mul hY2_lp
  have hint1 : ∫ ω, (Y ω).1 * Z ω ∂P =
      (1 / 2 : ℝ) * σ₁ ^ 2 + (1 / (2 * l)) * ∫ ω, (Y ω).1 * (Y ω).2 ∂P := by
    rw [show (fun ω ↦ (Y ω).1 * Z ω) =
        fun ω ↦ (1 / 2 : ℝ) * ((Y ω).1 ^ 2) + (1 / (2 * l)) * ((Y ω).1 * (Y ω).2) from
      funext fun ω ↦ by dsimp only [Z]; ring,
      integral_add (hY1sq_int.const_mul _) (hY12_int.const_mul _),
      integral_const_mul, integral_const_mul, hvar1]
  have hint2 : ∫ ω, (Y ω).2 * Z ω ∂P =
      (1 / 2 : ℝ) * ∫ ω, (Y ω).1 * (Y ω).2 ∂P + (1 / (2 * l)) * σ₂ ^ 2 := by
    rw [show (fun ω ↦ (Y ω).2 * Z ω) =
        fun ω ↦ (1 / 2 : ℝ) * ((Y ω).1 * (Y ω).2) + (1 / (2 * l)) * ((Y ω).2 ^ 2) from
      funext fun ω ↦ by dsimp only [Z]; ring,
      integral_add (hY12_int.const_mul _) (hY2sq_int.const_mul _),
      integral_const_mul, integral_const_mul, hvar2]
  have hintZ2 : ∫ ω, Z ω ^ 2 ∂P = (1 / 4 : ℝ) * σ₁ ^ 2 +
      (1 / (2 * l)) * ∫ ω, (Y ω).1 * (Y ω).2 ∂P + (1 / (4 * l ^ 2)) * σ₂ ^ 2 := by
    have hg1 : Integrable (fun ω ↦
        (1 / 4 : ℝ) * (Y ω).1 ^ 2 + (1 / (2 * l)) * ((Y ω).1 * (Y ω).2)) P :=
      (hY1sq_int.const_mul _).add (hY12_int.const_mul _)
    rw [show (fun ω ↦ Z ω ^ 2) = fun ω ↦ ((1 / 4 : ℝ) * (Y ω).1 ^ 2 +
          (1 / (2 * l)) * ((Y ω).1 * (Y ω).2)) + (1 / (4 * l ^ 2)) * (Y ω).2 ^ 2 from
        funext fun ω ↦ by dsimp only [Z]; ring,
      integral_add hg1 (hY2sq_int.const_mul _),
      integral_add (hY1sq_int.const_mul _) (hY12_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hvar1, hvar2]
  have hσ2_eq : σ₂ = l * σ₁ := by dsimp only [l]; field_simp [hσ₁.ne']
  have hrel1 : ∫ ω, (Y ω).1 * Z ω ∂P = ∫ ω, Z ω ^ 2 ∂P := by
    rw [hint1, hintZ2, hσ2_eq]; field_simp [hl.ne']; ring
  have hrel2 : ∫ ω, (Y ω).2 * Z ω ∂P = l * ∫ ω, Z ω ^ 2 ∂P := by
    rw [hint2, hintZ2, hσ2_eq]; field_simp [hl.ne']; ring
  have hce : P[Y | comapM X] =ᵐ[P] X := by
    rw [hcomap]
    have hY_int : Integrable Y P := hY.integrable one_le_two
    by_cases hZ0 : ∫ ω', Z ω' ^ 2 ∂P = 0
    · have hZae0 : Z =ᵐ[P] 0 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hZ2_int).1 hZ0).mono fun ω h ↦
          sq_eq_zero_iff.1 h
      have hXae0 : X =ᵐ[P] (0 : Ω → R2) := hZae0.mono fun ω (hz0 : Z ω = 0) ↦
        Prod.ext hz0 (by rw [hX2_eq, hz0, mul_zero]; rfl)
      have hY_mean : ∫ ω, Y ω ∂P = (0, 0) := Prod.ext
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hY_int |>.symm.trans hmean1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hY_int |>.symm.trans hmean2)
      have hce0 : P[Y | comapM Z] =ᵐ[P] (0 : Ω → R2) := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq hZm.comap_le hY_int
          (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
          stronglyMeasurable_const.aestronglyMeasurable).symm
        obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
        rw [integral_zero]
        have hZ_null : P {ω | Z ω ≠ 0} = 0 := ae_iff.1 hZae0
        by_cases h0B : (0 : ℝ) ∈ B
        · have hcompl : P (Z ⁻¹' B)ᶜ = 0 := measure_mono_null
            (show (Z ⁻¹' B)ᶜ ⊆ {ω | Z ω ≠ 0} from
              fun ω hω hz ↦ hω (by simpa [mem_preimage, hz] using h0B)) hZ_null
          rw [← integral_indicator (hB.preimage hZm), integral_congr_ae ((ae_iff.2 hcompl).mono
            fun ω hω ↦ Set.indicator_of_mem (by simpa only [mem_compl_iff, not_not] using hω) Y),
            hY_mean]; rfl
        · rw [Measure.restrict_eq_zero.2 (measure_mono_null (show Z ⁻¹' B ⊆ {ω | Z ω ≠ 0} from
            fun ω hω hz ↦ h0B (by simpa [mem_preimage, hz] using hω)) hZ_null),
            integral_zero_measure]
      exact hce0.trans hXae0.symm
    · have hl1 := hlin1 (1 / 2) (1 / (2 * l))
      have hl2 := hlin2 (1 / 2) (1 / (2 * l))
      dsimp only at hl1 hl2
      have hce1 : P[(fun ω ↦ (Y ω).1) | comapM Z] =ᵐ[P] fun ω ↦ (X ω).1 := by
        filter_upwards [hl1] with ω hω
        change P[(fun ω ↦ (Y ω).1) | comapM Z] ω = Z ω
        rw [hω, hrel1, div_self hZ0, one_mul]
      have hce2 : P[(fun ω ↦ (Y ω).2) | comapM Z] =ᵐ[P] fun ω ↦ (X ω).2 := by
        filter_upwards [hl2] with ω hω
        rw [hX2_eq, hω, hrel2, mul_div_cancel_right₀ l hZ0]
      have hc1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM Z)
      have hc2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM Z)
      filter_upwards [hc1, hc2, hce1, hce2] with ω h1 h2 hce1' hce2'
      dsimp only [Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] at h1 h2
      exact Prod.ext (h1.trans hce1') (h2.trans hce2')
  have hX_mem : X ∈ Xcal P Y :=
    mem_Xcal_iff.2 ⟨hXm, hX_lp, ⟨f, hf_meas, ae_of_all P fun _ ↦ rfl⟩, hce⟩
  have hν_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν_mom : TauCeti.HasFiniteMoment 2 (P.map Y) := hasFiniteMoment_map_of_memLp hYm hY
  obtain ⟨hγ_mem, _⟩ := law_prod_mem_Gamma_of_mem_Xcal hY hX_mem
  set γ : Measure R4 := P.map (fun ω ↦ (X ω, Y ω))
  have hS_closed : IsClosed {z : R4 | z.1 = f z.2} :=
    isClosed_eq continuous_fst (hf_cont.comp continuous_snd)
  have hS_full : ∀ᵐ z ∂γ, z ∈ {z : R4 | z.1 = f z.2} := by
    rw [ae_iff, show {z : R4 | ¬ z ∈ {z : R4 | z.1 = f z.2}} = ({z : R4 | z.1 = f z.2})ᶜ from rfl,
      Measure.map_apply (hXm.prodMk hYm) hS_closed.measurableSet.compl,
      show (fun ω ↦ (X ω, Y ω)) ⁻¹' ({z : R4 | z.1 = f z.2})ᶜ = ∅ from
        eq_empty_iff_forall_notMem.2 fun _ h ↦ h rfl, measure_empty]
  have hsupp_S := support_subset_of_ae hS_closed hS_full
  have hsupp_eq : ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2 := fun z hz ↦ by
    rw [show z.1 = f z.2 from hsupp_S hz]; exact (example_1_phiG_line hl z.2).2.1.symm
  obtain ⟨hγ_opt, hG_dual⟩ := (theorem_2_char hν_mom hγ_mem hG).2 hsupp_eq
  have hγ_uniq : ∀ γ', IsOptimalPlan (P.map Y) γ' → γ' = γ := fun γ' hγ'_opt ↦ by
    have hγ'_mem := ((isOptimalPlan_def _ _).1 hγ'_opt).1
    have _ := (mem_Gamma_iff.1 hγ'_mem).1.isProbabilityMeasure
    have hchar := (theorem_2_char hν_mom hγ'_mem hG).1 ⟨hγ'_opt, hG_dual⟩
    have hm_sub := theorem_2_marginal_subset hγ'_opt hG_dual
    have hae_z : ∀ᵐ z ∂γ', z = (f z.2, z.2) :=
      (ae_iff.2 (Measure.measure_compl_support (μ := γ'))).mono fun z hz ↦ Prod.ext
        ((example_1_phiG_line hl z.2).2.2 z.1 (hm_sub (fst_mem_support_of_mem_support hz))
          (hchar z hz).symm) rfl
    calc γ' = γ'.map id := (Measure.map_id (μ := γ')).symm
      _ = γ'.map ((fun y : R2 ↦ (f y, y)) ∘ Prod.snd) := Measure.map_congr hae_z
      _ = (γ'.snd).map (fun y : R2 ↦ (f y, y)) :=
          (Measure.map_map (hf_meas.prodMk measurable_id') measurable_snd).symm
      _ = γ := by rw [(mem_Gamma_iff.1 hγ'_mem).2,
          Measure.map_map (hf_meas.prodMk measurable_id') hYm]; rfl
  refine ⟨hG_dual, ⟨hγ_opt, hγ_uniq⟩, (isOptimalMap_def P Y X).2
    ⟨hX_mem, fun X' hX' ↦ (law_prod_mem_Gamma_of_mem_Xcal hY hX_mem).2 ▸ plan_le_map hY hγ_opt hX'⟩,
    fun X' hX'_opt ↦ ?_⟩
  obtain ⟨hX'_mem, hX'_min⟩ := (isOptimalMap_def P Y X').1 hX'_opt
  obtain ⟨hγ'_mem, hγ'_cost⟩ := law_prod_mem_Gamma_of_mem_Xcal hY hX'_mem
  have hγ'_opt : IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X' ω, Y ω))) :=
    (isOptimalPlan_def _ _).2 ⟨hγ'_mem, fun ζ hζ ↦ by
      rw [← hγ'_cost]
      exact (hX'_min X hX_mem).trans
        ((law_prod_mem_Gamma_of_mem_Xcal hY hX_mem).2.trans_le
          (((isOptimalPlan_def _ _).1 hγ_opt).2 ζ hζ))⟩
  have hX'_meas : Measurable X' := (mem_Xcal_iff.1 hX'_mem).1
  exact ae_iff.2 (by
    change P ((fun ω ↦ (X' ω, Y ω)) ⁻¹' ({z : R4 | z.1 = f z.2})ᶜ) = 0
    rw [← Measure.map_apply (hX'_meas.prodMk hYm) hS_closed.measurableSet.compl, hγ_uniq _ hγ'_opt]
    exact ae_iff.1 hS_full)

end Example1

/-! ### 2. Example 2: Optimal Map vs. Optimal Plan Gap (`ex:2`) -/

section Example2

private theorem ennreal_13 : (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl

private theorem ennreal_16 : (1 / 6 : ℝ≥0∞) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
  rw [one_div, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private theorem ennreal_one_third_add : (1 / 3 : ℝ≥0∞) + 1 / 3 + 1 / 3 = 1 := by
  rw [ennreal_13, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
  exact congrArg ENNReal.ofNNReal (by ext; norm_num)

private theorem ennreal_one_sixth_add : (1 / 3 : ℝ≥0∞) + 1 / 6 + 1 / 3 + 1 / 6 = 1 := by
  rw [ennreal_13, ennreal_16, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add,
    ← ENNReal.coe_one]
  exact congrArg ENNReal.ofNNReal (by ext; norm_num)

private theorem ennreal_sixth_plus_sixth : (6 : ℝ≥0∞)⁻¹ + 6⁻¹ = 3⁻¹ := by
  rw [← one_div (6 : ℝ≥0∞), ← one_div (3 : ℝ≥0∞), ennreal_13, ennreal_16, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by ext; norm_num)

/-- Concrete three-point uniform probability measure
`ν₂ = (1/3) δ_{(-1,1)} + (1/3) δ_{(0,-1)} + (1/3) δ_{(1,0)}` on `ℝ × ℝ` from Example 2. -/
def nu2 : Measure (ℝ × ℝ) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac ((-1 : ℝ), (1 : ℝ)) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (-1 : ℝ)) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ))

/-- Definitional unfolding of `nu2`. -/
theorem nu2_def :
    nu2 = (1 / 3 : ℝ≥0∞) • Measure.dirac ((-1 : ℝ), (1 : ℝ)) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (-1 : ℝ)) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ)) := (rfl)

/-- `nu2` is a Borel probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_nu2 : IsProbabilityMeasure nu2 := ⟨by
  simp only [nu2_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ennreal_one_third_add⟩

/-- `nu2` has finite second moment (`ν₂ ∈ 𝒫₂(ℝ²)`). -/
theorem hasFiniteMoment_nu2 : TauCeti.HasFiniteMoment 2 nu2 := by
  have _ := Measure.smul_finite (Measure.dirac ((-1 : ℝ), (1 : ℝ)))
    (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac ((0 : ℝ), (-1 : ℝ)))
    (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac ((1 : ℝ), (0 : ℝ)))
    (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
  rw [nu2_def]
  exact (((TauCeti.hasFiniteMoment_dirac 2 ((-1 : ℝ), (1 : ℝ))).smul_measure
    (by norm_num)).add_measure ((TauCeti.hasFiniteMoment_dirac 2 ((0 : ℝ), (-1 : ℝ))).smul_measure
      (by norm_num))).add_measure
    ((TauCeti.hasFiniteMoment_dirac 2 ((1 : ℝ), (0 : ℝ))).smul_measure (by norm_num))

private theorem isMaximalMonotoneSet_G2 :
    IsMaximalMonotoneSet {x : R2 | cost x (-1, 1) = -8 / 9 ∧ -1 < x.1} := by
  let G2 : Set R2 := {x : R2 | cost x (-1, 1) = -8 / 9 ∧ -1 < x.1}
  rw [isMaximalMonotoneSet_iff_pointwise]
  refine ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ ?_⟩
  · rw [cost_apply] at ⊢
    have hr1p : 0 < r.1 + 1 := by linarith [hr.2]
    have hs1p : 0 < s.1 + 1 := by linarith [hs.2]
    have hr2 : r.2 - 1 = (-8 / 9) / (r.1 + 1) := eq_div_of_mul_eq hr1p.ne'
      (by rw [show (r.2 - 1) * (r.1 + 1) = cost r (-1, 1) from by rw [cost_apply]; ring, hr.1])
    have hs2 : s.2 - 1 = (-8 / 9) / (s.1 + 1) := eq_div_of_mul_eq hs1p.ne'
      (by rw [show (s.2 - 1) * (s.1 + 1) = cost s (-1, 1) from by rw [cost_apply]; ring, hs.1])
    have hdiff : r.2 - s.2 = (8 / 9 : ℝ) * (r.1 - s.1) / ((r.1 + 1) * (s.1 + 1)) := by
      rw [show r.2 - s.2 = (r.2 - 1) - (s.2 - 1) from by ring, hr2, hs2]
      field_simp [hr1p.ne', hs1p.ne']; ring
    rw [hdiff, show (r.1 - s.1) * ((8 / 9 : ℝ) * (r.1 - s.1) / ((r.1 + 1) * (s.1 + 1))) =
      (8 / 9 : ℝ) * (r.1 - s.1) ^ 2 / ((r.1 + 1) * (s.1 + 1)) from by ring]
    positivity
  · by_cases hz1 : z.1 ≤ -1
    · by_cases hz2 : 1 ≤ z.2
      · have hcz := hz ((-1 / 3 : ℝ), (-1 / 3 : ℝ)) ⟨by simp [cost_apply]; norm_num, by norm_num⟩
        rw [cost_apply] at hcz; dsimp only at hcz; nlinarith
      · rw [not_le] at hz2
        let δ : ℝ := 4 / (9 * (1 - z.2))
        have hδ : 0 < δ := by dsimp only [δ]; positivity [sub_pos.2 hz2]
        let r : R2 := (-1 + δ, 2 * z.2 - 1)
        have hcz := hz r ⟨by
          rw [cost_apply]; dsimp only [r, δ]; field_simp [(sub_pos.2 hz2).ne']; ring, by linarith⟩
        rw [cost_apply] at hcz; dsimp only [r] at hcz
        nlinarith [mul_neg_of_neg_of_pos (show z.1 - (-1 + δ) < 0 by linarith)
          (show 0 < z.2 - (2 * z.2 - 1) by linarith)]
    · rw [not_le] at hz1
      have hz1p : 0 < z.1 + 1 := by linarith
      let w₂ : ℝ := 1 - (8 / 9) / (z.1 + 1)
      by_cases hzw : z.2 = w₂
      · exact ⟨by rw [cost_apply, hzw]; dsimp only [w₂]; field_simp [hz1p.ne']; ring, hz1⟩
      · let d : ℝ := z.2 - w₂; have hd : d ≠ 0 := sub_ne_zero.2 hzw
        let δ : ℝ := min ((z.1 + 1) / 2) ((9 / 32) * (z.1 + 1) ^ 2 * |d|)
        have hδ : 0 < δ := lt_min (by positivity) (by positivity [abs_pos.2 hd])
        let ε : ℝ := if 0 < d then δ else -δ
        have hε_abs : |ε| = δ := by
          dsimp only [ε]; split_ifs <;> [exact abs_of_pos hδ; exact abs_neg δ ▸ abs_of_pos hδ]
        have hε_bd : |ε| ≤ (z.1 + 1) / 2 := hε_abs ▸ min_le_left _ _
        have hε_bd2 : |ε| ≤ (9 / 32) * (z.1 + 1) ^ 2 * |d| := hε_abs ▸ min_le_right _ _
        have hz1ε : 0 < z.1 + ε + 1 := by linarith [(abs_le.1 hε_bd).1]
        let r : R2 := (z.1 + ε, 1 - (8 / 9) / (z.1 + ε + 1))
        have hcz := hz r ⟨by
          rw [cost_apply]; dsimp only [r]; field_simp [hz1ε.ne']; ring, by linarith⟩
        rw [cost_apply] at hcz
        have hdiff2 : z.2 - r.2 = d - (8 / 9 : ℝ) * ε / ((z.1 + 1) * (z.1 + ε + 1)) := by
          dsimp only [r, d, w₂]; field_simp [hz1p.ne', hz1ε.ne']; ring
        have hrem_bd : |(8 / 9 : ℝ) * ε / ((z.1 + 1) * (z.1 + ε + 1))| ≤ |d| / 2 := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / 9),
            abs_of_pos (mul_pos hz1p hz1ε)]
          have hden : (z.1 + 1) ^ 2 / 2 ≤ (z.1 + 1) * (z.1 + ε + 1) := by
            nlinarith [mul_le_mul_of_nonneg_left (show (z.1 + 1) / 2 ≤ z.1 + ε + 1 by
              linarith [(abs_le.1 hε_bd).1]) hz1p.le]
          calc (8 / 9 : ℝ) * |ε| / ((z.1 + 1) * (z.1 + ε + 1))
              ≤ (8 / 9 : ℝ) * ((9 / 32) * (z.1 + 1) ^ 2 * |d|) / ((z.1 + 1) ^ 2 / 2) := by gcongr
            _ = |d| / 2 := by field_simp [hz1p.ne']; ring
        have hprod1 : d * (z.1 - r.1) < 0 := by
          rw [show z.1 - r.1 = -ε from by dsimp only [r]; ring]; dsimp only [ε]
          split_ifs with hdp <;> [nlinarith; nlinarith [lt_of_le_of_ne (not_lt.1 hdp) hd]]
        have hprod2 : 0 < d * (z.2 - r.2) := by
          rw [hdiff2]
          have habs : |d * ((8 / 9 : ℝ) * ε / ((z.1 + 1) * (z.1 + ε + 1)))| ≤ d ^ 2 / 2 := by
            rw [abs_mul]; calc |d| * |(8 / 9 : ℝ) * ε / ((z.1 + 1) * (z.1 + ε + 1))|
                ≤ |d| * (|d| / 2) := mul_le_mul_of_nonneg_left hrem_bd (abs_nonneg d)
              _ = d ^ 2 / 2 := by rw [← sq_abs d]; ring
          linarith [(abs_le.1 habs).2, show 0 < d ^ 2 / 2 from by positivity]
        have hneg_sq : d ^ 2 * ((z.1 - r.1) * (z.2 - r.2)) < 0 := by
          rw [show d ^ 2 * ((z.1 - r.1) * (z.2 - r.2)) = (d * (z.1 - r.1)) * (d * (z.2 - r.2))
            from by ring]
          exact mul_neg_of_neg_of_pos hprod1 hprod2
        linarith [mul_nonneg (sq_nonneg d) hcz]

private theorem phiG_G2_vals :
    let G2 : Set R2 := {x : R2 | cost x (-1, 1) = -8 / 9 ∧ -1 < x.1}
    let z1 : R2 := (-1 / 3, -1 / 3)
    let z2 : R2 := (1 / 3, 1 / 3)
    z1 ∈ G2 ∧ z2 ∈ G2 ∧
      phiG G2 (-1, 1) = ((-8 / 9 : ℝ) : EReal) ∧
      phiG G2 (0, -1) = ((-2 / 9 : ℝ) : EReal) ∧
      phiG G2 (1, 0) = ((-2 / 9 : ℝ) : EReal) ∧
      cost z1 (-1, 1) = -8 / 9 ∧ cost z2 (-1, 1) = -8 / 9 ∧
      cost z1 (0, -1) = -2 / 9 ∧ cost z2 (1, 0) = -2 / 9 := by
  dsimp only
  let G2 : Set R2 := {x : R2 | cost x (-1, 1) = -8 / 9 ∧ -1 < x.1}
  let z1 : R2 := (-1 / 3, -1 / 3)
  let z2 : R2 := (1 / 3, 1 / 3)
  have hz1 : z1 ∈ G2 := ⟨by simp [z1, cost_apply]; norm_num, by norm_num⟩
  have hz2 : z2 ∈ G2 := ⟨by simp [z2, cost_apply]; norm_num, by norm_num⟩
  have hc10 : cost z1 (-1, 1) = -8 / 9 := by simp [z1, cost_apply]; norm_num
  have hc20 : cost z2 (-1, 1) = -8 / 9 := by simp [z2, cost_apply]; norm_num
  have hc11 : cost z1 (0, -1) = -2 / 9 := by simp [z1, cost_apply]; norm_num
  have hc22 : cost z2 (1, 0) = -2 / 9 := by simp [z2, cost_apply]; norm_num
  have hphi0 : phiG G2 (-1, 1) = ((-8 / 9 : ℝ) : EReal) := by
    refine le_antisymm ((phiG_le_cost hz1).trans_eq (by rw [hc10])) ?_
    refine le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 hx.1.ge
  have hcurve (x : R2) (hx : x ∈ G2) : 0 < x.1 + 1 ∧ x.2 = 1 - (8 / 9 : ℝ) / (x.1 + 1) := by
    have hx1p : 0 < x.1 + 1 := by linarith [hx.2]
    refine ⟨hx1p, ?_⟩
    have hc := hx.1; rw [cost_apply] at hc; field_simp [hx1p.ne']; linarith
  have hphi1 : phiG G2 (0, -1) = ((-2 / 9 : ℝ) : EReal) := by
    refine le_antisymm ((phiG_le_cost hz1).trans_eq (by rw [hc11]))
      (le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 ?_)
    obtain ⟨hx1p, hx2⟩ := hcurve x hx
    have hdiff : cost x (0, -1) - (-2 / 9) = 2 * (3 * x.1 + 1) ^ 2 / (9 * (x.1 + 1)) := by
      rw [cost_apply, hx2]; field_simp [hx1p.ne']; ring
    linarith [show 0 ≤ 2 * (3 * x.1 + 1) ^ 2 / (9 * (x.1 + 1)) by positivity]
  have hphi2 : phiG G2 (1, 0) = ((-2 / 9 : ℝ) : EReal) := by
    refine le_antisymm ((phiG_le_cost hz2).trans_eq (by rw [hc22]))
      (le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 ?_)
    obtain ⟨hx1p, hx2⟩ := hcurve x hx
    have hdiff : cost x (1, 0) - (-2 / 9) = (3 * x.1 - 1) ^ 2 / (9 * (x.1 + 1)) := by
      rw [cost_apply, hx2]; field_simp [hx1p.ne']; ring
    linarith [show 0 ≤ (3 * x.1 - 1) ^ 2 / (9 * (x.1 + 1)) by positivity]
  exact ⟨hz1, hz2, hphi0, hphi1, hphi2, hc10, hc20, hc11, hc22⟩

private def gamma2Ex2 : Measure R4 :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((0 : ℝ), (-1 : ℝ))) +
    (1 / 6 : ℝ≥0∞) • Measure.dirac (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ))) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (0 : ℝ))) +
    (1 / 6 : ℝ≥0∞) • Measure.dirac (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ)))

private theorem integral_gamma2Ex2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : R4 → E) :
    ∫ z, g z ∂gamma2Ex2 =
      (1 / 3 : ℝ) • g (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((0 : ℝ), (-1 : ℝ))) +
        (1 / 6 : ℝ) • g (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ))) +
        (1 / 3 : ℝ) • g (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (0 : ℝ))) +
        (1 / 6 : ℝ) • g (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ))) := by
  let p1 : R4 := (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((0 : ℝ), (-1 : ℝ)))
  let p2 : R4 := (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ)))
  let p3 : R4 := (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (0 : ℝ)))
  let p4 : R4 := (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ)))
  have hi (p : R4) (c : ℝ≥0∞) (hc : c ≠ ∞) : Integrable g (c • Measure.dirac p) :=
    have _ := Measure.smul_finite (Measure.dirac p) hc
    (integrable_dirac (by simp)).smul_measure hc
  have h1 := hi p1 (1 / 3) (by norm_num); have h2 := hi p2 (1 / 6) (by norm_num)
  have h3 := hi p3 (1 / 3) (by norm_num); have h4 := hi p4 (1 / 6) (by norm_num)
  have _ := Measure.smul_finite (Measure.dirac p1) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac p2) (by norm_num : (1 / 6 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac p3) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac p4) (by norm_num : (1 / 6 : ℝ≥0∞) ≠ ∞)
  change ∫ z, g z ∂(((1 / 3 : ℝ≥0∞) • Measure.dirac p1 + (1 / 6 : ℝ≥0∞) • Measure.dirac p2 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac p3) + (1 / 6 : ℝ≥0∞) • Measure.dirac p4) = _
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac _ p1, integral_dirac _ p2, integral_dirac _ p3, integral_dirac _ p4]
  simp [p1, p2, p3, p4]

/-- **Example 2 (optimal plan and dual maximizer, `\label{ex:2}`)**: for the discrete uniform
three-point measure `nu2`, the two-point maximal monotone hyperbola branch `G₂` is a dual
maximizer and `γ₂` is an optimal plan in `Gamma nu2` with transport cost `-4 / 9`. -/
theorem example_2_plan :
    let z1 : ℝ × ℝ := (-1 / 3, -1 / 3)
    let z2 : ℝ × ℝ := (1 / 3, 1 / 3)
    let G2 : Set (ℝ × ℝ) := {x : ℝ × ℝ | cost x (-1, 1) = -8 / 9 ∧ -1 < x.1}
    let gamma2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac (z1, (0, -1)) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (z1, (-1, 1)) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (z2, (1, 0)) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (z2, (-1, 1))
    IsMaximalMonotoneSet G2 ∧ gamma2 ∈ Gamma nu2 ∧ IsOptimalPlan nu2 gamma2 ∧
      IsDualMaximizer nu2 G2 ∧ ∫ z, cost z.1 z.2 ∂gamma2 = -4 / 9 := by
  dsimp only
  have hG2 : IsMaximalMonotoneSet {x : R2 | cost x (-1, 1) = -8 / 9 ∧ -1 < x.1} :=
    isMaximalMonotoneSet_G2
  have _ : IsProbabilityMeasure nu2 := isProbabilityMeasure_nu2
  have hν2 : TauCeti.HasFiniteMoment 2 nu2 := hasFiniteMoment_nu2
  let p1 : R4 := (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((0 : ℝ), (-1 : ℝ)))
  let p2 : R4 := (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ)))
  let p3 : R4 := (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (0 : ℝ)))
  let p4 : R4 := (((1 / 3 : ℝ), (1 / 3 : ℝ)), ((-1 : ℝ), (1 : ℝ)))
  have hprob : IsProbabilityMeasure gamma2Ex2 := ⟨by
    simp only [gamma2Ex2, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ennreal_one_sixth_add⟩
  have _ := Measure.smul_finite (Measure.dirac p1) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac p2) (by norm_num : (1 / 6 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac p3) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
  have _ := Measure.smul_finite (Measure.dirac p4) (by norm_num : (1 / 6 : ℝ≥0∞) ≠ ∞)
  have hmom : TauCeti.HasFiniteMoment 2 gamma2Ex2 := by
    change TauCeti.HasFiniteMoment 2
      (((1 / 3 : ℝ≥0∞) • Measure.dirac p1 + (1 / 6 : ℝ≥0∞) • Measure.dirac p2 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac p3) + (1 / 6 : ℝ≥0∞) • Measure.dirac p4)
    exact ((((TauCeti.hasFiniteMoment_dirac 2 p1).smul_measure (by norm_num)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 p2).smul_measure (by norm_num))).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 p3).smul_measure (by norm_num))).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 p4).smul_measure (by norm_num))
  have hmart : IsMartingaleMeasure gamma2Ex2 := by
    refine (isMartingaleMeasure_iff_integral_continuous_bdd gamma2Ex2).2
      ⟨hprob, hmom, fun f _ _ ↦ ?_⟩
    rw [integral_gamma2Ex2 (fun z : R4 ↦ f z.1 • (z.2 - z.1))]
    ext <;> simp <;> ring
  have hsnd : gamma2Ex2.snd = nu2 := by
    change Measure.map Prod.snd gamma2Ex2 = nu2
    rw [gamma2Ex2]; simp_rw [Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
    rw [nu2_def]
    ext s hs
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h0 : ((-1 : ℝ), (1 : ℝ)) ∈ s <;>
      by_cases h1 : ((0 : ℝ), (-1 : ℝ)) ∈ s <;>
      by_cases h2 : ((1 : ℝ), (0 : ℝ)) ∈ s <;>
      simp only [one_div, h0, h1, h2, indicator_of_mem, indicator_of_notMem, Pi.one_apply,
      mul_one, mul_zero, add_zero, zero_add, not_false_eq_true] <;>
      first | exact ennreal_sixth_plus_sixth | (rw [← ennreal_sixth_plus_sixth]; ring)
  have hmem : gamma2Ex2 ∈ Gamma nu2 := (mem_Gamma_iff).2 ⟨hmart, hsnd⟩
  have hsupp_sub : gamma2Ex2.support ⊆ {p1, p2, p3, p4} := by
    have hfin : ({p1, p2, p3, p4} : Set R4).Finite := ({p1, p2, p3, p4} : Set R4).toFinite
    refine support_subset_of_ae hfin.isClosed ?_
    rw [ae_iff]; change gamma2Ex2 ({p1, p2, p3, p4} : Set R4)ᶜ = 0
    simp only [gamma2Ex2, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hfin.isClosed.measurableSet.compl]
    simp [p1, p2, p3, p4]
  obtain ⟨_, _, hphi0, hphi1, hphi2, hc10, hc20, hc11, hc22⟩ := phiG_G2_vals
  have hsupp_eq : ∀ z ∈ gamma2Ex2.support,
      (cost z.1 z.2 : EReal) = phiG {x : R2 | cost x (-1, 1) = -8 / 9 ∧ -1 < x.1} z.2 := by
    intro z hz
    rcases hsupp_sub hz with rfl | rfl | rfl | rfl
    · dsimp only [p1]; rw [hc11, hphi1]
    · dsimp only [p2]; rw [hc10, hphi0]
    · dsimp only [p3]; rw [hc22, hphi2]
    · dsimp only [p4]; rw [hc20, hphi0]
  obtain ⟨hopt, hdual⟩ := (theorem_2_char hν2 hmem hG2).2 hsupp_eq
  have hcost : ∫ z, cost z.1 z.2 ∂gamma2Ex2 = -4 / 9 := by
    rw [integral_gamma2Ex2 (fun z : R4 ↦ cost z.1 z.2)]
    dsimp only; rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hc11, hc10, hc22, hc20]
    norm_num
  exact ⟨hG2, hmem, hopt, hdual, hcost⟩

/-- **Example 2 (optimal map infimum and inequality direction, `\label{ex:2}`)**: for any random
variable `Y` with law `nu2`, every admissible map `X ∈ Xcal P Y` has cost at least `-1 / 3`
(attained by the constant zero map), so the map infimum is `-1 / 3` while the optimal plan
`gamma2` attains `-4 / 9 < -1 / 3` (refuting the slip `-1 / 3 < -4 / 9` at
`Kyle-one-period.tex:1465`, `arXiv:1906.03309`). -/
theorem example_2_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ} (hYm : Measurable Y) (hmap : P.map Y = nu2) :
    let gamma2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), (0, -1)) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), (-1, 1)) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (((1 / 3 : ℝ), (1 / 3 : ℝ)), (1, 0)) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (((1 / 3 : ℝ), (1 / 3 : ℝ)), (-1, 1))
    (∀ X ∈ Xcal P Y, (-1 / 3 : ℝ) ≤ ∫ ω, cost (X ω) (Y ω) ∂P) ∧
      ((fun _ : Ω ↦ ((0 : ℝ), (0 : ℝ))) ∈ Xcal P Y ∧
        ∫ ω, cost ((0 : ℝ), (0 : ℝ)) (Y ω) ∂P = (-1 / 3 : ℝ)) ∧
      sInf ((fun X ↦ ∫ ω, cost (X ω) (Y ω) ∂P) '' Xcal P Y) = (-1 / 3 : ℝ) ∧
      ∫ z, cost z.1 z.2 ∂gamma2 <
        sInf ((fun X ↦ ∫ ω, cost (X ω) (Y ω) ∂P) '' Xcal P Y) ∧
      ((-4 / 9 : ℝ) < -1 / 3 ∧ ¬ ((-1 / 3 : ℝ) < -4 / 9)) := by
  dsimp only
  let y0 : R2 := ((-1 : ℝ), (1 : ℝ)); let y1 : R2 := ((0 : ℝ), (-1 : ℝ))
  let y2 : R2 := ((1 : ℝ), (0 : ℝ))
  let A0 : Set Ω := Y ⁻¹' {y0}; let A1 : Set Ω := Y ⁻¹' {y1}; let A2 : Set Ω := Y ⁻¹' {y2}
  have hA0m : MeasurableSet A0 := (measurableSet_singleton y0).preimage hYm
  have hA1m : MeasurableSet A1 := (measurableSet_singleton y1).preimage hYm
  have hA2m : MeasurableSet A2 := (measurableSet_singleton y2).preimage hYm
  have hPA (y : R2) (hy : y = y0 ∨ y = y1 ∨ y = y2) : P (Y ⁻¹' {y}) = 1 / 3 := by
    rw [← Measure.map_apply hYm (measurableSet_singleton y), hmap, nu2_def]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    rcases hy with rfl | rfl | rfl <;> simp [y0, y1, y2]
  have hPA0 : P A0 = 1 / 3 := hPA y0 (Or.inl rfl)
  have hPA1 : P A1 = 1 / 3 := hPA y1 (Or.inr (Or.inl rfl))
  have hPA2 : P A2 = 1 / 3 := hPA y2 (Or.inr (Or.inr rfl))
  have hY_mem : ∀ᵐ ω ∂P, Y ω = y0 ∨ Y ω = y1 ∨ Y ω = y2 := by
    rw [ae_iff]; change P (Y ⁻¹' ({y0, y1, y2} : Set R2)ᶜ) = 0
    have hfin : ({y0, y1, y2} : Set R2).Finite := ({y0, y1, y2} : Set R2).toFinite
    rw [← Measure.map_apply hYm hfin.isClosed.measurableSet.compl, hmap, nu2_def]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hfin.isClosed.measurableSet.compl]; simp [y0, y1, y2]
  have _ : IsProbabilityMeasure nu2 := isProbabilityMeasure_nu2
  have hY_lp : MemLp Y 2 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hYm.aemeasurable).1
      (hmap ▸ hasFiniteMoment_nu2.memLp_id)
  have hY_int : Integrable Y P := hY_lp.integrable one_le_two
  have hint_nu2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (g : R2 → E) (hg : Measurable g) :
      ∫ ω, g (Y ω) ∂P = (1 / 3 : ℝ) • g y0 + (1 / 3 : ℝ) • g y1 + (1 / 3 : ℝ) • g y2 := by
    rw [← integral_map hYm.aemeasurable hg.aestronglyMeasurable, hmap, nu2_def]
    have hi (y : R2) : Integrable g ((1 / 3 : ℝ≥0∞) • Measure.dirac y) :=
      have _ := Measure.smul_finite (Measure.dirac y) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have _ := Measure.smul_finite (Measure.dirac y0) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
    have _ := Measure.smul_finite (Measure.dirac y1) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
    have _ := Measure.smul_finite (Measure.dirac y2) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞)
    rw [integral_add_measure ((hi y0).add_measure (hi y1)) (hi y2),
      integral_add_measure (hi y0) (hi y1), integral_smul_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac _ y0, integral_dirac _ y1, integral_dirac _ y2]
    simp [y0, y1, y2]
  have hmeanY : ∫ ω, Y ω ∂P = ((0 : ℝ), (0 : ℝ)) := by
    change ∫ ω, (id : R2 → R2) (Y ω) ∂P = _
    rw [hint_nu2 (id : R2 → R2) measurable_id]
    ext <;> simp [y0, y1, y2]
  have hX0_mem : (fun _ : Ω ↦ ((0 : ℝ), (0 : ℝ))) ∈ Xcal P Y := by
    simpa [hmeanY] using const_mem_Xcal hY_lp
  have hX0_cost : ∫ ω, cost ((0 : ℝ), (0 : ℝ)) (Y ω) ∂P = (-1 / 3 : ℝ) := by
    rw [hint_nu2 (fun y : R2 ↦ cost (0, 0) y)
      (measurable_cost.comp (measurable_const.prodMk measurable_id))]
    simp [y0, y1, y2, cost_apply]
    norm_num
  have hlb : ∀ X ∈ Xcal P Y, (-1 / 3 : ℝ) ≤ ∫ ω, cost (X ω) (Y ω) ∂P := by
    intro X hX
    obtain ⟨hXm, _, ⟨f, hfm, hXf⟩, hce⟩ := (mem_Xcal_iff).1 hX
    let x0 : R2 := f y0
    let x1 : R2 := f y1
    let x2 : R2 := f y2
    have hX012 : ∀ᵐ ω ∂P,
        (ω ∈ A0 → X ω = x0) ∧ (ω ∈ A1 → X ω = x1) ∧ (ω ∈ A2 → X ω = x2) :=
      hXf.mono fun ω hω ↦
        ⟨fun h ↦ by
           simp only [A0, mem_preimage, mem_singleton_iff] at h; rw [hω, Function.comp_apply, h],
         fun h ↦ by
           simp only [A1, mem_preimage, mem_singleton_iff] at h; rw [hω, Function.comp_apply, h],
         fun h ↦ by
           simp only [A2, mem_preimage, mem_singleton_iff] at h; rw [hω, Function.comp_apply, h]⟩
    have hint_part (φ : Ω → R2) (v0 v1 v2 : R2)
        (h0 : ∀ᵐ ω ∂P, ω ∈ A0 → φ ω = v0) (h1 : ∀ᵐ ω ∂P, ω ∈ A1 → φ ω = v1)
        (h2 : ∀ᵐ ω ∂P, ω ∈ A2 → φ ω = v2) (x : R2) :
        ∫ ω in X ⁻¹' {x}, φ ω ∂P =
          (if x0 = x then (1 / 3 : ℝ) • v0 else 0) +
            (if x1 = x then (1 / 3 : ℝ) • v1 else 0) +
            (if x2 = x then (1 / 3 : ℝ) • v2 else 0) := by
      have hae : (X ⁻¹' {x}).indicator φ =ᵐ[P] fun ω ↦
          (if x0 = x then A0.indicator (fun _ ↦ v0) ω else 0) +
            (if x1 = x then A1.indicator (fun _ ↦ v1) ω else 0) +
            (if x2 = x then A2.indicator (fun _ ↦ v2) ω else 0) := by
        filter_upwards [hY_mem, hX012, h0, h1, h2] with ω hy hx h0' h1' h2'
        rcases hy with hy0 | hy1 | hy2
        · have h1n : ω ∉ A1 := by simp [A1, y0, y1, hy0]
          have h2n : ω ∉ A2 := by simp [A2, y0, y2, hy0]
          by_cases hxe : x0 = x <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem,
            show ω ∈ A0 from hy0, h1n, h2n, hx.1 hy0, hxe, h0' hy0]
        · have h0n : ω ∉ A0 := by simp [A0, y0, y1, hy1]
          have h2n : ω ∉ A2 := by simp [A2, y1, y2, hy1]
          by_cases hxe : x1 = x <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem,
            show ω ∈ A1 from hy1, h0n, h2n, hx.2.1 hy1, hxe, h1' hy1]
        · have h0n : ω ∉ A0 := by simp [A0, y0, y2, hy2]
          have h1n : ω ∉ A1 := by simp [A1, y1, y2, hy2]
          by_cases hxe : x2 = x <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem,
            show ω ∈ A2 from hy2, h0n, h1n, hx.2.2 hy2, hxe, h2' hy2]
      have hi_term (A : Set Ω) (hAm : MeasurableSet A) (v : R2) (p : Prop) [Decidable p] :
          Integrable (fun ω ↦ if p then A.indicator (fun _ ↦ v) ω else 0) P := by
        by_cases hp : p
        · simpa [hp] using (integrableOn_const (hs := measure_ne_top P A)).integrable_indicator hAm
        · simp [hp]
      have hterm (A : Set Ω) (hAm : MeasurableSet A) (hPA_eq : P A = 1 / 3) (v : R2) (p : Prop)
          [Decidable p] : ∫ ω, (if p then A.indicator (fun _ ↦ v) ω else 0) ∂P =
            if p then (1 / 3 : ℝ) • v else 0 := by
        by_cases hp : p <;> simp [hp, integral_indicator hAm, Measure.real, hPA_eq,
          ENNReal.toReal_inv]
      have hi0 := hi_term A0 hA0m v0 (x0 = x)
      have hi1 := hi_term A1 hA1m v1 (x1 = x)
      have hi2 := hi_term A2 hA2m v2 (x2 = x)
      have h01_int : Integrable (fun ω ↦ (if x0 = x then A0.indicator (fun _ ↦ v0) ω else 0) +
          (if x1 = x then A1.indicator (fun _ ↦ v1) ω else 0)) P := hi0.add hi1
      rw [← integral_indicator ((measurableSet_singleton x).preimage hXm), integral_congr_ae hae,
        integral_add h01_int hi2, integral_add hi0 hi1,
        hterm A0 hA0m hPA0 v0 (x0 = x), hterm A1 hA1m hPA1 v1 (x1 = x),
        hterm A2 hA2m hPA2 v2 (x2 = x)]
    have hcond_eq (x : R2) :
        (if x0 = x then (1 / 3 : ℝ) • x0 else 0) +
            (if x1 = x then (1 / 3 : ℝ) • x1 else 0) +
            (if x2 = x then (1 / 3 : ℝ) • x2 else 0) =
          (if x0 = x then (1 / 3 : ℝ) • y0 else 0) +
            (if x1 = x then (1 / 3 : ℝ) • y1 else 0) +
            (if x2 = x then (1 / 3 : ℝ) • y2 else 0) := by
      have h1 := hint_part X x0 x1 x2
        (hX012.mono fun _ h ↦ h.1) (hX012.mono fun _ h ↦ h.2.1) (hX012.mono fun _ h ↦ h.2.2) x
      have h2 := hint_part Y y0 y1 y2
        (ae_of_all P fun _ h ↦ h) (ae_of_all P fun _ h ↦ h) (ae_of_all P fun _ h ↦ h) x
      have hce_int : ∫ ω in X ⁻¹' {x}, Y ω ∂P = ∫ ω in X ⁻¹' {x}, X ω ∂P := by
        have hs : MeasurableSet[comapM X] (X ⁻¹' {x}) := ⟨{x}, measurableSet_singleton x, rfl⟩
        rw [← setIntegral_condExp hXm.comap_le hY_int hs]
        exact setIntegral_congr_ae (hXm.comap_le _ hs) (hce.mono fun _ h _ ↦ h)
      rw [← h1, ← h2, hce_int]
    have hcost_eq : ∫ ω, cost (X ω) (Y ω) ∂P =
        (1 / 3 : ℝ) * (cost x0 y0 + cost x1 y1 + cost x2 y2) := by
      let g : R2 → ℝ := fun y ↦ cost (f y) y
      have hg_m : Measurable g := measurable_cost.comp (hfm.prodMk measurable_id)
      have hcost_ae : (fun ω ↦ cost (X ω) (Y ω)) =ᵐ[P] fun ω ↦ g (Y ω) :=
        hXf.mono fun ω hω ↦ by dsimp only [g, Function.comp_apply] at *; rw [hω]
      rw [integral_congr_ae hcost_ae, hint_nu2 g hg_m]
      dsimp only [g, x0, x1, x2, smul_eq_mul]; ring
    rw [hcost_eq]
    by_cases h01 : x0 = x1 <;> by_cases h02 : x0 = x2 <;> by_cases h12 : x1 = x2
    · have ha := hcond_eq x0; rw [← h01, ← h02] at ha
      simp only [↓reduceIte, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, y0, y1, y2] at ha
      rw [← h01, ← h02, show x0 = (0, 0) from Prod.ext (by linarith) (by linarith)]
      simp only [cost_apply, y0, y1, y2]; norm_num
    · exact absurd (h01.symm.trans h02) h12
    · exact absurd (h01.trans h12) h02
    · have ha := hcond_eq x0; have hb := hcond_eq x2; rw [← h01] at ha hb
      simp only [↓reduceIte, h02, Ne.symm h02, add_zero, zero_add, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, y0, y1, y2] at ha hb
      rw [← h01, show x0 = (-1 / 2, 0) from Prod.ext (by linarith) (by linarith),
        show x2 = (1, 0) from Prod.ext (by linarith) (by linarith)]
      simp only [cost_apply, y0, y1, y2]; norm_num
    · exact absurd (h02.trans h12.symm) h01
    · have ha := hcond_eq x0; have hb := hcond_eq x1; rw [← h02] at ha hb
      simp only [↓reduceIte, h01, Ne.symm h01, add_zero, zero_add, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, y0, y1, y2] at ha hb
      rw [← h02, show x0 = (0, 1 / 2) from Prod.ext (by linarith) (by linarith),
        show x1 = (0, -1) from Prod.ext (by linarith) (by linarith)]
      simp only [cost_apply, y0, y1, y2]; norm_num
    · have ha := hcond_eq x0; have hb := hcond_eq x1; rw [← h12] at ha hb
      simp only [↓reduceIte, h01, Ne.symm h01, add_zero, zero_add, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, y0, y1, y2] at ha hb
      rw [← h12, show x0 = (-1, 1) from Prod.ext (by linarith) (by linarith),
        show x1 = (1 / 2, -1 / 2) from Prod.ext (by linarith) (by linarith)]
      simp only [cost_apply, y0, y1, y2]; norm_num
    · have ha := hcond_eq x0; have hb := hcond_eq x1; have hc := hcond_eq x2
      simp only [↓reduceIte, h01, Ne.symm h01, h02, Ne.symm h02, h12, Ne.symm h12, add_zero,
        zero_add, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, y0, y1, y2] at ha hb hc
      rw [show x0 = (-1, 1) from Prod.ext (by linarith) (by linarith),
        show x1 = (0, -1) from Prod.ext (by linarith) (by linarith),
        show x2 = (1, 0) from Prod.ext (by linarith) (by linarith)]
      simp only [cost_apply, y0, y1, y2]; norm_num
  have hsInf_eq : sInf ((fun X ↦ ∫ ω, cost (X ω) (Y ω) ∂P) '' Xcal P Y) = (-1 / 3 : ℝ) := by
    refine le_antisymm ?_ (le_csInf ⟨_, _, hX0_mem, rfl⟩ ?_)
    · exact csInf_le ⟨-1 / 3, by rintro _ ⟨X, hX, rfl⟩; exact hlb X hX⟩ ⟨_, hX0_mem, hX0_cost⟩
    · rintro _ ⟨X, hX, rfl⟩; exact hlb X hX
  have hplan_cost : ∫ z, cost z.1 z.2 ∂gamma2Ex2 = -4 / 9 := example_2_plan.2.2.2.2
  refine ⟨hlb, ⟨hX0_mem, hX0_cost⟩, hsInf_eq, ?_, by norm_num⟩
  change ∫ z, cost z.1 z.2 ∂gamma2Ex2 < _
  rw [hplan_cost, hsInf_eq]
  norm_num

/-- Specialization of `example_2_map` to `(Ω = ℝ × ℝ, P = nu2, Y = id)`. -/
theorem example_2_map_nu2 :
    let _ : IsProbabilityMeasure nu2 := isProbabilityMeasure_nu2
    let gamma2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), (0, -1)) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (((-1 / 3 : ℝ), (-1 / 3 : ℝ)), (-1, 1)) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (((1 / 3 : ℝ), (1 / 3 : ℝ)), (1, 0)) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (((1 / 3 : ℝ), (1 / 3 : ℝ)), (-1, 1))
    (∀ X ∈ Xcal nu2 id, (-1 / 3 : ℝ) ≤ ∫ ω, cost (X ω) ω ∂nu2) ∧
      ((fun _ : ℝ × ℝ ↦ ((0 : ℝ), (0 : ℝ))) ∈ Xcal nu2 id ∧
        ∫ ω, cost ((0 : ℝ), (0 : ℝ)) ω ∂nu2 = (-1 / 3 : ℝ)) ∧
      sInf ((fun X ↦ ∫ ω, cost (X ω) ω ∂nu2) '' Xcal nu2 id) = (-1 / 3 : ℝ) ∧
      ∫ z, cost z.1 z.2 ∂gamma2 <
        sInf ((fun X ↦ ∫ ω, cost (X ω) ω ∂nu2) '' Xcal nu2 id) ∧
      ((-4 / 9 : ℝ) < -1 / 3 ∧ ¬ ((-1 / 3 : ℝ) < -4 / 9)) :=
  let _ : IsProbabilityMeasure nu2 := isProbabilityMeasure_nu2
  example_2_map (P := nu2) (Y := id) measurable_id Measure.map_id

end Example2

/-! ### 3. Example 3: Optimal Map May Not Exist (`ex:3`) -/

section Example3

private def G3 : Set R2 :=
  {x : R2 | (x.1 < 0 ∧ x.2 = 3 * x.1) ∨ (0 ≤ x.1 ∧ x.2 = x.1 / 3)}

private def gG3 (t : ℝ) : ℝ :=
  if t < 0 then 3 * t else t / 3

private theorem mem_G3_iff {x : R2} : x ∈ G3 ↔ x.2 = gG3 x.1 := by
  rcases lt_or_ge x.1 0 with hx | hx <;> simp [G3, gG3, hx, hx.not_gt]

private theorem isClosed_G3 : IsClosed G3 := by
  have hc : Continuous gG3 := Continuous.if (fun a ha ↦ by
    have h0 : a = 0 := le_antisymm (closure_minimal Iio_subset_Iic_self isClosed_Iic ha.1)
      (not_lt.1 fun h ↦ ha.2 (isOpen_Iio.subset_interior_iff.2 Subset.rfl h))
    simp [h0]) (by fun_prop) (by fun_prop)
  have heq : G3 = {x : R2 | x.2 = gG3 x.1} := Set.ext fun _ ↦ mem_G3_iff
  rw [heq]
  exact isClosed_eq continuous_snd (hc.comp continuous_fst)

private theorem isMaximalMonotoneSet_G3 : IsMaximalMonotoneSet G3 := by
  rw [isMaximalMonotoneSet_iff_pointwise]
  refine ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ mem_G3_iff.2 ?_⟩
  · rw [cost_apply, mem_G3_iff.1 hr, mem_G3_iff.1 hs]
    have hmono : ∀ a b : ℝ, a ≤ b → gG3 a ≤ gG3 b := fun a b h ↦ by
      dsimp only [gG3]; split_ifs <;> linarith
    rcases le_total r.1 s.1 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hmono _ _ h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hmono _ _ h))
  · by_contra hne
    set δ : ℝ := (z.2 - gG3 z.1) / 6
    have hδ : δ ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) (by norm_num)
    have hcost := hz (z.1 + δ, gG3 (z.1 + δ)) (mem_G3_iff.2 rfl)
    have hlip : |gG3 (z.1 + δ) - gG3 z.1| ≤ 3 * |δ| := by
      dsimp only [gG3]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [abs_nonneg δ, le_abs_self δ, neg_le_abs δ]
    have hmul : |δ * (gG3 (z.1 + δ) - gG3 z.1)| ≤ 3 * δ ^ 2 := by
      rw [abs_mul, show (3 : ℝ) * δ ^ 2 = |δ| * (3 * |δ|) by rw [← sq_abs δ]; ring]
      exact mul_le_mul_of_nonneg_left hlip (abs_nonneg δ)
    rw [cost_apply, show (z.1 - (z.1 + δ)) * (z.2 - gG3 (z.1 + δ)) =
      -(6 * δ ^ 2 - δ * (gG3 (z.1 + δ) - gG3 z.1)) from by dsimp only [δ]; ring] at hcost
    nlinarith [(abs_le.1 hmul).2, sq_pos_of_ne_zero hδ]

private def fEx3 (x : R2) : R2 :=
  if x.1 < 0 then (-x.1, 9 * x.1) else (3 * x.1, -x.1 / 3)

private def gEx3 (x : R2) : R2 :=
  if x.1 < 0 then (3 * x.1, -3 * x.1) else (-x.1, x.1)

private def invFEx3 (y : R2) : R2 :=
  if y.2 = -9 * y.1 then (-y.1, -3 * y.1) else (y.1 / 3, y.1 / 9)

private def F1Ex3 : Set R2 :=
  {y : R2 | y.1 < 0 ∧ y.2 = -y.1}

private def F2Ex3 : Set R2 :=
  {y : R2 | 0 < y.1 ∧ (y.2 = -9 * y.1 ∨ y.2 = -y.1 / 9)}

private theorem continuous_if_lt_zero {f g : ℝ → R2} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) : Continuous (fun t : ℝ ↦ if t < 0 then f t else g t) :=
  Continuous.if (fun a ha ↦ by
    have ha0 : a = 0 := le_antisymm (closure_minimal Iio_subset_Iic_self isClosed_Iic ha.1)
      (not_lt.1 fun h ↦ ha.2 (isOpen_Iio.subset_interior_iff.2 Subset.rfl h))
    simp [ha0, h0]) hf hg

private theorem continuous_fEx3 : Continuous fEx3 :=
  (continuous_if_lt_zero (f := fun t ↦ (-t, 9 * t)) (g := fun t ↦ (3 * t, -t / 3))
    (by fun_prop) (by fun_prop) (by simp)).comp continuous_fst

private theorem continuous_gEx3 : Continuous gEx3 :=
  (continuous_if_lt_zero (f := fun t ↦ (3 * t, -3 * t)) (g := fun t ↦ (-t, t))
    (by fun_prop) (by fun_prop) (by simp)).comp continuous_fst

private theorem measurable_invFEx3 : Measurable invFEx3 :=
  Measurable.ite (isClosed_eq continuous_snd (continuous_const.mul continuous_fst)).measurableSet
    (by fun_prop) (by fun_prop)

private theorem invFEx3_fEx3 {x : R2} (hx : x ∈ G3) (hx0 : x ≠ 0) :
    fEx3 x ∈ F2Ex3 ∧ invFEx3 (fEx3 x) = x := by
  have hne1 : x.1 ≠ 0 := fun h0 ↦ hx0 (Prod.ext h0 (by rw [mem_G3_iff.1 hx, h0]; simp [gG3]))
  have hx2 := mem_G3_iff.1 hx
  dsimp only [fEx3, invFEx3, F2Ex3, gG3] at hx2 ⊢
  by_cases h1 : x.1 < 0 <;> simp only [h1, ↓reduceIte, mem_ofPred_eq] at hx2 ⊢
  · refine ⟨⟨by linarith, Or.inl (by ring)⟩, ?_⟩
    simp only [show 9 * x.1 = -9 * (-x.1) from by ring, ↓reduceIte]
    exact Prod.ext (by ring) (by rw [hx2]; ring)
  · have h1p : 0 < x.1 := lt_of_le_of_ne (not_lt.1 h1) hne1.symm
    refine ⟨⟨by linarith, Or.inr (by ring)⟩, ?_⟩
    simp only [show -x.1 / 3 ≠ -9 * (3 * x.1) from by linarith, ↓reduceIte]
    exact Prod.ext (by ring) (by rw [hx2]; ring)

private theorem example_3_phiG_fEx3 {x₀ : R2} (hx₀ : x₀ ∈ G3) :
    phiG G3 (fEx3 x₀) = (cost x₀ (fEx3 x₀) : EReal) := by
  refine le_antisymm (phiG_le_cost hx₀) (le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 ?_)
  rw [mem_G3_iff] at hx₀ hx
  rw [cost_apply, cost_apply, hx₀, hx]
  dsimp only [fEx3, gG3]
  by_cases h0 : x₀.1 < 0 <;> by_cases h1 : x.1 < 0 <;> simp only [h0, h1, ↓reduceIte]
  · nlinarith [sq_nonneg (x.1 - x₀.1)]
  · nlinarith [mul_nonneg (not_lt.1 h1) (neg_nonneg.2 h0.le), sq_nonneg x.1, sq_nonneg x₀.1]
  · nlinarith [mul_nonneg (neg_nonneg.2 h1.le) (not_lt.1 h0), sq_nonneg x.1, sq_nonneg x₀.1]
  · nlinarith [sq_nonneg (x.1 - x₀.1)]

private theorem example_3_phiG_gEx3 {x₀ : R2} (hx₀ : x₀ ∈ G3) :
    phiG G3 (gEx3 x₀) = (cost x₀ (gEx3 x₀) : EReal) := by
  refine le_antisymm (phiG_le_cost hx₀) (le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 ?_)
  rw [mem_G3_iff] at hx₀ hx
  rw [cost_apply, cost_apply, hx₀, hx]
  dsimp only [gEx3, gG3]
  by_cases h0 : x₀.1 < 0 <;> by_cases h1 : x.1 < 0 <;> simp only [h0, h1, ↓reduceIte]
  · nlinarith [sq_nonneg (x.1 - x₀.1)]
  · nlinarith [sq_nonneg (x.1 + 3 * x₀.1)]
  · nlinarith [sq_nonneg (3 * x.1 + x₀.1)]
  · nlinarith [sq_nonneg (x.1 - x₀.1)]

private theorem example_3_char_F {x y : R2} (hx : x ∈ G3) (hy : y ∈ F1Ex3 ∪ F2Ex3)
    (hphi : phiG G3 y = (cost x y : EReal)) : x ≠ 0 ∧ (y = fEx3 x ∨ y = gEx3 x) := by
  rw [mem_G3_iff] at hx
  have hle_pt (r : R2) (hr : r ∈ G3) : cost x y ≤ cost r y := by
    rw [← EReal.coe_le_coe_iff, ← hphi]; exact phiG_le_cost hr
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2 | hy2⟩
  · have hle := hle_pt (y.1 / 3, y.1)
      (mem_G3_iff.2 (by simp [gG3, show y.1 / 3 < 0 by linarith]; ring))
    rw [cost_apply, cost_apply, hx, hy2] at hle
    have hne : x ≠ 0 := fun h0 ↦ by
      rw [h0] at hle; simp only [Prod.fst_zero, gG3, lt_self_iff_false, ↓reduceIte] at hle
      nlinarith [sq_pos_of_ne_zero hy1.ne]
    refine ⟨hne, Or.inr ?_⟩; dsimp only [gEx3, gG3] at hle ⊢
    by_cases hx1 : x.1 < 0 <;> simp only [hx1, ↓reduceIte] at hle ⊢
    · exact Prod.ext (by nlinarith [sq_nonneg (x.1 - y.1 / 3)])
        (by rw [hy2, show x.1 = y.1 / 3 by nlinarith [sq_nonneg (x.1 - y.1 / 3)]]; ring)
    · exact Prod.ext (by nlinarith [sq_nonneg (x.1 + y.1)])
        (by rw [hy2, show x.1 = -y.1 by nlinarith [sq_nonneg (x.1 + y.1)]])
  · have hle := hle_pt (-y.1, -3 * y.1) (mem_G3_iff.2 (by simp [gG3, show -y.1 < 0 by linarith]))
    rw [cost_apply, cost_apply, hx, hy2] at hle; dsimp only [fEx3, gG3] at hle ⊢
    by_cases hx1 : x.1 < 0 <;> simp only [hx1, ↓reduceIte] at hle ⊢
    · have hx1eq : x.1 = -y.1 := by nlinarith [sq_nonneg (x.1 + y.1)]
      exact ⟨fun h0 ↦ by rw [h0, Prod.fst_zero] at hx1eq; linarith,
        Or.inl (Prod.ext (by linarith) (by rw [hy2, hx1eq]; ring))⟩
    · linarith [show 0 < x.1 ^ 2 / 3 + (26 / 3) * y.1 * x.1 + 3 * y.1 ^ 2 from by
        nlinarith [mul_nonneg (not_lt.1 hx1) hy1.le, sq_nonneg x.1, sq_pos_of_ne_zero hy1.ne']]
  · have hle := hle_pt (y.1 / 3, y.1 / 9)
      (mem_G3_iff.2 (by simp [gG3, show ¬ y.1 / 3 < 0 by linarith]; ring))
    rw [cost_apply, cost_apply, hx, hy2] at hle; dsimp only [fEx3, gG3] at hle ⊢
    by_cases hx1 : x.1 < 0 <;> simp only [hx1, ↓reduceIte] at hle ⊢
    · linarith [show 0 < 3 * x.1 ^ 2 - (26 / 9) * y.1 * x.1 + y.1 ^ 2 / 27 from by
        nlinarith [mul_nonneg (neg_nonneg.2 hx1.le) hy1.le, sq_nonneg x.1,
          sq_pos_of_ne_zero hy1.ne']]
    · have hx1eq : x.1 = y.1 / 3 := by nlinarith [sq_nonneg (x.1 - y.1 / 3)]
      exact ⟨fun h0 ↦ by rw [h0, Prod.fst_zero] at hx1eq; linarith,
        Or.inl (Prod.ext (by linarith) (by rw [hy2, hx1eq]; ring))⟩

private theorem isMartingaleMeasure_map_prodMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → R2} (hXm : Measurable X) (hYm : Measurable Y)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hce : P[Y | comapM X] =ᵐ[P] X) :
    IsMartingaleMeasure (P.map (fun ω ↦ (X ω, Y ω))) := by
  let φ : Ω → R4 := fun ω ↦ (X ω, Y ω); have hφm : Measurable φ := hXm.prodMk hYm
  let γ : Measure R4 := P.map φ
  have _ : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2 inferInstance
  have hγ_id : MemLp (id : R4 → R4) 2 γ :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hφm.aemeasurable).2
      (memLp_two_prod hX hY)
  have hm₁ : comapM (Prod.fst : R4 → R2) ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hm₁_fst : StronglyMeasurable[comapM (Prod.fst : R4 → R2)] (Prod.fst : R4 → R2) :=
    (@measurable_iff_comap_le _ _ (comapM Prod.fst) Prod.instMeasurableSpace Prod.fst).2
      le_rfl |>.stronglyMeasurable
  have hγ_snd_int : Integrable (Prod.snd : R4 → R2) γ :=
    ((ContinuousLinearMap.snd ℝ R2 R2).comp_memLp' hγ_id).integrable one_le_two
  have hγ_fst_int : Integrable (Prod.fst : R4 → R2) γ :=
    ((ContinuousLinearMap.fst ℝ R2 R2).comp_memLp' hγ_id).integrable one_le_two
  refine (isMartingaleMeasure_def γ).2 ⟨inferInstance, hasFiniteMoment_of_memLp_id hγ_id,
    (ae_eq_condExp_of_forall_setIntegral_eq hm₁ hγ_snd_int (fun _ _ _ ↦ hγ_fst_int.integrableOn)
      (fun s hs _ ↦ ?_) hm₁_fst.aestronglyMeasurable).symm⟩
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have htX : MeasurableSet[comapM X] (X ⁻¹' t) := ⟨t, ht, rfl⟩
  have hmap_ind (p : R4 → R2) (hp : Measurable p) (q : Ω → R2) (hq : ∀ ω, p (φ ω) = q ω) :
      ∫ z in Prod.fst ⁻¹' t, p z ∂γ = ∫ ω in X ⁻¹' t, q ω ∂P := by
    rw [← integral_indicator (hm₁ _ hs), integral_map hφm.aemeasurable
      (hp.indicator (hm₁ _ hs)).aestronglyMeasurable,
      show (fun ω ↦ (Prod.fst ⁻¹' t).indicator p (φ ω)) = (X ⁻¹' t).indicator q from
        funext fun ω ↦ by by_cases h : X ω ∈ t <;> simp [Set.indicator_of_mem,
          Set.indicator_of_notMem, h, φ, hq ω],
      integral_indicator (hXm.comap_le _ htX)]
  rw [hmap_ind Prod.fst measurable_fst X (fun _ ↦ rfl),
    hmap_ind Prod.snd measurable_snd Y (fun _ ↦ rfl),
    ← setIntegral_condExp hXm.comap_le (hY.integrable one_le_two) htX]
  exact setIntegral_congr_ae (hXm.comap_le _ htX) (hce.symm.mono fun _ h _ ↦ h)

private theorem example_3_plan_eval {ν : Measure R2} [IsProbabilityMeasure ν]
    (hν_mom : TauCeti.HasFiniteMoment 2 ν) (hν_supp : ν (F1Ex3 ∪ F2Ex3)ᶜ = 0) {ζ : Measure R4}
    (hζ_opt : IsOptimalPlan ν ζ) (hG_dual : IsDualMaximizer ν G3)
    {E : Set R4} (hEm : MeasurableSet E) :
    ζ E = ν (F2Ex3 ∩ invFEx3 ⁻¹' ((fun x ↦ (x, fEx3 x)) ⁻¹' E)) +
      ν (F2Ex3 ∩ invFEx3 ⁻¹' ((fun x ↦ (x, gEx3 x)) ⁻¹' E)) := by
  have hζ_mem : ζ ∈ Gamma ν := ((isOptimalPlan_def _ _).1 hζ_opt).1
  have hζm := (mem_Gamma_iff.1 hζ_mem).1; have _ := hζm.isProbabilityMeasure
  have hζ_snd : ζ.snd = ν := (mem_Gamma_iff.1 hζ_mem).2
  have hchar := (theorem_2_char hν_mom hζ_mem isMaximalMonotoneSet_G3).1 ⟨hζ_opt, hG_dual⟩
  have hm_sub := theorem_2_marginal_subset hζ_opt hG_dual
  have hF1m : MeasurableSet F1Ex3 := (isOpen_lt continuous_fst continuous_const).measurableSet.inter
    (isClosed_eq continuous_snd continuous_fst.neg).measurableSet
  have hF2m : MeasurableSet F2Ex3 := (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    ((isClosed_eq continuous_snd (continuous_const.mul continuous_fst)).measurableSet.union
      (isClosed_eq continuous_snd (continuous_fst.neg.div_const 9)).measurableSet)
  let Sf : Set R4 := Prod.fst ⁻¹' {x : R2 | x ∈ G3 ∧ x ≠ 0} ∩ {z : R4 | z.2 = fEx3 z.1}
  let Sg : Set R4 := Prod.fst ⁻¹' {x : R2 | x ∈ G3 ∧ x ≠ 0} ∩ {z : R4 | z.2 = gEx3 z.1}
  let T : Set R4 := Sf ∪ Sg
  have hG0m : MeasurableSet {x : R2 | x ∈ G3 ∧ x ≠ 0} :=
    isClosed_G3.measurableSet.inter (measurableSet_singleton 0).compl
  have hSfm : MeasurableSet Sf := (hG0m.preimage measurable_fst).inter
    (isClosed_eq continuous_snd (continuous_fEx3.comp continuous_fst)).measurableSet
  have hSgm : MeasurableSet Sg := (hG0m.preimage measurable_fst).inter
    (isClosed_eq continuous_snd (continuous_gEx3.comp continuous_fst)).measurableSet
  have hDisj : Disjoint Sf Sg := Set.disjoint_left.2 fun z hzf hzg ↦ by
    have h1 := congrArg Prod.fst (hzf.2.symm.trans hzg.2)
    have hne1 : z.1.1 ≠ 0 := fun h0 ↦ hzf.1.2
      (Prod.ext h0 (by rw [mem_G3_iff.1 hzf.1.1, h0]; simp [gG3]))
    dsimp only [fEx3, gEx3] at h1; split_ifs at h1 <;> exact absurd (by linarith : z.1.1 = 0) hne1
  have hT_ae : ∀ᵐ z ∂ζ, z ∈ T := by
    have hF_ae : ∀ᵐ z ∂ζ, z.2 ∈ F1Ex3 ∪ F2Ex3 := ae_iff.2 (by
      change ζ (Prod.snd ⁻¹' (F1Ex3 ∪ F2Ex3)ᶜ) = 0
      rw [← Measure.map_apply measurable_snd (hF1m.union hF2m).compl, ← Measure.snd, hζ_snd]
      exact hν_supp)
    filter_upwards [ae_iff.2 Measure.measure_compl_support, hF_ae] with z hz hzF
    have hz1G := hm_sub (fst_mem_support_of_mem_support hz)
    obtain ⟨hne, hfg⟩ := example_3_char_F hz1G hzF (hchar z hz).symm
    rcases hfg with h | h <;> [exact Or.inl (Set.mem_inter ⟨hz1G, hne⟩ h);
      exact Or.inr (Set.mem_inter ⟨hz1G, hne⟩ h)]
  have hT_null : ζ Tᶜ = 0 := ae_iff.1 hT_ae
  have heq_fg (B : Set R2) (hBm : MeasurableSet B) :
      ζ (Sf ∩ Prod.fst ⁻¹' B) = ζ (Sg ∩ Prod.fst ⁻¹' B) := by
    let Bn : ℕ → Set R2 := fun n ↦ B ∩ {x : R2 | 1 / ((n : ℝ) + 1) ≤ |x.1|}
    have hBnm (n : ℕ) : MeasurableSet (Bn n) :=
      hBm.inter (isClosed_le continuous_const (continuous_abs.comp continuous_fst)).measurableSet
    have hstep (n : ℕ) : ζ (Sf ∩ Prod.fst ⁻¹' Bn n) = ζ (Sg ∩ Prod.fst ⁻¹' Bn n) := by
      let wn : R2 → ℝ := (Bn n).indicator (fun x ↦ 1 / (2 * |x.1|))
      have hwn_m : Measurable wn := (measurable_const.div
        (measurable_const.mul (continuous_abs.comp continuous_fst).measurable)).indicator (hBnm n)
      have hwn_bd : ∀ x, |wn x| ≤ ((n : ℝ) + 1) / 2 := fun x ↦ by
        dsimp only [wn]; by_cases hx : x ∈ Bn n
        · rw [Set.indicator_of_mem hx, abs_of_nonneg (by positivity)]
          have hpos : 0 < |x.1| := lt_of_lt_of_le (by positivity) hx.2
          calc 1 / (2 * |x.1|) ≤ 1 / (2 * (1 / ((n : ℝ) + 1))) := by gcongr; exact hx.2
            _ = ((n : ℝ) + 1) / 2 := by field_simp
        · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
      have hsub_int := hζm.integrable_snd.sub hζm.integrable_fst
      have hsmul_int : Integrable (fun z : R4 ↦ wn z.1 • (z.2 - z.1)) ζ :=
        (hsub_int.norm.const_mul (((n : ℝ) + 1) / 2)).mono'
          ((hwn_m.comp measurable_fst).aestronglyMeasurable.smul hsub_int.aestronglyMeasurable)
          (ae_of_all ζ fun z ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hwn_bd z.1) (norm_nonneg _))
      have hfst0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hsmul_int
      rw [hζm.integral_comp_fst_smul_sub_eq_zero hwn_m ⟨((n : ℝ) + 1) / 2, hwn_bd⟩, map_zero]
        at hfst0
      have hSfn : MeasurableSet (Sf ∩ Prod.fst ⁻¹' Bn n) :=
        hSfm.inter ((hBnm n).preimage measurable_fst)
      have hSgn : MeasurableSet (Sg ∩ Prod.fst ⁻¹' Bn n) :=
        hSgm.inter ((hBnm n).preimage measurable_fst)
      have hae_ind : (fun z : R4 ↦ wn z.1 * (z.2.1 - z.1.1)) =ᵐ[ζ] fun z ↦
          (Sf ∩ Prod.fst ⁻¹' Bn n).indicator (fun _ ↦ (1 : ℝ)) z -
            (Sg ∩ Prod.fst ⁻¹' Bn n).indicator (fun _ ↦ (1 : ℝ)) z := by
        filter_upwards [hT_ae] with z hzT
        by_cases hzB : z.1 ∈ Bn n
        · have hpos : |z.1.1| ≠ 0 := (lt_of_lt_of_le (by positivity) hzB.2).ne'
          rcases hzT with hzf | hzg
          · have hdiff : z.2.1 - z.1.1 = 2 * |z.1.1| := by
              rw [hzf.2]; dsimp only [fEx3]; by_cases h1 : z.1.1 < 0 <;>
                [simp [h1, abs_of_neg h1]; simp [h1, abs_of_nonneg (not_lt.1 h1)]] <;> ring
            rw [Set.indicator_of_mem (Set.mem_inter hzf hzB),
              Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.1 hDisj hzf
                (Set.inter_subset_left h)), sub_zero]
            dsimp only [wn]; rw [Set.indicator_of_mem hzB, hdiff]; field_simp [hpos]
          · have hdiff : z.2.1 - z.1.1 = -2 * |z.1.1| := by
              rw [hzg.2]; dsimp only [gEx3]; by_cases h1 : z.1.1 < 0 <;>
                [simp [h1, abs_of_neg h1]; simp [h1, abs_of_nonneg (not_lt.1 h1)]] <;> ring
            rw [Set.indicator_of_notMem (fun h ↦ Set.disjoint_right.1 hDisj hzg
                (Set.inter_subset_left h)),
              Set.indicator_of_mem (Set.mem_inter hzg hzB), zero_sub]
            dsimp only [wn]; rw [Set.indicator_of_mem hzB, hdiff]; field_simp [hpos]
        · simp [wn, hzB]
      have hint_ind : ∫ z, ((Sf ∩ Prod.fst ⁻¹' Bn n).indicator (fun _ ↦ (1 : ℝ)) z -
          (Sg ∩ Prod.fst ⁻¹' Bn n).indicator (fun _ ↦ (1 : ℝ)) z) ∂ζ = 0 := by
        rw [← integral_congr_ae hae_ind]
        simpa only [ContinuousLinearMap.coe_fst' (R := ℝ), Prod.smul_fst, smul_eq_mul,
          Prod.fst_sub] using hfst0
      rw [integral_sub ((integrableOn_const (hs := measure_ne_top ζ _)).integrable_indicator hSfn)
          ((integrableOn_const (hs := measure_ne_top ζ _)).integrable_indicator hSgn),
        integral_indicator hSfn, integral_indicator hSgn] at hint_ind
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_apply_univ] at hint_ind
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ζ _) (measure_ne_top ζ _)).1
        (sub_eq_zero.1 hint_ind)
    have huni (S : Set R4) (hS : ∀ z ∈ S, z.1 ∈ G3 ∧ z.1 ≠ 0) :
        S ∩ Prod.fst ⁻¹' B = ⋃ n, S ∩ Prod.fst ⁻¹' Bn n := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_iUnion, Bn, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hzS, hzB⟩ ↦ ?_, fun ⟨n, hzS, hzB, _⟩ ↦ ⟨hzS, hzB⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 fun h0 ↦ (hS z hzS).2
        (Prod.ext h0 (by rw [mem_G3_iff.1 (hS z hzS).1, h0]; simp [gG3])))
      exact ⟨n, hzS, hzB, hn.le⟩
    have hmono (S : Set R4) : Monotone (fun n ↦ S ∩ Prod.fst ⁻¹' Bn n) := fun m n hmn _ hz ↦
      ⟨hz.1, hz.2.1, (by gcongr : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1)).trans hz.2.2⟩
    rw [huni Sf (fun _ h ↦ h.1), huni Sg (fun _ h ↦ h.1), (hmono Sf).measure_iUnion,
      (hmono Sg).measure_iUnion]
    exact iSup_congr hstep
  have hSf_eq (B : Set R2) (hBm : MeasurableSet B) :
      ζ (Sf ∩ Prod.fst ⁻¹' B) = ν (F2Ex3 ∩ invFEx3 ⁻¹' B) := by
    have hset : Sf ∩ Prod.fst ⁻¹' B = T ∩ Prod.snd ⁻¹' (F2Ex3 ∩ invFEx3 ⁻¹' B) := by
      ext z; refine ⟨fun ⟨hzf, hzB⟩ ↦ Set.mem_inter (Or.inl hzf) ?_, fun ⟨hzT, hz2, hzinv⟩ ↦ ?_⟩
      · obtain ⟨hF, hinv⟩ := invFEx3_fEx3 hzf.1.1 hzf.1.2
        have h2 : z.2 = fEx3 z.1 := hzf.2
        exact Set.mem_inter (h2.symm ▸ hF) (by simp only [mem_preimage, h2, hinv]; exact hzB)
      · have hzf : z ∈ Sf := hzT.elim id fun h ↦ by
          have hne1 : z.1.1 ≠ 0 := fun h0 ↦ h.1.2
            (Prod.ext h0 (by rw [mem_G3_iff.1 h.1.1, h0]; simp [gG3]))
          have hy1 : z.2.1 < 0 := by
            rw [(h.2 : z.2 = gEx3 z.1)]; dsimp only [gEx3]; split_ifs with h1
            · linarith
            · exact neg_lt_zero.2 (lt_of_le_of_ne (not_lt.1 h1) hne1.symm)
          exact absurd hz2.1 (not_lt.2 hy1.le)
        obtain ⟨_, hinv⟩ := invFEx3_fEx3 hzf.1.1 hzf.1.2
        have h2 : z.2 = fEx3 z.1 := hzf.2
        exact Set.mem_inter hzf (by simp only [mem_preimage, h2, hinv] at hzinv; exact hzinv)
    have hdiff : T ∩ Prod.snd ⁻¹' (F2Ex3 ∩ invFEx3 ⁻¹' B) =
        Prod.snd ⁻¹' (F2Ex3 ∩ invFEx3 ⁻¹' B) \ Tᶜ := by ext z; simp [Set.mem_inter_iff, and_comm]
    rw [hset, hdiff, measure_sdiff_null hT_null,
      ← Measure.map_apply measurable_snd (hF2m.inter (hBm.preimage measurable_invFEx3)),
      ← Measure.snd, hζ_snd]
  have hE_eq : E ∩ T = (Sf ∩ Prod.fst ⁻¹' ((fun x ↦ (x, fEx3 x)) ⁻¹' E)) ∪
      (Sg ∩ Prod.fst ⁻¹' ((fun x ↦ (x, gEx3 x)) ⁻¹' E)) := by
    ext z; simp only [mem_inter_iff, mem_union, T, mem_preimage]
    constructor
    · rintro ⟨hzE, hzf | hzg⟩
      · exact Or.inl ⟨hzf, by rw [← (hzf.2 : z.2 = fEx3 z.1)]; exact hzE⟩
      · exact Or.inr ⟨hzg, by rw [← (hzg.2 : z.2 = gEx3 z.1)]; exact hzE⟩
    · rintro (⟨hzf, hzB⟩ | ⟨hzg, hzB⟩)
      · exact ⟨by rw [← (hzf.2 : z.2 = fEx3 z.1)] at hzB; exact hzB, Or.inl hzf⟩
      · exact ⟨by rw [← (hzg.2 : z.2 = gEx3 z.1)] at hzB; exact hzB, Or.inr hzg⟩
  have hBf_m : MeasurableSet ((fun x ↦ (x, fEx3 x)) ⁻¹' E) :=
    hEm.preimage (measurable_id.prodMk continuous_fEx3.measurable)
  have hBg_m : MeasurableSet ((fun x ↦ (x, gEx3 x)) ⁻¹' E) :=
    hEm.preimage (measurable_id.prodMk continuous_gEx3.measurable)
  have hEdiff : E ∩ T = E \ Tᶜ := by ext z; simp [Set.mem_inter_iff]
  calc ζ E = ζ (E ∩ T) := by rw [hEdiff, measure_sdiff_null hT_null]
    _ = ζ (Sf ∩ Prod.fst ⁻¹' ((fun x ↦ (x, fEx3 x)) ⁻¹' E)) +
          ζ (Sg ∩ Prod.fst ⁻¹' ((fun x ↦ (x, gEx3 x)) ⁻¹' E)) := by
        rw [hE_eq, measure_union (hDisj.mono inter_subset_left inter_subset_left)
          (hSgm.inter (hBg_m.preimage measurable_fst))]
    _ = ν (F2Ex3 ∩ invFEx3 ⁻¹' ((fun x ↦ (x, fEx3 x)) ⁻¹' E)) +
          ν (F2Ex3 ∩ invFEx3 ⁻¹' ((fun x ↦ (x, gEx3 x)) ⁻¹' E)) := by
        rw [← heq_fg _ hBg_m, hSf_eq _ hBf_m, hSf_eq _ hBg_m]

/-- **Example 3 (`\label{ex:3}`, Optimal map may not exist)**: for independent symmetric
square-integrable `U, V` with atomless `P.map U` and `V ∈ {-1, 1}` a.s., the induced marginal
`P.map Y` is atomless so `theorem_3_sInf` gives equality of plan minimum and map infimum;
yet the unique optimal plan `P.map (X, Y)` is not induced by a `Y`-measurable map, so no optimal
map exists in `Xcal P Y`. -/
theorem example_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hUV : IndepFun U V P) (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hsymU : P.map U = P.map (fun ω ↦ -U ω)) (hsymV : P.map V = P.map (fun ω ↦ -V ω))
    [NullSingletonClass (P.map U)] (hV_vals : ∀ᵐ ω ∂P, V ω = 1 ∨ V ω = -1) :
    let Y : Ω → ℝ × ℝ := fun ω ↦
      if U ω < 0 then ((U ω / 3) * (1 - 2 * V ω), U ω * (1 + 2 * V ω))
      else (U ω * (1 + 2 * V ω), (U ω / 3) * (1 - 2 * V ω))
    let X : Ω → ℝ × ℝ := fun ω ↦
      if U ω < 0 then (U ω / 3, U ω) else (U ω, U ω / 3)
    let G : Set (ℝ × ℝ) :=
      {x : ℝ × ℝ | (x.1 < 0 ∧ x.2 = 3 * x.1) ∨ (0 ≤ x.1 ∧ x.2 = x.1 / 3)}
    let γ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := P.map (fun ω ↦ (X ω, Y ω))
    IsMaximalMonotoneSet G ∧
      NullSingletonClass (P.map (fun ω ↦ (Y ω).1)) ∧
      NullSingletonClass (P.map (fun ω ↦ (Y ω).2)) ∧
      NullSingletonClass (P.map Y) ∧
      IsDualMaximizer (P.map Y) G ∧
      (IsOptimalPlan (P.map Y) γ ∧ ∀ γ', IsOptimalPlan (P.map Y) γ' → γ' = γ) ∧
      (¬ ∃ f : ℝ × ℝ → ℝ × ℝ, Measurable f ∧ X =ᵐ[P] f ∘ Y) ∧
      sInf ((fun X' ↦ ∫ ω, cost (X' ω) (Y ω) ∂P) '' Xcal P Y) = ∫ z, cost z.1 z.2 ∂γ ∧
      (¬ ∃ X' ∈ Xcal P Y, IsOptimalMap P Y X') := by
  dsimp only
  set Y : Ω → R2 := fun ω ↦
    if U ω < 0 then ((U ω / 3) * (1 - 2 * V ω), U ω * (1 + 2 * V ω))
    else (U ω * (1 + 2 * V ω), (U ω / 3) * (1 - 2 * V ω))
  set X : Ω → R2 := fun ω ↦ if U ω < 0 then (U ω / 3, U ω) else (U ω, U ω / 3)
  set γ : Measure R4 := P.map (fun ω ↦ (X ω, Y ω))
  have hXm : Measurable X := Measurable.ite (measurableSet_lt hUm measurable_const)
    ((hUm.div_const 3).prodMk hUm) (hUm.prodMk (hUm.div_const 3))
  have hYm : Measurable Y := Measurable.ite (measurableSet_lt hUm measurable_const)
    (((hUm.div_const 3).mul (measurable_const.sub (measurable_const.mul hVm))).prodMk
      (hUm.mul (measurable_const.add (measurable_const.mul hVm))))
    ((hUm.mul (measurable_const.add (measurable_const.mul hVm))).prodMk
      ((hUm.div_const 3).mul (measurable_const.sub (measurable_const.mul hVm))))
  have hX_lp : MemLp X 2 P := hU.norm.mono' hXm.aestronglyMeasurable (ae_of_all P fun ω ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h3 : |U ω / 3| ≤ |U ω| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [abs_nonneg (U ω)]
    dsimp only [X]; split_ifs <;> exact max_le (by linarith [abs_nonneg (U ω)])
      (by linarith [abs_nonneg (U ω)]))
  have hY_lp : MemLp Y 2 P := (hU.norm.const_mul 3).mono' hYm.aestronglyMeasurable
    (hV_vals.mono fun ω hVω ↦ by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [Y]; rcases hVω with h1 | h1 <;> rw [h1]
      · rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, show (1 : ℝ) + 2 * 1 = 3 by norm_num]
        split_ifs <;> simp only [mul_neg, mul_one, abs_neg, abs_mul, abs_div,
          show |(3 : ℝ)| = 3 by norm_num] <;>
          exact max_le (by linarith [abs_nonneg (U ω)]) (by linarith [abs_nonneg (U ω)])
      · rw [show (1 : ℝ) - 2 * (-1) = 3 by norm_num, show (1 : ℝ) + 2 * (-1) = -1 by norm_num]
        split_ifs <;> simp only [mul_neg, mul_one, abs_neg,
          div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] <;>
          exact max_le (by linarith [abs_nonneg (U ω)]) (by linarith [abs_nonneg (U ω)]))
  have mkNull (g : Ω → ℝ) (hgm : Measurable g)
      (hg : ∀ ω, V ω = 1 ∨ V ω = -1 → ∀ a : ℝ, g ω = a →
        U ω = -3 * a ∨ U ω = a ∨ U ω = a / 3 ∨ U ω = -a) :
      NullSingletonClass (P.map g) := ⟨fun a ↦ by
    rw [Measure.map_apply hgm (measurableSet_singleton a)]
    have hsub : g ⁻¹' {a} ⊆
        {ω | ¬(V ω = 1 ∨ V ω = -1)} ∪ U ⁻¹' {-3 * a, a, a / 3, -a} := fun ω hω ↦
      (em (V ω = 1 ∨ V ω = -1)).elim (fun hv ↦ Or.inr (by
        simpa only [mem_preimage, mem_insert_iff, mem_singleton_iff] using hg ω hv a hω)) Or.inl
    refine measure_mono_null hsub (measure_union_null (ae_iff.1 hV_vals) ?_)
    have hfin : ({-3 * a, a, a / 3, -a} : Set ℝ).Finite :=
      ({-3 * a, a, a / 3, -a} : Set ℝ).toFinite
    rw [← Measure.map_apply hUm hfin.measurableSet]
    exact hfin.countable.measure_zero (P.map U)⟩
  have hNullY1 : NullSingletonClass (P.map (fun ω ↦ (Y ω).1)) :=
    mkNull _ (measurable_fst.comp hYm) fun ω hV1 a hω ↦ by
      dsimp only [Y] at hω; rcases hV1 with h1 | h1 <;> rw [h1] at hω <;> split_ifs at hω <;>
        first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
          exact Or.inr (Or.inr (Or.inl (by linarith))) |
          exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hNullY2 : NullSingletonClass (P.map (fun ω ↦ (Y ω).2)) :=
    mkNull _ (measurable_snd.comp hYm) fun ω hV1 a hω ↦ by
      dsimp only [Y] at hω; rcases hV1 with h1 | h1 <;> rw [h1] at hω <;> split_ifs at hω <;>
        first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
          exact Or.inr (Or.inr (Or.inl (by linarith))) |
          exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hNullY : NullSingletonClass (P.map Y) := ⟨fun y ↦ by
    rw [Measure.map_apply hYm (measurableSet_singleton y)]
    refine measure_mono_null (show Y ⁻¹' {y} ⊆ (fun ω ↦ (Y ω).1) ⁻¹' {y.1} from
      fun _ h ↦ congrArg Prod.fst h) ?_
    have h1 : Measurable (fun ω ↦ (Y ω).1) := measurable_fst.comp hYm
    rw [← Measure.map_apply h1 (measurableSet_singleton y.1)]
    exact @measure_singleton _ _ (P.map (fun ω ↦ (Y ω).1)) hNullY1 y.1⟩
  let φX : ℝ → R2 := fun u ↦ if u < 0 then (u / 3, u) else (u, u / 3)
  let ψX : R2 → ℝ := fun x ↦ if x.1 < 0 then x.2 else x.1
  have hφXm : Measurable φX := Measurable.ite measurableSet_Iio
    ((measurable_id.div_const 3).prodMk measurable_id)
    (measurable_id.prodMk (measurable_id.div_const 3))
  have hψXm : Measurable ψX := Measurable.ite
    (isOpen_lt continuous_fst continuous_const).measurableSet measurable_snd measurable_fst
  have hψφ : ∀ u, ψX (φX u) = u := fun u ↦ by
    by_cases h : u < 0
    · simp [φX, ψX, h, show u / 3 < 0 by linarith]
    · simp [φX, ψX, h]
  have hcomap : comapM X = comapM U := le_antisymm
    (fun _ hs ↦ let ⟨t, ht, h⟩ := MeasurableSpace.measurableSet_comap.1 hs
      MeasurableSpace.measurableSet_comap.2 ⟨φX ⁻¹' t, ht.preimage hφXm, h⟩)
    (fun _ hs ↦ let ⟨t, ht, h⟩ := MeasurableSpace.measurableSet_comap.1 hs
      MeasurableSpace.measurableSet_comap.2 ⟨ψX ⁻¹' t, ht.preimage hψXm, by
        subst h; ext ω; simp [mem_preimage, show ψX (X ω) = U ω from hψφ (U ω)]⟩)
  have _ : Integrable V P := hV.integrable one_le_two
  have hmeanV : ∫ ω, V ω ∂P = 0 := by
    have hnegVm : Measurable (fun ω ↦ -V ω) := hVm.neg
    have h1 := (integral_map (μ := P) hVm.aemeasurable measurable_id.aestronglyMeasurable).symm
    have h2 :=
      (integral_map (μ := P) hnegVm.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hsymV, ← h2] at h1; dsimp only [id_eq] at h1; rw [integral_neg] at h1; linarith
  have hce_XY : P[Y | comapM X] =ᵐ[P] X := by
    have hX_sm : StronglyMeasurable[comapM X] X :=
      ((measurable_iff_comap_le (f := X)).2 le_rfl).stronglyMeasurable
    rw [hcomap] at hX_sm ⊢
    have hY_int := hY_lp.integrable one_le_two; have hX_int := hX_lp.integrable one_le_two
    refine (ae_eq_condExp_of_forall_setIntegral_eq hUm.comap_le hY_int
      (fun _ _ _ ↦ hX_int.integrableOn) (fun s hs _ ↦ ?_)
      hX_sm.aestronglyMeasurable).symm
    obtain ⟨B, hBm, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have hint0 (δ : ℝ → ℝ) (hδm : Measurable δ) : ∫ ω in U ⁻¹' B, V ω * δ (U ω) ∂P = 0 := by
      let g : ℝ → ℝ := B.indicator δ; have hgm : Measurable g := hδm.indicator hBm
      have hind : (U ⁻¹' B).indicator (fun ω ↦ V ω * δ (U ω)) = (id ∘ V) * (g ∘ U) := by
        ext ω; by_cases hu : U ω ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu, g]
      rw [← integral_indicator (hBm.preimage hUm), hind,
        (hUV.symm.comp measurable_id hgm).integral_mul_eq_mul_integral
          (measurable_id.comp hVm).aestronglyMeasurable (hgm.comp hUm).aestronglyMeasurable,
        show ∫ ω, (id ∘ V) ω ∂P = 0 from hmeanV, zero_mul]
    let δ₁ : ℝ → ℝ := fun u ↦ if u < 0 then -2 * u / 3 else 2 * u
    let δ₂ : ℝ → ℝ := fun u ↦ if u < 0 then 2 * u else -2 * u / 3
    have hδ₁m : Measurable δ₁ := Measurable.ite measurableSet_Iio
      ((measurable_const.mul measurable_id).div_const 3) (measurable_const.mul measurable_id)
    have hδ₂m : Measurable δ₂ := Measurable.ite measurableSet_Iio
      (measurable_const.mul measurable_id) ((measurable_const.mul measurable_id).div_const 3)
    have hdiff1 : ∀ ω, (Y ω - X ω).1 = V ω * δ₁ (U ω) := fun ω ↦ by
      dsimp only [Y, X, δ₁]; split_ifs <;> simp <;> ring
    have hdiff2 : ∀ ω, (Y ω - X ω).2 = V ω * δ₂ (U ω) := fun ω ↦ by
      dsimp only [Y, X, δ₂]; split_ifs <;> simp <;> ring
    have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm
      ((hY_int.sub hX_int).integrableOn (s := U ⁻¹' B))
    have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm
      ((hY_int.sub hX_int).integrableOn (s := U ⁻¹' B))
    rw [eq_comm, ← sub_eq_zero, ← integral_sub hY_int.integrableOn hX_int.integrableOn]
    refine Prod.ext ?_ ?_
    · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ x in U ⁻¹' B, (Y - X) x ∂P) = 0
      rw [← hf1]; simp_rw [ContinuousLinearMap.coe_fst' (R := ℝ), Pi.sub_apply, hdiff1]
      exact hint0 δ₁ hδ₁m
    · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ x in U ⁻¹' B, (Y - X) x ∂P) = 0
      rw [← hf2]; simp_rw [ContinuousLinearMap.coe_snd' (R := ℝ), Pi.sub_apply, hdiff2]
      exact hint0 δ₂ hδ₂m
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν_mom : TauCeti.HasFiniteMoment 2 (P.map Y) := hasFiniteMoment_map_of_memLp hYm hY_lp
  have hγ_mem : γ ∈ Gamma (P.map Y) := (mem_Gamma_iff).2
    ⟨isMartingaleMeasure_map_prodMk hXm hYm hX_lp hY_lp hce_XY, Measure.snd_map_prodMk hXm hYm⟩
  let S_supp : Set R4 := {z : R4 | z.1 ∈ G3 ∧ (z.2 = fEx3 z.1 ∨ z.2 = gEx3 z.1)}
  have hS_closed : IsClosed S_supp := (isClosed_G3.preimage continuous_fst).inter
    ((isClosed_eq continuous_snd (continuous_fEx3.comp continuous_fst)).union
      (isClosed_eq continuous_snd (continuous_gEx3.comp continuous_fst)))
  have hS_ae : ∀ᵐ z ∂γ, z ∈ S_supp := by
    rw [ae_iff, show {z : R4 | ¬z ∈ S_supp} = S_suppᶜ from rfl,
      Measure.map_apply (hXm.prodMk hYm) hS_closed.measurableSet.compl]
    refine measure_mono_null (show (fun ω ↦ (X ω, Y ω)) ⁻¹' S_suppᶜ ⊆
      {ω | ¬(V ω = 1 ∨ V ω = -1)} from fun ω hω hVω ↦ hω ⟨mem_G3_iff.2 (by
        by_cases hu : U ω < 0
        · simp [X, gG3, hu, show U ω / 3 < 0 by linarith]; ring
        · simp [X, gG3, hu]), ?_⟩) (ae_iff.1 hV_vals)
    rcases hVω with h1 | h1
    · refine Or.inl ?_; dsimp only [Y, fEx3, X]; rw [h1]
      by_cases hu : U ω < 0
      · ext <;> simp [hu, show U ω / 3 < 0 by linarith] <;> ring
      · ext <;> simp [hu] <;> ring
    · refine Or.inr ?_; dsimp only [Y, gEx3, X]; rw [h1]
      by_cases hu : U ω < 0
      · ext <;> simp [hu, show U ω / 3 < 0 by linarith] <;> ring
      · ext <;> simp [hu] <;> ring
  have hsupp_sub := support_subset_of_ae hS_closed hS_ae
  have hsupp_eq : ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G3 z.2 := fun z hz ↦ by
    obtain ⟨hz1, h | h⟩ := hsupp_sub hz <;> rw [h] <;>
      [exact (example_3_phiG_fEx3 hz1).symm; exact (example_3_phiG_gEx3 hz1).symm]
  obtain ⟨hγ_opt, hG_dual⟩ := (theorem_2_char hν_mom hγ_mem isMaximalMonotoneSet_G3).2 hsupp_eq
  have hU_ne0 : ∀ᵐ ω ∂P, U ω ≠ 0 := ae_iff.2 (by
    rw [show {ω | ¬U ω ≠ 0} = U ⁻¹' {0} from by ext; simp,
      ← Measure.map_apply hUm (measurableSet_singleton 0)]; exact measure_singleton 0)
  have hν_supp : (P.map Y) (F1Ex3 ∪ F2Ex3)ᶜ = 0 := by
    have hF1m : MeasurableSet F1Ex3 :=
      (isOpen_lt continuous_fst continuous_const).measurableSet.inter
        (isClosed_eq continuous_snd continuous_fst.neg).measurableSet
    have hF2m : MeasurableSet F2Ex3 :=
      (isOpen_lt continuous_const continuous_fst).measurableSet.inter
        ((isClosed_eq continuous_snd (continuous_const.mul continuous_fst)).measurableSet.union
          (isClosed_eq continuous_snd (continuous_fst.neg.div_const 9)).measurableSet)
    rw [Measure.map_apply hYm (hF1m.union hF2m).compl]
    refine ae_iff.1 ((hU_ne0.and hV_vals).mono fun ω ⟨hu0, hv⟩ ↦ ?_)
    simp only [mem_union, F1Ex3, F2Ex3, mem_ofPred_eq]; dsimp only [Y]
    rcases hv with h1 | h1 <;> rw [h1] <;> split_ifs with hu
    · exact Or.inr ⟨by linarith, Or.inl (by ring)⟩
    · exact Or.inr ⟨by linarith [lt_of_le_of_ne (not_lt.1 hu) hu0.symm], Or.inr (by ring)⟩
    · exact Or.inl ⟨by linarith, by ring⟩
    · exact Or.inl ⟨by linarith [lt_of_le_of_ne (not_lt.1 hu) hu0.symm], by ring⟩
  have hγ_uniq : ∀ γ', IsOptimalPlan (P.map Y) γ' → γ' = γ := fun γ' hγ'_opt ↦
    Measure.ext fun E hEm ↦ (example_3_plan_eval hν_mom hν_supp hγ'_opt hG_dual hEm).trans
      (example_3_plan_eval hν_mom hν_supp hγ_opt hG_dual hEm).symm
  have hU_pos : 0 < P (U ⁻¹' Ioi 0) := pos_iff_ne_zero.2 fun h0 ↦ by
    have hlt0 : P (U ⁻¹' Iio 0) = 0 := by
      rw [← Measure.map_apply hUm measurableSet_Iio, hsymU]
      change (P.map (-U)) (Iio 0) = 0
      rw [Measure.map_apply hUm.neg measurableSet_Iio]; convert h0 using 2; ext ω; simp
    have heq0 : P (U ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply hUm (measurableSet_singleton 0)]; exact measure_singleton 0
    have h1 : P univ = 0 := measure_mono_null (fun ω _ ↦ (lt_trichotomy (U ω) 0).imp id id)
      (measure_union_null hlt0 (measure_union_null heq0 h0))
    simp at h1
  have hV_neg : 0 < P (V ⁻¹' {-1}) := pos_iff_ne_zero.2 fun h0 ↦ by
    have h1p : P (V ⁻¹' {1}) = 0 := by
      rw [← Measure.map_apply hVm (measurableSet_singleton 1), hsymV]
      change (P.map (-V)) {1} = 0
      rw [Measure.map_apply hVm.neg (measurableSet_singleton 1)]
      convert h0 using 2; ext ω; simp [neg_eq_iff_eq_neg]
    have h1 : P univ = 0 := measure_mono_null (fun ω _ ↦ or_assoc.1 (em (V ω = 1 ∨ V ω = -1)))
      (measure_union_null h1p (measure_union_null h0 (ae_iff.1 hV_vals)))
    simp at h1
  have hnot_meas : ¬ ∃ f : R2 → R2, Measurable f ∧ X =ᵐ[P] f ∘ Y := by
    rintro ⟨f, hfm, hf_ae⟩
    let φY : R2 → R2 := fun p ↦
      if p.1 < 0 then ((p.1 / 3) * (1 - 2 * p.2), p.1 * (1 + 2 * p.2))
      else (p.1 * (1 + 2 * p.2), (p.1 / 3) * (1 - 2 * p.2))
    have hφYm : Measurable φY := Measurable.ite
      (isOpen_lt continuous_fst continuous_const).measurableSet (by fun_prop) (by fun_prop)
    let Bad : Set R2 := {p : R2 | φX p.1 ≠ f (φY p)}
    have hBadm : MeasurableSet Bad :=
      (measurableSet_eq_fun (hφXm.comp measurable_fst) (hfm.comp hφYm)).compl
    let μUV : Measure R2 := P.map (fun ω ↦ (U ω, V ω))
    have hμUV_eq : μUV = (P.map U).prod (P.map V) :=
      (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hVm.aemeasurable).1 hUV
    have hBad0 : μUV Bad = 0 := (Measure.map_apply (hUm.prodMk hVm) hBadm).trans (ae_iff.1 hf_ae)
    let flip : R2 → R2 := fun p ↦ (-p.1, p.2)
    have hflipm : Measurable flip := measurable_fst.neg.prodMk measurable_snd
    have hnegUm : Measurable (fun ω ↦ -U ω) := hUm.neg
    have hBadFlip0 : μUV (flip ⁻¹' Bad) = 0 := by
      rw [hμUV_eq, hsymU, ← (indepFun_iff_map_prod_eq_prod_map_map hnegUm.aemeasurable
        hVm.aemeasurable).1 (hUV.comp measurable_neg measurable_id :
          IndepFun (fun ω ↦ -U ω) V P)]
      rw [Measure.map_apply (hnegUm.prodMk hVm) (hBadm.preimage hflipm),
        show (fun ω ↦ (-U ω, V ω)) ⁻¹' (flip ⁻¹' Bad) = (fun ω ↦ (U ω, V ω)) ⁻¹' Bad from by
          ext ω; simp [flip],
        ← Measure.map_apply (hUm.prodMk hVm) hBadm]
      exact hBad0
    have hrem : 0 < μUV ((Ioi 0 ×ˢ {-1}) \ (Bad ∪ flip ⁻¹' Bad)) := by
      rw [measure_sdiff_null (measure_union_null hBad0 hBadFlip0), hμUV_eq, Measure.prod_prod,
        Measure.map_apply hUm measurableSet_Ioi,
        Measure.map_apply hVm (measurableSet_singleton (-1))]
      exact ENNReal.mul_pos hU_pos.ne' hV_neg.ne'
    obtain ⟨p, hpS, hpN⟩ := (Set.nonempty_iff_ne_empty.2 fun h ↦ by
      rw [h, measure_empty] at hrem; exact lt_irrefl 0 hrem :
      ((Ioi 0 ×ˢ {-1}) \ (Bad ∪ flip ⁻¹' Bad)).Nonempty)
    obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hpS
    have h1 : φX p.1 = f (φY p) := not_not.1 fun h ↦ hpN (Or.inl h)
    have h2 : φX (-p.1) = f (φY (flip p)) := not_not.1 fun h ↦ hpN (Or.inr h)
    have hYeq : φY p = φY (flip p) := by
      dsimp only [φY, flip]; rw [Set.mem_singleton_iff.1 hp2]
      split_ifs <;> [linarith [Set.mem_Ioi.1 hp1]; linarith [Set.mem_Ioi.1 hp1];
        exact Prod.ext (by ring) (by ring); linarith [Set.mem_Ioi.1 hp1]]
    have hXeq := congrArg Prod.fst (h1.trans ((congrArg f hYeq).trans h2.symm))
    dsimp only [φX] at hXeq; split_ifs at hXeq <;> linarith [Set.mem_Ioi.1 hp1]
  have hsInf : sInf ((fun X' ↦ ∫ ω, cost (X' ω) (Y ω) ∂P) '' Xcal P Y) =
      ∫ z, cost z.1 z.2 ∂γ := @theorem_3_sInf Ω _ P _ Y hYm hY_lp hNullY γ hγ_opt
  refine ⟨isMaximalMonotoneSet_G3, hNullY1, hNullY2, hNullY, hG_dual, ⟨hγ_opt, hγ_uniq⟩,
    hnot_meas, hsInf, fun ⟨X', hX'_mem, hX'_opt⟩ ↦ ?_⟩
  obtain ⟨hX'_meas, _, ⟨f, hfm, hX'_f⟩, _⟩ := (mem_Xcal_iff).1 hX'_mem
  obtain ⟨hγ'_mem, hγ'_cost⟩ := law_prod_mem_Gamma_of_mem_Xcal hY_lp hX'_mem
  have hγ'_opt : IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X' ω, Y ω))) :=
    (isOptimalPlan_def _ _).2 ⟨hγ'_mem, fun ζ hζ ↦ by
      rw [← hγ'_cost]
      have hle_inf : ∫ ω, cost (X' ω) (Y ω) ∂P ≤
          sInf ((fun X'' ↦ ∫ ω, cost (X'' ω) (Y ω) ∂P) '' Xcal P Y) :=
        le_csInf ⟨_, _, hX'_mem, rfl⟩ fun _ ⟨X'', hX'', hEq⟩ ↦
          hEq ▸ ((isOptimalMap_def _ _ _).1 hX'_opt).2 X'' hX''
      exact hle_inf.trans (hsInf.le.trans (((isOptimalPlan_def _ _).1 hγ_opt).2 ζ hζ))⟩
  have hSm : MeasurableSet {z : R4 | z.1 = f z.2} :=
    measurableSet_eq_fun measurable_fst (hfm.comp measurable_snd)
  exact hnot_meas ⟨f, hfm, ae_iff.2 (by
    change P ((fun ω ↦ (X ω, Y ω)) ⁻¹' {z : R4 | z.1 = f z.2}ᶜ) = 0
    rw [← Measure.map_apply (hXm.prodMk hYm) hSm.compl]
    change γ {z : R4 | z.1 = f z.2}ᶜ = 0
    rw [← hγ_uniq _ hγ'_opt, Measure.map_apply (hX'_meas.prodMk hYm) hSm.compl]
    exact ae_iff.1 hX'_f)⟩

end Example3

end Papers.arxiv_1906_03309
