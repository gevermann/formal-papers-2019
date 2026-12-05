module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty, "Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States", arXiv:1909.09069
(v1), https://arxiv.org/abs/1909.09069v1. Original paper copyright (c) 2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
models, definitions, theorems, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_1909_09069.PlanarDynamicsOCP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Trajectory Composition and Qualitative Planar 2D Maneuver Results

This module formalizes the qualitative 2D maneuver theorems and trajectory composition combinators
for Section IV-B (`\label{sec:2Danal}`, Tables 1 and 2, lines 600–678) of Talaeizadeh, Antunes,
Nejat Pishkenari, and Alasty, *Optimal-time Quadcopter Descent Trajectories Avoiding the Vortex Ring
and Autorotation States* (`arXiv:1909.09069v1`):

- Impossibility of pure vertical upright descent (`Y ≡ 0, φ ≡ 0`) under `IsPlanarVRSSafe`
  (`no_pure_vertical_descent`, `no_pure_vertical_descent_five_meters`).
- Terminal 5 m hover conditions (`IsFiveMeterHoverFixedY`, `IsFiveMeterHoverFreeY`) and box
  inclusions (`PlanarBounds.Subbox`) relating the Table 1 and Table 2 regimes.
- Acceleration advantage of flip maneuvers: non-flip upward thrust (`|φ| ≤ π/2`, `f_coll ≥ 0`)
  caps downward acceleration at `V̇_Z ≤ g`, whereas inverted flight (`φ = π`, `f_coll > 0`) yields
  `V̇_Z = f_coll + g > g` while remaining VRS-safe for all `0 ≤ V_Z`.
- General concatenation, `Z`-shift, and `Y`-reflection combinators on
  `IsFeasiblePlanarDescentProcess`, plus `hasDerivAt_mkPlanarState` for constructing concrete
  piecewise-`C¹` planar trajectories.

## Main declarations

* `Papers.arxiv_1909_09069.no_pure_vertical_descent`,
  `Papers.arxiv_1909_09069.no_pure_vertical_descent_five_meters`: impossibility of VRS-safe pure
  vertical upright descent.
* `Papers.arxiv_1909_09069.IsFiveMeterHoverFixedY`, `Papers.arxiv_1909_09069.IsFiveMeterHoverFreeY`,
  `Papers.arxiv_1909_09069.isFiveMeterHoverFixedY_imp_freeY`: 5 m descent hover terminal conditions
  for fixed and free `Y(tf)`.
* `Papers.arxiv_1909_09069.subbox_table2Narrow_table2Medium`,
  `Papers.arxiv_1909_09069.subbox_table2Medium_table2Wide`,
  `Papers.arxiv_1909_09069.subbox_table2Wide_table1`,
  `Papers.arxiv_1909_09069.subbox_table1_table2FlipFixedY`,
  `Papers.arxiv_1909_09069.subbox_table2FlipFixedY_table2FlipFreeY`,
  `Papers.arxiv_1909_09069.subbox_table2FlipFreeY_table2FlipFixedY`: Table 1 and Table 2 box
  inclusions.
* `Papers.arxiv_1909_09069.planar_velZ_dot_le_gravity_of_abs_roll_le_pi_div_two`,
  `Papers.arxiv_1909_09069.planar_velZ_dot_pi_roll`,
  `Papers.arxiv_1909_09069.planar_flip_inverted_accel_and_vrs_safe`: flip maneuver downward
  acceleration and inverted-attitude VRS safety.
* `Papers.arxiv_1909_09069.concat_feasiblePlanarDescentProcess`,
  `Papers.arxiv_1909_09069.shiftZ_feasiblePlanarDescentProcess`,
  `reflectY_feasiblePlanarDescentProcess`: trajectory composition combinators.

## Source correspondence

* Section IV-B (`\label{sec:2Danal}`), Table 1 (`\label{table:ICBound}`), Table 2
  (`\label{table:review}`), and lines 600–678: all declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_1909_09069

open MeasureTheory Set

noncomputable section

private lemma hasDerivAt_planarCoord {S : ℝ → PlanarState} {d : PlanarState} {t : ℝ}
    (hS : HasDerivAt S d t) (i : Fin 5) :
    HasDerivAt (fun s ↦ S s i) (d i) t :=
  (PiLp.proj 2 (fun _ : Fin 5 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hS

private lemma continuousOn_planarCoord {S : ℝ → PlanarState} {s : Set ℝ}
    (hS : ContinuousOn S s) (i : Fin 5) :
    ContinuousOn (fun t ↦ S t i) s :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) i).continuous.comp_continuousOn hS

/-- Componentwise derivative builder for curves into `PlanarState`. -/
theorem hasDerivAt_mkPlanarState {y vy z vz phi : ℝ → ℝ} {dy dvy dz dvz dphi t : ℝ}
    (hy : HasDerivAt y dy t) (hvy : HasDerivAt vy dvy t) (hz : HasDerivAt z dz t)
    (hvz : HasDerivAt vz dvz t) (hphi : HasDerivAt phi dphi t) :
    HasDerivAt (fun s ↦ mkPlanarState (y s) (vy s) (z s) (vz s) (phi s))
      (mkPlanarState dy dvy dz dvz dphi) t := by
  let L0 : ℝ →L[ℝ] PlanarState := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ mkPlanarState a 0 0 0 0
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let L1 : ℝ →L[ℝ] PlanarState := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ mkPlanarState 0 a 0 0 0
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let L2 : ℝ →L[ℝ] PlanarState := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ mkPlanarState 0 0 a 0 0
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let L3 : ℝ →L[ℝ] PlanarState := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ mkPlanarState 0 0 0 a 0
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let L4 : ℝ →L[ℝ] PlanarState := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ mkPlanarState 0 0 0 0 a
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  have hfn : (fun s ↦ mkPlanarState (y s) (vy s) (z s) (vz s) (phi s)) =
      fun s ↦ L0 (y s) + L1 (vy s) + L2 (z s) + L3 (vz s) + L4 (phi s) := by
    funext s
    ext i
    fin_cases i <;> simp [L0, L1, L2, L3, L4]
  have hd : mkPlanarState dy dvy dz dvz dphi =
      L0 dy + L1 dvy + L2 dz + L3 dvz + L4 dphi := by
    ext i
    fin_cases i <;> simp [L0, L1, L2, L3, L4]
  rw [hfn, hd]
  exact ((((L0.hasFDerivAt.comp_hasDerivAt t hy).add
    (L1.hasFDerivAt.comp_hasDerivAt t hvy)).add
    (L2.hasFDerivAt.comp_hasDerivAt t hz)).add
    (L3.hasFDerivAt.comp_hasDerivAt t hvz)).add
    (L4.hasFDerivAt.comp_hasDerivAt t hphi)

/-! ### Impossibility of pure vertical upright descent -/

/-- **No pure vertical upright descent under VRS avoidance:** any `IsFeasiblePlanarDescentProcess`
satisfying `Y(t) = 0` and `φ(t) = 0` on `[0, tf]` cannot achieve positive downward displacement
`(S tf).posZ > (S 0).posZ`. -/
theorem no_pure_vertical_descent {g : ℝ} {b : PlanarBounds} {S₀ : PlanarState} {tf : ℝ}
    {S : ℝ → PlanarState} {U : ℝ → PlanarControl}
    (hfeas : IsFeasiblePlanarDescentProcess g b S₀ tf S U)
    (hY : ∀ t ∈ Icc 0 tf, (S t).posY = 0) (hphi : ∀ t ∈ Icc 0 tf, (S t).roll = 0) :
    (S tf).posZ ≤ (S 0).posZ := by
  rcases hfeas with ⟨htf, ⟨-, hcont, -, hfint, -, F, hderiv⟩, hstate⟩
  have hcontZ : ContinuousOn (fun t ↦ (S t).posZ) (uIcc 0 tf) := by
    rw [uIcc_of_le htf]
    exact continuousOn_planarCoord hcont 2
  have hintVZ : IntervalIntegrable (fun t ↦ (S t).velZ) volume 0 tf := by
    have hcomp : IntervalIntegrable (fun t ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 2)
        (planarDynamics g (S t) (U t))) volume 0 tf :=
      _root_.intervalIntegrable_iff.2 <|
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 2).integrable_comp hfint.def'
    have hproj : ∀ t, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 2)
        (planarDynamics g (S t) (U t)) = (S t).velZ := fun _ ↦ rfl
    simpa only [hproj] using hcomp
  have hftc : ∫ t in (0 : ℝ)..tf, (S t).velZ = (S tf).posZ - (S 0).posZ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F) hcontZ ?_ hintVZ
    intro t ht
    rw [min_eq_left htf, max_eq_right htf] at ht
    exact hasDerivAt_planarCoord (hderiv t ht) 2
  have hnonpos : ∀ t ∈ Ioo 0 tf \ (F : Set ℝ), (S t).velZ ≤ 0 := by
    intro t ht
    have htIcc : t ∈ Icc 0 tf := Ioo_subset_Icc_self ht.1
    have hY_ev : (fun s ↦ (S s).posY) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht.1] with s hs
      exact hY s (Ioo_subset_Icc_self hs)
    have hdY0 : HasDerivAt (fun s ↦ (S s).posY) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hY_ev
    have hdY : HasDerivAt (fun s ↦ (S s).posY) (S t).velY t :=
      hasDerivAt_planarCoord (hderiv t ht) 0
    have hvy0 : (S t).velY = 0 := hdY.unique hdY0
    have hvrs := (hstate t htIcc).2
    rw [← mkPlanarState_eta (S t), hphi t htIcc, hvy0, isPlanarVRSSafe_zero_roll_iff] at hvrs
    simpa using hvrs
  have hae : ∀ᵐ t ∂volume, t ∈ Icc 0 tf → (S t).velZ ≤ 0 := by
    have hnot_F : ∀ᵐ t ∂volume, t ∉ (insert (0 : ℝ) (insert tf F) : Finset ℝ) := by
      rw [ae_iff]
      simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using
        (insert (0 : ℝ) (insert tf F)).finite_toSet.measure_zero volume
    filter_upwards [hnot_F] with t ht htIcc
    have h0 : t ≠ 0 := fun heq ↦ ht (by simp [heq])
    have htf' : t ≠ tf := fun heq ↦ ht (by simp [heq])
    have hF : t ∉ (F : Set ℝ) := fun h ↦
      ht (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    exact hnonpos t ⟨⟨lt_of_le_of_ne htIcc.1 h0.symm, lt_of_le_of_ne htIcc.2 htf'⟩, hF⟩
  have hint_nonpos : ∫ t in (0 : ℝ)..tf, (S t).velZ ≤ 0 := by
    have hle := intervalIntegral.integral_mono_ae_restrict htf hintVZ intervalIntegrable_const
      ((ae_restrict_iff' measurableSet_Icc).mpr hae)
    simpa only [intervalIntegral.integral_zero] using hle
  linarith

/-- Corollary of `no_pure_vertical_descent`: no VRS-safe pure vertical upright descent (`Y ≡ 0`,
`φ ≡ 0`) can achieve a 5 m descent `(S tf).posZ = (S 0).posZ + 5`. -/
theorem no_pure_vertical_descent_five_meters {g : ℝ} {b : PlanarBounds} {S₀ : PlanarState}
    {tf : ℝ} {S : ℝ → PlanarState} {U : ℝ → PlanarControl}
    (hfeas : IsFeasiblePlanarDescentProcess g b S₀ tf S U)
    (hY : ∀ t ∈ Icc 0 tf, (S t).posY = 0) (hphi : ∀ t ∈ Icc 0 tf, (S t).roll = 0) :
    (S tf).posZ ≠ (S 0).posZ + 5 := by
  have hle := no_pure_vertical_descent hfeas hY hphi
  linarith

/-! ### Table 1 & Table 2 terminal predicates and box inclusions -/

/-- Terminal 5 m hover condition with fixed horizontal coordinate `Y(tf) = 0` (`Table 1` and
`Table 2` rows 1, 5). -/
def IsFiveMeterHoverFixedY (S : PlanarState) : Prop :=
  S = mkPlanarState 0 0 5 0 0

theorem isFiveMeterHoverFixedY_def (S : PlanarState) :
    IsFiveMeterHoverFixedY S = (S = mkPlanarState 0 0 5 0 0) := rfl

@[simp, grind =]
theorem isFiveMeterHoverFixedY_iff (S : PlanarState) :
    IsFiveMeterHoverFixedY S ↔ S = mkPlanarState 0 0 5 0 0 := Iff.rfl

/-- Terminal 5 m hover condition with free horizontal coordinate `Y(tf)` (`Table 2` rows 2, 3,
4, 6). -/
def IsFiveMeterHoverFreeY (S : PlanarState) : Prop :=
  S.velY = 0 ∧ S.posZ = 5 ∧ S.velZ = 0 ∧ S.roll = 0

theorem isFiveMeterHoverFreeY_def (S : PlanarState) :
    IsFiveMeterHoverFreeY S = (S.velY = 0 ∧ S.posZ = 5 ∧ S.velZ = 0 ∧ S.roll = 0) := rfl

@[simp, grind =]
theorem isFiveMeterHoverFreeY_iff (S : PlanarState) :
    IsFiveMeterHoverFreeY S ↔ S.velY = 0 ∧ S.posZ = 5 ∧ S.velZ = 0 ∧ S.roll = 0 := Iff.rfl

/-- Fixed-`Y` 5 m hover implies free-`Y` 5 m hover. -/
theorem isFiveMeterHoverFixedY_imp_freeY {S : PlanarState} (h : IsFiveMeterHoverFixedY S) :
    IsFiveMeterHoverFreeY S := by
  rw [isFiveMeterHoverFixedY_iff] at h
  subst h
  simp

/-- Narrow-corridor bounds (`Y ∈ [-2, 2]`) lie inside medium-corridor bounds (`Y ∈ [-5, 5]`). -/
theorem subbox_table2Narrow_table2Medium : table2NarrowBounds.Subbox table2MediumBounds := by
  simp only [PlanarBounds.subbox_iff, table2NarrowBounds_def, table2MediumBounds_def,
    table1Bounds_def, PlanarBounds.subRollBounds_some]
  norm_num

/-- Medium-corridor bounds (`Y ∈ [-5, 5]`) lie inside wide-corridor bounds (`Y ∈ [-10, 10]`). -/
theorem subbox_table2Medium_table2Wide : table2MediumBounds.Subbox table2WideBounds := by
  simp only [PlanarBounds.subbox_iff, table2MediumBounds_def, table2WideBounds_def,
    table1Bounds_def, PlanarBounds.subRollBounds_some]
  norm_num

/-- Wide-corridor bounds (`Y ∈ [-10, 10]`) lie inside Table 1 bounds (`Y ∈ [-15, 15]`). -/
theorem subbox_table2Wide_table1 : table2WideBounds.Subbox table1Bounds := by
  simp only [PlanarBounds.subbox_iff, table2WideBounds_def, table1Bounds_def,
    PlanarBounds.subRollBounds_some]
  norm_num

/-- Table 1 bounds (`φ ∈ [-π/3, π/3]`) lie inside flip-enabled bounds (`φ ∈ ℝ`, unrestricted). -/
theorem subbox_table1_table2FlipFixedY : table1Bounds.Subbox table2FlipFixedYBounds := by
  simp only [PlanarBounds.subbox_iff, table2FlipFixedYBounds_def, table1Bounds_def,
    PlanarBounds.subRollBounds_none, true_and]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- `table2FlipFixedYBounds` embeds in `table2FlipFreeYBounds` (identical box intervals with
unrestricted `φ`). -/
theorem subbox_table2FlipFixedY_table2FlipFreeY :
    table2FlipFixedYBounds.Subbox table2FlipFreeYBounds := by
  simp only [PlanarBounds.subbox_iff, table2FlipFixedYBounds_def, table2FlipFreeYBounds_def,
    PlanarBounds.subRollBounds_none, true_and]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- `table2FlipFreeYBounds` embeds in `table2FlipFixedYBounds` (identical box intervals with
unrestricted `φ`). -/
theorem subbox_table2FlipFreeY_table2FlipFixedY :
    table2FlipFreeYBounds.Subbox table2FlipFixedYBounds := by
  simp only [PlanarBounds.subbox_iff, table2FlipFixedYBounds_def, table2FlipFreeYBounds_def,
    PlanarBounds.subRollBounds_none, true_and]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl, le_rfl, le_rfl⟩

/-! ### Flip maneuver downward acceleration advantage -/

/-- For any non-inverted roll attitude `|φ| ≤ π / 2` and nonnegative collective thrust
`0 ≤ f_coll`, downward acceleration cannot exceed gravitational acceleration: `V̇_Z ≤ g`. -/
theorem planar_velZ_dot_le_gravity_of_abs_roll_le_pi_div_two {g : ℝ} {S : PlanarState}
    {U : PlanarControl} (hphi : |S.roll| ≤ Real.pi / 2) (hf : 0 ≤ U.collectiveAccel) :
    (planarDynamics g S U).velZ ≤ g := by
  rw [planarDynamics_velZ]
  have hcos : 0 ≤ Real.cos S.roll := by
    rw [abs_le] at hphi
    exact Real.cos_nonneg_of_mem_Icc hphi
  nlinarith

/-- At inverted attitude `φ = π`, downward acceleration is `f_coll + g`. -/
theorem planar_velZ_dot_pi_roll (g y vy z vz : ℝ) (U : PlanarControl) :
    (planarDynamics g (mkPlanarState y vy z vz Real.pi) U).velZ = U.collectiveAccel + g := by
  simp [planarDynamics_velZ]

/-- **Inverted-flight flip advantage:** at `φ = π` with positive collective thrust `f_coll > 0`
and downward velocity `V_Z ≥ 0`, downward acceleration strictly exceeds gravity (`V̇_Z > g`) while
the state remains VRS-safe (`IsPlanarVRSSafe`). -/
theorem planar_flip_inverted_accel_and_vrs_safe (g y vy z : ℝ) {vz : ℝ} (hvz : 0 ≤ vz)
    {U : PlanarControl} (hf : 0 < U.collectiveAccel) :
    g < (planarDynamics g (mkPlanarState y vy z vz Real.pi) U).velZ ∧
      IsPlanarVRSSafe (mkPlanarState y vy z vz Real.pi) :=
  ⟨by rw [planar_velZ_dot_pi_roll]; linarith, isPlanarVRSSafe_pi_roll_of_nonneg y vy z hvz⟩

/-! ### Trajectory composition combinators -/

/-- Concatenating two `IsFeasiblePlanarDescentProcess` trajectories `(S₁, U₁)` on `[0, t₁]` and
`(S₂, U₂)` on `[0, t₂]` with `S₂ 0 = S₁ t₁` produces a feasible process on `[0, t₁ + t₂]`. -/
theorem concat_feasiblePlanarDescentProcess {g : ℝ} {b : PlanarBounds} {S₀ : PlanarState}
    {t₁ t₂ : ℝ} {S₁ S₂ : ℝ → PlanarState} {U₁ U₂ : ℝ → PlanarControl}
    (h₁ : IsFeasiblePlanarDescentProcess g b S₀ t₁ S₁ U₁)
    (h₂ : IsFeasiblePlanarDescentProcess g b (S₁ t₁) t₂ S₂ U₂) :
    let S : ℝ → PlanarState := fun t ↦ if t ≤ t₁ then S₁ t else S₂ (t - t₁)
    let U : ℝ → PlanarControl := fun t ↦ if t ≤ t₁ then U₁ t else U₂ (t - t₁)
    IsFeasiblePlanarDescentProcess g b S₀ (t₁ + t₂) S U ∧ S (t₁ + t₂) = S₂ t₂ := by
  intro S U
  rcases h₁ with ⟨ht₁, ⟨hinit₁, hcont₁, hu₁, hfint₁, hLint₁, F₁, hderiv₁⟩, hstate₁⟩
  rcases h₂ with ⟨ht₂, ⟨hinit₂, hcont₂, hu₂, hfint₂, hLint₂, F₂, hderiv₂⟩, hstate₂⟩
  have hS_end : S (t₁ + t₂) = S₂ t₂ := by
    dsimp [S]
    split_ifs with hle
    · have ht₂0 : t₂ = 0 := by linarith
      rw [ht₂0, add_zero, hinit₂]
    · simp
  refine ⟨⟨add_nonneg ht₁ ht₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, hS_end⟩
  · dsimp [S]
    split_ifs
    exact hinit₁
  · have hIcc : Icc 0 (t₁ + t₂) = Icc 0 t₁ ∪ Icc t₁ (t₁ + t₂) := by
      ext t
      simp only [mem_Icc, mem_union]
      constructor
      · intro ht
        rcases le_total t t₁ with hle | hge
        · exact .inl ⟨ht.1, hle⟩
        · exact .inr ⟨hge, ht.2⟩
      · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
        · exact ⟨h0, h1.trans (le_add_of_nonneg_right ht₂)⟩
        · exact ⟨ht₁.trans h1, h2⟩
    rw [hIcc]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hcont₁.congr fun t ht ↦ by
        dsimp [S]
        split_ifs
        · rfl
        · exact absurd ht.2 ‹_›
    · have hcont₂_shift : ContinuousOn (fun t ↦ S₂ (t - t₁)) (Icc t₁ (t₁ + t₂)) :=
        hcont₂.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦
          ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
      refine hcont₂_shift.congr fun t ht ↦ ?_
      dsimp [S]
      rcases eq_or_lt_of_le ht.1 with heq | hlt
      · subst heq
        split_ifs with hle
        · simp [hinit₂]
        · exact absurd le_rfl hle
      · split_ifs with hle
        · exact absurd hlt (not_lt.mpr hle)
        · rfl
  · intro t ht
    dsimp [U]
    split_ifs with hle
    · exact hu₁ t ⟨ht.1, hle⟩
    · have hgt : t₁ < t := lt_of_not_ge hle
      exact hu₂ (t - t₁) ⟨sub_nonneg.mpr hgt.le, sub_le_iff_le_add'.mpr ht.2⟩
  · have hf₁_eq : EqOn (fun t ↦ planarDynamics g (S t) (U t))
        (fun t ↦ planarDynamics g (S₁ t) (U₁ t)) (uIoc 0 t₁) := by
      intro t ht
      rw [uIoc_of_le ht₁] at ht
      dsimp [S, U]
      split_ifs with hle
      · rfl
      · exact absurd ht.2 hle
    have hf₂_shift : IntervalIntegrable (fun t ↦ planarDynamics g (S₂ (t - t₁)) (U₂ (t - t₁)))
        volume t₁ (t₁ + t₂) := by
      simpa only [zero_add, add_comm t₂ t₁] using hfint₂.comp_sub_right t₁
    have hf₂_eq : EqOn (fun t ↦ planarDynamics g (S t) (U t))
        (fun t ↦ planarDynamics g (S₂ (t - t₁)) (U₂ (t - t₁))) (uIoc t₁ (t₁ + t₂)) := by
      intro t ht
      rw [uIoc_of_le (le_add_of_nonneg_right ht₂)] at ht
      dsimp [S, U]
      split_ifs with hle
      · exact absurd ht.1 (not_lt.mpr hle)
      · rfl
    exact (hfint₁.congr hf₁_eq.symm).trans (hf₂_shift.congr hf₂_eq.symm)
  · have hL_eq : (fun t ↦ planarRunningCost t (S t) (U t)) = fun _ ↦ (1 : ℝ) := rfl
    rw [hL_eq]
    exact intervalIntegrable_const
  · refine ⟨insert t₁ (F₁ ∪ F₂.image (· + t₁)), fun t ht ↦ ?_⟩
    have hne : t ≠ t₁ := fun heq ↦ ht.2 (Finset.mem_coe.mpr (by simp [heq]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht₁_mem : t ∈ Ioo 0 t₁ \ (F₁ : Set ℝ) :=
        ⟨⟨ht.1.1, hlt⟩, fun hF₁ ↦ ht.2 (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ hF₁)))⟩
      have hS_ev : S =ᶠ[nhds t] S₁ := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        dsimp [S]
        split_ifs with hle
        · rfl
        · exact absurd (le_of_lt hs) hle
      have hU_eq : U t = U₁ t := by
        dsimp [U]
        split_ifs with hle
        · rfl
        · exact absurd hlt.le hle
      have hS_eq : S t = S₁ t := by
        dsimp [S]
        split_ifs with hle
        · rfl
        · exact absurd hlt.le hle
      rw [hS_eq, hU_eq]
      exact (hderiv₁ t ht₁_mem).congr_of_eventuallyEq hS_ev
    · have ht₂_mem : t - t₁ ∈ Ioo 0 t₂ \ (F₂ : Set ℝ) := by
        refine ⟨⟨sub_pos.mpr hgt, sub_lt_iff_lt_add'.mpr ht.1.2⟩, fun hF₂ ↦ ?_⟩
        apply ht.2
        refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.mpr ⟨t - t₁, hF₂, sub_add_cancel t t₁⟩
      have hS_ev : S =ᶠ[nhds t] fun s ↦ S₂ (s - t₁) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        dsimp [S]
        split_ifs with hle
        · exact absurd hs (not_lt.mpr hle)
        · rfl
      have hU_eq : U t = U₂ (t - t₁) := by
        dsimp [U]
        split_ifs with hle
        · exact absurd hgt (not_lt.mpr hle)
        · rfl
      have hS_eq : S t = S₂ (t - t₁) := by
        dsimp [S]
        split_ifs with hle
        · exact absurd hgt (not_lt.mpr hle)
        · rfl
      rw [hS_eq, hU_eq]
      have hsub : HasDerivAt (fun s ↦ s - t₁) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t₁
      have hcomp := (hderiv₂ (t - t₁) ht₂_mem).scomp t hsub
      simpa only [one_smul] using hcomp.congr_of_eventuallyEq hS_ev
  · intro t ht
    dsimp [S]
    split_ifs with hle
    · exact hstate₁ t ⟨ht.1, hle⟩
    · have hgt : t₁ < t := lt_of_not_ge hle
      exact hstate₂ (t - t₁) ⟨sub_nonneg.mpr hgt.le, sub_le_iff_le_add'.mpr ht.2⟩

/-- Translating the vertical position `Z` by a constant `dz` preserves
`IsFeasiblePlanarDescentProcess` whenever the shifted `Z` remains inside `[b.zMin, b.zMax]`. -/
theorem shiftZ_feasiblePlanarDescentProcess {g : ℝ} {b : PlanarBounds} {S₀ : PlanarState}
    {tf : ℝ} {S : ℝ → PlanarState} {U : ℝ → PlanarControl} (dz : ℝ)
    (hfeas : IsFeasiblePlanarDescentProcess g b S₀ tf S U)
    (hzBounds : ∀ t ∈ Icc 0 tf, b.zMin ≤ (S t).posZ + dz ∧ (S t).posZ + dz ≤ b.zMax) :
    let S' : ℝ → PlanarState := fun t ↦ S t + mkPlanarState 0 0 dz 0 0
    IsFeasiblePlanarDescentProcess g b (S₀ + mkPlanarState 0 0 dz 0 0) tf S' U := by
  intro S'
  rcases hfeas with ⟨htf, ⟨hinit, hcont, hu, hfint, -, F, hderiv⟩, hstate⟩
  have hdyn : ∀ t, planarDynamics g (S' t) (U t) = planarDynamics g (S t) (U t) := by
    intro t
    ext i
    fin_cases i <;> simp [S', planarDynamics_def, PlanarState.velY_def, PlanarState.velZ_def,
      PlanarState.roll_def]
  have hcont' : ContinuousOn S' (Icc 0 tf) := hcont.add continuousOn_const
  have hfint' : IntervalIntegrable (fun t ↦ planarDynamics g (S' t) (U t)) volume 0 tf := by
    simpa only [hdyn] using hfint
  have hLint' : IntervalIntegrable (fun t ↦ planarRunningCost t (S' t) (U t)) volume 0 tf := by
    have hL : (fun t ↦ planarRunningCost t (S' t) (U t)) = fun _ ↦ (1 : ℝ) := rfl
    rw [hL]
    exact intervalIntegrable_const
  refine ⟨htf, ⟨by simp [S', hinit], hcont', hu, hfint', hLint', F, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · change HasDerivAt S' (planarDynamics g (S' t) (U t)) t
    rw [hdyn t]
    exact (hderiv t ht).add_const (mkPlanarState 0 0 dz 0 0)
  · rcases hstate t ht with ⟨⟨hy1, hy2, hvy1, hvy2, -, -, hvz1, hvz2, hp⟩, hvrs⟩
    rcases hzBounds t ht with ⟨hz1, hz2⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [S', PlanarState.posY_def] using hy1
    · simpa [S', PlanarState.posY_def] using hy2
    · simpa [S', PlanarState.velY_def] using hvy1
    · simpa [S', PlanarState.velY_def] using hvy2
    · simpa [S', PlanarState.posZ_def] using hz1
    · simpa [S', PlanarState.posZ_def] using hz2
    · simpa [S', PlanarState.velZ_def] using hvz1
    · simpa [S', PlanarState.velZ_def] using hvz2
    · simpa [S', PlanarState.roll_def] using hp
    · simpa only [isPlanarVRSSafe_iff, S', PiLp.add_apply, mkPlanarState_apply_one,
        mkPlanarState_apply_three, mkPlanarState_apply_four, PlanarState.velY_def,
        PlanarState.velZ_def, PlanarState.roll_def, add_zero] using hvrs

/-- Reflecting horizontal coordinates `(Y, V_Y, φ, ω_x) ↦ (y₁ - Y, -V_Y, -φ, -ω_x)` preserves
`IsFeasiblePlanarDescentProcess` whenever `b` is symmetric in `V_Y, φ, ω_x` and `y₁ - Y` remains
in `[b.yMin, b.yMax]`. -/
theorem reflectY_feasiblePlanarDescentProcess {g : ℝ} {b : PlanarBounds} {S₀ : PlanarState}
    {tf : ℝ} {S : ℝ → PlanarState} {U : ℝ → PlanarControl} (y₁ : ℝ)
    (hvySym : b.vyMin = -b.vyMax)
    (hphiSym : ∀ phi, PlanarBounds.AdmitsRoll b.phiBounds phi →
      PlanarBounds.AdmitsRoll b.phiBounds (-phi))
    (homegaSym : b.omegaMin = -b.omegaMax)
    (hyBounds : ∀ t ∈ Icc 0 tf, b.yMin ≤ y₁ - (S t).posY ∧ y₁ - (S t).posY ≤ b.yMax)
    (hfeas : IsFeasiblePlanarDescentProcess g b S₀ tf S U) :
    let S' : ℝ → PlanarState := fun t ↦
      mkPlanarState (y₁ - (S t).posY) (-(S t).velY) (S t).posZ (S t).velZ (-(S t).roll)
    let U' : ℝ → PlanarControl := fun t ↦ mkPlanarControl (U t).collectiveAccel (-(U t).rollRate)
    let S₀' : PlanarState :=
      mkPlanarState (y₁ - S₀.posY) (-S₀.velY) S₀.posZ S₀.velZ (-S₀.roll)
    IsFeasiblePlanarDescentProcess g b S₀' tf S' U' := by
  intro S' U' S₀'
  rcases hfeas with ⟨htf, ⟨hinit, hcont, hu, hfint, -, F, hderiv⟩, hstate⟩
  let reflLin : PlanarState →L[ℝ] PlanarState := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ mkPlanarState (-X.posY) (-X.velY) X.posZ X.velZ (-X.roll)
      map_add' := fun X Y ↦ by
        ext i; fin_cases i <;> simp [PlanarState.posY_def, PlanarState.velY_def,
          PlanarState.posZ_def, PlanarState.velZ_def, PlanarState.roll_def] <;> ring
      map_smul' := fun c X ↦ by
        ext i; fin_cases i <;> simp [PlanarState.posY_def, PlanarState.velY_def,
          PlanarState.posZ_def, PlanarState.velZ_def, PlanarState.roll_def] }
  have hrefl_apply : ∀ X : PlanarState,
      reflLin X = mkPlanarState (-X.posY) (-X.velY) X.posZ X.velZ (-X.roll) := fun _ ↦ rfl
  have hS'_eq : S' = fun t ↦ mkPlanarState y₁ 0 0 0 0 + reflLin (S t) := by
    ext t i
    fin_cases i <;> simp [S', hrefl_apply]; ring
  have hS₀'_eq : S₀' = mkPlanarState y₁ 0 0 0 0 + reflLin S₀ := by
    ext i
    fin_cases i <;> simp [S₀', hrefl_apply]; ring
  have hdyn_eq : ∀ t, planarDynamics g (S' t) (U' t) = reflLin (planarDynamics g (S t) (U t)) := by
    intro t
    ext i
    fin_cases i <;>
      simp [S', U', hrefl_apply, planarDynamics_def, Real.sin_neg, Real.cos_neg]
  have hS'_cont : ContinuousOn S' (Icc 0 tf) := by
    rw [hS'_eq]
    exact continuousOn_const.add (reflLin.continuous.comp_continuousOn hcont)
  have hfint' : IntervalIntegrable (fun t ↦ planarDynamics g (S' t) (U' t)) volume 0 tf := by
    have hcomp : IntervalIntegrable (fun t ↦ reflLin (planarDynamics g (S t) (U t))) volume 0 tf :=
      _root_.intervalIntegrable_iff.2 <| reflLin.integrable_comp hfint.def'
    simpa only [hdyn_eq] using hcomp
  have hLint' : IntervalIntegrable (fun t ↦ planarRunningCost t (S' t) (U' t)) volume 0 tf := by
    have hL : (fun t ↦ planarRunningCost t (S' t) (U' t)) = fun _ ↦ (1 : ℝ) := rfl
    rw [hL]
    exact intervalIntegrable_const
  refine ⟨htf, ⟨?_, hS'_cont, ?_, hfint', hLint', F, ?_⟩, ?_⟩
  · show S' 0 = S₀'
    rw [hS'_eq, hS₀'_eq]
    dsimp only
    rw [hinit]
  · intro t ht
    rcases hu t ht with ⟨hf1, hf2, ho1, ho2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [U'] using hf1
    · simpa [U'] using hf2
    · simpa [U', homegaSym] using neg_le_neg ho2
    · simpa [U', homegaSym] using neg_le_neg ho1
  · intro t ht
    have hdx := (reflLin.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)).const_add
      (mkPlanarState y₁ 0 0 0 0)
    have hdx' : HasDerivAt (fun s ↦ mkPlanarState y₁ 0 0 0 0 + reflLin (S s))
        (reflLin (planarDynamics g (S t) (U t))) t := hdx
    rw [← hS'_eq, ← hdyn_eq t] at hdx'
    exact hdx'
  · intro t ht
    rcases hstate t ht with ⟨⟨-, -, hvy1, hvy2, hz1, hz2, hvz1, hvz2, hp⟩, hvrs⟩
    rcases hyBounds t ht with ⟨hy1, hy2⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [S'] using hy1
    · simpa [S'] using hy2
    · simpa [S', hvySym] using neg_le_neg hvy2
    · simpa [S', hvySym] using neg_le_neg hvy1
    · simpa [S'] using hz1
    · simpa [S'] using hz2
    · simpa [S'] using hvz1
    · simpa [S'] using hvz2
    · simpa [S'] using hphiSym (S t).roll hp
    · rw [isPlanarVRSSafe_iff] at hvrs ⊢
      have hLHS : -Real.sin (S' t).roll * (S' t).velY + Real.cos (S' t).roll * (S' t).velZ =
          -Real.sin (S t).roll * (S t).velY + Real.cos (S t).roll * (S t).velZ := by
        simp [S', Real.sin_neg, Real.cos_neg]
      have hRHS : Real.cos (S' t).roll * (S' t).velY + Real.sin (S' t).roll * (S' t).velZ =
          -(Real.cos (S t).roll * (S t).velY + Real.sin (S t).roll * (S t).velZ) := by
        simp [S', Real.sin_neg, Real.cos_neg]
        ring
      rw [hLHS, hRHS, abs_neg]
      exact hvrs

end

end Papers.arxiv_1909_09069
