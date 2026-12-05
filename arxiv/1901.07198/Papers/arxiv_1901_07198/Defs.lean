module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Sebastián A. Pérez, "A
   formula for the local metric pressure", arXiv:1901.07198, https://arxiv.org/abs/1901.07198v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.LocalEntropy
public import Mathlib.Dynamics.BirkhoffSum.Average

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Local Metric Pressure Definitions, Scale Limits, and Birkhoff Splitting (`arXiv:1901.07198v1`)

This module formalizes the pointwise local metric pressure definitions and foundational scale-limit
and measurability properties from Section 1 and Section 2 of Maria Carvalho & Sebastián A. Pérez,
*A formula for the local metric pressure* (`arXiv:1901.07198v1`):

- Lower and upper local scale pressures `localLowerScalePressure` and `localUpperScalePressure`,
  lower and upper local pressures `localLowerPressure` and `localUpperPressure`, the coincidence
  predicate `HasLocalPressure`, and canonical extended-real `localPressure`.
- Scale anti-monotonicity, countable-scale representations, `ε → 0⁺` convergence, and reduction to
  Brin–Katok local entropy when `φ = 0` (`main.tex` line 141).
- Extended-real and genuine real-valued `(-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n` scale-limit
  characterizations (with explicit `IsBoundedUnder` guarantees guarding `ℝ` `liminf`/`limsup`).
- Additive splitting of local scale pressure and local pressure into Brin–Katok local entropy plus
  the Birkhoff time-average limit (`main.tex` lines 228–235), and Borel measurability.

## Main declarations

- `Papers.arxiv_1901_07198.localLowerScalePressure`,
  `Papers.arxiv_1901_07198.localUpperScalePressure`,
  `Papers.arxiv_1901_07198.localLowerPressure`,
  `Papers.arxiv_1901_07198.localUpperPressure`,
  `Papers.arxiv_1901_07198.HasLocalPressure`,
  `Papers.arxiv_1901_07198.localPressure`.
- `Papers.arxiv_1901_07198.localLowerPressure_zero`,
  `Papers.arxiv_1901_07198.localUpperPressure_zero`,
  `Papers.arxiv_1901_07198.localPressure_zero`,
  `Papers.arxiv_1901_07198.hasLocalPressure_zero_iff`.
- `Papers.arxiv_1901_07198.HasLocalPressure.tendsto_liminf_neg_log_add_birkhoffSum_div`,
  `Papers.arxiv_1901_07198.HasLocalPressure.tendsto_limsup_neg_log_add_birkhoffSum_div`.
- `Papers.arxiv_1901_07198.localLowerPressure_eq_brinKatokLowerEntropy_add_of_tendsto`,
  `Papers.arxiv_1901_07198.localUpperPressure_eq_brinKatokUpperEntropy_add_of_tendsto`.
- `Papers.arxiv_1901_07198.measurable_localLowerPressure`,
  `Papers.arxiv_1901_07198.measurable_localUpperPressure`,
  `Papers.arxiv_1901_07198.measurable_localPressure`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1901.07198v1`):
- Remark on `\varphi \equiv 0` (line 141): `localLowerScalePressure_zero`,
  `localUpperScalePressure_zero`, `localLowerPressure_zero`, `localUpperPressure_zero`,
  `localPressure_zero`, `hasLocalPressure_zero_iff`.
- Display in Section 2 (lines 199–209): `localLowerScalePressure`, `localUpperScalePressure`,
  `localLowerPressure`, `localUpperPressure`, `HasLocalPressure`, `localPressure`,
  `HasLocalPressure.tendsto_coe_liminf_neg_log_add_birkhoffSum_div`,
  `HasLocalPressure.tendsto_coe_limsup_neg_log_add_birkhoffSum_div`,
  `HasLocalPressure.tendsto_liminf_neg_log_add_birkhoffSum_div`,
  `HasLocalPressure.tendsto_limsup_neg_log_add_birkhoffSum_div`.
- Proof of  (lines 228–235):
  `localLowerScalePressure_eq_brinKatokLowerScale_add_of_tendsto`,
  `localUpperScalePressure_eq_brinKatokUpperScale_add_of_tendsto`,
  `localLowerPressure_eq_brinKatokLowerEntropy_add_of_tendsto`,
  `localUpperPressure_eq_brinKatokUpperEntropy_add_of_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1901_07198

open Dynamics Filter Function MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal EReal Topology

/-! ### Section 1: Local Metric Pressure Definitions -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Lower local scale pressure at `(x, ε)`:
`liminf_{n → ∞} (-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n` in `EReal`. -/
noncomputable def localLowerScalePressure (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) (ε : ℝ) : EReal :=
  liminf (fun n : ℕ ↦
    (ENNReal.log (μ (bowenBall f n x ε))⁻¹ + ((birkhoffSum f φ n x : ℝ) : EReal)) /
      (n : EReal)) atTop

/-- Definitional unfolding of `localLowerScalePressure`. -/
lemma localLowerScalePressure_def (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) (ε : ℝ) :
    localLowerScalePressure f φ μ x ε =
      liminf (fun n : ℕ ↦
        (ENNReal.log (μ (bowenBall f n x ε))⁻¹ + ((birkhoffSum f φ n x : ℝ) : EReal)) /
          (n : EReal)) atTop := by rfl

/-- Upper local scale pressure at `(x, ε)`:
`limsup_{n → ∞} (-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n` in `EReal`. -/
noncomputable def localUpperScalePressure (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) (ε : ℝ) : EReal :=
  limsup (fun n : ℕ ↦
    (ENNReal.log (μ (bowenBall f n x ε))⁻¹ + ((birkhoffSum f φ n x : ℝ) : EReal)) /
      (n : EReal)) atTop

/-- Definitional unfolding of `localUpperScalePressure`. -/
lemma localUpperScalePressure_def (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) (ε : ℝ) :
    localUpperScalePressure f φ μ x ε =
      limsup (fun n : ℕ ↦
        (ENNReal.log (μ (bowenBall f n x ε))⁻¹ + ((birkhoffSum f φ n x : ℝ) : EReal)) /
          (n : EReal)) atTop := by rfl

/-- Lower local metric pressure at `x`:
`P̲_μ(x, f, φ) = sup_{ε > 0} localLowerScalePressure f φ μ x ε` in `EReal`. -/
noncomputable def localLowerPressure (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) : EReal :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), localLowerScalePressure f φ μ x ε

/-- Definitional unfolding of `localLowerPressure`. -/
lemma localLowerPressure_def (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    localLowerPressure f φ μ x =
      ⨆ ε ∈ Set.Ioi (0 : ℝ), localLowerScalePressure f φ μ x ε := by rfl

/-- Upper local metric pressure at `x`:
`P̄_μ(x, f, φ) = sup_{ε > 0} localUpperScalePressure f φ μ x ε` in `EReal`. -/
noncomputable def localUpperPressure (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) : EReal :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), localUpperScalePressure f φ μ x ε

/-- Definitional unfolding of `localUpperPressure`. -/
lemma localUpperPressure_def (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    localUpperPressure f φ μ x =
      ⨆ ε ∈ Set.Ioi (0 : ℝ), localUpperScalePressure f φ μ x ε := by rfl

/-- Predicate stating that `(f, φ, μ)` has local metric pressure `p : EReal` at `x`. -/
def HasLocalPressure (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) (p : EReal) : Prop :=
  localLowerPressure f φ μ x = p ∧ localUpperPressure f φ μ x = p

/-- Definitional unfolding of `HasLocalPressure`. -/
lemma hasLocalPressure_def (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) (p : EReal) :
    HasLocalPressure f φ μ x p =
      (localLowerPressure f φ μ x = p ∧ localUpperPressure f φ μ x = p) := by rfl

/-- Characterization of `HasLocalPressure`. -/
@[simp, grind =]
lemma hasLocalPressure_iff {f : X → X} {φ : X → ℝ} {μ : Measure X} {x : X} {p : EReal} :
    HasLocalPressure f φ μ x p ↔
      localLowerPressure f φ μ x = p ∧ localUpperPressure f φ μ x = p := by rfl

/-- Canonical extended-real local metric pressure at `x`, agreeing with the common limit
`P_μ(x, f, φ)` whenever lower and upper local pressures coincide. -/
noncomputable def localPressure (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) : EReal :=
  localUpperPressure f φ μ x

/-- Definitional unfolding of `localPressure`. -/
lemma localPressure_def (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    localPressure f φ μ x = localUpperPressure f φ μ x := by rfl

end Defs

/-! ### Section 2: Monotonicity, Zero-Potential Reduction, and Real Scale Limits -/

section ScaleAPI

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private noncomputable def scalePressureTerm (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) (ε : ℝ) (n : ℕ) : EReal :=
  (ENNReal.log (μ (bowenBall f n x ε))⁻¹ + ((birkhoffSum f φ n x : ℝ) : EReal)) / (n : EReal)

omit [MeasurableSpace X] in
private lemma bowenBall_mono_radius {f : X → X} {n : ℕ} {x : X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    bowenBall f n x ε₁ ⊆ bowenBall f n x ε₂ := fun _ hy ↦
  mem_bowenBall_iff.mpr fun k hk ↦ lt_of_lt_of_le (mem_bowenBall_iff.mp hy k hk) hε

private lemma scalePressureTerm_anti_radius (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (n : ℕ) :
    scalePressureTerm f φ μ x ε₂ n ≤ scalePressureTerm f φ μ x ε₁ n :=
  EReal.monotone_div_right_of_nonneg n.cast_nonneg' <|
    add_le_add (ENNReal.log_le_log (ENNReal.inv_le_inv'
      (measure_mono (bowenBall_mono_radius hε)))) le_rfl

/-- `localLowerScalePressure` is antitone in the scale `ε`. -/
theorem localLowerScalePressure_anti_radius (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    Antitone (localLowerScalePressure f φ μ x) := fun _ _ hε ↦ by
  rw [localLowerScalePressure_def, localLowerScalePressure_def]
  exact liminf_le_liminf (Eventually.of_forall (scalePressureTerm_anti_radius f φ μ x hε))

/-- `localUpperScalePressure` is antitone in the scale `ε`. -/
theorem localUpperScalePressure_anti_radius (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    Antitone (localUpperScalePressure f φ μ x) := fun _ _ hε ↦ by
  rw [localUpperScalePressure_def, localUpperScalePressure_def]
  exact limsup_le_limsup (Eventually.of_forall (scalePressureTerm_anti_radius f φ μ x hε))

/-- Lower local scale pressure is bounded above by upper local scale pressure. -/
theorem localLowerScalePressure_le_upper (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) (ε : ℝ) :
    localLowerScalePressure f φ μ x ε ≤ localUpperScalePressure f φ μ x ε := by
  rw [localLowerScalePressure_def, localUpperScalePressure_def]
  exact liminf_le_limsup

/-- Lower local pressure is bounded above by upper local pressure. -/
theorem localLowerPressure_le_upper (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    localLowerPressure f φ μ x ≤ localUpperPressure f φ μ x := by
  rw [localLowerPressure_def, localUpperPressure_def]
  exact iSup₂_mono fun ε _ ↦ localLowerScalePressure_le_upper f φ μ x ε

/-- For `0 < ε`, lower local scale pressure at `ε` bounds `localLowerPressure` from below. -/
theorem localLowerScalePressure_le_localLowerPressure (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    localLowerScalePressure f φ μ x ε ≤ localLowerPressure f φ μ x := by
  rw [localLowerPressure_def]
  exact le_iSup₂ (f := fun ε' (_ : ε' ∈ Set.Ioi (0 : ℝ)) ↦ localLowerScalePressure f φ μ x ε') ε hε

/-- For `0 < ε`, upper local scale pressure at `ε` bounds `localUpperPressure` from below. -/
theorem localUpperScalePressure_le_localUpperPressure (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    localUpperScalePressure f φ μ x ε ≤ localUpperPressure f φ μ x := by
  rw [localUpperPressure_def]
  exact le_iSup₂ (f := fun ε' (_ : ε' ∈ Set.Ioi (0 : ℝ)) ↦ localUpperScalePressure f φ μ x ε') ε hε

/-- `localLowerScalePressure f φ μ x ε` converges to `localLowerPressure f φ μ x` as `ε → 0⁺`. -/
theorem tendsto_localLowerScalePressure_nhdsGT (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) :
    Tendsto (localLowerScalePressure f φ μ x) (𝓝[>] 0) (𝓝 (localLowerPressure f φ μ x)) := by
  simpa only [sSup_image, localLowerPressure_def] using
    (localLowerScalePressure_anti_radius f φ μ x).tendsto_nhdsGT (0 : ℝ)

/-- `localUpperScalePressure f φ μ x ε` converges to `localUpperPressure f φ μ x` as `ε → 0⁺`. -/
theorem tendsto_localUpperScalePressure_nhdsGT (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) :
    Tendsto (localUpperScalePressure f φ μ x) (𝓝[>] 0) (𝓝 (localUpperPressure f φ μ x)) := by
  simpa only [sSup_image, localUpperPressure_def] using
    (localUpperScalePressure_anti_radius f φ μ x).tendsto_nhdsGT (0 : ℝ)

/-- Countable-scale representation of `localUpperPressure`. -/
theorem localUpperPressure_eq_iSup_nat (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    localUpperPressure f φ μ x =
      ⨆ k : ℕ, localUpperScalePressure f φ μ x (1 / ((k : ℝ) + 1)) := by
  rw [localUpperPressure_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup_le fun _ ↦ ?_)
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (localUpperScalePressure_anti_radius f φ μ x hk.le).trans
      (le_iSup (fun j : ℕ ↦ localUpperScalePressure f φ μ x (1 / ((j : ℝ) + 1))) k)
  · rw [← localUpperPressure_def]
    exact localUpperScalePressure_le_localUpperPressure f φ μ x (by positivity)

/-- Countable-scale representation of `localLowerPressure`. -/
theorem localLowerPressure_eq_iSup_nat (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    localLowerPressure f φ μ x =
      ⨆ k : ℕ, localLowerScalePressure f φ μ x (1 / ((k : ℝ) + 1)) := by
  rw [localLowerPressure_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup_le fun _ ↦ ?_)
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (localLowerScalePressure_anti_radius f φ μ x hk.le).trans
      (le_iSup (fun j : ℕ ↦ localLowerScalePressure f φ μ x (1 / ((j : ℝ) + 1))) k)
  · rw [← localLowerPressure_def]
    exact localLowerScalePressure_le_localLowerPressure f φ μ x (by positivity)

private lemma coe_iSup_Ioi_ennreal (g : ℝ → ℝ≥0∞) :
    ((⨆ ε ∈ Set.Ioi (0 : ℝ), g ε : ℝ≥0∞) : EReal) =
      ⨆ ε ∈ Set.Ioi (0 : ℝ), (g ε : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun ε hε ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup₂ (f := fun ε' _ ↦ g ε') ε hε))
  set L : EReal := ⨆ ε ∈ Set.Ioi (0 : ℝ), (g ε : EReal)
  have hL_nn : 0 ≤ L := (EReal.coe_ennreal_nonneg _).trans
    (le_iSup₂ (f := fun ε _ ↦ (g ε : EReal)) 1 zero_lt_one)
  rw [← EReal.coe_toENNReal hL_nn, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup₂_le fun ε hε ↦ ?_
  have hle := EReal.toENNReal_le_toENNReal (le_iSup₂ (f := fun ε' _ ↦ (g ε' : EReal)) ε hε)
  rwa [EReal.toENNReal_coe] at hle

/-- Zero-potential reduction for lower local scale pressure on probability spaces. -/
theorem localLowerScalePressure_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X → X) (x : X) (ε : ℝ) :
    localLowerScalePressure f 0 μ x ε = (brinKatokLowerScale μ f ε x : EReal) := by
  rw [localLowerScalePressure_def, coe_brinKatokLowerScale_eq_liminf_log_inv]
  refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
  simp [birkhoffSum]

/-- Zero-potential reduction for upper local scale pressure on probability spaces. -/
theorem localUpperScalePressure_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X → X) (x : X) (ε : ℝ) :
    localUpperScalePressure f 0 μ x ε = (brinKatokUpperScale μ f ε x : EReal) := by
  rw [localUpperScalePressure_def, coe_brinKatokUpperScale_eq_limsup_log_inv]
  refine limsup_congr (Eventually.of_forall fun n ↦ ?_)
  simp [birkhoffSum]

/-- At zero potential `φ = 0`, `localLowerPressure` coincides with `brinKatokLowerEntropy`. -/
@[simp, grind =]
theorem localLowerPressure_zero {μ : Measure X} [IsProbabilityMeasure μ] (f : X → X) (x : X) :
    localLowerPressure f 0 μ x = (brinKatokLowerEntropy μ f x : EReal) := by
  rw [localLowerPressure_def, brinKatokLowerEntropy_def, coe_iSup_Ioi_ennreal]
  simp_rw [localLowerScalePressure_zero]

/-- At zero potential `φ = 0`, `localUpperPressure` coincides with `brinKatokUpperEntropy`. -/
@[simp, grind =]
theorem localUpperPressure_zero {μ : Measure X} [IsProbabilityMeasure μ] (f : X → X) (x : X) :
    localUpperPressure f 0 μ x = (brinKatokUpperEntropy μ f x : EReal) := by
  rw [localUpperPressure_def, brinKatokUpperEntropy_def, coe_iSup_Ioi_ennreal]
  simp_rw [localUpperScalePressure_zero]

/-- At zero potential `φ = 0`, `localPressure` coincides with `brinKatokUpperEntropy`. -/
@[simp, grind =]
theorem localPressure_zero {μ : Measure X} [IsProbabilityMeasure μ] (f : X → X) (x : X) :
    localPressure f 0 μ x = (brinKatokUpperEntropy μ f x : EReal) := by
  rw [localPressure_def, localUpperPressure_zero]

/-- At zero potential `φ = 0`,
`HasLocalPressure f 0 μ x (h : EReal) ↔ HasLocalEntropy μ f x h`. -/
theorem hasLocalPressure_zero_iff {μ : Measure X} [IsProbabilityMeasure μ] (f : X → X) (x : X)
    (h : ℝ≥0∞) :
    HasLocalPressure f 0 μ x (h : EReal) ↔ HasLocalEntropy μ f x h := by
  simp [hasLocalPressure_iff, hasLocalEntropy_iff]

private lemma scalePressureTerm_eq_coe_real {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    {φ : X → ℝ} {x : X} {ε : ℝ} {n : ℕ} (hpos : 0 < μ (bowenBall f n x ε)) :
    scalePressureTerm f φ μ x ε n =
      (((-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ) : ℝ) :
        EReal) := by
  have hlog : ENNReal.log (μ (bowenBall f n x ε))⁻¹ =
      ((-Real.log (μ.real (bowenBall f n x ε)) : ℝ) : EReal) := by
    rw [ENNReal.log_pos_real (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
      (ENNReal.inv_ne_top.mpr hpos.ne'), ENNReal.toReal_inv, ← Measure.real_def, Real.log_inv]
  rw [scalePressureTerm, hlog, ← EReal.coe_add, ← EReal.coe_natCast, ← EReal.coe_div]

/-- `EReal` identification of `localLowerScalePressure` with
`liminf ((-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n)`. -/
theorem localLowerScalePressure_eq_liminf_real {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    {φ : X → ℝ} {x : X} {ε : ℝ} (hpos : ∀ n : ℕ, 0 < μ (bowenBall f n x ε)) :
    localLowerScalePressure f φ μ x ε =
      liminf (fun n : ℕ ↦
        (((-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ) : ℝ) :
          EReal)) atTop := by
  rw [localLowerScalePressure_def]
  exact liminf_congr (Eventually.of_forall fun n ↦ scalePressureTerm_eq_coe_real (hpos n))

/-- `EReal` identification of `localUpperScalePressure` with
`limsup ((-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n)`. -/
theorem localUpperScalePressure_eq_limsup_real {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    {φ : X → ℝ} {x : X} {ε : ℝ} (hpos : ∀ n : ℕ, 0 < μ (bowenBall f n x ε)) :
    localUpperScalePressure f φ μ x ε =
      limsup (fun n : ℕ ↦
        (((-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ) : ℝ) :
          EReal)) atTop := by
  rw [localUpperScalePressure_def]
  exact limsup_congr (Eventually.of_forall fun n ↦ scalePressureTerm_eq_coe_real (hpos n))

/-- `EReal` scale-limit form of `HasLocalPressure`:
`liminf_{n → ∞} ((-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n) → p` as `ε → 0⁺`. -/
theorem HasLocalPressure.tendsto_coe_liminf_neg_log_add_birkhoffSum_div {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {p : EReal}
    (hp : HasLocalPressure f φ μ x p)
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    Tendsto (fun ε : ℝ ↦
        liminf (fun n : ℕ ↦
          (((-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ) : ℝ) :
            EReal)) atTop) (𝓝[>] 0) (𝓝 p) :=
  (hp.1 ▸ tendsto_localLowerScalePressure_nhdsGT f φ μ x).congr'
    (eventually_nhdsWithin_of_forall fun _ hε ↦ localLowerScalePressure_eq_liminf_real
      fun n ↦ hpos n hε)

/-- `EReal` scale-limit form of `HasLocalPressure`:
`limsup_{n → ∞} ((-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n) → p` as `ε → 0⁺`. -/
theorem HasLocalPressure.tendsto_coe_limsup_neg_log_add_birkhoffSum_div {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {p : EReal}
    (hp : HasLocalPressure f φ μ x p)
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    Tendsto (fun ε : ℝ ↦
        limsup (fun n : ℕ ↦
          (((-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ) : ℝ) :
            EReal)) atTop) (𝓝[>] 0) (𝓝 p) :=
  (hp.2 ▸ tendsto_localUpperScalePressure_nhdsGT f φ μ x).congr'
    (eventually_nhdsWithin_of_forall fun _ hε ↦ localUpperScalePressure_eq_limsup_real
      fun n ↦ hpos n hε)

private lemma real_liminf_eq_of_coe_liminf {u : ℕ → ℝ} {c : ℝ}
    (hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) u)
    (hlim : liminf (fun n : ℕ ↦ (u n : EReal)) atTop = (c : EReal)) :
    liminf u atTop = c := by
  have hcob_ge : atTop.IsCoboundedUnder (· ≥ ·) u := by
    have hlt : liminf (fun n : ℕ ↦ (u n : EReal)) atTop < ((c + 1 : ℝ) : EReal) :=
      hlim ▸ EReal.coe_lt_coe_iff.mpr (lt_add_one c)
    refine ⟨c + 1, fun a ha ↦ ?_⟩
    obtain ⟨_, h1, h2⟩ := ((eventually_map.mp ha).and_frequently
      (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt)).exists
    exact h1.trans (EReal.coe_lt_coe_iff.mp h2).le
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
    (le_of_forall_lt fun r hr ↦ ?_)
  · have hgt : liminf (fun n : ℕ ↦ (u n : EReal)) atTop < (r : EReal) :=
      hlim ▸ EReal.coe_lt_coe_iff.mpr hr
    exact liminf_le_of_frequently_le ((frequently_lt_of_liminf_lt (by isBoundedDefault) hgt).mono
      fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le) hbdd_ge
  · have hlt : (((r + c) / 2 : ℝ) : EReal) < liminf (fun n : ℕ ↦ (u n : EReal)) atTop :=
      hlim ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
    have hle := le_liminf_of_le hcob_ge
      ((eventually_lt_of_lt_liminf hlt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)
    linarith

private lemma real_limsup_eq_of_coe_limsup {u : ℕ → ℝ} {c : ℝ}
    (hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) u)
    (hlim : limsup (fun n : ℕ ↦ (u n : EReal)) atTop = (c : EReal)) :
    limsup u atTop = c := by
  obtain ⟨m, hm⟩ := hbdd_ge
  have hcob_le : atTop.IsCoboundedUnder (· ≤ ·) u := ⟨m, fun a ha ↦ by
    obtain ⟨n, h1, h2⟩ := ((eventually_map.mp hm).and (eventually_map.mp ha)).exists
    exact h1.trans h2⟩
  have hlt1 : limsup (fun n : ℕ ↦ (u n : EReal)) atTop < ((c + 1 : ℝ) : EReal) :=
    hlim ▸ EReal.coe_lt_coe_iff.mpr (lt_add_one c)
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) u := ⟨c + 1, eventually_map.mpr
    ((eventually_lt_of_limsup_lt hlt1).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
    (le_of_forall_lt fun r hr ↦ ?_)
  · have hgt : limsup (fun n : ℕ ↦ (u n : EReal)) atTop < (r : EReal) :=
      hlim ▸ EReal.coe_lt_coe_iff.mpr hr
    exact limsup_le_of_le hcob_le
      ((eventually_lt_of_limsup_lt hgt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)
  · have hlt : (((r + c) / 2 : ℝ) : EReal) < limsup (fun n : ℕ ↦ (u n : EReal)) atTop :=
      hlim ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
    have hle := le_limsup_of_frequently_le ((frequently_lt_of_lt_limsup (by isBoundedDefault)
      hlt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le) hbdd_le
    linarith

/-- Genuine real-valued scale-limit form of `HasLocalPressure` for finite `p : ℝ`:
for small `ε > 0`, the real sequence `n ↦ (-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n` is bounded both
above and below on `atTop`, and its real `liminf` converges to `p` as `ε → 0⁺`. -/
theorem HasLocalPressure.tendsto_liminf_neg_log_add_birkhoffSum_div {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {p : ℝ}
    (hp : HasLocalPressure f φ μ x (p : EReal))
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      atTop.IsBoundedUnder (· ≥ ·)
        (fun n : ℕ ↦ (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) ∧
      atTop.IsBoundedUnder (· ≤ ·)
        (fun n : ℕ ↦ (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ))) ∧
    Tendsto (fun ε : ℝ ↦
      liminf (fun n : ℕ ↦
        (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
      (𝓝[>] 0) (𝓝 p) := by
  let u : ℝ → ℕ → ℝ := fun ε n ↦
    (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)
  have ht_low := hp.1 ▸ tendsto_localLowerScalePressure_nhdsGT f φ μ x
  have ht_up := hp.2 ▸ tendsto_localUpperScalePressure_nhdsGT f φ μ x
  have hev_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((p - 1 : ℝ) : EReal) < localLowerScalePressure f φ μ x ε :=
    ht_low.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      localUpperScalePressure f φ μ x ε < ((p + 1 : ℝ) : EReal) :=
    ht_up.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hev_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      atTop.IsBoundedUnder (· ≥ ·) (u ε) ∧ atTop.IsBoundedUnder (· ≤ ·) (u ε) := by
    filter_upwards [hev_pos, hev_gt, hev_lt] with ε hε hgt hlt
    rw [localLowerScalePressure_eq_liminf_real (fun n ↦ hpos n hε)] at hgt
    rw [localUpperScalePressure_eq_limsup_real (fun n ↦ hpos n hε)] at hlt
    exact ⟨⟨p - 1, eventually_map.mpr ((eventually_lt_of_lt_liminf hgt).mono fun _ hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le)⟩,
      ⟨p + 1, eventually_map.mpr ((eventually_lt_of_limsup_lt hlt).mono fun _ hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le)⟩⟩
  refine ⟨hev_bdd, ?_⟩
  have htoReal : Tendsto (fun ε : ℝ ↦ (localLowerScalePressure f φ μ x ε).toReal)
      (𝓝[>] 0) (𝓝 p) := by
    simpa [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal (EReal.coe_ne_top p) (EReal.coe_ne_bot p)).comp ht_low
  refine htoReal.congr' ?_
  filter_upwards [hev_pos, hev_gt, hev_lt, hev_bdd] with ε hε hgt hlt hbdd
  have hle_up := (localLowerScalePressure_le_upper f φ μ x ε).trans_lt hlt
  have hne_bot : localLowerScalePressure f φ μ x ε ≠ ⊥ :=
    ((EReal.bot_lt_coe (p - 1)).trans hgt).ne'
  have hcoe : ((localLowerScalePressure f φ μ x ε).toReal : EReal) =
      localLowerScalePressure f φ μ x ε :=
    EReal.coe_toReal (hle_up.trans (EReal.coe_lt_top _)).ne hne_bot
  exact (real_liminf_eq_of_coe_liminf hbdd.1
    ((localLowerScalePressure_eq_liminf_real (fun n ↦ hpos n hε)).symm.trans hcoe.symm)).symm

/-- Genuine real-valued scale-limit form of `HasLocalPressure` for finite `p : ℝ`:
the real `limsup` of `n ↦ (-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n` converges to `p` as `ε → 0⁺`. -/
theorem HasLocalPressure.tendsto_limsup_neg_log_add_birkhoffSum_div {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {p : ℝ}
    (hp : HasLocalPressure f φ μ x (p : EReal))
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    Tendsto (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
      (𝓝[>] 0) (𝓝 p) := by
  let u : ℝ → ℕ → ℝ := fun ε n ↦
    (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)
  have ht_low := hp.1 ▸ tendsto_localLowerScalePressure_nhdsGT f φ μ x
  have ht_up := hp.2 ▸ tendsto_localUpperScalePressure_nhdsGT f φ μ x
  have hev_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((p - 1 : ℝ) : EReal) < localLowerScalePressure f φ μ x ε :=
    ht_low.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      localUpperScalePressure f φ μ x ε < ((p + 1 : ℝ) : EReal) :=
    ht_up.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have htoReal : Tendsto (fun ε : ℝ ↦ (localUpperScalePressure f φ μ x ε).toReal)
      (𝓝[>] 0) (𝓝 p) := by
    simpa [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal (EReal.coe_ne_top p) (EReal.coe_ne_bot p)).comp ht_up
  refine htoReal.congr' ?_
  filter_upwards [hev_pos, hev_gt, hev_lt] with ε hε hgt hlt
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) (u ε) := by
    have hgt' := hgt
    rw [localLowerScalePressure_eq_liminf_real (fun n ↦ hpos n hε)] at hgt'
    exact ⟨p - 1, eventually_map.mpr ((eventually_lt_of_lt_liminf hgt').mono fun _ hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le)⟩
  have hgt_up := hgt.trans_le (localLowerScalePressure_le_upper f φ μ x ε)
  have hne_bot : localUpperScalePressure f φ μ x ε ≠ ⊥ :=
    ((EReal.bot_lt_coe (p - 1)).trans hgt_up).ne'
  have hcoe : ((localUpperScalePressure f φ μ x ε).toReal : EReal) =
      localUpperScalePressure f φ μ x ε :=
    EReal.coe_toReal (hlt.trans (EReal.coe_lt_top _)).ne hne_bot
  exact (real_limsup_eq_of_coe_limsup hbdd_ge
    ((localUpperScalePressure_eq_limsup_real (fun n ↦ hpos n hε)).symm.trans hcoe.symm)).symm

end ScaleAPI

/-! ### Section 3: Additive Birkhoff Splitting and Borel Measurability -/

section BirkhoffSplitAndMeasurability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ereal_add_coe_div_nat {a : EReal} (ha : 0 ≤ a) (b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (a + (b : EReal)) / (n : EReal) = a / (n : EReal) + ((b / (n : ℝ) : ℝ) : EReal) := by
  have hn_pos : (0 : EReal) < (n : EReal) := Nat.cast_pos'.mpr hn
  have hn_top : (n : EReal) ≠ ⊤ := EReal.natCast_ne_top n
  cases a with
  | bot => exact absurd ha (not_le_of_gt EReal.bot_lt_zero)
  | top =>
    rw [EReal.top_add_coe, EReal.top_div_of_pos_ne_top hn_pos hn_top, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_div,
      ← EReal.coe_add, add_div]

private lemma liminf_add_tendsto_coe {u : ℕ → EReal} {v : ℕ → ℝ} {c : ℝ}
    (hv : Tendsto v atTop (𝓝 c)) :
    liminf (fun n ↦ u n + (v n : EReal)) atTop = liminf u atTop + (c : EReal) := by
  have hv_er : Tendsto (fun n ↦ (v n : EReal)) atTop (𝓝 (c : EReal)) :=
    (continuous_coe_real_ereal.tendsto c).comp hv
  have hv_inf : liminf (fun n ↦ (v n : EReal)) atTop = (c : EReal) := hv_er.liminf_eq
  have hv_sup : limsup (fun n ↦ (v n : EReal)) atTop = (c : EReal) := hv_er.limsup_eq
  refine le_antisymm ?_ ?_
  · have hswap : (fun n ↦ u n + (v n : EReal)) = (fun n ↦ (v n : EReal) + u n) :=
      funext fun n ↦ add_comm _ _
    rw [hswap]
    have hle : liminf (fun n ↦ (v n : EReal) + u n) atTop ≤
        limsup (fun n ↦ (v n : EReal)) atTop + liminf u atTop :=
      EReal.liminf_add_le
        (Or.inl (hv_sup ▸ EReal.coe_ne_bot c)) (Or.inl (hv_sup ▸ EReal.coe_ne_top c))
    rwa [hv_sup, add_comm] at hle
  · have hle : liminf u atTop + liminf (fun n ↦ (v n : EReal)) atTop ≤
        liminf (fun n ↦ u n + (v n : EReal)) atTop := EReal.le_liminf_add
    rwa [hv_inf] at hle

private lemma limsup_add_tendsto_coe {u : ℕ → EReal} {v : ℕ → ℝ} {c : ℝ}
    (hv : Tendsto v atTop (𝓝 c)) :
    limsup (fun n ↦ u n + (v n : EReal)) atTop = limsup u atTop + (c : EReal) := by
  have hv_er : Tendsto (fun n ↦ (v n : EReal)) atTop (𝓝 (c : EReal)) :=
    (continuous_coe_real_ereal.tendsto c).comp hv
  have hv_inf : liminf (fun n ↦ (v n : EReal)) atTop = (c : EReal) := hv_er.liminf_eq
  have hv_sup : limsup (fun n ↦ (v n : EReal)) atTop = (c : EReal) := hv_er.limsup_eq
  refine le_antisymm ?_ ?_
  · have hle : limsup (fun n ↦ u n + (v n : EReal)) atTop ≤
        limsup u atTop + limsup (fun n ↦ (v n : EReal)) atTop :=
      EReal.limsup_add_le
        (Or.inr (hv_sup ▸ EReal.coe_ne_top c)) (Or.inr (hv_sup ▸ EReal.coe_ne_bot c))
    rwa [hv_sup] at hle
  · have hle : limsup u atTop + liminf (fun n ↦ (v n : EReal)) atTop ≤
        limsup (fun n ↦ u n + (v n : EReal)) atTop := EReal.le_limsup_add
    rwa [hv_inf] at hle

/-- When the Birkhoff averages `(1 / n) S_n^f φ(x)` converge to `c : ℝ`, lower local scale
pressure splits as `brinKatokLowerScale μ f ε x + c`. -/
theorem localLowerScalePressure_eq_brinKatokLowerScale_add_of_tendsto {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 c)) (ε : ℝ) :
    localLowerScalePressure f φ μ x ε =
      (brinKatokLowerScale μ f ε x : EReal) + (c : EReal) := by
  have hcongr : scalePressureTerm f φ μ x ε =ᶠ[atTop] fun n ↦
      ENNReal.log (μ (bowenBall f n x ε))⁻¹ / (n : EReal) +
        ((birkhoffAverage ℝ f φ n x : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have ha : 0 ≤ ENNReal.log (μ (bowenBall f n x ε))⁻¹ :=
        ENNReal.zero_le_log_iff.mpr (ENNReal.one_le_inv.mpr
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ))
      rw [scalePressureTerm, ereal_add_coe_div_nat ha _ hn]
      congr 2
      rw [birkhoffAverage, smul_eq_mul, div_eq_inv_mul]
  rw [localLowerScalePressure_def]
  change liminf (scalePressureTerm f φ μ x ε) atTop = _
  rw [liminf_congr hcongr, liminf_add_tendsto_coe hc,
    coe_brinKatokLowerScale_eq_liminf_log_inv f ε x]

/-- When the Birkhoff averages `(1 / n) S_n^f φ(x)` converge to `c : ℝ`, upper local scale
pressure splits as `brinKatokUpperScale μ f ε x + c`. -/
theorem localUpperScalePressure_eq_brinKatokUpperScale_add_of_tendsto {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 c)) (ε : ℝ) :
    localUpperScalePressure f φ μ x ε =
      (brinKatokUpperScale μ f ε x : EReal) + (c : EReal) := by
  have hcongr : scalePressureTerm f φ μ x ε =ᶠ[atTop] fun n ↦
      ENNReal.log (μ (bowenBall f n x ε))⁻¹ / (n : EReal) +
        ((birkhoffAverage ℝ f φ n x : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have ha : 0 ≤ ENNReal.log (μ (bowenBall f n x ε))⁻¹ :=
        ENNReal.zero_le_log_iff.mpr (ENNReal.one_le_inv.mpr
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ))
      rw [scalePressureTerm, ereal_add_coe_div_nat ha _ hn]
      congr 2
      rw [birkhoffAverage, smul_eq_mul, div_eq_inv_mul]
  rw [localUpperScalePressure_def]
  change limsup (scalePressureTerm f φ μ x ε) atTop = _
  rw [limsup_congr hcongr, limsup_add_tendsto_coe hc,
    coe_brinKatokUpperScale_eq_limsup_log_inv f ε x]

private lemma iSup_Ioi_ereal_add_const (g : ℝ → EReal) (c : ℝ) :
    ⨆ ε ∈ Set.Ioi (0 : ℝ), (g ε + (c : EReal)) =
      (⨆ ε ∈ Set.Ioi (0 : ℝ), g ε) + (c : EReal) := by
  set L : EReal := ⨆ ε ∈ Set.Ioi (0 : ℝ), (g ε + (c : EReal))
  refine le_antisymm (iSup₂_le fun ε hε ↦ add_le_add
    (le_iSup₂ (f := fun ε' _ ↦ g ε') ε hε) le_rfl) ?_
  have hcancel : ∀ a : EReal, (a + (c : EReal)) + ((-c : ℝ) : EReal) = a := fun a ↦ by
    cases a <;> [simp; (norm_cast; ring); simp]
  have hle_sub : (⨆ ε ∈ Set.Ioi (0 : ℝ), g ε) ≤ L + ((-c : ℝ) : EReal) :=
    iSup₂_le fun ε hε ↦ by
      have h1 := add_le_add (le_iSup₂ (f := fun ε' _ ↦ g ε' + (c : EReal)) ε hε) le_rfl
        (c := ((-c : ℝ) : EReal)) (d := ((-c : ℝ) : EReal))
      rwa [hcancel] at h1
  have h2 := add_le_add hle_sub le_rfl (c := (c : EReal)) (d := (c : EReal))
  rwa [show (L + ((-c : ℝ) : EReal)) + (c : EReal) = L by
    cases L <;> [simp; (norm_cast; ring); simp]] at h2

/-- When the Birkhoff averages `(1 / n) S_n^f φ(x)` converge to `c : ℝ`,
`localLowerPressure f φ μ x = brinKatokLowerEntropy μ f x + c`. -/
theorem localLowerPressure_eq_brinKatokLowerEntropy_add_of_tendsto {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 c)) :
    localLowerPressure f φ μ x = (brinKatokLowerEntropy μ f x : EReal) + (c : EReal) := by
  rw [localLowerPressure_def, brinKatokLowerEntropy_def, coe_iSup_Ioi_ennreal]
  simp_rw [localLowerScalePressure_eq_brinKatokLowerScale_add_of_tendsto hc]
  exact iSup_Ioi_ereal_add_const _ c

/-- When the Birkhoff averages `(1 / n) S_n^f φ(x)` converge to `c : ℝ`,
`localUpperPressure f φ μ x = brinKatokUpperEntropy μ f x + c`. -/
theorem localUpperPressure_eq_brinKatokUpperEntropy_add_of_tendsto {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} {φ : X → ℝ} {x : X} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 c)) :
    localUpperPressure f φ μ x = (brinKatokUpperEntropy μ f x : EReal) + (c : EReal) := by
  rw [localUpperPressure_def, brinKatokUpperEntropy_def, coe_iSup_Ioi_ennreal]
  simp_rw [localUpperScalePressure_eq_brinKatokUpperScale_add_of_tendsto hc]
  exact iSup_Ioi_ereal_add_const _ c

section Measurability

variable [SecondCountableTopology X] [OpensMeasurableSpace X]

omit [PseudoMetricSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
private lemma measurable_birkhoffSum {f : X → X} {φ : X → ℝ} (hf : Measurable f)
    (hφ : Measurable φ) (n : ℕ) : Measurable (birkhoffSum f φ n) := by
  change Measurable fun x ↦ ∑ k ∈ Finset.range n, φ (f^[k] x)
  exact Finset.measurable_sum _ fun k _ ↦ hφ.comp (hf.iterate k)

/-- Measurability of `x ↦ localUpperScalePressure f φ μ x ε`. -/
theorem measurable_localUpperScalePressure {μ : Measure X} [SFinite μ] {f : X → X} {φ : X → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) (ε : ℝ) :
    Measurable fun x : X ↦ localUpperScalePressure f φ μ x ε := by
  simp_rw [localUpperScalePressure_def]
  refine Measurable.limsup fun n ↦
    (EReal.monotone_div_right_of_nonneg n.cast_nonneg').measurable.comp
      ((continuous_inv.measurable.comp (measurable_measure_bowenBall hf n ε)).ennreal_log.add
        (continuous_coe_real_ereal.measurable.comp (measurable_birkhoffSum hf hφ n)))

/-- Measurability of `x ↦ localLowerScalePressure f φ μ x ε`. -/
theorem measurable_localLowerScalePressure {μ : Measure X} [SFinite μ] {f : X → X} {φ : X → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) (ε : ℝ) :
    Measurable fun x : X ↦ localLowerScalePressure f φ μ x ε := by
  simp_rw [localLowerScalePressure_def]
  refine Measurable.liminf fun n ↦
    (EReal.monotone_div_right_of_nonneg n.cast_nonneg').measurable.comp
      ((continuous_inv.measurable.comp (measurable_measure_bowenBall hf n ε)).ennreal_log.add
        (continuous_coe_real_ereal.measurable.comp (measurable_birkhoffSum hf hφ n)))

/-- Measurability of `x ↦ localUpperPressure f φ μ x`. -/
theorem measurable_localUpperPressure {μ : Measure X} [SFinite μ] {f : X → X} {φ : X → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) :
    Measurable fun x : X ↦ localUpperPressure f φ μ x := by
  rw [show (fun x ↦ localUpperPressure f φ μ x) =
      fun x ↦ ⨆ k : ℕ, localUpperScalePressure f φ μ x (1 / ((k : ℝ) + 1)) from
    funext fun x ↦ localUpperPressure_eq_iSup_nat f φ μ x]
  exact Measurable.iSup fun k ↦ measurable_localUpperScalePressure hf hφ _

/-- Measurability of `x ↦ localLowerPressure f φ μ x`. -/
theorem measurable_localLowerPressure {μ : Measure X} [SFinite μ] {f : X → X} {φ : X → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) :
    Measurable fun x : X ↦ localLowerPressure f φ μ x := by
  rw [show (fun x ↦ localLowerPressure f φ μ x) =
      fun x ↦ ⨆ k : ℕ, localLowerScalePressure f φ μ x (1 / ((k : ℝ) + 1)) from
    funext fun x ↦ localLowerPressure_eq_iSup_nat f φ μ x]
  exact Measurable.iSup fun k ↦ measurable_localLowerScalePressure hf hφ _

/-- Measurability of `x ↦ localPressure f φ μ x`. -/
theorem measurable_localPressure {μ : Measure X} [SFinite μ] {f : X → X} {φ : X → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) :
    Measurable fun x : X ↦ localPressure f φ μ x := by
  simp_rw [localPressure_def]
  exact measurable_localUpperPressure hf hφ

end Measurability

end BirkhoffSplitAndMeasurability

end Papers.arxiv_1901_07198
