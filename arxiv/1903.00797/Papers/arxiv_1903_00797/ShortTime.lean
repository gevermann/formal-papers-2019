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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_1903_00797.Defs

/-!
# Short-Time Existence and Uniqueness of Characteristic Curves (`arXiv:1903.00797`, Section 3.2)

Develops the short-time contraction mapping theory for nonlocal hyperbolic conservation laws with
finite Borel measure initial data on `[0, 1)` and boundary influx data on `(0, T]` from Section 3.2
of Gong and Kawski (`arXiv:1903.00797`): relocation of positive-coordinate atoms (`relocateAtoms`),
Tonelli–Fubini bounded-diameter slice contraction on `omegaCurveSet`, the reusable restart step
(`existsUnique_shortTime_step`) and short-time theorem (`existsUnique_shortTime_charCurve`), and a
disproof under standard Lean axioms (`not_exists_literal_eq2contract`) of the literal
outer-variable integrand typo.

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Relocated large-atom measure and diffuse tail bounds**: `relocateAtoms`,
  `relocateAtoms_toMeasure`, `stateMass_relocateAtoms`, `firstLargeExitDist`,
  `firstLargeExitDist_def`, `firstLargeExitDist_pos`, `firstLargeExitDist_le_one`,
  `firstLargeExitDist_le_one_sub`, `exists_mem_of_firstLargeExitDist_lt_one`,
  `remainingMass_relocateAtoms_eq`, `relocateAtoms_tail_eq`,
  `relocateAtoms_tail_le_atomicPart_add_diffusePart`, `diffusePart_tail_le_of_stepBound`.
- **Fubini slice contraction on `omegaCurveSet`**: `omegaCurveSet_anti_left`,
  `charIntegralOp_mem_omegaCurveSet_of_vmin_le`, `mapsTo_charIntegralOp_omegaCurveSet_of_vmin_le`,
  `abs_charIntegralOp_sub_le`, `dist_charIntegralOp_le`, `contractingWith_charIntegralOp`,
  `existsUnique_fixedPoint_charIntegralOp`.
- **Short-time characteristic curves**: `IsShortTimeCharCurve`, `isShortTimeCharCurve_iff`,
  `isShortTimeCharCurve_def`, `IsVelocityLaw.isShortTimeCharCurve_iff_charIntegralOp_eq`,
  `IsShortTimeCharCurve.mem_omegaCurveSet`, `existsUnique_shortTime_step`,
  `existsUnique_shortTime_charCurve_of_stepBound`, `existsUnique_shortTime_charCurve`.
- **Formalization note 1 counterexample**: `erratum1InitialMeasure`,
  `erratum1InitialMeasure_toMeasure`, `stateMass_erratum1InitialMeasure`,
  `hasZeroSingularContinuousPart_erratum1InitialMeasure`, `not_exists_literal_eq2contract`,
  `exists_counterexample_literal_eq2contract`.

## Source correspondence

`JGMK-Dec24.tex` (Section 3.2, lines 652–1103):
- Equations (3.5) and (3.6) (lines 717–741, 866–883, 1065–1087): `relocateAtoms`,
  `firstLargeExitDist`, `remainingMass_relocateAtoms_eq`, `relocateAtoms_tail_eq`,
  `diffusePart_tail_le_of_stepBound`.
- Equation (3.7) and Lemma 3.3 / equation (3.8) contraction proof (lines 884–1092):
  `charIntegralOp_mem_omegaCurveSet_of_vmin_le`, `abs_charIntegralOp_sub_le`,
  `dist_charIntegralOp_le`, `contractingWith_charIntegralOp`,
  `existsUnique_fixedPoint_charIntegralOp`.
- Equation (3.11) (with corrected `1 - ξ(s)` cutoff) and Theorem 3.4 (lines 801–828, 1094–1102):
  `IsShortTimeCharCurve`, `existsUnique_shortTime_step`,
  `existsUnique_shortTime_charCurve_of_stepBound`, `existsUnique_shortTime_charCurve`.

## Implementation notes

See `README.md` (`## Formalization Notes`, Note 1) for the literal integrand cutoff typo
`1 - ξ(t)` in equation (3.11) (line 810), its counterexample (`erratum1InitialMeasure`,
`not_exists_literal_eq2contract`, `exists_counterexample_literal_eq2contract`), and the repaired
formulation `IsShortTimeCharCurve` proved in `existsUnique_shortTime_charCurve_of_stepBound` and
`existsUnique_shortTime_charCurve`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Relocated large-atom measure and diffuse tail bound -/

section RelocateAtoms

/-- Modified initial state measure relocating all positive-coordinate points in `A` to `0`. -/
def relocateAtoms (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (A : Finset (Ico (0 : ℝ) 1)) :
    FiniteMeasure (Ico (0 : ℝ) 1) :=
  let Apos := A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x
  ⟨(ρ₀ : Measure (Ico (0 : ℝ) 1)).restrict (↑Apos : Set (Ico (0 : ℝ) 1))ᶜ +
      ((ρ₀ : Measure (Ico (0 : ℝ) 1)) (↑Apos : Set (Ico (0 : ℝ) 1))) •
        Measure.dirac ⟨0, left_mem_Ico.mpr zero_lt_one⟩,
    ⟨by simp only [add_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
          mul_one]
        exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩⟩

/-- Underlying `Measure` of `relocateAtoms ρ₀ A`. -/
theorem relocateAtoms_toMeasure (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (A : Finset (Ico (0 : ℝ) 1)) :
    (relocateAtoms ρ₀ A : Measure (Ico (0 : ℝ) 1)) =
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).restrict
        (↑(A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x) : Set (Ico (0 : ℝ) 1))ᶜ +
      ((ρ₀ : Measure (Ico (0 : ℝ) 1))
        (↑(A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x) : Set (Ico (0 : ℝ) 1))) •
        Measure.dirac ⟨0, left_mem_Ico.mpr zero_lt_one⟩ := rfl

/-- Relocating positive-coordinate atoms to `0` preserves total state mass. -/
@[simp, grind =]
theorem stateMass_relocateAtoms (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (A : Finset (Ico (0 : ℝ) 1)) :
    stateMass (relocateAtoms ρ₀ A) = stateMass ρ₀ := by
  let Apos := A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x
  rw [stateMass_def, stateMass_def, measureReal_def, measureReal_def, relocateAtoms_toMeasure]
  congr 1
  simp only [add_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    add_comm]
  exact measure_add_measure_compl (Finset.measurableSet Apos)

/-- Distance `min_{x ∈ A, x > 0} (1 - x)` from the rightmost positive atom in `A` to `x = 1`,
defaulting to `1` when `A` contains no strictly positive points. -/
def firstLargeExitDist (A : Finset (Ico (0 : ℝ) 1)) : ℝ :=
  if h : (A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x).Nonempty then
    (A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x).inf' h fun x ↦ 1 - (x : ℝ)
  else 1

theorem firstLargeExitDist_def (A : Finset (Ico (0 : ℝ) 1)) :
    firstLargeExitDist A =
      if h : (A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x).Nonempty then
        (A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x).inf' h fun x ↦ 1 - (x : ℝ)
      else 1 := rfl

/-- The first exit distance `firstLargeExitDist A` is strictly positive. -/
theorem firstLargeExitDist_pos (A : Finset (Ico (0 : ℝ) 1)) : 0 < firstLargeExitDist A := by
  rw [firstLargeExitDist_def]; split_ifs with h
  · exact (Finset.lt_inf'_iff _).mpr fun x _ ↦ by linarith [x.2.2]
  · exact zero_lt_one

/-- The first exit distance `firstLargeExitDist A` never exceeds `1`. -/
theorem firstLargeExitDist_le_one (A : Finset (Ico (0 : ℝ) 1)) : firstLargeExitDist A ≤ 1 := by
  rw [firstLargeExitDist_def]; split_ifs with h
  · rcases h with ⟨x, hx⟩; exact (Finset.inf'_le _ hx).trans (by linarith [x.2.1])
  · exact le_rfl

/-- Every positive-coordinate point `x ∈ A` has exit distance `1 - x ≥ firstLargeExitDist A`. -/
theorem firstLargeExitDist_le_one_sub {A : Finset (Ico (0 : ℝ) 1)} {x : Ico (0 : ℝ) 1}
    (hx : x ∈ A) (hx0 : (0 : ℝ) < x) : firstLargeExitDist A ≤ 1 - (x : ℝ) := by
  have hx' : x ∈ A.filter fun z : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < z := Finset.mem_filter.mpr ⟨hx, hx0⟩
  rw [firstLargeExitDist_def, dite_eq_left ⟨x, hx'⟩]; exact Finset.inf'_le _ hx'

/-- When `firstLargeExitDist A < 1`, some strictly positive `x ∈ A` attains `1 - x`. -/
theorem exists_mem_of_firstLargeExitDist_lt_one {A : Finset (Ico (0 : ℝ) 1)}
    (h : firstLargeExitDist A < 1) :
    ∃ x ∈ A, (0 : ℝ) < x ∧ 1 - (x : ℝ) = firstLargeExitDist A := by
  rw [firstLargeExitDist_def] at h; split_ifs at h with hne
  · obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' hne fun z : Ico (0 : ℝ) 1 ↦ 1 - (z : ℝ)
    rcases Finset.mem_filter.mp hx with ⟨hxA, hx0⟩
    exact ⟨x, hxA, hx0, by rw [firstLargeExitDist_def, dite_eq_left hne, heq]⟩
  · exact absurd h (lt_irrefl 1)

/-- For `y < firstLargeExitDist A`, `relocateAtoms ρ₀ A` and `ρ₀` assign equal mass to
`[0, 1 - y)`. -/
theorem remainingMass_relocateAtoms_eq (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    {A : Finset (Ico (0 : ℝ) 1)} {y : ℝ} (hy : y < firstLargeExitDist A) :
    remainingMass (relocateAtoms ρ₀ A) (1 - y) = remainingMass ρ₀ (1 - y) := by
  let Apos := A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x
  let S : Set (Ico (0 : ℝ) 1) := {z | (z : ℝ) < 1 - y}
  have hS : MeasurableSet S := measurableSet_Iio.preimage measurable_subtype_coe
  have hz₀ : (⟨0, left_mem_Ico.mpr zero_lt_one⟩ : Ico (0 : ℝ) 1) ∈ S := by
    change (0 : ℝ) < 1 - y; linarith [firstLargeExitDist_le_one A]
  have hsub : (↑Apos : Set (Ico (0 : ℝ) 1)) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxA, hx0⟩
    change (x : ℝ) < 1 - y; linarith [firstLargeExitDist_le_one_sub hxA hx0]
  have hinter : (ρ₀ : Measure (Ico (0 : ℝ) 1)) (↑Apos : Set _) = (ρ₀ : Measure _) (S ∩ ↑Apos) := by
    rw [inter_eq_right.mpr hsub]
  rw [remainingMass_def, remainingMass_def, measureReal_def, measureReal_def,
    relocateAtoms_toMeasure]; congr 1
  rw [add_apply, Measure.restrict_apply hS, smul_apply, Measure.dirac_apply' _ hS,
    indicator_of_mem hz₀, Pi.one_apply, smul_eq_mul, mul_one, hinter, add_comm]
  exact measure_inter_add_sdiff S (Finset.measurableSet Apos)

/-- For `Δ < 1`, `(relocateAtoms ρ₀ A).real [1 - Δ, 1)` equals `ρ₀.real ([1 - Δ, 1) \ A)`. -/
theorem relocateAtoms_tail_eq (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (A : Finset (Ico (0 : ℝ) 1))
    {Δ : ℝ} (hΔ : Δ < 1) :
    (relocateAtoms ρ₀ A : Measure (Ico (0 : ℝ) 1)).real {x | 1 - Δ ≤ (x : ℝ)} =
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x | 1 - Δ ≤ (x : ℝ) ∧ x ∉ A} := by
  let Apos := A.filter fun x : Ico (0 : ℝ) 1 ↦ (0 : ℝ) < x
  let T : Set (Ico (0 : ℝ) 1) := {x | 1 - Δ ≤ (x : ℝ)}
  have hT : MeasurableSet T := measurableSet_Ici.preimage measurable_subtype_coe
  have hz₀ : (⟨0, left_mem_Ico.mpr zero_lt_one⟩ : Ico (0 : ℝ) 1) ∉ T := by
    change ¬ (1 - Δ ≤ (0 : ℝ)); linarith
  have hinter : T ∩ (↑Apos : Set (Ico (0 : ℝ) 1))ᶜ =
      {x : Ico (0 : ℝ) 1 | 1 - Δ ≤ (x : ℝ) ∧ x ∉ A} := by
    ext x; simp only [T, Apos, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, Finset.mem_coe,
      Finset.mem_filter, not_and]
    exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun hxA ↦ hx₂ hxA (by linarith)⟩,
      fun ⟨hx₁, hxA⟩ ↦ ⟨hx₁, fun h _ ↦ hxA h⟩⟩
  rw [measureReal_def, measureReal_def, relocateAtoms_toMeasure]; congr 1
  rw [add_apply, Measure.restrict_apply hT, smul_apply, Measure.dirac_apply' _ hT,
    indicator_of_notMem hz₀, smul_zero, add_zero, hinter]

/-- Upper bound on the `[1 - Δ, 1)` tail mass of `relocateAtoms ρ₀ A` by the residual atomic mass
outside `A` plus the `[1 - Δ, 1)` tail mass of `(ρ₀ : Measure _).diffusePart`. -/
theorem relocateAtoms_tail_le_atomicPart_add_diffusePart (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (A : Finset (Ico (0 : ℝ) 1)) {Δ : ℝ} (hΔ : Δ < 1) :
    (relocateAtoms ρ₀ A : Measure (Ico (0 : ℝ) 1)).real {x | 1 - Δ ≤ (x : ℝ)} ≤
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).atomicPart.real (↑A : Set (Ico (0 : ℝ) 1))ᶜ +
        (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | 1 - Δ ≤ (x : ℝ)} := by
  let m : Measure (Ico (0 : ℝ) 1) := (ρ₀ : Measure (Ico (0 : ℝ) 1))
  let S : Set (Ico (0 : ℝ) 1) := {x | 1 - Δ ≤ (x : ℝ) ∧ x ∉ A}
  rw [relocateAtoms_tail_eq ρ₀ A hΔ, show m.real S = m.atomicPart.real S + m.diffusePart.real S by
    rw [← measureReal_add_apply, Measure.atomicPart_add_diffusePart m]]
  exact add_le_add (measureReal_mono fun _ hx ↦ hx.2) (measureReal_mono fun _ hx ↦ hx.1)

/-- If `(ρ₀ : Measure _).diffusePart` assigns mass `< ε` to every closed subinterval of length
`< t₀₀`, then for any `0 < Δ ≤ t₀₀` its tail mass on `[1 - Δ, 1)` is bounded by `ε`. -/
theorem diffusePart_tail_le_of_stepBound {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {Δ t₀₀ ε : ℝ}
    (h0Δ : 0 < Δ) (hΔ : Δ ≤ t₀₀)
    (hmod : ∀ u v : ℝ, u ≤ v → v - u < t₀₀ →
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | (x : ℝ) ∈ Icc u v} < ε) :
    (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | 1 - Δ ≤ (x : ℝ)} ≤ ε := by
  let m : Measure (Ico (0 : ℝ) 1) := (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart
  let S : ℕ → Set (Ico (0 : ℝ) 1) :=
    fun n ↦ {x | (x : ℝ) ∈ Icc (1 - Δ) (1 - Δ / ((n : ℝ) + 2))}
  have hmono : Monotone S := fun i j hij _ hx ↦ by
    have hij' : ((i : ℝ) + 2) ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    exact ⟨hx.1, hx.2.trans (by linarith [div_le_div_of_nonneg_left h0Δ.le (by positivity) hij'])⟩
  have hiUnion : (⋃ n : ℕ, S n) = {x : Ico (0 : ℝ) 1 | 1 - Δ ≤ (x : ℝ)} := by
    ext x; simp only [S, mem_iUnion, mem_ofPred_eq, mem_Icc]
    refine ⟨fun ⟨_, hx₁, _⟩ ↦ hx₁, fun hx₁ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (Δ / (1 - (x : ℝ)))
    have hlt : Δ / ((n : ℝ) + 2) < 1 - (x : ℝ) := (div_lt_iff₀ (by positivity)).mpr <| by
      simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr x.2.2)).mp
        (by linarith : Δ / (1 - (x : ℝ)) < (n : ℝ) + 2)
    exact ⟨n, hx₁, by linarith⟩
  have htend : Tendsto (fun n ↦ m.real (S n)) atTop (𝓝 (m.real (⋃ n, S n))) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top m _)).comp (tendsto_measure_iUnion_atTop hmono)
  rw [← hiUnion]
  refine le_of_tendsto' htend fun n ↦ le_of_lt (hmod _ _ ?_ ?_)
  · linarith [div_le_self h0Δ.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)]
  · linarith [div_pos h0Δ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]

end RelocateAtoms

/-! ### 2. Fubini slice contraction on `omegaCurveSet vMin Δ` -/

section Contraction

/-- Decreasing the lower slope bound `vMin` enlarges `omegaCurveSet vMin Δ`. -/
theorem omegaCurveSet_anti_left {v₁ v₂ Δ : ℝ} (hv : v₁ ≤ v₂) :
    omegaCurveSet v₂ Δ ⊆ omegaCurveSet v₁ Δ := fun _ hη ↦
  ⟨hη.1, hη.2.1, fun s t hlt ↦ ⟨hv.trans (hη.2.2 s t hlt).1, (hη.2.2 s t hlt).2⟩⟩

/-- Under an admissible velocity law, `charIntegralOp` maps every curve on `[0, Δ]` into
`omegaCurveSet vMin Δ` for any lower bound `vMin ≤ α(1 + stateMass ρ₀ + influxMass μ)`. -/
theorem charIntegralOp_mem_omegaCurveSet_of_vmin_le {T L vMin Δ : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} (hvMin : vMin ≤ α (1 + stateMass ρ₀ + influxMass μ))
    (h0Δ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) (η : C(Icc (0 : ℝ) Δ, ℝ)) :
    charIntegralOp α ρ₀ μ Δ h0Δ η ∈ omegaCurveSet vMin Δ :=
  omegaCurveSet_anti_left (by rwa [vmin_def]) (charIntegralOp_mem_omegaCurveSet hα h0Δ hΔ₁ η)

/-- Self-map property of `charIntegralOp` on `omegaCurveSet vMin Δ` whenever
`vMin ≤ α(1 + stateMass ρ₀ + influxMass μ)` and `0 ≤ Δ ≤ 1`. -/
theorem mapsTo_charIntegralOp_omegaCurveSet_of_vmin_le {T L vMin Δ : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} (hvMin : vMin ≤ α (1 + stateMass ρ₀ + influxMass μ))
    (h0Δ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    MapsTo (charIntegralOp α ρ₀ μ Δ h0Δ) (omegaCurveSet vMin Δ) (omegaCurveSet vMin Δ) :=
  fun η _ ↦ charIntegralOp_mem_omegaCurveSet_of_vmin_le hα hvMin h0Δ hΔ₁ η

private lemma apply_le_coe_of_mem_omegaCurveSet {vMin Δ : ℝ} (hv : 0 ≤ vMin) (h0Δ : 0 ≤ Δ)
    {η : C(Icc (0 : ℝ) Δ, ℝ)} (hη : η ∈ omegaCurveSet vMin Δ) (t : Icc (0 : ℝ) Δ) :
    η t ≤ (t : ℝ) := by
  have hlip := (lipschitzWith_of_mem_omegaCurveSet hv hη).dist_le_mul t ⟨0, left_mem_Icc.mpr h0Δ⟩
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, (mem_omegaCurveSet_iff.mp hη).2.1 h0Δ, sub_zero,
    abs_of_nonneg ((mem_omegaCurveSet_iff.mp hη).1 t).1, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg t.2.1] at hlip

private lemma intervalIntegrable_charIntegrand' {T : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0))
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) {Δ : ℝ}
    (h0Δ : 0 ≤ Δ) (η : C(Icc (0 : ℝ) Δ, ℝ)) (a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ α (remainingMass ρ₀ (1 - IccExtend h0Δ η s) + cumulativeInflux μ s)) volume a b := by
  let w : ℝ → ℝ := fun s ↦ remainingMass ρ₀ (1 - IccExtend h0Δ η s) + cumulativeInflux μ s
  have hw_mem (s : ℝ) : w s ∈ Icc 0 (stateMass ρ₀ + influxMass μ) :=
    ⟨add_nonneg (remainingMass_nonneg _ _) (cumulativeInflux_nonneg _ _),
      add_le_add (remainingMass_le_stateMass _ _) (cumulativeInflux_le_influxMass _ _)⟩
  have hw_meas : Measurable w :=
    ((measurable_remainingMass ρ₀).comp
      (measurable_const.sub (η.IccExtend h0Δ).continuous.measurable)).add
      (measurable_cumulativeInflux μ)
  have hcomp_meas : Measurable fun s ↦ α (w s) :=
    (continuousOn_iff_continuous_domRestrict.mp hα).measurable.comp
      (hw_meas.subtype_mk (h := fun s ↦ (hw_mem s).1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα.mono Icc_subset_Ici_self)
  exact intervalIntegrable_iff.mpr <| Integrable.mono'
    (integrableOn_const (C := C) (hs := by rw [uIoc]; exact measure_Ioc_lt_top.ne))
    hcomp_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ hC (w s) (hw_mem s))

private lemma abs_remainingMass_sub_eq (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (a b : ℝ) :
    |remainingMass ρ₀ (1 - a) - remainingMass ρ₀ (1 - b)| =
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).real
        {x : Ico (0 : ℝ) 1 | min a b < 1 - (x : ℝ) ∧ 1 - (x : ℝ) ≤ max a b} := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, min_comm, max_comm]; exact this b a (le_of_not_ge hab)
  rw [min_eq_left hab, max_eq_right hab]
  have hsub_le : 1 - b ≤ 1 - a := sub_le_sub_left hab 1
  have hsdiff := measureReal_sdiff (μ := (ρ₀ : Measure (Ico (0 : ℝ) 1)))
    (s₁ := {x | (x : ℝ) < 1 - a}) (s₂ := {x | (x : ℝ) < 1 - b})
    (fun _ hx ↦ lt_of_lt_of_le hx hsub_le) (measurableSet_Iio.preimage measurable_subtype_coe)
  rw [abs_of_nonneg (sub_nonneg.mpr (remainingMass_mono ρ₀ hsub_le)), remainingMass_def,
    remainingMass_def, ← hsdiff]
  congr 1; ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Pointwise Fubini–Tonelli difference estimate on `omegaCurveSet vMin Δ`: at each `t ∈ [0, Δ]`,
`|F(η₁)(t) - F(η₂)(t)|` is bounded by `(L / vMin) * ρ₀([1 - max(η₁(t), η₂(t)), 1)) * dist η₁ η₂`. -/
theorem abs_charIntegralOp_sub_le {T L vMin Δ : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (hv : 0 < vMin) (h0Δ : 0 ≤ Δ) {η₁ η₂ : C(Icc (0 : ℝ) Δ, ℝ)}
    (hη₁ : η₁ ∈ omegaCurveSet vMin Δ) (hη₂ : η₂ ∈ omegaCurveSet vMin Δ) (t : Icc (0 : ℝ) Δ) :
    |charIntegralOp α ρ₀ μ Δ h0Δ η₁ t - charIntegralOp α ρ₀ μ Δ h0Δ η₂ t| ≤
      (L / vMin) * (ρ₀ : Measure (Ico (0 : ℝ) 1)).real
        {x | 1 - (η₁ ⊔ η₂) t ≤ (x : ℝ)} * dist η₁ η₂ := by
  let g₁ : ℝ → ℝ := fun s ↦ α (remainingMass ρ₀ (1 - IccExtend h0Δ η₁ s) + cumulativeInflux μ s)
  let g₂ : ℝ → ℝ := fun s ↦ α (remainingMass ρ₀ (1 - IccExtend h0Δ η₂ s) + cumulativeInflux μ s)
  have hint₁ := intervalIntegrable_charIntegrand' hα.continuousOn ρ₀ μ h0Δ η₁ 0 t
  have hint₂ := intervalIntegrable_charIntegrand' hα.continuousOn ρ₀ μ h0Δ η₂ 0 t
  let sliceMass : ℝ → ℝ := fun s ↦ (ρ₀ : Measure (Ico (0 : ℝ) 1)).real
    {x | IccExtend h0Δ (η₁ ⊓ η₂) s < 1 - (x : ℝ) ∧ 1 - (x : ℝ) ≤ IccExtend h0Δ (η₁ ⊔ η₂) s}
  have hslice_eq (s : ℝ) : sliceMass s =
      |remainingMass ρ₀ (1 - IccExtend h0Δ η₁ s) - remainingMass ρ₀ (1 - IccExtend h0Δ η₂ s)| :=
    (abs_remainingMass_sub_eq ρ₀ (IccExtend h0Δ η₁ s) (IccExtend h0Δ η₂ s)).symm
  have hslice_meas : Measurable sliceMass := by
    rw [funext hslice_eq]
    exact continuous_abs.measurable.comp
      (((measurable_remainingMass ρ₀).comp
        (measurable_const.sub (η₁.IccExtend h0Δ).continuous.measurable)).sub
        ((measurable_remainingMass ρ₀).comp
          (measurable_const.sub (η₂.IccExtend h0Δ).continuous.measurable)))
  have hslice_int : IntegrableOn sliceMass (Icc (0 : ℝ) t) volume :=
    Integrable.mono' (integrableOn_const (C := stateMass ρ₀) (hs := measure_Icc_lt_top.ne))
      hslice_meas.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _))
  have hstep1 : |charIntegralOp α ρ₀ μ Δ h0Δ η₁ t - charIntegralOp α ρ₀ μ Δ h0Δ η₂ t| ≤
      L * ∫ s in Icc (0 : ℝ) t, sliceMass s := by
    rw [hα.charIntegralOp_apply, hα.charIntegralOp_apply,
      ← intervalIntegral.integral_sub hint₁ hint₂]
    refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans ?_
    have hmono : ∫ s in (0 : ℝ)..(t : ℝ), |g₁ s - g₂ s| ≤
        ∫ s in (0 : ℝ)..(t : ℝ), L * sliceMass s := by
      refine intervalIntegral.integral_mono_on t.2.1 (hint₁.sub hint₂).abs
        ((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr (hslice_int.const_mul L))
        fun s _ ↦ ?_
      have hlip := hα.abs_sub_le
        (add_nonneg (remainingMass_nonneg ρ₀ (1 - IccExtend h0Δ η₁ s))
          (cumulativeInflux_nonneg μ s))
        (add_nonneg (remainingMass_nonneg ρ₀ (1 - IccExtend h0Δ η₂ s))
          (cumulativeInflux_nonneg μ s))
      rwa [add_sub_add_right_eq_sub, ← hslice_eq] at hlip
    exact hmono.trans_eq (by
      rw [intervalIntegral.integral_of_le t.2.1, ← integral_Icc_eq_integral_Ioc,
        integral_const_mul])
  let E : Set (ℝ × Ico (0 : ℝ) 1) :=
    {p | p.1 ∈ Icc (0 : ℝ) t ∧ IccExtend h0Δ (η₁ ⊓ η₂) p.1 < 1 - (p.2 : ℝ) ∧
      1 - (p.2 : ℝ) ≤ IccExtend h0Δ (η₁ ⊔ η₂) p.1}
  have hE_meas : MeasurableSet E := by
    have hc_x : Continuous fun p : ℝ × Ico (0 : ℝ) 1 ↦ 1 - (p.2 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    have hc_inf : Continuous fun p : ℝ × Ico (0 : ℝ) 1 ↦ IccExtend h0Δ (η₁ ⊓ η₂) p.1 :=
      ((η₁ ⊓ η₂).IccExtend h0Δ).continuous.comp continuous_fst
    have hc_sup : Continuous fun p : ℝ × Ico (0 : ℝ) 1 ↦ IccExtend h0Δ (η₁ ⊔ η₂) p.1 :=
      ((η₁ ⊔ η₂).IccExtend h0Δ).continuous.comp continuous_fst
    exact (measurableSet_Icc.preimage measurable_fst).inter
      ((isOpen_lt hc_inf hc_x).measurableSet.inter (isClosed_le hc_x hc_sup).measurableSet)
  let tailT : Set (Ico (0 : ℝ) 1) := {x | 1 - (η₁ ⊔ η₂) t ≤ (x : ℝ)}
  have hswap : ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, sliceMass s) ≤
      ENNReal.ofReal (dist η₁ η₂ / vMin) * (ρ₀ : Measure (Ico (0 : ℝ) 1)) tailT := by
    let F : ℝ → Ico (0 : ℝ) 1 → ℝ≥0∞ :=
      fun s x ↦ E.indicator (1 : ℝ × Ico (0 : ℝ) 1 → ℝ≥0∞) (s, x)
    have hofReal : ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, sliceMass s) =
        ∫⁻ s, ∫⁻ x, F s x ∂(ρ₀ : Measure (Ico (0 : ℝ) 1)) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hslice_int (ae_of_all _ fun _ ↦ measureReal_nonneg),
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Icc (0 : ℝ) t
      · rw [indicator_of_mem hs, ofReal_measureReal]
        let As : Set (Ico (0 : ℝ) 1) := {x |
          IccExtend h0Δ (η₁ ⊓ η₂) s < 1 - (x : ℝ) ∧ 1 - (x : ℝ) ≤ IccExtend h0Δ (η₁ ⊔ η₂) s}
        have hAs_meas : MeasurableSet As := by
          rw [show As = (fun x : Ico (0 : ℝ) 1 ↦ (s, x)) ⁻¹' E by
            ext x; exact ⟨fun hx ↦ ⟨hs, hx⟩, fun hx ↦ hx.2⟩]
          exact hE_meas.preimage (measurable_const.prodMk measurable_id)
        rw [← lintegral_indicator_one hAs_meas]
        refine lintegral_congr fun x ↦ ?_; dsimp only [F]
        by_cases hx : x ∈ As
        · rw [indicator_of_mem hx, indicator_of_mem (⟨hs, hx⟩ : (s, x) ∈ E)]; rfl
        · rw [indicator_of_notMem hx, indicator_of_notMem (fun h : (s, x) ∈ E ↦ hx h.2)]
      · rw [indicator_of_notMem hs]; symm
        exact (lintegral_congr fun x ↦
          indicator_of_notMem (fun h : (s, x) ∈ E ↦ hs h.1) _).trans lintegral_zero
    have hF_meas : AEMeasurable (uncurry F) (volume.prod (ρ₀ : Measure (Ico (0 : ℝ) 1))) :=
      (measurable_const.indicator hE_meas).aemeasurable
    rw [hofReal, lintegral_lintegral_swap hF_meas]
    have hslice_bound (x : Ico (0 : ℝ) 1) : (∫⁻ s, F s x ∂volume) ≤
        tailT.indicator (fun _ ↦ ENNReal.ofReal (dist η₁ η₂ / vMin)) x := by
      let Sx : Set ℝ := {s | (s, x) ∈ E}
      have hSx_meas : MeasurableSet Sx := hE_meas.preimage (measurable_id.prodMk measurable_const)
      change (∫⁻ s, Sx.indicator 1 s ∂volume) ≤ _
      rw [lintegral_indicator_one hSx_meas]
      rcases Sx.eq_empty_or_nonempty with hemp | ⟨s₀, hs₀⟩
      · rw [hemp, measure_empty]; exact zero_le
      · have hs₀Δ : s₀ ∈ Icc (0 : ℝ) Δ := ⟨hs₀.1.1, hs₀.1.2.trans t.2.2⟩
        have hxt : x ∈ tailT := by
          have hle_t : (⟨s₀, hs₀Δ⟩ : Icc (0 : ℝ) Δ) ≤ t := hs₀.1.2
          have hsup₀ : 1 - (x : ℝ) ≤ (η₁ ⊔ η₂) ⟨s₀, hs₀Δ⟩ := by
            simpa [IccExtend_of_mem h0Δ (η₁ ⊔ η₂) hs₀Δ] using hs₀.2.2
          change 1 - (η₁ ⊔ η₂) t ≤ (x : ℝ)
          linarith [monotone_of_mem_omegaCurveSet hv.le (sup_mem_omegaCurveSet hη₁ hη₂) hle_t]
        rw [indicator_of_mem hxt]
        have hsub_Icc : Sx ⊆ Icc (sInf Sx) (sInf Sx + dist η₁ η₂ / vMin) := fun s₂ hs₂ ↦ by
          refine ⟨csInf_le ⟨0, fun s hs ↦ hs.1.1⟩ hs₂, ?_⟩
          suffices hs₂_sub : s₂ - dist η₁ η₂ / vMin ≤ sInf Sx by linarith
          refine le_csInf ⟨s₀, hs₀⟩ fun s₁ hs₁ ↦ ?_
          rcases le_total s₂ s₁ with hle | hle
          · linarith [div_nonneg (dist_nonneg (x := η₁) (y := η₂)) hv.le]
          · let u₁ : Icc (0 : ℝ) Δ := ⟨s₁, hs₁.1.1, hs₁.1.2.trans t.2.2⟩
            let u₂ : Icc (0 : ℝ) Δ := ⟨s₂, hs₂.1.1, hs₂.1.2.trans t.2.2⟩
            have hinf_mem := inf_mem_omegaCurveSet hη₁ hη₂
            have hbilip := mul_dist_le_dist_of_mem_omegaCurveSet hv.le hinf_mem u₁ u₂
            rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
              Real.dist_eq, abs_sub_comm, abs_of_nonneg
                (sub_nonneg.mpr (monotone_of_mem_omegaCurveSet hv.le hinf_mem hle))] at hbilip
            have h₂_lt : (η₁ ⊓ η₂) u₂ < 1 - (x : ℝ) := by
              simpa [u₂, IccExtend_of_mem h0Δ (η₁ ⊓ η₂) u₂.2] using hs₂.2.1
            have h₁_le : 1 - (x : ℝ) ≤ (η₁ ⊔ η₂) u₁ := by
              simpa [u₁, IccExtend_of_mem h0Δ (η₁ ⊔ η₂) u₁.2] using hs₁.2.2
            have hmax_sub_min : (η₁ ⊔ η₂) u₁ - (η₁ ⊓ η₂) u₁ ≤ dist η₁ η₂ := by
              have hdiff : max (η₁ u₁) (η₂ u₁) - min (η₁ u₁) (η₂ u₁) = |η₁ u₁ - η₂ u₁| := by
                rcases le_total (η₁ u₁) (η₂ u₁) with h | h
                · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
                · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
              exact hdiff.trans_le (Real.dist_eq (η₁ u₁) (η₂ u₁) ▸
                ContinuousMap.dist_apply_le_dist u₁)
            have hdiv_le : s₂ - s₁ ≤ dist η₁ η₂ / vMin := (le_div_iff₀ hv).mpr (by linarith)
            linarith
        exact (measure_mono hsub_Icc).trans_eq (by rw [Real.volume_Icc, add_sub_cancel_left])
    exact (lintegral_mono hslice_bound).trans_eq
      (lintegral_indicator_const (measurableSet_Ici.preimage measurable_subtype_coe) _)
  have hint_nonneg : 0 ≤ ∫ s in Icc (0 : ℝ) t, sliceMass s :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ measureReal_nonneg
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hswap
  rw [ENNReal.toReal_ofReal hint_nonneg, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg dist_nonneg hv.le), ← measureReal_def] at hto
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hto hα.pos_lip.le).trans_eq (by ring))

/-- Uniform supremum-metric estimate on `omegaCurveSet vMin Δ`:
`dist (F η₁) (F η₂) ≤ (L / vMin) * ρ₀([1 - Δ, 1)) * dist η₁ η₂`. -/
theorem dist_charIntegralOp_le {T L vMin Δ : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (hv : 0 < vMin) (h0Δ : 0 ≤ Δ) {η₁ η₂ : C(Icc (0 : ℝ) Δ, ℝ)}
    (hη₁ : η₁ ∈ omegaCurveSet vMin Δ) (hη₂ : η₂ ∈ omegaCurveSet vMin Δ) :
    dist (charIntegralOp α ρ₀ μ Δ h0Δ η₁) (charIntegralOp α ρ₀ μ Δ h0Δ η₂) ≤
      (L / vMin) * (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x | 1 - Δ ≤ (x : ℝ)} * dist η₁ η₂ := by
  have hC : 0 ≤ (L / vMin) * (ρ₀ : Measure (Ico (0 : ℝ) 1)).real
      {x | 1 - Δ ≤ (x : ℝ)} * dist η₁ η₂ :=
    mul_nonneg (mul_nonneg (div_nonneg hα.pos_lip.le hv.le) measureReal_nonneg) dist_nonneg
  refine (ContinuousMap.dist_le hC).mpr fun t ↦ ?_
  rw [Real.dist_eq]
  have hsup_le_Δ : (η₁ ⊔ η₂) t ≤ Δ :=
    (apply_le_coe_of_mem_omegaCurveSet hv.le h0Δ (sup_mem_omegaCurveSet hη₁ hη₂) t).trans t.2.2
  have htail_mono : (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x | 1 - (η₁ ⊔ η₂) t ≤ (x : ℝ)} ≤
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x | 1 - Δ ≤ (x : ℝ)} :=
    measureReal_mono fun x hx ↦ by
      change 1 - Δ ≤ (x : ℝ); linarith [show 1 - (η₁ ⊔ η₂) t ≤ x from hx]
  exact (abs_charIntegralOp_sub_le hα ρ₀ μ hv h0Δ hη₁ hη₂ t).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htail_mono (div_nonneg hα.pos_lip.le hv.le)) dist_nonneg

/-- When `ρ₀([1 - Δ, 1)) ≤ vMin / (2 * L)`, `charIntegralOp` restricts to a `(1 / 2)`-contraction
on `omegaCurveSet vMin Δ`. -/
theorem contractingWith_charIntegralOp {T L vMin Δ : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    (hv : 0 < vMin) (hvMin : vMin ≤ α (1 + stateMass ρ₀ + influxMass μ))
    (h0Δ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1)
    (htail : (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x | 1 - Δ ≤ (x : ℝ)} ≤ vMin / (2 * L)) :
    ContractingWith (1 / 2)
      ((mapsTo_charIntegralOp_omegaCurveSet_of_vmin_le hα hvMin h0Δ hΔ₁).restrict
        (charIntegralOp α ρ₀ μ Δ h0Δ) (omegaCurveSet vMin Δ) (omegaCurveSet vMin Δ)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_⟩
  have hL : 0 < L := hα.pos_lip
  have hprod : (L / vMin) * (vMin / (2 * L)) = (1 / 2 : ℝ) := by field_simp
  change dist (charIntegralOp α ρ₀ μ Δ h0Δ η₁.1) (charIntegralOp α ρ₀ μ Δ h0Δ η₂.1) ≤
    ((1 / 2 : ℝ≥0) : ℝ) * dist η₁.1 η₂.1
  push_cast
  exact (dist_charIntegralOp_le hα ρ₀ μ hv h0Δ η₁.2 η₂.2).trans
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htail (div_nonneg hL.le hv.le)) dist_nonneg).trans_eq
      (by rw [hprod]))

/-- Under `ρ₀([1 - Δ, 1)) ≤ vMin / (2 * L)`, `charIntegralOp` admits a unique fixed point in
`C(Icc 0 Δ, ℝ)`, and that fixed point belongs to `omegaCurveSet vMin Δ`. -/
theorem existsUnique_fixedPoint_charIntegralOp {T L vMin Δ : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    (hv : 0 < vMin) (hvMin : vMin ≤ α (1 + stateMass ρ₀ + influxMass μ))
    (h0Δ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1)
    (htail : (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x | 1 - Δ ≤ (x : ℝ)} ≤ vMin / (2 * L)) :
    ∃ η : C(Icc (0 : ℝ) Δ, ℝ), η ∈ omegaCurveSet vMin Δ ∧ charIntegralOp α ρ₀ μ Δ h0Δ η = η ∧
      ∀ ζ : C(Icc (0 : ℝ) Δ, ℝ), charIntegralOp α ρ₀ μ Δ h0Δ ζ = ζ → ζ = η := by
  have hv₁ : vMin ≤ 1 :=
    hvMin.trans (hα.le_one (by linarith [stateMass_nonneg ρ₀, influxMass_nonneg μ]))
  have hne : Nonempty (omegaCurveSet vMin Δ) := (omegaCurveSet_nonempty hv₁ hΔ₁).to_subtype
  let f := (mapsTo_charIntegralOp_omegaCurveSet_of_vmin_le hα hvMin h0Δ hΔ₁).restrict
    (charIntegralOp α ρ₀ μ Δ h0Δ) (omegaCurveSet vMin Δ) (omegaCurveSet vMin Δ)
  have hcontr := contractingWith_charIntegralOp hα hv hvMin h0Δ hΔ₁ htail
  let η₀ : omegaCurveSet vMin Δ := ContractingWith.fixedPoint f hcontr
  refine ⟨η₀.1, η₀.2, congrArg Subtype.val hcontr.fixedPoint_isFixedPt, fun ζ hζ ↦ ?_⟩
  have hζ_mem : ζ ∈ omegaCurveSet vMin Δ :=
    hζ ▸ charIntegralOp_mem_omegaCurveSet_of_vmin_le hα hvMin h0Δ hΔ₁ ζ
  have hζ_fix : f ⟨ζ, hζ_mem⟩ = ⟨ζ, hζ_mem⟩ := Subtype.ext hζ
  exact congrArg Subtype.val (hcontr.fixedPoint_unique hζ_fix)

end Contraction

/-! ### 3. Reusable short-time step and local characteristic curve theorem -/

section ShortTimeStep

/-- Integral-equation predicate for a short-time characteristic curve `ξ : [0, τ] → ℝ` driven by
initial state `ρ₀` and boundary influx `μ`:
`ξ(t) = ∫ s in 0..t, α(ρ₀([0, 1 - ξ(s))) + μ((0, s]))` for all `t ∈ [0, τ]`. -/
def IsShortTimeCharCurve (α : ℝ → ℝ) {T : ℝ} (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (τ : ℝ) (h0τ : 0 ≤ τ)
    (ξ : C(Icc (0 : ℝ) τ, ℝ)) : Prop :=
  ∀ t : Icc (0 : ℝ) τ, ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
    α (remainingMass ρ₀ (1 - IccExtend h0τ ξ s) + cumulativeInflux μ s)

@[simp, grind =]
theorem isShortTimeCharCurve_iff (α : ℝ → ℝ) {T : ℝ} (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (τ : ℝ) (h0τ : 0 ≤ τ) (ξ : C(Icc (0 : ℝ) τ, ℝ)) :
    IsShortTimeCharCurve α ρ₀ μ τ h0τ ξ ↔ ∀ t : Icc (0 : ℝ) τ, ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
      α (remainingMass ρ₀ (1 - IccExtend h0τ ξ s) + cumulativeInflux μ s) := Iff.rfl

theorem isShortTimeCharCurve_def (α : ℝ → ℝ) {T : ℝ} (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (τ : ℝ) (h0τ : 0 ≤ τ) (ξ : C(Icc (0 : ℝ) τ, ℝ)) :
    IsShortTimeCharCurve α ρ₀ μ τ h0τ ξ = (∀ t : Icc (0 : ℝ) τ, ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
      α (remainingMass ρ₀ (1 - IccExtend h0τ ξ s) + cumulativeInflux μ s)) := rfl

/-- Under `IsVelocityLaw α L`, `IsShortTimeCharCurve` is equivalent to being a fixed point of
`charIntegralOp`. -/
theorem IsVelocityLaw.isShortTimeCharCurve_iff_charIntegralOp_eq {T L : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (τ : ℝ) (h0τ : 0 ≤ τ) (ξ : C(Icc (0 : ℝ) τ, ℝ)) :
    IsShortTimeCharCurve α ρ₀ μ τ h0τ ξ ↔ charIntegralOp α ρ₀ μ τ h0τ ξ = ξ := by
  rw [isShortTimeCharCurve_iff, ContinuousMap.ext_iff]
  exact forall_congr' fun t ↦ by rw [hα.charIntegralOp_apply, eq_comm]

/-- Every short-time characteristic curve on `[0, τ]` with `τ ≤ 1` belongs to
`omegaCurveSet (vmin α ρ₀ μ) τ`. -/
theorem IsShortTimeCharCurve.mem_omegaCurveSet {T L τ : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {h0τ : 0 ≤ τ} {ξ : C(Icc (0 : ℝ) τ, ℝ)} (hξ : IsShortTimeCharCurve α ρ₀ μ τ h0τ ξ)
    (hτ₁ : τ ≤ 1) : ξ ∈ omegaCurveSet (vmin α ρ₀ μ) τ :=
  ((hα.isShortTimeCharCurve_iff_charIntegralOp_eq ρ₀ μ τ h0τ ξ).mp hξ) ▸
    charIntegralOp_mem_omegaCurveSet hα h0τ hτ₁ ξ

private def restrictIccCurve {σ τ : ℝ} (hστ : σ ≤ τ) (ξ : C(Icc (0 : ℝ) τ, ℝ)) :
    C(Icc (0 : ℝ) σ, ℝ) :=
  ξ.comp ⟨Set.inclusion (Icc_subset_Icc_right hστ), continuous_inclusion _⟩

private lemma restrictIccCurve_apply {σ τ : ℝ} (hστ : σ ≤ τ) (ξ : C(Icc (0 : ℝ) τ, ℝ))
    (t : Icc (0 : ℝ) σ) : restrictIccCurve hστ ξ t = ξ ⟨t.1, t.2.1, t.2.2.trans hστ⟩ := rfl

private lemma restrictIccCurve_mem_omegaCurveSet {vMin σ τ : ℝ} (hστ : σ ≤ τ)
    {ξ : C(Icc (0 : ℝ) τ, ℝ)} (hξ : ξ ∈ omegaCurveSet vMin τ) :
    restrictIccCurve hστ ξ ∈ omegaCurveSet vMin σ :=
  ⟨fun t ↦ hξ.1 ⟨t.1, t.2.1, t.2.2.trans hστ⟩, fun h0σ ↦ hξ.2.1 (h0σ.trans hστ),
    fun s t hlt ↦ hξ.2.2 ⟨s.1, s.2.1, s.2.2.trans hστ⟩ ⟨t.1, t.2.1, t.2.2.trans hστ⟩ hlt⟩

private lemma isShortTimeCharCurve_restrict {T τ σ : ℝ} {α : ℝ → ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {h0τ : 0 ≤ τ} {ξ : C(Icc (0 : ℝ) τ, ℝ)} (hξ : IsShortTimeCharCurve α ρ₀ μ τ h0τ ξ)
    (h0σ : 0 ≤ σ) (hστ : σ ≤ τ) :
    IsShortTimeCharCurve α ρ₀ μ σ h0σ (restrictIccCurve hστ ξ) := fun t ↦ by
  rw [restrictIccCurve_apply, hξ ⟨t.1, t.2.1, t.2.2.trans hστ⟩]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.2.1] at hs
  have hsσ : s ∈ Icc (0 : ℝ) σ := ⟨hs.1, hs.2.trans t.2.2⟩
  rw [IccExtend_of_mem h0τ ξ ⟨hs.1, hsσ.2.trans hστ⟩,
    IccExtend_of_mem h0σ (restrictIccCurve hστ ξ) hsσ, restrictIccCurve_apply]

private lemma exists_Icc_apply_eq {b : ℝ} (h0b : 0 ≤ b) (f : C(Icc (0 : ℝ) b, ℝ)) (y : ℝ)
    (hy₀ : f ⟨0, left_mem_Icc.mpr h0b⟩ ≤ y) (hy₁ : y ≤ f ⟨b, right_mem_Icc.mpr h0b⟩) :
    ∃ s : Icc (0 : ℝ) b, f s = y := by
  have hivt := intermediate_value_Icc h0b (f.IccExtend h0b).continuous.continuousOn
  rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem h0b f (left_mem_Icc.mpr h0b),
    IccExtend_of_mem h0b f (right_mem_Icc.mpr h0b)] at hivt
  obtain ⟨s, hs, heq⟩ := hivt ⟨hy₀, hy₁⟩
  exact ⟨⟨s, hs⟩, by simpa [IccExtend_of_mem h0b f hs] using heq⟩

private lemma isShortTimeCharCurve_relocateAtoms_iff_of_end_le {T τ : ℝ} {α : ℝ → ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {A : Finset (Ico (0 : ℝ) 1)} {h0τ : 0 ≤ τ} {ξ : C(Icc (0 : ℝ) τ, ℝ)} (hξ_strict : StrictMono ξ)
    (hend : ξ ⟨τ, right_mem_Icc.mpr h0τ⟩ ≤ firstLargeExitDist A) :
    IsShortTimeCharCurve α (relocateAtoms ρ₀ A) μ τ h0τ ξ ↔
      IsShortTimeCharCurve α ρ₀ μ τ h0τ ξ := by
  have hcongr (t : Icc (0 : ℝ) τ) :
      ∫ s in (0 : ℝ)..(t : ℝ),
        α (remainingMass (relocateAtoms ρ₀ A) (1 - IccExtend h0τ ξ s) + cumulativeInflux μ s) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        α (remainingMass ρ₀ (1 - IccExtend h0τ ξ s) + cumulativeInflux μ s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ)] with s hs_ne hs_mem
    rw [uIoc_of_le t.2.1] at hs_mem
    have hs_lt : s < τ := lt_of_le_of_ne (hs_mem.2.trans t.2.2) hs_ne
    have hsτ : s ∈ Icc (0 : ℝ) τ := ⟨hs_mem.1.le, hs_lt.le⟩
    have hlt_end : ξ ⟨s, hsτ⟩ < firstLargeExitDist A :=
      (hξ_strict (Subtype.mk_lt_mk.mpr hs_lt : (⟨s, hsτ⟩ : Icc (0 : ℝ) τ) <
        ⟨τ, right_mem_Icc.mpr h0τ⟩)).trans_le hend
    rw [IccExtend_of_mem h0τ ξ hsτ, remainingMass_relocateAtoms_eq ρ₀ hlt_end]
  simp only [isShortTimeCharCurve_iff, hcongr]

/-- Reusable short-time step for the characteristic ODE with relocated large atoms `A`, velocity
lower bound `vMin`, and step horizon `Δ ∈ (0, 1)`: constructs `τ ∈ (0, Δ]` and `ξ : [0, τ] → [0, 1)`
in `omegaCurveSet vMin τ` solving `IsShortTimeCharCurve` with large-atom exit dichotomy and strong
uniqueness on every subinterval `[0, σ] ⊆ [0, τ]`. -/
theorem existsUnique_shortTime_step {T L vMin Δ : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (A : Finset (Ico (0 : ℝ) 1)) (hv : 0 < vMin)
    (hvMin : vMin ≤ α (1 + stateMass ρ₀ + influxMass μ)) (h0Δ : 0 < Δ) (hΔ₁ : Δ < 1)
    (htail : (relocateAtoms ρ₀ A : Measure (Ico (0 : ℝ) 1)).real
      {x | 1 - Δ ≤ (x : ℝ)} ≤ vMin / (2 * L)) :
    ∃ (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) Δ) (ξ : C(Icc (0 : ℝ) τ, ℝ)),
      ξ ∈ omegaCurveSet vMin τ ∧ (∀ t : Icc (0 : ℝ) τ, ξ t ∈ Ico (0 : ℝ) 1) ∧
      IsShortTimeCharCurve α ρ₀ μ τ hτ.1.le ξ ∧
      (τ = Δ ∨ (τ < Δ ∧ ∃ x ∈ A, (0 : ℝ) < x ∧
        (x : ℝ) + ξ ⟨τ, right_mem_Icc.mpr hτ.1.le⟩ = 1)) ∧
      (∀ (σ : ℝ) (h0σ : 0 ≤ σ) (hστ : σ ≤ τ) (ζ : C(Icc (0 : ℝ) σ, ℝ)),
        IsShortTimeCharCurve α ρ₀ μ σ h0σ ζ →
          ∀ t : Icc (0 : ℝ) σ, ζ t = ξ ⟨t.1, t.2.1, t.2.2.trans hστ⟩) := by
  let ρ₁ := relocateAtoms ρ₀ A
  have hvMin' : vMin ≤ α (1 + stateMass ρ₁ + influxMass μ) := by rwa [stateMass_relocateAtoms]
  obtain ⟨ξ₁, hξ₁_om, hξ₁_fix, _⟩ :=
    existsUnique_fixedPoint_charIntegralOp hα hv hvMin' h0Δ.le hΔ₁.le htail
  have hξ₁_curve : IsShortTimeCharCurve α ρ₁ μ Δ h0Δ.le ξ₁ :=
    (hα.isShortTimeCharCurve_iff_charIntegralOp_eq ρ₁ μ Δ h0Δ.le ξ₁).mpr hξ₁_fix
  have hξ₁_strict : StrictMono ξ₁ := strictMono_of_mem_omegaCurveSet hv hξ₁_om
  have hξ₁_zero : ξ₁ ⟨0, left_mem_Icc.mpr h0Δ.le⟩ = 0 :=
    (mem_omegaCurveSet_iff.mp hξ₁_om).2.1 h0Δ.le
  have huniq_reloc (σ : ℝ) (h0σ : 0 ≤ σ) (hσΔ : σ ≤ Δ) (ζ : C(Icc (0 : ℝ) σ, ℝ))
      (hζ : IsShortTimeCharCurve α ρ₁ μ σ h0σ ζ) : ζ = restrictIccCurve hσΔ ξ₁ := by
    have htail_σ : (ρ₁ : Measure (Ico (0 : ℝ) 1)).real {x | 1 - σ ≤ (x : ℝ)} ≤ vMin / (2 * L) :=
      (measureReal_mono fun x hx ↦ by
        change 1 - Δ ≤ (x : ℝ); linarith [show 1 - σ ≤ x from hx]).trans htail
    obtain ⟨_, _, _, hη_uniq⟩ :=
      existsUnique_fixedPoint_charIntegralOp hα hv hvMin' h0σ (hσΔ.trans hΔ₁.le) htail_σ
    exact (hη_uniq ζ ((hα.isShortTimeCharCurve_iff_charIntegralOp_eq ρ₁ μ σ h0σ ζ).mp hζ)).trans
      (hη_uniq _ ((hα.isShortTimeCharCurve_iff_charIntegralOp_eq ρ₁ μ σ h0σ
        (restrictIccCurve hσΔ ξ₁)).mp (isShortTimeCharCurve_restrict hξ₁_curve h0σ hσΔ))).symm
  let d := firstLargeExitDist A
  have hd_pos : 0 < d := firstLargeExitDist_pos A
  have hchoose : ∃ (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) Δ), ξ₁ ⟨τ, ⟨hτ.1.le, hτ.2⟩⟩ ≤ d ∧
      (τ = Δ ∨ (τ < Δ ∧ ∃ x ∈ A, (0 : ℝ) < x ∧ (x : ℝ) + ξ₁ ⟨τ, ⟨hτ.1.le, hτ.2⟩⟩ = 1)) := by
    by_cases hlt : ξ₁ ⟨Δ, right_mem_Icc.mpr h0Δ.le⟩ < d
    · exact ⟨Δ, ⟨h0Δ, le_rfl⟩, hlt.le, Or.inl rfl⟩
    · have hge : d ≤ ξ₁ ⟨Δ, right_mem_Icc.mpr h0Δ.le⟩ := le_of_not_gt hlt
      obtain ⟨x₁, hx₁A, hx₁0, hx₁d⟩ := exists_mem_of_firstLargeExitDist_lt_one
        (lt_of_le_of_lt (hge.trans (apply_le_coe_of_mem_omegaCurveSet hv.le h0Δ.le hξ₁_om _)) hΔ₁)
      obtain ⟨t₁, ht₁_eq⟩ := exists_Icc_apply_eq h0Δ.le ξ₁ d (hξ₁_zero.trans_le hd_pos.le) hge
      have hτ_pos : 0 < (t₁ : ℝ) := t₁.2.1.eq_or_lt.resolve_left fun heq ↦ by
        rw [(Subtype.ext heq.symm : t₁ = ⟨0, left_mem_Icc.mpr h0Δ.le⟩), hξ₁_zero] at ht₁_eq
        linarith
      exact ⟨t₁.1, ⟨hτ_pos, t₁.2.2⟩, ht₁_eq.le, t₁.2.2.eq_or_lt.imp id fun hτ_lt ↦
        ⟨hτ_lt, x₁, hx₁A, hx₁0, by linarith⟩⟩
  obtain ⟨τ, hτ, hend_le, hdich⟩ := hchoose
  let ξ : C(Icc (0 : ℝ) τ, ℝ) := restrictIccCurve hτ.2 ξ₁
  have hξ_om : ξ ∈ omegaCurveSet vMin τ := restrictIccCurve_mem_omegaCurveSet hτ.2 hξ₁_om
  have hξ_Ico (t : Icc (0 : ℝ) τ) : ξ t ∈ Ico (0 : ℝ) 1 :=
    ⟨((mem_omegaCurveSet_iff.mp hξ_om).1 t).1, lt_of_le_of_lt
      ((apply_le_coe_of_mem_omegaCurveSet hv.le hτ.1.le hξ_om t).trans (t.2.2.trans hτ.2)) hΔ₁⟩
  have hξ_curve : IsShortTimeCharCurve α ρ₀ μ τ hτ.1.le ξ :=
    (isShortTimeCharCurve_relocateAtoms_iff_of_end_le
      (strictMono_of_mem_omegaCurveSet hv hξ_om) hend_le).mp
      (isShortTimeCharCurve_restrict hξ₁_curve hτ.1.le hτ.2)
  refine ⟨τ, hτ, ξ, hξ_om, hξ_Ico, hξ_curve, hdich, fun σ h0σ hστ ζ hζ t ↦ ?_⟩
  have hζ_om : ζ ∈ omegaCurveSet (vmin α ρ₀ μ) σ :=
    hζ.mem_omegaCurveSet hα ((hστ.trans hτ.2).trans hΔ₁.le)
  have hζ_strict : StrictMono ζ := strictMono_of_mem_omegaCurveSet (hα.vmin_pos ρ₀ μ) hζ_om
  have hζ_end_le : ζ ⟨σ, right_mem_Icc.mpr h0σ⟩ ≤ d := by
    by_contra! hgt
    obtain ⟨σ', hσ'_eq⟩ := exists_Icc_apply_eq h0σ ζ d
      (((mem_omegaCurveSet_iff.mp hζ_om).2.1 h0σ).trans_le hd_pos.le) hgt.le
    let ζ' := restrictIccCurve σ'.2.2 ζ
    have hζ'_reloc : IsShortTimeCharCurve α ρ₁ μ σ'.1 σ'.2.1 ζ' :=
      (isShortTimeCharCurve_relocateAtoms_iff_of_end_le
        (strictMono_of_mem_omegaCurveSet (hα.vmin_pos ρ₀ μ)
          (restrictIccCurve_mem_omegaCurveSet σ'.2.2 hζ_om))
        (by simpa [ζ', restrictIccCurve_apply] using hσ'_eq.le)).mpr
        (isShortTimeCharCurve_restrict hζ σ'.2.1 σ'.2.2)
    have hζ'_eq := huniq_reloc σ'.1 σ'.2.1 ((σ'.2.2.trans hστ).trans hτ.2) ζ' hζ'_reloc
    have hξ₁_at_σ' : ξ₁ ⟨σ'.1, σ'.2.1, (σ'.2.2.trans hστ).trans hτ.2⟩ = d := by
      simpa [ζ', restrictIccCurve_apply] using
        (DFunLike.congr_fun hζ'_eq ⟨σ'.1, right_mem_Icc.mpr σ'.2.1⟩).symm.trans hσ'_eq
    have hσ'_lt_σ : (σ' : ℝ) < σ := σ'.2.2.eq_or_lt.resolve_left fun heq ↦ by
      rw [(Subtype.ext heq : σ' = ⟨σ, right_mem_Icc.mpr h0σ⟩)] at hσ'_eq; linarith
    have hstrict_lt := hξ₁_strict (Subtype.mk_lt_mk.mpr (lt_of_lt_of_le hσ'_lt_σ hστ) :
      (⟨σ'.1, σ'.2.1, (σ'.2.2.trans hστ).trans hτ.2⟩ : Icc (0 : ℝ) Δ) < ⟨τ, hτ.1.le, hτ.2⟩)
    linarith
  simpa [ξ, restrictIccCurve_apply] using DFunLike.congr_fun
    (huniq_reloc σ h0σ (hστ.trans hτ.2) ζ
      ((isShortTimeCharCurve_relocateAtoms_iff_of_end_le hζ_strict hζ_end_le).mpr hζ)) t

/-- Short-time existence and uniqueness relative to a given diffuse step modulus `t₀₀ ∈ (0, 1)`. -/
theorem existsUnique_shortTime_charCurve_of_stepBound {T L t₀₀ : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (ht₀₀ : t₀₀ ∈ Ioo (0 : ℝ) 1)
    (hmod : ∀ u v : ℝ, u ≤ v → v - u < t₀₀ →
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | (x : ℝ) ∈ Icc u v} <
        vmin α ρ₀ μ / (4 * L)) :
    ∃ (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) t₀₀) (ξ : C(Icc (0 : ℝ) τ, ℝ)),
      (∀ t : Icc (0 : ℝ) τ, ξ t ∈ Ico (0 : ℝ) 1) ∧ ξ ∈ omegaCurveSet (vmin α ρ₀ μ) τ ∧
      IsShortTimeCharCurve α ρ₀ μ τ hτ.1.le ξ ∧
      ∀ ζ : C(Icc (0 : ℝ) τ, ℝ), IsShortTimeCharCurve α ρ₀ μ τ hτ.1.le ζ → ζ = ξ := by
  have hv : 0 < vmin α ρ₀ μ := hα.vmin_pos ρ₀ μ
  have hL : 0 < L := hα.pos_lip
  obtain ⟨A, _, hA_compl⟩ := exists_finset_atomicPart_compl_lt
    (ρ₀ : Measure (Ico (0 : ℝ) 1)) (div_pos hv (by positivity : 0 < 4 * L))
  have hdiff_tail := diffusePart_tail_le_of_stepBound ht₀₀.1 le_rfl hmod
  have htail : (relocateAtoms ρ₀ A : Measure (Ico (0 : ℝ) 1)).real
      {x | 1 - t₀₀ ≤ (x : ℝ)} ≤ vmin α ρ₀ μ / (2 * L) := by
    have hle := relocateAtoms_tail_le_atomicPart_add_diffusePart ρ₀ A ht₀₀.2
    linarith [show vmin α ρ₀ μ / (4 * L) + vmin α ρ₀ μ / (4 * L) = vmin α ρ₀ μ / (2 * L) by ring]
  obtain ⟨τ, hτ, ξ, hξ_om, hξ_Ico, hξ_curve, _, huniq⟩ :=
    existsUnique_shortTime_step hα ρ₀ μ A hv (le_of_eq (vmin_def α ρ₀ μ)) ht₀₀.1 ht₀₀.2 htail
  exact ⟨τ, hτ, ξ, hξ_Ico, hξ_om, hξ_curve,
    fun ζ hζ ↦ ContinuousMap.ext (huniq τ hτ.1.le le_rfl ζ hζ)⟩

/-- Unconditional short-time existence and uniqueness of the characteristic curve: for any `T > 0`,
admissible velocity law `IsVelocityLaw α L`, initial state `ρ₀`, and boundary influx `μ`, there
exists `τ ∈ (0, min T 1]` with `τ < 1` and a unique continuous curve `ξ : [0, τ] → ℝ` solving
`IsShortTimeCharCurve`, mapping into `[0, 1)` inside `omegaCurveSet (vmin α ρ₀ μ) τ`. -/
theorem existsUnique_shortTime_charCurve {T L : ℝ} {α : ℝ → ℝ} (hT : 0 < T)
    (hα : IsVelocityLaw α L) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∃ (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (min T 1)), τ < 1 ∧
      ∃ ξ : C(Icc (0 : ℝ) τ, ℝ),
        (∀ t : Icc (0 : ℝ) τ, ξ t ∈ Ico (0 : ℝ) 1) ∧ ξ ∈ omegaCurveSet (vmin α ρ₀ μ) τ ∧
        IsShortTimeCharCurve α ρ₀ μ τ hτ.1.le ξ ∧
        ∀ ζ : C(Icc (0 : ℝ) τ, ℝ), IsShortTimeCharCurve α ρ₀ μ τ hτ.1.le ζ → ζ = ξ := by
  have hv : 0 < vmin α ρ₀ μ := hα.vmin_pos ρ₀ μ
  obtain ⟨t₀₀, ht₀₀, ht₀₀_le_T, hmod, _⟩ := exists_stepBound_diffusePart hT hv
    (div_pos hv (mul_pos (by norm_num : (0 : ℝ) < 4) hα.pos_lip)) ρ₀ μ
  obtain ⟨τ, hτ, ξ, hξ_Ico, hξ_om, hξ_curve, huniq⟩ :=
    existsUnique_shortTime_charCurve_of_stepBound hα ρ₀ μ ht₀₀ hmod
  exact ⟨τ, ⟨hτ.1, le_min (hτ.2.trans ht₀₀_le_T) (hτ.2.trans ht₀₀.2.le)⟩,
    lt_of_le_of_lt hτ.2 ht₀₀.2, ξ, hξ_Ico, hξ_om, hξ_curve, huniq⟩

end ShortTimeStep

/-! ### 4. Counterexample to the literal outer-variable integrand typo -/

section Erratum1

attribute [local instance] Measure.Subtype.measureSpace

private def dyadicAtomPoint (k : ℕ) : Ico (0 : ℝ) 1 :=
  ⟨1 - (2 : ℝ)⁻¹ ^ (k + 1), ⟨by
    have hle : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos k)
    linarith,
    by linarith [pow_pos (by positivity : (0 : ℝ) < 2⁻¹) (k + 1)]⟩⟩

/-- Purely atomic finite measure `∑_{k=0}^∞ 2^{-(k+3)} δ_{1 - 2^{-(k+1)}}` on `[0, 1)` of total
mass `1 / 4`, accumulating at the outflow boundary `x = 1`. -/
def erratum1InitialMeasure : FiniteMeasure (Ico (0 : ℝ) 1) :=
  ⟨Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 3)) •
      Measure.dirac ⟨1 - (2 : ℝ)⁻¹ ^ (k + 1), ⟨by
        have hle : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos k)
        linarith,
        by linarith [pow_pos (by positivity : (0 : ℝ) < 2⁻¹) (k + 1)]⟩⟩,
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]
        simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
          Pi.one_apply, smul_eq_mul, mul_one, pow_add, ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
        exact ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top (by simp))⟩⟩

/-- Underlying `Measure` of `erratum1InitialMeasure`. -/
theorem erratum1InitialMeasure_toMeasure :
    (erratum1InitialMeasure : Measure (Ico (0 : ℝ) 1)) =
      Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 3)) •
        Measure.dirac ⟨1 - (2 : ℝ)⁻¹ ^ (k + 1), ⟨by
          have hle : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos k)
          linarith,
          by linarith [pow_pos (by positivity : (0 : ℝ) < 2⁻¹) (k + 1)]⟩⟩ := rfl

/-- Total mass of `erratum1InitialMeasure` equals `1 / 4`. -/
theorem stateMass_erratum1InitialMeasure : stateMass erratum1InitialMeasure = 1 / 4 := by
  rw [stateMass_def, measureReal_def, erratum1InitialMeasure_toMeasure,
    Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, pow_add, ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_inv, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  norm_num

private instance instNullSingletonVolumeIco :
    NullSingletonClass (volume : Measure (Ico (0 : ℝ) 1)) where
  measure_singleton x := by
    rw [Measure.Subtype.volume_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hs)
      volume (measurableSet_singleton x), image_singleton, measure_singleton]

private instance instSigmaFiniteVolumeIco : SigmaFinite (volume : Measure (Ico (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume : Measure (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- `erratum1InitialMeasure` is purely atomic and therefore has zero singular continuous part. -/
theorem hasZeroSingularContinuousPart_erratum1InitialMeasure :
    HasZeroSingularContinuousPart erratum1InitialMeasure := by
  set S := Measure.positiveSingletons (erratum1InitialMeasure : Measure (Ico (0 : ℝ) 1))
  have hS_meas : MeasurableSet S := Measure.measurableSet_positiveSingletons _
  have hm_eq : (erratum1InitialMeasure : Measure (Ico (0 : ℝ) 1)) = Measure.sum fun k : ℕ ↦
      ((2 : ℝ≥0∞)⁻¹ ^ (k + 3)) • Measure.dirac (dyadicAtomPoint k) := rfl
  have hmem_pos (k : ℕ) : dyadicAtomPoint k ∈ S := by
    rw [Measure.mem_positiveSingletons_iff]
    have hle : (2 : ℝ≥0∞)⁻¹ ^ (k + 3) ≤
        (erratum1InitialMeasure : Measure (Ico (0 : ℝ) 1)) {dyadicAtomPoint k} := by
      rw [hm_eq, Measure.sum_apply _ (measurableSet_singleton _)]
      exact le_trans (by simp) (le_tsum _ k)
    exact ne_of_gt ((ENNReal.pow_pos (by simp) _).trans_le hle)
  have hcompl_zero : (erratum1InitialMeasure : Measure (Ico (0 : ℝ) 1)) Sᶜ = 0 := by
    rw [hm_eq, Measure.sum_apply _ hS_meas.compl]
    have h0 (k : ℕ) :
        (((2 : ℝ≥0∞)⁻¹ ^ (k + 3)) • Measure.dirac (dyadicAtomPoint k)) Sᶜ = 0 := by
      rw [smul_apply, Measure.dirac_apply' _ hS_meas.compl,
        indicator_of_notMem (not_notMem.mpr (hmem_pos k)), smul_zero]
    simp [h0]
  have hdiff_zero : (erratum1InitialMeasure : Measure (Ico (0 : ℝ) 1)).diffusePart = 0 :=
    (Measure.diffusePart_def _).trans (Measure.restrict_eq_zero.mpr hcompl_zero)
  rw [hasZeroSingularContinuousPart_iff, hdiff_zero]
  exact Measure.AbsolutelyContinuous.zero _

/-- Disproof of the literal outer-variable fixed-point equation
`ξ(t) = ∫ s in 0..t, α(μ((0, s]) + ρ₀([0, 1 - ξ(t))))`: for `canonicalVelocity`, `μ = 0`, and
`ρ₀ = erratum1InitialMeasure`, no continuous curve `ξ : [0, τ] → ℝ` solves this equation on any
nondegenerate interval `τ > 0`. -/
theorem not_exists_literal_eq2contract :
    ¬ ∃ (τ : ℝ) (_ : 0 < τ) (ξ : C(Icc (0 : ℝ) τ, ℝ)), ∀ t : Icc (0 : ℝ) τ,
        ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
          canonicalVelocity (cumulativeInflux (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s +
            remainingMass erratum1InitialMeasure (1 - ξ t)) := by
  rintro ⟨τ, hτ, ξ, hξ⟩
  let R : ℝ → ℝ := fun y ↦ remainingMass erratum1InitialMeasure (1 - y)
  let g : ℝ → ℝ := fun y ↦ y * (1 + R y)
  have hξ_eq (t : Icc (0 : ℝ) τ) : ξ t = (t : ℝ) * (1 + R (ξ t))⁻¹ := by
    have ht := hξ t
    have hconst (s : ℝ) :
        canonicalVelocity (cumulativeInflux (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s +
          remainingMass erratum1InitialMeasure (1 - ξ t)) = (1 + R (ξ t))⁻¹ := by
      rw [cumulativeInflux_def, FiniteMeasure.toMeasure_zero, measureReal_zero_apply, zero_add,
        canonicalVelocity_of_nonneg (remainingMass_nonneg _ _)]
    simp_rw [hconst] at ht; rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ht
  have hg_inv (t : Icc (0 : ℝ) τ) : g (ξ t) = (t : ℝ) := by
    have hpos : 0 < 1 + R (ξ t) :=
      by linarith [remainingMass_nonneg erratum1InitialMeasure (1 - ξ t)]
    calc g (ξ t) = ξ t * (1 + R (ξ t)) := rfl
      _ = ((t : ℝ) * (1 + R (ξ t))⁻¹) * (1 + R (ξ t)) := by congr 1; exact hξ_eq t
      _ = (t : ℝ) := inv_mul_cancel_right₀ hpos.ne' (t : ℝ)
  let t₀ : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  let t_end : Icc (0 : ℝ) τ := ⟨τ, right_mem_Icc.mpr hτ.le⟩
  have hξ₀ : ξ t₀ = 0 := by rw [hξ_eq t₀]; exact zero_mul _
  have hξ_end_pos : 0 < ξ t_end := by
    rw [hξ_eq t_end]; exact mul_pos hτ (inv_pos.mpr
      (by linarith [remainingMass_nonneg erratum1InitialMeasure (1 - ξ t_end)]))
  have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hξ_end_pos)).exists
  let yk : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
  let wk : ℝ := (2 : ℝ)⁻¹ ^ (k + 3)
  have hyk_pos : 0 < yk := by positivity
  have hwk_pos : 0 < wk := by positivity
  have hwk_le : wk ≤ 1 / 8 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 3 ≤ k + 3)).trans_eq
      (by norm_num)
  have hR_jump {y' : ℝ} (hy' : y' < yk) : R yk + wk ≤ R y' := by
    let m : Measure (Ico (0 : ℝ) 1) := (erratum1InitialMeasure : Measure (Ico (0 : ℝ) 1))
    have hm_eq : m = Measure.sum fun j : ℕ ↦
        ((2 : ℝ≥0∞)⁻¹ ^ (j + 3)) • Measure.dirac (dyadicAtomPoint j) := rfl
    let Syk : Set (Ico (0 : ℝ) 1) := {x | (x : ℝ) < 1 - yk}
    let pk : Ico (0 : ℝ) 1 := dyadicAtomPoint k
    have hdisj : Disjoint ({pk} : Set (Ico (0 : ℝ) 1)) Syk :=
      disjoint_singleton_left.mpr (show ¬ (1 - yk < 1 - yk) from lt_irrefl _)
    have hsub : ({pk} : Set (Ico (0 : ℝ) 1)) ∪ Syk ⊆ {x | (x : ℝ) < 1 - y'} := fun x hx ↦ by
      rcases hx with rfl | hx_mem
      · change 1 - yk < 1 - y'; linarith
      · change (x : ℝ) < 1 - y'; linarith [show (x : ℝ) < 1 - yk from hx_mem]
    have hpk_mass : wk ≤ m.real {pk} := by
      have hle_enn : ENNReal.ofReal wk ≤ m {pk} := by
        rw [hm_eq, Measure.sum_apply _ (measurableSet_singleton pk)]
        refine le_trans ?_ (le_tsum _ k)
        simp only [pk, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
          mem_singleton_iff, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      have hto := ENNReal.toReal_mono (measure_ne_top m {pk}) hle_enn
      rwa [ENNReal.toReal_ofReal hwk_pos.le, ← measureReal_def] at hto
    have hunion := measureReal_mono (μ := m) hsub
    rw [measureReal_union hdisj (measurableSet_Iio.preimage measurable_subtype_coe)] at hunion
    dsimp only [R]; rw [remainingMass_def, remainingMass_def]; linarith
  let y' : ℝ := yk * (1 - wk / 4)
  have hy'_pos : 0 < y' := mul_pos hyk_pos (by linarith)
  have hy'_lt : y' < yk := mul_lt_of_lt_one_right hyk_pos (by linarith)
  have hR_yk_le : R yk ≤ 1 / 4 :=
    (remainingMass_le_stateMass erratum1InitialMeasure (1 - yk)).trans
      stateMass_erratum1InitialMeasure.le
  have hg_gt : g yk < g y' := by
    have hR' := hR_jump hy'_lt
    have hmul : yk * (1 - wk / 4) * (1 + R yk + wk) ≤ y' * (1 + R y') :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hyk_pos.le (by linarith))
    have hfactor : yk * (1 - wk / 4) * (1 + R yk + wk) - yk * (1 + R yk) =
        yk * wk * (3 / 4 - R yk / 4 - wk / 4) := by ring
    have hprod_pos : 0 < yk * wk * (3 / 4 - R yk / 4 - wk / 4) :=
      mul_pos (mul_pos hyk_pos hwk_pos) (by linarith)
    change yk * (1 + R yk) < y' * (1 + R y'); linarith
  obtain ⟨t₂, ht₂_eq⟩ := exists_Icc_apply_eq hτ.le ξ yk (hξ₀.trans_le hyk_pos.le) hk.le
  obtain ⟨u₁, hu₁_eq⟩ := exists_Icc_apply_eq t₂.2.1 (restrictIccCurve t₂.2.2 ξ) y'
    (by simpa [restrictIccCurve_apply, t₀, hξ₀] using hy'_pos.le)
    (by simpa [restrictIccCurve_apply, ht₂_eq] using hy'_lt.le)
  let t₁ : Icc (0 : ℝ) τ := ⟨u₁.1, u₁.2.1, u₁.2.2.trans t₂.2.2⟩
  have ht₁_eq : ξ t₁ = y' := by simpa [restrictIccCurve_apply] using hu₁_eq
  have ht₁_val : (t₁ : ℝ) = g y' := by rw [← ht₁_eq, hg_inv t₁]
  have ht₂_val : (t₂ : ℝ) = g yk := by rw [← ht₂_eq, hg_inv t₂]
  linarith [show (t₁ : ℝ) ≤ (t₂ : ℝ) from u₁.2.2]

/-- Bundled counterexample witnessing that all standing hypotheses (`0 < T`, `IsVelocityLaw α L`,
and `HasZeroSingularContinuousPart` on both `ρ₀` and `μ`) hold simultaneously while the literal
outer-variable integral equation admits no continuous solution on `[0, τ]` for any `τ > 0`. -/
theorem exists_counterexample_literal_eq2contract :
    ∃ (T : ℝ) (_ : 0 < T) (α : ℝ → ℝ) (L : ℝ) (_ : IsVelocityLaw α L)
      (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (_ : HasZeroSingularContinuousPart ρ₀)
      (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (_ : HasZeroSingularContinuousPart μ),
      ¬ ∃ (τ : ℝ) (_ : 0 < τ) (ξ : C(Icc (0 : ℝ) τ, ℝ)), ∀ t : Icc (0 : ℝ) τ,
          ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
            α (cumulativeInflux μ s + remainingMass ρ₀ (1 - ξ t)) :=
  ⟨1, zero_lt_one, canonicalVelocity, 1, isVelocityLaw_canonicalVelocity,
    erratum1InitialMeasure, hasZeroSingularContinuousPart_erratum1InitialMeasure,
    (0 : FiniteMeasure (Ioc (0 : ℝ) 1)), hasZeroSingularContinuousPart_zero,
    not_exists_literal_eq2contract⟩

end Erratum1

end Papers.arxiv_1903_00797
