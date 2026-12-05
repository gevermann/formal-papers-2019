module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Grabner, "Purity results for some
   arithmetically defined measures", arXiv:1908.09023 (v3), https://arxiv.org/abs/1908.09023.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Purity of Arithmetically Defined Measures and Jessen–Wintner Zero–One Laws

This module formalizes purity predicates for Borel measures on `ℝ` together with the zero–one and
ergodic purity laws underlying the Lebesgue-decomposition purity results of Peter J. Grabner,
*Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_1908_09023.IsPureAtomicMeasure`: a Borel measure on `ℝ` concentrated on a
  countable set, characterized for `s`-finite measures by concentration on its countable set of
  atoms (`isPureAtomicMeasure_iff_atoms`).
* `Papers.arxiv_1908_09023.IsPureSingularContinuous`: a Borel measure on `ℝ` that is mutually
  singular with respect to Lebesgue measure and vanishes on all singletons.
* `Papers.arxiv_1908_09023.IsPureRealMeasure`: purity of a Borel measure on `ℝ` (either
  absolutely continuous with respect to Lebesgue measure, purely singular continuous, or purely
  atomic), with mutual exclusivity for probability measures and transfer under absolute
  continuity (`IsPureRealMeasure.of_absolutelyContinuous`).
* `Papers.arxiv_1908_09023.IsTailTrivial` and
  `Papers.arxiv_1908_09023.isPureRealMeasure_map_tsum_of_isTailTrivial`: the repaired general
  coordinate-series Jessen–Wintner purity law under tail triviality of the one-sided shift.
* `Papers.arxiv_1908_09023.isPureRealMeasure_map_geometric_of_ergodic`: purity of the
  pushforward of any ergodic shift-invariant probability measure under the geometric digit map
  `x ↦ ∑' n, x n / β ^ (n + 1)` (`β > 1`), requiring ergodicity alone with no tail-triviality
  assumption.
* `Papers.arxiv_1908_09023.exists_ergodic_coordinate_series_not_isPureRealMeasure`: explicit
  period-`2` skew-doubling shift counterexample showing that for non-stationary coordinate series
  `∑' n, f n (x n)`, ergodicity alone does not imply purity of the pushforward law.

## Source correspondence

* Section 5 (`Sofic.tex`, lines 461–525): Theorem 1 (purity of `ν` and `ν_I`) and Lemma 1
  (coordinate-series Jessen–Wintner purity lemma).

## Formalization Notes

* In `Sofic.tex` (`arXiv:1908.09023v3`, Section 5, Lemma 1, lines 490–521), the lemma asserts
  purity of `X = ∑_{n=1}^∞ X_n` (where `X_n` depends on the `n`-th coordinate) assuming only shift
  invariance and ergodicity of `μ`. Because the summands `X_n = f_n ∘ π_n` depend on the index `n`,
  preimages `X⁻¹(D)` need not be shift-invariant; a period-`2` ergodic shift can alternate between
  a fiber producing `δ_0` and a fiber producing uniform measure on `[0, 1]`, yielding the mixed
  distribution `(1/2) δ_0 + (1/2) λ|_{[0,1]}`
  (`exists_ergodic_coordinate_series_not_isPureRealMeasure`). Purity holds for general coordinate
  series when `μ` is tail-trivial (`isPureRealMeasure_map_tsum_of_isTailTrivial`, as holds for
  primitive Markov/Parry measures), and holds for the paper's geometric series
  `φ⁺(x) = ∑_{k=1}^∞ x_k β^{-k}` under ergodicity alone via saturation under countable
  `ℤ[β, β⁻¹]`-affine maps (`isPureRealMeasure_map_geometric_of_ergodic`).
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology Pointwise

namespace Papers.arxiv_1908_09023

/-! ### Purity of Borel measures on `ℝ` -/

/-- A Borel measure on `ℝ` is purely atomic if it is concentrated on a countable subset of `ℝ`. -/
def IsPureAtomicMeasure (ν : Measure ℝ) : Prop :=
  ∃ S : Set ℝ, S.Countable ∧ ν Sᶜ = 0

/-- Logical characterization of `IsPureAtomicMeasure`. -/
@[simp, grind =]
theorem isPureAtomicMeasure_iff {ν : Measure ℝ} :
    IsPureAtomicMeasure ν ↔ ∃ S : Set ℝ, S.Countable ∧ ν Sᶜ = 0 :=
  Iff.rfl

/-- Unfolding equation for `IsPureAtomicMeasure`. -/
theorem isPureAtomicMeasure_def (ν : Measure ℝ) :
    IsPureAtomicMeasure ν = (∃ S : Set ℝ, S.Countable ∧ ν Sᶜ = 0) :=
  propext isPureAtomicMeasure_iff

/-- For any `s`-finite Borel measure on `ℝ`, the set of singletons carrying nonzero mass is
countable. -/
theorem countable_setOf_measure_singleton_ne_zero (ν : Measure ℝ) [SFinite ν] :
    {x : ℝ | ν {x} ≠ 0}.Countable := by
  have h := Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  refine h.mono fun x hx ↦ ?_
  have hset : {a : ℝ | id a = x} = {x} := by ext a; simp
  simpa only [mem_ofPred_eq, hset, pos_iff_ne_zero] using hx

/-- An `s`-finite Borel measure on `ℝ` is purely atomic if and only if the complement of its
set of atoms has measure zero. -/
theorem isPureAtomicMeasure_iff_atoms {ν : Measure ℝ} [SFinite ν] :
    IsPureAtomicMeasure ν ↔ ν {x : ℝ | ν {x} ≠ 0}ᶜ = 0 := by
  constructor
  · rintro ⟨S, hS_cnt, hS_compl⟩
    let A : Set ℝ := {x : ℝ | ν {x} ≠ 0}
    have hsub : Aᶜ ⊆ Sᶜ ∪ (S \ A) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hx⟩
      · exact Or.inl hxS
    have hSA_null : ν (S \ A) = 0 := by
      rw [← biUnion_of_singleton (S \ A), measure_biUnion_null_iff (hS_cnt.mono sdiff_subset)]
      intro x hx
      have hxA : ¬ ν {x} ≠ 0 := hx.2
      push Not at hxA
      exact hxA
    exact measure_mono_null hsub (measure_union_null hS_compl hSA_null)
  · intro hcompl
    exact ⟨{x : ℝ | ν {x} ≠ 0}, countable_setOf_measure_singleton_ne_zero ν, hcompl⟩

/-- A Borel measure on `ℝ` is purely singular continuous if it is mutually singular with respect
to Lebesgue measure and assigns measure zero to every singleton. -/
def IsPureSingularContinuous (ν : Measure ℝ) : Prop :=
  ν ⟂ₘ (volume : Measure ℝ) ∧ NullSingletonClass ν

/-- Logical characterization of `IsPureSingularContinuous`. -/
@[simp, grind =]
theorem isPureSingularContinuous_iff {ν : Measure ℝ} :
    IsPureSingularContinuous ν ↔ ν ⟂ₘ (volume : Measure ℝ) ∧ NullSingletonClass ν :=
  Iff.rfl

/-- Unfolding equation for `IsPureSingularContinuous`. -/
theorem isPureSingularContinuous_def (ν : Measure ℝ) :
    IsPureSingularContinuous ν = (ν ⟂ₘ (volume : Measure ℝ) ∧ NullSingletonClass ν) :=
  propext isPureSingularContinuous_iff

/-- A Borel measure on `ℝ` is pure if it is either absolutely continuous with respect to Lebesgue
measure, purely singular continuous, or purely atomic. -/
def IsPureRealMeasure (ν : Measure ℝ) : Prop :=
  (ν ≪ (volume : Measure ℝ)) ∨ IsPureSingularContinuous ν ∨ IsPureAtomicMeasure ν

/-- Logical characterization of `IsPureRealMeasure`. -/
@[simp, grind =]
theorem isPureRealMeasure_iff {ν : Measure ℝ} :
    IsPureRealMeasure ν ↔
      (ν ≪ (volume : Measure ℝ)) ∨ IsPureSingularContinuous ν ∨ IsPureAtomicMeasure ν :=
  Iff.rfl

/-- Unfolding equation for `IsPureRealMeasure`. -/
theorem isPureRealMeasure_def (ν : Measure ℝ) :
    IsPureRealMeasure ν =
      ((ν ≪ (volume : Measure ℝ)) ∨ IsPureSingularContinuous ν ∨ IsPureAtomicMeasure ν) :=
  propext isPureRealMeasure_iff

/-- A Borel probability measure on `ℝ` cannot be both absolutely continuous with respect to
Lebesgue measure and purely singular continuous. -/
theorem not_absolutelyContinuous_and_isPureSingularContinuous
    {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    ¬ ((ν ≪ (volume : Measure ℝ)) ∧ IsPureSingularContinuous ν) := by
  rintro ⟨hac, hsing, -⟩
  have hself : ν ⟂ₘ ν := hsing.mono_ac .rfl hac
  exact IsProbabilityMeasure.ne_zero ν ((Measure.MutuallySingular.self_iff ν).mp hself)

/-- A Borel probability measure on `ℝ` cannot be both absolutely continuous with respect to
Lebesgue measure and purely atomic. -/
theorem not_absolutelyContinuous_and_isPureAtomicMeasure
    {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    ¬ ((ν ≪ (volume : Measure ℝ)) ∧ IsPureAtomicMeasure ν) := by
  rintro ⟨hac, S, hS_cnt, hS_compl⟩
  have hS_vol : (volume : Measure ℝ) S = 0 := hS_cnt.measure_zero volume
  have hS_ν : ν S = 0 := hac hS_vol
  have huniv : ν univ = 0 := by
    rw [← union_compl_self S]
    exact measure_union_null hS_ν hS_compl
  simp at huniv

/-- A Borel probability measure on `ℝ` cannot be both purely singular continuous and purely
atomic. -/
theorem not_isPureSingularContinuous_and_isPureAtomicMeasure
    {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    ¬ (IsPureSingularContinuous ν ∧ IsPureAtomicMeasure ν) := by
  rintro ⟨⟨-, hno⟩, S, hS_cnt, hS_compl⟩
  have : NullSingletonClass ν := hno
  have hS_ν : ν S = 0 := hS_cnt.measure_zero ν
  have huniv : ν univ = 0 := by
    rw [← union_compl_self S]
    exact measure_union_null hS_ν hS_compl
  simp at huniv

/-- Purity of Borel measures on `ℝ` transfers downward along absolute continuity. -/
theorem IsPureRealMeasure.of_absolutelyContinuous
    {ν₁ ν₂ : Measure ℝ} (h : IsPureRealMeasure ν₂) (hac : ν₁ ≪ ν₂) :
    IsPureRealMeasure ν₁ := by
  rcases h with hac₂ | ⟨hsing₂, hno₂⟩ | ⟨S, hS_cnt, hS_compl⟩
  · exact Or.inl (hac.trans hac₂)
  · have : NullSingletonClass ν₂ := hno₂
    exact Or.inr (Or.inl ⟨hsing₂.mono_ac hac .rfl, ⟨fun x ↦ hac (measure_singleton x)⟩⟩)
  · exact Or.inr (Or.inr ⟨S, hS_cnt, hac hS_compl⟩)

/-- A pure Borel measure on `ℝ` possessing at least one atom is purely atomic. -/
theorem IsPureRealMeasure.isPureAtomicMeasure_of_exists_atom
    {ν : Measure ℝ} (hpure : IsPureRealMeasure ν) (hatom : ∃ x : ℝ, ν {x} ≠ 0) :
    IsPureAtomicMeasure ν := by
  rcases hatom with ⟨x, hx⟩
  rcases hpure with hac | ⟨-, hno⟩ | hatomic
  · exact absurd (hac (measure_singleton x)) hx
  · have : NullSingletonClass ν := hno
    exact absurd (measure_singleton x) hx
  · exact hatomic

/-- An atomless pure Borel probability measure on `ℝ` is either absolutely continuous with respect
to Lebesgue measure or purely singular continuous. -/
theorem IsPureRealMeasure.absolutelyContinuous_or_isPureSingularContinuous_of_noAtoms
    {ν : Measure ℝ} (hpure : IsPureRealMeasure ν) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (ν ≪ (volume : Measure ℝ)) ∨ IsPureSingularContinuous ν := by
  rcases hpure with hac | hsc | ⟨S, hS_cnt, hS_compl⟩
  · exact Or.inl hac
  · exact Or.inr hsc
  · exfalso
    have huniv : ν univ = 0 := by
      rw [← union_compl_self S]
      exact measure_union_null (hS_cnt.measure_zero ν) hS_compl
    simp at huniv

/-- An atomless pure Borel probability measure on `ℝ` that is not absolutely continuous with
respect to Lebesgue measure is purely singular continuous. -/
theorem IsPureRealMeasure.isPureSingularContinuous_of_noAtoms_of_not_absolutelyContinuous
    {ν : Measure ℝ} (hpure : IsPureRealMeasure ν) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hnac : ¬ (ν ≪ (volume : Measure ℝ))) :
    IsPureSingularContinuous ν :=
  (hpure.absolutelyContinuous_or_isPureSingularContinuous_of_noAtoms).resolve_left hnac

/-! ### Abstract zero–one saturation principle for Lebesgue purity -/

/-- If every Borel subset `S` of `ℝ` admits a Borel superset `sat S` preserving countability and
Lebesgue nullity such that `sat S` satisfies a `0`–`1` law under a finite Borel measure `ν`, then
`ν` is pure. -/
private theorem isPureRealMeasure_of_zero_one_saturation
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (sat : Set ℝ → Set ℝ)
    (hsat_meas : ∀ {S : Set ℝ}, MeasurableSet S → MeasurableSet (sat S))
    (hsat_sub : ∀ S : Set ℝ, S ⊆ sat S)
    (hsat_cnt : ∀ {S : Set ℝ}, S.Countable → (sat S).Countable)
    (hsat_vol : ∀ {S : Set ℝ}, MeasurableSet S → (volume : Measure ℝ) S = 0 →
      (volume : Measure ℝ) (sat S) = 0)
    (hsat_zero_one : ∀ {S : Set ℝ}, MeasurableSet S → ν (sat S) = 0 ∨ ν (sat S)ᶜ = 0) :
    IsPureRealMeasure ν := by
  let D : Set ℝ := {y : ℝ | ν {y} ≠ 0}
  have hD_cnt : D.Countable := countable_setOf_measure_singleton_ne_zero ν
  have hD_meas : MeasurableSet D := hD_cnt.measurableSet
  rcases hsat_zero_one hD_meas with hD_zero | hD_compl
  · have hno : NullSingletonClass ν := ⟨fun y ↦ by
      by_contra hy
      have hy_mem : ({y} : Set ℝ) ⊆ sat D := singleton_subset_iff.mpr (hsat_sub D hy)
      exact hy (measure_mono_null hy_mem hD_zero)⟩
    obtain ⟨U, hU_meas, hU_sing, hU_vol⟩ := Measure.mutuallySingular_singularPart ν volume
    let T : Set ℝ := Uᶜ
    have hT_meas : MeasurableSet T := hU_meas.compl
    have hT_sing_compl : (ν.singularPart volume) Tᶜ = 0 := by simpa [T] using hU_sing
    rcases hsat_zero_one hT_meas with hT_zero | hT_compl
    · left
      rw [← Measure.singularPart_eq_zero ν volume]
      have h1 : (ν.singularPart volume) (sat T) = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.singularPart_le ν volume (sat T)).trans hT_zero.le)
      have h2 : (ν.singularPart volume) (sat T)ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr (hsat_sub T)) hT_sing_compl
      rw [← Measure.measure_univ_eq_zero, ← union_compl_self (sat T)]
      exact measure_union_null h1 h2
    · right
      left
      refine ⟨⟨(sat T)ᶜ, (hsat_meas hT_meas).compl, hT_compl, ?_⟩, hno⟩
      simpa only [compl_compl] using hsat_vol hT_meas hU_vol
  · exact Or.inr (Or.inr ⟨sat D, hsat_cnt hD_cnt, hD_compl⟩)

/-! ### Repaired coordinate-series Jessen–Wintner law under tail triviality -/

/-- A measure `μ` is tail-trivial for a transformation `T : Ω → Ω` if every measurable set
belonging to the preimage `σ`-algebra of every iterate `T^[N]` has either measure zero or
complement of measure zero. -/
def IsTailTrivial {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω) (μ : Measure Ω) : Prop :=
  ∀ B : Set Ω, MeasurableSet B →
    (∀ N : ℕ, ∃ C : Set Ω, MeasurableSet C ∧ B = T^[N] ⁻¹' C) → μ B = 0 ∨ μ Bᶜ = 0

/-- Logical characterization of `IsTailTrivial`. -/
@[simp, grind =]
theorem isTailTrivial_iff {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {μ : Measure Ω} :
    IsTailTrivial T μ ↔
      ∀ B : Set Ω, MeasurableSet B →
        (∀ N : ℕ, ∃ C : Set Ω, MeasurableSet C ∧ B = T^[N] ⁻¹' C) → μ B = 0 ∨ μ Bᶜ = 0 :=
  Iff.rfl

/-- Unfolding equation for `IsTailTrivial`. -/
theorem isTailTrivial_def {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω) (μ : Measure Ω) :
    IsTailTrivial T μ =
      (∀ B : Set Ω, MeasurableSet B →
        (∀ N : ℕ, ∃ C : Set Ω, MeasurableSet C ∧ B = T^[N] ⁻¹' C) → μ B = 0 ∨ μ Bᶜ = 0) :=
  propext isTailTrivial_iff

private theorem measurable_coord_apply {K : Set (ℕ → ℤ)} (n : ℕ) :
    Measurable (fun x : K ↦ x.1 n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

private theorem measurable_coord_fun {K : Set (ℕ → ℤ)} (g : ℤ → ℝ) (n : ℕ) :
    Measurable (fun x : K ↦ g (x.1 n)) :=
  (measurable_of_countable g).comp (measurable_coord_apply n)

private theorem measurable_coordinate_tsum {K : Set (ℕ → ℤ)} (f : ℕ → ℤ → ℝ) :
    Measurable (fun x : K ↦ ∑' n : ℕ, f n (x.1 n)) :=
  Measurable.tsum fun n ↦ measurable_coord_fun (f n) n

private lemma shift_iterate_val {K : Set (ℕ → ℤ)}
    (hK_inv : Set.MapsTo (fun x n ↦ x (n + 1)) K K) (N : ℕ) (x : K) (m : ℕ) :
    (((fun y : K ↦ (⟨fun n ↦ y.1 (n + 1), hK_inv y.2⟩ : K))^[N] x).1 m) = x.1 (N + m) := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih (m + 1)]
    exact congrArg x.1 (by omega)

private def evalSignedGenerator {alphabet : Finset ℤ} (f : ℕ → ℤ → ℝ) :
    Bool × ℕ × alphabet → ℝ
  | (true, n, a) => f n a.1
  | (false, n, a) => -f n a.1

private def evalWord {alphabet : Finset ℤ} (f : ℕ → ℤ → ℝ)
    (L : List (Bool × ℕ × alphabet)) : ℝ :=
  (L.map (evalSignedGenerator f)).sum

private lemma evalWord_nil (alphabet : Finset ℤ) (f : ℕ → ℤ → ℝ) :
    evalWord (alphabet := alphabet) f [] = 0 :=
  rfl

private lemma evalWord_append {alphabet : Finset ℤ} (f : ℕ → ℤ → ℝ)
    (L₁ L₂ : List (Bool × ℕ × alphabet)) :
    evalWord f (L₁ ++ L₂) = evalWord f L₁ + evalWord f L₂ := by
  simp [evalWord]

private lemma evalWord_neg {alphabet : Finset ℤ} (f : ℕ → ℤ → ℝ)
    (L : List (Bool × ℕ × alphabet)) :
    evalWord f (L.map fun t ↦ (!t.1, t.2.1, t.2.2)) = -evalWord f L := by
  induction L with
  | nil => simp [evalWord]
  | cons t tl ih =>
    rcases t with ⟨b, n, a⟩
    cases b <;>
      simp [evalWord, evalSignedGenerator] at ih ⊢ <;>
      linarith

private lemma exists_word_finset_range_sum {alphabet : Finset ℤ} {K : Set (ℕ → ℤ)}
    (hK_alpha : K ⊆ {x | ∀ n, x n ∈ alphabet}) (f : ℕ → ℤ → ℝ) (x : K) (N : ℕ) :
    ∃ L : List (Bool × ℕ × alphabet),
      evalWord f L = ∑ k ∈ Finset.range N, f k (x.1 k) := by
  induction N with
  | zero => exact ⟨[], by simp [evalWord]⟩
  | succ N ih =>
    rcases ih with ⟨L, hL⟩
    refine ⟨L ++ [(true, N, ⟨x.1 N, hK_alpha x.2 N⟩)], ?_⟩
    rw [evalWord_append, hL, Finset.sum_range_succ]
    simp [evalWord, evalSignedGenerator]

/-- **Coordinate-series Jessen–Wintner purity law under tail triviality.**
Let `K ⊆ (ℕ → ℤ)` be a shift-invariant subset over a finite integer alphabet equipped with a
shift-invariant probability measure `μ` that is tail-trivial for the one-sided shift `σ`. If a
coordinate series `X x = ∑' n, f n (x.1 n)` converges `μ`-almost everywhere, then the pushforward
measure `μ.map X` on `ℝ` is pure. -/
theorem isPureRealMeasure_map_tsum_of_isTailTrivial
    {alphabet : Finset ℤ} {K : Set (ℕ → ℤ)}
    (hK_alpha : K ⊆ {x | ∀ n, x n ∈ alphabet})
    (hK_inv : Set.MapsTo (fun x n ↦ x (n + 1)) K K)
    {μ : Measure K} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (fun x : K ↦ ⟨fun n ↦ x.1 (n + 1), hK_inv x.2⟩) μ μ)
    (htail : IsTailTrivial (fun x : K ↦ ⟨fun n ↦ x.1 (n + 1), hK_inv x.2⟩) μ)
    {f : ℕ → ℤ → ℝ}
    (hsum : ∀ᵐ x ∂μ, Summable (fun n ↦ f n (x.1 n))) :
    IsPureRealMeasure (μ.map (fun x : K ↦ ∑' n : ℕ, f n (x.1 n))) := by
  let σ : K → K := fun x ↦ ⟨fun n ↦ x.1 (n + 1), hK_inv x.2⟩
  let X : K → ℝ := fun x ↦ ∑' n : ℕ, f n (x.1 n)
  have hX_meas : Measurable X := measurable_coordinate_tsum f
  have hν_fin : IsFiniteMeasure (μ.map X) := isFiniteMeasure_map μ X
  let W := List (Bool × ℕ × alphabet)
  let sat : Set ℝ → Set ℝ := fun S ↦ ⋃ L : W, (fun y : ℝ ↦ y + evalWord f L) ⁻¹' S
  have hsat_meas : ∀ {S : Set ℝ}, MeasurableSet S → MeasurableSet (sat S) := by
    intro S hS
    exact MeasurableSet.iUnion fun L ↦ (measurable_id.add measurable_const) hS
  have hsat_sub : ∀ S : Set ℝ, S ⊆ sat S := by
    intro S y hy
    refine mem_iUnion.mpr ⟨[], ?_⟩
    simpa [evalWord_nil alphabet f] using hy
  have hsat_cnt : ∀ {S : Set ℝ}, S.Countable → (sat S).Countable := by
    intro S hS
    refine countable_iUnion fun L ↦ ?_
    have heq : (fun y : ℝ ↦ y + evalWord f L) ⁻¹' S = (fun z : ℝ ↦ z - evalWord f L) '' S := by
      ext y
      simp [sub_eq_iff_eq_add]
    rw [heq]
    exact hS.image _
  have hsat_vol : ∀ {S : Set ℝ}, MeasurableSet S → (volume : Measure ℝ) S = 0 →
      (volume : Measure ℝ) (sat S) = 0 := by
    intro S _ hS0
    rw [measure_iUnion_null_iff]
    intro L
    rw [measure_preimage_add_right]
    exact hS0
  have hsat_shift : ∀ (S : Set ℝ) (L₀ : W) (y : ℝ),
      y + evalWord f L₀ ∈ sat S ↔ y ∈ sat S := by
    intro S L₀ y
    simp only [sat, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨L, hL⟩
      exact ⟨L₀ ++ L, by rwa [evalWord_append, ← add_assoc]⟩
    · rintro ⟨L, hL⟩
      refine ⟨(L₀.map fun t ↦ (!t.1, t.2.1, t.2.2)) ++ L, ?_⟩
      rw [evalWord_append, evalWord_neg]
      convert hL using 1
      ring
  refine isPureRealMeasure_of_zero_one_saturation sat hsat_meas hsat_sub hsat_cnt hsat_vol ?_
  intro S hS
  let C : ℕ → Set K := fun N ↦
    {y : K | Summable (fun m ↦ f (N + m) (y.1 m))} ∩
      (fun y : K ↦ ∑' m : ℕ, f (N + m) (y.1 m)) ⁻¹' sat S
  have hC_meas : ∀ N : ℕ, MeasurableSet (C N) := by
    intro N
    have hE_meas : MeasurableSet {y : K | Summable (fun m ↦ f (N + m) (y.1 m))} := by
      change MeasurableSet {y : K | ∃ c : ℝ,
        Tendsto (fun s : Finset ℕ ↦ ∑ m ∈ s, f (N + m) (y.1 m)) atTop (𝓝 c)}
      refine MeasureTheory.measurableSet_exists_tendsto fun s ↦ ?_
      exact Finset.measurable_sum s fun m _ ↦ measurable_coord_fun (f (N + m)) m
    have hT_meas : Measurable (fun y : K ↦ ∑' m : ℕ, f (N + m) (y.1 m)) :=
      Measurable.tsum fun m ↦ measurable_coord_fun (f (N + m)) m
    exact hE_meas.inter (hT_meas (hsat_meas hS))
  let B : Set K := C 0
  have hB_tail : ∀ N : ℕ, B = σ^[N] ⁻¹' C N := by
    intro N
    ext x
    simp only [B, C, zero_add, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    have hcoord : (fun m ↦ f (N + m) ((σ^[N] x).1 m)) = fun m ↦ f (m + N) (x.1 (m + N)) := by
      ext m
      rw [shift_iterate_val hK_inv N x m, add_comm]
    rw [hcoord]
    have hsum_iff : Summable (fun m ↦ f m (x.1 m)) ↔
        Summable (fun m ↦ f (m + N) (x.1 (m + N))) :=
      (_root_.summable_nat_add_iff N).symm
    rw [← hsum_iff]
    refine and_congr_right fun hx_sum ↦ ?_
    have hsplit : (∑ k ∈ Finset.range N, f k (x.1 k)) +
        (∑' m : ℕ, f (m + N) (x.1 (m + N))) = X x :=
      hx_sum.sum_add_tsum_nat_add N
    obtain ⟨L₀, hL₀⟩ := exists_word_finset_range_sum hK_alpha f x N
    change X x ∈ sat S ↔ (∑' m : ℕ, f (m + N) (x.1 (m + N))) ∈ sat S
    rw [← hsplit, ← hL₀, add_comm, hsat_shift]
  have hB_meas : MeasurableSet B := by
    rw [hB_tail 1, Function.iterate_one]
    exact hmp.measurable (hC_meas 1)
  have hE₀_compl : μ {x : K | Summable (fun n ↦ f n (x.1 n))}ᶜ = 0 := by
    rw [compl_ofPred]
    exact ae_iff.mp hsum
  rcases htail B hB_meas (fun N ↦ ⟨C N, hC_meas N, hB_tail N⟩) with hB0 | hBc0
  · left
    rw [Measure.map_apply hX_meas (hsat_meas hS)]
    have hsub : X ⁻¹' sat S ⊆ B ∪ {x : K | Summable (fun n ↦ f n (x.1 n))}ᶜ := by
      intro x hx
      by_cases hxs : Summable (fun n ↦ f n (x.1 n))
      · exact Or.inl ⟨by simpa using hxs, by simpa [X] using hx⟩
      · exact Or.inr hxs
    exact measure_mono_null hsub (measure_union_null hB0 hE₀_compl)
  · right
    rw [Measure.map_apply hX_meas (hsat_meas hS).compl]
    have hsub : X ⁻¹' (sat S)ᶜ ⊆ Bᶜ := by
      intro x hx hxB
      exact hx (by simpa [X] using hxB.2)
    exact measure_mono_null hsub hBc0

/-! ### Ergodic geometric-series purity law -/

/-- For a shift space `K` over a finite integer alphabet and any base `β > 1`, the geometric digit
series `∑' n, (x.1 n : ℝ) / β ^ (n + 1)` is summable at every point `x : K`. -/
theorem summable_geometric_digit
    {alphabet : Finset ℤ} {K : Set (ℕ → ℤ)}
    (hK_alpha : K ⊆ {x | ∀ n, x n ∈ alphabet})
    {β : ℝ} (hβ : 1 < β) (x : K) :
    Summable (fun n : ℕ ↦ (x.1 n : ℝ) / β ^ (n + 1)) := by
  let M : ℝ := ∑ a ∈ alphabet, |(a : ℝ)|
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hgeom : Summable (fun n : ℕ ↦ (M / β) * (β⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ)).mul_left _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  have hmem : x.1 n ∈ alphabet := hK_alpha x.2 n
  have habs : |(x.1 n : ℝ)| ≤ M :=
    Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun a _ ↦ abs_nonneg (a : ℝ)) hmem
  have hpow : (M / β) * (β⁻¹) ^ n = M / β ^ (n + 1) := by
    rw [pow_succ', inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 (n + 1)), hpow]
  exact div_le_div_of_nonneg_right habs (pow_nonneg hβ0.le _)

/-- For a shift space `K` over a finite integer alphabet and any base `β > 1`, the geometric digit
valuation `x ↦ ∑' n, (x.1 n : ℝ) / β ^ (n + 1)` is continuous on `K`. -/
theorem continuous_tsum_geometric_digit
    {alphabet : Finset ℤ} {K : Set (ℕ → ℤ)}
    (hK_alpha : K ⊆ {x | ∀ n, x n ∈ alphabet})
    {β : ℝ} (hβ : 1 < β) :
    Continuous (fun x : K ↦ ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1)) := by
  let M : ℝ := ∑ a ∈ alphabet, |(a : ℝ)|
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hgeom : Summable (fun n : ℕ ↦ (M / β) * (β⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ)).mul_left _
  refine continuous_tsum (fun n ↦ ?_) hgeom (fun n x ↦ ?_)
  · have hcoord : Continuous (fun x : K ↦ (x.1 n : ℝ)) :=
      continuous_bot.comp ((continuous_apply n).comp continuous_subtype_val)
    exact hcoord.div_const (β ^ (n + 1))
  · have hmem : x.1 n ∈ alphabet := hK_alpha x.2 n
    have habs : |(x.1 n : ℝ)| ≤ M :=
      Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun a _ ↦ abs_nonneg (a : ℝ)) hmem
    have hpow : (M / β) * (β⁻¹) ^ n = M / β ^ (n + 1) := by
      rw [pow_succ', inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 (n + 1)), hpow]
    exact div_le_div_of_nonneg_right habs (pow_nonneg hβ0.le _)

/-- For a shift space `K` over a finite integer alphabet and any base `β > 1`, the geometric digit
valuation `x ↦ ∑' n, (x.1 n : ℝ) / β ^ (n + 1)` is Borel measurable on `K`. -/
theorem measurable_tsum_geometric_digit
    {alphabet : Finset ℤ} {K : Set (ℕ → ℤ)}
    (hK_alpha : K ⊆ {x | ∀ n, x n ∈ alphabet})
    {β : ℝ} (hβ : 1 < β) :
    Measurable (fun x : K ↦ ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1)) :=
  (continuous_tsum_geometric_digit hK_alpha hβ).measurable

/-- Under the one-sided shift `σ`, the geometric digit valuation `φ` satisfies the affine
conjugacy identity `φ (σ x) = β * φ x - x.1 0` for every `x ∈ K`. -/
theorem tsum_geometric_digit_shift
    {alphabet : Finset ℤ} {K : Set (ℕ → ℤ)}
    (hK_alpha : K ⊆ {x | ∀ n, x n ∈ alphabet})
    (hK_inv : Set.MapsTo (fun x n ↦ x (n + 1)) K K)
    {β : ℝ} (hβ : 1 < β) (x : K) :
    (∑' n : ℕ, (((⟨fun m ↦ x.1 (m + 1), hK_inv x.2⟩ : K).1 n : ℝ) / β ^ (n + 1))) =
      β * (∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1)) - (x.1 0 : ℝ) := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hsum := summable_geometric_digit hK_alpha hβ x
  have hsplit := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add, pow_one] at hsplit
  have htail_eq : (∑' n : ℕ, (x.1 (n + 1) : ℝ) / β ^ (n + 1 + 1)) =
      β⁻¹ * (∑' n : ℕ, (x.1 (n + 1) : ℝ) / β ^ (n + 1)) := by
    rw [← tsum_mul_left]
    congr 1 with n
    rw [pow_succ']
    field_simp
  rw [htail_eq] at hsplit
  change (∑' n : ℕ, (x.1 (n + 1) : ℝ) / β ^ (n + 1)) =
    β * (∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1)) - (x.1 0 : ℝ)
  have hmul := congrArg (β * ·) hsplit
  field_simp at hmul
  linarith

private lemma countable_polynomial_int : Countable (Polynomial ℤ) := by
  let encode : Polynomial ℤ → List ℤ := fun P ↦
    List.ofFn fun i : Fin (P.natDegree + 1) ↦ P.coeff i.1
  refine Function.Injective.countable (f := encode) fun P Q hPQ ↦ ?_
  have hlen : P.natDegree + 1 = Q.natDegree + 1 := by
    simpa [encode] using congrArg List.length hPQ
  have hdeg : P.natDegree = Q.natDegree := Nat.add_right_cancel hlen
  ext n
  by_cases hn : n < P.natDegree + 1
  · have hnP : n < (encode P).length := by simpa [encode] using hn
    have hnQ : n < (encode Q).length := by simpa [encode, ← hdeg] using hn
    have hget := congrArg (fun L : List ℤ ↦ L[n]?) hPQ
    rw [List.getElem?_eq_getElem hnP, List.getElem?_eq_getElem hnQ] at hget
    have hval : (encode P)[n]'hnP = (encode Q)[n]'hnQ := Option.some.inj hget
    simpa only [encode, List.getElem_ofFn] using hval
  · have hP0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ0 : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, hQ0]

private lemma exists_zpow_neg_aeval_add {β : ℝ} (hβ : 0 < β)
    (c : ℤ) (m : ℤ) (k : ℕ) (P : Polynomial ℤ) :
    ∃ (k' : ℕ) (P' : Polynomial ℤ),
      (c : ℝ) * β ^ m + β ^ (-(k : ℤ)) * Polynomial.aeval β P =
        β ^ (-(k' : ℤ)) * Polynomial.aeval β P' := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  let k' : ℕ := k + m.natAbs
  have hnonneg : 0 ≤ m + (k' : ℤ) := by
    have habs : -(m.natAbs : ℤ) ≤ m := by
      have h1 : -|m| ≤ m := neg_abs_le m
      rwa [Int.abs_eq_natAbs] at h1
    omega
  let d : ℕ := (m + (k' : ℤ)).toNat
  have hd : (d : ℤ) = m + (k' : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨k', Polynomial.C c * Polynomial.X ^ d + Polynomial.X ^ m.natAbs * P, ?_⟩
  simp only [map_add, map_mul, eq_intCast, map_intCast, Polynomial.aeval_X_pow]
  have hm : β ^ m = β ^ (-(k' : ℤ)) * β ^ d := by
    rw [← zpow_natCast β d, ← zpow_add₀ hβ_ne, hd]
    congr 1
    omega
  have hk : β ^ (-(k : ℤ)) = β ^ (-(k' : ℤ)) * β ^ m.natAbs := by
    rw [← zpow_natCast β m.natAbs, ← zpow_add₀ hβ_ne]
    congr 1
    omega
  rw [hm, hk]
  ring

/-- **Ergodic geometric-series purity law.**
Let `K ⊆ (ℕ → ℤ)` be a shift-invariant subset over a finite integer alphabet, let `β > 1`, and
let `μ` be a shift-ergodic Borel probability measure on `K`. Then the pushforward of `μ` under the
geometric digit valuation `φ x = ∑' n, (x.1 n : ℝ) / β ^ (n + 1)` is pure (either absolutely
continuous with respect to Lebesgue measure, purely singular continuous, or purely atomic). -/
theorem isPureRealMeasure_map_geometric_of_ergodic
    {alphabet : Finset ℤ} {K : Set (ℕ → ℤ)}
    (hK_alpha : K ⊆ {x | ∀ n, x n ∈ alphabet})
    (hK_inv : Set.MapsTo (fun x n ↦ x (n + 1)) K K)
    {β : ℝ} (hβ : 1 < β)
    {μ : Measure K} [IsProbabilityMeasure μ]
    (herg : Ergodic (fun x : K ↦ ⟨fun n ↦ x.1 (n + 1), hK_inv x.2⟩) μ) :
    IsPureRealMeasure (μ.map (fun x : K ↦ ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1))) := by
  let σ : K → K := fun x ↦ ⟨fun n ↦ x.1 (n + 1), hK_inv x.2⟩
  let φ : K → ℝ := fun x ↦ ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ_ne : β ≠ 0 := hβ0.ne'
  have hφ_meas : Measurable φ := measurable_tsum_geometric_digit hK_alpha hβ
  have hν_fin : IsFiniteMeasure (μ.map φ) := isFiniteMeasure_map μ φ
  have hpoly_cnt : Countable (Polynomial ℤ) := countable_polynomial_int
  let Idx := ℤ × ℕ × Polynomial ℤ
  let aff : Idx → ℝ → ℝ := fun ⟨m, k, P⟩ y ↦
    β ^ m * y + β ^ (-(k : ℤ)) * Polynomial.aeval β P
  let sat : Set ℝ → Set ℝ := fun S ↦ ⋃ idx : Idx, aff idx ⁻¹' S
  have hsat_meas : ∀ {S : Set ℝ}, MeasurableSet S → MeasurableSet (sat S) := by
    intro S hS
    refine MeasurableSet.iUnion fun ⟨m, k, P⟩ ↦ ?_
    exact ((measurable_const.mul measurable_id).add measurable_const) hS
  have hsat_sub : ∀ S : Set ℝ, S ⊆ sat S := by
    intro S y hy
    refine mem_iUnion.mpr ⟨(0, 0, 0), ?_⟩
    simpa [aff] using hy
  have hsat_cnt : ∀ {S : Set ℝ}, S.Countable → (sat S).Countable := by
    intro S hS
    refine countable_iUnion fun ⟨m, k, P⟩ ↦ ?_
    have hbm : β ^ m ≠ 0 := zpow_ne_zero m hβ_ne
    have heq : aff (m, k, P) ⁻¹' S =
        (fun z : ℝ ↦ (β ^ m)⁻¹ * (z - β ^ (-(k : ℤ)) * Polynomial.aeval β P)) '' S := by
      ext y
      simp only [aff, mem_preimage, mem_image]
      constructor
      · intro hy
        refine ⟨β ^ m * y + β ^ (-(k : ℤ)) * Polynomial.aeval β P, hy, ?_⟩
        field_simp
        ring
      · rintro ⟨z, hz, rfl⟩
        have : β ^ m * ((β ^ m)⁻¹ * (z - β ^ (-(k : ℤ)) * Polynomial.aeval β P)) +
            β ^ (-(k : ℤ)) * Polynomial.aeval β P = z := by
          field_simp
          ring
        rwa [this]
    rw [heq]
    exact hS.image _
  have hsat_vol : ∀ {S : Set ℝ}, MeasurableSet S → (volume : Measure ℝ) S = 0 →
      (volume : Measure ℝ) (sat S) = 0 := by
    intro S _ hS0
    rw [measure_iUnion_null_iff]
    rintro ⟨m, k, P⟩
    have hbm : β ^ m ≠ 0 := zpow_ne_zero m hβ_ne
    let r : ℝ := β ^ (-(k : ℤ)) * Polynomial.aeval β P
    have heq : aff (m, k, P) ⁻¹' S = (β ^ m)⁻¹ • ((fun z : ℝ ↦ z + r) ⁻¹' S) := by
      ext y
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hbm), inv_inv]
      simp [aff, r, smul_eq_mul]
    rw [heq, Measure.addHaar_smul volume (β ^ m)⁻¹, measure_preimage_add_right, hS0, mul_zero]
  refine isPureRealMeasure_of_zero_one_saturation sat hsat_meas hsat_sub hsat_cnt hsat_vol ?_
  intro S hS
  have hinv : σ ⁻¹' (φ ⁻¹' sat S) = φ ⁻¹' sat S := by
    ext x
    simp only [mem_preimage, sat, mem_iUnion]
    have hshift : φ (σ x) = β * φ x - (x.1 0 : ℝ) :=
      tsum_geometric_digit_shift hK_alpha hK_inv hβ x
    constructor
    · rintro ⟨⟨m, k, P⟩, hmem⟩
      dsimp only [aff] at hmem
      rw [hshift] at hmem
      obtain ⟨k', P', hcomb⟩ := exists_zpow_neg_aeval_add hβ0 (-x.1 0) m k P
      refine ⟨(m + 1, k', P'), ?_⟩
      dsimp only [aff]
      have hlin : β ^ (m + 1) * φ x + β ^ (-(k' : ℤ)) * Polynomial.aeval β P' =
          β ^ m * (β * φ x - (x.1 0 : ℝ)) + β ^ (-(k : ℤ)) * Polynomial.aeval β P := by
        rw [zpow_add_one₀ hβ_ne, ← hcomb, Int.cast_neg]
        ring
      rwa [hlin]
    · rintro ⟨⟨m, k, P⟩, hmem⟩
      dsimp only [aff] at hmem
      have hrev : φ x = β ^ (-1 : ℤ) * φ (σ x) + (x.1 0 : ℝ) * β ^ (-1 : ℤ) := by
        rw [zpow_neg_one, hshift]
        field_simp
        ring
      rw [hrev] at hmem
      obtain ⟨k', P', hcomb⟩ := exists_zpow_neg_aeval_add hβ0 (x.1 0) (m - 1) k P
      refine ⟨(m - 1, k', P'), ?_⟩
      dsimp only [aff]
      have hlin : β ^ (m - 1) * φ (σ x) + β ^ (-(k' : ℤ)) * Polynomial.aeval β P' =
          β ^ m * (β ^ (-1 : ℤ) * φ (σ x) + (x.1 0 : ℝ) * β ^ (-1 : ℤ)) +
            β ^ (-(k : ℤ)) * Polynomial.aeval β P := by
        have hm1 : β ^ m * β ^ (-1 : ℤ) = β ^ (m - 1) := by
          rw [← zpow_add₀ hβ_ne]
          congr 1
        rw [← hcomb]
        calc
          β ^ (m - 1) * φ (σ x) +
              ((x.1 0 : ℝ) * β ^ (m - 1) + β ^ (-(k : ℤ)) * Polynomial.aeval β P)
            = (β ^ m * β ^ (-1 : ℤ)) * φ (σ x) +
                ((x.1 0 : ℝ) * (β ^ m * β ^ (-1 : ℤ)) +
                  β ^ (-(k : ℤ)) * Polynomial.aeval β P) := by rw [hm1]
          _ = β ^ m * (β ^ (-1 : ℤ) * φ (σ x) + (x.1 0 : ℝ) * β ^ (-1 : ℤ)) +
                β ^ (-(k : ℤ)) * Polynomial.aeval β P := by ring
      rwa [hlin]
  have hpre_meas : MeasurableSet (φ ⁻¹' sat S) := hφ_meas (hsat_meas hS)
  have hae_inv : σ ⁻¹' (φ ⁻¹' sat S) =ᵐ[μ] φ ⁻¹' sat S :=
    Filter.Eventually.of_forall fun x ↦ by rw [hinv]
  rcases herg.measure_self_or_compl_eq_zero hpre_meas.nullMeasurableSet hae_inv with h0 | hc0
  · left
    rwa [Measure.map_apply hφ_meas (hsat_meas hS)]
  · right
    rw [Measure.map_apply hφ_meas (hsat_meas hS).compl]
    exact hc0

/-! ### Explicit period-2 ergodic counterexample for non-stationary coordinate series -/

private noncomputable def circleRep (u : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 u : ℝ)

private lemma circleRep_nonneg (u : UnitAddCircle) : 0 ≤ circleRep u :=
  (AddCircle.equivIco (1 : ℝ) 0 u).2.1

private lemma circleRep_lt_one (u : UnitAddCircle) : circleRep u < 1 :=
  lt_of_lt_of_eq (AddCircle.equivIco (1 : ℝ) 0 u).2.2 (zero_add (1 : ℝ))

private lemma coe_circleRep (u : UnitAddCircle) : (circleRep u : UnitAddCircle) = u :=
  AddCircle.coe_equivIco

private lemma measurable_circleRep : Measurable circleRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private noncomputable def circleBit (u : UnitAddCircle) : ℤ :=
  if circleRep u < 1 / 2 then 0 else 1

private lemma measurable_circleBit : Measurable circleBit := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_circleRep measurable_const

private lemma circleRep_two_nsmul (u : UnitAddCircle) :
    circleRep ((2 : ℕ) • u) = 2 * circleRep u - (circleBit u : ℝ) := by
  have h0 : 0 ≤ circleRep u := circleRep_nonneg u
  have h1 : circleRep u < 1 := circleRep_lt_one u
  let y : ℝ := 2 * circleRep u - (circleBit u : ℝ)
  have hy_mem : y ∈ Ico (0 : ℝ) (0 + 1) := by
    simp only [y, circleBit]
    split_ifs with hlt
    · simp only [Int.cast_zero, sub_zero, mem_Ico]
      constructor <;> linarith
    · simp only [Int.cast_one, mem_Ico]
      constructor <;> linarith
  have hy_coe : (y : UnitAddCircle) = (2 : ℕ) • u := by
    have htwo : ((2 * circleRep u : ℝ) : UnitAddCircle) = (2 : ℕ) • u := by
      have : (2 * circleRep u : ℝ) = circleRep u + circleRep u := by ring
      rw [this, QuotientAddGroup.mk_add, coe_circleRep, two_smul]
    simp only [y, circleBit]
    split_ifs with hlt
    · simpa using htwo
    · rw [Int.cast_one, QuotientAddGroup.mk_sub, htwo, AddCircle.coe_period, sub_zero]
  change (AddCircle.equivIco (1 : ℝ) 0 ((2 : ℕ) • u) : ℝ) = y
  rw [← hy_coe, AddCircle.equivIco_coe_of_mem hy_mem]

private lemma map_circleRep_volume :
    (volume : Measure UnitAddCircle).map circleRep = volume.restrict (Icc (0 : ℝ) 1) := by
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [← hmp.map_eq, Measure.map_map measurable_circleRep AddCircle.measurable_mk']
  have hIoo_Ioc : (volume : Measure ℝ).restrict (Ioo 0 (0 + 1)) =
      (volume : Measure ℝ).restrict (Ioc 0 (0 + 1)) :=
    restrict_Ioo_eq_restrict_Ioc
  rw [← hIoo_Ioc, zero_add]
  have hae : (circleRep ∘ ((↑) : ℝ → UnitAddCircle)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_Ico : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx.1.le, by simpa using hx.2⟩
    exact AddCircle.equivIco_coe_of_mem hx_Ico
  rw [Measure.map_congr hae, Measure.map_id, restrict_Ioo_eq_restrict_Icc]

private def skewDoubling (p : UnitAddCircle × Bool) : UnitAddCircle × Bool :=
  (if p.2 then (2 : ℕ) • p.1 else p.1, !p.2)

private lemma measurable_skewDoubling : Measurable skewDoubling := by
  refine Measurable.prodMk ?_ ((measurable_of_countable Bool.not).comp measurable_snd)
  refine Measurable.ite (measurable_snd (measurableSet_singleton true)) ?_ measurable_fst
  exact (continuous_nsmul 2).measurable.comp measurable_fst

private noncomputable def skewBaseMeasure : Measure (UnitAddCircle × Bool) :=
  (1 / 2 : ℝ≥0∞) • (volume : Measure UnitAddCircle).map (fun u ↦ (u, false)) +
    (1 / 2 : ℝ≥0∞) • (volume : Measure UnitAddCircle).map (fun u ↦ (u, true))

private lemma isProbabilityMeasure_skewBaseMeasure : IsProbabilityMeasure skewBaseMeasure := by
  refine ⟨?_⟩
  have huniv : (volume : Measure UnitAddCircle) univ = 1 := by simp
  have hm₀ : Measurable (fun u : UnitAddCircle ↦ (u, false)) :=
    measurable_id.prodMk measurable_const
  have hm₁ : Measurable (fun u : UnitAddCircle ↦ (u, true)) :=
    measurable_id.prodMk measurable_const
  simp [skewBaseMeasure, Measure.map_apply hm₀ MeasurableSet.univ,
    Measure.map_apply hm₁ MeasurableSet.univ, huniv, ENNReal.inv_two_add_inv_two]

private lemma map_smul_ennreal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (ν : Measure α) {g : α → β} (hg : Measurable g) :
    (c • ν).map g = c • (ν.map g) := by
  ext s hs
  simp [Measure.map_apply hg hs]

private lemma measurePreserving_skewDoubling :
    MeasurePreserving skewDoubling skewBaseMeasure skewBaseMeasure := by
  refine ⟨measurable_skewDoubling, ?_⟩
  have hm₀ : Measurable (fun u : UnitAddCircle ↦ (u, false)) :=
    measurable_id.prodMk measurable_const
  have hm₁ : Measurable (fun u : UnitAddCircle ↦ (u, true)) :=
    measurable_id.prodMk measurable_const
  have htwo_mp : MeasurePreserving (fun u : UnitAddCircle ↦ (2 : ℕ) • u) volume volume :=
    (AddCircle.ergodic_nsmul (T := (1 : ℝ)) one_lt_two).toMeasurePreserving
  simp only [skewBaseMeasure, Measure.map_add _ _ measurable_skewDoubling,
    map_smul_ennreal _ _ measurable_skewDoubling,
    Measure.map_map measurable_skewDoubling hm₀,
    Measure.map_map measurable_skewDoubling hm₁]
  have hc₀ : skewDoubling ∘ (fun u : UnitAddCircle ↦ (u, false)) = fun u ↦ (u, true) := rfl
  have hc₁ : skewDoubling ∘ (fun u : UnitAddCircle ↦ (u, true)) =
      (fun u : UnitAddCircle ↦ (u, false)) ∘ (fun u : UnitAddCircle ↦ (2 : ℕ) • u) := rfl
  rw [hc₀, hc₁, ← Measure.map_map hm₀ htwo_mp.measurable, htwo_mp.map_eq, add_comm]

private lemma ergodic_skewDoubling : Ergodic skewDoubling skewBaseMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_skewDoubling fun E hE hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  have hm₀ : Measurable (fun u : UnitAddCircle ↦ (u, false)) :=
    measurable_id.prodMk measurable_const
  have hm₁ : Measurable (fun u : UnitAddCircle ↦ (u, true)) :=
    measurable_id.prodMk measurable_const
  let E₀ : Set UnitAddCircle := (fun u ↦ (u, false)) ⁻¹' E
  let E₁ : Set UnitAddCircle := (fun u ↦ (u, true)) ⁻¹' E
  have hE₀_meas : MeasurableSet E₀ := hm₀ hE
  have hE₀_eq_E₁ : E₀ = E₁ := by
    ext u
    have hmem := Set.ext_iff.mp hinv (u, false)
    simpa [E₀, E₁, skewDoubling] using hmem.symm
  have hE₀_inv : (fun u : UnitAddCircle ↦ (2 : ℕ) • u) ⁻¹' E₀ = E₀ := by
    ext u
    have hmem := Set.ext_iff.mp hinv (u, true)
    have h1 : ((2 : ℕ) • u) ∈ E₀ ↔ (u, true) ∈ E := by
      simpa [E₀, skewDoubling] using hmem
    change ((2 : ℕ) • u) ∈ E₀ ↔ u ∈ E₀
    have h2 : (u, true) ∈ E ↔ u ∈ E₁ := Iff.rfl
    rw [h1, h2, ← hE₀_eq_E₁]
  have herg₂ := AddCircle.ergodic_nsmul (T := (1 : ℝ)) one_lt_two
  have hae_inv : (fun u : UnitAddCircle ↦ (2 : ℕ) • u) ⁻¹' E₀ =ᵐ[volume] E₀ :=
    Filter.Eventually.of_forall fun u ↦ by rw [hE₀_inv]
  rcases herg₂.measure_self_or_compl_eq_zero hE₀_meas.nullMeasurableSet hae_inv with h0 | hc0
  · left
    rw [ae_eq_empty]
    have h1 : (volume : Measure UnitAddCircle) E₁ = 0 := hE₀_eq_E₁ ▸ h0
    simp [skewBaseMeasure, Measure.map_apply hm₀ hE, Measure.map_apply hm₁ hE, E₀, E₁, h0, h1]
  · right
    have : IsProbabilityMeasure skewBaseMeasure := isProbabilityMeasure_skewBaseMeasure
    rw [ae_eq_univ]
    have h1 : (volume : Measure UnitAddCircle) E₁ᶜ = 0 := hE₀_eq_E₁ ▸ hc0
    have hpre₀ : (fun u : UnitAddCircle ↦ (u, false)) ⁻¹' Eᶜ = E₀ᶜ := rfl
    have hpre₁ : (fun u : UnitAddCircle ↦ (u, true)) ⁻¹' Eᶜ = E₁ᶜ := rfl
    simp [skewBaseMeasure, Measure.map_apply hm₀ hE.compl, Measure.map_apply hm₁ hE.compl,
      hpre₀, hpre₁, hc0, h1]

private noncomputable def skewDigit (p : UnitAddCircle × Bool) : ℤ :=
  if p.2 then 0 else 1 + circleBit p.1

private lemma skewDigit_mem (p : UnitAddCircle × Bool) :
    skewDigit p ∈ ({0, 1, 2} : Finset ℤ) := by
  simp only [skewDigit, circleBit]
  split_ifs <;> decide

private lemma measurable_skewDigit : Measurable skewDigit := by
  refine Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const ?_
  exact measurable_const.add (measurable_circleBit.comp measurable_fst)

private noncomputable def skewCoding (p : UnitAddCircle × Bool) :
    {x : ℕ → ℤ | ∀ n, x n ∈ ({0, 1, 2} : Finset ℤ)} :=
  ⟨fun n ↦ skewDigit (skewDoubling^[n] p), fun _ ↦ skewDigit_mem _⟩

private lemma measurable_skewCoding : Measurable skewCoding := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun n ↦ ?_)
  exact measurable_skewDigit.comp (measurable_skewDoubling.iterate n)

private lemma skewDoubling_iterate_two_mul (k : ℕ) (u : UnitAddCircle) (b : Bool) :
    skewDoubling^[2 * k] (u, b) = ((2 ^ k : ℕ) • u, b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hstep, Function.iterate_add_apply, ih]
    have hsq : ∀ v : UnitAddCircle, skewDoubling^[2] (v, b) = ((2 : ℕ) • v, b) := by
      intro v
      cases b <;> rfl
    rw [hsq, ← mul_smul, pow_succ']

private noncomputable def counterexampleTerm (n : ℕ) (a : ℤ) : ℝ :=
  if Even n then
    if a = 2 then (1 / 2 : ℝ) ^ (n / 2 + 1) else 0
  else 0

private lemma counterexampleTerm_two_mul_add_one (k : ℕ) (a : ℤ) :
    counterexampleTerm (2 * k + 1) a = 0 := by
  have hnot : ¬ Even (2 * k + 1) := by
    rw [Nat.even_add_one, not_not]
    exact even_two_mul k
  simp [counterexampleTerm, hnot]

private lemma summable_counterexampleTerm_even (g : ℕ → ℤ) :
    Summable (fun k : ℕ ↦ counterexampleTerm (2 * k) (g k)) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hev : Even (2 * k) := even_two_mul k
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [counterexampleTerm, hev, ↓reduceIte, hdiv]
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ']
  · rw [norm_zero]
    positivity

private lemma summable_counterexampleTerm (g : ℕ → ℤ) :
    Summable (fun n : ℕ ↦ counterexampleTerm n (g n)) := by
  apply Summable.even_add_odd
  · exact summable_counterexampleTerm_even fun k ↦ g (2 * k)
  · simp only [counterexampleTerm_two_mul_add_one]
    exact summable_zero

private lemma tsum_counterexampleTerm_eq_even (g : ℕ → ℤ) :
    (∑' n : ℕ, counterexampleTerm n (g n)) =
      ∑' k : ℕ, counterexampleTerm (2 * k) (g (2 * k)) := by
  have heven : Summable (fun k : ℕ ↦ counterexampleTerm (2 * k) (g (2 * k))) :=
    summable_counterexampleTerm_even fun k ↦ g (2 * k)
  have hodd : Summable (fun k : ℕ ↦ counterexampleTerm (2 * k + 1) (g (2 * k + 1))) := by
    simp only [counterexampleTerm_two_mul_add_one]
    exact summable_zero
  have hsplit := (tsum_even_add_odd (f := fun n ↦ counterexampleTerm n (g n)) heven hodd).symm
  simpa [counterexampleTerm_two_mul_add_one] using hsplit

private lemma tsum_counterexampleTerm_true (u : UnitAddCircle) :
    (∑' n : ℕ, counterexampleTerm n ((skewCoding (u, true)).1 n)) = 0 := by
  have hzero : ∀ n : ℕ, counterexampleTerm n ((skewCoding (u, true)).1 n) = 0 := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hdig : (skewCoding (u, true)).1 (2 * k) = 0 := by
        simp [skewCoding, skewDoubling_iterate_two_mul, skewDigit]
      simp [counterexampleTerm, hdig]
    · exact counterexampleTerm_two_mul_add_one k _
  simp [hzero]

private lemma tsum_counterexampleTerm_false (u : UnitAddCircle) :
    (∑' n : ℕ, counterexampleTerm n ((skewCoding (u, false)).1 n)) = circleRep u := by
  rw [tsum_counterexampleTerm_eq_even ((skewCoding (u, false)).1)]
  have heven : Summable (fun k : ℕ ↦
      counterexampleTerm (2 * k) ((skewCoding (u, false)).1 (2 * k))) :=
    summable_counterexampleTerm_even fun k ↦ (skewCoding (u, false)).1 (2 * k)
  let a : ℕ → ℝ := fun k ↦ circleRep ((2 ^ k : ℕ) • u) * (1 / 2 : ℝ) ^ k
  have hterm : ∀ k : ℕ,
      counterexampleTerm (2 * k) ((skewCoding (u, false)).1 (2 * k)) = a k - a (k + 1) := by
    intro k
    have hev : Even (2 * k) := even_two_mul k
    have hdiv : (2 * k) / 2 = k := by omega
    have hgk : (skewCoding (u, false)).1 (2 * k) = 1 + circleBit ((2 ^ k : ℕ) • u) := by
      simp [skewCoding, skewDoubling_iterate_two_mul, skewDigit]
    have hbit : (if 1 + circleBit ((2 ^ k : ℕ) • u) = 2 then (1 / 2 : ℝ) ^ (k + 1) else 0) =
        (circleBit ((2 ^ k : ℕ) • u) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
      simp only [circleBit]
      split_ifs <;> first | omega | ring
    have hstep : circleRep ((2 ^ (k + 1) : ℕ) • u) =
        2 * circleRep ((2 ^ k : ℕ) • u) - (circleBit ((2 ^ k : ℕ) • u) : ℝ) := by
      have hmul : ((2 ^ (k + 1) : ℕ) • u) = (2 : ℕ) • ((2 ^ k : ℕ) • u) := by
        rw [pow_succ', mul_smul]
      rw [hmul, circleRep_two_nsmul]
    simp only [counterexampleTerm, hev, ↓reduceIte, hdiv, hgk, hbit, a]
    rw [hstep, pow_succ']
    ring
  have hhas : HasSum (fun k : ℕ ↦ a k - a (k + 1)) (circleRep u) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hsum_tel : ∀ N : ℕ, (∑ k ∈ Finset.range N, (a k - a (k + 1))) = a 0 - a N := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      simp_rw [hsum_tel]
      have ha0 : a 0 = circleRep u := by simp [a]
      rw [ha0]
      suffices Tendsto a atTop (𝓝 0) by
        simpa using tendsto_const_nhds.sub this
      refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
      · exact mul_nonneg (circleRep_nonneg _) (by positivity)
      · calc
          a N = circleRep ((2 ^ N : ℕ) • u) * (1 / 2 : ℝ) ^ N := rfl
          _ ≤ 1 * (1 / 2 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right (circleRep_lt_one _).le (by positivity)
          _ = (1 / 2 : ℝ) ^ N := one_mul _
    · have hnorm_eq : (fun k : ℕ ↦ ‖a k - a (k + 1)‖) =
          fun k : ℕ ↦ counterexampleTerm (2 * k) ((skewCoding (u, false)).1 (2 * k)) := by
        ext k
        rw [← hterm k, Real.norm_eq_abs, abs_of_nonneg]
        simp only [counterexampleTerm]
        split_ifs <;> positivity
      rw [hnorm_eq]
      exact heven
  simp_rw [hterm]
  exact hhas.tsum_eq

/-- **Counterexample to the coordinate-series purity lemma under ergodicity alone.**
On the full shift `K = {0, 1, 2}^ℕ` with shift `σ`, there exist a shift-invariant, shift-ergodic
Borel probability measure `μ` and a non-stationary coordinate function `f : ℕ → ℤ → ℝ` such that
`∑' n, f n (x.1 n)` converges everywhere on `K`, while its pushforward distribution equals the
mixed measure `(1 / 2) • δ_0 + (1 / 2) • λ|_{[0, 1]}` and is therefore not pure. -/
theorem exists_ergodic_coordinate_series_not_isPureRealMeasure :
    let K : Set (ℕ → ℤ) := {x : ℕ → ℤ | ∀ n, x n ∈ ({0, 1, 2} : Finset ℤ)}
    let σ : K → K := fun x ↦ ⟨fun n ↦ x.1 (n + 1), fun n ↦ x.2 (n + 1)⟩
    ∃ (μ : Measure K) (_ : IsProbabilityMeasure μ) (f : ℕ → ℤ → ℝ),
      MeasurePreserving σ μ μ ∧
      Ergodic σ μ ∧
      (∀ x : K, Summable (fun n ↦ f n (x.1 n))) ∧
      μ.map (fun x : K ↦ ∑' n : ℕ, f n (x.1 n)) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          (1 / 2 : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1)) ∧
      ¬ IsPureRealMeasure (μ.map (fun x : K ↦ ∑' n : ℕ, f n (x.1 n))) := by
  intro K σ
  have hσ_meas : Measurable σ :=
    Measurable.subtype_mk (measurable_pi_iff.mpr fun n ↦ measurable_coord_apply (n + 1))
  have : IsProbabilityMeasure skewBaseMeasure := isProbabilityMeasure_skewBaseMeasure
  let μ : Measure K := skewBaseMeasure.map skewCoding
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_skewCoding.aemeasurable).mpr
      isProbabilityMeasure_skewBaseMeasure
  have hsemiconj : Semiconj skewCoding skewDoubling σ := by
    intro p
    apply Subtype.ext
    ext n
    simp [σ, skewCoding, Function.iterate_succ_apply]
  have hΦ_mp : MeasurePreserving skewCoding skewBaseMeasure μ := ⟨measurable_skewCoding, rfl⟩
  have herg : Ergodic σ μ :=
    hΦ_mp.ergodic_of_ergodic_semiconj ergodic_skewDoubling hσ_meas hsemiconj
  let X : K → ℝ := fun x ↦ ∑' n : ℕ, counterexampleTerm n (x.1 n)
  have hX_meas : Measurable X := measurable_coordinate_tsum counterexampleTerm
  have hmap : μ.map X =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 2 : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hm₀ : Measurable (fun u : UnitAddCircle ↦ (u, false)) :=
      measurable_id.prodMk measurable_const
    have hm₁ : Measurable (fun u : UnitAddCircle ↦ (u, true)) :=
      measurable_id.prodMk measurable_const
    rw [show μ = skewBaseMeasure.map skewCoding from rfl,
      Measure.map_map hX_meas measurable_skewCoding]
    simp only [skewBaseMeasure,
      Measure.map_add _ _ (hX_meas.comp measurable_skewCoding),
      map_smul_ennreal _ _ (hX_meas.comp measurable_skewCoding),
      Measure.map_map (hX_meas.comp measurable_skewCoding) hm₀,
      Measure.map_map (hX_meas.comp measurable_skewCoding) hm₁]
    have hc_false : (X ∘ skewCoding) ∘ (fun u : UnitAddCircle ↦ (u, false)) = circleRep := by
      ext u
      exact tsum_counterexampleTerm_false u
    have hc_true : (X ∘ skewCoding) ∘ (fun u : UnitAddCircle ↦ (u, true)) = fun _ ↦ (0 : ℝ) := by
      ext u
      exact tsum_counterexampleTerm_true u
    have huniv : (volume : Measure UnitAddCircle) univ = 1 := by simp
    rw [hc_false, hc_true, map_circleRep_volume, Measure.map_const, huniv, one_smul, add_comm]
  have hnot_pure : ¬ IsPureRealMeasure (μ.map X) := by
    rw [hmap]
    intro hpure
    let ν : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 2 : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1))
    have hatom : ∃ x : ℝ, ν {x} ≠ 0 := by
      refine ⟨0, ?_⟩
      have hge : (1 / 2 : ℝ≥0∞) ≤ ν {0} := by
        simp [ν]
      exact ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans_le hge).ne'
    obtain ⟨S, hS_cnt, hS_compl⟩ := hpure.isPureAtomicMeasure_of_exists_atom hatom
    have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hsc_zero : (volume.restrict (Icc (0 : ℝ) 1)) Sᶜ = 0 := by
      have hadd : (1 / 2 : ℝ≥0∞) * (Measure.dirac (0 : ℝ) Sᶜ) +
          (1 / 2 : ℝ≥0∞) * (volume.restrict (Icc (0 : ℝ) 1) Sᶜ) = 0 := by
        simpa [ν] using hS_compl
      exact (mul_eq_zero.mp (add_eq_zero.mp hadd).2).resolve_left hhalf_ne
    have hs_zero : (volume.restrict (Icc (0 : ℝ) 1)) S = 0 :=
      hS_cnt.measure_zero _
    have huniv_zero : (volume.restrict (Icc (0 : ℝ) 1)) univ = 0 := by
      rw [← union_compl_self S]
      exact measure_union_null hs_zero hsc_zero
    have huniv_one : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
      simp [Real.volume_Icc]
    exact one_ne_zero (huniv_one.symm.trans huniv_zero)
  exact ⟨μ, hμ_prob, counterexampleTerm, herg.toMeasurePreserving, herg,
    fun x ↦ summable_counterexampleTerm x.1, hmap, hnot_pure⟩

end Papers.arxiv_1908_09023
