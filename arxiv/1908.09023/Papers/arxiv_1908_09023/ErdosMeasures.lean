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

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_1908_09023.ShiftMixing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Generalized Erdős Valuation Maps, Measures, Weak Approximation, and Purity Law

This module formalizes the geometric digit valuation maps $\phi_{\mathcal{L}}^+$, $\phi_I^+$, and
$\phi^+$, the generalized Erdős pushforward measures $\nu_I = (\phi_I^+)_*(\mu_I^+)$ and
$\nu = (\phi^+)_*(\mu^+)$, absolute continuity $\nu_I \ll \nu$, weak approximation of $\nu_I$ by
uniform empirical point-mass averages over accepting walks and recognized words of length $n$, and
the Section 5 Jessen–Wintner purity specializations for $\nu$ and $\nu_I$ in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_1908_09023.phiLang`, `Papers.arxiv_1908_09023.phiInitial`,
  `Papers.arxiv_1908_09023.phiPlus`: finite-word and infinite-shift base-$\beta$ valuation maps.
* `Papers.arxiv_1908_09023.initialErdosMeasure`, `Papers.arxiv_1908_09023.erdosMeasure`:
  generalized Erdős probability measures $\nu_I$ and $\nu$ on $\mathbb{R}$.
* `Papers.arxiv_1908_09023.absolutelyContinuous_initialErdosMeasure_erdosMeasure`:
  $\nu_I \ll \nu$.
* `Papers.arxiv_1908_09023.tendsto_integral_empiricalWalkErdosMeasure`,
  `Papers.arxiv_1908_09023.IsDeterministicAutomaton.tendsto_integral_empiricalWordErdosMeasure`:
  weak convergence of finite-length empirical averages to $\nu_I$.
* `Papers.arxiv_1908_09023.isPureRealMeasure_erdosMeasure`,
  `Papers.arxiv_1908_09023.isPureRealMeasure_initialErdosMeasure`: purity of $\nu$ and $\nu_I$.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 5 (`Sofic.tex`, lines 423–525, Equations (13) and (14), Theorem 1 first part, and
  Lemma 1).

## Formalization Notes

* In `Sofic.tex` lines 455–459, the empirical sum over recognized words $w \in \mathcal{L}_n$
  coincides with the empirical sum over accepting walks of length $n$ when `A` is deterministic;
  both forms are proved below.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Matrix Topology

namespace Papers.arxiv_1908_09023

section ValuationMaps

variable {V : Type*}

/-- Finite-word base-`β` geometric valuation
`φ_L^+(x_1, …, x_n) = ∑_{k=0}^{n-1} x_{k+1} / β^(k + 1)` (Equation (13)). -/
noncomputable def phiLang (β : ℝ) (w : List ℤ) : ℝ :=
  ∑ k : Fin w.length, (w[k.1] : ℝ) / β ^ ((k : ℕ) + 1)

/-- Definitional unfolding of `phiLang`. -/
theorem phiLang_def (β : ℝ) (w : List ℤ) :
    phiLang β w = ∑ k : Fin w.length, (w[k.1] : ℝ) / β ^ ((k : ℕ) + 1) := by
  rfl

/-- Evaluating `phiLang` on the empty word gives `0`. -/
@[simp, grind =]
theorem phiLang_nil (β : ℝ) : phiLang β [] = 0 := by
  simp [phiLang]

/-- Evaluating `phiLang` on `a :: w` shifts `phiLang β w` by `1 / β`. -/
theorem phiLang_cons {β : ℝ} (hβ : β ≠ 0) (a : ℤ) (w : List ℤ) :
    phiLang β (a :: w) = (a : ℝ) / β + phiLang β w / β := by
  rw [phiLang_def]
  change (∑ k : Fin (w.length + 1), ((a :: w)[k.1] : ℝ) / β ^ ((k : ℕ) + 1)) =
    (a : ℝ) / β + phiLang β w / β
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, pow_one, List.getElem_cons_zero, Fin.val_succ,
    List.getElem_cons_succ]
  congr 1
  rw [phiLang_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have _ := hβ
  rw [div_div, ← pow_succ]

/-- Evaluating `phiLang` on a singleton word `[a]` gives `a / β`. -/
@[simp, grind =]
theorem phiLang_singleton (β : ℝ) (a : ℤ) : phiLang β [a] = (a : ℝ) / β := by
  simp [phiLang]

/-- Concatenation identity `φ_L^+(w ++ u) = φ_L^+(w) + φ_L^+(u) / β ^ |w|`. -/
theorem phiLang_append {β : ℝ} (hβ : β ≠ 0) (w u : List ℤ) :
    phiLang β (w ++ u) = phiLang β w + phiLang β u / β ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.cons_append, phiLang_cons hβ, ih, phiLang_cons hβ, List.length_cons, pow_succ]
    field_simp
    ring

/-- Infinite base-`β` geometric valuation `φ_I^+ : K_I^+ → ℝ` (Equation (13)). -/
noncomputable def phiInitial (A : LabeledAutomaton V) (β : ℝ) (x : initialShift A) : ℝ :=
  ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1)

/-- Definitional unfolding of `phiInitial`. -/
theorem phiInitial_def (A : LabeledAutomaton V) (β : ℝ) (x : initialShift A) :
    phiInitial A β x = ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1) := by
  rfl

/-- Infinite base-`β` geometric valuation `φ^+ : K^+ → ℝ` (Equation (13)). -/
noncomputable def phiPlus (A : LabeledAutomaton V) (β : ℝ) (x : oneSidedShift A) : ℝ :=
  ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1)

/-- Definitional unfolding of `phiPlus`. -/
theorem phiPlus_def (A : LabeledAutomaton V) (β : ℝ) (x : oneSidedShift A) :
    phiPlus A β x = ∑' n : ℕ, (x.1 n : ℝ) / β ^ (n + 1) := by
  rfl

/-- `phiInitial` factors through `phiPlus` via `inclInitial`. -/
@[simp, grind =]
theorem phiPlus_inclInitial (A : LabeledAutomaton V) (β : ℝ) (x : initialShift A) :
    phiPlus A β (inclInitial A x) = phiInitial A β x := by
  rw [phiPlus_def, phiInitial_def]
  simp_rw [coe_inclInitial_apply]

/-- Functional factorization `phiInitial A β = phiPlus A β ∘ inclInitial A`. -/
theorem phiInitial_eq_phiPlus_comp_inclInitial (A : LabeledAutomaton V) (β : ℝ) :
    phiInitial A β = phiPlus A β ∘ inclInitial A := by
  ext x
  exact (phiPlus_inclInitial A β x).symm

private theorem oneSidedShift_subset_alphabet (A : LabeledAutomaton V) :
    oneSidedShift A ⊆ {x | ∀ n, x n ∈ A.alphabet} :=
  fun _ hx n ↦ mem_alphabet_of_mem_oneSidedShift A hx n

private theorem initialShift_subset_alphabet (A : LabeledAutomaton V) :
    initialShift A ⊆ {x | ∀ n, x n ∈ A.alphabet} :=
  fun _ hx n ↦ mem_alphabet_of_mem_initialShift A hx n

/-- Summability of the coordinate geometric series defining `phiPlus` for `β > 1`. -/
theorem summable_phiPlus (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) (x : oneSidedShift A) :
    Summable (fun n : ℕ ↦ (x.1 n : ℝ) / β ^ (n + 1)) :=
  summable_geometric_digit (oneSidedShift_subset_alphabet A) hβ x

/-- Summability of the coordinate geometric series defining `phiInitial` for `β > 1`. -/
theorem summable_phiInitial (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) (x : initialShift A) :
    Summable (fun n : ℕ ↦ (x.1 n : ℝ) / β ^ (n + 1)) :=
  summable_geometric_digit (initialShift_subset_alphabet A) hβ x

/-- `phiPlus A β` is continuous on `oneSidedShift A` when `β > 1`. -/
theorem continuous_phiPlus (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) :
    Continuous (phiPlus A β) :=
  continuous_tsum_geometric_digit (oneSidedShift_subset_alphabet A) hβ

/-- `phiPlus A β` is Borel measurable on `oneSidedShift A` when `β > 1`. -/
theorem measurable_phiPlus (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) :
    Measurable (phiPlus A β) :=
  (continuous_phiPlus A hβ).measurable

/-- `phiInitial A β` is continuous on `initialShift A` when `β > 1`. -/
theorem continuous_phiInitial (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) :
    Continuous (phiInitial A β) := by
  rw [phiInitial_eq_phiPlus_comp_inclInitial]
  exact (continuous_phiPlus A hβ).comp (continuous_inclInitial A)

/-- `phiInitial A β` is Borel measurable on `initialShift A` when `β > 1`. -/
theorem measurable_phiInitial (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) :
    Measurable (phiInitial A β) :=
  (continuous_phiInitial A hβ).measurable

/-- Compactness of `Set.range (phiPlus A β)` in `ℝ` for `β > 1`. -/
theorem isCompact_range_phiPlus (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) :
    IsCompact (Set.range (phiPlus A β)) :=
  isCompact_range (continuous_phiPlus A hβ)

/-- Affine shift relation `φ^+(σ^+ x) = β φ^+(x) - x_0` for `β > 1`. -/
theorem phiPlus_shiftPlus (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) (x : oneSidedShift A) :
    phiPlus A β (shiftPlus A x) = β * phiPlus A β x - (x.1 0 : ℝ) := by
  rw [shiftPlus_def]
  exact tsum_geometric_digit_shift (oneSidedShift_subset_alphabet A)
    (fun _ hy ↦ shift_mem_oneSidedShift A hy) hβ x

/-- Iterated prefix-and-tail decomposition of `phiPlus A β` after `m` shifts. -/
theorem phiPlus_eq_phiLang_add_shiftPlus_iterate (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β)
    (m : ℕ) (x : oneSidedShift A) :
    phiPlus A β x =
      phiLang β (List.ofFn fun i : Fin m ↦ x.1 i) +
        phiPlus A β ((shiftPlus A)^[m] x) / β ^ m := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h1 := phiPlus_shiftPlus A hβ x
    have hx : phiPlus A β x = (x.1 0 : ℝ) / β + phiPlus A β (shiftPlus A x) / β := by
      field_simp; linarith
    rw [hx, ih (shiftPlus A x), Function.iterate_succ_apply, List.ofFn_succ, phiLang_cons hβ0]
    have hofFn : (List.ofFn fun i : Fin m ↦ (shiftPlus A x).1 i) =
        List.ofFn fun i : Fin m ↦ x.1 i.succ := by
      congr 1; ext i; exact coe_shiftPlus_apply A x i
    rw [hofFn, Fin.val_zero, pow_succ]
    field_simp
    ring

/-- Uniform upper bound on `|phiLang β w|` for any word `w` over `alphabet` and `β > 1`. -/
theorem abs_phiLang_le {alphabet : Finset ℤ} {β : ℝ} (hβ : 1 < β) {w : List ℤ}
    (hw : ∀ a ∈ w, a ∈ alphabet) :
    |phiLang β w| ≤ (∑ a ∈ alphabet, |(a : ℝ)|) / (β - 1) := by
  let M : ℝ := ∑ a ∈ alphabet, |(a : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ abs_nonneg (a : ℝ)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [phiLang_def]
  calc |∑ k : Fin w.length, (w[k.1] : ℝ) / β ^ ((k : ℕ) + 1)|
      ≤ ∑ k : Fin w.length, |(w[k.1] : ℝ) / β ^ ((k : ℕ) + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin w.length, M / β ^ ((k : ℕ) + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_div, abs_of_pos (pow_pos hβ0 _)]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hβ0.le _)
        exact Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|)
          (fun a _ ↦ abs_nonneg _) (hw w[k.1] (List.getElem_mem k.2))
    _ = ∑ k ∈ Finset.range w.length, (M / β) * (β⁻¹) ^ k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (M / β) * (β⁻¹) ^ k) w.length]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ', inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    _ ≤ ∑' k : ℕ, (M / β) * (β⁻¹) ^ k :=
        (summable_geometric_of_lt_one (inv_nonneg.mpr hβ0.le)
          (inv_lt_one_of_one_lt₀ hβ)).mul_left _ |>.sum_le_tsum _ fun k _ ↦ by positivity
    _ = M / (β - 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hβ0.le)
          (inv_lt_one_of_one_lt₀ hβ)]
        have hβ_ne : β ≠ 0 := hβ0.ne'
        have h1_ne : 1 - β⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hβ).ne'
        have hβ1_ne : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
        field_simp

/-- Uniform upper bound on `|phiPlus A β x|` for `x : oneSidedShift A` and `β > 1`. -/
theorem abs_phiPlus_le (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) (x : oneSidedShift A) :
    |phiPlus A β x| ≤ (∑ a ∈ A.alphabet, |(a : ℝ)|) / (β - 1) := by
  let M : ℝ := ∑ a ∈ A.alphabet, |(a : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ abs_nonneg (a : ℝ)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hgeom : Summable (fun n : ℕ ↦ (M / β) * (β⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ)).mul_left _
  have htsum : (∑' n : ℕ, (M / β) * (β⁻¹) ^ n) = M / (β - 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hβ0.le)
      (inv_lt_one_of_one_lt₀ hβ)]
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have h1_ne : 1 - β⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hβ).ne'
    have hβ1_ne : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
    field_simp
  rw [phiPlus_def, ← Real.norm_eq_abs, ← htsum]
  refine (norm_tsum_le_tsum_norm (summable_phiPlus A hβ x).norm).trans
    ((summable_phiPlus A hβ x).norm.tsum_le_tsum (fun n ↦ ?_) hgeom)
  have habs : |(x.1 n : ℝ)| ≤ M :=
    Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun a _ ↦ abs_nonneg _)
      (mem_alphabet_of_mem_oneSidedShift A x.2 n)
  have hpow : (M / β) * (β⁻¹) ^ n = M / β ^ (n + 1) := by
    rw [pow_succ', inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 (n + 1)), hpow]
  exact div_le_div_of_nonneg_right habs (pow_nonneg hβ0.le _)

/-- Geometric tail bound between `phiPlus A β x` and its `m`-digit prefix valuation. -/
theorem abs_phiPlus_sub_phiLang_prefix_le (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β)
    (m : ℕ) (x : oneSidedShift A) :
    |phiPlus A β x - phiLang β (List.ofFn fun i : Fin m ↦ x.1 i)| ≤
      ((∑ a ∈ A.alphabet, |(a : ℝ)|) / (β - 1)) / β ^ m := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [phiPlus_eq_phiLang_add_shiftPlus_iterate A hβ m x, add_sub_cancel_left, abs_div,
    abs_of_pos (pow_pos hβ0 m)]
  exact div_le_div_of_nonneg_right (abs_phiPlus_le A hβ _) (pow_nonneg hβ0.le m)

end ValuationMaps

section GeneralizedErdosMeasures

variable {V : Type*}

/-- The initial generalized Erdős measure `ν_I = (φ_I^+)_*(μ_I^+)` on `ℝ` (Equation (14)). -/
noncomputable def initialErdosMeasure [Fintype V] (A : LabeledAutomaton V) (β : ℝ) : Measure ℝ :=
  (initialMeasure A).map (phiInitial A β)

/-- Definitional unfolding of `initialErdosMeasure`. -/
theorem initialErdosMeasure_def [Fintype V] (A : LabeledAutomaton V) (β : ℝ) :
    initialErdosMeasure A β = (initialMeasure A).map (phiInitial A β) := by
  rfl

/-- The generalized Erdős measure `ν = (φ^+)_*(μ^+)` on `ℝ` (Equation (14)). -/
noncomputable def erdosMeasure [Fintype V] (A : LabeledAutomaton V) (β : ℝ) : Measure ℝ :=
  (parryMeasure A).map (phiPlus A β)

/-- Definitional unfolding of `erdosMeasure`. -/
theorem erdosMeasure_def [Fintype V] (A : LabeledAutomaton V) (β : ℝ) :
    erdosMeasure A β = (parryMeasure A).map (phiPlus A β) := by
  rfl

/-- `initialErdosMeasure A β` is a Borel probability measure when `A` is irreducible,
`A.initial` is nonempty, and `β > 1`. -/
theorem isProbabilityMeasure_initialErdosMeasure [Fintype V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty)
    {β : ℝ} (hβ : 1 < β) : IsProbabilityMeasure (initialErdosMeasure A β) := by
  have _ := isProbabilityMeasure_initialMeasure A hirr hI
  exact ⟨by
    rw [initialErdosMeasure_def, Measure.map_apply (measurable_phiInitial A hβ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `erdosMeasure A β` is a Borel probability measure when `A` is irreducible on a nonempty state
space and `β > 1`. -/
theorem isProbabilityMeasure_erdosMeasure [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (erdosMeasure A β) := by
  have _ := isProbabilityMeasure_parryMeasure A hirr
  exact ⟨by
    rw [erdosMeasure_def, Measure.map_apply (measurable_phiPlus A hβ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `erdosMeasure A β` assigns full mass `1` to `Set.range (phiPlus A β)`. -/
theorem erdosMeasure_range_phiPlus_eq_one [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ} (hβ : 1 < β) :
    erdosMeasure A β (Set.range (phiPlus A β)) = 1 := by
  have _ := isProbabilityMeasure_parryMeasure A hirr
  have hm := (isCompact_range_phiPlus A hβ).isClosed.measurableSet
  rw [erdosMeasure_def, Measure.map_apply (measurable_phiPlus A hβ) hm, Set.preimage_range,
    measure_univ]

/-- Absolute continuity `ν_I ≪ ν` (`Sofic.tex` lines 453–454). -/
theorem absolutelyContinuous_initialErdosMeasure_erdosMeasure [Fintype V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty)
    {β : ℝ} (hβ : 1 < β) : initialErdosMeasure A β ≪ erdosMeasure A β := by
  rw [initialErdosMeasure_def, phiInitial_eq_phiPlus_comp_inclInitial,
    ← Measure.map_map (measurable_phiPlus A hβ) (measurable_inclInitial A), erdosMeasure_def]
  exact (absolutelyContinuous_map_inclInitial_initialMeasure A hirr hI).map
    (measurable_phiPlus A hβ)

/-- Empirical discrete measure `(1 / #W_n) ∑_{p ∈ W_n} δ_{φ_L^+(walkWord p)}` over accepting walks
of length `n`. -/
noncomputable def empiricalWalkErdosMeasure (A : LabeledAutomaton V) (β : ℝ) (n : ℕ) : Measure ℝ :=
  (((acceptingPrefixWalkFinset A [] n).card : ℝ≥0∞)⁻¹) •
    ∑ p ∈ acceptingPrefixWalkFinset A [] n, Measure.dirac (phiLang β (walkWord A p.toList))

/-- Definitional unfolding of `empiricalWalkErdosMeasure`. -/
theorem empiricalWalkErdosMeasure_def (A : LabeledAutomaton V) (β : ℝ) (n : ℕ) :
    empiricalWalkErdosMeasure A β n =
      (((acceptingPrefixWalkFinset A [] n).card : ℝ≥0∞)⁻¹) •
        ∑ p ∈ acceptingPrefixWalkFinset A [] n,
          Measure.dirac (phiLang β (walkWord A p.toList)) := by
  rfl

/-- Empirical discrete measure `(1 / #L_n) ∑_{w ∈ L_n} δ_{φ_L^+(w)}` over recognized words of
length `n` (`Sofic.tex` lines 455–459). -/
noncomputable def empiricalWordErdosMeasure (A : LabeledAutomaton V) (β : ℝ) (n : ℕ) : Measure ℝ :=
  (((recognizedFinsetOfLen A n).card : ℝ≥0∞)⁻¹) •
    ∑ w ∈ recognizedFinsetOfLen A n, Measure.dirac (phiLang β w)

/-- Definitional unfolding of `empiricalWordErdosMeasure`. -/
theorem empiricalWordErdosMeasure_def (A : LabeledAutomaton V) (β : ℝ) (n : ℕ) :
    empiricalWordErdosMeasure A β n =
      (((recognizedFinsetOfLen A n).card : ℝ≥0∞)⁻¹) •
        ∑ w ∈ recognizedFinsetOfLen A n, Measure.dirac (phiLang β w) := by
  rfl

/-- When `A` is deterministic, `empiricalWordErdosMeasure A β n = empiricalWalkErdosMeasure A β n`
for every `n ≥ 1`. -/
theorem IsDeterministicAutomaton.empiricalWordErdosMeasure_eq_empiricalWalkErdosMeasure
    (A : LabeledAutomaton V) (hdet : IsDeterministicAutomaton A) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    empiricalWordErdosMeasure A β n = empiricalWalkErdosMeasure A β n := by
  classical
  have hbij : Finset.image (fun p : List.Vector A.edges n ↦ walkWord A p.toList)
      (acceptingPrefixWalkFinset A [] n) = recognizedFinsetOfLen A n := by
    ext w
    rw [Finset.mem_image, mem_recognizedFinsetOfLen_iff, mem_recognizedWordsOfLen_iff A hn]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hacc, _⟩ := (mem_acceptingPrefixWalkFinset_iff A).mp hp
      exact ⟨p.toList, p.toList_length, hacc, rfl⟩
    · rintro ⟨p, hp_len, hp_acc, rfl⟩
      exact ⟨⟨p, hp_len⟩, (mem_acceptingPrefixWalkFinset_iff A).mpr ⟨hp_acc, List.nil_prefix⟩, rfl⟩
  have hinj : Set.InjOn (fun p : List.Vector A.edges n ↦ walkWord A p.toList)
      (acceptingPrefixWalkFinset A [] n : Set (List.Vector A.edges n)) := by
    intro p₁ hp₁ p₂ hp₂ hword
    rw [Finset.mem_coe, mem_acceptingPrefixWalkFinset_iff] at hp₁ hp₂
    obtain ⟨hp₁_ne, hch₁, hi₁, _⟩ := (isAcceptingWalk_iff A).mp hp₁.1
    obtain ⟨hp₂_ne, hch₂, hi₂, _⟩ := (isAcceptingWalk_iff A).mp hp₂.1
    have hcard_init := ((isDeterministicAutomaton_iff A).mp hdet).1
    exact List.Vector.toList_injective (IsDeterministicAutomaton.eq_of_walkWord_eq A hdet
      hp₁_ne hp₂_ne hch₁ hch₂ (Finset.card_le_one.mp hcard_init _ hi₁ _ hi₂) hword)
  have hcard : (recognizedFinsetOfLen A n).card = (acceptingPrefixWalkFinset A [] n).card := by
    rw [← hbij, Finset.card_image_of_injOn hinj]
  rw [empiricalWordErdosMeasure_def, empiricalWalkErdosMeasure_def, hcard, ← hbij,
    Finset.sum_image hinj]

private theorem sum_integral_eq {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hgt : ∀ i ∈ t, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ t, g i x) μ := by
      clear ha ih hg
      induction t using Finset.induction with
      | empty => simp
      | @insert b u hb ihu =>
        simp_rw [Finset.sum_insert hb]
        exact (hgt b (Finset.mem_insert_self b u)).add
          (ihu fun i hi ↦ hgt i (Finset.mem_insert_of_mem hi))
    rw [integral_add (hg a (Finset.mem_insert_self a t)) hsum_int, ih hgt]

private theorem sum_measure_dirac_integral {ι : Type*} (s : Finset ι) (z : ι → ℝ) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(∑ i ∈ s, Measure.dirac (z i)) = ∑ i ∈ s, f (z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hint_dirac : ∀ y : ℝ, Integrable (f : ℝ → ℝ) (Measure.dirac y) := fun y ↦
      (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
    have hint_sum : Integrable (f : ℝ → ℝ) (∑ i ∈ t, Measure.dirac (z i)) := by
      clear ha ih
      induction t using Finset.induction with
      | empty => simp
      | @insert b u hb ihu =>
        rw [Finset.sum_insert hb]
        exact (hint_dirac (z b)).add_measure ihu
    rw [integral_add_measure (hint_dirac (z a)) hint_sum, integral_dirac (f : ℝ → ℝ) (z a), ih]

private theorem integral_empiricalWalkErdosMeasure (A : LabeledAutomaton V)
    (β : ℝ) (n : ℕ) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(empiricalWalkErdosMeasure A β n) =
      ((acceptingPrefixWalkFinset A [] n).card : ℝ)⁻¹ *
        ∑ p ∈ acceptingPrefixWalkFinset A [] n, f (phiLang β (walkWord A p.toList)) := by
  by_cases h0 : (acceptingPrefixWalkFinset A [] n).card = 0
  · rw [Finset.card_eq_zero] at h0
    simp [empiricalWalkErdosMeasure_def, h0]
  · rw [empiricalWalkErdosMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, sum_measure_dirac_integral]

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {L : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (nhds (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Weak convergence of `empiricalWalkErdosMeasure A β n` to `initialErdosMeasure A β` against
every bounded continuous function `f : ℝ →ᵇ ℝ` (`Sofic.tex` lines 455–459). -/
theorem tendsto_integral_empiricalWalkErdosMeasure [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) (hT : A.terminal.Nonempty) {β : ℝ} (hβ : 1 < β) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(empiricalWalkErdosMeasure A β n))
      atTop (nhds (∫ x, f x ∂(initialErdosMeasure A β))) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hirr := hprim.isIrreducible
  have _ := isProbabilityMeasure_initialMeasure A hirr hI
  rw [initialErdosMeasure_def, integral_map (measurable_phiInitial A hβ).aemeasurable
    f.continuous.aestronglyMeasurable]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ∑ a ∈ A.alphabet, |(a : ℝ)|
  let R : ℝ := M / (β - 1)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hR : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.mpr hβ).le
  have huc : UniformContinuousOn (f : ℝ → ℝ) (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  have hpow_zero : Tendsto (fun k : ℕ ↦ R / β ^ k) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
        (inv_lt_one_of_one_lt₀ hβ)).const_mul R
  obtain ⟨k, hk_lt⟩ := Metric.tendsto_atTop.mp hpow_zero δ hδ_pos
  have hk_δ : R / β ^ k < δ := by
    have h0 := hk_lt k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hR (pow_nonneg hβ0.le k))] at h0
    exact h0
  let wordsK : Finset (List ℤ) :=
    (Fintype.piFinset fun _ : Fin k ↦ A.alphabet).image List.ofFn
  have hlen_wordsK : ∀ w ∈ wordsK, w.length = k := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨g, _, rfl⟩; simp
  have halph_wordsK : ∀ w ∈ wordsK, ∀ a ∈ w, a ∈ A.alphabet := by
    intro w hw a ha
    rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
    rw [Fintype.mem_piFinset] at hg
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    exact hg i
  have hmem_Icc_lang : ∀ u : List ℤ, (∀ a ∈ u, a ∈ A.alphabet) → phiLang β u ∈ Set.Icc (-R) R :=
    fun u hu ↦ abs_le.mp (abs_phiLang_le hβ hu)
  have hmem_Icc_init : ∀ x : initialShift A, phiInitial A β x ∈ Set.Icc (-R) R := fun x ↦ by
    rw [← phiPlus_inclInitial]
    exact abs_le.mp (abs_phiPlus_le A hβ (inclInitial A x))
  obtain ⟨m₀, hm₀_pos, hm₀_all⟩ := hprim.exists_pos_pow
  have hcard_pos : ∀ n ≥ m₀, 0 < (acceptingPrefixWalkFinset A [] n).card := by
    intro n hn
    obtain ⟨i₀, hi₀⟩ := hI
    obtain ⟨t₀, ht₀⟩ := hT
    have hpos_entry : 0 < (transitionMatrixReal A ^ n) i₀ t₀ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hprim_d : ∀ (d : ℕ) (u v : V), 0 < (transitionMatrixReal A ^ (m₀ + d)) u v := by
        intro d
        induction d with
        | zero => intro u v; simpa using hm₀_all u v
        | succ d ih =>
          intro u v
          have hrow : ∃ z : V, 0 < transitionMatrixReal A z v := by
            by_contra! hall
            have h0 : (transitionMatrixReal A ^ m₀) v v = 0 := by
              obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
              rw [hm₁, pow_succ, Matrix.mul_apply]
              exact Finset.sum_eq_zero fun z _ ↦ by
                rw [le_antisymm (hall z) (transitionMatrixReal_nonneg A z v), mul_zero]
            exact (hm₀_all v v).ne' h0
          obtain ⟨z, hz⟩ := hrow
          rw [Nat.add_succ, pow_succ, Matrix.mul_apply]
          exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (by
              rw [transitionMatrixReal_pow_apply]; exact Nat.cast_nonneg _)
            (transitionMatrixReal_nonneg A x v)) ⟨z, Finset.mem_univ z, mul_pos (ih u z) hz⟩
      exact hprim_d d i₀ t₀
    have hsum_pos : 0 < (initialVec A ᵥ* transitionMatrixReal A ^ n) ⬝ᵥ terminalVec A := by
      have hiv_nn : ∀ u : V, 0 ≤ initialVec A u := fun u ↦ by
        rw [initialVec_apply]; split_ifs <;> norm_num
      have htv_nn : ∀ v : V, 0 ≤ terminalVec A v := fun v ↦ by
        rw [terminalVec_apply]; split_ifs <;> norm_num
      have hpow_nn : ∀ u v : V, 0 ≤ (transitionMatrixReal A ^ n) u v := fun u v ↦ by
        rw [transitionMatrixReal_pow_apply]; exact Nat.cast_nonneg _
      rw [dotProduct]
      refine Finset.sum_pos' (fun v _ ↦ mul_nonneg ?_ (htv_nn v))
        ⟨t₀, Finset.mem_univ t₀, mul_pos ?_ (by simp [terminalVec_apply, ht₀])⟩
      · rw [Matrix.vecMul, dotProduct]
        exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hiv_nn u) (hpow_nn u v)
      · rw [Matrix.vecMul, dotProduct]
        exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (hiv_nn u) (hpow_nn u t₀))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (by simp [initialVec_apply, hi₀]) hpos_entry⟩
    have hcard_eq := vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec A (w := [])
      (hm₀_pos.trans_le hn) (by simp)
    simp only [List.length_nil, Nat.sub_zero, wordMatrixReal_nil, Matrix.one_mul] at hcard_eq
    by_contra hzero
    rw [Nat.not_lt, Nat.le_zero] at hzero
    rw [hzero, Nat.cast_zero] at hcard_eq
    exact hsum_pos.ne' hcard_eq
  have hlim_sum : Tendsto
      (fun n : ℕ ↦ ∑ w ∈ wordsK, f (phiLang β w) *
        (((acceptingPrefixWalkFinset A w n).card : ℝ) /
          ((acceptingPrefixWalkFinset A [] n).card : ℝ)))
      atTop (nhds (∑ w ∈ wordsK,
        f (phiLang β w) * (initialMeasure A).real (initialCylinder A w))) :=
    tendsto_sum_finset wordsK fun w _ ↦
      (tendsto_acceptingPrefixWalk_ratio_initialMeasure A hprim hI hT w).const_mul _
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_sum (ε / 3) (by positivity)
  refine ⟨max (max k m₀) N₁, fun n hn ↦ ?_⟩
  have hnk : k ≤ n := (le_max_left k m₀).trans ((le_max_left _ _).trans hn)
  have hnm₀ : m₀ ≤ n := (le_max_right k m₀).trans ((le_max_left _ _).trans hn)
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hcard_ne : ((acceptingPrefixWalkFinset A [] n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hcard_pos n hnm₀).ne'
  rw [integral_empiricalWalkErdosMeasure]
  let S_approx : ℝ := ∑ w ∈ wordsK, f (phiLang β w) *
    (((acceptingPrefixWalkFinset A w n).card : ℝ) / ((acceptingPrefixWalkFinset A [] n).card : ℝ))
  let I_approx : ℝ :=
    ∑ w ∈ wordsK, f (phiLang β w) * (initialMeasure A).real (initialCylinder A w)
  have hpart_walks : ∀ p ∈ acceptingPrefixWalkFinset A [] n,
      ∃! w, w ∈ wordsK ∧ p ∈ acceptingPrefixWalkFinset A w n := by
    intro p hp
    rw [mem_acceptingPrefixWalkFinset_iff] at hp
    let w₀ := (walkWord A p.toList).take k
    have hlen_w₀ : w₀.length = k := by
      simp [w₀, length_walkWord, p.toList_length, hnk]
    have hw₀_mem : w₀ ∈ wordsK := by
      rw [Finset.mem_image]
      refine ⟨fun i : Fin k ↦ w₀[i.1]'(by omega), Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
      · have hmem_u : w₀[i.1]'(by omega) ∈ walkWord A p.toList :=
          List.mem_of_mem_take (List.getElem_mem _)
        rw [walkWord_def] at hmem_u
        rcases List.mem_map.mp hmem_u with ⟨e, _, he⟩
        exact he ▸ (A.label e).2
      · apply List.ext_getElem (by simp [hlen_w₀])
        intro i _ _; simp
    refine ⟨w₀, ⟨hw₀_mem, (mem_acceptingPrefixWalkFinset_iff A).mpr
      ⟨hp.1, List.take_prefix k _⟩⟩, ?_⟩
    rintro w' ⟨hw'_mem, hp_w'⟩
    rw [mem_acceptingPrefixWalkFinset_iff] at hp_w'
    have hlen' := hlen_wordsK w' hw'_mem
    rcases hp_w'.2 with ⟨t, ht⟩
    have htk : (w' ++ t).take k = w' := by
      rw [← hlen']; exact List.take_left' rfl
    simpa [w₀, ← ht] using htk.symm
  have hS_rewrite : S_approx = ((acceptingPrefixWalkFinset A [] n).card : ℝ)⁻¹ *
      ∑ p ∈ acceptingPrefixWalkFinset A [] n,
        f (phiLang β ((walkWord A p.toList).take k)) := by
    dsimp only [S_approx]
    simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, mul_comm _ (_⁻¹)]
    congr 1
    have hsub : ∀ w ∈ wordsK, acceptingPrefixWalkFinset A w n ⊆ acceptingPrefixWalkFinset A [] n :=
      fun w _ p hp ↦ by
        rw [mem_acceptingPrefixWalkFinset_iff] at hp ⊢
        exact ⟨hp.1, List.nil_prefix⟩
    have hbiU : wordsK.biUnion (fun w ↦ acceptingPrefixWalkFinset A w n) =
        acceptingPrefixWalkFinset A [] n := by
      ext p; simp only [Finset.mem_biUnion]
      exact ⟨fun ⟨w, hw, hp⟩ ↦ hsub w hw hp,
        fun hp ↦ let ⟨w, ⟨hw, hp'⟩, _⟩ := hpart_walks p hp; ⟨w, hw, hp'⟩⟩
    have hdisj : (wordsK : Set (List ℤ)).PairwiseDisjoint
        (fun w ↦ acceptingPrefixWalkFinset A w n) := by
      intro w₁ hw₁ w₂ hw₂ hne
      change Disjoint (acceptingPrefixWalkFinset A w₁ n) (acceptingPrefixWalkFinset A w₂ n)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hp0 := hsub w₁ hw₁ hp₁
      obtain ⟨w₀, _, huniq⟩ := hpart_walks p hp0
      exact hne ((huniq w₁ ⟨hw₁, hp₁⟩).trans (huniq w₂ ⟨hw₂, hp₂⟩).symm)
    rw [← hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hconst : ∀ p ∈ acceptingPrefixWalkFinset A w n, (walkWord A p.toList).take k = w := by
      intro p hp
      rw [mem_acceptingPrefixWalkFinset_iff] at hp
      rcases hp.2 with ⟨t, ht⟩
      have hlen' := hlen_wordsK w hw
      rw [← ht, ← hlen']
      exact List.take_left' rfl
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [hconst p hp], Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  have herr1 : |((acceptingPrefixWalkFinset A [] n).card : ℝ)⁻¹ *
      (∑ p ∈ acceptingPrefixWalkFinset A [] n, f (phiLang β (walkWord A p.toList))) -
      S_approx| ≤ ε / 3 := by
    rw [hS_rewrite, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (hcard_pos n hnm₀)))]
    have hterm_le : ∀ p ∈ acceptingPrefixWalkFinset A [] n,
        |f (phiLang β (walkWord A p.toList)) -
          f (phiLang β ((walkWord A p.toList).take k))| ≤ ε / 3 := by
      intro p _
      have halph_p : ∀ a ∈ walkWord A p.toList, a ∈ A.alphabet := by
        intro a ha
        rw [walkWord_def] at ha
        rcases List.mem_map.mp ha with ⟨e, _, rfl⟩
        exact (A.label e).2
      have halph_tk : ∀ a ∈ (walkWord A p.toList).take k, a ∈ A.alphabet :=
        fun a ha ↦ halph_p a (List.mem_of_mem_take ha)
      have hsplit : phiLang β (walkWord A p.toList) =
          phiLang β ((walkWord A p.toList).take k) +
            phiLang β ((walkWord A p.toList).drop k) /
              β ^ ((walkWord A p.toList).take k).length := by
        simpa only [List.take_append_drop] using
          phiLang_append hβ0.ne' ((walkWord A p.toList).take k) ((walkWord A p.toList).drop k)
      have hlen_tk : ((walkWord A p.toList).take k).length = k := by
        simp [length_walkWord, p.toList_length, hnk]
      have hdist : dist (phiLang β (walkWord A p.toList))
          (phiLang β ((walkWord A p.toList).take k)) < δ := by
        rw [Real.dist_eq, hsplit, add_sub_cancel_left, hlen_tk, abs_div,
          abs_of_pos (pow_pos hβ0 k)]
        have halph_dp : ∀ a ∈ (walkWord A p.toList).drop k, a ∈ A.alphabet :=
          fun a ha ↦ halph_p a (List.mem_of_mem_drop ha)
        exact (div_le_div_of_nonneg_right (abs_phiLang_le hβ halph_dp)
          (pow_nonneg hβ0.le k)).trans_lt hk_δ
      exact (hδ _ (hmem_Icc_lang _ halph_p) _ (hmem_Icc_lang _ halph_tk) hdist).le
    calc ((acceptingPrefixWalkFinset A [] n).card : ℝ)⁻¹ *
          |∑ p ∈ acceptingPrefixWalkFinset A [] n,
            (f (phiLang β (walkWord A p.toList)) -
              f (phiLang β ((walkWord A p.toList).take k)))|
        ≤ ((acceptingPrefixWalkFinset A [] n).card : ℝ)⁻¹ *
            ∑ _ ∈ acceptingPrefixWalkFinset A [] n, (ε / 3) := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      _ = ε / 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  have herr2 : |S_approx - I_approx| < ε / 3 := by
    simpa [Real.dist_eq, S_approx, I_approx] using hN₁ n hnN₁
  have hI_rewrite : I_approx =
      ∫ x : initialShift A,
        f (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i)) ∂(initialMeasure A) := by
    have hstep_fn' : (fun x : initialShift A ↦ f (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i))) =
        fun x ↦ ∑ w ∈ wordsK, (initialCylinder A w).indicator (fun _ ↦ f (phiLang β w)) x := by
      ext x
      let wx := List.ofFn fun i : Fin k ↦ x.1 i
      have hwx : wx ∈ wordsK := Finset.mem_image.mpr
        ⟨fun i : Fin k ↦ x.1 i, Fintype.mem_piFinset.mpr fun i ↦
          mem_alphabet_of_mem_initialShift A x.2 i, rfl⟩
      have hmem_wx : x ∈ initialCylinder A wx := by
        rw [mem_initialCylinder_iff]; intro i hi; simp [wx]
      rw [Finset.sum_eq_single wx]
      · simp [hmem_wx, wx]
      · intro w hw hne
        have hx_not : x ∉ initialCylinder A w := fun hx_w ↦ hne <|
          List.ext_getElem (by simp [hlen_wordsK w hw, wx]) fun i hi1 _ ↦ by
            have hwi := (mem_initialCylinder_iff A).mp hx_w i hi1
            simpa [wx] using hwi.symm
        simp [hx_not]
      · intro hnot; exact absurd hwx hnot
    rw [hstep_fn', sum_integral_eq (initialMeasure A) wordsK _ fun w _ ↦
      (integrable_const _).indicator (measurableSet_initialCylinder A w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_initialCylinder A w), smul_eq_mul, mul_comm]
  have herr3 : |I_approx - ∫ x : initialShift A, f (phiInitial A β x) ∂(initialMeasure A)| ≤
      ε / 3 := by
    rw [hI_rewrite]
    have hlin : (fun x : initialShift A ↦ phiLang β (List.ofFn fun i : Fin k ↦ x.1 i)) =
        fun x ↦ ∑ i ∈ Finset.range k, (x.1 i : ℝ) / β ^ (i + 1) := by
      ext x
      rw [phiLang_def]
      let g := fun j : ℕ ↦ ((List.ofFn fun i : Fin k ↦ x.1 i)[j]?.getD 0 : ℝ) / β ^ (j + 1)
      have h1 : (∑ j : Fin (List.ofFn fun i : Fin k ↦ x.1 i).length,
          ((List.ofFn fun i : Fin k ↦ x.1 i)[j.1] : ℝ) / β ^ ((j : ℕ) + 1)) =
          ∑ j ∈ Finset.range (List.ofFn fun i : Fin k ↦ x.1 i).length, g j := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < k := by simpa using j.2
        simp [g, hj]
      rw [h1, List.length_ofFn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [g, hi]
    have hcont1 : Continuous (fun x : initialShift A ↦
        f (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i))) := by
      have hcomp : (fun x : initialShift A ↦ f (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i))) =
          (f : ℝ → ℝ) ∘ fun x ↦ ∑ i ∈ Finset.range k, (x.1 i : ℝ) / β ^ (i + 1) := by
        ext x; exact congrArg f (congrFun hlin x)
      rw [hcomp]
      refine f.continuous.comp (continuous_sum_finset (Finset.range k) fun i _ ↦ ?_)
      have hc : Continuous (fun x : initialShift A ↦ (x.1 i : ℝ)) :=
        continuous_bot.comp ((continuous_apply i).comp continuous_subtype_val)
      exact hc.div_const _
    have hint1 : Integrable (fun x : initialShift A ↦
        f (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i))) (initialMeasure A) :=
      hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : initialShift A ↦ f (phiInitial A β x)) (initialMeasure A) :=
      (f.continuous.comp (continuous_phiInitial A hβ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x : initialShift A,
        ‖f (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i)) - f (phiInitial A β x)‖ ≤ ε / 3 := by
      intro x; rw [Real.norm_eq_abs]
      have halph_x : ∀ a ∈ (List.ofFn fun i : Fin k ↦ x.1 i), a ∈ A.alphabet := by
        intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        exact mem_alphabet_of_mem_initialShift A x.2 i
      have hdist : dist (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i)) (phiInitial A β x) < δ := by
        rw [dist_comm, Real.dist_eq, ← phiPlus_inclInitial]
        have hpref : (List.ofFn fun i : Fin k ↦ x.1 i) =
            List.ofFn fun i : Fin k ↦ (inclInitial A x).1 i := by
          congr 1; ext i; exact (coe_inclInitial_apply A x i).symm
        rw [hpref]
        exact (abs_phiPlus_sub_phiLang_prefix_le A hβ k (inclInitial A x)).trans_lt hk_δ
      exact (hδ _ (hmem_Icc_lang _ halph_x) _ (hmem_Icc_init x) hdist).le
    calc ∫ x, ‖f (phiLang β (List.ofFn fun i : Fin k ↦ x.1 i)) - f (phiInitial A β x)‖
          ∂(initialMeasure A)
        ≤ ∫ _, (ε / 3) ∂(initialMeasure A) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ hpt)
      _ = ε / 3 := by simp
  rw [Real.dist_eq]
  let LHS : ℝ := ((acceptingPrefixWalkFinset A [] n).card : ℝ)⁻¹ *
    (∑ p ∈ acceptingPrefixWalkFinset A [] n, f (phiLang β (walkWord A p.toList)))
  let RHS : ℝ := ∫ x : initialShift A, f (phiInitial A β x) ∂(initialMeasure A)
  have htri := abs_add_three (LHS - S_approx) (S_approx - I_approx) (I_approx - RHS)
  have hsum3 : (LHS - S_approx) + (S_approx - I_approx) + (I_approx - RHS) = LHS - RHS := by ring
  rw [hsum3] at htri
  change |LHS - RHS| < ε
  linarith

/-- For any deterministic primitive automaton `A` with nonempty initial and terminal state sets and
`β > 1`, `empiricalWordErdosMeasure A β n` converges weakly to `initialErdosMeasure A β`
(`Sofic.tex` lines 455–459). -/
theorem IsDeterministicAutomaton.tendsto_integral_empiricalWordErdosMeasure
    [Fintype V] [DecidableEq V] (A : LabeledAutomaton V) (hdet : IsDeterministicAutomaton A)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty)
    (hT : A.terminal.Nonempty) {β : ℝ} (hβ : 1 < β) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(empiricalWordErdosMeasure A β n))
      atTop (nhds (∫ x, f x ∂(initialErdosMeasure A β))) := by
  refine (tendsto_integral_empiricalWalkErdosMeasure A hprim hI hT hβ f).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hdet.empiricalWordErdosMeasure_eq_empiricalWalkErdosMeasure A β hn]

/-! ### Purity specializations for `erdosMeasure` and `initialErdosMeasure` -/

/-- Any almost-everywhere convergent coordinate series `∑' n, g n (x_n)` on `(oneSidedShift A,
parryMeasure A)` for a primitive automaton `A` pushes forward to a pure measure on `ℝ` (via tail
triviality of `shiftPlus A`). -/
theorem isPureRealMeasure_map_tsum_parryMeasure [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (g : ℕ → ℤ → ℝ)
    (hconv : ∀ᵐ x : oneSidedShift A ∂(parryMeasure A), Summable (fun n ↦ g n (x.1 n))) :
    IsPureRealMeasure ((parryMeasure A).map (fun x : oneSidedShift A ↦ ∑' n : ℕ, g n (x.1 n))) := by
  have _ := isProbabilityMeasure_parryMeasure_of_isPrimitive A hprim
  have hσ : shiftPlus A = fun x ↦ ⟨fun n ↦ x.1 (n + 1), shift_mem_oneSidedShift A x.2⟩ :=
    funext (shiftPlus_def A)
  have hmp := measurePreserving_shiftPlus_of_isPrimitive A hprim
  have htail := isTailTrivial_shiftPlus A hprim
  rw [hσ] at hmp htail
  exact isPureRealMeasure_map_tsum_of_isTailTrivial
    (oneSidedShift_subset_alphabet A)
    (fun _ hx ↦ shift_mem_oneSidedShift A hx)
    hmp htail hconv

/-- **Purity of `erdosMeasure`** (Theorem 1 first assertion for `ν`, `Sofic.tex` lines 461–521):
for any primitive automaton `A` on a nonempty state set and any `β > 1`, `erdosMeasure A β` is
either absolutely continuous with respect to Lebesgue measure, purely singular continuous, or
purely atomic. -/
theorem isPureRealMeasure_erdosMeasure [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : 1 < β) : IsPureRealMeasure (erdosMeasure A β) := by
  have _ := isProbabilityMeasure_parryMeasure_of_isPrimitive A hprim
  have hσ : shiftPlus A = fun x ↦ ⟨fun n ↦ x.1 (n + 1), shift_mem_oneSidedShift A x.2⟩ :=
    funext (shiftPlus_def A)
  have herg := ergodic_shiftPlus A hprim
  rw [hσ] at herg
  exact isPureRealMeasure_map_geometric_of_ergodic
    (oneSidedShift_subset_alphabet A)
    (fun _ hx ↦ shift_mem_oneSidedShift A hx)
    hβ herg

/-- **Purity of `initialErdosMeasure`** (Theorem 1 first assertion for `ν_I`, `Sofic.tex`
lines 461–524): for any primitive automaton `A` with `A.initial.Nonempty` and any `β > 1`,
`initialErdosMeasure A β` is pure. -/
theorem isPureRealMeasure_initialErdosMeasure [Fintype V] [DecidableEq V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty)
    {β : ℝ} (hβ : 1 < β) : IsPureRealMeasure (initialErdosMeasure A β) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hac := absolutelyContinuous_initialErdosMeasure_erdosMeasure A hprim.isIrreducible hI hβ
  have hpure := isPureRealMeasure_erdosMeasure A hprim hβ
  rw [isPureRealMeasure_iff] at hpure ⊢
  rcases hpure with h_ac | h_sc | h_at
  · exact Or.inl (hac.trans h_ac)
  · rw [isPureSingularContinuous_iff] at h_sc ⊢
    refine Or.inr (Or.inl ⟨h_sc.1.mono_ac hac Measure.AbsolutelyContinuous.rfl, ⟨fun x ↦ ?_⟩⟩)
    have h0 : erdosMeasure A β {x} = 0 := @measure_singleton _ _ _ h_sc.2 x
    exact hac h0
  · rw [isPureAtomicMeasure_iff] at h_at ⊢
    obtain ⟨S, hS_cnt, hS_0⟩ := h_at
    exact Or.inr (Or.inr ⟨S, hS_cnt, hac hS_0⟩)

end GeneralizedErdosMeasures

end Papers.arxiv_1908_09023
