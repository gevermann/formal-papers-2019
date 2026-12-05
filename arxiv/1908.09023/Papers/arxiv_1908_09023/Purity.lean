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

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Perfect
public import Papers.arxiv_1908_09023.ErdosMeasures
public import Papers.arxiv_1908_09023.PisotTorus

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Atomic Structure, Carry Automata, Cycle-Value Dichotomy, and Hausdorff Dimension

This module formalizes the remaining results of Section 5 of Peter J. Grabner,
*Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`, in Lean under
standard Lean axioms:

1. **Rationality and finiteness of atoms (Lemma 2)**: atoms of the generalized Erdős
   measure `erdosMeasure A β` lie in $\mathbb{Q}(\beta)$ and, when $\beta$ is a Pisot number, form
   a finite subset of $\mathbb{Q}[\beta]$; the same finiteness transfers to
   `initialErdosMeasure A β`.
2. **Finite carry automaton for zero expansions (Lemma 3)**: for any finite integer alphabet
   and Pisot base $\beta$, a finite deterministic carry automaton recognizes both the finite
   zero-valuation language $\mathcal{L}_0$ and the infinite zero-expansion shift
   $\mathcal{K}_0^+$.
3. **Openness of atom preimages (Lemma 4)**: for any atom $x$ of `erdosMeasure A β`, its
   valuation fiber $(\phi^+)^{-1}(\{x\})$ is open in `oneSidedShift A`.
4. **Cycle values and purity/topological dichotomy (Theorem 1, Theorem 2, Theorem 3)**:
   finiteness of $\phi^+(\mathcal{K}^+)$ is equivalent to constancy of normalized cycle values at
   each vertex; either $\phi^+(\mathcal{K}^+)$ is finite (with size at most $|V|$) and
   `erdosMeasure A β` is purely atomic, or $\phi^+(\mathcal{K}^+)$ is perfect and uncountable and
   `erdosMeasure A β` is atomless, completing the atom-count and finiteness assertions for
   `erdosMeasure A β` and `initialErdosMeasure A β`.
5. **Hausdorff-dimension upper bound and necessary condition for absolute continuity (Remark 1)**:
   $\dim_{\mathrm{H}}(\phi^+(\mathcal{K}^+)) \le \log \lambda / \log \beta$, so absolute
   continuity of `erdosMeasure A β` with respect to Lebesgue measure requires $\beta \le \lambda$.

## Main declarations

* `Papers.arxiv_1908_09023.mem_intermediateField_adjoin_of_erdosMeasure_singleton_ne_zero`,
  `Papers.arxiv_1908_09023.atoms_erdosMeasure_subset_adjoin_rat`,
  `Papers.arxiv_1908_09023.finite_atoms_erdosMeasure`,
  `Papers.arxiv_1908_09023.finite_atoms_initialErdosMeasure`: $\mathbb{Q}(\beta)$-membership and
  Pisot finiteness of atoms of $\nu$ and $\nu_I$.
* `Papers.arxiv_1908_09023.zeroExpansionWords`,
  `Papers.arxiv_1908_09023.zeroExpansionShift`,
  `Papers.arxiv_1908_09023.exists_automaton_zeroExpansion`,
  `Papers.arxiv_1908_09023.isRegularIntLanguage_zeroExpansionWords`,
  `Papers.arxiv_1908_09023.exists_pisot_zeroExpansionWords_empty_zeroExpansionShift_nonempty`:
  finite deterministic carry automaton recognizing $\mathcal{L}_0$ and $\mathcal{K}_0^+$, together
  with the non-empty shift witness when no non-empty finite word sums to zero.
* `Papers.arxiv_1908_09023.isOpen_preimage_phiPlus_singleton_of_erdosMeasure_ne_zero`: openness
  of $(\phi^+)^{-1}(\{x\})$ for every atom $x$ of $\nu$.
* `Papers.arxiv_1908_09023.IsCycleAt`, `Papers.arxiv_1908_09023.cycleValue`,
  `Papers.arxiv_1908_09023.range_phiPlus_finite_iff_forall_cycleValue_eq`,
  `Papers.arxiv_1908_09023.range_phiPlus_finite_or_perfect_and_erdosMeasure`,
  `Papers.arxiv_1908_09023.purity_and_atom_bound_erdosMeasure`: cycle-value characterization,
  finite-or-perfect dichotomy, and full purity and atom-cardinality theorem.
* `Papers.arxiv_1908_09023.one_le_perronEigenvalue`,
  `Papers.arxiv_1908_09023.dimH_range_phiPlus_le`,
  `Papers.arxiv_1908_09023.le_perronEigenvalue_of_absolutelyContinuous_erdosMeasure`: Hausdorff
  dimension bound $\dim_{\mathrm{H}}(\phi^+(\mathcal{K}^+)) \le \log \lambda / \log \beta$ and the
  necessary inequality $\beta \le \lambda$ for absolute continuity.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 5 (`Sofic.tex`, lines 461–700): Theorem 1, Lemma 2, Lemma 3, Lemma 4, Theorem 2,
  Theorem 3, and Remark 1 (lines 694–700).

## Formalization Notes

* In `Sofic.tex` (Section 5, proof of Lemma 3, lines 579–585), the proof begins by assuming the
  set of non-empty finite zero-valuation words in $\mathcal{L}_0$ is non-empty ("otherwise the
  assertion is trivial") and defines the state set $E$ exclusively from suffixes of non-empty words
  in $\mathcal{L}_0$. However, absence of non-empty words in $\mathcal{L}_0$ does not imply
  $\mathcal{K}_0^+ = \emptyset$: for $\mathcal{A} = \{-1, 1\}$ and the Pisot number $\beta = 2$,
  parity rules out any non-empty word in $\mathcal{L}_0$ while
  $1/2 - \sum_{k=2}^\infty 1/2^k = 0$ lies in $\mathcal{K}_0^+$
  (`exists_pisot_zeroExpansionWords_empty_zeroExpansionShift_nonempty`). Defining the carry state
  set unconditionally as all algebraic integers in $[-\frac{M}{\beta - 1}, \frac{M}{\beta - 1}]$ of
  the form $-\sum_{k < m} c_k \beta^k$ ($c_k \in \mathcal{A}$) yields a finite deterministic
  automaton recognizing both $\mathcal{L}_0$ and $\mathcal{K}_0^+$ without assuming non-emptiness
  of non-trivial finite zero expansions (`exists_automaton_zeroExpansion`).
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal IntermediateField Matrix NNReal Topology

namespace Papers.arxiv_1908_09023

/-! ### 1. Atoms of `erdosMeasure` lie in `ℚ(β)` and form a finite set -/

section AtomsOfErdosMeasure

private theorem pow_mul_phiLang_eq_sum_range_reflect {β : ℝ} (hβ : β ≠ 0) (w : List ℤ) :
    β ^ w.length * phiLang β w =
      ∑ k ∈ Finset.range w.length, (w[w.length - 1 - k]?.getD 0 : ℝ) * β ^ k := by
  rw [phiLang_def, Finset.mul_sum]
  let f : ℕ → ℝ := fun j ↦ (w[j]?.getD 0 : ℝ) * β ^ (w.length - 1 - j)
  have h1 : (∑ k : Fin w.length, β ^ w.length * ((w[k.1] : ℝ) / β ^ ((k : ℕ) + 1))) =
      ∑ j ∈ Finset.range w.length, f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : w.length = (w.length - 1 - (k : ℕ)) + ((k : ℕ) + 1) := by omega
    simp only [f, List.getElem?_eq_getElem k.2, Option.getD_some]
    nth_rw 1 [hexp]; rw [pow_add]
    have hpow_ne : β ^ ((k : ℕ) + 1) ≠ 0 := pow_ne_zero _ hβ
    field_simp
  rw [h1, ← Finset.sum_range_reflect f w.length]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < w.length := Finset.mem_range.mp hk
  simp [f, show w.length - 1 - (w.length - 1 - k) = k by omega]

private theorem exists_shift_return_of_erdosMeasure_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : 1 < β) {x y : ℝ}
    (hx : erdosMeasure A β {x} ≠ 0) (hy : erdosMeasure A β {y} ≠ 0) :
    ∃ (n : ℕ), 1 ≤ n ∧ ∃ z : oneSidedShift A,
      phiPlus A β z = x ∧ phiPlus A β ((shiftPlus A)^[n] z) = y := by
  have _ := isProbabilityMeasure_parryMeasure_of_isPrimitive A hprim
  let Ax := phiPlus A β ⁻¹' {x}; let Ay := phiPlus A β ⁻¹' {y}
  have hAx_m : MeasurableSet Ax := (measurable_phiPlus A hβ) (measurableSet_singleton x)
  have hAy_m : MeasurableSet Ay := (measurable_phiPlus A hβ) (measurableSet_singleton y)
  have hAx_ne : parryMeasure A Ax ≠ 0 := by
    rwa [erdosMeasure_def, Measure.map_apply (measurable_phiPlus A hβ) (measurableSet_singleton x)]
      at hx
  have hAy_ne : parryMeasure A Ay ≠ 0 := by
    rwa [erdosMeasure_def, Measure.map_apply (measurable_phiPlus A hβ) (measurableSet_singleton y)]
      at hy
  have hmix := (MeasureTheory.isStronglyMixing_prob_iff.mp
    (isStronglyMixing_shiftPlus A hprim)).2 hAy_m hAx_m
  have hev := hmix.eventually (Ioi_mem_nhds (mul_pos
    (ENNReal.toReal_pos hAy_ne (measure_ne_top _ _))
    (ENNReal.toReal_pos hAx_ne (measure_ne_top _ _))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hpos := hN (max N 1) (le_max_left N 1)
  have hne : ((shiftPlus A)^[max N 1] ⁻¹' Ay ∩ Ax).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨z, hz_y, hz_x⟩ := hne
  exact ⟨max N 1, le_max_right N 1, z, hz_x, hz_y⟩

private theorem nonempty_preimage_phiPlus_of_erdosMeasure_ne_zero
    {V : Type*} [Fintype V] (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) {x : ℝ}
    (hx : erdosMeasure A β {x} ≠ 0) : (phiPlus A β ⁻¹' {x}).Nonempty := by
  refine nonempty_of_measure_ne_zero (μ := parryMeasure A) ?_
  rwa [erdosMeasure_def, Measure.map_apply (measurable_phiPlus A hβ) (measurableSet_singleton x)]
    at hx

/-- Every atom `x` of `erdosMeasure A β` for a primitive automaton `A` and base `β > 1` belongs to
the simple rational extension field `ℚ(β)`. -/
theorem mem_intermediateField_adjoin_of_erdosMeasure_singleton_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : erdosMeasure A β {x} ≠ 0) :
    x ∈ ℚ⟮β⟯ := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨n, hn, z, hzx, hzn⟩ :=
    exists_shift_return_of_erdosMeasure_ne_zero A hprim hβ hx hx
  have hiter := phiPlus_eq_phiLang_add_shiftPlus_iterate A hβ n z
  rw [hzx, hzn] at hiter
  let w : List ℤ := List.ofFn fun i : Fin n ↦ z.1 i
  have hpow_ne : β ^ n ≠ 0 := (pow_pos hβ0 n).ne'
  have hlin : (β ^ n - 1) * x = β ^ n * phiLang β w := by
    have hmul : β ^ n * x = β ^ n * phiLang β w + x := by
      calc β ^ n * x = β ^ n * (phiLang β w + x / β ^ n) := congrArg (β ^ n * ·) hiter
        _ = β ^ n * phiLang β w + x := by rw [mul_add, mul_div_cancel₀ _ hpow_ne]
    linarith
  have hβ_mem : β ∈ ℚ⟮β⟯ := IntermediateField.mem_adjoin_simple_self ℚ β
  have hnum_mem : β ^ n * phiLang β w ∈ ℚ⟮β⟯ := by
    have hsum_n : β ^ n * phiLang β w =
        ∑ k ∈ Finset.range n, (w[n - 1 - k]?.getD 0 : ℝ) * β ^ k := by
      simpa [w] using pow_mul_phiLang_eq_sum_range_reflect hβ0.ne' w
    rw [hsum_n]
    exact sum_mem fun k _ ↦ mul_mem (intCast_mem ℚ⟮β⟯ _) (pow_mem hβ_mem k)
  have hden_ne : β ^ n - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hβ (by omega)).ne'
  rw [show x = (β ^ n * phiLang β w) / (β ^ n - 1) by
    rw [eq_div_iff hden_ne, mul_comm]; exact hlin]
  exact div_mem hnum_mem (sub_mem (pow_mem hβ_mem n) (one_mem ℚ⟮β⟯))

/-- For a primitive automaton `A` and a Pisot number `β`, every atom of `erdosMeasure A β` belongs
to the `ℚ`-subalgebra `ℚ[β] = ℚ(β)`. -/
theorem atoms_erdosMeasure_subset_adjoin_rat
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : TauCeti.IsPisot β) :
    {x : ℝ | erdosMeasure A β {x} ≠ 0} ⊆ (Algebra.adjoin ℚ ({β} : Set ℝ) : Set ℝ) := by
  rw [← coe_intermediateField_adjoin_eq_adjoin hβ]
  exact fun _ hx ↦
    mem_intermediateField_adjoin_of_erdosMeasure_singleton_ne_zero A hprim hβ.one_lt hx

/-- For a primitive automaton `A` and a Pisot number `β`, the set of atoms of `erdosMeasure A β`
is finite. -/
theorem finite_atoms_erdosMeasure
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : TauCeti.IsPisot β) :
    {x : ℝ | erdosMeasure A β {x} ≠ 0}.Finite := by
  by_cases hP : {x : ℝ | erdosMeasure A β {x} ≠ 0}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hP
    let M : ℝ := ∑ a ∈ A.alphabet, |(a : ℝ)|
    have hβ1 : 1 < β := hβ.one_lt
    have hβ0 : 0 < β := zero_lt_one.trans hβ1
    refine (finite_pisot_rat_bounded_orbit hβ
      (atoms_erdosMeasure_subset_adjoin_rat A hprim hβ hx₀) (M / (β - 1)) M).subset ?_
    intro y hy
    obtain ⟨w₀, hw₀⟩ := nonempty_preimage_phiPlus_of_erdosMeasure_ne_zero A hβ1 hy
    have hy_abs : |y| ≤ M / (β - 1) := by
      rw [← mem_singleton_iff.mp hw₀]; exact abs_phiPlus_le A hβ1 w₀
    obtain ⟨n, _, z, hzx₀, hzy⟩ := exists_shift_return_of_erdosMeasure_ne_zero A hprim hβ1 hx₀ hy
    have hiter := phiPlus_eq_phiLang_add_shiftPlus_iterate A hβ1 n z
    rw [hzx₀, hzy] at hiter
    let w : List ℤ := List.ofFn fun i : Fin n ↦ z.1 i
    have hpow_ne : β ^ n ≠ 0 := (pow_pos hβ0 n).ne'
    have hy_eq : y = β ^ n * x₀ - β ^ n * phiLang β w := by
      have hmul : β ^ n * x₀ = β ^ n * phiLang β w + y := by
        calc β ^ n * x₀ = β ^ n * (phiLang β w + y / β ^ n) := congrArg (β ^ n * ·) hiter
          _ = β ^ n * phiLang β w + y := by rw [mul_add, mul_div_cancel₀ _ hpow_ne]
      linarith
    have hsum_n : β ^ n * phiLang β w =
        ∑ k ∈ Finset.range n, (w[n - 1 - k]?.getD 0 : ℝ) * β ^ k := by
      simpa [w] using pow_mul_phiLang_eq_sum_range_reflect hβ0.ne' w
    refine ⟨hy_abs, n, n, fun k ↦ z.1 (n - 1 - k), fun k _ ↦ ?_, ?_⟩
    · exact Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (mem_alphabet_of_mem_oneSidedShift A z.2 _)
    · rw [hy_eq, hsum_n]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have hidx : n - 1 - k < w.length := by simp [w]; omega
      rw [List.getElem?_eq_getElem hidx, Option.getD_some]
      simp [w]
  · rw [not_nonempty_iff_eq_empty.mp hP]
    exact finite_empty

/-- For a primitive automaton `A` with nonempty initial state set and a Pisot number `β`, the set
of atoms of `initialErdosMeasure A β` is finite. -/
theorem finite_atoms_initialErdosMeasure
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    {x : ℝ | initialErdosMeasure A β {x} ≠ 0}.Finite := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hac := absolutelyContinuous_initialErdosMeasure_erdosMeasure A hprim.isIrreducible hI
    hβ.one_lt
  exact (finite_atoms_erdosMeasure A hprim hβ).subset fun x hx h0 ↦ hx (hac h0)

end AtomsOfErdosMeasure

/-! ### 2. Finite carry automaton for zero-valuation words and shifts -/

section ZeroExpansionAutomaton

/-- Finite integer words over `alphabet` whose base-`β` geometric valuation `phiLang β w` equals
`0` (including the empty word `[]`). -/
def zeroExpansionWords (alphabet : Finset ℤ) (β : ℝ) : Set (List ℤ) :=
  {w | (∀ a ∈ w, a ∈ alphabet) ∧ phiLang β w = 0}

/-- Definitional unfolding of `zeroExpansionWords`. -/
theorem zeroExpansionWords_def (alphabet : Finset ℤ) (β : ℝ) :
    zeroExpansionWords alphabet β = {w | (∀ a ∈ w, a ∈ alphabet) ∧ phiLang β w = 0} := by
  rfl

/-- Membership characterization for `zeroExpansionWords`. -/
@[simp, grind =]
theorem mem_zeroExpansionWords_iff {alphabet : Finset ℤ} {β : ℝ} {w : List ℤ} :
    w ∈ zeroExpansionWords alphabet β ↔ (∀ a ∈ w, a ∈ alphabet) ∧ phiLang β w = 0 := by
  rfl

/-- The empty word belongs to `zeroExpansionWords alphabet β`. -/
theorem nil_mem_zeroExpansionWords (alphabet : Finset ℤ) (β : ℝ) :
    [] ∈ zeroExpansionWords alphabet β := by
  simp

/-- Infinite sequences over `alphabet` whose base-`β` geometric series sums to `0`. -/
def zeroExpansionShift (alphabet : Finset ℤ) (β : ℝ) : Set (ℕ → ℤ) :=
  {x | (∀ n, x n ∈ alphabet) ∧ (∑' n : ℕ, (x n : ℝ) / β ^ (n + 1)) = 0}

/-- Definitional unfolding of `zeroExpansionShift`. -/
theorem zeroExpansionShift_def (alphabet : Finset ℤ) (β : ℝ) :
    zeroExpansionShift alphabet β =
      {x | (∀ n, x n ∈ alphabet) ∧ (∑' n : ℕ, (x n : ℝ) / β ^ (n + 1)) = 0} := by
  rfl

/-- Membership characterization for `zeroExpansionShift`. -/
@[simp, grind =]
theorem mem_zeroExpansionShift_iff {alphabet : Finset ℤ} {β : ℝ} {x : ℕ → ℤ} :
    x ∈ zeroExpansionShift alphabet β ↔
      (∀ n, x n ∈ alphabet) ∧ (∑' n : ℕ, (x n : ℝ) / β ^ (n + 1)) = 0 := by
  rfl

private def carryStateSet (alphabet : Finset ℤ) (β : ℝ) : Set ℝ :=
  {z : ℝ | |z| ≤ (∑ a ∈ alphabet, |(a : ℝ)|) / (β - 1) ∧
    ∃ (m : ℕ) (c : ℕ → ℤ),
      (∀ k < m, c k ∈ alphabet) ∧ z = - ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ k}

private theorem zero_mem_carryStateSet (alphabet : Finset ℤ) {β : ℝ} (hβ : 1 < β) :
    (0 : ℝ) ∈ carryStateSet alphabet β :=
  ⟨by rw [abs_zero]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.mpr hβ).le,
    0, fun _ ↦ 0, by simp, by simp⟩

private theorem step_mem_carryStateSet {alphabet : Finset ℤ} {β u : ℝ} {a : ℤ}
    (hu : u ∈ carryStateSet alphabet β) (ha : a ∈ alphabet)
    (hbnd : |β * u - (a : ℝ)| ≤ (∑ b ∈ alphabet, |(b : ℝ)|) / (β - 1)) :
    β * u - (a : ℝ) ∈ carryStateSet alphabet β := by
  obtain ⟨_, m, c, hc, rfl⟩ := hu
  refine ⟨hbnd, m + 1, fun j ↦ if j = 0 then a else c (j - 1), ?_, ?_⟩
  · intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using ha
    · simp only [hj0, ↓reduceIte]; exact hc (j - 1) (by omega)
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, pow_zero, mul_one, Nat.add_succ_sub_one, Nat.add_zero,
      Nat.succ_ne_zero]
    rw [mul_neg, Finset.mul_sum]
    have hsum : (∑ x ∈ Finset.range m, β * ((c x : ℝ) * β ^ x)) =
        ∑ k ∈ Finset.range m, (c k : ℝ) * β ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    rw [hsum]; ring

private theorem finite_carryStateSet (alphabet : Finset ℤ) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    (carryStateSet alphabet β).Finite := by
  let M : ℝ := ∑ a ∈ alphabet, |(a : ℝ)|
  refine (finite_pisot_bounded_orbit hβ
    (zero_mem (Algebra.adjoin ℤ ({β} : Set ℝ))) (M / (β - 1)) M).subset ?_
  rintro z ⟨hzR, m, c, hc, rfl⟩
  exact ⟨hzR, 0, m, c, fun k hk ↦
    Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun _ _ ↦ abs_nonneg _) (hc k hk),
    by simp⟩

private noncomputable def carryAutomaton (alphabet : Finset ℤ) {β : ℝ}
    (hβ : TauCeti.IsPisot β) : LabeledAutomaton ↥(carryStateSet alphabet β) :=
  let _ : Finite ↥(carryStateSet alphabet β) := (finite_carryStateSet alphabet hβ).to_subtype
  let _ : Fintype ↥(carryStateSet alphabet β) := Fintype.ofFinite _
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  let z₀ : ↥(carryStateSet alphabet β) := ⟨0, zero_mem_carryStateSet alphabet hβ.one_lt⟩
  { alphabet := alphabet
    edges := Finset.univ.filter fun uv ↦ ∃ a ∈ alphabet, uv.2.1 = β * uv.1.1 - (a : ℝ)
    label := fun e ↦
      let hex := (Finset.mem_filter.mp e.2).2
      ⟨hex.choose, hex.choose_spec.1⟩
    initial := {z₀}
    terminal := {z₀} }

private theorem mem_edges_carryAutomaton_iff {alphabet : Finset ℤ} {β : ℝ}
    (hβ : TauCeti.IsPisot β) {u v : ↥(carryStateSet alphabet β)} :
    (u, v) ∈ (carryAutomaton alphabet hβ).edges ↔ ∃ a ∈ alphabet, v.1 = β * u.1 - (a : ℝ) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  simp [carryAutomaton]

private theorem label_carryAutomaton_eq_iff {alphabet : Finset ℤ} {β : ℝ}
    (hβ : TauCeti.IsPisot β) (e : (carryAutomaton alphabet hβ).edges) (a : ℤ) :
    ((carryAutomaton alphabet hβ).label e : ℤ) = a ↔
      a ∈ alphabet ∧ e.1.2.1 = β * e.1.1.1 - (a : ℝ) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  have hlbl_mem : ((carryAutomaton alphabet hβ).label e : ℤ) ∈ alphabet ∧
      e.1.2.1 = β * e.1.1.1 - ((carryAutomaton alphabet hβ).label e : ℝ) := by
    dsimp [carryAutomaton]
    exact ⟨(Finset.mem_filter.mp e.2).2.choose_spec.1,
      (Finset.mem_filter.mp e.2).2.choose_spec.2⟩
  refine ⟨fun h ↦ h ▸ hlbl_mem, fun ⟨_, heq⟩ ↦ ?_⟩
  have hcast : (((carryAutomaton alphabet hβ).label e : ℤ) : ℝ) = (a : ℝ) := by
    linarith [hlbl_mem.2]
  exact Int.cast_injective hcast

private theorem walk_invariant_carryAutomaton {alphabet : Finset ℤ} {β : ℝ}
    (hβ : TauCeti.IsPisot β) :
    ∀ {p : List (carryAutomaton alphabet hβ).edges} (hp : p ≠ []),
      IsEdgeChain (carryAutomaton alphabet hβ) p →
      ((p.head hp).1.1 : ℝ) =
        phiLang β (walkWord (carryAutomaton alphabet hβ) p) +
          ((p.getLast hp).1.2 : ℝ) / β ^ p.length
  | [], hp, _ => absurd rfl hp
  | [e], _, _ => by
    have hβ_ne : β ≠ 0 := (zero_lt_one.trans hβ.one_lt).ne'
    have hrel := ((label_carryAutomaton_eq_iff hβ e _).mp rfl).2
    simp only [List.head_cons, List.getLast_singleton, walkWord_singleton, phiLang_singleton,
      List.length_singleton, pow_one]
    field_simp; linarith
  | e₁ :: e₂ :: es, _, hch => by
    have hβ_ne : β ≠ 0 := (zero_lt_one.trans hβ.one_lt).ne'
    have hrel := ((label_carryAutomaton_eq_iff hβ e₁ _).mp rfl).2
    obtain ⟨hlink, hch_tail⟩ := (isEdgeChain_cons_cons _ e₁ e₂ es).mp hch
    have htail_ne : e₂ :: es ≠ [] := List.cons_ne_nil _ _
    have ih := walk_invariant_carryAutomaton hβ htail_ne hch_tail
    simp only [List.head_cons] at ih ⊢
    rw [← hlink] at ih
    have hu1 : (e₁.1.1 : ℝ) =
        ((carryAutomaton alphabet hβ).label e₁ : ℝ) / β + (e₁.1.2 : ℝ) / β := by
      field_simp; linarith
    rw [walkWord_cons, phiLang_cons hβ_ne, List.length_cons, List.getLast_cons htail_ne, hu1, ih,
      pow_succ]
    field_simp; ring

private theorem abs_tsum_digit_le {alphabet : Finset ℤ} {β : ℝ} (hβ : 1 < β)
    {y : ℕ → ℤ} (hy : ∀ n, y n ∈ alphabet) :
    |∑' n : ℕ, (y n : ℝ) / β ^ (n + 1)| ≤ (∑ a ∈ alphabet, |(a : ℝ)|) / (β - 1) := by
  let M : ℝ := ∑ a ∈ alphabet, |(a : ℝ)|
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsum := summable_geometric_digit (K := {z | ∀ n, z n ∈ alphabet}) subset_rfl hβ ⟨y, hy⟩
  have hgeom : Summable (fun n : ℕ ↦ (M / β) * (β⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ)).mul_left _
  have htsum : (∑' n : ℕ, (M / β) * (β⁻¹) ^ n) = M / (β - 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hβ0.le)
      (inv_lt_one_of_one_lt₀ hβ)]
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have h1_ne : 1 - β⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hβ).ne'
    have hβ1_ne : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
    field_simp
  rw [← Real.norm_eq_abs, ← htsum]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans (hsum.norm.tsum_le_tsum (fun n ↦ ?_) hgeom)
  have habs : |(y n : ℝ)| ≤ M :=
    Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun _ _ ↦ abs_nonneg _) (hy n)
  have hpow : (M / β) * (β⁻¹) ^ n = M / β ^ (n + 1) := by
    rw [pow_succ', inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 (n + 1)), hpow]
  exact div_le_div_of_nonneg_right habs (pow_nonneg hβ0.le _)

private noncomputable def mapAutomaton {V W : Type*} (e : V ≃ W)
    (A : LabeledAutomaton V) : LabeledAutomaton W where
  alphabet := A.alphabet
  edges := A.edges.map (Equiv.prodCongr e e).toEmbedding
  label d := A.label ⟨(e.symm d.1.1, e.symm d.1.2), Finset.mem_map_equiv.mp d.2⟩
  initial := A.initial.map e.toEmbedding
  terminal := A.terminal.map e.toEmbedding

private theorem recognizedLanguage_mapAutomaton {V W : Type*} (e : V ≃ W)
    (A : LabeledAutomaton V) :
    recognizedLanguage (mapAutomaton e A) = recognizedLanguage A := by
  let fEdge : A.edges ≃ (mapAutomaton e A).edges :=
    { toFun := fun d ↦ ⟨(e d.1.1, e d.1.2), Finset.mem_map_equiv.mpr (by simp [d.2])⟩
      invFun := fun d ↦ ⟨(e.symm d.1.1, e.symm d.1.2), Finset.mem_map_equiv.mp d.2⟩
      left_inv := fun d ↦ Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
      right_inv := fun d ↦ Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)) }
  have hlbl : ∀ d : A.edges, ((mapAutomaton e A).label (fEdge d) : ℤ) = (A.label d : ℤ) := by
    intro d; dsimp [mapAutomaton, fEdge]; congr 2
    exact Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  have hchain : ∀ p : List A.edges,
      IsEdgeChain (mapAutomaton e A) (p.map fEdge) ↔ IsEdgeChain A p := by
    intro p; rw [isEdgeChain_iff_getElem, isEdgeChain_iff_getElem]
    simp only [List.length_map, List.getElem_map]
    exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ e.injective.eq_iff
  have hwords :
      ∀ n : ℕ, recognizedWordsOfLen (mapAutomaton e A) n = recognizedWordsOfLen A n := by
    intro n; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · ext w; simp only [mem_recognizedWordsOfLen_iff _ (Nat.pos_of_ne_zero hn)]
      constructor
      · rintro ⟨q, hq_len, hq_acc, rfl⟩
        obtain ⟨hq_ne, hq_ch, hq_i, hq_t⟩ := (isAcceptingWalk_iff _).mp hq_acc
        let p : List A.edges := q.map fEdge.symm
        have hpq : p.map fEdge = q := by simp [p, List.map_map, Function.comp_def]
        have hp_ne : p ≠ [] := by simp [p, hq_ne]
        refine ⟨p, by simp [p, hq_len], (isAcceptingWalk_iff A).mpr
          ⟨hp_ne, (hchain p).mp (hpq ▸ hq_ch), ?_, ?_⟩, ?_⟩
        · have hhead : (q.head hq_ne).1.1 = e (p.head hp_ne).1.1 := by
            cases q with
            | nil => exact absurd rfl hq_ne
            | cons d ds => simp [p, fEdge]
          rw [hhead] at hq_i; simpa [mapAutomaton] using hq_i
        · have hlast : (q.getLast hq_ne).1.2 = e (p.getLast hp_ne).1.2 := by
            have hget : q.getLast hq_ne = fEdge (p.getLast hp_ne) := by
              have hmap_ne : p.map fEdge ≠ [] := by simp [hp_ne]
              rw [← List.getLast_map (f := fEdge) hmap_ne]
              exact List.getLast_congr hq_ne hmap_ne hpq.symm
            rw [hget]; rfl
          rw [hlast] at hq_t; simpa [mapAutomaton] using hq_t
        · simp [walkWord_def, p, List.map_map, Function.comp_def, ← hlbl]
      · rintro ⟨p, hp_len, hp_acc, rfl⟩
        obtain ⟨hp_ne, hp_ch, hp_i, hp_t⟩ := (isAcceptingWalk_iff A).mp hp_acc
        let q := p.map fEdge
        have hq_ne : q ≠ [] := by simp [q, hp_ne]
        refine ⟨q, by simp [q, hp_len], (isAcceptingWalk_iff _).mpr
          ⟨hq_ne, (hchain p).mpr hp_ch, ?_, ?_⟩, ?_⟩
        · rw [List.head_map hq_ne]; exact Finset.mem_map.mpr ⟨(p.head hp_ne).1.1, hp_i, rfl⟩
        · rw [List.getLast_map hq_ne]; exact Finset.mem_map.mpr ⟨(p.getLast hp_ne).1.2, hp_t, rfl⟩
        · simp [walkWord_def, q, List.map_map, Function.comp_def, hlbl]
  simp_rw [recognizedLanguage_eq_iUnion, hwords]

/-- For any finite integer alphabet `alphabet` and Pisot number `β`, there exists a finite
deterministic automaton `B` over `alphabet` with a single initial state whose recognized finite
language is `zeroExpansionWords alphabet β` and whose initial infinite shift is
`zeroExpansionShift alphabet β`. -/
theorem exists_automaton_zeroExpansion (alphabet : Finset ℤ) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (B : LabeledAutomaton W),
      B.alphabet = alphabet ∧ B.initial.card = 1 ∧ IsDeterministicAutomaton B ∧
        recognizedLanguage B = zeroExpansionWords alphabet β ∧
        initialShift B = zeroExpansionShift alphabet β := by
  classical
  let W : Type := ↥(carryStateSet alphabet β)
  have _ : Finite W := (finite_carryStateSet alphabet hβ).to_subtype
  let instFin : Fintype W := Fintype.ofFinite W
  let B : LabeledAutomaton W := carryAutomaton alphabet hβ
  let z₀ : W := ⟨0, zero_mem_carryStateSet alphabet hβ.one_lt⟩
  have hβ1 : 1 < β := hβ.one_lt; have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hcard : B.initial.card = 1 := Finset.card_singleton z₀
  refine ⟨W, instFin, inferInstance, B, rfl, hcard, ?_, ?_, ?_⟩
  · rw [isDeterministicAutomaton_iff]
    refine ⟨hcard.le, fun v a e₁ e₂ hv₁ hv₂ ha₁ ha₂ ↦ ?_⟩
    have h₁ := ((label_carryAutomaton_eq_iff hβ e₁ a).mp ha₁).2
    have h₂ := ((label_carryAutomaton_eq_iff hβ e₂ a).mp ha₂).2
    rw [hv₁] at h₁; rw [hv₂] at h₂
    exact Subtype.ext (Prod.ext (hv₁.trans hv₂.symm) (Subtype.ext (h₁.trans h₂.symm)))
  · ext w; constructor
    · intro hw; rcases eq_or_ne w [] with rfl | hw_ne
      · exact nil_mem_zeroExpansionWords alphabet β
      · obtain ⟨p, _, hp_acc, rfl⟩ := (mem_recognizedWordsOfLen_iff B
          (List.length_pos_iff.mpr hw_ne)).mp ((mem_recognizedLanguage_iff B).mp hw)
        obtain ⟨hp_ne, hp_ch, hp_i, hp_t⟩ := (isAcceptingWalk_iff B).mp hp_acc
        have hinv := walk_invariant_carryAutomaton hβ hp_ne hp_ch
        have hi0 : ((p.head hp_ne).1.1 : ℝ) = 0 := by rw [Finset.mem_singleton.mp hp_i]
        have ht0 : ((p.getLast hp_ne).1.2 : ℝ) = 0 := by rw [Finset.mem_singleton.mp hp_t]
        rw [hi0, ht0, zero_div, add_zero] at hinv
        exact ⟨fun _ ha ↦ mem_alphabet_of_mem_walkWord B ha, hinv.symm⟩
    · rintro ⟨hw_alph, hw_zero⟩; rcases eq_or_ne w [] with rfl | hw_ne
      · exact nil_mem_recognizedLanguage B
      · let n : ℕ := w.length; have hn_pos : 1 ≤ n := List.length_pos_iff.mpr hw_ne
        let s : ℕ → ℝ := fun k ↦ phiLang β (w.drop k)
        have hs0 : s 0 = 0 := by simp [s, hw_zero]
        have hsn : s n = 0 := by simp [s, n]
        have hs_step : ∀ (k : ℕ) (hk : k < n), s (k + 1) = β * s k - (w[k] : ℝ) := fun k hk ↦ by
          have hcons : s k = (w[k] : ℝ) / β + s (k + 1) / β := by
            dsimp [s]; rw [List.drop_eq_getElem_cons hk, phiLang_cons hβ0.ne']
          have hβ_ne := hβ0.ne'; field_simp at hcons; linarith
        have hs_mem : ∀ k ≤ n, s k ∈ carryStateSet alphabet β := fun k hk ↦ by
          induction k with
          | zero => rw [hs0]; exact zero_mem_carryStateSet alphabet hβ1
          | succ j ih =>
            have hj : j < n := Nat.lt_of_succ_le hk
            rw [hs_step j hj]
            refine step_mem_carryStateSet (ih hj.le) (hw_alph w[j] (List.getElem_mem hj)) ?_
            rw [← hs_step j hj]
            exact abs_phiLang_le hβ1 fun _ ha ↦ hw_alph _ (List.mem_of_mem_drop ha)
        let mkE : Fin n → B.edges := fun i ↦
          ⟨(⟨s i.1, hs_mem i.1 i.2.le⟩, ⟨s (i.1 + 1), hs_mem (i.1 + 1) i.2⟩),
            (mem_edges_carryAutomaton_iff hβ).mpr
              ⟨w[i.1], hw_alph w[i.1] (List.getElem_mem i.2), hs_step i.1 i.2⟩⟩
        let p := List.ofFn mkE
        have hp_len : p.length = n := List.length_ofFn
        have hp_ne : p ≠ [] := List.length_pos_iff.mp (hp_len ▸ hn_pos)
        rw [mem_recognizedLanguage_iff, mem_recognizedWordsOfLen_iff B hn_pos]
        refine ⟨p, hp_len, (isAcceptingWalk_iff B).mpr ⟨hp_ne, ?_, ?_, ?_⟩, ?_⟩
        · rw [isEdgeChain_iff_getElem]; intro i hi; rw [hp_len] at hi; simp [p, mkE]
        · simp only [p, List.head_eq_getElem, List.getElem_ofFn, mkE]
          exact Finset.mem_singleton.mpr (Subtype.ext hs0)
        · have hlast : (p.getLast hp_ne).1.2 = z₀ := by
            rw [List.getLast_eq_getElem]
            apply Subtype.ext
            simp only [p, hp_len, List.getElem_ofFn, mkE, z₀, Nat.sub_add_cancel hn_pos]
            exact hsn
          exact Finset.mem_singleton.mpr hlast
        · apply List.ext_getElem (by simp [hp_len, n])
          intro i _ hi₂; rw [getElem_walkWord]; simp only [p, List.getElem_ofFn]
          exact (label_carryAutomaton_eq_iff hβ (mkE ⟨i, hi₂⟩) w[i]).mpr
            ⟨hw_alph w[i] (List.getElem_mem hi₂), hs_step i hi₂⟩
  · let R : ℝ := (∑ a ∈ alphabet, |(a : ℝ)|) / (β - 1)
    let K : Set (ℕ → ℤ) := {y | ∀ n, y n ∈ alphabet}
    ext x; constructor
    · intro hx; obtain ⟨e, he0, he_ch, hlbl⟩ := (mem_initialShift_iff B).mp hx
      have hx_alph : ∀ n, x n ∈ alphabet := fun n ↦ by rw [hlbl n]; exact (B.label (e n)).2
      refine ⟨hx_alph, tendsto_nhds_unique
        (summable_geometric_digit (K := K) subset_rfl hβ1 ⟨x, hx_alph⟩).hasSum.tendsto_sum_nat ?_⟩
      have hR_nn : 0 ≤ R :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.mpr hβ1).le
      have hpow0 : Tendsto (fun n : ℕ ↦ R / β ^ n) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
            (inv_lt_one_of_one_lt₀ hβ1)).const_mul R
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow0 ε hε
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      let p := List.ofFn fun i : Fin n ↦ e i
      have hp_len : p.length = n := List.length_ofFn
      have hp_ne : p ≠ [] := List.length_pos_iff.mp (hp_len ▸ hn1)
      have hinv := walk_invariant_carryAutomaton hβ hp_ne
        ((forall_isEdgeChain_ofFn_iff B).mpr he_ch n hn1)
      have hi0 : ((p.head hp_ne).1.1 : ℝ) = 0 := by
        have heq : (p.head hp_ne).1.1 = (e 0).1.1 := by rw [List.head_eq_getElem]; simp [p]
        rw [heq, Finset.mem_singleton.mp he0]
      have hphi_eq :
          phiLang β (walkWord B p) = ∑ k ∈ Finset.range n, (x k : ℝ) / β ^ (k + 1) := by
        have hlen_w : (walkWord B p).length = n := by rw [length_walkWord, hp_len]
        rw [phiLang_def, ← Fin.sum_univ_eq_sum_range,
          ← Fin.sum_congr' (fun k : Fin n ↦ (x k.1 : ℝ) / β ^ ((k : ℕ) + 1)) hlen_w]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hget : (walkWord B p)[k.1]'k.2 = x k := by
          rw [getElem_walkWord]; simp [p, hlbl]
        simp [hget]
      rw [hi0, hphi_eq, hp_len] at hinv
      have hval :
          ∑ k ∈ Finset.range n, (x k : ℝ) / β ^ (k + 1) =
            -(((p.getLast hp_ne).1.2 : ℝ) / β ^ n) := by
        linarith
      rw [Real.dist_eq, sub_zero, hval, abs_neg, abs_div, abs_of_pos (pow_pos hβ0 n)]
      have hRN := hN n ((le_max_left N 1).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hR_nn (pow_nonneg hβ0.le n))] at hRN
      exact (div_le_div_of_nonneg_right (p.getLast hp_ne).1.2.2.1
        (pow_nonneg hβ0.le n)).trans_lt hRN
    · rintro ⟨hx_alph, hx_zero⟩
      let t : ℕ → ℝ := fun m ↦ ∑' k : ℕ, (x (m + k) : ℝ) / β ^ (k + 1)
      have ht0 : t 0 = 0 := by simpa [t] using hx_zero
      have ht_step : ∀ m : ℕ, t (m + 1) = β * t m - (x m : ℝ) := fun m ↦ by
        have hK_inv : Set.MapsTo (fun (y : ℕ → ℤ) k ↦ y (k + 1)) K K := fun _ hy k ↦ hy (k + 1)
        let ym : K := ⟨fun k ↦ x (m + k), fun k ↦ hx_alph (m + k)⟩
        have hsh := tsum_geometric_digit_shift (K := K) subset_rfl hK_inv hβ1 ym
        have hlhs :
            (∑' k : ℕ, (((⟨fun j ↦ ym.1 (j + 1), hK_inv ym.2⟩ : K).1 k : ℝ) / β ^ (k + 1))) =
              t (m + 1) := by
          dsimp [t, ym]; congr 1 with k; rw [Nat.add_right_comm, Nat.add_assoc]
        have hrhs :
            β * (∑' k : ℕ, (ym.1 k : ℝ) / β ^ (k + 1)) - (ym.1 0 : ℝ) = β * t m - (x m : ℝ) := by
          simp [t, ym]
        exact hlhs.symm.trans (hsh.trans hrhs)
      have ht_mem : ∀ m : ℕ, t m ∈ carryStateSet alphabet β := fun m ↦ by
        induction m with
        | zero => rw [ht0]; exact zero_mem_carryStateSet alphabet hβ1
        | succ m ih =>
          rw [ht_step m]
          refine step_mem_carryStateSet ih (hx_alph m) ?_
          rw [← ht_step m]; exact abs_tsum_digit_le hβ1 fun k ↦ hx_alph (m + 1 + k)
      let e : ℕ → B.edges := fun m ↦
        ⟨(⟨t m, ht_mem m⟩, ⟨t (m + 1), ht_mem (m + 1)⟩),
          (mem_edges_carryAutomaton_iff hβ).mpr ⟨x m, hx_alph m, ht_step m⟩⟩
      rw [mem_initialShift_iff]
      exact ⟨e, Finset.mem_singleton.mpr (Subtype.ext ht0), fun _ ↦ rfl,
        fun m ↦ ((label_carryAutomaton_eq_iff hβ (e m) (x m)).mpr ⟨hx_alph m, ht_step m⟩).symm⟩

/-- For any finite integer alphabet `alphabet` and Pisot number `β`, the zero-valuation language
`zeroExpansionWords alphabet β` is a regular integer language over `alphabet`. -/
theorem isRegularIntLanguage_zeroExpansionWords (alphabet : Finset ℤ) {β : ℝ}
    (hβ : TauCeti.IsPisot β) :
    IsRegularIntLanguage alphabet (zeroExpansionWords alphabet β) := by
  obtain ⟨W, instFin, _, B, hB_alph, _, _, hB_lang, _⟩ :=
    exists_automaton_zeroExpansion alphabet hβ
  rw [isRegularIntLanguage_iff]
  refine ⟨fun w hw _ ha ↦ (mem_zeroExpansionWords_iff.mp hw).1 _ ha,
    Fintype.card W, mapAutomaton (Fintype.equivFin W) B, hB_alph, ?_⟩
  rw [recognizedLanguage_mapAutomaton, hB_lang]

/-- Explicit Pisot zero-expansion counterexample for `alphabet = {-1, 1}` and `β = 2`: `2` is a
Pisot number, no non-empty finite word over `{-1, 1}` sums to `0` in base `2` (so the suffix-sum
set over `0 ≤ s < |w|` is empty), yet `(1, -1, -1, …)` belongs to
`zeroExpansionShift {-1, 1} 2`. -/
theorem exists_pisot_zeroExpansionWords_empty_zeroExpansionShift_nonempty :
    TauCeti.IsPisot (2 : ℝ) ∧
      zeroExpansionWords ({-1, 1} : Finset ℤ) 2 \ {[]} = ∅ ∧
      {z : ℝ | ∃ w ∈ zeroExpansionWords ({-1, 1} : Finset ℤ) 2,
        ∃ s < w.length, z = phiLang 2 (w.drop s)} = ∅ ∧
      (fun n : ℕ ↦ if n = 0 then (1 : ℤ) else -1) ∈
        zeroExpansionShift ({-1, 1} : Finset ℤ) 2 := by
  have hno_nonempty : ∀ w ∈ zeroExpansionWords ({-1, 1} : Finset ℤ) 2, w = [] := by
    intro w ⟨hw_alph, hw_zero⟩
    by_contra hw_ne
    have hlen_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
    obtain ⟨m, hm⟩ : ∃ m : ℕ, w.length = m + 1 := ⟨w.length - 1, by omega⟩
    have hsum := pow_mul_phiLang_eq_sum_range_reflect (by norm_num : (2 : ℝ) ≠ 0) w
    rw [hw_zero, mul_zero, hm] at hsum
    simp only [Nat.add_sub_cancel] at hsum
    let c : ℕ → ℤ := fun k ↦ w[m - k]?.getD 0
    have hcast : (∑ k ∈ Finset.range (m + 1), c k * (2 : ℤ) ^ k) = 0 := by
      have hreal : (∑ k ∈ Finset.range (m + 1), (c k : ℝ) * (2 : ℝ) ^ k) = 0 := hsum.symm
      exact_mod_cast hreal
    rw [Finset.sum_range_succ'] at hcast
    have hm_lt : m < w.length := by omega
    have hg0 : c 0 * (2 : ℤ) ^ 0 = w[m]'hm_lt := by
      simp [c, List.getElem?_eq_getElem hm_lt]
    obtain ⟨q, hq⟩ : 2 ∣ ∑ j ∈ Finset.range m, c (j + 1) * (2 : ℤ) ^ (j + 1) :=
      Finset.dvd_sum fun j _ ↦ ⟨c (j + 1) * (2 : ℤ) ^ j, by rw [pow_succ]; ring⟩
    rw [hg0, hq] at hcast
    rcases Finset.mem_insert.mp (hw_alph _ (List.getElem_mem hm_lt)) with h1 | h1
    · omega
    · rw [Finset.mem_singleton] at h1; omega
  refine ⟨TauCeti.isPisot_ofNat 2, ?_, ?_, ?_⟩
  · ext w; simp only [Set.mem_sdiff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun ⟨hw, hne⟩ ↦ hne (hno_nonempty w hw)
  · ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨w, hw, s, hs, _⟩; rw [hno_nonempty w hw] at hs; simp at hs
  · let x : ℕ → ℤ := fun n ↦ if n = 0 then 1 else -1
    have hx_alph : ∀ n, x n ∈ ({-1, 1} : Finset ℤ) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn <;> simp [x, *]
    refine ⟨hx_alph, ?_⟩
    have hsplit := (summable_geometric_digit (K := {y | ∀ n, y n ∈ ({-1, 1} : Finset ℤ)})
      subset_rfl (by norm_num : (1 : ℝ) < 2) ⟨x, hx_alph⟩).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, zero_add, pow_one, x, ↓reduceIte, Int.cast_one] at hsplit
    have htail : (∑' k : ℕ, ((if k + 1 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) /
        (2 : ℝ) ^ (k + 1 + 1)) = -(1 / 2 : ℝ) := by
      have heq : (fun k : ℕ ↦ ((if k + 1 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) /
          (2 : ℝ) ^ (k + 1 + 1)) = fun k : ℕ ↦ (-1 / 4 : ℝ) * ((2⁻¹ : ℝ) ^ k) := by
        ext k; simp [pow_succ, div_eq_mul_inv, inv_pow]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    linarith

end ZeroExpansionAutomaton

/-! ### 3. Openness of atom preimages -/

section OpenAtomPreimages

/-- For a primitive automaton `A` and a Pisot number `β`, the valuation fiber
`phiPlus A β ⁻¹' {x}` of any atom `x` of `erdosMeasure A β` is open in `oneSidedShift A`. -/
theorem isOpen_preimage_phiPlus_singleton_of_erdosMeasure_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : TauCeti.IsPisot β) {x : ℝ} (hx : erdosMeasure A β {x} ≠ 0) :
    IsOpen (phiPlus A β ⁻¹' {x}) := by
  have hirr := hprim.isIrreducible; have hβ1 : 1 < β := hβ.one_lt
  have _ : IsProbabilityMeasure (erdosMeasure A β) := isProbabilityMeasure_erdosMeasure A hirr hβ1
  have _ : (parryMeasure A).IsOpenPosMeasure := isOpenPosMeasure_parryMeasure A hirr
  have hPc : erdosMeasure A β {y : ℝ | erdosMeasure A β {y} ≠ 0}ᶜ = 0 :=
    isPureAtomicMeasure_iff_atoms.mp
      ((isPureRealMeasure_erdosMeasure A hprim hβ1).isPureAtomicMeasure_of_exists_atom ⟨x, hx⟩)
  let U : Set ℝ := ({y : ℝ | erdosMeasure A β {y} ≠ 0} \ {x})ᶜ
  have hU_open : IsOpen U := ((finite_atoms_erdosMeasure A hprim hβ).sdiff).isClosed.isOpen_compl
  have hU_diff : U \ {x} = {y : ℝ | erdosMeasure A β {y} ≠ 0}ᶜ := by
    ext y; simp only [U, Set.mem_sdiff, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨hy, hne⟩ hP ↦ hy ⟨hP, hne⟩, fun hP ↦ ⟨fun h ↦ hP h.1, fun h ↦ hP (h ▸ hx)⟩⟩
  have hU_diff_open : IsOpen (U \ {x}) := hU_open.sdiff isClosed_singleton
  have hW_zero : parryMeasure A (phiPlus A β ⁻¹' (U \ {x})) = 0 := by
    rw [← Measure.map_apply (measurable_phiPlus A hβ1) hU_diff_open.measurableSet,
      ← erdosMeasure_def, hU_diff]
    exact hPc
  have hW_empty : phiPlus A β ⁻¹' (U \ {x}) = ∅ :=
    (hU_diff_open.preimage (continuous_phiPlus A hβ1)).eq_empty_of_measure_zero hW_zero
  have hpre_eq : phiPlus A β ⁻¹' {x} = phiPlus A β ⁻¹' U := by
    rw [← Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr (show x ∈ U from fun h ↦ h.2 rfl)),
      preimage_union, hW_empty, union_empty]
  rw [hpre_eq]; exact hU_open.preimage (continuous_phiPlus A hβ1)

end OpenAtomPreimages

/-! ### 4. Cycle values, coboundary constancy, and finite-or-perfect dichotomy -/

section CycleValuesAndDichotomy

/-- A non-empty valid edge walk `p` in `A` is a cycle based at vertex `v` if both its initial
vertex and its terminal vertex equal `v`. -/
def IsCycleAt {V : Type*} (A : LabeledAutomaton V) (v : V) (p : List A.edges) : Prop :=
  ∃ hp : p ≠ [], IsEdgeChain A p ∧ (p.head hp).1.1 = v ∧ (p.getLast hp).1.2 = v

/-- Definitional unfolding of `IsCycleAt`. -/
theorem isCycleAt_def {V : Type*} (A : LabeledAutomaton V) (v : V) (p : List A.edges) :
    IsCycleAt A v p =
      (∃ hp : p ≠ [], IsEdgeChain A p ∧ (p.head hp).1.1 = v ∧ (p.getLast hp).1.2 = v) := by
  rfl

/-- Logical characterization of `IsCycleAt`. -/
@[simp, grind =]
theorem isCycleAt_iff {V : Type*} {A : LabeledAutomaton V} {v : V} {p : List A.edges} :
    IsCycleAt A v p ↔
      ∃ hp : p ≠ [], IsEdgeChain A p ∧ (p.head hp).1.1 = v ∧ (p.getLast hp).1.2 = v := by
  rfl

/-- Normalized periodic base-`β` valuation `(1 - β ^ (-|p|))⁻¹ * phiLang β (walkWord A p)` of an
edge walk `p`. -/
noncomputable def cycleValue {V : Type*} (A : LabeledAutomaton V) (β : ℝ)
    (p : List A.edges) : ℝ :=
  (1 - (β ^ p.length)⁻¹)⁻¹ * phiLang β (walkWord A p)

/-- Definitional unfolding of `cycleValue`. -/
theorem cycleValue_def {V : Type*} (A : LabeledAutomaton V) (β : ℝ) (p : List A.edges) :
    cycleValue A β p = (1 - (β ^ p.length)⁻¹)⁻¹ * phiLang β (walkWord A p) := by
  rfl

private theorem not_countable_of_perfect_nonempty {C : Set ℝ} (hC : Perfect C)
    (hne : C.Nonempty) : ¬ C.Countable := by
  intro hcnt
  have _ : CompleteSpace C := hC.closed.completeSpace_coe
  have _ : Nonempty C := hne.to_subtype
  have _ : Countable C := hcnt.to_subtype
  obtain ⟨x, hx_int⟩ := nonempty_interior_of_iUnion_of_closed
    (fun x : C ↦ isClosed_singleton (x := x)) (by ext y; simp)
  obtain ⟨z, hz⟩ := hx_int
  have hzx : z = x := mem_singleton_iff.mp (interior_subset hz)
  subst hzx
  have hopen_sing : IsOpen ({z} : Set C) :=
    subset_antisymm interior_subset (singleton_subset_iff.mpr hz) ▸ isOpen_interior
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen_sing
  obtain ⟨y, ⟨hyU, hyC⟩, hy_ne⟩ := (preperfect_iff_nhds.mp hC.acc) z.1 z.2 U
    (hU_open.mem_nhds (show z ∈ Subtype.val ⁻¹' U from hU_pre ▸ mem_singleton z))
  have hy_mem : (⟨y, hyC⟩ : C) ∈ ({z} : Set C) := hU_pre ▸ (hyU : y ∈ U)
  exact hy_ne (congrArg Subtype.val (mem_singleton_iff.mp hy_mem))

private theorem exists_walk_between_of_isIrreducible {V : Type*} [Finite V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) (u v : V) :
    ∃ (p : List A.edges) (hp : p ≠ []),
      IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 = v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨m, hm_pos, hm_entry⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (transitionMatrixReal_nonneg A)).mp hirr u v
  rw [transitionMatrixReal_pow_apply, Nat.cast_pos] at hm_entry
  obtain ⟨p, hp_ne, _, hp_ch, hp_head, hp_last⟩ :=
    (transitionMatrix_pow_apply_pos_iff A hm_pos u v).mp hm_entry
  exact ⟨p, hp_ne, hp_ch, hp_head, hp_last⟩

private theorem range_phiPlus_subset_range_of_forall_cycleValue_eq
    {V : Type*} [Finite V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    {β : ℝ} (hβ : 1 < β) {c : V → ℝ}
    (hc : ∀ (v : V) (p : List A.edges), IsCycleAt A v p → cycleValue A β p = c v) :
    Set.range (phiPlus A β) ⊆ Set.range c := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hβ_ne : β ≠ 0 := hβ0.ne'
  have hcoboundary : ∀ e : A.edges, (A.label e : ℝ) = β * c e.1.1 - c e.1.2 := by
    intro e
    let u := e.1.1; let w := e.1.2
    obtain ⟨q, hq_ne, hq_ch, hq_head, hq_last⟩ :=
      exists_walk_between_of_isIrreducible A hirr w u
    let m := q.length
    have hm_pos : 1 ≤ m := List.length_pos_iff.mpr hq_ne
    have hcyc₁ : IsCycleAt A u (e :: q) := by
      refine ⟨List.cons_ne_nil _ _, ?_, rfl, by rw [List.getLast_cons hq_ne]; exact hq_last⟩
      cases q with
      | nil => exact absurd rfl hq_ne
      | cons _ _ => rw [isEdgeChain_cons_cons]; exact ⟨hq_head.symm, hq_ch⟩
    have hcyc₂ : IsCycleAt A w (q ++ [e]) := by
      have hne₂ : q ++ [e] ≠ [] := by simp [hq_ne]
      have hch₂ : IsEdgeChain A (q ++ [e]) :=
        (isEdgeChain_append A).mpr ⟨hq_ch, isEdgeChain_singleton A e,
          fun _ _ ↦ by simpa using hq_last⟩
      have hhead₂ : ((q ++ [e]).head hne₂).1.1 = w := by
        cases q with
        | nil => exact absurd rfl hq_ne
        | cons _ _ => simpa using hq_head
      exact ⟨hne₂, hch₂, hhead₂,
        by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil e [])]; rfl⟩
    have hv₁ := hc u (e :: q) hcyc₁
    have hv₂ := hc w (q ++ [e]) hcyc₂
    have h1_ne : 1 - (β ^ (m + 1))⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hβ (by omega))).ne'
    have heq₁ : (1 - (β ^ (m + 1))⁻¹) * c u =
        (A.label e : ℝ) / β + phiLang β (walkWord A q) / β := by
      rw [cycleValue_def, show (e :: q).length = m + 1 by rfl,
        inv_mul_eq_iff_eq_mul₀ h1_ne] at hv₁
      rw [← hv₁, walkWord_cons, phiLang_cons hβ_ne]
    have heq₂ : (1 - (β ^ (m + 1))⁻¹) * c w =
        phiLang β (walkWord A q) + (A.label e : ℝ) / β ^ (m + 1) := by
      rw [cycleValue_def, show (q ++ [e]).length = m + 1 by simp [m],
        inv_mul_eq_iff_eq_mul₀ h1_ne] at hv₂
      rw [← hv₂, walkWord_append, phiLang_append hβ_ne, walkWord_singleton, phiLang_singleton,
        length_walkWord]
      change phiLang β (walkWord A q) + (A.label e : ℝ) / β / β ^ m = _
      rw [div_div, ← pow_succ']
    have hmul₁ :
        β * ((1 - (β ^ (m + 1))⁻¹) * c u) = (A.label e : ℝ) + phiLang β (walkWord A q) := by
      rw [heq₁]; field_simp
    have hdiff : (1 - (β ^ (m + 1))⁻¹) * (β * c u - c w - (A.label e : ℝ)) = 0 := by
      have hpow_ne : β ^ (m + 1) ≠ 0 := (pow_pos hβ0 (m + 1)).ne'
      have hlhs : (1 - (β ^ (m + 1))⁻¹) * (β * c u - c w) =
          β * ((1 - (β ^ (m + 1))⁻¹) * c u) - (1 - (β ^ (m + 1))⁻¹) * c w := by ring
      have hrhs : (A.label e : ℝ) - (A.label e : ℝ) / β ^ (m + 1) =
          (1 - (β ^ (m + 1))⁻¹) * (A.label e : ℝ) := by rw [div_eq_mul_inv]; ring
      linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 h1_ne
    · linarith
  rintro _ ⟨x, rfl⟩
  obtain ⟨e, he_ch, hlbl⟩ := (mem_oneSidedShift_iff A).mp x.2
  have _ : Nonempty V := ⟨(e 0).1.1⟩
  have htele : ∀ N : ℕ, c (e 0).1.1 =
      phiLang β (List.ofFn fun i : Fin N ↦ x.1 i) + c (e N).1.1 / β ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show (List.ofFn fun i : Fin (N + 1) ↦ x.1 i) =
          (List.ofFn fun i : Fin N ↦ x.1 i) ++ [x.1 N] by rw [List.ofFn_succ']; simp,
        phiLang_append hβ_ne, List.length_ofFn, phiLang_singleton]
      have hcob := hcoboundary (e N); rw [← hlbl N, he_ch N] at hcob
      have hterm : (x.1 N : ℝ) / β / β ^ N + c (e (N + 1)).1.1 / β ^ (N + 1) =
          c (e N).1.1 / β ^ N := by
        rw [div_div, ← pow_succ', pow_succ]; field_simp; linarith
      rw [add_assoc, hterm, ih]
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ |c v|
  have hCmax_nn : 0 ≤ Cmax :=
    (abs_nonneg (c (e 0).1.1)).trans (Finset.le_sup' (fun v : V ↦ |c v|) (Finset.mem_univ _))
  let R : ℝ := (∑ a ∈ A.alphabet, |(a : ℝ)|) / (β - 1)
  have hR_nn : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.mpr hβ).le
  have hpow0 : Tendsto (fun N : ℕ ↦ (R + Cmax) / β ^ N) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
      (inv_lt_one_of_one_lt₀ hβ)).const_mul (R + Cmax)
  refine ⟨(e 0).1.1, Eq.symm (by_contra fun hne ↦ ?_)⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow0 _ (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hRN := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (add_nonneg hR_nn hCmax_nn) (pow_nonneg hβ0.le N))] at hRN
  have hbnd_c : |c (e N).1.1 / β ^ N| ≤ Cmax / β ^ N := by
    rw [abs_div, abs_of_pos (pow_pos hβ0 N)]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (fun v : V ↦ |c v|) (Finset.mem_univ _)) (pow_nonneg hβ0.le N)
  have hsub : phiPlus A β x - c (e 0).1.1 =
      (phiPlus A β x - phiLang β (List.ofFn fun i : Fin N ↦ x.1 i)) - c (e N).1.1 / β ^ N := by
    linarith [htele N]
  have hle : |phiPlus A β x - c (e 0).1.1| ≤ (R + Cmax) / β ^ N := by
    rw [hsub, add_div]
    exact (abs_sub _ _).trans (add_le_add (abs_phiPlus_sub_phiLang_prefix_le A hβ N x) hbnd_c)
  exact hRN.not_ge hle

private def periodicEdgeWalk {V : Type*} {A : LabeledAutomaton V} (p : List A.edges)
    (hp : p ≠ []) (k : ℕ) : A.edges :=
  p[k % p.length]'(Nat.mod_lt k (List.length_pos_iff.mpr hp))

private theorem periodicEdgeWalk_mem_edgeOneSidedShift {V : Type*} {A : LabeledAutomaton V}
    {v : V} {p : List A.edges} (hp : p ≠ []) (hch : IsEdgeChain A p)
    (hhead : (p.head hp).1.1 = v) (hlast : (p.getLast hp).1.2 = v) :
    periodicEdgeWalk p hp ∈ edgeOneSidedShift A := by
  rw [mem_edgeOneSidedShift_iff]; intro k
  let L : ℕ := p.length; have hL : 0 < L := List.length_pos_iff.mpr hp
  by_cases hlt : k % L + 1 < L
  · have hmod : (k + 1) % p.length = k % p.length + 1 := by
      have := Nat.div_add_mod k L
      rw [show k + 1 = (k % L + 1) + L * (k / L) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt]
    simpa [periodicEdgeWalk, hmod] using (isEdgeChain_iff_getElem A).mp hch (k % p.length) hlt
  · have heq : k % L + 1 = L := by have := Nat.mod_lt k hL; omega
    have hmod0 : (k + 1) % L = 0 := by
      have := Nat.div_add_mod k L
      rw [show k + 1 = L * (k / L + 1) by calc k + 1 = L * (k / L) + (k % L + 1) := by omega
        _ = L * (k / L) + L * 1 := by rw [heq, mul_one]
        _ = L * (k / L + 1) := (Nat.mul_add L _ 1).symm, Nat.mul_mod_right]
    have hklast : k % p.length = p.length - 1 := by dsimp [L] at heq; omega
    have h1 : (periodicEdgeWalk p hp k).1.2 = v := by
      dsimp only [periodicEdgeWalk]
      rw [show p[k % p.length] = p.getLast hp by rw [List.getLast_eq_getElem]; congr 1, hlast]
    have h2 : (periodicEdgeWalk p hp (k + 1)).1.1 = v := by
      dsimp only [periodicEdgeWalk]
      rw [show p[(k + 1) % p.length] = p.head hp by rw [List.head_eq_getElem]; congr 1, hhead]
    exact h1.trans h2.symm

private theorem phiPlus_periodicEdgeWalk {V : Type*} {A : LabeledAutomaton V}
    {v : V} {p : List A.edges} (hcyc : IsCycleAt A v p) {β : ℝ} (hβ : 1 < β) :
    ∃ z : oneSidedShift A,
      (∃ e ∈ edgeOneSidedShift A, (e 0).1.1 = v ∧ ∀ k, z.1 k = (A.label (e k) : ℤ)) ∧
      phiPlus A β z = cycleValue A β p := by
  obtain ⟨hp, hch, hhead, hlast⟩ := hcyc
  let e := periodicEdgeWalk p hp
  have he : e ∈ edgeOneSidedShift A := periodicEdgeWalk_mem_edgeOneSidedShift hp hch hhead hlast
  have he0 : (e 0).1.1 = v := by
    dsimp [e, periodicEdgeWalk]; rw [← hhead, List.head_eq_getElem]; congr 2
  let z : oneSidedShift A := ⟨edgeLabelNat A e, by
    rw [oneSidedShift_eq_image_edgeOneSidedShift]; exact ⟨e, he, rfl⟩⟩
  refine ⟨z, ⟨e, he, he0, fun _ ↦ edgeLabelNat_apply A e _⟩, ?_⟩
  let L : ℕ := p.length; have hL_pos : 1 ≤ L := List.length_pos_iff.mpr hp
  have hshift_eq : (shiftPlus A)^[L] z = z := by
    ext k; rw [coe_shiftPlus_iterate_apply]
    simp only [z, e, edgeLabelNat_apply, periodicEdgeWalk, L, Nat.add_mod_right]
  have hpref : (List.ofFn fun i : Fin L ↦ z.1 i) = walkWord A p := by
    apply List.ext_getElem (by simp [L])
    intro i hi₁ _; rw [List.getElem_ofFn, getElem_walkWord]
    have hiL : i < p.length := by simpa [L] using hi₁
    simp only [z, e, edgeLabelNat_apply, periodicEdgeWalk, Nat.mod_eq_of_lt hiL]
  have hiter := phiPlus_eq_phiLang_add_shiftPlus_iterate A hβ L z
  rw [hshift_eq, hpref] at hiter
  have h1_ne : 1 - (β ^ L)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hβ (by omega))).ne'
  have hlin : (1 - (β ^ L)⁻¹) * phiPlus A β z = phiLang β (walkWord A p) := by
    rw [div_eq_mul_inv] at hiter; linarith
  rw [cycleValue_def]; change phiPlus A β z = (1 - (β ^ L)⁻¹)⁻¹ * phiLang β (walkWord A p)
  rw [← hlin, inv_mul_cancel_left₀ h1_ne]

private def spliceEdgeWalk {V : Type*} {A : LabeledAutomaton V}
    (e_x : ℕ → A.edges) (n : ℕ) (b : List A.edges) (e_tail : ℕ → A.edges) (k : ℕ) :
    A.edges :=
  if _ : k < n then e_x k else if _ : k - n < b.length then b[k - n] else e_tail (k - n - b.length)

private theorem spliceEdgeWalk_mem_edgeOneSidedShift {V : Type*} {A : LabeledAutomaton V}
    {e_x e_tail : ℕ → A.edges} (he_x : e_x ∈ edgeOneSidedShift A)
    (he_tail : e_tail ∈ edgeOneSidedShift A) (n : ℕ)
    {b : List A.edges} (hb : b ≠ []) (hb_ch : IsEdgeChain A b)
    (hb_head : (b.head hb).1.1 = (e_x n).1.1) (hb_last : (b.getLast hb).1.2 = (e_tail 0).1.1) :
    spliceEdgeWalk e_x n b e_tail ∈ edgeOneSidedShift A := by
  have hb_pos : 0 < b.length := List.length_pos_iff.mpr hb
  rw [mem_edgeOneSidedShift_iff] at he_x he_tail ⊢; intro k
  by_cases hk1 : k + 1 < n
  · simp only [spliceEdgeWalk, show k < n by omega, hk1, ↓reduceDIte]; exact he_x k
  · by_cases hk : k < n
    · have hkn : k + 1 = n := by omega
      simp only [spliceEdgeWalk, hk, hkn, Nat.lt_irrefl n, Nat.sub_self, hb_pos, ↓reduceDIte]
      have hx_adj := he_x k; rw [hkn] at hx_adj
      rw [hx_adj, ← hb_head, List.head_eq_getElem]
    · by_cases hkb1 : k + 1 - n < b.length
      · have hkb : k - n < b.length := by omega
        simp only [spliceEdgeWalk, hk, hk1, hkb, hkb1, ↓reduceDIte]
        simpa [show k + 1 - n = (k - n) + 1 by omega] using
          (isEdgeChain_iff_getElem A).mp hb_ch (k - n) (by omega)
      · by_cases hkb : k - n < b.length
        · have hlast_idx : k - n = b.length - 1 := by omega
          simp only [spliceEdgeWalk, hk, hk1, hkb, hkb1, show k + 1 - n - b.length = 0 by omega,
            ↓reduceDIte]
          rw [show b[k - n] = b.getLast hb by rw [List.getLast_eq_getElem]; congr 1, hb_last]
        · simp only [spliceEdgeWalk, hk, hk1, hkb, hkb1,
            show k + 1 - n - b.length = (k - n - b.length) + 1 by omega, ↓reduceDIte]
          exact he_tail (k - n - b.length)

private theorem exists_distinct_spliced_points_in_cylinder
    {V : Type*} [Finite V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    {β : ℝ} (hβ : 1 < β) {v : V} {p₁ p₂ : List A.edges}
    (hc₁ : IsCycleAt A v p₁) (hc₂ : IsCycleAt A v p₂)
    (hne : cycleValue A β p₁ ≠ cycleValue A β p₂) (x : oneSidedShift A) (n : ℕ) :
    ∃ ξ η : oneSidedShift A,
      ξ ∈ oneSidedCylinder A (List.ofFn fun i : Fin n ↦ x.1 i) ∧
      η ∈ oneSidedCylinder A (List.ofFn fun i : Fin n ↦ x.1 i) ∧
      phiPlus A β ξ ≠ phiPlus A β η := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨e_x, he_x, hlbl_x⟩ := (mem_oneSidedShift_iff A).mp x.2
  have he_x' : e_x ∈ edgeOneSidedShift A := (mem_edgeOneSidedShift_iff A).mpr he_x
  obtain ⟨z₁, ⟨e₁, he₁, he₁_0, hlbl₁⟩, hval₁⟩ := phiPlus_periodicEdgeWalk hc₁ hβ
  obtain ⟨z₂, ⟨e₂, he₂, he₂_0, hlbl₂⟩, hval₂⟩ := phiPlus_periodicEdgeWalk hc₂ hβ
  obtain ⟨b, hb_ne, hb_ch, hb_head, hb_last⟩ :=
    exists_walk_between_of_isIrreducible A hirr (e_x n).1.1 v
  let s₁ := spliceEdgeWalk e_x n b e₁; let s₂ := spliceEdgeWalk e_x n b e₂
  let ξ : oneSidedShift A := ⟨edgeLabelNat A s₁, by
    rw [oneSidedShift_eq_image_edgeOneSidedShift]
    exact ⟨s₁, spliceEdgeWalk_mem_edgeOneSidedShift he_x' he₁ n hb_ne hb_ch hb_head
      (hb_last.trans he₁_0.symm), rfl⟩⟩
  let η : oneSidedShift A := ⟨edgeLabelNat A s₂, by
    rw [oneSidedShift_eq_image_edgeOneSidedShift]
    exact ⟨s₂, spliceEdgeWalk_mem_edgeOneSidedShift he_x' he₂ n hb_ne hb_ch hb_head
      (hb_last.trans he₂_0.symm), rfl⟩⟩
  have hξ_cyl : ξ ∈ oneSidedCylinder A (List.ofFn fun i : Fin n ↦ x.1 i) := by
    rw [mem_oneSidedCylinder_iff]; intro i hi; rw [List.length_ofFn] at hi
    simp [ξ, s₁, spliceEdgeWalk, hi, hlbl_x i]
  have hη_cyl : η ∈ oneSidedCylinder A (List.ofFn fun i : Fin n ↦ x.1 i) := by
    rw [mem_oneSidedCylinder_iff]; intro i hi; rw [List.length_ofFn] at hi
    simp [η, s₂, spliceEdgeWalk, hi, hlbl_x i]
  refine ⟨ξ, η, hξ_cyl, hη_cyl, ?_⟩
  let L : ℕ := n + b.length
  have hpref_eq : (List.ofFn fun i : Fin L ↦ ξ.1 i) = List.ofFn fun i : Fin L ↦ η.1 i := by
    congr 1; ext i; have hi : i.1 < n + b.length := i.2
    by_cases hin : i.1 < n
    · simp [ξ, η, s₁, s₂, spliceEdgeWalk, hin]
    · simp [ξ, η, s₁, s₂, spliceEdgeWalk, hin, show i.1 - n < b.length by omega]
  have hsh₁ : (shiftPlus A)^[L] ξ = z₁ := by
    ext k; rw [coe_shiftPlus_iterate_apply]
    simp [ξ, s₁, spliceEdgeWalk, show ¬ k + L < n by dsimp [L]; omega,
      show ¬ k + L - n < b.length by dsimp [L]; omega,
      show k + L - n - b.length = k by dsimp [L]; omega, hlbl₁ k]
  have hsh₂ : (shiftPlus A)^[L] η = z₂ := by
    ext k; rw [coe_shiftPlus_iterate_apply]
    simp [η, s₂, spliceEdgeWalk, show ¬ k + L < n by dsimp [L]; omega,
      show ¬ k + L - n < b.length by dsimp [L]; omega,
      show k + L - n - b.length = k by dsimp [L]; omega, hlbl₂ k]
  have hit₁ := phiPlus_eq_phiLang_add_shiftPlus_iterate A hβ L ξ
  have hit₂ := phiPlus_eq_phiLang_add_shiftPlus_iterate A hβ L η
  rw [hsh₁, hval₁] at hit₁; rw [hsh₂, hval₂, ← hpref_eq] at hit₂
  intro heq; rw [hit₁, hit₂, _root_.add_right_inj, div_left_inj₀ (pow_pos hβ0 L).ne'] at heq
  exact hne heq

private theorem perfect_and_not_countable_of_exists_cycleValue_ne
    {V : Type*} [Finite V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    {β : ℝ} (hβ : 1 < β) {v : V} {p₁ p₂ : List A.edges}
    (hc₁ : IsCycleAt A v p₁) (hc₂ : IsCycleAt A v p₂)
    (hne : cycleValue A β p₁ ≠ cycleValue A β p₂) :
    Perfect (Set.range (phiPlus A β)) ∧ ¬ (Set.range (phiPlus A β)).Countable := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let R : ℝ := (∑ a ∈ A.alphabet, |(a : ℝ)|) / (β - 1)
  have hR_nn : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.mpr hβ).le
  have hpow0 : Tendsto (fun n : ℕ ↦ (2 * R) / β ^ n) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
      (inv_lt_one_of_one_lt₀ hβ)).const_mul (2 * R)
  have hperf : Perfect (Set.range (phiPlus A β)) := by
    refine ⟨(isCompact_range_phiPlus A hβ).isClosed, preperfect_iff_nhds.mpr ?_⟩
    rintro _ ⟨x, rfl⟩ U hU
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hpow0 ε hε_pos
    have hRn := hn n le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (by positivity) (pow_nonneg hβ0.le n))] at hRn
    obtain ⟨ξ, η, hξ_cyl, hη_cyl, hξη_ne⟩ :=
      exists_distinct_spliced_points_in_cylinder A hirr hβ hc₁ hc₂ hne x n
    have hdist_cyl : ∀ z ∈ oneSidedCylinder A (List.ofFn fun i : Fin n ↦ x.1 i),
        phiPlus A β z ∈ U := by
      intro z hz
      have hpref : (List.ofFn fun i : Fin n ↦ z.1 i) = List.ofFn fun i : Fin n ↦ x.1 i := by
        congr 1; ext i; simpa using (mem_oneSidedCylinder_iff A).mp hz i.1 (by simp)
      have hb₁ := abs_phiPlus_sub_phiLang_prefix_le A hβ n z; rw [hpref] at hb₁
      have hb₂ := abs_phiPlus_sub_phiLang_prefix_le A hβ n x
      refine hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        refine lt_of_le_of_lt ?_ hRn
        calc
        |phiPlus A β z - phiPlus A β x|
            = |(phiPlus A β z - phiLang β (List.ofFn fun i : Fin n ↦ x.1 i)) -
                (phiPlus A β x - phiLang β (List.ofFn fun i : Fin n ↦ x.1 i))| := by ring_nf
        _ ≤ R / β ^ n + R / β ^ n := (abs_sub _ _).trans (add_le_add hb₁ hb₂)
        _ = (2 * R) / β ^ n := by ring)
    by_cases hξ_eq : phiPlus A β ξ = phiPlus A β x
    · exact ⟨phiPlus A β η, ⟨hdist_cyl η hη_cyl, mem_range_self η⟩,
        fun hη_eq ↦ hξη_ne (hξ_eq.trans hη_eq.symm)⟩
    · exact ⟨phiPlus A β ξ, ⟨hdist_cyl ξ hξ_cyl, mem_range_self ξ⟩, hξ_eq⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_oneSidedShift_of_isIrreducible A hirr
  exact ⟨hperf, not_countable_of_perfect_nonempty hperf ⟨phiPlus A β ⟨x₀, hx₀⟩, mem_range_self _⟩⟩

private theorem exists_cycleValue_ne_of_not_forall
    {V : Type*} (A : LabeledAutomaton V) (β : ℝ)
    (hnot : ¬ ∀ v : V, ∃ c : ℝ, ∀ p : List A.edges, IsCycleAt A v p → cycleValue A β p = c) :
    ∃ (v : V) (p₁ p₂ : List A.edges),
      IsCycleAt A v p₁ ∧ IsCycleAt A v p₂ ∧ cycleValue A β p₁ ≠ cycleValue A β p₂ := by
  push Not at hnot; obtain ⟨v, hv⟩ := hnot
  obtain ⟨p₁, hc₁, _⟩ := hv 0; obtain ⟨p₂, hc₂, hne⟩ := hv (cycleValue A β p₁)
  exact ⟨v, p₁, p₂, hc₁, hc₂, hne.symm⟩

/-- For a primitive automaton `A` on a nonempty finite state set and any base `β > 1`, the image
`Set.range (phiPlus A β)` is finite if and only if for every vertex `v` all cycles based at `v`
share a common normalized valuation `cycleValue A β p`. -/
theorem range_phiPlus_finite_iff_forall_cycleValue_eq
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : 1 < β) :
    (Set.range (phiPlus A β)).Finite ↔
      ∀ v : V, ∃ c : ℝ, ∀ p : List A.edges, IsCycleAt A v p → cycleValue A β p = c := by
  have hirr := hprim.isIrreducible
  refine ⟨fun hfin ↦ by_contra fun hnot ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨v, p₁, p₂, hc₁, hc₂, hne⟩ := exists_cycleValue_ne_of_not_forall A β hnot
    exact (perfect_and_not_countable_of_exists_cycleValue_ne A hirr hβ hc₁ hc₂ hne).2
      hfin.countable
  · exact (finite_range fun v ↦ (hall v).choose).subset
      (range_phiPlus_subset_range_of_forall_cycleValue_eq A hirr hβ fun v ↦ (hall v).choose_spec)

/-- Topological and measure-theoretic dichotomy for `Set.range (phiPlus A β)` and
`erdosMeasure A β`: for a primitive automaton `A` on a nonempty state set and a Pisot number `β`,
either `Set.range (phiPlus A β)` is finite and `erdosMeasure A β` is purely atomic, or
`Set.range (phiPlus A β)` is perfect and uncountable and `erdosMeasure A β` assigns measure zero
to every singleton. -/
theorem range_phiPlus_finite_or_perfect_and_erdosMeasure
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : TauCeti.IsPisot β) :
    ((Set.range (phiPlus A β)).Finite ∧ IsPureAtomicMeasure (erdosMeasure A β)) ∨
      (Perfect (Set.range (phiPlus A β)) ∧ ¬ (Set.range (phiPlus A β)).Countable ∧
        NullSingletonClass (erdosMeasure A β)) := by
  have hirr := hprim.isIrreducible; have hβ1 : 1 < β := hβ.one_lt
  have _ : IsProbabilityMeasure (erdosMeasure A β) := isProbabilityMeasure_erdosMeasure A hirr hβ1
  by_cases hall : ∀ v : V, ∃ c : ℝ, ∀ p : List A.edges, IsCycleAt A v p → cycleValue A β p = c
  · have hfin := (range_phiPlus_finite_iff_forall_cycleValue_eq A hprim hβ1).mpr hall
    exact Or.inl ⟨hfin, isPureAtomicMeasure_iff.mpr ⟨Set.range (phiPlus A β), hfin.countable,
      (prob_compl_eq_zero_iff (isCompact_range_phiPlus A hβ1).isClosed.measurableSet).mpr
        (erdosMeasure_range_phiPlus_eq_one A hirr hβ1)⟩⟩
  · obtain ⟨v, p₁, p₂, hc₁, hc₂, hne⟩ := exists_cycleValue_ne_of_not_forall A β hall
    obtain ⟨hperf, hunc⟩ := perfect_and_not_countable_of_exists_cycleValue_ne A hirr hβ1 hc₁ hc₂ hne
    refine Or.inr ⟨hperf, hunc, ⟨fun y ↦ by_contra fun hy_ne ↦ ?_⟩⟩
    obtain ⟨x, hx⟩ := nonempty_preimage_phiPlus_of_erdosMeasure_ne_zero A hβ1 hy_ne
    obtain ⟨n, hn_sub⟩ := exists_oneSidedCylinder_subset_of_isOpen A
      (isOpen_preimage_phiPlus_singleton_of_erdosMeasure_ne_zero A hprim hβ hy_ne) hx
    obtain ⟨ξ, η, hξ, hη, hξη_ne⟩ :=
      exists_distinct_spliced_points_in_cylinder A hirr hβ1 hc₁ hc₂ hne x n
    exact hξη_ne ((mem_singleton_iff.mp (hn_sub hξ)).trans (mem_singleton_iff.mp (hn_sub hη)).symm)

/-- Full purity and atom-cardinality theorem for generalized Erdős measures: for a primitive
automaton `A` with nonempty initial state set and a Pisot number `β`, both `erdosMeasure A β` and
`initialErdosMeasure A β` are pure, `erdosMeasure A β` can be purely atomic only when
`Set.range (phiPlus A β)` is finite, and the numbers of atoms of `erdosMeasure A β` and
`initialErdosMeasure A β` are each bounded by `Fintype.card V`. -/
theorem purity_and_atom_bound_erdosMeasure
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    IsPureRealMeasure (erdosMeasure A β) ∧
      IsPureRealMeasure (initialErdosMeasure A β) ∧
      (IsPureAtomicMeasure (erdosMeasure A β) → (Set.range (phiPlus A β)).Finite) ∧
      {x : ℝ | erdosMeasure A β {x} ≠ 0}.ncard ≤ Fintype.card V ∧
      {x : ℝ | initialErdosMeasure A β {x} ≠ 0}.ncard ≤ Fintype.card V := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hirr := hprim.isIrreducible; have hβ1 : 1 < β := hβ.one_lt
  have _ : IsProbabilityMeasure (erdosMeasure A β) := isProbabilityMeasure_erdosMeasure A hirr hβ1
  have hdich := range_phiPlus_finite_or_perfect_and_erdosMeasure A hprim hβ
  have hat_imp : IsPureAtomicMeasure (erdosMeasure A β) → (Set.range (phiPlus A β)).Finite := by
    intro hat; rcases hdich with ⟨hfin, _⟩ | ⟨_, _, hno⟩
    · exact hfin
    · exfalso; have _ := hno
      obtain ⟨S, hS_cnt, hS_compl⟩ := isPureAtomicMeasure_iff.mp hat
      have huniv : erdosMeasure A β Set.univ = 0 := by
        rw [← union_compl_self S]; exact measure_union_null (hS_cnt.measure_zero _) hS_compl
      simp at huniv
  have hncard_ν : {x : ℝ | erdosMeasure A β {x} ≠ 0}.ncard ≤ Fintype.card V := by
    rcases hdich with ⟨hfin, _⟩ | ⟨_, _, hno⟩
    · have hall := (range_phiPlus_finite_iff_forall_cycleValue_eq A hprim hβ1).mp hfin
      let c : V → ℝ := fun v ↦ (hall v).choose
      have hsub_range : {x : ℝ | erdosMeasure A β {x} ≠ 0} ⊆ Set.range (phiPlus A β) :=
        fun x hx ↦
          ⟨(nonempty_preimage_phiPlus_of_erdosMeasure_ne_zero A hβ1 hx).some,
            mem_singleton_iff.mp
              (nonempty_preimage_phiPlus_of_erdosMeasure_ne_zero A hβ1 hx).some_mem⟩
      have hsub : {x : ℝ | erdosMeasure A β {x} ≠ 0} ⊆ Set.range c :=
        hsub_range.trans
          (range_phiPlus_subset_range_of_forall_cycleValue_eq A hirr hβ1
            fun v ↦ (hall v).choose_spec)
      calc {x : ℝ | erdosMeasure A β {x} ≠ 0}.ncard
          ≤ (Set.range c).ncard := Set.ncard_le_ncard hsub (finite_range c)
        _ = (c '' Set.univ).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set V).ncard := Set.ncard_image_le Set.finite_univ
        _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    · have _ := hno
      have hemp : {x : ℝ | erdosMeasure A β {x} ≠ 0} = ∅ := by ext x; simp
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  have hsubI : {x : ℝ | initialErdosMeasure A β {x} ≠ 0} ⊆ {x : ℝ | erdosMeasure A β {x} ≠ 0} :=
    fun _ hx h0 ↦ hx (absolutelyContinuous_initialErdosMeasure_erdosMeasure A hirr hI hβ1 h0)
  exact ⟨isPureRealMeasure_erdosMeasure A hprim hβ1,
    isPureRealMeasure_initialErdosMeasure A hprim hI hβ1, hat_imp, hncard_ν,
    (Set.ncard_le_ncard hsubI (finite_atoms_erdosMeasure A hprim hβ)).trans hncard_ν⟩

end CycleValuesAndDichotomy

/-! ### 5. Hausdorff-dimension upper bound and necessary inequality `β ≤ λ` -/

section HausdorffDimensionBound

/-- For any irreducible automaton `A` on a nonempty finite state set, the Perron–Frobenius
eigenvalue satisfies `1 ≤ perronEigenvalue A`. -/
theorem one_le_perronEigenvalue {V : Type*} [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) :
    1 ≤ perronEigenvalue A := by
  classical
  let vR : V → ℝ := rightPerronVec A
  obtain ⟨u₀, _, hu₀_min⟩ := Finset.exists_min_image Finset.univ vR Finset.univ_nonempty
  obtain ⟨w₀, hw₀⟩ := (exists_in_out_edge_of_isIrreducible A hirr u₀).2
  have hM_one : transitionMatrixReal A u₀ w₀ = 1 := by
    rw [transitionMatrixReal_apply, transitionMatrix_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hw₀ h, Nat.cast_one]
  have heig := congrFun (mulVec_rightPerronVec A hirr) u₀
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
  have hle_sum : vR u₀ ≤ ∑ v : V, transitionMatrixReal A u₀ v * vR v := calc
    vR u₀ ≤ vR w₀ := hu₀_min w₀ (Finset.mem_univ w₀)
    _ = transitionMatrixReal A u₀ w₀ * vR w₀ := by rw [hM_one, one_mul]
    _ ≤ ∑ v : V, transitionMatrixReal A u₀ v * vR v := Finset.single_le_sum
        (fun v _ ↦ mul_nonneg (transitionMatrixReal_nonneg A u₀ v)
          (rightPerronVec_pos A hirr v).le)
        (Finset.mem_univ w₀)
  rw [heig] at hle_sum
  have hvpos : 0 < vR u₀ := rightPerronVec_pos A hirr u₀
  nlinarith

private theorem pow_transitionMatrixReal_mulVec_rightPerronVec
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) (n : ℕ) :
    (transitionMatrixReal A ^ n) *ᵥ rightPerronVec A =
      (perronEigenvalue A ^ n) • rightPerronVec A := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      mulVec_rightPerronVec A hirr, smul_smul, pow_succ', mul_comm]

/-- For a primitive automaton `A` on a nonempty finite state set and any base `β > 1`, the
Hausdorff dimension of `Set.range (phiPlus A β)` is at most
`log (perronEigenvalue A) / log β`. -/
theorem dimH_range_phiPlus_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : 1 < β) :
    dimH (Set.range (phiPlus A β)) ≤
      ENNReal.ofReal (Real.log (perronEigenvalue A) / Real.log β) := by
  have hirr := hprim.isIrreducible; have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  let lam : ℝ := perronEigenvalue A; have hlam1 : 1 ≤ lam := one_le_perronEigenvalue A hirr
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam1
  have hquot_nn : 0 ≤ Real.log lam / Real.log β := div_nonneg (Real.log_nonneg hlam1) hlogβ.le
  refine dimH_le fun d hd_inf ↦ ?_
  by_contra hd_gt
  push Not at hd_gt
  have hd_gt_real : Real.log lam / Real.log β < (d : ℝ) := by
    by_contra hle
    push Not at hle
    exact hd_gt.not_ge (by simpa using ENNReal.ofReal_le_ofReal hle)
  have hd_pos : 0 < (d : ℝ) := hquot_nn.trans_lt hd_gt_real
  have hlog_lt : Real.log lam < (d : ℝ) * Real.log β := (div_lt_iff₀ hlogβ).mp hd_gt_real
  let q : ℝ := lam * (β⁻¹) ^ (d : ℝ); have hβinv_pos : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hq_pos : 0 < q := mul_pos hlam0 (Real.rpow_pos_of_pos hβinv_pos _)
  have hq_lt_one : q < 1 := by
    have hlog_q : Real.log q < 0 := by
      dsimp [q]; rw [Real.log_mul hlam0.ne' (Real.rpow_pos_of_pos hβinv_pos _).ne',
        Real.log_rpow hβinv_pos, Real.log_inv]; linarith
    calc q = Real.exp (Real.log q) := (Real.exp_log hq_pos).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog_q
      _ = 1 := Real.exp_zero
  let R : ℝ := (∑ a ∈ A.alphabet, |(a : ℝ)|) / (β - 1)
  have hR_nn : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.mpr hβ).le
  let D₀ : ℝ := max (2 * R) 1; have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le (le_max_right _ _)
  let vR : V → ℝ := rightPerronVec A; let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty vR
  have hcmin_pos : 0 < cmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ rightPerronVec_pos A hirr v
  let C₁ : ℝ := (∑ u : V, vR u) / cmin
  classical
  let AdmVec : ∀ n : ℕ, Type := fun n ↦
    { p : List.Vector A.alphabet n //
      ∃ u₁ u₂ : V, 0 < wordMatrix A (p.toList.map Subtype.val) u₁ u₂ }
  let cover : ∀ n : ℕ, AdmVec n → Set ℝ := fun n p ↦
    phiPlus A β '' oneSidedCylinder A (p.1.toList.map Subtype.val)
  let rad : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (D₀ * (β⁻¹) ^ n)
  have hrad_zero : Tendsto rad atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβinv_pos.le
        (inv_lt_one_of_one_lt₀ hβ)).const_mul D₀)
  have hdiam_all : ∀ (n : ℕ) (p : AdmVec n), Metric.ediam (cover n p) ≤ rad n := fun n p ↦ by
    refine Metric.ediam_le_iff.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩; rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    let w : List ℤ := p.1.toList.map Subtype.val
    have hpref : ∀ x ∈ oneSidedCylinder A w, (List.ofFn fun i : Fin n ↦ x.1 i) = w := fun x hx ↦
      List.ext_getElem (by simp [w]) fun i _ hi₂ ↦ by
        rw [List.getElem_ofFn]; exact (mem_oneSidedCylinder_iff A).mp hx i hi₂
    have hb₁ := abs_phiPlus_sub_phiLang_prefix_le A hβ n x₁; rw [hpref x₁ hx₁] at hb₁
    have hb₂ := abs_phiPlus_sub_phiLang_prefix_le A hβ n x₂; rw [hpref x₂ hx₂] at hb₂
    rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
    calc |phiPlus A β x₁ - phiPlus A β x₂|
        = |(phiPlus A β x₁ - phiLang β w) - (phiPlus A β x₂ - phiLang β w)| := by ring_nf
      _ ≤ R / β ^ n + R / β ^ n := (abs_sub _ _).trans (add_le_add hb₁ hb₂)
      _ = (2 * R) * (β⁻¹) ^ n := by rw [div_eq_mul_inv, inv_pow]; ring
      _ ≤ D₀ * (β⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hβinv_pos.le n)
  have hcov_sub : ∀ᶠ n : ℕ in atTop, Set.range (phiPlus A β) ⊆ ⋃ p : AdmVec n, cover n p := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rintro _ ⟨x, rfl⟩
    let p_vec : List.Vector A.alphabet n :=
      List.Vector.ofFn fun i : Fin n ↦ ⟨x.1 i, mem_alphabet_of_mem_oneSidedShift A x.2 i⟩
    let w : List ℤ := p_vec.toList.map Subtype.val
    have hw_eq : w = List.ofFn fun i : Fin n ↦ x.1 i :=
      List.ext_getElem (by simp [w, p_vec]) fun i hi₁ _ ↦ by
        simp [w, p_vec, List.Vector.toList_ofFn]
    have hw_ne : w ≠ [] := hw_eq ▸ List.length_pos_iff.mp (by rw [List.length_ofFn]; exact hn)
    have hcyl : x ∈ oneSidedCylinder A w := by
      rw [hw_eq, mem_oneSidedCylinder_iff]; intro i _; simp
    obtain ⟨e_x, he_x, hlbl_x⟩ := (mem_oneSidedShift_iff A).mp x.2
    let p_edge := List.ofFn fun i : Fin n ↦ e_x i
    have hp_ne : p_edge ≠ [] := List.length_pos_iff.mp (by rw [List.length_ofFn]; exact hn)
    have hp_word : walkWord A p_edge = w := by
      rw [hw_eq]; exact List.ext_getElem (by simp [p_edge]) fun i _ _ ↦ by simp [p_edge, hlbl_x i]
    exact mem_iUnion.mpr ⟨⟨p_vec, ⟨(p_edge.head hp_ne).1.1, (p_edge.getLast hp_ne).1.2,
      (wordMatrix_apply_pos_iff_exists_walk A hw_ne _ _).mpr ⟨p_edge, hp_ne,
        (forall_isEdgeChain_ofFn_iff A).mpr he_x n hn, rfl, rfl, hp_word⟩⟩⟩, ⟨x, hcyl, rfl⟩⟩
  have hcard_bound : ∀ n : ℕ, (Fintype.card (AdmVec n) : ℝ) ≤ C₁ * lam ^ n := fun n ↦ by
    let S : Finset (List.Vector A.alphabet n) := Finset.univ.filter fun p ↦
      ∃ u₁ u₂ : V, 0 < wordMatrix A (p.toList.map Subtype.val) u₁ u₂
    rw [show Fintype.card (AdmVec n) = S.card from Fintype.card_subtype _]
    have hpt : ∀ p ∈ S, cmin ≤ ∑ u : V, ∑ v : V,
        wordMatrixReal A (p.toList.map Subtype.val) u v * vR v := fun p hp ↦ by
      obtain ⟨u₁, u₂, hpos⟩ := (Finset.mem_filter.mp hp).2
      have h1 : (1 : ℝ) ≤ wordMatrixReal A (p.toList.map Subtype.val) u₁ u₂ := by
        rw [wordMatrixReal_apply]; exact_mod_cast Nat.succ_le_of_lt hpos
      calc cmin ≤ vR u₂ := Finset.inf'_le vR (Finset.mem_univ u₂)
        _ = 1 * vR u₂ := (one_mul _).symm
        _ ≤ wordMatrixReal A (p.toList.map Subtype.val) u₁ u₂ * vR u₂ :=
          mul_le_mul_of_nonneg_right h1 (rightPerronVec_pos A hirr u₂).le
        _ ≤ ∑ v : V, wordMatrixReal A (p.toList.map Subtype.val) u₁ v * vR v :=
          Finset.single_le_sum (fun v _ ↦ mul_nonneg (wordMatrixReal_nonneg A _ u₁ v)
            (rightPerronVec_pos A hirr v).le) (Finset.mem_univ u₂)
        _ ≤ ∑ u : V, ∑ v : V, wordMatrixReal A (p.toList.map Subtype.val) u v * vR v :=
          Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
            mul_nonneg (wordMatrixReal_nonneg A _ u v) (rightPerronVec_pos A hirr v).le)
            (Finset.mem_univ u₁)
    have hsum_all : (∑ p : List.Vector A.alphabet n, ∑ u : V, ∑ v : V,
        wordMatrixReal A (p.toList.map Subtype.val) u v * vR v) = lam ^ n * ∑ u : V, vR u := by
      have hswap : (∑ p : List.Vector A.alphabet n, ∑ u : V, ∑ v : V,
          wordMatrixReal A (p.toList.map Subtype.val) u v * vR v) = ∑ u : V, ∑ v : V,
          (∑ p : List.Vector A.alphabet n,
            wordMatrixReal A (p.toList.map Subtype.val) u v) * vR v := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_mul]
      have hmat : ∀ u v : V, (∑ p : List.Vector A.alphabet n,
          wordMatrixReal A (p.toList.map Subtype.val) u v) =
          (transitionMatrixReal A ^ n) u v := fun u v ↦ by
        simp_rw [wordMatrixReal_apply]
        rw [← Nat.cast_sum, ← Matrix.sum_apply, sum_wordMatrix_vector A n,
          transitionMatrixReal_pow_apply]
      rw [hswap]; simp_rw [hmat]
      have heig_n := pow_transitionMatrixReal_mulVec_rightPerronVec A hirr n
      have hrow : ∀ u : V,
          (∑ v : V, (transitionMatrixReal A ^ n) u v * vR v) = lam ^ n * vR u := fun u ↦ by
        simpa [Matrix.mulVec, dotProduct, lam, vR] using congrFun heig_n u
      simp_rw [hrow, ← Finset.mul_sum]
    have hmul_le : (S.card : ℝ) * cmin ≤ (∑ u : V, vR u) * lam ^ n := calc
      (S.card : ℝ) * cmin = ∑ _ ∈ S, cmin := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, ∑ u : V, ∑ v : V, wordMatrixReal A (p.toList.map Subtype.val) u v * vR v :=
        Finset.sum_le_sum hpt
      _ ≤ ∑ p : List.Vector A.alphabet n, ∑ u : V, ∑ v : V,
          wordMatrixReal A (p.toList.map Subtype.val) u v * vR v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
          fun _ _ ↦ mul_nonneg (wordMatrixReal_nonneg A _ _ _) (rightPerronVec_pos A hirr _).le
      _ = (∑ u : V, vR u) * lam ^ n := hsum_all.trans (mul_comm _ _)
    dsimp [C₁]; rwa [div_mul_eq_mul_div, le_div_iff₀ hcmin_pos]
  have hH_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (d : ℝ) (Set.range (phiPlus A β)) rad hrad_zero cover (Filter.Eventually.of_forall hdiam_all)
    hcov_sub
  have hsum_tendsto : Tendsto (fun n : ℕ ↦ ∑ p : AdmVec n, Metric.ediam (cover n p) ^ (d : ℝ))
      atTop (nhds 0) := by
    let ub : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((C₁ * D₀ ^ (d : ℝ)) * q ^ n)
    have hub_zero : Tendsto ub atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).const_mul
          (C₁ * D₀ ^ (d : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_zero
      (fun _ ↦ _root_.zero_le) fun n ↦ ?_
    have hrad_pos : 0 < D₀ * (β⁻¹) ^ n := mul_pos hD₀_pos (pow_pos hβinv_pos n)
    calc (∑ p : AdmVec n, Metric.ediam (cover n p) ^ (d : ℝ))
        ≤ ∑ _ : AdmVec n, (rad n) ^ (d : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ ENNReal.rpow_le_rpow (hdiam_all n p) hd_pos.le
      _ = ENNReal.ofReal (Fintype.card (AdmVec n) : ℝ) *
            ENNReal.ofReal ((D₀ * (β⁻¹) ^ n) ^ (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_natCast]; congr 1
          dsimp only [rad]; rw [← ENNReal.ofReal_rpow_of_pos hrad_pos]
      _ = ENNReal.ofReal ((Fintype.card (AdmVec n) : ℝ) * (D₀ * (β⁻¹) ^ n) ^ (d : ℝ)) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
      _ ≤ ub n := ENNReal.ofReal_le_ofReal (by
          have hrpow : (D₀ * (β⁻¹) ^ n) ^ (d : ℝ) = D₀ ^ (d : ℝ) * ((β⁻¹) ^ (d : ℝ)) ^ n := by
            rw [Real.mul_rpow hD₀_pos.le (pow_nonneg hβinv_pos.le n), ← Real.rpow_natCast,
              ← Real.rpow_mul hβinv_pos.le, mul_comm (n : ℝ) (d : ℝ),
              Real.rpow_mul hβinv_pos.le, Real.rpow_natCast]
          rw [hrpow]
          calc (Fintype.card (AdmVec n) : ℝ) * (D₀ ^ (d : ℝ) * ((β⁻¹) ^ (d : ℝ)) ^ n)
              ≤ (C₁ * lam ^ n) * (D₀ ^ (d : ℝ) * ((β⁻¹) ^ (d : ℝ)) ^ n) :=
                mul_le_mul_of_nonneg_right (hcard_bound n)
                  (mul_nonneg (Real.rpow_nonneg hD₀_pos.le _)
                    (pow_nonneg (Real.rpow_nonneg hβinv_pos.le _) _))
            _ = (C₁ * D₀ ^ (d : ℝ)) * q ^ n := by dsimp [q]; rw [mul_pow]; ring)
  rw [hsum_tendsto.liminf_eq, nonpos_iff_eq_zero] at hH_le
  exact ENNReal.top_ne_zero (hd_inf.symm.trans hH_le)

/-- If `erdosMeasure A β` is absolutely continuous with respect to Lebesgue measure for a
primitive automaton `A` on a nonempty state set and `β > 1`, then `β ≤ perronEigenvalue A`. -/
theorem le_perronEigenvalue_of_absolutelyContinuous_erdosMeasure
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    {β : ℝ} (hβ : 1 < β) (hac : erdosMeasure A β ≪ (volume : Measure ℝ)) :
    β ≤ perronEigenvalue A := by
  by_contra h_lt
  push Not at h_lt
  have hirr := hprim.isIrreducible
  have hlam0 : 0 < perronEigenvalue A := zero_lt_one.trans_le (one_le_perronEigenvalue A hirr)
  have hquot_lt : Real.log (perronEigenvalue A) / Real.log β < 1 :=
    (div_lt_one (Real.log_pos hβ)).mpr (Real.log_lt_log hlam0 h_lt)
  have hdim_lt : dimH (Set.range (phiPlus A β)) < ((1 : ℝ≥0) : ℝ≥0∞) :=
    (dimH_range_phiPlus_le A hprim hβ).trans_lt
      (by simpa using ENNReal.ofReal_lt_one.mpr hquot_lt)
  have hH0 : μH[(1 : ℝ)] (Set.range (phiPlus A β)) = 0 := by
    simpa using hausdorffMeasure_of_dimH_lt (d := (1 : ℝ≥0)) hdim_lt
  have hvol0 : (volume : Measure ℝ) (Set.range (phiPlus A β)) = 0 := by
    rwa [MeasureTheory.hausdorffMeasure_real] at hH0
  have herd0 := hac hvol0
  rw [erdosMeasure_range_phiPlus_eq_one A hirr hβ] at herd0
  exact one_ne_zero herd0

end HausdorffDimensionBound

end Papers.arxiv_1908_09023
