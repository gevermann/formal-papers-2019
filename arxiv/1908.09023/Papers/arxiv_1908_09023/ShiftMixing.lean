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

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Papers.arxiv_1908_09023.JessenWintner
public import Papers.arxiv_1908_09023.ShiftMeasures

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.PiSystem

/-!
# Strong Mixing, Ergodicity, Tail Triviality, and Measure Equivalence on Sofic Shifts

This module establishes cylinder positivity, `IsOpenPosMeasure`, strong mixing, ergodicity,
one-sided tail triviality, and initial-versus-Parry absolute continuity relations for canonical
shift measures on finite-automaton shift spaces in Peter J. Grabner, *Purity results for some
arithmetically defined measures*, `arXiv:1908.09023v3`, under standard Lean axioms.

## Main declarations

*Positivity*: `parryMeasure_oneSidedCylinder_pos`, `twoSidedParryMeasure_twoSidedCylinder_pos`,
`initialMeasure_initialCylinder_pos`, `isOpenPosMeasure_parryMeasure`,
`isOpenPosMeasure_twoSidedParryMeasure`, `isOpenPosMeasure_initialMeasure`.

*Mixing, ergodicity, and tail triviality*:
`tendsto_parryMeasure_real_inter_shift_oneSidedCylinder`, `isStronglyMixing_shiftPlus`,
`ergodic_shiftPlus`, `tendsto_twoSidedParryMeasure_real_inter_shift_twoSidedCylinder`,
`isStronglyMixing_shiftTwoSided`, `ergodic_shiftTwoSided`, `isTailTrivial_shiftPlus`.

*Absolute continuity and counterexamples*:
`absolutelyContinuous_map_inclInitial_initialMeasure`,
`absolutelyContinuous_initialMeasure_comap_parryMeasure`, `parryMeasure_range_inclInitial_pos`,
`IsRightResolving.absolutelyContinuous_comap_parryMeasure_initialMeasure`,
`absolutelyContinuous_comap_parryMeasure_initialMeasure_of_initial_eq_univ`,
`exists_primitive_not_absolutelyContinuous_comap_parryMeasure_initialMeasure`,
`exists_isPrimitiveLanguage_not_isIrreducible_transitionMatrixReal`.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 3 (`Sofic.tex`, lines 290–291 and 340–376).

## Formalization Notes

* In `Sofic.tex` (lines 355–356), $\mu_I^+ \ll \mu^+|_{\mathcal{K}_I^+}$ holds for every irreducible
  automaton with $I \neq \emptyset$, while $\mu^+|_{\mathcal{K}_I^+} \ll \mu_I^+$ holds under
  right-resolvingness or $I = V$ and fails on a `4`-state non-right-resolving primitive automaton.
  In `Sofic.tex` (lines 290–291), relating language primitivity to matrix irreducibility requires
  trimming unreachable or non-coaccessible states.
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_1908_09023

/-! ### 1. Strict positivity on nonempty cylinders and `IsOpenPosMeasure` -/

section CylinderPositivity

variable {V : Type*} [Fintype V]

private theorem exists_wordMatrix_pos_of_oneSidedCylinder_nonempty [DecidableEq V]
    (A : LabeledAutomaton V) {w : List ℤ} (hw : w ≠ []) (hne : (oneSidedCylinder A w).Nonempty) :
    ∃ u₀ v₀ : V, 0 < wordMatrix A w u₀ v₀ := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨e, hch, hlbl⟩ := (mem_oneSidedShift_iff A).mp x.2
  let p : List A.edges := List.ofFn fun i : Fin w.length ↦ e i
  have hp_len : p.length = w.length := List.length_ofFn
  have hp : p ≠ [] := List.length_pos_iff.mp (hp_len ▸ List.length_pos_iff.mpr hw)
  have hp_ch : IsEdgeChain A p :=
    (forall_isEdgeChain_ofFn_iff A).mpr hch w.length (List.length_pos_iff.mpr hw)
  have hword : walkWord A p = w := List.ext_getElem (by rw [length_walkWord, hp_len])
    fun i _ hi₂ ↦ by
      rw [getElem_walkWord, List.getElem_ofFn, ← hlbl i]
      exact (mem_oneSidedCylinder_iff A).mp hx i hi₂
  exact ⟨(p.head hp).1.1, (p.getLast hp).1.2,
    (wordMatrix_apply_pos_iff_exists_walk A hw _ _).mpr ⟨p, hp, hp_ch, rfl, rfl, hword⟩⟩

private theorem exists_initial_wordMatrix_pos_of_initialCylinder_nonempty [DecidableEq V]
    (A : LabeledAutomaton V) {w : List ℤ} (hw : w ≠ []) (hne : (initialCylinder A w).Nonempty) :
    ∃ i₀ ∈ A.initial, ∃ v₀ : V, 0 < wordMatrix A w i₀ v₀ := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨e, hi₀, hch, hlbl⟩ := (mem_initialShift_iff A).mp x.2
  let p : List A.edges := List.ofFn fun i : Fin w.length ↦ e i
  have hp_len : p.length = w.length := List.length_ofFn
  have hp : p ≠ [] := List.length_pos_iff.mp (hp_len ▸ List.length_pos_iff.mpr hw)
  have hp_ch : IsEdgeChain A p :=
    (forall_isEdgeChain_ofFn_iff A).mpr hch w.length (List.length_pos_iff.mpr hw)
  have hp_head : (p.head hp).1.1 = (e 0).1.1 := by rw [List.head_eq_getElem]; simp [p]
  have hword : walkWord A p = w := List.ext_getElem (by rw [length_walkWord, hp_len])
    fun i _ hi₂ ↦ by
      rw [getElem_walkWord, List.getElem_ofFn, ← hlbl i]
      exact (mem_initialCylinder_iff A).mp hx i hi₂
  exact ⟨(e 0).1.1, hi₀, (p.getLast hp).1.2,
    (wordMatrix_apply_pos_iff_exists_walk A hw _ _).mpr ⟨p, hp, hp_ch, hp_head, rfl, hword⟩⟩

/-- Every nonempty word cylinder in `oneSidedShift A` has strictly positive `parryMeasure` when
`transitionMatrixReal A` is irreducible. -/
theorem parryMeasure_oneSidedCylinder_pos (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {w : List ℤ}
    (hne : (oneSidedCylinder A w).Nonempty) : 0 < parryMeasure A (oneSidedCylinder A w) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨e₀, _, _⟩ := (mem_oneSidedShift_iff A).mp x₀.2
  let _ : Nonempty V := ⟨(e₀ 0).1.1⟩
  rw [parryMeasure_oneSidedCylinder A hirr w, ENNReal.ofReal_pos]
  refine mul_pos (pow_pos (inv_pos.mpr (perronEigenvalue_pos A hirr)) w.length) ?_
  rcases eq_or_ne w [] with rfl | hw
  · rw [wordMatrixReal_nil, Matrix.vecMul_one, leftPerronVec_dotProduct_rightPerronVec A hirr]
    exact zero_lt_one
  · obtain ⟨u₀, v₀, hpos⟩ := exists_wordMatrix_pos_of_oneSidedCylinder_nonempty A hw ⟨x₀, hx₀⟩
    have hreal : 0 < wordMatrixReal A w u₀ v₀ := by
      rw [wordMatrixReal_apply]; exact Nat.cast_pos.mpr hpos
    refine Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (leftPerronVec_pos A hirr i).le (wordMatrixReal_nonneg A w i j))
        (rightPerronVec_pos A hirr j).le)
      ⟨v₀, Finset.mem_univ v₀, mul_pos ?_ (rightPerronVec_pos A hirr v₀)⟩
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (leftPerronVec_pos A hirr i).le (wordMatrixReal_nonneg A w i v₀))
      ⟨u₀, Finset.mem_univ u₀, mul_pos (leftPerronVec_pos A hirr u₀) hreal⟩

/-- Every nonempty anchored word cylinder in `twoSidedShift A` has strictly positive
`twoSidedParryMeasure` when `transitionMatrixReal A` is irreducible. -/
theorem twoSidedParryMeasure_twoSidedCylinder_pos (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {m : ℤ} {w : List ℤ}
    (hne : (twoSidedCylinder A m w).Nonempty) :
    0 < twoSidedParryMeasure A (twoSidedCylinder A m w) := by
  classical
  obtain ⟨x, hx⟩ := hne; obtain ⟨e, hch, hlbl⟩ := (mem_twoSidedShift_iff A).mp x.2
  let _ : Nonempty V := ⟨(e 0).1.1⟩
  have hy_mem : (fun k : ℕ ↦ x.1 (m + (k : ℤ) + 1)) ∈ oneSidedShift A :=
    (mem_oneSidedShift_iff A).mpr ⟨fun k : ℕ ↦ e (m + (k : ℤ) + 1),
      fun k ↦ by
        dsimp only; rw [show m + ((k + 1 : ℕ) : ℤ) + 1 = (m + (k : ℤ) + 1) + 1 by push_cast; ring]
        exact hch (m + (k : ℤ) + 1),
      fun k ↦ hlbl (m + (k : ℤ) + 1)⟩
  have hy_cyl : (⟨fun k : ℕ ↦ x.1 (m + (k : ℤ) + 1), hy_mem⟩ : oneSidedShift A) ∈
      oneSidedCylinder A w :=
    (mem_oneSidedCylinder_iff A).mpr fun i hi ↦ (mem_twoSidedCylinder_iff A).mp hx i hi
  rw [twoSidedParryMeasure_twoSidedCylinder A hirr m w, ← parryMeasure_oneSidedCylinder A hirr w]
  exact parryMeasure_oneSidedCylinder_pos A hirr ⟨_, hy_cyl⟩

/-- Every nonempty word cylinder in `initialShift A` has strictly positive `initialMeasure` when
`transitionMatrixReal A` is irreducible and `A.initial` is nonempty. -/
theorem initialMeasure_initialCylinder_pos (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) {w : List ℤ}
    (hne : (initialCylinder A w).Nonempty) : 0 < initialMeasure A (initialCylinder A w) := by
  classical
  let _ : Nonempty V := ⟨hI.choose⟩
  have hden := initialVec_dotProduct_rightPerronVec_pos A hirr hI
  rw [initialMeasure_initialCylinder A hirr hI w, ENNReal.ofReal_pos]
  refine mul_pos (pow_pos (inv_pos.mpr (perronEigenvalue_pos A hirr)) w.length) (div_pos ?_ hden)
  rcases eq_or_ne w [] with rfl | hw
  · rw [wordMatrixReal_nil, Matrix.vecMul_one]; exact hden
  · obtain ⟨i₀, hi₀, v₀, hpos⟩ :=
      exists_initial_wordMatrix_pos_of_initialCylinder_nonempty A hw hne
    have hreal : 0 < wordMatrixReal A w i₀ v₀ := by
      rw [wordMatrixReal_apply]; exact Nat.cast_pos.mpr hpos
    refine Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (initialVec_nonneg A i) (wordMatrixReal_nonneg A w i j))
        (rightPerronVec_pos A hirr j).le)
      ⟨v₀, Finset.mem_univ v₀, mul_pos ?_ (rightPerronVec_pos A hirr v₀)⟩
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (initialVec_nonneg A i) (wordMatrixReal_nonneg A w i v₀))
      ⟨i₀, Finset.mem_univ i₀, mul_pos ((initialVec_pos_iff A i₀).mpr hi₀) hreal⟩

/-- For an irreducible automaton `A`, `parryMeasure A` assigns positive mass to every nonempty open
subset of `oneSidedShift A`. -/
theorem isOpenPosMeasure_parryMeasure (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) : (parryMeasure A).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_oneSidedCylinder_subset_of_isOpen A hU hx
  exact ((parryMeasure_oneSidedCylinder_pos A hirr
    ⟨x, (mem_oneSidedCylinder_iff A).mpr fun _ _ ↦ by simp⟩).trans_le (measure_mono hk)).ne'

/-- For an irreducible automaton `A`, `twoSidedParryMeasure A` assigns positive mass to every
nonempty open subset of `twoSidedShift A`. -/
theorem isOpenPosMeasure_twoSidedParryMeasure (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    (twoSidedParryMeasure A).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨m, k, hmk⟩ := exists_twoSidedCylinder_subset_of_isOpen A hU hx
  exact ((twoSidedParryMeasure_twoSidedCylinder_pos A hirr
    ⟨x, (mem_twoSidedCylinder_iff A).mpr fun _ _ ↦ by simp⟩).trans_le (measure_mono hmk)).ne'

/-- For an irreducible automaton `A` with nonempty initial state set, `initialMeasure A` assigns
positive mass to every nonempty open subset of `initialShift A`. -/
theorem isOpenPosMeasure_initialMeasure (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    (initialMeasure A).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_initialCylinder_subset_of_isOpen A hU hx
  exact ((initialMeasure_initialCylinder_pos A hirr hI
    ⟨x, (mem_initialCylinder_iff A).mpr fun _ _ ↦ by simp⟩).trans_le (measure_mono hk)).ne'

end CylinderPositivity

/-! ### 2. Strong mixing and ergodicity on one-sided and two-sided shifts -/

section MixingAndErgodicity

private theorem tendsto_measureReal_of_generateFrom_isPiSystem {X : Type*}
    [mX : MeasurableSpace X] {μ L : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure L]
    {ν : ℕ → Measure X} (hν_le : ∀ n, ν n ≤ μ) {C : Set (Set X)} (hC : IsPiSystem C)
    (hm : mX = MeasurableSpace.generateFrom C)
    (huniv : Tendsto (fun n ↦ (ν n).real univ) atTop (𝓝 (L.real univ)))
    (hbasic : ∀ t ∈ C, Tendsto (fun n ↦ (ν n).real t) atTop (𝓝 (L.real t)))
    {t : Set X} (ht : MeasurableSet t) :
    Tendsto (fun n ↦ (ν n).real t) atTop (𝓝 (L.real t)) := by
  have hν_fin : ∀ n, IsFiniteMeasure (ν n) := fun n ↦
    ⟨(hν_le n univ).trans_lt (measure_lt_top μ univ)⟩
  refine MeasurableSpace.induction_on_inter hm hC
    (by simp only [measureReal_empty]; exact tendsto_const_nhds)
    (fun s hs ↦ hbasic s hs) (fun s hsm ih ↦ by simp_rw [measureReal_compl hsm]; exact huniv.sub ih)
    (fun f hfd hfm ih ↦ ?_) t ht
  have htsum : ∀ (m : Measure X) [IsFiniteMeasure m],
      m.real (⋃ k, f k) = ∑' k, m.real (f k) := fun m _ ↦ by
    simp only [Measure.real, measure_iUnion hfd hfm,
      ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top m (f k)]
  have hsum_μ : Summable fun k ↦ μ.real (f k) :=
    ENNReal.summable_toReal (measure_iUnion hfd hfm ▸ measure_ne_top μ _)
  simp_rw [htsum (ν _), htsum L]
  refine tendsto_tsum_of_dominated_convergence hsum_μ ih (Eventually.of_forall fun n k ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_mono (measure_ne_top μ (f k)) (hν_le n (f k))

private theorem isStronglyMixing_of_piSystem {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {C : Set (Set X)} (hC : IsPiSystem C) (hm : mX = MeasurableSpace.generateFrom C)
    (hmix : ∀ s₁ ∈ C, ∀ s₂ ∈ C,
      Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' s₁ ∩ s₂)) atTop (𝓝 (μ.real s₁ * μ.real s₂))) :
    MeasureTheory.IsStronglyMixing T μ := by
  rw [MeasureTheory.isStronglyMixing_prob_iff]; refine ⟨hT, ?_⟩
  have hsmul_fin : ∀ r : ℝ, IsFiniteMeasure (ENNReal.ofReal r • μ) := fun _ ↦
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩
  have hstep1 : ∀ {A B : Set X}, A ∈ C → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B)) atTop (𝓝 (μ.real A * μ.real B)) := by
    intro A B hA hB
    have hA_meas : MeasurableSet A := hm ▸ MeasurableSpace.measurableSet_generateFrom hA
    let ν : ℕ → Measure X := fun n ↦ μ.restrict (T^[n] ⁻¹' A)
    let L : Measure X := ENNReal.ofReal (μ.real A) • μ
    have _ := hsmul_fin (μ.real A)
    have hν_apply : ∀ (n : ℕ) (S : Set X), (ν n).real S = μ.real (T^[n] ⁻¹' A ∩ S) := fun n S ↦ by
      rw [Measure.real, Measure.restrict_apply' ((hT.iterate n).measurable hA_meas), inter_comm,
        ← Measure.real]
    have hL_apply : ∀ S : Set X, L.real S = μ.real A * μ.real S := fun S ↦ by
      rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal measureReal_nonneg, ← Measure.real]
    have hlim := tendsto_measureReal_of_generateFrom_isPiSystem (μ := μ) (L := L) (ν := ν)
      (fun _ ↦ Measure.restrict_le_self) hC hm
      (by simp_rw [hν_apply, inter_univ, hL_apply, probReal_univ, mul_one,
            (hT.iterate _).measureReal_preimage hA_meas.nullMeasurableSet]
          exact tendsto_const_nhds)
      (fun t ht ↦ by simpa only [hν_apply, hL_apply] using hmix A hA t ht) hB
    simpa only [hν_apply, hL_apply] using hlim
  intro A B hA hB
  let ν : ℕ → Measure X := fun n ↦ (μ.restrict B).map (T^[n])
  let L : Measure X := ENNReal.ofReal (μ.real B) • μ
  have _ := hsmul_fin (μ.real B)
  have hν_le : ∀ n, ν n ≤ μ := fun n ↦
    (Measure.map_mono Measure.restrict_le_self (hT.iterate n).measurable).trans_eq
      (hT.iterate n).map_eq
  have hν_apply : ∀ (n : ℕ) {S : Set X}, MeasurableSet S →
      (ν n).real S = μ.real (T^[n] ⁻¹' S ∩ B) := fun n _ hS ↦ by
    rw [Measure.real, Measure.map_apply (hT.iterate n).measurable hS,
      Measure.restrict_apply ((hT.iterate n).measurable hS), ← Measure.real]
  have hL_apply : ∀ S : Set X, L.real S = μ.real S * μ.real B := fun S ↦ by
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal measureReal_nonneg, ← Measure.real, mul_comm]
  have hlim := tendsto_measureReal_of_generateFrom_isPiSystem (μ := μ) (L := L) (ν := ν) hν_le hC hm
    (by simp_rw [hν_apply _ MeasurableSet.univ, preimage_univ, univ_inter,
          hL_apply, probReal_univ, one_mul]; exact tendsto_const_nhds)
    (fun t ht ↦ by
      have ht_m : MeasurableSet t := hm ▸ MeasurableSpace.measurableSet_generateFrom ht
      simpa only [hν_apply _ ht_m, hL_apply] using hstep1 ht hB) hA
  simpa only [hν_apply _ hA, hL_apply] using hlim

variable {V : Type*}

/-- Asymptotic cylinder decorrelation for `parryMeasure A` under `shiftPlus A` when
`transitionMatrixReal A` is primitive. -/
theorem tendsto_parryMeasure_real_inter_shift_oneSidedCylinder
    [Fintype V] [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (w u : List ℤ) :
    Tendsto (fun n : ℕ ↦
        (parryMeasure A).real (oneSidedCylinder A w ∩ (shiftPlus A)^[n] ⁻¹' oneSidedCylinder A u))
      atTop (nhds ((parryMeasure A).real (oneSidedCylinder A w) *
        (parryMeasure A).real (oneSidedCylinder A u))) := by
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  let yL : V → ℝ := leftPerronVec A ᵥ* wordMatrixReal A w
  let yR : V → ℝ := wordMatrixReal A u *ᵥ rightPerronVec A
  let cW : ℝ := (perronEigenvalue A)⁻¹ ^ w.length
  let cU : ℝ := (perronEigenvalue A)⁻¹ ^ u.length
  let Lmat : Matrix V V ℝ := Matrix.of fun i j ↦ rightPerronVec A i * leftPerronVec A j
  have hcont : Continuous fun B : Matrix V V ℝ ↦ cW * cU * ((yL ᵥ* B) ⬝ᵥ yR) :=
    continuous_const.mul
      ((continuous_const.matrix_vecMul continuous_id).dotProduct continuous_const)
  have hlim := hcont.continuousAt.tendsto.comp
    ((tendsto_perronEigenvalue_inv_pow_smul_transitionMatrixReal A hprim).comp
      (tendsto_sub_atTop_nat w.length))
  have hval : cW * cU * ((yL ᵥ* Lmat) ⬝ᵥ yR) =
      (parryMeasure A).real (oneSidedCylinder A w) *
        (parryMeasure A).real (oneSidedCylinder A u) := by
    have hbilin : (yL ᵥ* Lmat) ⬝ᵥ yR = (yL ⬝ᵥ rightPerronVec A) * (leftPerronVec A ⬝ᵥ yR) := by
      simp only [Lmat, Matrix.vecMul, dotProduct, Matrix.of_apply]
      simp_rw [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hbilin, Matrix.dotProduct_mulVec (leftPerronVec A) (wordMatrixReal A u) (rightPerronVec A),
      parryMeasure_real_oneSidedCylinder A hirr w, parryMeasure_real_oneSidedCylinder A hirr u]
    dsimp only [cW, cU, yL]; ring
  rw [hval] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop w.length] with n hn
  dsimp only [comp_apply]; rw [parryMeasure_real_inter_shift_oneSidedCylinder A hirr w u hn]
  have hpow : (perronEigenvalue A)⁻¹ ^ (n + u.length) =
      cW * cU * (perronEigenvalue A)⁻¹ ^ (n - w.length) := by
    dsimp only [cW, cU]
    rw [show n + u.length = w.length + u.length + (n - w.length) by omega, pow_add, pow_add]
  have hmul : (leftPerronVec A ᵥ*
        (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length) * wordMatrixReal A u)) ⬝ᵥ
        rightPerronVec A = (yL ᵥ* (transitionMatrixReal A ^ (n - w.length))) ⬝ᵥ yR := by
    dsimp only [yL, yR]
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
  rw [hpow, hmul, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]; ring

/-- For a primitive transition matrix on a nonempty vertex set, the one-sided shift `shiftPlus A`
is strongly mixing with respect to `parryMeasure A`. -/
theorem isStronglyMixing_shiftPlus [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    MeasureTheory.IsStronglyMixing (shiftPlus A) (parryMeasure A) := by
  have _ := isProbabilityMeasure_parryMeasure_of_isPrimitive A hprim
  refine isStronglyMixing_of_piSystem (measurePreserving_shiftPlus_of_isPrimitive A hprim)
    (isPiSystem_range_oneSidedCylinder A) (borel_eq_generateFrom_range_oneSidedCylinder A) ?_
  rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
  simpa only [inter_comm, mul_comm ((parryMeasure A).real (oneSidedCylinder A w))] using
    tendsto_parryMeasure_real_inter_shift_oneSidedCylinder A hprim w u

/-- For a primitive transition matrix on a nonempty vertex set, the one-sided shift `shiftPlus A`
is ergodic with respect to `parryMeasure A`. -/
theorem ergodic_shiftPlus [Fintype V] [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) : Ergodic (shiftPlus A) (parryMeasure A) :=
  (isStronglyMixing_shiftPlus A hprim).ergodic

private theorem preimage_shiftTwoSided_iterate_twoSidedCylinder (A : LabeledAutomaton V)
    (n : ℕ) (m : ℤ) (w : List ℤ) :
    (shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m w = twoSidedCylinder A (m + n) w := by
  induction n generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, preimage_comp, ih, preimage_shiftTwoSided_twoSidedCylinder]
    exact congrArg (fun z ↦ twoSidedCylinder A z w) (by omega)

/-- Asymptotic cylinder decorrelation for `twoSidedParryMeasure A` under `shiftTwoSided A` when
`transitionMatrixReal A` is primitive. -/
theorem tendsto_twoSidedParryMeasure_real_inter_shift_twoSidedCylinder
    [Fintype V] [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (m₁ m₂ : ℤ) (w u : List ℤ) :
    Tendsto (fun n : ℕ ↦ (twoSidedParryMeasure A).real
        ((shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m₁ u ∩ twoSidedCylinder A m₂ w))
      atTop (nhds ((twoSidedParryMeasure A).real (twoSidedCylinder A m₁ u) *
        (twoSidedParryMeasure A).real (twoSidedCylinder A m₂ w))) := by
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  let d : ℕ → ℕ := fun n ↦ (m₁ + (n : ℤ) - m₂).toNat
  have hd_tendsto : Tendsto d atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨((B : ℤ) - m₁ + m₂).toNat, fun n hn ↦ by dsimp [d]; omega⟩
  have hlim := (tendsto_parryMeasure_real_inter_shift_oneSidedCylinder A hprim w u).comp hd_tendsto
  have hprod : (parryMeasure A).real (oneSidedCylinder A w) *
        (parryMeasure A).real (oneSidedCylinder A u) =
      (twoSidedParryMeasure A).real (twoSidedCylinder A m₁ u) *
        (twoSidedParryMeasure A).real (twoSidedCylinder A m₂ w) := by
    rw [parryMeasure_real_oneSidedCylinder A hirr w, parryMeasure_real_oneSidedCylinder A hirr u,
      twoSidedParryMeasure_real_twoSidedCylinder A hirr m₁ u,
      twoSidedParryMeasure_real_twoSidedCylinder A hirr m₂ w, mul_comm]
  rw [hprod] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop ((m₂ - m₁).toNat + w.length)] with n hn
  dsimp only [comp_apply]
  have hdn : w.length ≤ d n := by dsimp [d]; omega
  have hm_eq : m₁ + (n : ℤ) = m₂ + (d n : ℤ) := by dsimp [d]; omega
  rw [preimage_shiftTwoSided_iterate_twoSidedCylinder, hm_eq,
    ← preimage_shiftTwoSided_iterate_twoSidedCylinder, inter_comm ((shiftTwoSided A)^[d n] ⁻¹' _),
    twoSidedParryMeasure_real_inter_shift_twoSidedCylinder A hirr m₂ w u hdn,
    parryMeasure_real_inter_shift_oneSidedCylinder A hirr w u hdn]

private def blockCylinders (A : LabeledAutomaton V) : Set (Set (twoSidedShift A)) :=
  {s | ∃ (m : ℤ) (N : ℕ) (S : Finset (List ℤ)),
    (∀ w ∈ S, w.length = N) ∧ s = ⋃ w ∈ S, twoSidedCylinder A m w}

private theorem blockCylinders_extend_right (A : LabeledAutomaton V)
    (m : ℤ) {N : ℕ} {S : Finset (List ℤ)} (hS : ∀ w ∈ S, w.length = N) (r : ℕ) :
    ∃ S' : Finset (List ℤ), (∀ w ∈ S', w.length = N + r) ∧
      (⋃ w ∈ S, twoSidedCylinder A m w) = ⋃ w ∈ S', twoSidedCylinder A m w := by
  induction r with
  | zero => exact ⟨S, hS, rfl⟩
  | succ r ih =>
    obtain ⟨S₁, hS₁, heq₁⟩ := ih
    let S₂ : Finset (List ℤ) := S₁.biUnion fun w ↦ A.alphabet.image fun a ↦ w ++ [a]
    refine ⟨S₂, fun u hu ↦ ?_, ?_⟩
    · obtain ⟨w, hw, ha⟩ := Finset.mem_biUnion.mp hu; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
      rw [List.length_append, List.length_singleton, hS₁ w hw, Nat.add_assoc]
    · rw [heq₁, iUnion₂_congr fun w _ ↦ twoSidedCylinder_eq_biUnion_append_singleton A m w]
      ext x; simp only [S₂, mem_iUnion, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨fun ⟨w, hw, a, ha, hx⟩ ↦ ⟨w ++ [a], ⟨w, hw, a, ha, rfl⟩, hx⟩,
        fun ⟨_, ⟨w, hw, a, ha, rfl⟩, hx⟩ ↦ ⟨w, hw, a, ha, hx⟩⟩

private theorem blockCylinders_extend_left (A : LabeledAutomaton V)
    (m : ℤ) {N : ℕ} {S : Finset (List ℤ)} (hS : ∀ w ∈ S, w.length = N) (l : ℕ) :
    ∃ S' : Finset (List ℤ), (∀ w ∈ S', w.length = N + l) ∧
      (⋃ w ∈ S, twoSidedCylinder A m w) = ⋃ w ∈ S', twoSidedCylinder A (m - l) w := by
  induction l with
  | zero => exact ⟨S, hS, by simp⟩
  | succ l ih =>
    obtain ⟨S₁, hS₁, heq₁⟩ := ih
    let S₂ : Finset (List ℤ) := S₁.biUnion fun w ↦ A.alphabet.image fun a ↦ a :: w
    refine ⟨S₂, fun u hu ↦ ?_, ?_⟩
    · obtain ⟨w, hw, ha⟩ := Finset.mem_biUnion.mp hu; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
      rw [List.length_cons, hS₁ w hw, Nat.add_assoc]
    · have hidx : m - (l : ℤ) - 1 = m - ((l + 1 : ℕ) : ℤ) := by omega
      rw [heq₁, iUnion₂_congr fun w _ ↦ hidx ▸ twoSidedCylinder_eq_biUnion_cons A (m - l) w]
      ext x; simp only [S₂, mem_iUnion, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨fun ⟨w, hw, a, ha, hx⟩ ↦ ⟨a :: w, ⟨w, hw, a, ha, rfl⟩, hx⟩,
        fun ⟨_, ⟨w, hw, a, ha, rfl⟩, hx⟩ ↦ ⟨w, hw, a, ha, hx⟩⟩

private theorem blockCylinders_refine (A : LabeledAutomaton V)
    {m m₀ : ℤ} {N N₀ : ℕ} (hm : m₀ ≤ m) (hN : m + (N : ℤ) ≤ m₀ + (N₀ : ℤ))
    {S : Finset (List ℤ)} (hS : ∀ w ∈ S, w.length = N) :
    ∃ T : Finset (List ℤ), (∀ w ∈ T, w.length = N₀) ∧
      (⋃ w ∈ S, twoSidedCylinder A m w) = ⋃ w ∈ T, twoSidedCylinder A m₀ w := by
  let l : ℕ := (m - m₀).toNat; let r : ℕ := N₀ - (N + l)
  obtain ⟨S₁, hS₁, heq₁⟩ := blockCylinders_extend_left A m hS l
  obtain ⟨T, hT, heq₂⟩ := blockCylinders_extend_right A (m - l) hS₁ r
  exact ⟨T, fun w hw ↦ (show N + l + r = N₀ by omega) ▸ hT w hw,
    heq₁.trans ((show m - (l : ℤ) = m₀ by omega) ▸ heq₂)⟩

private theorem isPiSystem_blockCylinders (A : LabeledAutomaton V) :
    IsPiSystem (blockCylinders A) := by
  rintro s₁ ⟨m₁, N₁, S₁, hS₁, rfl⟩ s₂ ⟨m₂, N₂, S₂, hS₂, rfl⟩ _
  let m₀ : ℤ := min m₁ m₂; let N₀ : ℕ := (max (m₁ + (N₁ : ℤ)) (m₂ + (N₂ : ℤ)) - m₀).toNat
  obtain ⟨T₁, hT₁, heq₁⟩ := blockCylinders_refine A (N₀ := N₀) (min_le_left m₁ m₂) (by omega) hS₁
  obtain ⟨T₂, hT₂, heq₂⟩ := blockCylinders_refine A (N₀ := N₀) (min_le_right m₁ m₂) (by omega) hS₂
  refine ⟨m₀, N₀, T₁ ∩ T₂, fun w hw ↦ hT₁ w (Finset.mem_inter.mp hw).1, ?_⟩
  rw [heq₁, heq₂]; ext x; simp only [mem_inter_iff, mem_iUnion, Finset.mem_inter]
  refine ⟨?_, fun ⟨w, ⟨hw₁, hw₂⟩, hx⟩ ↦ ⟨⟨w, hw₁, hx⟩, ⟨w, hw₂, hx⟩⟩⟩
  rintro ⟨⟨w₁, hw₁, hx₁⟩, ⟨w₂, hw₂, hx₂⟩⟩
  have hw_eq : w₁ = w₂ := by
    by_contra hne
    exact Disjoint.ne_of_mem
      (disjoint_twoSidedCylinder_of_ne A m₀ ((hT₁ w₁ hw₁).trans (hT₂ w₂ hw₂).symm) hne) hx₁ hx₂ rfl
  subst hw_eq; exact ⟨w₁, ⟨hw₁, hw₂⟩, hx₁⟩

private theorem borel_eq_generateFrom_blockCylinders (A : LabeledAutomaton V) :
    (inferInstance : MeasurableSpace (twoSidedShift A)) =
      MeasurableSpace.generateFrom (blockCylinders A) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [borel_eq_generateFrom_twoSidedCylinder A]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨m, w, rfl⟩; exact ⟨m, w.length, {w}, by simp, by ext; simp⟩
  · rintro _ ⟨m, _, S, _, rfl⟩
    exact S.measurableSet_biUnion fun w _ ↦ measurableSet_twoSidedCylinder A m w

/-- For a primitive transition matrix on a nonempty vertex set, the two-sided shift
`shiftTwoSided A` is strongly mixing with respect to `twoSidedParryMeasure A`. -/
theorem isStronglyMixing_shiftTwoSided [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    MeasureTheory.IsStronglyMixing (shiftTwoSided A) (twoSidedParryMeasure A) := by
  set μ := twoSidedParryMeasure A
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_twoSidedParryMeasure_of_isPrimitive A hprim
  refine isStronglyMixing_of_piSystem (measurePreserving_shiftTwoSided_of_isPrimitive A hprim)
    (isPiSystem_blockCylinders A) (borel_eq_generateFrom_blockCylinders A) ?_
  rintro _ ⟨m₁, N₁, S₁, hS₁, rfl⟩ _ ⟨m₂, N₂, S₂, hS₂, rfl⟩
  have hdisj₁ : PairwiseDisjoint (↑S₁ : Set (List ℤ)) (twoSidedCylinder A m₁) :=
    fun u₁ hu₁ u₂ hu₂ hne ↦
      disjoint_twoSidedCylinder_of_ne A m₁ ((hS₁ u₁ hu₁).trans (hS₁ u₂ hu₂).symm) hne
  have hdisj₂ : PairwiseDisjoint (↑S₂ : Set (List ℤ)) (twoSidedCylinder A m₂) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦
      disjoint_twoSidedCylinder_of_ne A m₂ ((hS₂ w₁ hw₁).trans (hS₂ w₂ hw₂).symm) hne
  have hmeas₁ : μ.real (⋃ u ∈ S₁, twoSidedCylinder A m₁ u) =
      ∑ u ∈ S₁, μ.real (twoSidedCylinder A m₁ u) :=
    measureReal_biUnion_finset hdisj₁ fun u _ ↦ measurableSet_twoSidedCylinder A m₁ u
  have hmeas₂ : μ.real (⋃ w ∈ S₂, twoSidedCylinder A m₂ w) =
      ∑ w ∈ S₂, μ.real (twoSidedCylinder A m₂ w) :=
    measureReal_biUnion_finset hdisj₂ fun w _ ↦ measurableSet_twoSidedCylinder A m₂ w
  have hinter : ∀ n : ℕ,
      μ.real ((shiftTwoSided A)^[n] ⁻¹' (⋃ u ∈ S₁, twoSidedCylinder A m₁ u) ∩
          (⋃ w ∈ S₂, twoSidedCylinder A m₂ w)) =
        ∑ u ∈ S₁, ∑ w ∈ S₂,
          μ.real ((shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m₁ u ∩
            twoSidedCylinder A m₂ w) := fun n ↦ by
    have h1 : (shiftTwoSided A)^[n] ⁻¹' (⋃ u ∈ S₁, twoSidedCylinder A m₁ u) ∩
          (⋃ w ∈ S₂, twoSidedCylinder A m₂ w) =
        ⋃ u ∈ S₁, ((shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m₁ u ∩
          ⋃ w ∈ S₂, twoSidedCylinder A m₂ w) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion]; tauto
    rw [h1, measureReal_biUnion_finset
      (fun u₁ hu₁ u₂ hu₂ hne ↦ ((hdisj₁ hu₁ hu₂ hne).preimage ((shiftTwoSided A)^[n])).mono
        inter_subset_left inter_subset_left)
      (fun u _ ↦ (((measurable_shiftTwoSided A).iterate n
        (measurableSet_twoSidedCylinder A m₁ u)).inter
        (S₂.measurableSet_biUnion fun w _ ↦ measurableSet_twoSidedCylinder A m₂ w)))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h2 : (shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m₁ u ∩
          (⋃ w ∈ S₂, twoSidedCylinder A m₂ w) =
        ⋃ w ∈ S₂, ((shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m₁ u ∩
          twoSidedCylinder A m₂ w) := by
      ext x; simp only [mem_inter_iff, mem_iUnion]; tauto
    rw [h2]
    exact measureReal_biUnion_finset
      (fun w₁ hw₁ w₂ hw₂ hne ↦ (hdisj₂ hw₁ hw₂ hne).mono inter_subset_right inter_subset_right)
      (fun w _ ↦ (((measurable_shiftTwoSided A).iterate n
        (measurableSet_twoSidedCylinder A m₁ u)).inter (measurableSet_twoSidedCylinder A m₂ w)))
  have htsum : ∀ (s : Finset (List ℤ)) {f : List ℤ → ℕ → ℝ} {g : List ℤ → ℝ},
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) →
      Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
    intro s f g h; classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
  simp_rw [hinter]; rw [hmeas₁, hmeas₂, Finset.sum_mul_sum]
  refine htsum S₁ fun u _ ↦ ?_; refine htsum S₂ fun w _ ↦ ?_
  exact tendsto_twoSidedParryMeasure_real_inter_shift_twoSidedCylinder A hprim m₁ m₂ w u

/-- For a primitive transition matrix on a nonempty vertex set, the two-sided shift
`shiftTwoSided A` is ergodic with respect to `twoSidedParryMeasure A`. -/
theorem ergodic_shiftTwoSided [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    Ergodic (shiftTwoSided A) (twoSidedParryMeasure A) :=
  (isStronglyMixing_shiftTwoSided A hprim).ergodic

end MixingAndErgodicity

/-! ### 3. Minimal prefix-cylinder partitions, tail triviality, and measure equivalence -/

section TailAndEquivalence

private def prefixCyl (S : Set (ℕ → ℤ)) (w : List ℤ) : Set S :=
  {x : S | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]}

private theorem isOpen_prefixCyl (S : Set (ℕ → ℤ)) (w : List ℤ) : IsOpen (prefixCyl S w) := by
  have heq : prefixCyl S w = ⋂ i : Fin w.length, (fun x : S ↦ x.1 i.1) ⁻¹' {w[i.1]} := by
    ext x; simp only [prefixCyl, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete {w[i.1]}).preimage ((continuous_apply i.1).comp continuous_subtype_val)

private theorem exists_prefixCyl_subset_of_isOpen {S : Set (ℕ → ℤ)} {O : Set S} (hO : IsOpen O)
    {x : S} (hx : x ∈ O) : ∃ k : ℕ, prefixCyl S (List.ofFn fun j : Fin k ↦ x.1 j) ⊆ O := by
  rw [isOpen_induced_iff] at hO; obtain ⟨U, hU, rfl⟩ := hO
  obtain ⟨I, u, hu_mem, hu_sub⟩ := isOpen_pi_iff.mp hU x.1 hx
  let k : ℕ := I.sup (· + 1)
  refine ⟨k, fun y hy ↦ hu_sub fun i hi ↦ ?_⟩
  have hik : i < k := lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
  have hyi := hy i (by rw [List.length_ofFn]; exact hik)
  rw [List.getElem_ofFn] at hyi; rw [hyi]; exact (hu_mem i hi).2

private def minWords (S : Set (ℕ → ℤ)) (O : Set S) : Set (List ℤ) :=
  {w : List ℤ | (prefixCyl S w).Nonempty ∧ prefixCyl S w ⊆ O ∧
    ∀ k < w.length, ¬ (prefixCyl S (w.take k) ⊆ O)}

private theorem pairwiseDisjoint_minWords (S : Set (ℕ → ℤ)) (O : Set S) :
    PairwiseDisjoint (minWords S O) (prefixCyl S) := by
  intro w₁ hw₁ w₂ hw₂ hne
  change Disjoint (prefixCyl S w₁) (prefixCyl S w₂); rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases lt_trichotomy w₁.length w₂.length with hlt | heq | hgt
  · have htake : w₂.take w₁.length = w₁ :=
      List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hlt.le]) fun i _ hi₁ ↦ by
        rw [List.getElem_take, ← hx₂ i (lt_trans hi₁ hlt), hx₁ i hi₁]
    exact hw₂.2.2 w₁.length hlt (by rw [htake]; exact hw₁.2.1)
  · exact hne (List.ext_getElem heq fun i hi₁ hi₂ ↦ (hx₁ i hi₁).symm.trans (hx₂ i hi₂))
  · have htake : w₁.take w₂.length = w₂ :=
      List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hgt.le]) fun i _ hi₂ ↦ by
        rw [List.getElem_take, ← hx₁ i (lt_trans hi₂ hgt), hx₂ i hi₂]
    exact hw₁.2.2 w₂.length hgt (by rw [htake]; exact hw₂.2.1)

private theorem biUnion_minWords_eq {S : Set (ℕ → ℤ)} {O : Set S} (hO : IsOpen O) :
    (⋃ w ∈ minWords S O, prefixCyl S w) = O := by
  classical
  refine Subset.antisymm (iUnion₂_subset fun w hw ↦ hw.2.1) fun x hx ↦ ?_
  have hex := exists_prefixCyl_subset_of_isOpen hO hx
  let w : List ℤ := List.ofFn fun i : Fin (Nat.find hex) ↦ x.1 i
  have hxw : x ∈ prefixCyl S w := fun i hi ↦ by simp [w]
  refine mem_iUnion₂.mpr ⟨w, ⟨⟨x, hxw⟩, Nat.find_spec hex, fun k hk ↦ ?_⟩, hxw⟩
  rw [List.length_ofFn] at hk
  have htake : w.take k = List.ofFn fun i : Fin k ↦ x.1 i :=
    List.ext_getElem (by simp [w, Nat.min_eq_left hk.le]) fun i _ _ ↦ by simp [w]
  rw [htake]; exact Nat.find_min hex hk

private theorem mul_measure_le_of_prefixCyl {S : Set (ℕ → ℤ)} {μ₁ μ₂ : Measure S}
    [IsFiniteMeasure μ₂] {c : ℝ≥0∞}
    (hcyl : ∀ w : List ℤ, (prefixCyl S w).Nonempty → c * μ₁ (prefixCyl S w) ≤ μ₂ (prefixCyl S w))
    (E : Set S) : c * μ₁ E ≤ μ₂ E := by
  have hopen : ∀ O : Set S, IsOpen O → c * μ₁ O ≤ μ₂ O := fun O hO ↦ by
    have hcnt : (minWords S O).Countable := Set.to_countable _
    have hdisj := pairwiseDisjoint_minWords S O
    have hmeas : ∀ w ∈ minWords S O, MeasurableSet (prefixCyl S w) :=
      fun w _ ↦ (isOpen_prefixCyl S w).measurableSet
    rw [← biUnion_minWords_eq hO, measure_biUnion hcnt hdisj hmeas,
      measure_biUnion hcnt hdisj hmeas, ← ENNReal.tsum_mul_left]
    gcongr with w; exact hcyl w.1 w.2.1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨O, hEO, hO, hμO⟩ := E.exists_isOpen_le_add μ₂ (ENNReal.coe_pos.mpr hε).ne'
  exact (by gcongr : c * μ₁ E ≤ c * μ₁ O).trans ((hopen O hO).trans hμO)

private theorem absolutelyContinuous_of_mul_le {X : Type*} {_ : MeasurableSpace X}
    {μ₁ μ₂ : Measure X} {c : ℝ} (hc : 0 < c)
    (hdom : ∀ s : Set X, ENNReal.ofReal c * μ₁ s ≤ μ₂ s) : μ₁ ≪ μ₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  have hle := hdom s; rw [hs0, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left (ENNReal.ofReal_pos.mpr hc).ne'

variable {V : Type*}

/-- For a primitive transition matrix on a nonempty vertex set, the one-sided shift `shiftPlus A`
is tail-trivial with respect to `parryMeasure A`. -/
theorem isTailTrivial_shiftPlus [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    IsTailTrivial (shiftPlus A) (parryMeasure A) := by
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  have _ : IsProbabilityMeasure (parryMeasure A) :=
    isProbabilityMeasure_parryMeasure_of_isPrimitive A hprim
  obtain ⟨m₀, _, hm₀_pos⟩ := hprim.exists_pos_pow
  let q : V × V → ℝ := fun p ↦
    ((perronEigenvalue A)⁻¹ ^ m₀ * (transitionMatrixReal A ^ m₀) p.1 p.2) /
      (rightPerronVec A p.1 * leftPerronVec A p.2)
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun p _ ↦
    div_pos (mul_pos (pow_pos (inv_pos.mpr (perronEigenvalue_pos A hirr)) m₀) (hm₀_pos p.1 p.2))
      (mul_pos (rightPerronVec_pos A hirr p.1) (leftPerronVec_pos A hirr p.2))
  have hη_le : ∀ i j : V, η * (rightPerronVec A i * leftPerronVec A j) ≤
      (perronEigenvalue A)⁻¹ ^ m₀ * (transitionMatrixReal A ^ m₀) i j := fun i j ↦
    (le_div_iff₀ (mul_pos (rightPerronVec_pos A hirr i) (leftPerronVec_pos A hirr j))).mp
      (Finset.inf'_le q (Finset.mem_univ (i, j)))
  have hcyl_pair : ∀ w u : List ℤ,
      ENNReal.ofReal η * parryMeasure A (oneSidedCylinder A w) *
          parryMeasure A (oneSidedCylinder A u) ≤
        parryMeasure A
          (oneSidedCylinder A w ∩ (shiftPlus A)^[w.length + m₀] ⁻¹' oneSidedCylinder A u) := by
    intro w u
    let aVec : V → ℝ := leftPerronVec A ᵥ* wordMatrixReal A w
    let bVec : V → ℝ := wordMatrixReal A u *ᵥ rightPerronVec A
    have ha_nn : ∀ i, 0 ≤ aVec i := fun i ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (leftPerronVec_pos A hirr k).le (wordMatrixReal_nonneg A w k i)
    have hb_nn : ∀ j, 0 ≤ bVec j := fun j ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (wordMatrixReal_nonneg A u j k) (rightPerronVec_pos A hirr k).le
    have hcw_nn : 0 ≤ (perronEigenvalue A)⁻¹ ^ w.length * (aVec ⬝ᵥ rightPerronVec A) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (rightPerronVec_pos A hirr i).le)
    rw [parryMeasure_oneSidedCylinder A hirr w, parryMeasure_oneSidedCylinder A hirr u,
      parryMeasure_inter_shift_oneSidedCylinder A hirr w u (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← ENNReal.ofReal_mul hη_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hη_pos.le hcw_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb_dot : (leftPerronVec A ᵥ* wordMatrixReal A u) ⬝ᵥ rightPerronVec A =
        leftPerronVec A ⬝ᵥ bVec :=
      (Matrix.dotProduct_mulVec (leftPerronVec A) (wordMatrixReal A u) (rightPerronVec A)).symm
    have hmat_dot : (leftPerronVec A ᵥ*
          (wordMatrixReal A w * transitionMatrixReal A ^ m₀ * wordMatrixReal A u)) ⬝ᵥ
          rightPerronVec A =
        ∑ i : V, ∑ j : V, aVec i * (transitionMatrixReal A ^ m₀) i j * bVec j := by
      have h1 : (leftPerronVec A ᵥ*
            (wordMatrixReal A w * transitionMatrixReal A ^ m₀ * wordMatrixReal A u)) ⬝ᵥ
            rightPerronVec A = (aVec ᵥ* (transitionMatrixReal A ^ m₀)) ⬝ᵥ bVec := by
        dsimp only [aVec, bVec]
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      rw [h1]; simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
    have hpow : (perronEigenvalue A)⁻¹ ^ (w.length + m₀ + u.length) =
        (perronEigenvalue A)⁻¹ ^ w.length * (perronEigenvalue A)⁻¹ ^ u.length *
          (perronEigenvalue A)⁻¹ ^ m₀ := by
      rw [show w.length + m₀ + u.length = w.length + u.length + m₀ by omega, pow_add, pow_add]
    rw [hb_dot, hmat_dot, hpow]
    have hlhs : η * ((perronEigenvalue A)⁻¹ ^ w.length * (aVec ⬝ᵥ rightPerronVec A)) *
          ((perronEigenvalue A)⁻¹ ^ u.length * (leftPerronVec A ⬝ᵥ bVec)) =
        ((perronEigenvalue A)⁻¹ ^ w.length * (perronEigenvalue A)⁻¹ ^ u.length) *
          ∑ i : V, ∑ j : V, aVec i * bVec j * (η * (rightPerronVec A i * leftPerronVec A j)) := by
      have hrearr : η * ((perronEigenvalue A)⁻¹ ^ w.length * (aVec ⬝ᵥ rightPerronVec A)) *
            ((perronEigenvalue A)⁻¹ ^ u.length * (leftPerronVec A ⬝ᵥ bVec)) =
          ((perronEigenvalue A)⁻¹ ^ w.length * (perronEigenvalue A)⁻¹ ^ u.length) *
            (η * ((aVec ⬝ᵥ rightPerronVec A) * (leftPerronVec A ⬝ᵥ bVec))) := by ring
      rw [hrearr]; dsimp only [dotProduct]; rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs : (perronEigenvalue A)⁻¹ ^ w.length * (perronEigenvalue A)⁻¹ ^ u.length *
          (perronEigenvalue A)⁻¹ ^ m₀ *
          (∑ i : V, ∑ j : V, aVec i * (transitionMatrixReal A ^ m₀) i j * bVec j) =
        ((perronEigenvalue A)⁻¹ ^ w.length * (perronEigenvalue A)⁻¹ ^ u.length) *
          ∑ i : V, ∑ j : V, aVec i * bVec j *
            ((perronEigenvalue A)⁻¹ ^ m₀ * (transitionMatrixReal A ^ m₀) i j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hη_le i j) (mul_nonneg (ha_nn i) (hb_nn j)))
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _)
        (pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _))
  have hmeas_pair : ∀ (w : List ℤ) {E : Set (oneSidedShift A)}, MeasurableSet E →
      ENNReal.ofReal η * parryMeasure A (oneSidedCylinder A w) * parryMeasure A E ≤
        parryMeasure A (oneSidedCylinder A w ∩ (shiftPlus A)^[w.length + m₀] ⁻¹' E) := by
    intro w E hE
    let N : ℕ := w.length + m₀
    let νw : Measure (oneSidedShift A) :=
      ((parryMeasure A).restrict (oneSidedCylinder A w)).map ((shiftPlus A)^[N])
    have hνw_apply : ∀ {T : Set (oneSidedShift A)}, MeasurableSet T →
        νw T = parryMeasure A (oneSidedCylinder A w ∩ (shiftPlus A)^[N] ⁻¹' T) := fun hT ↦ by
      rw [Measure.map_apply ((measurable_shiftPlus A).iterate N) hT,
        Measure.restrict_apply (((measurable_shiftPlus A).iterate N) hT), inter_comm]
    have hle := mul_measure_le_of_prefixCyl (S := oneSidedShift A) (μ₁ := parryMeasure A)
      (μ₂ := νw) (c := ENNReal.ofReal η * parryMeasure A (oneSidedCylinder A w))
      (fun u _ ↦ by
        simp only [prefixCyl, ← oneSidedCylinder_def A]
        rw [hνw_apply (measurableSet_oneSidedCylinder A u)]; exact hcyl_pair w u) E
    rwa [hνw_apply hE] at hle
  rw [isTailTrivial_iff]; intro B hB htail
  have hstepB : ∀ w : List ℤ,
      (ENNReal.ofReal η * parryMeasure A Bᶜ) * parryMeasure A (oneSidedCylinder A w) ≤
        ((parryMeasure A).restrict Bᶜ) (oneSidedCylinder A w) := fun w ↦ by
    obtain ⟨CN, hCN_meas, hBC⟩ := htail (w.length + m₀)
    have hpre_compl : (shiftPlus A)^[w.length + m₀] ⁻¹' CNᶜ = Bᶜ := by rw [preimage_compl, ← hBC]
    have hmeas_eq : parryMeasure A CNᶜ = parryMeasure A Bᶜ := by
      rw [← hpre_compl]
      exact ((measurePreserving_shiftPlus A hirr).iterate (w.length + m₀)).measure_preimage
        hCN_meas.compl.nullMeasurableSet |>.symm
    have h1 := hmeas_pair w hCN_meas.compl; rw [hpre_compl, hmeas_eq] at h1
    rw [Measure.restrict_apply (measurableSet_oneSidedCylinder A w)]
    simpa only [mul_assoc, mul_comm (parryMeasure A Bᶜ)] using h1
  have hzero_le := mul_measure_le_of_prefixCyl (S := oneSidedShift A) (μ₁ := parryMeasure A)
    (μ₂ := (parryMeasure A).restrict Bᶜ) (c := ENNReal.ofReal η * parryMeasure A Bᶜ)
    (fun w _ ↦ by simp only [prefixCyl, ← oneSidedCylinder_def A]; exact hstepB w) B
  rw [Measure.restrict_apply hB, inter_compl_self, measure_empty, nonpos_iff_eq_zero,
    mul_eq_zero, mul_eq_zero] at hzero_le
  rcases hzero_le with (hη0 | hBc0) | hB0
  · exact absurd hη0 (ENNReal.ofReal_pos.mpr hη_pos).ne'
  · exact Or.inr hBc0
  · exact Or.inl hB0

/-- For an irreducible automaton `A` with nonempty initial state set, pushing `initialMeasure A`
forward along `inclInitial A` is absolutely continuous with respect to `parryMeasure A`. -/
theorem absolutelyContinuous_map_inclInitial_initialMeasure [Fintype V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (hI : A.initial.Nonempty) :
    Measure.map (inclInitial A) (initialMeasure A) ≪ parryMeasure A := by
  classical
  let _ : Nonempty V := ⟨hI.choose⟩
  have _ : IsProbabilityMeasure (initialMeasure A) := isProbabilityMeasure_initialMeasure A hirr hI
  have _ : IsProbabilityMeasure (parryMeasure A) := isProbabilityMeasure_parryMeasure A hirr
  let mL : ℝ := Finset.univ.inf' Finset.univ_nonempty (leftPerronVec A)
  have hmL_pos : 0 < mL := (Finset.lt_inf'_iff _).mpr fun i _ ↦ leftPerronVec_pos A hirr i
  let D : ℝ := initialVec A ⬝ᵥ rightPerronVec A
  have hD_pos : 0 < D := initialVec_dotProduct_rightPerronVec_pos A hirr hI
  let c : ℝ := mL * D
  have hc_pos : 0 < c := mul_pos hmL_pos hD_pos
  refine absolutelyContinuous_of_mul_le hc_pos
    (mul_measure_le_of_prefixCyl (S := oneSidedShift A)
      (μ₁ := Measure.map (inclInitial A) (initialMeasure A)) (μ₂ := parryMeasure A)
      (c := ENNReal.ofReal c) fun w _ ↦ ?_)
  simp only [prefixCyl, ← oneSidedCylinder_def A]
  rw [Measure.map_apply (measurable_inclInitial A) (measurableSet_oneSidedCylinder A w),
    preimage_inclInitial_oneSidedCylinder, initialMeasure_initialCylinder A hirr hI w,
    parryMeasure_oneSidedCylinder A hirr w, ← ENNReal.ofReal_mul hc_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvec_le : (initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A ≤
      mL⁻¹ * ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) := by
    simp only [dotProduct, Matrix.vecMul, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : initialVec A i ≤ 1 := by rw [initialVec_apply]; split_ifs <;> norm_num
    have hi_le : initialVec A i ≤ mL⁻¹ * leftPerronVec A i := h1.trans (by
      rw [← inv_mul_cancel₀ hmL_pos.ne']
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i))
        (inv_nonneg.mpr hmL_pos.le))
    calc initialVec A i * wordMatrixReal A w i j * rightPerronVec A j
        ≤ (mL⁻¹ * leftPerronVec A i) * wordMatrixReal A w i j * rightPerronVec A j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hi_le (wordMatrixReal_nonneg A w i j))
            (rightPerronVec_pos A hirr j).le
      _ = mL⁻¹ * (leftPerronVec A i * wordMatrixReal A w i j * rightPerronVec A j) := by ring
  have h1 : c * ((perronEigenvalue A)⁻¹ ^ w.length *
        (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) / D)) =
      (perronEigenvalue A)⁻¹ ^ w.length *
        (mL * ((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A)) := by
    dsimp only [c]; have := hD_pos.ne'; field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _)
  calc mL * ((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A)
      ≤ mL * (mL⁻¹ * ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A)) :=
        mul_le_mul_of_nonneg_left hvec_le hmL_pos.le
    _ = (leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A := by
        rw [← mul_assoc, mul_inv_cancel₀ hmL_pos.ne', one_mul]

/-- For an irreducible automaton `A` with nonempty initial state set, `initialMeasure A` is
absolutely continuous with respect to `(parryMeasure A).comap (inclInitial A)`. -/
theorem absolutelyContinuous_initialMeasure_comap_parryMeasure [Fintype V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (hI : A.initial.Nonempty) :
    initialMeasure A ≪ (parryMeasure A).comap (inclInitial A) := by
  have hac := absolutelyContinuous_map_inclInitial_initialMeasure A hirr hI
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  rw [(measurableEmbedding_inclInitial A).comap_apply] at hs0
  have hmap0 := hac hs0
  rwa [(measurableEmbedding_inclInitial A).map_apply,
    (injective_inclInitial A).preimage_image] at hmap0

/-- For an irreducible automaton `A` with nonempty initial state set, the image `Set.range
(inclInitial A)` of `initialShift A` inside `oneSidedShift A` has strictly positive
`parryMeasure`. -/
theorem parryMeasure_range_inclInitial_pos [Fintype V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    0 < parryMeasure A (Set.range (inclInitial A)) := by
  have _ : IsProbabilityMeasure (initialMeasure A) := isProbabilityMeasure_initialMeasure A hirr hI
  rw [pos_iff_ne_zero]; intro h0
  have hcomap0 : ((parryMeasure A).comap (inclInitial A)) univ = 0 := by
    rw [(measurableEmbedding_inclInitial A).comap_apply, image_univ]; exact h0
  have hinit0 := absolutelyContinuous_initialMeasure_comap_parryMeasure A hirr hI hcomap0
  simp at hinit0

private theorem IsRightResolving.sum_wordMatrix_le_one [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hrr : IsRightResolving A) {w : List ℤ} (hw : w ≠ []) (u : V) :
    ∑ v : V, wordMatrix A w u v ≤ 1 := by
  simp_rw [wordMatrix_apply_eq_card_wordWalkFinset A hw u]; rw [← Finset.card_biUnion]
  · refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    obtain ⟨_, _, hp₁_mem⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨_, _, hp₂_mem⟩ := Finset.mem_biUnion.mp hp₂
    obtain ⟨hp₁_ne, hch₁, hu₁, _, hword₁⟩ := (mem_wordWalkFinset_iff A).mp hp₁_mem
    obtain ⟨hp₂_ne, hch₂, hu₂, _, hword₂⟩ := (mem_wordWalkFinset_iff A).mp hp₂_mem
    exact List.Vector.toList_injective
      (hrr.eq_of_walkWord_eq A hp₁_ne hp₂_ne hch₁ hch₂ (hu₁.trans hu₂.symm)
        (hword₁.trans hword₂.symm))
  · intro v₁ _ v₂ _ hv; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hv ?_
    exact ((mem_wordWalkFinset_iff A).mp hp₁).2.2.2.1.symm.trans
      ((mem_wordWalkFinset_iff A).mp hp₂).2.2.2.1

private theorem absolutelyContinuous_comap_parryMeasure_of_word_bound [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (hI : A.initial.Nonempty) {c : ℝ} (hc_pos : 0 < c)
    (hbound : ∀ w : List ℤ, (initialCylinder A w).Nonempty →
      c * ((perronEigenvalue A)⁻¹ ^ w.length *
        ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A)) ≤
      (perronEigenvalue A)⁻¹ ^ w.length *
        (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) /
          (initialVec A ⬝ᵥ rightPerronVec A))) :
    (parryMeasure A).comap (inclInitial A) ≪ initialMeasure A := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have _ : IsProbabilityMeasure (initialMeasure A) := isProbabilityMeasure_initialMeasure A hirr hI
  refine absolutelyContinuous_of_mul_le hc_pos
    (mul_measure_le_of_prefixCyl (S := initialShift A)
      (μ₁ := (parryMeasure A).comap (inclInitial A)) (μ₂ := initialMeasure A)
      (c := ENNReal.ofReal c) fun w hne ↦ ?_)
  simp only [prefixCyl, ← initialCylinder_def A] at hne ⊢
  have himg_sub : inclInitial A '' initialCylinder A w ⊆ oneSidedCylinder A w := by
    rw [← preimage_inclInitial_oneSidedCylinder]; exact image_preimage_subset _ _
  have hcomap_le : ((parryMeasure A).comap (inclInitial A)) (initialCylinder A w) ≤
      parryMeasure A (oneSidedCylinder A w) := by
    rw [(measurableEmbedding_inclInitial A).comap_apply]; exact measure_mono himg_sub
  refine (mul_le_mul_of_nonneg_left hcomap_le zero_le).trans ?_
  rw [parryMeasure_oneSidedCylinder A hirr w, initialMeasure_initialCylinder A hirr hI w,
    ← ENNReal.ofReal_mul hc_pos.le]
  exact ENNReal.ofReal_le_ofReal (hbound w hne)

/-- For a right-resolving irreducible automaton `A` with nonempty initial state set, the pullback
`(parryMeasure A).comap (inclInitial A)` is absolutely continuous with respect to
`initialMeasure A`. -/
theorem IsRightResolving.absolutelyContinuous_comap_parryMeasure_initialMeasure [Fintype V]
    (A : LabeledAutomaton V) (hrr : IsRightResolving A)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    (parryMeasure A).comap (inclInitial A) ≪ initialMeasure A := by
  classical
  let _ : Nonempty V := ⟨hI.choose⟩
  let mR : ℝ := Finset.univ.inf' Finset.univ_nonempty (rightPerronVec A)
  let MR : ℝ := Finset.univ.sup' Finset.univ_nonempty (rightPerronVec A)
  let SL : ℝ := ∑ u : V, leftPerronVec A u
  let D : ℝ := initialVec A ⬝ᵥ rightPerronVec A
  have hmR_pos : 0 < mR := (Finset.lt_inf'_iff _).mpr fun v _ ↦ rightPerronVec_pos A hirr v
  have hMR_pos : 0 < MR :=
    (rightPerronVec_pos A hirr hI.choose).trans_le (Finset.le_sup' _ (Finset.mem_univ _))
  have hSL_pos : 0 < SL :=
    Finset.sum_pos (fun u _ ↦ leftPerronVec_pos A hirr u) Finset.univ_nonempty
  have hD_pos : 0 < D := initialVec_dotProduct_rightPerronVec_pos A hirr hI
  let c : ℝ := min 1 ((mR / D) / (SL * MR))
  have hc_pos : 0 < c :=
    lt_min zero_lt_one (div_pos (div_pos hmR_pos hD_pos) (mul_pos hSL_pos hMR_pos))
  refine absolutelyContinuous_comap_parryMeasure_of_word_bound A hirr hI hc_pos fun w hne ↦ ?_
  rcases eq_or_ne w [] with rfl | hw
  · simp only [List.length_nil, pow_zero, wordMatrixReal_nil, Matrix.vecMul_one,
      leftPerronVec_dotProduct_rightPerronVec A hirr, mul_one, one_mul]
    rw [div_self hD_pos.ne']; exact min_le_left _ _
  · have hupper : (leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A ≤ SL * MR := by
      have hswap : (leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A =
          ∑ u : V, leftPerronVec A u * ∑ v : V, wordMatrixReal A w u v * rightPerronVec A v := by
        simp only [dotProduct, Matrix.vecMul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_assoc _ _ _
      rw [hswap]; dsimp only [SL]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_
        (leftPerronVec_pos A hirr u).le
      calc ∑ v : V, wordMatrixReal A w u v * rightPerronVec A v
          ≤ ∑ v : V, wordMatrixReal A w u v * MR :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' _ (Finset.mem_univ v)) (wordMatrixReal_nonneg A w u v)
        _ = (∑ v : V, wordMatrixReal A w u v) * MR := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * MR := mul_le_mul_of_nonneg_right
            (by simp_rw [wordMatrixReal_apply]; exact_mod_cast hrr.sum_wordMatrix_le_one A hw u)
            hMR_pos.le
        _ = MR := one_mul MR
    obtain ⟨i₀, hi₀, v₀, hpos⟩ :=
      exists_initial_wordMatrix_pos_of_initialCylinder_nonempty A hw hne
    have hlower : mR ≤ (initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A := by
      have h1 : (1 : ℝ) ≤ wordMatrixReal A w i₀ v₀ := by
        rw [wordMatrixReal_apply]; exact_mod_cast hpos
      have hi₀_eq : initialVec A i₀ = 1 := by simp [initialVec_apply, hi₀]
      have hv₀_ge : mR ≤ rightPerronVec A v₀ := Finset.inf'_le _ (Finset.mem_univ v₀)
      have hiv : 1 ≤ (initialVec A ᵥ* wordMatrixReal A w) v₀ := by
        calc (1 : ℝ) ≤ initialVec A i₀ * wordMatrixReal A w i₀ v₀ := by
                rw [hi₀_eq, one_mul]; exact h1
          _ ≤ ∑ i : V, initialVec A i * wordMatrixReal A w i v₀ :=
                Finset.single_le_sum
                  (fun i _ ↦ mul_nonneg (initialVec_nonneg A i) (wordMatrixReal_nonneg A w i v₀))
                  (Finset.mem_univ i₀)
      have hterm : mR ≤ (initialVec A ᵥ* wordMatrixReal A w) v₀ * rightPerronVec A v₀ := by
        calc mR = 1 * mR := (one_mul mR).symm
          _ ≤ (initialVec A ᵥ* wordMatrixReal A w) v₀ * rightPerronVec A v₀ :=
                mul_le_mul hiv hv₀_ge hmR_pos.le (zero_le_one.trans hiv)
      exact hterm.trans (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (initialVec_nonneg A i) (wordMatrixReal_nonneg A w i j))
          (rightPerronVec_pos A hirr j).le) (Finset.mem_univ v₀))
    have hc_le : c * (SL * MR) ≤ mR / D :=
      (le_div_iff₀ (mul_pos hSL_pos hMR_pos)).mp (min_le_right _ _)
    have hpow_nn : 0 ≤ (perronEigenvalue A)⁻¹ ^ w.length :=
      pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _
    calc c * ((perronEigenvalue A)⁻¹ ^ w.length *
            ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A))
        = (perronEigenvalue A)⁻¹ ^ w.length *
            (c * ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A)) := by ring
      _ ≤ (perronEigenvalue A)⁻¹ ^ w.length * (c * (SL * MR)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupper hc_pos.le) hpow_nn
      _ ≤ (perronEigenvalue A)⁻¹ ^ w.length * (mR / D) := mul_le_mul_of_nonneg_left hc_le hpow_nn
      _ ≤ (perronEigenvalue A)⁻¹ ^ w.length *
          (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) / D) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlower hD_pos.le) hpow_nn

/-- When every state of an irreducible automaton `A` on a nonempty vertex set is initial
(`A.initial = Finset.univ`), `(parryMeasure A).comap (inclInitial A)` is absolutely continuous with
respect to `initialMeasure A`. -/
theorem absolutelyContinuous_comap_parryMeasure_initialMeasure_of_initial_eq_univ
    [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial = Finset.univ) :
    (parryMeasure A).comap (inclInitial A) ≪ initialMeasure A := by
  classical
  have hI_ne : A.initial.Nonempty := hI ▸ Finset.univ_nonempty
  let ML : ℝ := Finset.univ.sup' Finset.univ_nonempty (leftPerronVec A)
  let D : ℝ := initialVec A ⬝ᵥ rightPerronVec A
  have hML_pos : 0 < ML := (leftPerronVec_pos A hirr (Classical.arbitrary V)).trans_le
    (Finset.le_sup' _ (Finset.mem_univ _))
  have hD_pos : 0 < D := initialVec_dotProduct_rightPerronVec_pos A hirr hI_ne
  let c : ℝ := (ML * D)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hML_pos hD_pos)
  refine absolutelyContinuous_comap_parryMeasure_of_word_bound A hirr hI_ne hc_pos fun w _ ↦ ?_
  have hvec_le : (leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A ≤
      ML * ((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) := by
    simp only [dotProduct, Matrix.vecMul, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : leftPerronVec A i ≤ ML * initialVec A i := by
      rw [show initialVec A i = 1 by simp [initialVec_apply, hI], mul_one]
      exact Finset.le_sup' _ (Finset.mem_univ i)
    rw [show ML * (initialVec A i * wordMatrixReal A w i j * rightPerronVec A j) =
      (ML * initialVec A i) * wordMatrixReal A w i j * rightPerronVec A j by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi_le (wordMatrixReal_nonneg A w i j))
      (rightPerronVec_pos A hirr j).le
  have hrhs : (perronEigenvalue A)⁻¹ ^ w.length *
        (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) / D) =
      c * ((perronEigenvalue A)⁻¹ ^ w.length *
        (ML * ((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A))) := by
    dsimp only [c]; have := hML_pos.ne'; have := hD_pos.ne'; field_simp
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvec_le
    (pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _)) hc_pos.le

end TailAndEquivalence

/-! ### 4. Counterexamples for non-right-resolving singularity and untrimmed primitive languages -/

section Counterexamples

private def cxEdges : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3), (0, 2), (1, 3), (2, 0), (3, 1)}
private def cxOneEdges : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 3), (2, 0), (3, 1)}

private def cxAutomaton : LabeledAutomaton (Fin 4) where
  alphabet := {0, 1}; edges := cxEdges; initial := {0, 1}; terminal := Finset.univ
  label e := if e.1 ∈ cxOneEdges then ⟨1, by simp⟩ else ⟨0, by simp⟩

private def cxState (x : ℕ → ℤ) : ℕ → Fin 4
  | 0 => 0
  | k + 1 => if x k = 1 then (if cxState x k = 0 then 2 else 0) else cxState x k

private def vBlock : Bool → (Fin 4 → ℝ) | false => ![1, 1, 0, 0] | true => ![0, 0, 1, 1]
private theorem vBlock_nonneg (b : Bool) (i : Fin 4) : 0 ≤ vBlock b i := by
  cases b <;> fin_cases i <;> simp [vBlock]

private def blockMul : Bool → List ℤ → ℕ × Bool
  | b, [] => (0, b)
  | false, 0 :: ws => blockMul false ws
  | true, 0 :: ws => let r := blockMul true ws; (1 + r.1, r.2)
  | b, _ :: ws => blockMul (!b) ws

private theorem blockMul_fst_add_eq_count_zero :
    ∀ {w : List ℤ}, (∀ a ∈ w, a = 0 ∨ a = 1) →
      (blockMul false w).1 + (blockMul true w).1 = w.count 0
  | [], _ => rfl
  | a :: ws, hw => by
    have hws : ∀ x ∈ ws, x = 0 ∨ x = 1 := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    rcases hw a List.mem_cons_self with rfl | rfl
    · simp only [blockMul, List.count_cons_self]
      have := blockMul_fst_add_eq_count_zero hws; omega
    · change (blockMul true ws).1 + (blockMul false ws).1 = (1 :: ws).count 0
      rw [Nat.add_comm, blockMul_fst_add_eq_count_zero hws]; simp

private theorem vBlock_vecMul_letterMatrixReal_zero (b : Bool) :
    vBlock b ᵥ* letterMatrixReal cxAutomaton 0 = (if b then (2 : ℝ) else 1) • vBlock b := by
  ext j; cases b <;> fin_cases j <;>
    simp [vBlock, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      letterMatrixReal_apply, letterMatrix_apply, cxAutomaton, cxEdges, cxOneEdges] <;> norm_num
private theorem vBlock_vecMul_letterMatrixReal_one (b : Bool) :
    vBlock b ᵥ* letterMatrixReal cxAutomaton 1 = vBlock (!b) := by
  ext j; cases b <;> fin_cases j <;> simp [vBlock, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
    letterMatrixReal_apply, letterMatrix_apply, cxAutomaton, cxEdges, cxOneEdges]

private theorem vBlock_vecMul_wordMatrixReal :
    ∀ (b : Bool) {w : List ℤ}, (∀ a ∈ w, a = 0 ∨ a = 1) →
      vBlock b ᵥ* wordMatrixReal cxAutomaton w =
        ((2 : ℝ) ^ (blockMul b w).1) • vBlock (blockMul b w).2
  | b, [], _ => by simp [blockMul]
  | b, a :: ws, hw => by
    have hws : ∀ x ∈ ws, x = 0 ∨ x = 1 := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    rw [wordMatrixReal_cons, ← Matrix.vecMul_vecMul]
    rcases hw a List.mem_cons_self with rfl | rfl
    · rw [vBlock_vecMul_letterMatrixReal_zero, Matrix.smul_vecMul,
        vBlock_vecMul_wordMatrixReal b hws, smul_smul]
      cases b <;> simp [blockMul, pow_add, pow_one]
    · rw [vBlock_vecMul_letterMatrixReal_one]
      rw [show blockMul b (1 :: ws) = blockMul (!b) ws by cases b <;> rfl]
      exact vBlock_vecMul_wordMatrixReal (!b) hws

private def binWords : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n + 1 => (binWords n).image (0 :: ·) ∪ (binWords n).image (1 :: ·)
private theorem disjoint_image_binWords (n : ℕ) :
    Disjoint ((binWords n).image (0 :: ·)) ((binWords n).image (1 :: ·)) := by
  refine Finset.disjoint_left.mpr fun u hu₀ hu₁ ↦ ?_
  obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hu₀
  obtain ⟨w₁, _, h⟩ := Finset.mem_image.mp hu₁; simp at h

private theorem length_and_mem_of_mem_binWords :
    ∀ {n : ℕ} {w : List ℤ}, w ∈ binWords n → w.length = n ∧ ∀ a ∈ w, a = 0 ∨ a = 1
  | 0, w, hw => by rw [binWords, Finset.mem_singleton] at hw; subst hw; simp
  | n + 1, w, hw => by
    rw [binWords, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
      obtain ⟨hlen, halph⟩ := length_and_mem_of_mem_binWords hu
    · exact ⟨by simp [hlen], fun a ha ↦ (List.mem_cons.mp ha).elim Or.inl (halph a)⟩
    · exact ⟨by simp [hlen], fun a ha ↦ (List.mem_cons.mp ha).elim Or.inr (halph a)⟩

private theorem sum_sqrt_two_pow_count_zero_binWords (n : ℕ) :
    (∑ w ∈ binWords n, (Real.sqrt 2) ^ (w.count 0)) = (1 + Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp [binWords]
  | succ n ih =>
    rw [binWords, Finset.sum_union (disjoint_image_binWords n),
      Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h)]
    have h0 : ∀ w : List ℤ, (Real.sqrt 2) ^ ((0 :: w).count 0) =
        Real.sqrt 2 * (Real.sqrt 2) ^ (w.count 0) := fun _ ↦ by rw [List.count_cons_self, pow_succ']
    have h1 : ∀ w : List ℤ, (Real.sqrt 2) ^ ((1 :: w).count 0) =
        (Real.sqrt 2) ^ (w.count 0) := fun _ ↦ by simp
    simp_rw [h0, h1, ← Finset.mul_sum, ih, pow_succ']; ring

private theorem sum_wordMatrixReal_binWords (n : ℕ) :
    (∑ w ∈ binWords n, wordMatrixReal cxAutomaton w) = transitionMatrixReal cxAutomaton ^ n := by
  induction n with
  | zero => simp [binWords]
  | succ n ih =>
    rw [binWords, Finset.sum_union (disjoint_image_binWords n),
      Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h)]
    simp_rw [wordMatrixReal_cons, ← Finset.mul_sum, ih]
    have hM : transitionMatrixReal cxAutomaton =
        letterMatrixReal cxAutomaton 0 + letterMatrixReal cxAutomaton 1 := by
      rw [transitionMatrixReal_def]; simp [cxAutomaton]
    rw [pow_succ', hM, add_mul]

/-- There exists a `4`-state primitive automaton `A` over `{0, 1}` with nonempty initial and
terminal state sets for which `(parryMeasure A).comap (inclInitial A)` is not absolutely continuous
with respect to `initialMeasure A`. -/
theorem exists_primitive_not_absolutelyContinuous_comap_parryMeasure_initialMeasure :
    ∃ A : LabeledAutomaton (Fin 4),
      (transitionMatrixReal A).IsPrimitive ∧ A.initial.Nonempty ∧ A.terminal.Nonempty ∧
        ¬ ((parryMeasure A).comap (inclInitial A) ≪ initialMeasure A) := by
  let A := cxAutomaton
  have hM3_pos : ∀ i j : Fin 4, 0 < (transitionMatrixReal A ^ 3) i j := fun i j ↦ by
    rw [transitionMatrixReal_pow_apply, Nat.cast_pos,
      show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_one]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, transitionMatrix_apply, A, cxAutomaton, cxEdges]
  have hprim : (transitionMatrixReal A).IsPrimitive :=
    ⟨transitionMatrixReal_nonneg A, 3, by norm_num, hM3_pos⟩
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  have hI : A.initial.Nonempty := ⟨0, by simp [A, cxAutomaton]⟩
  refine ⟨A, hprim, hI, ⟨0, by simp [A, cxAutomaton]⟩, ?_⟩
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt_one : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith
  have hφ_gt_one : 1 < φ := by dsimp [φ]; linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  let vP : Fin 4 → ℝ := ![1, 1, φ, φ]
  have hvP_pos : ∀ i : Fin 4, 0 < vP i := fun i ↦ by fin_cases i <;> simp [vP, hφ_pos]
  have hMvP : transitionMatrixReal A *ᵥ vP = (φ ^ 2) • vP := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      transitionMatrixReal_apply, transitionMatrix_apply, A, cxAutomaton, cxEdges, vP] <;>
      nlinarith [hφ_sq]
  have hpow_vP : ∀ k : ℕ, transitionMatrixReal A ^ k *ᵥ vP = (φ ^ 2) ^ k • vP := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (transitionMatrixReal A), ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMvP,
        smul_smul, pow_succ' (φ ^ 2), mul_comm]
  let Z : ℝ := vP ⬝ᵥ vP
  have hZ_eq : Z = 2 + 2 * φ ^ 2 := by simp [Z, vP, dotProduct, Fin.sum_univ_succ]; ring
  have hZ_pos : 0 < Z := by rw [hZ_eq]; positivity
  let uP : Fin 4 → ℝ := Z⁻¹ • vP
  have hMuP : uP ᵥ* transitionMatrixReal A = (φ ^ 2) • uP := by
    have hsymm : (transitionMatrixReal A)ᵀ = transitionMatrixReal A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.transpose_apply, transitionMatrixReal_apply, transitionMatrix_apply,
          A, cxAutomaton, cxEdges]
    rw [← Matrix.mulVec_transpose, hsymm]; dsimp only [uP]
    rw [Matrix.mulVec_smul, hMvP, smul_comm]
  have huvP : uP ⬝ᵥ vP = 1 := by
    dsimp only [uP]; rw [smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ hZ_pos.ne'
  obtain ⟨hlam_eq, _, _, _⟩ := eq_perronEigenvalue_of_mulVec_pos A hirr hvP_pos hMvP
  have hfull_init : ∀ x : ℕ → ℤ, (∀ k, x k ∈ ({0, 1} : Finset ℤ)) → x ∈ initialShift A := by
    intro x hx
    have hst02 : ∀ k, cxState x k = 0 ∨ cxState x k = 2 := fun k ↦ by
      induction k with
      | zero => exact Or.inl rfl
      | succ m ih => simp only [cxState]; split_ifs <;> simp_all
    have hedge : ∀ k, (cxState x k, cxState x (k + 1)) ∈ A.edges := fun k ↦ by
      rcases hst02 k with hst | hst <;> by_cases hxk : x k = 1 <;>
        simp [cxState, hst, hxk, A, cxAutomaton, cxEdges]
    let e : ℕ → A.edges := fun k ↦ ⟨(cxState x k, cxState x (k + 1)), hedge k⟩
    refine (mem_initialShift_iff A).mpr
      ⟨e, by simp [e, cxState, A, cxAutomaton], fun _ ↦ rfl, fun k ↦ ?_⟩
    rcases (by simpa using hx k : x k = 0 ∨ x k = 1) with hxk | hxk <;>
      rcases hst02 k with hst | hst <;> simp [e, cxState, hxk, hst, A, cxAutomaton, cxOneEdges]
  have hsurj_incl : Function.Surjective (inclInitial A) := fun y ↦
    ⟨⟨y.1, hfull_init y.1 fun k ↦
        by simpa [A, cxAutomaton] using mem_alphabet_of_mem_oneSidedShift A y.2 k⟩,
      Subtype.ext (coe_inclInitial A _)⟩
  let ν : Measure (initialShift A) := (parryMeasure A).comap (inclInitial A)
  have _ : IsProbabilityMeasure (initialMeasure A) := isProbabilityMeasure_initialMeasure A hirr hI
  have _ : IsProbabilityMeasure (parryMeasure A) := isProbabilityMeasure_parryMeasure A hirr
  have _ : IsFiniteMeasure ν := ⟨by
    rw [(measurableEmbedding_inclInitial A).comap_apply]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top (parryMeasure A) univ)⟩
  let S : ℕ → Finset (List ℤ) := fun n ↦
    (binWords n).filter fun w ↦ (blockMul false w).1 ≤ (blockMul true w).1
  let T : ℕ → Finset (List ℤ) := fun n ↦
    (binWords n).filter fun w ↦ ¬ ((blockMul false w).1 ≤ (blockMul true w).1)
  let E : ℕ → Set (initialShift A) := fun n ↦ ⋃ w ∈ S n, initialCylinder A w
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (S n).measurableSet_biUnion fun w _ ↦ measurableSet_initialCylinder A w
  have hdisj_bin : ∀ (n : ℕ) {F : Finset (List ℤ)}, F ⊆ binWords n →
      PairwiseDisjoint (↑F : Set (List ℤ)) (initialCylinder A) := fun n _ hF w₁ hw₁ w₂ hw₂ hne ↦
    disjoint_initialCylinder_of_ne A
      ((length_and_mem_of_mem_binWords (hF hw₁)).1.trans
        (length_and_mem_of_mem_binWords (hF hw₂)).1.symm) hne
  let r : ℝ := (1 + Real.sqrt 2) / φ ^ 2
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt_one : r < 1 := by
    have hsq_lt : (2 * Real.sqrt 2) ^ 2 < (1 + Real.sqrt 5) ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), hsqrt5_gt_one]
    have h2sqrt2 : 2 * Real.sqrt 2 < 1 + Real.sqrt 5 := by
      nlinarith [Real.sqrt_nonneg 2, hsqrt5_pos]
    exact (div_lt_one (pow_pos hφ_pos 2)).mpr (by rw [hφ_sq]; dsimp [φ]; linarith)
  have hvBlock_dot_le : ∀ b : Bool, vBlock b ⬝ᵥ vP ≤ 2 * φ := fun b ↦ by
    cases b <;> simp [vBlock, vP, dotProduct, Fin.sum_univ_succ] <;> linarith [hφ_gt_one]
  have hinit_eq_vBlock : initialVec A = vBlock false := by
    ext i; fin_cases i <;> simp [initialVec_apply, vBlock, A, cxAutomaton]
  have hinit_dot : initialVec A ⬝ᵥ vP = 2 := by
    rw [hinit_eq_vBlock]; simp [vBlock, vP, dotProduct, Fin.sum_univ_succ]; norm_num
  have hpow2_le_sqrt : ∀ {k c : ℕ}, 2 * k ≤ c → (2 : ℝ) ^ k ≤ (Real.sqrt 2) ^ c :=
    fun {k c} hkc ↦ by
      rw [show (2 : ℝ) ^ k = (Real.sqrt 2) ^ (2 * k) by rw [pow_mul, Real.sq_sqrt (by norm_num)]]
      exact pow_le_pow_right₀
        (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)) hkc
  have hmul_pow_eq_r : ∀ n : ℕ, (φ ^ 2)⁻¹ ^ n * (1 + Real.sqrt 2) ^ n = r ^ n := fun n ↦ by
    rw [← mul_pow]; congr 1; dsimp [r]; ring
  have hsum_block_le : ∀ (b : Bool) (n : ℕ) {F : Finset (List ℤ)}, F ⊆ binWords n →
      (∀ w ∈ F, 2 * (blockMul b w).1 ≤ w.count 0) →
      ∑ w ∈ F, (φ ^ 2)⁻¹ ^ n * ((vBlock b ᵥ* wordMatrixReal A w) ⬝ᵥ vP) ≤ 2 * φ * r ^ n :=
    fun b n F hF hhalf ↦ by
      calc
        ∑ w ∈ F, (φ ^ 2)⁻¹ ^ n * ((vBlock b ᵥ* wordMatrixReal A w) ⬝ᵥ vP)
            ≤ ∑ w ∈ F, (2 * φ) * ((φ ^ 2)⁻¹ ^ n * (Real.sqrt 2) ^ (w.count 0)) := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              obtain ⟨_, halph⟩ := length_and_mem_of_mem_binWords (hF hw)
              rw [vBlock_vecMul_wordMatrixReal b halph, smul_dotProduct, smul_eq_mul]
              have hdot := hvBlock_dot_le (blockMul b w).2
              have hp2 := hpow2_le_sqrt (hhalf w hw)
              calc
                (φ ^ 2)⁻¹ ^ n * ((2 : ℝ) ^ (blockMul b w).1 * (vBlock (blockMul b w).2 ⬝ᵥ vP))
                    ≤ (φ ^ 2)⁻¹ ^ n * ((Real.sqrt 2) ^ (w.count 0) * (2 * φ)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul hp2 hdot (Finset.sum_nonneg fun i _ ↦
                            mul_nonneg (vBlock_nonneg _ i) (hvP_pos i).le) (by positivity))
                        (by positivity)
                _ = (2 * φ) * ((φ ^ 2)⁻¹ ^ n * (Real.sqrt 2) ^ (w.count 0)) := by ring
        _ ≤ ∑ w ∈ binWords n, (2 * φ) * ((φ ^ 2)⁻¹ ^ n * (Real.sqrt 2) ^ (w.count 0)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ ↦ by positivity
        _ = (2 * φ) * ((φ ^ 2)⁻¹ ^ n * ∑ w ∈ binWords n, (Real.sqrt 2) ^ (w.count 0)) := by
              simp_rw [← Finset.mul_sum]
        _ = 2 * φ * r ^ n := by
              rw [sum_sqrt_two_pow_count_zero_binWords n, hmul_pow_eq_r n]
  have hinit_En_le : ∀ n : ℕ, (initialMeasure A).real (E n) ≤ φ * r ^ n := fun n ↦ by
    rw [measureReal_biUnion_finset (hdisj_bin n (Finset.filter_subset _ _))
      (fun w _ ↦ measurableSet_initialCylinder A w)]
    have hcongr : ∑ w ∈ S n, (initialMeasure A).real (initialCylinder A w) =
        (∑ w ∈ S n, (φ ^ 2)⁻¹ ^ n * ((vBlock false ᵥ* wordMatrixReal A w) ⬝ᵥ vP)) / 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [initialMeasure_real_initialCylinder A hirr hI w, ← hlam_eq,
        (length_and_mem_of_mem_binWords (Finset.mem_filter.mp hw).1).1,
        ← vecMul_div_dotProduct_eq_of_right_eigenvec A hirr hvP_pos hMvP,
        hinit_dot, hinit_eq_vBlock, mul_div_assoc]
    have hle := hsum_block_le false n (F := S n) (Finset.filter_subset _ _) fun w hw ↦ by
      obtain ⟨hw_bin, hw_le⟩ := Finset.mem_filter.mp hw
      have := blockMul_fst_add_eq_count_zero (length_and_mem_of_mem_binWords hw_bin).2; omega
    rw [hcongr]; linarith
  have htsum_init_ne_top : (∑' n : ℕ, initialMeasure A (E n)) ≠ ∞ := by
    have hsum_real : Summable fun n : ℕ ↦ φ * r ^ n :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left φ
    have hle_tsum : (∑' n : ℕ, initialMeasure A (E n)) ≤
        ∑' n : ℕ, ENNReal.ofReal (φ * r ^ n) := by
      gcongr with n
      rw [← ENNReal.ofReal_toReal (measure_ne_top (initialMeasure A) (E n))]
      exact ENNReal.ofReal_le_ofReal (hinit_En_le n)
    refine ne_top_of_le_ne_top ?_ hle_tsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  have hlimsup_init_zero : initialMeasure A (Filter.limsup E atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero htsum_init_ne_top
  let wTrue : List ℤ → ℝ := fun w ↦
    (φ ^ 2)⁻¹ ^ w.length * (((vBlock true ᵥ* wordMatrixReal A w) ⬝ᵥ vP) / (2 * φ))
  have hvTrue_dot : vBlock true ⬝ᵥ vP = 2 * φ := by
    simp [vBlock, vP, dotProduct, Fin.sum_univ_succ]; ring
  have hsum_wTrue_all : ∀ n : ℕ, ∑ w ∈ binWords n, wTrue w = 1 := fun n ↦ by
    have hlen_congr : ∑ w ∈ binWords n, wTrue w =
        (φ ^ 2)⁻¹ ^ n *
          (((vBlock true ᵥ* ∑ w ∈ binWords n, wordMatrixReal A w) ⬝ᵥ vP) / (2 * φ)) := by
      rw [Matrix.vecMul_sum, sum_dotProduct, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      dsimp only [wTrue]; rw [(length_and_mem_of_mem_binWords hw).1]
    rw [hlen_congr, sum_wordMatrixReal_binWords n, ← Matrix.dotProduct_mulVec,
      hpow_vP n, dotProduct_smul, smul_eq_mul, hvTrue_dot, inv_pow]
    have : (φ ^ 2) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero 2 hφ_pos.ne')
    have : 2 * φ ≠ 0 := by positivity
    field_simp
  have hsum_wTrue_T : ∀ n : ℕ, ∑ w ∈ T n, wTrue w ≤ r ^ n := fun n ↦ by
    have hcongr : ∑ w ∈ T n, wTrue w =
        (∑ w ∈ T n, (φ ^ 2)⁻¹ ^ n * ((vBlock true ᵥ* wordMatrixReal A w) ⬝ᵥ vP)) / (2 * φ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      dsimp only [wTrue]
      rw [(length_and_mem_of_mem_binWords (Finset.mem_filter.mp hw).1).1, mul_div_assoc]
    have hle := hsum_block_le true n (F := T n) (Finset.filter_subset _ _) fun w hw ↦ by
      obtain ⟨hw_bin, hw_gt⟩ := Finset.mem_filter.mp hw
      have := blockMul_fst_add_eq_count_zero (length_and_mem_of_mem_binWords hw_bin).2; omega
    rw [hcongr, div_le_iff₀ (by positivity)]; linarith
  have hsum_wTrue_S : ∀ n : ℕ, 1 - r ^ n ≤ ∑ w ∈ S n, wTrue w := fun n ↦ by
    have := Finset.sum_filter_add_sum_filter_not (binWords n)
      (fun w ↦ (blockMul false w).1 ≤ (blockMul true w).1) wTrue
    linarith [hsum_wTrue_all n, hsum_wTrue_T n]
  have hparry_ge_wTrue : ∀ w : List ℤ,
      (Z⁻¹ * (2 * φ ^ 2)) * wTrue w ≤ (parryMeasure A).real (oneSidedCylinder A w) := fun w ↦ by
    rw [parryMeasure_real_oneSidedCylinder A hirr w, ← hlam_eq,
      ← vecMul_dotProduct_eq_of_perron_pair A hirr hvP_pos hMvP hMuP huvP]
    have huP_decomp : uP = Z⁻¹ • vBlock false + (Z⁻¹ * φ) • vBlock true := by
      ext i; fin_cases i <;> simp [uP, vP, vBlock]
    have hvFalse_nn : 0 ≤ (vBlock false ᵥ* wordMatrixReal A w) ⬝ᵥ vP := by
      dsimp only [dotProduct, Matrix.vecMul]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (vBlock_nonneg false i) (wordMatrixReal_nonneg A w i j)) (hvP_pos j).le
    rw [huP_decomp, Matrix.add_vecMul, add_dotProduct, Matrix.smul_vecMul, smul_dotProduct,
      Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 : (Z⁻¹ * (2 * φ ^ 2)) * wTrue w =
        (φ ^ 2)⁻¹ ^ w.length * ((Z⁻¹ * φ) * ((vBlock true ᵥ* wordMatrixReal A w) ⬝ᵥ vP)) := by
      dsimp only [wTrue]; have : 2 * φ ≠ 0 := by positivity
      field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (pow_nonneg hφ_pos.le 2)) _)
    linarith [mul_nonneg (inv_nonneg.mpr hZ_pos.le) hvFalse_nn]
  let c₀ : ℝ := (Z⁻¹ * (2 * φ ^ 2)) * (1 - r)
  have hc₀_pos : 0 < c₀ := mul_pos (by positivity) (sub_pos.mpr hr_lt_one)
  have hν_En_ge : ∀ n ≥ 1, ENNReal.ofReal c₀ ≤ ν (E n) := fun n hn ↦ by
    have hreal : c₀ ≤ ν.real (E n) := by
      rw [Measure.real, (measurableEmbedding_inclInitial A).comap_apply, ← Measure.real]
      have himg : inclInitial A '' E n = ⋃ w ∈ S n, oneSidedCylinder A w := by
        simp only [E, image_iUnion, ← preimage_inclInitial_oneSidedCylinder,
          hsurj_incl.image_preimage]
      have hdisj_one : PairwiseDisjoint (↑(S n) : Set (List ℤ)) (oneSidedCylinder A) :=
        fun w₁ hw₁ w₂ hw₂ hne ↦ disjoint_oneSidedCylinder_of_ne A
          ((length_and_mem_of_mem_binWords (Finset.mem_filter.mp hw₁).1).1.trans
            (length_and_mem_of_mem_binWords (Finset.mem_filter.mp hw₂).1).1.symm) hne
      rw [himg, measureReal_biUnion_finset hdisj_one (fun w _ ↦ measurableSet_oneSidedCylinder A w)]
      have hr_pow_le : r ^ n ≤ r := by simpa using pow_le_pow_of_le_one hr_nonneg hr_lt_one.le hn
      calc c₀ ≤ (Z⁻¹ * (2 * φ ^ 2)) * (1 - r ^ n) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (Z⁻¹ * (2 * φ ^ 2)) * ∑ w ∈ S n, wTrue w :=
            mul_le_mul_of_nonneg_left (hsum_wTrue_S n) (by positivity)
        _ = ∑ w ∈ S n, (Z⁻¹ * (2 * φ ^ 2)) * wTrue w := Finset.mul_sum _ _ _
        _ ≤ ∑ w ∈ S n, (parryMeasure A).real (oneSidedCylinder A w) :=
            Finset.sum_le_sum fun w _ ↦ hparry_ge_wTrue w
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (E n))]; exact ENNReal.ofReal_le_ofReal hreal
  have hlimsup_ν_pos : 0 < ν (Filter.limsup E atTop) := by
    let U : ℕ → Set (initialShift A) := fun N ↦ ⋃ n ≥ N, E n
    have hU_anti : Antitone U := fun N₁ N₂ hle x hx ↦ by
      simp only [U, mem_iUnion] at hx ⊢; obtain ⟨n, hn, hxn⟩ := hx; exact ⟨n, hle.trans hn, hxn⟩
    have hU_meas : ∀ N, NullMeasurableSet (U N) ν := fun N ↦
      (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE_meas n).nullMeasurableSet
    have hlimsup_eq : Filter.limsup E atTop = ⋂ N, U N := by
      rw [limsup_eq_iInf_iSup_of_nat]; simp only [U, iInf_eq_iInter, iSup_eq_iUnion]
    rw [hlimsup_eq, hU_anti.measure_iInter hU_meas ⟨0, measure_ne_top ν (U 0)⟩]
    refine (ENNReal.ofReal_pos.mpr hc₀_pos).trans_le (le_iInf fun N ↦ ?_)
    exact (hν_En_ge (max N 1) (le_max_right N 1)).trans
      (measure_mono (subset_iUnion₂ (s := fun n _ ↦ E n) (max N 1) (le_max_left N 1)))
  exact fun hac ↦ hlimsup_ν_pos.ne' (hac hlimsup_init_zero)

/-- Without trimming unreachable or non-coaccessible states, `recognizedLanguage A` can be a
primitive language over `A.alphabet` even when `transitionMatrixReal A` is not irreducible. -/
theorem exists_isPrimitiveLanguage_not_isIrreducible_transitionMatrixReal :
    ∃ A : LabeledAutomaton (Fin 2),
      A.initial.Nonempty ∧ A.terminal.Nonempty ∧
        IsPrimitiveLanguage A.alphabet (recognizedLanguage A) ∧
        ¬ (transitionMatrixReal A).IsIrreducible := by
  let A : LabeledAutomaton (Fin 2) :=
    { alphabet := {0}, edges := {(0, 0), (1, 1)}, label := fun _ ↦ ⟨0, by simp⟩,
      initial := {0}, terminal := {0} }
  have hlang : recognizedLanguage A = {w : List ℤ | ∀ a ∈ w, a = 0} := by
    ext w; refine ⟨fun hw a ha ↦ by simpa [A] using mem_alphabet_of_mem_recognizedLanguage A hw ha,
      fun hw ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hw
    rcases eq_or_ne w [] with rfl | hw_ne
    · exact nil_mem_recognizedLanguage A
    · have hn : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
      let e₀ : A.edges := ⟨(0, 0), by simp [A]⟩
      let p : List A.edges := List.replicate w.length e₀
      have hp_ne : p ≠ [] := by simp [p, hw_ne]
      have hp_ch : IsEdgeChain A p := (isEdgeChain_iff_getElem A).mpr fun i hi ↦ by simp [p, e₀]
      have hacc : IsAcceptingWalk A p := (isAcceptingWalk_iff A).mpr
        ⟨hp_ne, hp_ch, by rw [List.head_eq_getElem]; simp [p, e₀, A],
          by rw [List.getLast_eq_getElem]; simp [p, e₀, A]⟩
      have hword : walkWord A p = w := List.ext_getElem (by simp [p]) fun i _ hi₂ ↦ by
        rw [getElem_walkWord]; simp only [A]; exact (hw w[i] (List.getElem_mem hi₂)).symm
      change w ∈ recognizedLanguage A
      rw [mem_recognizedLanguage_iff, mem_recognizedWordsOfLen_iff A hn]
      exact ⟨p, by simp [p], hacc, hword⟩
  refine ⟨A, ⟨0, by simp [A]⟩, ⟨0, by simp [A]⟩, ?_, ?_⟩
  · rw [isPrimitiveLanguage_iff, hlang]
    refine ⟨fun w hw a ha ↦ by simp [A, hw a ha], 0, fun w₁ hw₁ w₂ hw₂ n _ ↦
      ⟨List.replicate n 0, List.length_replicate,
        fun a ha ↦ by simp [A, List.eq_of_mem_replicate ha], ?_⟩⟩
    rw [Set.mem_ofPred_eq]; intro a ha; simp only [List.mem_append] at ha
    rcases ha with (ha₁ | ha_mid) | ha₂
    · exact hw₁ a ha₁
    · exact List.eq_of_mem_replicate ha_mid
    · exact hw₂ a ha₂
  · have hM_one : transitionMatrixReal A = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [transitionMatrixReal_apply, transitionMatrix_apply, A]
    rw [Matrix.isIrreducible_iff_exists_pow_pos (transitionMatrixReal_nonneg A)]
    push Not; refine ⟨0, 1, fun k _ ↦ ?_⟩; rw [hM_one, one_pow]; simp

end Counterexamples

end Papers.arxiv_1908_09023
