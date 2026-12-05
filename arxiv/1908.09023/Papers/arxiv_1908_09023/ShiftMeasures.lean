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

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_1908_09023.AutomataShifts
public import Papers.arxiv_1908_09023.PerronWeighted
public import Papers.arxiv_1908_09023.SoficShifts

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# Canonical Shift Measures, Parry Measures, and Cylinder Formulas on Sofic Shifts

This module formalizes the canonical initial shift measure $\mu_I^+$ on $\mathcal{K}_I^+$, the
one-sided Parry measure $\mu^+$ on $\mathcal{K}^+$, and the two-sided Parry measure $\mu$ on
$\mathcal{K}$ associated with a finite edge-labelled automaton over an integer alphabet, together
with their Kolmogorov projective-limit construction, shift invariance, factor relation, exact
single-block and separated two-block Perron–Frobenius word-cylinder formulas, and asymptotic
prefix-counting ratio limits in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1908_09023.initialMeasure`,
  `Papers.arxiv_1908_09023.parryMeasure`,
  `Papers.arxiv_1908_09023.twoSidedParryMeasure`: canonical Borel probability measures on
  `initialShift A`, `oneSidedShift A`, and `twoSidedShift A`.
* `Papers.arxiv_1908_09023.measurePreserving_shiftPlus`,
  `Papers.arxiv_1908_09023.measurePreserving_shiftTwoSided`,
  `Papers.arxiv_1908_09023.measurePreserving_projPlus`: shift invariance and projection factor
  identities.
* `Papers.arxiv_1908_09023.initialMeasure_initialCylinder`,
  `Papers.arxiv_1908_09023.parryMeasure_oneSidedCylinder`,
  `Papers.arxiv_1908_09023.twoSidedParryMeasure_twoSidedCylinder`,
  `Papers.arxiv_1908_09023.twoSidedParryMeasure_inter_shift_twoSidedCylinder`,
  `Papers.arxiv_1908_09023.parryMeasure_inter_shift_oneSidedCylinder` (and `.real` forms): exact
  single-block and separated two-block Perron–Frobenius cylinder formulas.
* `Papers.arxiv_1908_09023.tendsto_acceptingPrefixWalk_ratio_initialMeasure`,
  `Papers.arxiv_1908_09023.IsDeterministicAutomaton.tendsto_recognizedFinsetOfLen_initialMeasure`,
  `Papers.arxiv_1908_09023.exists_primitive_card_recognizedFinsetOfLen_ne_acceptingWalks`:
  asymptotic prefix-counting ratio formulas and non-deterministic counterexample.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 3 (`Sofic.tex`, lines 250–376, Equations (5), (9), (10), and (11)).

## Formalization Notes

* In Section 3 (`Sofic.tex`, lines 261–317, Equations (5) and (9)), identifying
  $\lim_{n \to \infty} \#([\varepsilon_1, \dots, \varepsilon_k] \cap \mathcal{L}_n) /
  \#\mathcal{L}_n$ with $\mu_I^+([\varepsilon_1, \dots, \varepsilon_k])$ requires distinct
  accepting paths to trace distinct words (e.g., `IsDeterministicAutomaton A`); without determinism,
  a `3`-state primitive automaton over $\{0, 1\}$ gives ratio $1/2 \neq 2/3 = \mu_I^+([0])$
  (`exists_primitive_card_recognizedFinsetOfLen_ne_acceptingWalks`).
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix Topology symmDiff

namespace Papers.arxiv_1908_09023

/-! ### 1. Kolmogorov projective limits and finite-state Markov shift measures -/

section KolmogorovAndMarkov

private theorem exists_isProjectiveLimit_of_finite {ι : Type*} {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
    {P : ∀ J : Finset ι, Measure (∀ j : J, α j)} (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, α i), IsProjectiveLimit μ P := by
  let _ : ∀ i, TopologicalSpace (α i) := fun _ ↦ ⊥
  have _ : ∀ i, DiscreteTopology (α i) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ i, CompactSpace (α i) := fun _ ↦ Finite.compactSpace
  have hcl : ∀ {s : Set (∀ i, α i)}, s ∈ measurableCylinders α → IsClopen s := fun hs ↦ by
    obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders _).mp hs
    exact (isClopen_discrete S).preimage (continuous_pi fun j ↦ continuous_apply j.1)
  have hsub : (projectiveFamilyContent hP).IsSigmaSubadditive := fun f hf hU ↦ by
    obtain ⟨t, ht⟩ := (hcl hU).isClosed.isCompact.elim_finite_subcover f
      (fun n ↦ (hcl (hf n)).isOpen) subset_rfl
    exact (projectiveFamilyContent_mono hP hU
      (isSetRing_measurableCylinders.biUnion_mem t fun n _ ↦ hf n) ht).trans
      ((addContent_biUnion_le isSetRing_measurableCylinders fun n _ ↦ hf n).trans (sum_le_tsum t))
  refine ⟨(projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le hsub, fun I ↦ Measure.ext fun S hS ↦ ?_⟩
  have hm : Measurable (I.restrict : (∀ i, α i) → ∀ j : I, α j) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [Measure.map_apply hm hS, ← cylinder, (projectiveFamilyContent hP).measure_eq
    isSetSemiring_measurableCylinders generateFrom_measurableCylinders.symm hsub
    (cylinder_mem_measurableCylinders I S hS), projectiveFamilyContent_cylinder hP hS]

private noncomputable def finiteWeightMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    (w : X → ℝ) : Measure X := ∑ x : X, ENNReal.ofReal (w x) • Measure.dirac x

private theorem finiteWeightMeasure_apply_of_nonneg {X : Type*} [Fintype X] [MeasurableSpace X]
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {S : Set X} (hS : MeasurableSet S) :
    finiteWeightMeasure w S = ENNReal.ofReal (∑ x : X, S.indicator w x) := by
  classical
  rw [finiteWeightMeasure, ← Measure.sum_fintype, Measure.sum_apply _ hS, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Set.indicator_nonneg (fun y _ ↦ hw y) x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' x hS, smul_eq_mul]; by_cases hx : x ∈ S <;> simp [hx]

private theorem map_finiteWeightMeasure_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    {wX : X → ℝ} {wY : Y → ℝ} (hwX : ∀ x, 0 ≤ wX x) (g : X → Y)
    (hsum : ∀ [DecidableEq Y] (y : Y), (∑ x : X, if g x = y then wX x else 0) = wY y) :
    (finiteWeightMeasure wX).map g = finiteWeightMeasure wY := by
  classical
  have hg : Measurable g := measurable_of_finite g
  refine Measure.ext fun T hT ↦ ?_
  have hwY : ∀ y, 0 ≤ wY y := fun y ↦ by
    rw [← hsum y]; exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hwX x; exact le_rfl]
  rw [Measure.map_apply hg hT, finiteWeightMeasure_apply_of_nonneg hwX (hg hT),
    finiteWeightMeasure_apply_of_nonneg hwY hT]
  congr 1
  have hpt : ∀ x : X, (g ⁻¹' T).indicator wX x =
      ∑ y : Y, T.indicator (fun y ↦ if g x = y then wX x else 0) y := fun x ↦ by
    by_cases hx : g x ∈ T
    · have hx' : x ∈ g ⁻¹' T := hx; rw [Set.indicator_of_mem hx']
      have h1 : (∑ y : Y, T.indicator (fun y ↦ if g x = y then wX x else 0) y) =
          ∑ y : Y, if g x = y then (if y ∈ T then wX x else 0) else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ T <;> simp [hy]
      rw [h1]; simp [hx]
    · have hx' : x ∉ g ⁻¹' T := hx; rw [Set.indicator_of_notMem hx']
      symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y ∈ T
      · have hne : g x ≠ y := fun h ↦ hx (h ▸ hy); simp [hy, hne]
      · simp [hy]
  simp_rw [hpt]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; by_cases hy : y ∈ T <;> simp [hy, hsum]

private theorem ofReal_sum_indicator_eq_zero {X : Type*} [Fintype X] {S : Set X} {w : X → ℝ}
    (h : ∀ x ∈ S, w x = 0) : ENNReal.ofReal (∑ x : X, S.indicator w x) = 0 := by
  rw [Finset.sum_eq_zero fun x _ ↦ by
    by_cases hx : x ∈ S <;>
      [rw [Set.indicator_of_mem hx, h x hx]; exact Set.indicator_of_notMem hx _],
    ENNReal.ofReal_zero]

private def chainWeight {E : Type*} (p : E → ℝ) (K : Matrix E E ℝ) (m : ℕ)
    (f : Fin (m + 1) → E) : ℝ := p (f 0) * ∏ i : Fin m, K (f i.castSucc) (f i.succ)

private theorem chainWeight_nonneg {E : Type*} {p : E → ℝ} {K : Matrix E E ℝ}
    (hp : ∀ e, 0 ≤ p e) (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (m : ℕ) (f : Fin (m + 1) → E) :
    0 ≤ chainWeight p K m f := mul_nonneg (hp _) (Finset.prod_nonneg fun _ _ ↦ hK _ _)

private theorem chainWeight_snoc {E : Type*} (p : E → ℝ) (K : Matrix E E ℝ) (m : ℕ)
    (q : Fin (m + 1) → E) (e : E) :
    chainWeight p K (m + 1) (Fin.snoc q e) = chainWeight p K m q * K (q (Fin.last m)) e := by
  dsimp only [chainWeight]; rw [Fin.snoc_apply_zero, Fin.prod_univ_castSucc, ← mul_assoc]
  congr 1
  · congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

section FixedAlphabet

variable {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
  {p : E → ℝ} {K : Matrix E E ℝ}

private noncomputable abbrev chainMeas (p : E → ℝ) (K : Matrix E E ℝ) (m : ℕ) :
    Measure (Fin (m + 1) → E) := finiteWeightMeasure (chainWeight p K m)

private theorem map_init_chainMeas (hp : ∀ e, 0 ≤ p e) (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂)
    (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) (m : ℕ) :
    (chainMeas p K (m + 1)).map (Fin.init : (Fin (m + 2) → E) → (Fin (m + 1) → E)) =
      chainMeas p K m := by
  refine map_finiteWeightMeasure_eq (chainWeight_nonneg hp hK (m + 1)) Fin.init fun g ↦ ?_
  let equiv := Fin.snocEquiv (fun _ : Fin (m + 2) ↦ E)
  rw [← equiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hsnoc : ∀ (e : E) (q : Fin (m + 1) → E), equiv (e, q) = Fin.snoc q e := fun _ _ ↦ rfl
  simp_rw [hsnoc, Fin.init_snoc]
  have hin : ∀ q : Fin (m + 1) → E,
      (∑ e : E, if q = g then chainWeight p K (m + 1) (Fin.snoc q e) else 0) =
        if q = g then chainWeight p K m g else 0 := fun q ↦ by
    split_ifs with hqg
    · subst hqg; simp_rw [chainWeight_snoc, ← Finset.mul_sum, hK1, mul_one]
    · simp
  simp only [hin, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem map_tail_chainMeas (hp : ∀ e, 0 ≤ p e) (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) (m : ℕ) :
    (chainMeas p K (m + 1)).map (Fin.tail : (Fin (m + 2) → E) → (Fin (m + 1) → E)) =
      chainMeas p K m := by
  refine map_finiteWeightMeasure_eq (chainWeight_nonneg hp hK (m + 1)) Fin.tail fun g ↦ ?_
  let equiv := Fin.consEquiv (fun _ : Fin (m + 2) ↦ E)
  rw [← equiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hcons : ∀ (e : E) (q : Fin (m + 1) → E), equiv (e, q) = Fin.cons e q := fun _ _ ↦ rfl
  simp_rw [hcons, Fin.tail_cons]
  have hin : ∀ q : Fin (m + 1) → E,
      (∑ e : E, if q = g then chainWeight p K (m + 1) (Fin.cons e q) else 0) =
        if q = g then chainWeight p K m g else 0 := fun q ↦ by
    split_ifs with hqg
    · subst hqg
      have ht : ∀ e : E, chainWeight p K (m + 1) (Fin.cons e q) =
          (p e * K e (q 0)) * ∏ i : Fin m, K (q i.castSucc) (q i.succ) := fun _ ↦ by
        simp only [chainWeight, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ, ← mul_assoc]; rfl
      simp_rw [ht, ← Finset.sum_mul, hstat]; rfl
    · simp
  simp only [hin, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private def sliceMap {E : Type*} (a M N : ℕ) (h : a + M ≤ N) (f : Fin (N + 1) → E)
    (i : Fin (M + 1)) : E := f ⟨a + i.1, by omega⟩

private theorem map_sliceMap_zero (hp : ∀ e, 0 ≤ p e) (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂)
    (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) {M N : ℕ} (hMN : 0 + M ≤ N) :
    (chainMeas p K N).map (sliceMap 0 M N hMN) = chainMeas p K M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ N)
  induction d with
  | zero =>
    have hid : (sliceMap 0 M M hMN : (Fin (M + 1) → E) → (Fin (M + 1) → E)) = id := by
      ext f i; simp [sliceMap]
    exact (congrArg (Measure.map · (chainMeas p K M)) hid).trans Measure.map_id
  | succ d ih =>
    have hc : (sliceMap 0 M (M + (d + 1)) hMN : (Fin (M + d + 2) → E) → (Fin (M + 1) → E)) =
        sliceMap 0 M (M + d) (by omega) ∘ Fin.init := rfl
    change (chainMeas p K (M + d + 1)).map (sliceMap 0 M (M + (d + 1)) hMN) = chainMeas p K M
    rw [hc, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      map_init_chainMeas hp hK hK1 (M + d), ih (by omega)]

private theorem map_sliceMap (hp : ∀ e, 0 ≤ p e) (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂)
    (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂)
    {a M N : ℕ} (h : a + M ≤ N) :
    (chainMeas p K N).map (sliceMap a M N h) = chainMeas p K M := by
  have hl : ∀ d : ℕ,
      (chainMeas p K (M + d)).map (sliceMap d M (M + d) (by omega)) = chainMeas p K M := fun d ↦ by
    induction d with
    | zero => exact map_sliceMap_zero hp hK hK1 (M := M) (N := M) (by omega)
    | succ d ih =>
      have hc : (sliceMap (d + 1) M (M + (d + 1)) (by omega) :
            (Fin (M + d + 2) → E) → (Fin (M + 1) → E)) =
          sliceMap d M (M + d) (by omega) ∘ Fin.tail := by
        ext f i; exact congrArg f (Fin.ext (by dsimp [sliceMap, Fin.tail]; omega))
      change (chainMeas p K (M + d + 1)).map (sliceMap (d + 1) M (M + (d + 1)) _) = chainMeas p K M
      rw [hc, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
        map_tail_chainMeas hp hK hstat (M + d), ih]
  have hc : sliceMap (E := E) a M N h =
      (sliceMap a M (M + a) (by omega) : (Fin (M + a + 1) → E) → (Fin (M + 1) → E)) ∘
        sliceMap 0 (M + a) N (by omega) := by ext f i; simp [sliceMap]
  rw [hc, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    map_sliceMap_zero hp hK hK1 (by omega), hl a]

private def natFinProj {E : Type*} (J : Finset ℕ) (M : ℕ) (hJ : ∀ j ∈ J, j ≤ M)
    (f : Fin (M + 1) → E) (j : J) : E := f ⟨j.1, by have := hJ j.1 j.2; omega⟩

private noncomputable def markovNatFamily (p : E → ℝ) (K : Matrix E E ℝ) (J : Finset ℕ) :
    Measure (J → E) :=
  (chainMeas p K (J.sup id)).map (natFinProj J (J.sup id) fun _ hj ↦ Finset.le_sup (f := id) hj)

private theorem markovNatFamily_eq (hp : ∀ e, 0 ≤ p e) (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂)
    (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) {J : Finset ℕ} {M : ℕ} (hJ : ∀ j ∈ J, j ≤ M) :
    markovNatFamily p K J = (chainMeas p K M).map (natFinProj J M hJ) := by
  have hle : J.sup id ≤ M := Finset.sup_le fun j hj ↦ hJ j hj
  have hc : natFinProj (E := E) J (J.sup id) (fun _ hj ↦ Finset.le_sup (f := id) hj) ∘
      sliceMap 0 (J.sup id) M (by omega) = natFinProj J M hJ := by
    ext f j; simp [natFinProj, sliceMap]
  rw [markovNatFamily, ← map_sliceMap_zero hp hK hK1 (M := J.sup id) (N := M) (by omega),
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hc]

private theorem isProjectiveMeasureFamily_markovNatFamily (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) :
    IsProjectiveMeasureFamily (α := fun _ ↦ E) (markovNatFamily p K) := fun I J hJI ↦ by
  have hI : ∀ i ∈ I, i ≤ I.sup id := fun _ hi ↦ Finset.le_sup (f := id) hi
  rw [markovNatFamily_eq hp hK hK1 fun j hj ↦ hI j (hJI hj), markovNatFamily_eq hp hK hK1 hI,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]; rfl

private noncomputable def markovNatMeasure (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) : Measure (ℕ → E) :=
  (exists_isProjectiveLimit_of_finite (isProjectiveMeasureFamily_markovNatFamily hp hK hK1)).choose

private theorem isProjectiveLimit_markovNatMeasure (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) :
    IsProjectiveLimit (markovNatMeasure hp hK hK1) (markovNatFamily p K) :=
  (exists_isProjectiveLimit_of_finite
    (isProjectiveMeasureFamily_markovNatFamily hp hK hK1)).choose_spec

private theorem markovNatMeasure_map_fin (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) (M : ℕ) :
    (markovNatMeasure hp hK hK1).map (fun (ω : ℕ → E) (i : Fin (M + 1)) ↦ ω i.1) =
      chainMeas p K M := by
  let J : Finset ℕ := Finset.range (M + 1)
  have hJ : ∀ j ∈ J, j ≤ M := fun _ hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let eJ : (J → E) → (Fin (M + 1) → E) := fun f i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩
  rw [show (fun (ω : ℕ → E) (i : Fin (M + 1)) ↦ ω i.1) =
        eJ ∘ Finset.restrict (π := fun _ ↦ E) J from rfl,
    ← Measure.map_map (measurable_of_finite eJ) (Measurable.of_eval fun _ ↦ measurable_pi_apply _),
    isProjectiveLimit_markovNatMeasure hp hK hK1 J, markovNatFamily_eq hp hK hK1 hJ,
    Measure.map_map (measurable_of_finite eJ) (measurable_of_finite _),
    show eJ ∘ natFinProj J M hJ = id from rfl, Measure.map_id]

private theorem markovNatMeasure_preimage_fin (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (M : ℕ) (S : Set (Fin (M + 1) → E)) :
    markovNatMeasure hp hK hK1 ((fun (ω : ℕ → E) (i : Fin (M + 1)) ↦ ω i.1) ⁻¹' S) =
      ENNReal.ofReal (∑ f : Fin (M + 1) → E, S.indicator (chainWeight p K M) f) := by
  have hS : MeasurableSet S := DiscreteMeasurableSpace.forall_measurableSet S
  rw [← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hS,
    markovNatMeasure_map_fin hp hK hK1 M,
    finiteWeightMeasure_apply_of_nonneg (chainWeight_nonneg hp hK M) hS]

private theorem isProbabilityMeasure_markovNatMeasure (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) :
    IsProbabilityMeasure (markovNatMeasure hp hK hK1) := by
  refine ⟨?_⟩
  rw [show (univ : Set (ℕ → E)) = (fun (ω : ℕ → E) (i : Fin 1) ↦ ω i.1) ⁻¹' univ from rfl,
    markovNatMeasure_preimage_fin hp hK hK1 0 univ]
  have heq : (∑ f : Fin 1 → E, chainWeight p K 0 f) = ∑ e : E, p e :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) E) _ _ fun _ ↦ by simp [chainWeight]
  simp [heq, hp1]

private theorem markovNatMeasure_bad_init_eq_zero (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) :
    markovNatMeasure hp hK hK1 {ω : ℕ → E | p (ω 0) = 0} = 0 := by
  rw [show {ω : ℕ → E | p (ω 0) = 0} =
      (fun (ω : ℕ → E) (i : Fin 1) ↦ ω i.1) ⁻¹' {f | p (f 0) = 0} from rfl,
    markovNatMeasure_preimage_fin hp hK hK1 0]
  exact ofReal_sum_indicator_eq_zero fun f hf ↦ by
    have hf' : p (f 0) = 0 := hf; simp [chainWeight, hf']

private theorem markovNatMeasure_bad_step_eq_zero (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) (k : ℕ) :
    markovNatMeasure hp hK hK1 {ω : ℕ → E | K (ω k) (ω (k + 1)) = 0} = 0 := by
  let ik : Fin (k + 1) := Fin.last k
  let S : Set (Fin (k + 2) → E) := {f | K (f ik.castSucc) (f ik.succ) = 0}
  rw [show {ω : ℕ → E | K (ω k) (ω (k + 1)) = 0} =
      (fun (ω : ℕ → E) (i : Fin (k + 2)) ↦ ω i.1) ⁻¹' S by ext ω; simp [S, ik],
    markovNatMeasure_preimage_fin hp hK hK1 (k + 1)]
  exact ofReal_sum_indicator_eq_zero fun f hf ↦ by
    dsimp only [chainWeight]; rw [Finset.prod_eq_zero (Finset.mem_univ ik) hf, mul_zero]

private def intFinProj {E : Type*} (J : Finset ℤ) (a : ℤ) (M : ℕ)
    (hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + M) (f : Fin (M + 1) → E) (j : J) : E :=
  f ⟨(j.1 - a).toNat, by obtain ⟨h1, h2⟩ := hJ j.1 j.2; omega⟩

private noncomputable def markovIntFamily (p : E → ℝ) (K : Matrix E E ℝ) (J : Finset ℤ) :
    Measure (J → E) :=
  let R : ℕ := J.sup Int.natAbs
  (chainMeas p K (2 * R)).map (intFinProj J (-(R : ℤ)) (2 * R) fun _ hj ↦ by
    have := Finset.le_sup (f := Int.natAbs) hj; omega)

private theorem markovIntFamily_eq (hp : ∀ e, 0 ≤ p e) (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂)
    (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1) (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂)
    {J : Finset ℤ} {a : ℤ} {M : ℕ} (hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + M) :
    markovIntFamily p K J = (chainMeas p K M).map (intFinProj J a M hJ) := by
  let R : ℕ := J.sup Int.natAbs
  let a₀ : ℤ := min a (-(R : ℤ))
  let N : ℕ := (max (a + (M : ℤ)) (R : ℤ) - a₀).toNat
  have hs1 : (-(R : ℤ) - a₀).toNat + 2 * R ≤ N := by omega
  have hs2 : (a - a₀).toNat + M ≤ N := by omega
  have hc1 : intFinProj (E := E) J (-(R : ℤ)) (2 * R)
        (fun _ hj ↦ by have := Finset.le_sup (f := Int.natAbs) hj; omega) ∘
      sliceMap (E := E) (-(R : ℤ) - a₀).toNat (2 * R) N hs1 =
      intFinProj (E := E) J a₀ N (fun j hj ↦ by obtain ⟨_, _⟩ := hJ j hj; omega) := by
    ext f j; have := Finset.le_sup (f := Int.natAbs) j.2
    exact congrArg f (Fin.ext (by dsimp [intFinProj, sliceMap]; omega))
  have hc2 : intFinProj (E := E) J a M hJ ∘ sliceMap (E := E) (a - a₀).toNat M N hs2 =
      intFinProj (E := E) J a₀ N (fun j hj ↦ by obtain ⟨_, _⟩ := hJ j hj; omega) := by
    ext f j; obtain ⟨_, _⟩ := hJ j.1 j.2
    exact congrArg f (Fin.ext (by dsimp [intFinProj, sliceMap]; omega))
  dsimp only [markovIntFamily]
  rw [← map_sliceMap hp hK hK1 hstat hs1, ← map_sliceMap hp hK hK1 hstat hs2,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hc1, hc2]

private theorem isProjectiveMeasureFamily_markovIntFamily (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) :
    IsProjectiveMeasureFamily (α := fun _ ↦ E) (markovIntFamily p K) := fun I J hJI ↦ by
  let R : ℕ := I.sup Int.natAbs
  have hI : ∀ i ∈ I, -(R : ℤ) ≤ i ∧ i ≤ -(R : ℤ) + (2 * R : ℕ) := fun _ hi ↦ by
    have := Finset.le_sup (f := Int.natAbs) hi; omega
  rw [markovIntFamily_eq hp hK hK1 hstat fun j hj ↦ hI j (hJI hj),
    markovIntFamily_eq hp hK hK1 hstat hI,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]; rfl

private noncomputable def markovIntMeasure (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) : Measure (ℤ → E) :=
  (exists_isProjectiveLimit_of_finite
    (isProjectiveMeasureFamily_markovIntFamily hp hK hK1 hstat)).choose

private theorem isProjectiveLimit_markovIntMeasure (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) :
    IsProjectiveLimit (markovIntMeasure hp hK hK1 hstat) (markovIntFamily p K) :=
  (exists_isProjectiveLimit_of_finite
    (isProjectiveMeasureFamily_markovIntFamily hp hK hK1 hstat)).choose_spec

private theorem markovIntMeasure_map_fin (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) (a : ℤ) (M : ℕ) :
    (markovIntMeasure hp hK hK1 hstat).map (fun (ω : ℤ → E) (i : Fin (M + 1)) ↦ ω (a + i.1)) =
      chainMeas p K M := by
  let J : Finset ℤ := Finset.Icc a (a + M)
  have hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + M := fun _ hj ↦ Finset.mem_Icc.mp hj
  let eJ : (J → E) → (Fin (M + 1) → E) :=
    fun f i ↦ f ⟨a + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hinv : eJ ∘ intFinProj J a M hJ = id := by
    ext f i; exact congrArg f (Fin.ext (by dsimp [eJ, intFinProj]; omega))
  rw [show (fun (ω : ℤ → E) (i : Fin (M + 1)) ↦ ω (a + i.1)) =
        eJ ∘ Finset.restrict (π := fun _ ↦ E) J from rfl,
    ← Measure.map_map (measurable_of_finite eJ) (Measurable.of_eval fun _ ↦ measurable_pi_apply _),
    isProjectiveLimit_markovIntMeasure hp hK hK1 hstat J, markovIntFamily_eq hp hK hK1 hstat hJ,
    Measure.map_map (measurable_of_finite eJ) (measurable_of_finite _), hinv, Measure.map_id]

private theorem markovIntMeasure_preimage_fin (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂)
    (a : ℤ) (M : ℕ) (S : Set (Fin (M + 1) → E)) :
    markovIntMeasure hp hK hK1 hstat
        ((fun (ω : ℤ → E) (i : Fin (M + 1)) ↦ ω (a + i.1)) ⁻¹' S) =
      ENNReal.ofReal (∑ f : Fin (M + 1) → E, S.indicator (chainWeight p K M) f) := by
  have hS : MeasurableSet S := DiscreteMeasurableSpace.forall_measurableSet S
  rw [← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (a + i.1)) hS,
    markovIntMeasure_map_fin hp hK hK1 hstat a M,
    finiteWeightMeasure_apply_of_nonneg (chainWeight_nonneg hp hK M) hS]

private theorem isProbabilityMeasure_markovIntMeasure (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) :
    IsProbabilityMeasure (markovIntMeasure hp hK hK1 hstat) := by
  refine ⟨?_⟩
  rw [show (univ : Set (ℤ → E)) =
      (fun (ω : ℤ → E) (i : Fin 1) ↦ ω ((0 : ℤ) + i.1)) ⁻¹' univ from rfl,
    markovIntMeasure_preimage_fin hp hK hK1 hstat 0 0 univ]
  have heq : (∑ f : Fin 1 → E, chainWeight p K 0 f) = ∑ e : E, p e :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) E) _ _ fun _ ↦ by simp [chainWeight]
  simp [heq, hp1]

private theorem markovIntMeasure_bad_step_eq_zero (hp : ∀ e, 0 ≤ p e)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) (k : ℤ) :
    markovIntMeasure hp hK hK1 hstat {ω : ℤ → E | K (ω k) (ω (k + 1)) = 0} = 0 := by
  let S : Set (Fin 2 → E) := {f | K (f 0) (f 1) = 0}
  rw [show {ω : ℤ → E | K (ω k) (ω (k + 1)) = 0} =
      (fun (ω : ℤ → E) (i : Fin 2) ↦ ω (k + i.1)) ⁻¹' S by ext ω; simp [S],
    markovIntMeasure_preimage_fin hp hK hK1 hstat k 1]
  exact ofReal_sum_indicator_eq_zero fun f hf ↦ by
    dsimp only [chainWeight]
    have hf' : K (f (Fin.castSucc 0)) (f (Fin.succ 0)) = 0 := hf
    rw [Fin.prod_univ_one, hf', mul_zero]

private theorem map_shift_markovIntMeasure (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1)
    (hK : ∀ e₁ e₂, 0 ≤ K e₁ e₂) (hK1 : ∀ e₁, ∑ e₂, K e₁ e₂ = 1)
    (hstat : ∀ e₂, ∑ e₁, p e₁ * K e₁ e₂ = p e₂) :
    (markovIntMeasure hp hK hK1 hstat).map (fun (ω : ℤ → E) k ↦ ω (k + 1)) =
      markovIntMeasure hp hK hK1 hstat := by
  have _ := isProbabilityMeasure_markovIntMeasure hp hp1 hK hK1 hstat
  have _ : ∀ J : Finset ℤ, IsFiniteMeasure (markovIntFamily p K J) := fun J ↦ by
    rw [← isProjectiveLimit_markovIntMeasure hp hK hK1 hstat J]
    exact Measure.isFiniteMeasure_map _ _
  refine IsProjectiveLimit.unique (fun J ↦ ?_) (isProjectiveLimit_markovIntMeasure hp hK hK1 hstat)
  let R : ℕ := J.sup Int.natAbs
  have hJ : ∀ j ∈ J, -(R : ℤ) ≤ j ∧ j ≤ -(R : ℤ) + (2 * R : ℕ) := fun _ hj ↦ by
    have := Finset.le_sup (f := Int.natAbs) hj; omega
  have hJ_m : Measurable (Finset.restrict (π := fun _ ↦ E) J) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hsh_m : Measurable (fun (ω : ℤ → E) k ↦ ω (k + 1)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  have hw_m : Measurable (fun (ω : ℤ → E) (i : Fin (2 * R + 1)) ↦ ω ((-(R : ℤ) + 1) + i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ((-(R : ℤ) + 1) + i.1)
  have hc : Finset.restrict (π := fun _ ↦ E) J ∘ (fun (ω : ℤ → E) k ↦ ω (k + 1)) =
      intFinProj J (-(R : ℤ)) (2 * R) hJ ∘
        (fun (ω : ℤ → E) (i : Fin (2 * R + 1)) ↦ ω ((-(R : ℤ) + 1) + i.1)) := by
    ext ω j; obtain ⟨_, _⟩ := hJ j.1 j.2; exact congrArg ω (by dsimp [intFinProj]; omega)
  rw [markovIntFamily_eq hp hK hK1 hstat hJ, Measure.map_map hJ_m hsh_m, hc,
    ← Measure.map_map (measurable_of_finite _) hw_m,
    markovIntMeasure_map_fin hp hK hK1 hstat (-(R : ℤ) + 1) (2 * R)]

end FixedAlphabet

end KolmogorovAndMarkov

/-! ### 2. Canonical initial shift measure and one-sided / two-sided Parry measures -/

section SoficMeasures

private structure EdgeSym {V : Type*} (A : LabeledAutomaton V) where
  val : A.edges

private instance {V : Type*} (A : LabeledAutomaton V) : MeasurableSpace (EdgeSym A) := ⊤
private instance {V : Type*} (A : LabeledAutomaton V) : DiscreteMeasurableSpace (EdgeSym A) :=
  ⟨fun _ ↦ trivial⟩
private noncomputable instance {V : Type*} (A : LabeledAutomaton V) : Fintype (EdgeSym A) :=
  Fintype.ofEquiv A.edges ⟨EdgeSym.mk, EdgeSym.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def edgeCodeNat {V : Type*} (A : LabeledAutomaton V) (ω : ℕ → EdgeSym A) (k : ℕ) : ℤ :=
  (A.label (ω k).val : ℤ)

private def edgeCodeInt {V : Type*} (A : LabeledAutomaton V) (ω : ℤ → EdgeSym A) (k : ℤ) : ℤ :=
  (A.label (ω k).val : ℤ)

private theorem measurable_edgeCodeNat {V : Type*} (A : LabeledAutomaton V) :
    Measurable (edgeCodeNat A) :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_of_finite fun e : EdgeSym A ↦ (A.label e.val : ℤ)).comp (measurable_pi_apply k)

private theorem measurable_edgeCodeInt {V : Type*} (A : LabeledAutomaton V) :
    Measurable (edgeCodeInt A) :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_of_finite fun e : EdgeSym A ↦ (A.label e.val : ℤ)).comp (measurable_pi_apply k)

private noncomputable def edgeFilterMat {V : Type*} (A : LabeledAutomaton V)
    (P : EdgeSym A → Prop) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    @dite _ ((u, v) ∈ A.edges) (Classical.propDecidable _)
      (fun h ↦ @ite _ (P ⟨⟨(u, v), h⟩⟩) (Classical.propDecidable _) 1 0)
      (fun _ ↦ 0)

private theorem edgeFilterMat_label {V : Type*} (A : LabeledAutomaton V) (a : ℤ) :
    edgeFilterMat A (fun e ↦ (A.label e.val : ℤ) = a) = letterMatrixReal A a := by
  classical
  ext u v; simp only [edgeFilterMat, Matrix.of_apply, letterMatrixReal_apply, letterMatrix_apply]
  split_ifs <;> simp

private theorem edgeFilterMat_true {V : Type*} (A : LabeledAutomaton V) :
    edgeFilterMat A (fun _ ↦ True) = transitionMatrixReal A := by
  classical
  ext u v; simp only [edgeFilterMat, Matrix.of_apply, transitionMatrixReal_apply,
    transitionMatrix_apply]; split_ifs <;> simp

variable {V : Type*} [Fintype V]

private theorem sum_edgeSym_filter_eq (A : LabeledAutomaton V) (P : EdgeSym A → Prop)
    [DecidablePred P] (g : V → V → ℝ) :
    (∑ e : EdgeSym A, if P e then g e.val.1.1 e.val.1.2 else 0) =
      ∑ u : V, ∑ v : V, edgeFilterMat A P u v * g u v := by
  classical
  let F : V × V → ℝ := fun uv ↦ edgeFilterMat A P uv.1 uv.2 * g uv.1 uv.2
  have h1 : (∑ e : EdgeSym A, if P e then g e.val.1.1 e.val.1.2 else 0) = ∑ e : A.edges, F e.1 :=
    Fintype.sum_equiv ⟨EdgeSym.val, EdgeSym.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun e ↦ by
      rcases e with ⟨⟨⟨u, v⟩, huv⟩⟩
      change (if P ⟨⟨(u, v), huv⟩⟩ then g u v else 0) = edgeFilterMat A P u v * g u v
      simp only [edgeFilterMat, Matrix.of_apply]
      split_ifs <;> simp_all
  rw [h1, Finset.sum_coe_sort A.edges F,
    Finset.sum_subset (Finset.subset_univ A.edges) fun uv _ huv ↦ by
      simp only [F, edgeFilterMat, Matrix.of_apply]; split_ifs <;> simp_all,
    ← Fintype.sum_prod_type' (fun u v ↦ F (u, v))]

private theorem sum_edgeSym_eq_sum_transitionMatrixReal (A : LabeledAutomaton V) (g : V → V → ℝ) :
    (∑ e : EdgeSym A, g e.val.1.1 e.val.1.2) =
      ∑ u : V, ∑ v : V, transitionMatrixReal A u v * g u v := by
  simpa [edgeFilterMat_true] using sum_edgeSym_filter_eq A (fun _ ↦ True) g

private noncomputable def edgeTransMat (A : LabeledAutomaton V) :
    Matrix (EdgeSym A) (EdgeSym A) ℝ :=
  Matrix.of fun e₁ e₂ ↦
    @ite _ (e₁.val.1.2 = e₂.val.1.1) (Classical.propDecidable _)
      ((perronEigenvalue A)⁻¹ * (rightPerronVec A e₂.val.1.2 / rightPerronVec A e₁.val.1.2))
      0

private theorem edgeTransMat_apply [DecidableEq V] (A : LabeledAutomaton V) (e₁ e₂ : EdgeSym A) :
    edgeTransMat A e₁ e₂ =
      if e₁.val.1.2 = e₂.val.1.1 then
        (perronEigenvalue A)⁻¹ * (rightPerronVec A e₂.val.1.2 / rightPerronVec A e₁.val.1.2)
      else 0 := by
  simp only [edgeTransMat, Matrix.of_apply]; split_ifs <;> rfl

private theorem edgeTransMat_nonneg [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (e₁ e₂ : EdgeSym A) :
    0 ≤ edgeTransMat A e₁ e₂ := by
  classical
  rw [edgeTransMat_apply]; split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le)
      (div_nonneg (rightPerronVec_pos A hirr _).le (rightPerronVec_pos A hirr _).le)
  · exact le_rfl

private theorem edgeTransMat_row_sum [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (e₁ : EdgeSym A) :
    ∑ e₂ : EdgeSym A, edgeTransMat A e₁ e₂ = 1 := by
  classical
  simp_rw [edgeTransMat_apply]
  rw [sum_edgeSym_eq_sum_transitionMatrixReal A fun u v ↦
    if e₁.val.1.2 = u then
      (perronEigenvalue A)⁻¹ * (rightPerronVec A v / rightPerronVec A e₁.val.1.2) else 0]
  simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have h1 : (∑ x : V, transitionMatrixReal A e₁.val.1.2 x *
      ((perronEigenvalue A)⁻¹ * (rightPerronVec A x / rightPerronVec A e₁.val.1.2))) =
      ((perronEigenvalue A)⁻¹ / rightPerronVec A e₁.val.1.2) *
        (transitionMatrixReal A *ᵥ rightPerronVec A) e₁.val.1.2 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, mulVec_rightPerronVec A hirr, Pi.smul_apply, smul_eq_mul]
  have hlam := (perronEigenvalue_pos A hirr).ne'
  have hvR := (rightPerronVec_pos A hirr e₁.val.1.2).ne'
  field_simp

private noncomputable def edgeInitDist (A : LabeledAutomaton V) (u₀ : V → ℝ) (e : EdgeSym A) : ℝ :=
  u₀ e.val.1.1 * (perronEigenvalue A)⁻¹ * rightPerronVec A e.val.1.2 / (u₀ ⬝ᵥ rightPerronVec A)

private theorem nonempty_of_dotProduct_pos {u v : V → ℝ} (h : 0 < u ⬝ᵥ v) : Nonempty V := by
  by_contra! hemp; simp [dotProduct] at h

private theorem edgeInitDist_nonneg (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ} (hu₀ : ∀ i, 0 ≤ u₀ i)
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) (e : EdgeSym A) : 0 ≤ edgeInitDist A u₀ e := by
  let _ : Nonempty V := nonempty_of_dotProduct_pos hdot
  exact div_nonneg (mul_nonneg
    (mul_nonneg (hu₀ _) (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le))
    (rightPerronVec_pos A hirr _).le) hdot.le

private theorem sum_edgeInitDist (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ}
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) : ∑ e : EdgeSym A, edgeInitDist A u₀ e = 1 := by
  let _ : Nonempty V := nonempty_of_dotProduct_pos hdot
  dsimp only [edgeInitDist]
  rw [sum_edgeSym_eq_sum_transitionMatrixReal A fun u v ↦
    u₀ u * (perronEigenvalue A)⁻¹ * rightPerronVec A v / (u₀ ⬝ᵥ rightPerronVec A)]
  have h1 : (∑ u : V, ∑ v : V, transitionMatrixReal A u v *
      (u₀ u * (perronEigenvalue A)⁻¹ * rightPerronVec A v / (u₀ ⬝ᵥ rightPerronVec A))) =
      ((perronEigenvalue A)⁻¹ / (u₀ ⬝ᵥ rightPerronVec A)) *
        (u₀ ⬝ᵥ (transitionMatrixReal A *ᵥ rightPerronVec A)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, mulVec_rightPerronVec A hirr, dotProduct_smul, smul_eq_mul]
  have hlam := (perronEigenvalue_pos A hirr).ne'; have hden := hdot.ne'; field_simp

private theorem edgeStationary_eq [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (e : EdgeSym A) :
    edgeInitDist A (leftPerronVec A) e =
      leftPerronVec A e.val.1.1 * (perronEigenvalue A)⁻¹ * rightPerronVec A e.val.1.2 := by
  rw [edgeInitDist, leftPerronVec_dotProduct_rightPerronVec A hirr, div_one]

private theorem edgeStationary_vecMul [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (e₂ : EdgeSym A) :
    ∑ e₁ : EdgeSym A, edgeInitDist A (leftPerronVec A) e₁ * edgeTransMat A e₁ e₂ =
      edgeInitDist A (leftPerronVec A) e₂ := by
  classical
  simp_rw [edgeStationary_eq A hirr, edgeTransMat_apply]
  rw [sum_edgeSym_eq_sum_transitionMatrixReal A fun u v ↦
    (leftPerronVec A u * (perronEigenvalue A)⁻¹ * rightPerronVec A v) *
      if v = e₂.val.1.1 then
        (perronEigenvalue A)⁻¹ * (rightPerronVec A e₂.val.1.2 / rightPerronVec A v) else 0,
    Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hvR := (rightPerronVec_pos A hirr e₂.val.1.1).ne'
  have h1 : (∑ x : V, transitionMatrixReal A x e₂.val.1.1 *
      (leftPerronVec A x * (perronEigenvalue A)⁻¹ * rightPerronVec A e₂.val.1.1 *
        ((perronEigenvalue A)⁻¹ * (rightPerronVec A e₂.val.1.2 / rightPerronVec A e₂.val.1.1)))) =
      ((perronEigenvalue A)⁻¹ * (perronEigenvalue A)⁻¹ * rightPerronVec A e₂.val.1.2) *
        (leftPerronVec A ᵥ* transitionMatrixReal A) e₂.val.1.1 := by
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
  rw [h1, vecMul_leftPerronVec A hirr, Pi.smul_apply, smul_eq_mul]
  have hlam := (perronEigenvalue_pos A hirr).ne'; field_simp

private noncomputable abbrev edgeNatMarkov (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ} (hu₀ : ∀ i, 0 ≤ u₀ i)
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) : Measure (ℕ → EdgeSym A) :=
  let _ : Nonempty V := nonempty_of_dotProduct_pos hdot
  markovNatMeasure (edgeInitDist_nonneg A hirr hu₀ hdot)
    (edgeTransMat_nonneg A hirr) (edgeTransMat_row_sum A hirr)

private noncomputable abbrev edgeIntMarkov [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) : Measure (ℤ → EdgeSym A) :=
  markovIntMeasure
    (edgeInitDist_nonneg A hirr (fun i ↦ (leftPerronVec_pos A hirr i).le)
      (by rw [leftPerronVec_dotProduct_rightPerronVec A hirr]; exact zero_lt_one))
    (edgeTransMat_nonneg A hirr) (edgeTransMat_row_sum A hirr) (edgeStationary_vecMul A hirr)

private theorem edgeNatMarkov_not_chain_eq_zero (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ} (hu₀ : ∀ i, 0 ≤ u₀ i)
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) :
    edgeNatMarkov A hirr hu₀ hdot
      {ω : ℕ → EdgeSym A | ¬ ∀ k : ℕ, (ω k).val.1.2 = (ω (k + 1)).val.1.1} = 0 := by
  classical
  let _ : Nonempty V := nonempty_of_dotProduct_pos hdot
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null fun k ↦
    markovNatMeasure_bad_step_eq_zero _ _ _ k)
  push Not at hω; obtain ⟨k, hk⟩ := hω
  exact mem_iUnion.mpr ⟨k, by simp [edgeTransMat_apply, hk]⟩

private theorem map_edgeCodeNat_compl_initialShift_eq_zero (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    ((edgeNatMarkov A hirr (initialVec_nonneg A)
      (let _ : Nonempty V := ⟨hI.choose⟩
       initialVec_dotProduct_rightPerronVec_pos A hirr hI)).map (edgeCodeNat A))
        (initialShift A)ᶜ = 0 := by
  classical
  let _ : Nonempty V := ⟨hI.choose⟩
  have hdot := initialVec_dotProduct_rightPerronVec_pos A hirr hI
  rw [Measure.map_apply (measurable_edgeCodeNat A) (measurableSet_initialShift A).compl]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null
    (markovNatMeasure_bad_init_eq_zero _ _ _)
    (edgeNatMarkov_not_chain_eq_zero A hirr (initialVec_nonneg A) hdot))
  by_cases hch : ∀ k : ℕ, (ω k).val.1.2 = (ω (k + 1)).val.1.1
  · left; by_cases hi : (ω 0).val.1.1 ∈ A.initial
    · exact absurd ((mem_initialShift_iff A).mpr ⟨fun k ↦ (ω k).val, hi, hch, fun _ ↦ rfl⟩) hω
    · simp [edgeInitDist, initialVec_apply, hi]
  · exact Or.inr hch

private theorem map_edgeCodeInt_compl_twoSidedShift_eq_zero [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    ((edgeIntMarkov A hirr).map (edgeCodeInt A)) (twoSidedShift A)ᶜ = 0 := by
  classical
  rw [Measure.map_apply (measurable_edgeCodeInt A) (measurableSet_twoSidedShift A).compl]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null fun k ↦
    markovIntMeasure_bad_step_eq_zero _ _ _ _ k)
  have hnot : ¬ ∀ k : ℤ, (ω k).val.1.2 = (ω (k + 1)).val.1.1 := fun hch ↦
    hω ((mem_twoSidedShift_iff A).mpr ⟨fun k ↦ (ω k).val, hch, fun _ ↦ rfl⟩)
  push Not at hnot; obtain ⟨k, hk⟩ := hnot
  exact mem_iUnion.mpr ⟨k, by simp [edgeTransMat_apply, hk]⟩

/-- The canonical Borel probability measure `μ_I⁺` on `initialShift A` associated with `A` when
`transitionMatrixReal A` is irreducible and `A.initial` is nonempty, and `0` otherwise. -/
noncomputable def initialMeasure (A : LabeledAutomaton V) : Measure (initialShift A) :=
  @dite _ ((transitionMatrixReal A).IsIrreducible ∧ A.initial.Nonempty) (Classical.propDecidable _)
    (fun h ↦
      let _ : Nonempty V := ⟨h.2.choose⟩
      (((edgeNatMarkov A h.1 (initialVec_nonneg A)
        (initialVec_dotProduct_rightPerronVec_pos A h.1 h.2)).map (edgeCodeNat A)).comap
        Subtype.val))
    (fun _ ↦ 0)

/-- The two-sided Parry measure `μ` on `twoSidedShift A` associated with `A` when
`transitionMatrixReal A` is irreducible on a nonempty vertex set, and `0` otherwise. -/
noncomputable def twoSidedParryMeasure (A : LabeledAutomaton V) : Measure (twoSidedShift A) :=
  @dite _ ((transitionMatrixReal A).IsIrreducible ∧ Nonempty V) (Classical.propDecidable _)
    (fun h ↦
      let _ : Nonempty V := h.2
      (((edgeIntMarkov A h.1).map (edgeCodeInt A)).comap Subtype.val))
    (fun _ ↦ 0)

/-- The one-sided Parry measure `μ⁺` on `oneSidedShift A`, obtained as the pushforward of
`twoSidedParryMeasure A` along `projPlus A`. -/
noncomputable def parryMeasure (A : LabeledAutomaton V) : Measure (oneSidedShift A) :=
  (twoSidedParryMeasure A).map (projPlus A)

private theorem initialMeasure_eq (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    initialMeasure A =
      (((edgeNatMarkov A hirr (initialVec_nonneg A)
        (let _ : Nonempty V := ⟨hI.choose⟩
         initialVec_dotProduct_rightPerronVec_pos A hirr hI)).map (edgeCodeNat A)).comap
        Subtype.val) := by
  simp only [initialMeasure]
  split_ifs with h
  · rfl
  · exact absurd ⟨hirr, hI⟩ h

private theorem twoSidedParryMeasure_eq [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    twoSidedParryMeasure A = (((edgeIntMarkov A hirr).map (edgeCodeInt A)).comap Subtype.val) := by
  simp only [twoSidedParryMeasure]
  split_ifs with h
  · rfl
  · exact absurd ⟨hirr, ‹Nonempty V›⟩ h

private theorem comap_subtype_preimage_eq {α : Type*} [MeasurableSpace α] {s t : Set α}
    (hs : MeasurableSet s) {ν : Measure α} (hcompl : ν sᶜ = 0) :
    (ν.comap (Subtype.val : s → α)) ((Subtype.val : s → α) ⁻¹' t) = ν t := by
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Subtype.image_preimage_coe]
  have hdiff : ν (t \ s) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl
  rw [inter_comm, ← measure_inter_add_sdiff t hs, hdiff, add_zero]

private theorem map_comap_subtype_eq {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {s₁ : Set α₁} {s₂ : Set α₂} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    {ν₁ : Measure α₁} {ν₂ : Measure α₂} (hc₁ : ν₁ s₁ᶜ = 0) (hc₂ : ν₂ s₂ᶜ = 0)
    {F : α₁ → α₂} (hF : Measurable F) (hmap : ν₁.map F = ν₂)
    {f : s₁ → s₂} (hf : Measurable f) (hcomm : ∀ x : s₁, (f x).1 = F x.1) :
    (ν₁.comap Subtype.val).map f = ν₂.comap Subtype.val := by
  refine Measure.ext fun B hB ↦ ?_
  let t : Set α₂ := Subtype.val '' B
  have ht : MeasurableSet t := (MeasurableEmbedding.subtype_coe hs₂).measurableSet_image.mpr hB
  have hBt : (Subtype.val : s₂ → α₂) ⁻¹' t = B :=
    Function.Injective.preimage_image Subtype.coe_injective B
  have hpre : f ⁻¹' B = (Subtype.val : s₁ → α₁) ⁻¹' (F ⁻¹' t) := by
    rw [← hBt]; ext x; simp [hcomm x]
  rw [Measure.map_apply hf hB, hpre, comap_subtype_preimage_eq hs₁ hc₁,
    ← Measure.map_apply hF ht, hmap, ← comap_subtype_preimage_eq hs₂ hc₂, hBt]

/-- Under `(transitionMatrixReal A).IsIrreducible` and `A.initial.Nonempty`, `initialMeasure A` is a
Borel probability measure on `initialShift A`. -/
theorem isProbabilityMeasure_initialMeasure (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    IsProbabilityMeasure (initialMeasure A) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hdot := initialVec_dotProduct_rightPerronVec_pos A hirr hI
  rw [initialMeasure_eq A hirr hI]
  have _ : IsProbabilityMeasure (edgeNatMarkov A hirr (initialVec_nonneg A) hdot) :=
    isProbabilityMeasure_markovNatMeasure _ (sum_edgeInitDist A hirr hdot) _ _
  refine (MeasurableEmbedding.subtype_coe (measurableSet_initialShift A)).isProbabilityMeasure_comap
    ?_
  rw [Subtype.range_coe, ae_iff]; exact map_edgeCodeNat_compl_initialShift_eq_zero A hirr hI

/-- Specialization of `isProbabilityMeasure_initialMeasure` to primitive automata. -/
theorem isProbabilityMeasure_initialMeasure_of_isPrimitive [DecidableEq V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty) :
    IsProbabilityMeasure (initialMeasure A) :=
  isProbabilityMeasure_initialMeasure A hprim.isIrreducible hI

/-- Under `(transitionMatrixReal A).IsIrreducible` on a nonempty state set,
`twoSidedParryMeasure A` is a Borel probability measure on `twoSidedShift A`. -/
theorem isProbabilityMeasure_twoSidedParryMeasure [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    IsProbabilityMeasure (twoSidedParryMeasure A) := by
  have hdot : 0 < leftPerronVec A ⬝ᵥ rightPerronVec A := by
    rw [leftPerronVec_dotProduct_rightPerronVec A hirr]; exact zero_lt_one
  rw [twoSidedParryMeasure_eq A hirr]
  have _ : IsProbabilityMeasure (edgeIntMarkov A hirr) :=
    isProbabilityMeasure_markovIntMeasure _ (sum_edgeInitDist A hirr hdot) _ _ _
  refine
    (MeasurableEmbedding.subtype_coe (measurableSet_twoSidedShift A)).isProbabilityMeasure_comap ?_
  rw [Subtype.range_coe, ae_iff]; exact map_edgeCodeInt_compl_twoSidedShift_eq_zero A hirr

/-- Specialization of `isProbabilityMeasure_twoSidedParryMeasure` to primitive automata. -/
theorem isProbabilityMeasure_twoSidedParryMeasure_of_isPrimitive [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    IsProbabilityMeasure (twoSidedParryMeasure A) :=
  isProbabilityMeasure_twoSidedParryMeasure A hprim.isIrreducible

/-- Under `(transitionMatrixReal A).IsIrreducible` on a nonempty state set, `parryMeasure A` is a
Borel probability measure on `oneSidedShift A`. -/
theorem isProbabilityMeasure_parryMeasure [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) : IsProbabilityMeasure (parryMeasure A) := by
  have _ := isProbabilityMeasure_twoSidedParryMeasure A hirr
  rw [parryMeasure]; infer_instance

/-- Specialization of `isProbabilityMeasure_parryMeasure` to primitive automata. -/
theorem isProbabilityMeasure_parryMeasure_of_isPrimitive [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    IsProbabilityMeasure (parryMeasure A) := isProbabilityMeasure_parryMeasure A hprim.isIrreducible

/-- Under `(transitionMatrixReal A).IsIrreducible` on a nonempty state set, `shiftTwoSided A`
preserves `twoSidedParryMeasure A`. -/
theorem measurePreserving_shiftTwoSided [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    MeasurePreserving (shiftTwoSided A) (twoSidedParryMeasure A) (twoSidedParryMeasure A) := by
  refine ⟨measurable_shiftTwoSided A, ?_⟩
  rw [twoSidedParryMeasure_eq A hirr]
  have hdot : 0 < leftPerronVec A ⬝ᵥ rightPerronVec A := by
    rw [leftPerronVec_dotProduct_rightPerronVec A hirr]; exact zero_lt_one
  let F : (ℤ → ℤ) → (ℤ → ℤ) := fun z k ↦ z (k + 1)
  have hF : Measurable F := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  have hmap : ((edgeIntMarkov A hirr).map (edgeCodeInt A)).map F =
      (edgeIntMarkov A hirr).map (edgeCodeInt A) := by
    have hc : F ∘ edgeCodeInt A = edgeCodeInt A ∘ fun (ω : ℤ → EdgeSym A) k ↦ ω (k + 1) := rfl
    rw [Measure.map_map hF (measurable_edgeCodeInt A), hc,
      ← Measure.map_map (measurable_edgeCodeInt A)
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)),
      map_shift_markovIntMeasure _ (sum_edgeInitDist A hirr hdot) _ _ _]
  exact map_comap_subtype_eq (measurableSet_twoSidedShift A) (measurableSet_twoSidedShift A)
    (map_edgeCodeInt_compl_twoSidedShift_eq_zero A hirr)
    (map_edgeCodeInt_compl_twoSidedShift_eq_zero A hirr)
    hF hmap (measurable_shiftTwoSided A) fun x ↦ funext (coe_shiftTwoSided_apply A x)

/-- Specialization of `measurePreserving_shiftTwoSided` to primitive automata. -/
theorem measurePreserving_shiftTwoSided_of_isPrimitive [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    MeasurePreserving (shiftTwoSided A) (twoSidedParryMeasure A) (twoSidedParryMeasure A) :=
  measurePreserving_shiftTwoSided A hprim.isIrreducible

/-- Pushing `twoSidedParryMeasure A` forward along `projPlus A` recovers `parryMeasure A`. -/
theorem map_projPlus_twoSidedParryMeasure (A : LabeledAutomaton V) :
    (twoSidedParryMeasure A).map (projPlus A) = parryMeasure A := by rfl

/-- `projPlus A` is measure-preserving from `(twoSidedShift A, twoSidedParryMeasure A)` to
`(oneSidedShift A, parryMeasure A)`. -/
theorem measurePreserving_projPlus (A : LabeledAutomaton V) :
    MeasurePreserving (projPlus A) (twoSidedParryMeasure A) (parryMeasure A) :=
  ⟨measurable_projPlus A, map_projPlus_twoSidedParryMeasure A⟩

/-- Under `(transitionMatrixReal A).IsIrreducible` on a nonempty state set, `shiftPlus A` preserves
`parryMeasure A`. -/
theorem measurePreserving_shiftPlus [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    MeasurePreserving (shiftPlus A) (parryMeasure A) (parryMeasure A) := by
  refine ⟨(continuous_shiftPlus A).measurable, ?_⟩
  have hc : shiftPlus A ∘ projPlus A = projPlus A ∘ shiftTwoSided A :=
    funext (projPlus_shiftTwoSided A) |>.symm
  rw [← map_projPlus_twoSidedParryMeasure A,
    Measure.map_map (continuous_shiftPlus A).measurable (measurable_projPlus A), hc,
    ← Measure.map_map (measurable_projPlus A) (measurable_shiftTwoSided A),
    (measurePreserving_shiftTwoSided A hirr).map_eq]

/-- Specialization of `measurePreserving_shiftPlus` to primitive automata. -/
theorem measurePreserving_shiftPlus_of_isPrimitive [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    MeasurePreserving (shiftPlus A) (parryMeasure A) (parryMeasure A) :=
  measurePreserving_shiftPlus A hprim.isIrreducible

private theorem sum_chainWeight_edgeFilterMat_end [DecidableEq V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ}
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) :
    ∀ (m : ℕ) (P : Fin (m + 1) → EdgeSym A → Prop) [∀ i, DecidablePred (P i)] (v : V),
      (∑ f : Fin (m + 1) → EdgeSym A,
        if (∀ i, P i (f i)) ∧ (f (Fin.last m)).val.1.2 = v then
          chainWeight (edgeInitDist A u₀) (edgeTransMat A) m f else 0) =
        (perronEigenvalue A)⁻¹ ^ (m + 1) *
          ((u₀ ᵥ* (List.ofFn fun i ↦ edgeFilterMat A (P i)).prod) v *
            rightPerronVec A v / (u₀ ⬝ᵥ rightPerronVec A))
  | 0, P, _, v => by
    let _ : Nonempty V := nonempty_of_dotProduct_pos hdot
    have hev : (∑ f : Fin 1 → EdgeSym A,
        if (∀ i, P i (f i)) ∧ (f (Fin.last 0)).val.1.2 = v then
          chainWeight (edgeInitDist A u₀) (edgeTransMat A) 0 f else 0) =
        ∑ e : EdgeSym A, if P 0 e then (if e.val.1.2 = v then edgeInitDist A u₀ e else 0) else 0 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (EdgeSym A)) _ _ fun f ↦ by
        simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Fin.last_zero, chainWeight,
          Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        have hf0 : (∀ i : Fin 1, P i (f i)) ↔ P 0 (f 0) := Fin.forall_fin_one
        by_cases hp : P 0 (f 0) <;> by_cases hv : (f 0).val.1.2 = v <;>
          simp only [hf0, hp, hv, and_self, and_false, false_and, ↓reduceIte]
    simp_rw [hev, edgeInitDist]
    rw [sum_edgeSym_filter_eq A (P 0) fun u w ↦
      if w = v then u₀ u * (perronEigenvalue A)⁻¹ * rightPerronVec A w / (u₀ ⬝ᵥ rightPerronVec A)
      else 0, Finset.sum_comm]
    rw [pow_one]
    simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, Matrix.vecMul, dotProduct, mul_div_assoc', Finset.sum_mul,
      Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | m + 1, P, _, v => by
    let _ : Nonempty V := nonempty_of_dotProduct_pos hdot
    let equiv := Fin.snocEquiv (fun _ : Fin (m + 2) ↦ EdgeSym A)
    rw [← equiv.sum_comp, Fintype.sum_prod_type]
    let B₁ : Matrix V V ℝ := (List.ofFn fun i : Fin (m + 1) ↦ edgeFilterMat A (P i.castSucc)).prod
    have hstep : ∀ e : EdgeSym A,
        (∑ q : Fin (m + 1) → EdgeSym A,
          if (∀ i, P i (equiv (e, q) i)) ∧ (equiv (e, q) (Fin.last (m + 1))).val.1.2 = v then
            chainWeight (edgeInitDist A u₀) (edgeTransMat A) (m + 1) (equiv (e, q)) else 0) =
          if P (Fin.last (m + 1)) e then if e.val.1.2 = v then
            ((perronEigenvalue A)⁻¹ ^ (m + 1) * ((u₀ ᵥ* B₁) e.val.1.1 *
              rightPerronVec A e.val.1.1 / (u₀ ⬝ᵥ rightPerronVec A))) *
              ((perronEigenvalue A)⁻¹ * (rightPerronVec A v / rightPerronVec A e.val.1.1))
          else 0 else 0 := fun e ↦ by
      have hsnoc : ∀ q : Fin (m + 1) → EdgeSym A,
          equiv (e, q) = Fin.snoc (α := fun _ ↦ EdgeSym A) q e := fun _ ↦ rfl
      have hiff : ∀ q : Fin (m + 1) → EdgeSym A,
          (∀ i, P i (equiv (e, q) i)) ↔
            (∀ i : Fin (m + 1), P i.castSucc (q i)) ∧ P (Fin.last (m + 1)) e := fun q ↦ by
        rw [hsnoc q, Fin.forall_fin_succ']; simp
      have hlast : ∀ q : Fin (m + 1) → EdgeSym A,
          (equiv (e, q) (Fin.last (m + 1))).val.1.2 = e.val.1.2 := fun q ↦ by
        rw [hsnoc q, Fin.snoc_last]
      simp_rw [hiff, hlast]
      by_cases hpe : P (Fin.last (m + 1)) e
      · by_cases hev : e.val.1.2 = v
        · simp only [hpe, hev, and_true, ↓reduceIte]
          rw [← sum_chainWeight_edgeFilterMat_end A hirr hdot m (fun i ↦ P i.castSucc) e.val.1.1,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hsnoc q, chainWeight_snoc, edgeTransMat_apply, hev]
          split_ifs <;> simp_all
        · simp [hpe, hev]
      · simp [hpe]
    simp_rw [hstep]
    rw [sum_edgeSym_filter_eq A (P (Fin.last (m + 1))) fun u w ↦
      if w = v then ((perronEigenvalue A)⁻¹ ^ (m + 1) *
        ((u₀ ᵥ* B₁) u * rightPerronVec A u / (u₀ ⬝ᵥ rightPerronVec A))) *
          ((perronEigenvalue A)⁻¹ * (rightPerronVec A v / rightPerronVec A u))
      else 0, Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hofFn : (List.ofFn fun i : Fin (m + 2) ↦ edgeFilterMat A (P i)).prod =
        B₁ * edgeFilterMat A (P (Fin.last (m + 1))) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rw [hofFn, ← Matrix.vecMul_vecMul]
    let w₁ : V → ℝ := u₀ ᵥ* B₁
    let D : ℝ := u₀ ⬝ᵥ rightPerronVec A
    let E₂ : Matrix V V ℝ := edgeFilterMat A (P (Fin.last (m + 1)))
    have hsum : (w₁ ᵥ* E₂) v = ∑ u : V, w₁ u * E₂ u v := rfl
    change (∑ u : V, E₂ u v * (((perronEigenvalue A)⁻¹ ^ (m + 1) *
        (w₁ u * rightPerronVec A u / D)) *
        ((perronEigenvalue A)⁻¹ * (rightPerronVec A v / rightPerronVec A u)))) =
      (perronEigenvalue A)⁻¹ ^ (m + 2) * ((w₁ ᵥ* E₂) v * rightPerronVec A v / D)
    rw [hsum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hvR := (rightPerronVec_pos A hirr u).ne'; have hden := hdot.ne'
    rw [pow_succ]; field_simp; ring

private theorem sum_chainWeight_edgeFilterMat [DecidableEq V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ}
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) (m : ℕ) (P : Fin (m + 1) → EdgeSym A → Prop)
    [∀ i, DecidablePred (P i)] :
    (∑ f : Fin (m + 1) → EdgeSym A,
      if ∀ i, P i (f i) then chainWeight (edgeInitDist A u₀) (edgeTransMat A) m f else 0) =
      (perronEigenvalue A)⁻¹ ^ (m + 1) *
        (((u₀ ᵥ* (List.ofFn fun i ↦ edgeFilterMat A (P i)).prod) ⬝ᵥ rightPerronVec A) /
          (u₀ ⬝ᵥ rightPerronVec A)) := by
  have hpart : ∀ f : Fin (m + 1) → EdgeSym A,
      (if ∀ i, P i (f i) then chainWeight (edgeInitDist A u₀) (edgeTransMat A) m f else 0) =
        ∑ v : V, if (∀ i, P i (f i)) ∧ (f (Fin.last m)).val.1.2 = v then
          chainWeight (edgeInitDist A u₀) (edgeTransMat A) m f else 0 := fun f ↦ by
    by_cases hf : ∀ i, P i (f i) <;> simp [hf]
  simp_rw [hpart]; rw [Finset.sum_comm]
  simp_rw [sum_chainWeight_edgeFilterMat_end A hirr hdot m P, ← Finset.mul_sum, ← Finset.sum_div,
    dotProduct]

private theorem sum_chainWeight_word [DecidableEq V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ}
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) {w : List ℤ} {m : ℕ} (hlen : w.length = m + 1) :
    (∑ f : Fin (m + 1) → EdgeSym A,
      Set.indicator {f | ∀ i : Fin (m + 1), (A.label (f i).val : ℤ) = w[i.1]'(by omega)}
        (chainWeight (edgeInitDist A u₀) (edgeTransMat A) m) f) =
      (perronEigenvalue A)⁻¹ ^ w.length *
        (((u₀ ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) / (u₀ ⬝ᵥ rightPerronVec A)) := by
  let P : Fin (m + 1) → EdgeSym A → Prop := fun i e ↦ (A.label e.val : ℤ) = w[i.1]'(by omega)
  let S : Set (Fin (m + 1) → EdgeSym A) := {f | ∀ i, P i (f i)}
  have hind : (∑ f : Fin (m + 1) → EdgeSym A,
        S.indicator (chainWeight (edgeInitDist A u₀) (edgeTransMat A) m) f) =
      ∑ f : Fin (m + 1) → EdgeSym A,
        if ∀ i, P i (f i) then chainWeight (edgeInitDist A u₀) (edgeTransMat A) m f else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by
      by_cases hf : ∀ i, P i (f i)
      · have hf' : f ∈ S := hf; simp [Set.indicator_of_mem hf', hf]
      · have hf' : f ∉ S := hf; simp [Set.indicator_of_notMem hf', hf]
  have hprod : (List.ofFn fun i : Fin (m + 1) ↦ edgeFilterMat A (P i)).prod =
      wordMatrixReal A w := by
    simp_rw [P, edgeFilterMat_label]
    have hmap : (List.ofFn fun i : Fin (m + 1) ↦ letterMatrixReal A (w[i.1]'(by omega))) =
        w.map (letterMatrixReal A) := by
      apply List.ext_getElem (by simp [hlen]); intro i _ _; rw [List.getElem_ofFn, List.getElem_map]
    rw [hmap, wordMatrixReal_def]
  rw [hind, sum_chainWeight_edgeFilterMat A hirr hdot m P, hprod, ← hlen]

private theorem wordCylinderVal_nonneg [DecidableEq V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {u₀ : V → ℝ} (hu₀ : ∀ i, 0 ≤ u₀ i)
    (hdot : 0 < u₀ ⬝ᵥ rightPerronVec A) (w : List ℤ) :
    0 ≤ (perronEigenvalue A)⁻¹ ^ w.length *
      (((u₀ ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) / (u₀ ⬝ᵥ rightPerronVec A)) := by
  let _ : Nonempty V := nonempty_of_dotProduct_pos hdot
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _)
    (div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (rightPerronVec_pos A hirr j).le)
      hdot.le)
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu₀ i) (wordMatrixReal_nonneg A w i j)

/-- Exact Perron–Frobenius word-cylinder formula for `initialMeasure A` in `ℝ≥0∞`. -/
theorem initialMeasure_initialCylinder [DecidableEq V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) (w : List ℤ) :
    initialMeasure A (initialCylinder A w) =
      ENNReal.ofReal ((perronEigenvalue A)⁻¹ ^ w.length *
        (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) /
          (initialVec A ⬝ᵥ rightPerronVec A))) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hdot := initialVec_dotProduct_rightPerronVec_pos A hirr hI
  let Cw : Set (ℕ → ℤ) := {z | ∀ (i : ℕ) (hi : i < w.length), z i = w[i]}
  have hCw : MeasurableSet Cw := by
    rw [show Cw = ⋂ i : Fin w.length, (fun z : ℕ → ℤ ↦ z i.1) ⁻¹' {w[i.1]} by
      ext z; simp [Cw, Fin.forall_iff]]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.1 (measurableSet_singleton _)
  have hcyl : initialCylinder A w = (Subtype.val : initialShift A → (ℕ → ℤ)) ⁻¹' Cw := by
    ext x; simp [Cw, mem_initialCylinder_iff]
  rw [initialMeasure_eq A hirr hI, hcyl, comap_subtype_preimage_eq (measurableSet_initialShift A)
    (map_edgeCodeNat_compl_initialShift_eq_zero A hirr hI),
    Measure.map_apply (measurable_edgeCodeNat A) hCw]
  rcases eq_or_ne w [] with rfl | hw_ne
  · have _ : IsProbabilityMeasure (edgeNatMarkov A hirr (initialVec_nonneg A) hdot) :=
      isProbabilityMeasure_markovNatMeasure _ (sum_edgeInitDist A hirr hdot) _ _
    rw [show edgeCodeNat A ⁻¹' Cw = univ by ext ω; simp [Cw], measure_univ, wordMatrixReal_nil,
      Matrix.vecMul_one, div_self hdot.ne', List.length_nil, pow_zero, one_mul, ENNReal.ofReal_one]
  · let m : ℕ := w.length - 1
    have hlen : w.length = m + 1 := (Nat.succ_pred_eq_of_pos (List.length_pos_iff.mpr hw_ne)).symm
    have hpre : edgeCodeNat A ⁻¹' Cw = (fun (ω : ℕ → EdgeSym A) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹'
        {f | ∀ i : Fin (m + 1), (A.label (f i).val : ℤ) = w[i.1]'(by omega)} := by
      ext ω; change (∀ (i : ℕ) (hi : i < w.length), (A.label (ω i).val : ℤ) = w[i]) ↔ _
      exact ⟨fun h i ↦ h i.1 (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩
    rw [hpre, markovNatMeasure_preimage_fin, sum_chainWeight_word A hirr hdot hlen]

/-- Real-valued exact Perron–Frobenius word-cylinder formula for `initialMeasure A`. -/
theorem initialMeasure_real_initialCylinder [DecidableEq V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) (w : List ℤ) :
    (initialMeasure A).real (initialCylinder A w) =
      (perronEigenvalue A)⁻¹ ^ w.length *
        (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) /
          (initialVec A ⬝ᵥ rightPerronVec A)) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  rw [Measure.real, initialMeasure_initialCylinder A hirr hI w,
    ENNReal.toReal_ofReal (wordCylinderVal_nonneg A hirr (initialVec_nonneg A)
      (initialVec_dotProduct_rightPerronVec_pos A hirr hI) w)]

/-- Exact Perron–Frobenius word-cylinder formula for `twoSidedParryMeasure A` in `ℝ≥0∞`. -/
theorem twoSidedParryMeasure_twoSidedCylinder [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (a : ℤ) (w : List ℤ) :
    twoSidedParryMeasure A (twoSidedCylinder A a w) =
      ENNReal.ofReal ((perronEigenvalue A)⁻¹ ^ w.length *
        ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A)) := by
  have hdot : 0 < leftPerronVec A ⬝ᵥ rightPerronVec A := by
    rw [leftPerronVec_dotProduct_rightPerronVec A hirr]; exact zero_lt_one
  let Cw : Set (ℤ → ℤ) := {z | ∀ (i : ℕ) (hi : i < w.length), z (a + (i : ℤ) + 1) = w[i]}
  have hCw : MeasurableSet Cw := by
    rw [show Cw = ⋂ i : Fin w.length, (fun z : ℤ → ℤ ↦ z (a + (i.1 : ℤ) + 1)) ⁻¹' {w[i.1]} by
      ext z; simp [Cw, Fin.forall_iff]]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply _ (measurableSet_singleton _)
  have hcyl : twoSidedCylinder A a w = (Subtype.val : twoSidedShift A → (ℤ → ℤ)) ⁻¹' Cw := by
    ext x; simp [Cw, mem_twoSidedCylinder_iff]
  rw [twoSidedParryMeasure_eq A hirr, hcyl,
    comap_subtype_preimage_eq (measurableSet_twoSidedShift A)
      (map_edgeCodeInt_compl_twoSidedShift_eq_zero A hirr),
    Measure.map_apply (measurable_edgeCodeInt A) hCw]
  rcases eq_or_ne w [] with rfl | hw_ne
  · have _ : IsProbabilityMeasure (edgeIntMarkov A hirr) :=
      isProbabilityMeasure_markovIntMeasure _ (sum_edgeInitDist A hirr hdot) _ _ _
    rw [show edgeCodeInt A ⁻¹' Cw = univ by ext ω; simp [Cw], measure_univ, wordMatrixReal_nil,
      Matrix.vecMul_one, leftPerronVec_dotProduct_rightPerronVec A hirr, List.length_nil,
      pow_zero, mul_one, ENNReal.ofReal_one]
  · let m : ℕ := w.length - 1
    have hlen : w.length = m + 1 := (Nat.succ_pred_eq_of_pos (List.length_pos_iff.mpr hw_ne)).symm
    have hpre : edgeCodeInt A ⁻¹' Cw =
        (fun (ω : ℤ → EdgeSym A) (i : Fin (m + 1)) ↦ ω ((a + 1) + i.1)) ⁻¹'
          {f | ∀ i : Fin (m + 1), (A.label (f i).val : ℤ) = w[i.1]'(by omega)} := by
      ext ω
      change (∀ (i : ℕ) (hi : i < w.length), (A.label (ω (a + (i : ℤ) + 1)).val : ℤ) = w[i]) ↔
        ∀ i : Fin (m + 1), (A.label (ω ((a + 1) + i.1)).val : ℤ) = w[i.1]'(by omega)
      refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
      · simpa [add_right_comm a 1 (i.1 : ℤ)] using h i.1 (by omega)
      · simpa [add_right_comm a 1 (i : ℤ)] using h ⟨i, by omega⟩
    rw [hpre, markovIntMeasure_preimage_fin, sum_chainWeight_word A hirr hdot hlen,
      leftPerronVec_dotProduct_rightPerronVec A hirr, div_one]

/-- Real-valued exact Perron–Frobenius word-cylinder formula for `twoSidedParryMeasure A`. -/
theorem twoSidedParryMeasure_real_twoSidedCylinder [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (m : ℤ) (w : List ℤ) :
    (twoSidedParryMeasure A).real (twoSidedCylinder A m w) =
      (perronEigenvalue A)⁻¹ ^ w.length *
        ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) := by
  have hdot : 0 < leftPerronVec A ⬝ᵥ rightPerronVec A := by
    rw [leftPerronVec_dotProduct_rightPerronVec A hirr]; exact zero_lt_one
  have hnn := wordCylinderVal_nonneg A hirr (fun i ↦ (leftPerronVec_pos A hirr i).le) hdot w
  rw [leftPerronVec_dotProduct_rightPerronVec A hirr, div_one] at hnn
  rw [Measure.real, twoSidedParryMeasure_twoSidedCylinder A hirr m w, ENNReal.toReal_ofReal hnn]

/-- Exact Perron–Frobenius word-cylinder formula for `parryMeasure A` in `ℝ≥0∞`. -/
theorem parryMeasure_oneSidedCylinder [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (w : List ℤ) :
    parryMeasure A (oneSidedCylinder A w) =
      ENNReal.ofReal ((perronEigenvalue A)⁻¹ ^ w.length *
        ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A)) := by
  rw [← map_projPlus_twoSidedParryMeasure A,
    Measure.map_apply (measurable_projPlus A) (measurableSet_oneSidedCylinder A w),
    preimage_projPlus_oneSidedCylinder A w, twoSidedParryMeasure_twoSidedCylinder A hirr 0 w]

/-- Real-valued exact Perron–Frobenius word-cylinder formula for `parryMeasure A`. -/
theorem parryMeasure_real_oneSidedCylinder [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (w : List ℤ) :
    (parryMeasure A).real (oneSidedCylinder A w) =
      (perronEigenvalue A)⁻¹ ^ w.length *
        ((leftPerronVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) := by
  rw [Measure.real, parryMeasure_oneSidedCylinder A hirr w,
    ← twoSidedParryMeasure_twoSidedCylinder A hirr 0 w, ← Measure.real,
    twoSidedParryMeasure_real_twoSidedCylinder A hirr 0 w]

private theorem twoBlock_matrix_nonneg [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (w u : List ℤ) (d : ℕ) :
    0 ≤ (perronEigenvalue A)⁻¹ ^ (w.length + d + u.length) *
      ((leftPerronVec A ᵥ*
        (wordMatrixReal A w * transitionMatrixReal A ^ d * wordMatrixReal A u)) ⬝ᵥ
        rightPerronVec A) := by
  have hB : ∀ i j : V,
      0 ≤ (wordMatrixReal A w * transitionMatrixReal A ^ d * wordMatrixReal A u) i j := by
    have hpow : ∀ k : ℕ, ∀ i j : V, 0 ≤ (transitionMatrixReal A ^ k) i j := fun k ↦ by
      induction k with
      | zero => intro i j; by_cases h : i = j <;> simp [h]
      | succ k ih =>
        intro i j; rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (transitionMatrixReal_nonneg A r j)
    intro i j; simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (wordMatrixReal_nonneg A w i s) (hpow d s r))
      (wordMatrixReal_nonneg A u r j)
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le) _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (rightPerronVec_pos A hirr j).le)
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (leftPerronVec_pos A hirr i).le (hB i j)

/-- Exact separated two-block Perron–Frobenius cylinder formula for `twoSidedParryMeasure A` in
`ℝ≥0∞` when `n ≥ w.length`. -/
theorem twoSidedParryMeasure_inter_shift_twoSidedCylinder [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (m : ℤ) (w u : List ℤ) {n : ℕ} (hn : w.length ≤ n) :
    twoSidedParryMeasure A
        (twoSidedCylinder A m w ∩ (shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m u) =
      ENNReal.ofReal ((perronEigenvalue A)⁻¹ ^ (n + u.length) *
        ((leftPerronVec A ᵥ*
          (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length) * wordMatrixReal A u)) ⬝ᵥ
          rightPerronVec A)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_sub_cancel_left]
  induction d generalizing w with
  | zero =>
    have hinter : twoSidedCylinder A m w ∩ (shiftTwoSided A)^[w.length] ⁻¹' twoSidedCylinder A m u =
        twoSidedCylinder A m (w ++ u) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_twoSidedCylinder_iff,
        coe_shiftTwoSided_iterate_apply, List.length_append]
      refine ⟨fun ⟨hw, hu⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
      · by_cases hiw : i < w.length
        · rw [List.getElem_append_left hiw]; exact hw i hiw
        · rw [List.getElem_append_right (by omega)]
          have hu' := hu (i - w.length) (by omega)
          rwa [show m + ((i - w.length : ℕ) : ℤ) + 1 + (w.length : ℤ) = m + (i : ℤ) + 1 by omega]
            at hu'
      · simpa [List.getElem_append_left hi] using h i (by omega)
      · have hju := h (w.length + j) (by omega)
        rw [List.getElem_append_right (by omega)] at hju
        simp only [Nat.add_sub_cancel_left] at hju
        rwa [show m + ((w.length + j : ℕ) : ℤ) + 1 = m + (j : ℤ) + 1 + (w.length : ℤ) by omega]
          at hju
    rw [Nat.add_zero, hinter, twoSidedParryMeasure_twoSidedCylinder A hirr m (w ++ u),
      List.length_append, pow_zero, mul_one, wordMatrixReal_append]
  | succ d ih =>
    have hsplit : twoSidedCylinder A m w ∩
          (shiftTwoSided A)^[w.length + (d + 1)] ⁻¹' twoSidedCylinder A m u =
        ⋃ a ∈ A.alphabet, (twoSidedCylinder A m (w ++ [a]) ∩
          (shiftTwoSided A)^[(w ++ [a]).length + d] ⁻¹' twoSidedCylinder A m u) := by
      rw [twoSidedCylinder_eq_biUnion_append_singleton A m w, iUnion₂_inter]
      refine iUnion₂_congr fun a _ ↦ ?_
      rw [List.length_append, List.length_singleton,
        show w.length + (d + 1) = w.length + 1 + d by omega]
    have hdisj : PairwiseDisjoint (A.alphabet : Set ℤ) fun a ↦
        twoSidedCylinder A m (w ++ [a]) ∩
          (shiftTwoSided A)^[(w ++ [a]).length + d] ⁻¹' twoSidedCylinder A m u :=
      fun a₁ _ a₂ _ hne ↦ (disjoint_twoSidedCylinder_of_ne A m (by simp)
        (fun h ↦ hne (by simpa using h))).mono inter_subset_left inter_subset_left
    have hmeas : ∀ a ∈ A.alphabet, MeasurableSet (twoSidedCylinder A m (w ++ [a]) ∩
        (shiftTwoSided A)^[(w ++ [a]).length + d] ⁻¹' twoSidedCylinder A m u) :=
      fun a _ ↦ (measurableSet_twoSidedCylinder A m _).inter
        ((measurable_shiftTwoSided A).iterate _ (measurableSet_twoSidedCylinder A m u))
    rw [hsplit, measure_biUnion_finset hdisj hmeas]
    have hsum_ih : (∑ a ∈ A.alphabet, twoSidedParryMeasure A
          (twoSidedCylinder A m (w ++ [a]) ∩
            (shiftTwoSided A)^[(w ++ [a]).length + d] ⁻¹' twoSidedCylinder A m u)) =
        ∑ a ∈ A.alphabet, ENNReal.ofReal
          ((perronEigenvalue A)⁻¹ ^ ((w ++ [a]).length + d + u.length) *
            ((leftPerronVec A ᵥ* (wordMatrixReal A (w ++ [a]) *
              transitionMatrixReal A ^ d * wordMatrixReal A u)) ⬝ᵥ rightPerronVec A)) :=
      Finset.sum_congr rfl fun a _ ↦ ih (w ++ [a])
    rw [hsum_ih, ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      twoBlock_matrix_nonneg A hirr (w ++ [a]) u d]
    congr 1
    have hsum_real : (∑ a ∈ A.alphabet,
          (perronEigenvalue A)⁻¹ ^ ((w ++ [a]).length + d + u.length) *
            ((leftPerronVec A ᵥ* (wordMatrixReal A (w ++ [a]) *
              transitionMatrixReal A ^ d * wordMatrixReal A u)) ⬝ᵥ rightPerronVec A)) =
        ∑ a ∈ A.alphabet,
          (perronEigenvalue A)⁻¹ ^ (w.length + (d + 1) + u.length) *
            ((leftPerronVec A ᵥ* (wordMatrixReal A w * letterMatrixReal A a *
              transitionMatrixReal A ^ d * wordMatrixReal A u)) ⬝ᵥ rightPerronVec A) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [List.length_append, List.length_singleton,
          show w.length + 1 + d + u.length = w.length + (d + 1) + u.length by omega,
          wordMatrixReal_append, wordMatrixReal_singleton]
    rw [hsum_real, ← Finset.mul_sum]
    congr 1
    rw [pow_succ']
    nth_rw 2 [transitionMatrixReal_def A]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.vecMul_sum, sum_dotProduct, Matrix.mul_assoc]

/-- Real-valued separated two-block Perron–Frobenius cylinder formula for
`twoSidedParryMeasure A`. -/
theorem twoSidedParryMeasure_real_inter_shift_twoSidedCylinder [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (m : ℤ) (w u : List ℤ) {n : ℕ} (hn : w.length ≤ n) :
    (twoSidedParryMeasure A).real
        (twoSidedCylinder A m w ∩ (shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A m u) =
      (perronEigenvalue A)⁻¹ ^ (n + u.length) *
        ((leftPerronVec A ᵥ*
          (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length) * wordMatrixReal A u)) ⬝ᵥ
          rightPerronVec A) := by
  rw [Measure.real, twoSidedParryMeasure_inter_shift_twoSidedCylinder A hirr m w u hn,
    ENNReal.toReal_ofReal]
  simpa [Nat.add_sub_of_le hn] using twoBlock_matrix_nonneg A hirr w u (n - w.length)

/-- Exact separated two-block Perron–Frobenius cylinder formula for `parryMeasure A` in `ℝ≥0∞`
when `n ≥ w.length`. -/
theorem parryMeasure_inter_shift_oneSidedCylinder [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (w u : List ℤ) {n : ℕ} (hn : w.length ≤ n) :
    parryMeasure A (oneSidedCylinder A w ∩ (shiftPlus A)^[n] ⁻¹' oneSidedCylinder A u) =
      ENNReal.ofReal ((perronEigenvalue A)⁻¹ ^ (n + u.length) *
        ((leftPerronVec A ᵥ*
          (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length) * wordMatrixReal A u)) ⬝ᵥ
          rightPerronVec A)) := by
  have hm : MeasurableSet (oneSidedCylinder A w ∩ (shiftPlus A)^[n] ⁻¹' oneSidedCylinder A u) :=
    (measurableSet_oneSidedCylinder A w).inter
      ((measurable_shiftPlus A).iterate n (measurableSet_oneSidedCylinder A u))
  have hpre : projPlus A ⁻¹' (oneSidedCylinder A w ∩ (shiftPlus A)^[n] ⁻¹' oneSidedCylinder A u) =
      twoSidedCylinder A 0 w ∩ (shiftTwoSided A)^[n] ⁻¹' twoSidedCylinder A 0 u := by
    rw [preimage_inter, preimage_projPlus_oneSidedCylinder, ← preimage_comp,
      show (shiftPlus A)^[n] ∘ projPlus A = projPlus A ∘ (shiftTwoSided A)^[n] from
        funext (projPlus_shiftTwoSided_iterate A n) |>.symm,
      preimage_comp, preimage_projPlus_oneSidedCylinder]
  rw [← map_projPlus_twoSidedParryMeasure A, Measure.map_apply (measurable_projPlus A) hm, hpre,
    twoSidedParryMeasure_inter_shift_twoSidedCylinder A hirr 0 w u hn]

/-- Real-valued separated two-block Perron–Frobenius cylinder formula for `parryMeasure A`. -/
theorem parryMeasure_real_inter_shift_oneSidedCylinder [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (w u : List ℤ) {n : ℕ} (hn : w.length ≤ n) :
    (parryMeasure A).real (oneSidedCylinder A w ∩ (shiftPlus A)^[n] ⁻¹' oneSidedCylinder A u) =
      (perronEigenvalue A)⁻¹ ^ (n + u.length) *
        ((leftPerronVec A ᵥ*
          (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length) * wordMatrixReal A u)) ⬝ᵥ
          rightPerronVec A) := by
  rw [Measure.real, parryMeasure_inter_shift_oneSidedCylinder A hirr w u hn,
    ENNReal.toReal_ofReal]
  simpa [Nat.add_sub_of_le hn] using twoBlock_matrix_nonneg A hirr w u (n - w.length)

/-- For any primitive automaton `A` with nonempty initial and terminal state sets, the ratio of
accepting walks of length `n` with prefix `w` to all accepting walks of length `n` converges to
`(initialMeasure A).real (initialCylinder A w)`. -/
theorem tendsto_acceptingPrefixWalk_ratio_initialMeasure [DecidableEq V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) (hT : A.terminal.Nonempty) (w : List ℤ) :
    Tendsto (fun n : ℕ ↦ ((acceptingPrefixWalkFinset A w n).card : ℝ) /
        ((acceptingPrefixWalkFinset A [] n).card : ℝ))
      atTop (nhds ((initialMeasure A).real (initialCylinder A w))) := by
  rw [initialMeasure_real_initialCylinder A hprim.isIrreducible hI w]
  exact tendsto_acceptingPrefixWalk_ratio A hprim hI hT w

/-- For any deterministic primitive automaton `A` with nonempty initial and terminal state sets,
the proportion of recognized words of length `n` with prefix `w` converges to
`(initialMeasure A).real (initialCylinder A w)`. -/
theorem IsDeterministicAutomaton.tendsto_recognizedFinsetOfLen_initialMeasure [DecidableEq V]
    (A : LabeledAutomaton V) (hdet : IsDeterministicAutomaton A)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty)
    (hT : A.terminal.Nonempty) (w : List ℤ) :
    Tendsto (fun n : ℕ ↦ (((recognizedFinsetOfLen A n).filter (fun u ↦ w <+: u)).card : ℝ) /
        ((recognizedFinsetOfLen A n).card : ℝ))
      atTop (nhds ((initialMeasure A).real (initialCylinder A w))) := by
  rw [initialMeasure_real_initialCylinder A hprim.isIrreducible hI w]
  exact hdet.tendsto_recognizedFinsetOfLen_prefix_ratio A hprim hI hT w

/-- Without determinism, the recognized-word prefix frequency limit need not equal
`(initialMeasure A).real (initialCylinder A w)`: on a `3`-state primitive automaton over `{0, 1}`,
`(initialMeasure A).real (initialCylinder A [0]) = 2 / 3`, whereas the proportion of recognized
words of length `n` starting with `[0]` is identically `1 / 2` for every `n ≥ 1`. -/
theorem exists_primitive_card_recognizedFinsetOfLen_ne_acceptingWalks :
    ∃ A : LabeledAutomaton (Fin 3),
      (transitionMatrixReal A).IsPrimitive ∧ A.initial.Nonempty ∧ A.terminal.Nonempty ∧
      (∀ n ≥ 1, ((recognizedFinsetOfLen A n).card : ℝ) ≠
        (initialVec A ᵥ* transitionMatrixReal A ^ n) ⬝ᵥ terminalVec A) ∧
      ∃ (w : List ℤ) (c : ℝ),
        Tendsto (fun n : ℕ ↦ (((recognizedFinsetOfLen A n).filter (fun u ↦ w <+: u)).card : ℝ) /
            ((recognizedFinsetOfLen A n).card : ℝ)) atTop (nhds c) ∧
        c ≠ (initialMeasure A).real (initialCylinder A w) := by
  let A : LabeledAutomaton (Fin 3) :=
    { alphabet := {0, 1}, edges := Finset.univ
      label := fun e ↦ if e.1.2 = 2 then ⟨1, by simp⟩ else ⟨0, by simp⟩
      initial := {0}, terminal := Finset.univ }
  have hM : ∀ i j : Fin 3, transitionMatrixReal A i j = 1 := fun i j ↦ by
    simp [A, transitionMatrixReal_apply, transitionMatrix_apply]
  have hprim : (transitionMatrixReal A).IsPrimitive :=
    ⟨transitionMatrixReal_nonneg A, 1, Nat.one_pos, fun i j ↦ by
      rw [pow_one, hM]; exact zero_lt_one⟩
  have hI : A.initial.Nonempty := ⟨0, by simp [A]⟩
  have hT : A.terminal.Nonempty := ⟨0, by simp [A]⟩
  let ofFnEmb : ∀ n : ℕ, (Fin n → ℤ) ↪ List ℤ := fun _ ↦ ⟨List.ofFn, List.ofFn_injective⟩
  have hrec : ∀ n ≥ 1, recognizedFinsetOfLen A n =
      (Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℤ)).map (ofFnEmb n) := by
    intro n hn; ext u
    rw [mem_recognizedFinsetOfLen_iff, mem_recognizedWordsOfLen_iff A hn]
    simp only [Finset.mem_map, Fintype.mem_piFinset, ofFnEmb, Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp_len, _, rfl⟩
      refine ⟨fun i : Fin n ↦ (A.label (p[i.1]'(by omega)) : ℤ), fun _ ↦ (A.label _).2, ?_⟩
      apply List.ext_getElem (by simp [length_walkWord, hp_len])
      intro i _ _; rw [List.getElem_ofFn, getElem_walkWord]
    · rintro ⟨f, hf, rfl⟩
      let vtx : ℕ → Fin 3 := fun k ↦
        if k = 0 then 0 else if hk : k - 1 < n then if f ⟨k - 1, hk⟩ = 1 then 2 else 0 else 0
      let p : List A.edges :=
        List.ofFn fun i : Fin n ↦ ⟨(vtx i.1, vtx (i.1 + 1)), Finset.mem_univ _⟩
      have hp_ne : p ≠ [] := by simp [p]; omega
      have hp0 : p.head hp_ne = ⟨(vtx 0, vtx 1), Finset.mem_univ _⟩ := by
        rw [List.head_eq_getElem]; simp [p]
      have hacc : IsAcceptingWalk A p := by
        rw [isAcceptingWalk_iff]
        exact ⟨hp_ne, (isEdgeChain_iff_getElem A).mpr fun k _ ↦ by simp [p],
          by simp [hp0, vtx, A], by simp [A]⟩
      refine ⟨p, by simp [p], hacc,
        List.ext_getElem (by simp [length_walkWord, p]) fun i hi1 _ ↦ ?_⟩
      have hin : i < n := by simpa [length_walkWord, p] using hi1
      rw [getElem_walkWord, List.getElem_ofFn]
      rcases (by simpa using hf ⟨i, hin⟩ : f ⟨i, hin⟩ = 0 ∨ f ⟨i, hin⟩ = 1) with h0 | h1 <;>
        [simp [vtx, A, hin, h0]; simp [vtx, A, hin, h1]]
  have hcard_all : ∀ n ≥ 1, (recognizedFinsetOfLen A n).card = 2 ^ n := fun n hn ↦ by
    rw [hrec n hn, Finset.card_map, Fintype.card_piFinset]; simp
  have hwalk_all : ∀ n : ℕ,
      (initialVec A ᵥ* transitionMatrixReal A ^ n) ⬝ᵥ terminalVec A = (3 : ℝ) ^ n := fun n ↦ by
    have hpow : ∀ k : ℕ, (transitionMatrixReal A ^ k) *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) =
        fun _ ↦ (3 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => ext i; simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        ext i; simp_rw [Matrix.mulVec, dotProduct, hM]; simp; ring
    have ht : terminalVec A = fun _ ↦ 1 := by ext i; simp [terminalVec_apply, A]
    rw [← Matrix.dotProduct_mulVec, ht, hpow n]; simp [dotProduct, initialVec_apply, A]
  refine ⟨A, hprim, hI, hT, fun n hn ↦ ?_, [0], 1 / 2, ?_, ?_⟩
  · rw [hcard_all n hn, hwalk_all n, Nat.cast_pow, Nat.cast_ofNat]
    exact ne_of_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + m = m + 1 from Nat.add_comm 1 m] at hn ⊢
    rw [hcard_all (m + 1) hn, hrec (m + 1) hn, Finset.filter_map, Finset.card_map]
    have hfilt : ((Fintype.piFinset fun _ : Fin (m + 1) ↦ ({0, 1} : Finset ℤ)).filter
        ((fun u ↦ [0] <+: u) ∘ ofFnEmb (m + 1))) =
        Fintype.piFinset fun i : Fin (m + 1) ↦ if i = 0 then ({0} : Finset ℤ) else {0, 1} := by
      ext g; simp only [Finset.mem_filter, Fintype.mem_piFinset, comp_apply, ofFnEmb,
        Function.Embedding.coeFn_mk, List.ofFn_succ, List.cons_prefix_cons, List.nil_prefix,
        and_true]
      exact ⟨fun ⟨hg, hg0⟩ i ↦ by split_ifs with hi <;> [simp [hi, ← hg0]; exact hg i],
        fun hg ↦ ⟨fun i ↦ by have := hg i; split_ifs at this <;> simp_all,
          by simpa [eq_comm] using hg 0⟩⟩
    have hcard0 : ((Fintype.piFinset fun _ : Fin (m + 1) ↦ ({0, 1} : Finset ℤ)).filter
        ((fun u ↦ [0] <+: u) ∘ ofFnEmb (m + 1))).card = 2 ^ m := by
      rw [hfilt, Fintype.card_piFinset, Fin.prod_univ_succ]; simp
    rw [hcard0]; push_cast; rw [pow_succ]
    have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp
  · rw [initialMeasure_real_initialCylinder A hprim.isIrreducible hI [0]]
    have hv1 : ∀ i : Fin 3, (0 : ℝ) < (fun _ ↦ 1) i := fun _ ↦ zero_lt_one
    have hMv1 : transitionMatrixReal A *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = (3 : ℝ) • fun _ ↦ 1 := by
      ext i; simp_rw [Matrix.mulVec, dotProduct, hM]; simp
    obtain ⟨hlam, _, _, _⟩ := eq_perronEigenvalue_of_mulVec_pos A hprim.isIrreducible hv1 hMv1
    rw [← vecMul_div_dotProduct_eq_of_right_eigenvec A hprim.isIrreducible hv1 hMv1, ← hlam]
    simp only [List.length_singleton, pow_one, wordMatrixReal_singleton]
    have hnum : (initialVec A ᵥ* letterMatrixReal A 0) ⬝ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 2 := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, initialVec_apply,
        letterMatrixReal_apply, letterMatrix_apply, A]
      norm_num
    have hden : initialVec A ⬝ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 := by
      simp [dotProduct, initialVec_apply, A]
    rw [hnum, hden]; norm_num

end SoficMeasures

end Papers.arxiv_1908_09023
