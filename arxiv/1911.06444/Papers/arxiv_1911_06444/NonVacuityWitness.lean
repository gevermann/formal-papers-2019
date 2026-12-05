module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "Bounds to the Normal
   Approximation for Linear Recursions with Two Effects", arXiv:1911.06444v1,
   https://arxiv.org/abs/1911.06444. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_06444.Defs

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Joint Non-Vacuity Witness for Two-Effect Linear Recursions

Constructs an explicit probability space and a genuine non-Gaussian, non-degenerate two-effect
linear recursion system satisfying all standing hypotheses of `arXiv:1911.06444v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1911_06444.exists_nonvacuous_twoEffect_system`: joint non-vacuity of
  `IsApproxLinearRecursion`, `IndepTwoRecursions`, `LinearRecursionCond1`, `LinearRecursionCond2`,
  `psiCoeff < 1`, variance balance, positive variances, and non-Gaussian initial laws.

## Source correspondence

* Section 1 (`arXiv:1911.06444v1`): standing assumptions for Theorem 1.4.
-/

noncomputable section

namespace Papers.arxiv_1911_06444

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section InfinitePiAndRademacher

/-- Symmetric Rademacher law `(1/2) δ_{-1} + (1/2) δ_{1}` on `ℝ`. -/
private def rademacherMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private instance isProbabilityMeasure_rademacher : IsProbabilityMeasure rademacherMeasure where
  measure_univ := by simp [rademacherMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_rademacher (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  simp only [rademacherMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div]

private lemma memLp_id_rademacher (p : ℝ≥0∞) : MemLp id p rademacherMeasure := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  rw [ae_iff]
  simp only [rademacherMeasure, id_eq, Real.norm_eq_abs, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_ofPred_eq,
    Set.indicator_apply]
  split_ifs <;> norm_num at *

private lemma integral_id_rademacher : ∫ x, x ∂rademacherMeasure = 0 := by
  rw [integral_rademacher]; norm_num

private lemma variance_id_rademacher : variance id rademacherMeasure = 1 := by
  rw [variance_eq_sub (memLp_id_rademacher 2)]
  dsimp only [Pi.pow_apply, id_eq]; rw [integral_id_rademacher, integral_rademacher]; norm_num

private lemma integral_pow_four_rademacher : ∫ x, x ^ 4 ∂rademacherMeasure = 1 := by
  rw [integral_rademacher]; norm_num

private lemma rademacherMeasure_ne_gaussianReal : rademacherMeasure ≠ gaussianReal 0 1 := by
  intro h; have hzb := congrArg zeroBiasMeasure h
  rw [zeroBiasMeasure_gaussianReal one_ne_zero, ← h] at hzb
  exact zeroBiasMeasure_rademacher_ne_self hzb

private lemma memLp_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {X : Ω → ℝ} {p : ℝ≥0∞} (h : HasLaw X μ P) : MemLp X p P ↔ MemLp id p μ := by
  rw [← h.map_eq, memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable]; rfl

private lemma memLp_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {p : ℝ≥0∞} (h : IdentDistrib X Y P P) (hY : MemLp Y p P) : MemLp X p P := by
  change MemLp (id ∘ X) p P
  rw [← memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable_fst, h.map_eq,
    memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable_snd]
  exact hY

/-- Coordinate projections on `Measure.infinitePi μ` are mutually independent. -/
private lemma iIndepFun_infinitePi_eval {ι : Type*} {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (Measure.infinitePi μ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have hpre : (⋂ i ∈ s, (fun ω : ι → ℝ ↦ ω i) ⁻¹' sets i) = (s : Set ι).pi sets := by
    ext ω; simp
  rw [hpre, Measure.infinitePi_pi _ hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply (measurable_pi_apply i) (hsets i hi), Measure.infinitePi_map_eval]

/-- Reindexing an i.i.d. product measure along an injective map `f : ℕ → ι` preserves law. -/
private lemma measurePreserving_pull_infinitePi {ι : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {f : ℕ → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (ω : ι → ℝ) (m : ℕ) ↦ ω (f m))
      (Measure.infinitePi fun _ : ι ↦ ν) (Measure.infinitePi fun _ : ℕ ↦ ν) where
  measurable := Measurable.of_eval fun m ↦ measurable_pi_apply (f m)
  map_eq := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval fun m ↦ measurable_pi_apply (f m))
      (.pi s.countable_toSet fun _ _ ↦ ht _)]
    have hpre : (fun (ω : ι → ℝ) (m : ℕ) ↦ ω (f m)) ⁻¹' ((s : Set ℕ).pi t) =
        ⋂ m ∈ s, (fun ω : ι → ℝ ↦ ω (f m)) ⁻¹' t m := by
      ext ω; simp
    have hind : iIndepFun (fun (m : ℕ) (ω : ι → ℝ) ↦ ω (f m))
        (Measure.infinitePi fun _ : ι ↦ ν) :=
      (iIndepFun_infinitePi_eval (μ := fun _ : ι ↦ ν)).precomp hf
    rw [hpre, hind.measure_inter_preimage_eq_mul s fun m _ ↦ ht m]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply (f m)) (ht m), Measure.infinitePi_map_eval]

/-- Measurable functions of disjoint coordinate sets are independent under
`Measure.infinitePi μ`. -/
private lemma indepFun_infinitePi_sets {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {S T : Set ι} (hST : Disjoint S T)
    {g : (S → ℝ) → α} {h : (T → ℝ) → β} (hg : Measurable g) (hh : Measurable h) :
    IndepFun (fun ω : ι → ℝ ↦ g (fun i : S ↦ ω i))
      (fun ω : ι → ℝ ↦ h (fun j : T ↦ ω j)) (Measure.infinitePi μ) :=
  ((iIndepFun_infinitePi_eval (μ := μ)).indepFun_set S T hST
    fun i ↦ measurable_pi_apply i).comp hg hh

/-- Three measurable functions of pairwise disjoint coordinate sets are mutually independent on
`Option (Fin 2)` under `Measure.infinitePi μ`. -/
private lemma iIndepFun_infinitePi_optionFinTwo {ι : Type*}
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {S₀ S₁ S₂ : Set ι} (h01 : Disjoint S₀ S₁) (h02 : Disjoint S₀ S₂) (h12 : Disjoint S₁ S₂)
    {g₀ : (S₀ → ℝ) → ℝ} {g₁ : (S₁ → ℝ) → ℝ} {g₂ : (S₂ → ℝ) → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    iIndepFun (Option.elim ·
      (fun ω : ι → ℝ ↦ g₀ (fun i : S₀ ↦ ω i))
      ![fun ω : ι → ℝ ↦ g₁ (fun i : S₁ ↦ ω i),
        fun ω : ι → ℝ ↦ g₂ (fun i : S₂ ↦ ω i)])
      (Measure.infinitePi μ) := by
  let P := Measure.infinitePi μ
  let X₀ : (ι → ℝ) → ℝ := fun ω ↦ g₀ (fun i : S₀ ↦ ω i)
  let X₁ : (ι → ℝ) → ℝ := fun ω ↦ g₁ (fun i : S₁ ↦ ω i)
  let X₂ : (ι → ℝ) → ℝ := fun ω ↦ g₂ (fun i : S₂ ↦ ω i)
  have h12_indep : IndepFun X₁ X₂ P := indepFun_infinitePi_sets h12 hg₁ hg₂
  let g₁₂ : ((S₁ ∪ S₂ : Set ι) → ℝ) → ℝ × ℝ := fun z ↦
    (g₁ (fun i : S₁ ↦ z ⟨i.1, Or.inl i.2⟩), g₂ (fun i : S₂ ↦ z ⟨i.1, Or.inr i.2⟩))
  have hg₁₂ : Measurable g₁₂ :=
    (hg₁.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).prodMk
      (hg₂.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _))
  have h0_12 : IndepFun X₀ (fun ω ↦ (X₁ ω, X₂ ω)) P :=
    indepFun_infinitePi_sets (Disjoint.union_right h01 h02) hg₀ hg₁₂
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  let T : Option (Fin 2) → Set ℝ := fun q ↦ if q ∈ S then sets q else Set.univ
  have hT_meas : ∀ q, MeasurableSet (T q) := fun q ↦ by
    dsimp only [T]; split_ifs with hq
    · exact hsets q hq
    · exact MeasurableSet.univ
  have hinter_eq : (⋂ q ∈ S, (Option.elim q X₀ ![X₁, X₂]) ⁻¹' sets q) =
      (X₀ ⁻¹' T none) ∩ ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (T (some 0) ×ˢ T (some 1))) := by
    ext ω
    simp only [Option.forall, Fin.forall_fin_two, Set.mem_iInter, Set.mem_preimage,
      Set.mem_inter_iff, Set.mem_prod, Option.elim_none, Option.elim_some,
      Matrix.cons_val_zero, Matrix.cons_val_one, T]
    by_cases h0 : none ∈ S <;> by_cases h1 : some 0 ∈ S <;> by_cases h2 : some 1 ∈ S <;>
      simp [h0, h1, h2]
  rw [hinter_eq, h0_12.measure_inter_preimage_eq_mul (T none) (T (some 0) ×ˢ T (some 1))
    (hT_meas none) ((hT_meas (some 0)).prod (hT_meas (some 1)))]
  have hpair_pre : ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (T (some 0) ×ˢ T (some 1))) =
      (X₁ ⁻¹' T (some 0)) ∩ (X₂ ⁻¹' T (some 1)) := by
    ext ω; simp
  rw [hpair_pre, h12_indep.measure_inter_preimage_eq_mul _ _ (hT_meas _) (hT_meas _)]
  have hprod_all :
      P (X₀ ⁻¹' T none) * (P (X₁ ⁻¹' T (some 0)) * P (X₂ ⁻¹' T (some 1))) =
        ∏ q : Option (Fin 2), P ((Option.elim q X₀ ![X₁, X₂]) ⁻¹' T q) := by
    simp [Fintype.prod_option, Fin.prod_univ_two]
  rw [hprod_all, ← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun q hq ↦ ?_
    simp only [T, ite_eq_left_iff.mpr fun h ↦ absurd hq h]; rfl
  · intro q _ hq
    simp [T, hq]

private lemma indepFun_optionFinTwo_head {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} (h : iIndepFun (Option.elim · X₀ ![X₁, X₂]) P)
    (h₀ : Measurable X₀) (h₁ : Measurable X₁) (h₂ : Measurable X₂) :
    IndepFun X₀ (fun ω ↦ (X₁ ω, X₂ ω)) P := by
  have h3 := iIndepFun.indepFun_finset {none} {some 0, some 1} (by decide) h fun q ↦ by
    rcases q with _ | i
    · exact h₀
    · fin_cases i <;> assumption
  exact h3.comp (measurable_pi_apply ⟨none, by simp⟩)
    ((measurable_pi_apply ⟨some 0, by simp⟩).prodMk (measurable_pi_apply ⟨some 1, by simp⟩))

private lemma indepFun_optionFinTwo_mid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} (h : iIndepFun (Option.elim · X₀ ![X₁, X₂]) P)
    (h₀ : Measurable X₀) (h₁ : Measurable X₁) (h₂ : Measurable X₂) :
    IndepFun X₁ (fun ω ↦ (X₂ ω, X₀ ω)) P := by
  have h3 := iIndepFun.indepFun_finset {some 0} {none, some 1} (by decide) h fun q ↦ by
    rcases q with _ | i
    · exact h₀
    · fin_cases i <;> assumption
  exact h3.comp (measurable_pi_apply ⟨some 0, by simp⟩)
    ((measurable_pi_apply ⟨some 1, by simp⟩).prodMk (measurable_pi_apply ⟨none, by simp⟩))

private lemma map_prod3_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₀ X₁ X₂ : Ω → ℝ} (h : iIndepFun (Option.elim · X₀ ![X₁, X₂]) P)
    (h₀ : Measurable X₀) (h₁ : Measurable X₁) (h₂ : Measurable X₂) :
    P.map (fun ω ↦ (X₀ ω, (X₁ ω, X₂ ω))) =
      (P.map X₀).prod ((P.map X₁).prod (P.map X₂)) := by
  have h12 : IndepFun X₁ X₂ P :=
    h.indepFun (show (some 0 : Option (Fin 2)) ≠ some 1 by decide)
  have h0_12 := indepFun_optionFinTwo_head h h₀ h₁ h₂
  rw [h0_12.map_prod_eq_prod_map_map h₀.aemeasurable (h₁.prodMk h₂).aemeasurable,
    h12.map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable]

end InfinitePiAndRademacher

section ThreeSummandMoments

private lemma holderTriple_of_pos {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p⁻¹ + q⁻¹ = r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) :=
  ⟨by rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_add (by positivity) (by positivity), h]⟩

private lemma holderTriple_two_two_one : ENNReal.HolderTriple 2 2 1 := by
  simpa using holderTriple_of_pos (p := 2) (q := 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  simpa using holderTriple_of_pos (p := 4) (q := 4) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma holderTriple_two_four_four_thirds : ENNReal.HolderTriple 2 4 (4 / 3) := by
  have h := holderTriple_of_pos (p := 2) (q := 4) (r := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at h

private lemma holderTriple_four_thirds_four_one : ENNReal.HolderTriple (4 / 3) 4 1 := by
  have h := holderTriple_of_pos (p := 4 / 3) (q := 4) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one] at h

private lemma memLp_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : MemLp U 4 P) : MemLp (fun ω ↦ U ω ^ 2) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have heq : (fun ω ↦ U ω ^ 2) = fun ω ↦ U ω * U ω := by ext ω; ring
  rw [heq]; exact hU.fun_mul hU

private lemma integrable_pow_four_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : MemLp U 4 P) : Integrable (fun ω ↦ U ω ^ 4) P := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have heq : (fun ω ↦ U ω ^ 4) = fun ω ↦ (U ω ^ 2) * (U ω ^ 2) := by ext ω; ring
  rw [heq]; exact (memLp_sq_of_memLp_four hU).integrable_mul (memLp_sq_of_memLp_four hU)

private lemma integrable_sq_mul_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 4 P) (hV : MemLp V 4 P) :
    Integrable (fun ω ↦ U ω ^ 2 * V ω ^ 2) P := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  exact (memLp_sq_of_memLp_four hU).integrable_mul (memLp_sq_of_memLp_four hV)

private lemma integrable_cube_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 4 P) (hV : MemLp V 4 P) :
    Integrable (fun ω ↦ U ω ^ 3 * V ω) P := by
  have : ENNReal.HolderTriple 2 4 (4 / 3) := holderTriple_two_four_four_thirds
  have : ENNReal.HolderTriple (4 / 3) 4 1 := holderTriple_four_thirds_four_one
  have hcb : MemLp (fun ω ↦ U ω ^ 3) (4 / 3 : ℝ≥0∞) P := by
    have heq : (fun ω ↦ U ω ^ 3) = fun ω ↦ U ω ^ 2 * U ω := by ext ω; ring
    rw [heq]; exact (memLp_sq_of_memLp_four hU).fun_mul hU
  exact hcb.integrable_mul hV

private lemma integrable_sq_mul_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V W : Ω → ℝ} (hU : MemLp U 4 P) (hV : MemLp V 4 P) (hW : MemLp W 4 P) :
    Integrable (fun ω ↦ U ω ^ 2 * V ω * W ω) P := by
  have : ENNReal.HolderTriple 2 4 (4 / 3) := holderTriple_two_four_four_thirds
  have : ENNReal.HolderTriple (4 / 3) 4 1 := holderTriple_four_thirds_four_one
  have hUV : MemLp (fun ω ↦ U ω ^ 2 * V ω) (4 / 3 : ℝ≥0∞) P :=
    (memLp_sq_of_memLp_four hU).fun_mul hV
  exact hUV.integrable_mul hW

private lemma integral_add3_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    ∫ ω, (f ω + (g ω + h ω)) ∂P = (∫ ω, f ω ∂P) + (∫ ω, g ω ∂P) + ∫ ω, h ω ∂P := by
  rw [integral_add (f := f) (g := fun ω ↦ g ω + h ω) hf (hg.add hh),
    integral_add (f := g) (g := h) hg hh]; ring

/-- Fourth-moment expansion for `A + B + C` when `A, B, C` are mutually independent, mean-zero,
and in `L⁴(P)`. -/
private lemma integral_add3_pow_four_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B C : Ω → ℝ} (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hAB : IndepFun A B P)
    (hAB_C : IndepFun (fun ω ↦ (A ω, B ω)) C P)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P)
    (hAm : MemLp A 4 P) (hBm : MemLp B 4 P) (hCm : MemLp C 4 P)
    (hA0 : ∫ ω, A ω ∂P = 0) (hB0 : ∫ ω, B ω ∂P = 0) (hC0 : ∫ ω, C ω ∂P = 0) :
    ∫ ω, (A ω + B ω + C ω) ^ 4 ∂P =
      (∫ ω, A ω ^ 4 ∂P) + (∫ ω, B ω ^ 4 ∂P) + (∫ ω, C ω ^ 4 ∂P) +
        6 * (∫ ω, A ω ^ 2 ∂P) * (∫ ω, B ω ^ 2 ∂P) +
        6 * (∫ ω, A ω ^ 2 ∂P) * (∫ ω, C ω ^ 2 ∂P) +
        6 * (∫ ω, B ω ^ 2 ∂P) * (∫ ω, C ω ^ 2 ∂P) := by
  have hAC : IndepFun A C P := hAB_C.comp measurable_fst measurable_id
  have hBC : IndepFun B C P := hAB_C.comp measurable_snd measurable_id
  have hint_sq_sq : ∀ {U V : Ω → ℝ}, IndepFun U V P → Measurable U → Measurable V →
      ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P = (∫ ω, U ω ^ 2 ∂P) * (∫ ω, V ω ^ 2 ∂P) :=
    fun {U V} hUV hUm hVm ↦ by
      have hsq : IndepFun (fun ω ↦ U ω ^ 2) (fun ω ↦ V ω ^ 2) P :=
        hUV.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      exact hsq.integral_fun_mul_eq_mul_integral
        (hUm.pow_const 2).aestronglyMeasurable (hVm.pow_const 2).aestronglyMeasurable
  have hint_cb_lin : ∀ {U V : Ω → ℝ}, IndepFun U V P → Measurable U → Measurable V →
      ∫ ω, V ω ∂P = 0 → ∫ ω, U ω ^ 3 * V ω ∂P = 0 := fun {U V} hUV hUm hVm hV0 ↦ by
    have hcb : IndepFun (fun ω ↦ U ω ^ 3) V P :=
      hUV.comp (measurable_id.pow_const 3) measurable_id
    rw [hcb.integral_fun_mul_eq_mul_integral
      (hUm.pow_const 3).aestronglyMeasurable hVm.aestronglyMeasurable, hV0, mul_zero]
  have hint_sq_ll1 : ∀ {U V W : Ω → ℝ},
      IndepFun (fun ω ↦ (U ω, V ω)) W P → Measurable U → Measurable V → Measurable W →
      ∫ ω, W ω ∂P = 0 → ∫ ω, U ω ^ 2 * V ω * W ω ∂P = 0 := fun {U V W} hUVW hUm hVm hWm hW0 ↦ by
    have hsq1 : IndepFun (fun ω ↦ U ω ^ 2 * V ω) W P :=
      hUVW.comp ((measurable_fst.pow_const 2).mul measurable_snd) measurable_id
    rw [hsq1.integral_fun_mul_eq_mul_integral
      ((hUm.pow_const 2).mul hVm).aestronglyMeasurable hWm.aestronglyMeasurable, hW0, mul_zero]
  have hint_sq_ll2 : ∀ {U V W : Ω → ℝ},
      IndepFun U (fun ω ↦ (V ω, W ω)) P → Measurable U → Measurable V → Measurable W →
      ∫ ω, U ω ∂P = 0 → ∫ ω, V ω ^ 2 * U ω * W ω ∂P = 0 := fun {U V W} hUVW hUm hVm hWm hU0 ↦ by
    have heq : (fun ω ↦ V ω ^ 2 * U ω * W ω) = fun ω ↦ U ω * (V ω ^ 2 * W ω) := by ext ω; ring
    have hsq2 : IndepFun U (fun ω ↦ V ω ^ 2 * W ω) P :=
      hUVW.comp measurable_id ((measurable_fst.pow_const 2).mul measurable_snd)
    rw [heq, hsq2.integral_fun_mul_eq_mul_integral
      hUm.aestronglyMeasurable ((hVm.pow_const 2).mul hWm).aestronglyMeasurable, hU0, zero_mul]
  have i4A := integrable_pow_four_of_memLp_four hAm
  have i4B := integrable_pow_four_of_memLp_four hBm
  have i4C := integrable_pow_four_of_memLp_four hCm
  have i22AB := (integrable_sq_mul_sq_of_memLp_four hAm hBm).const_mul 6
  have i22AC := (integrable_sq_mul_sq_of_memLp_four hAm hCm).const_mul 6
  have i22BC := (integrable_sq_mul_sq_of_memLp_four hBm hCm).const_mul 6
  have i31 : ∀ {U V : Ω → ℝ}, MemLp U 4 P → MemLp V 4 P →
      Integrable (fun ω ↦ 4 * (U ω ^ 3 * V ω)) P := fun hU hV ↦
    (integrable_cube_mul_of_memLp_four hU hV).const_mul 4
  have i211 : ∀ {U V W : Ω → ℝ}, MemLp U 4 P → MemLp V 4 P → MemLp W 4 P →
      Integrable (fun ω ↦ 12 * (U ω ^ 2 * V ω * W ω)) P := fun hU hV hW ↦
    (integrable_sq_mul_mul_of_memLp_four hU hV hW).const_mul 12
  let f1 : Ω → ℝ := fun ω ↦ A ω ^ 4 + (B ω ^ 4 + C ω ^ 4)
  let f2 : Ω → ℝ := fun ω ↦
    6 * (A ω ^ 2 * B ω ^ 2) + (6 * (A ω ^ 2 * C ω ^ 2) + 6 * (B ω ^ 2 * C ω ^ 2))
  let f31 : Ω → ℝ := fun ω ↦ 4 * (A ω ^ 3 * B ω) + (4 * (A ω ^ 3 * C ω) + 4 * (B ω ^ 3 * A ω))
  let f32 : Ω → ℝ := fun ω ↦ 4 * (B ω ^ 3 * C ω) + (4 * (C ω ^ 3 * A ω) + 4 * (C ω ^ 3 * B ω))
  let f4 : Ω → ℝ := fun ω ↦
    12 * (A ω ^ 2 * B ω * C ω) + (12 * (B ω ^ 2 * A ω * C ω) + 12 * (C ω ^ 2 * A ω * B ω))
  have hf1 : Integrable f1 P := i4A.add (i4B.add i4C)
  have hf2 : Integrable f2 P := i22AB.add (i22AC.add i22BC)
  have hf31 : Integrable f31 P := (i31 hAm hBm).add ((i31 hAm hCm).add (i31 hBm hAm))
  have hf32 : Integrable f32 P := (i31 hBm hCm).add ((i31 hCm hAm).add (i31 hCm hBm))
  have hf4 : Integrable f4 P := (i211 hAm hBm hCm).add ((i211 hBm hAm hCm).add (i211 hCm hAm hBm))
  have hsum : (fun ω ↦ (A ω + B ω + C ω) ^ 4) =
      fun ω ↦ (f1 ω + f2 ω) + ((f31 ω + f32 ω) + f4 ω) := by
    ext ω; dsimp only [f1, f2, f31, f32, f4]; ring
  have hcab : ∫ ω, C ω ^ 2 * A ω * B ω ∂P = 0 := by
    have heq : (fun ω ↦ C ω ^ 2 * A ω * B ω) = fun ω ↦ A ω * (B ω * C ω ^ 2) := by ext ω; ring
    have hpair : IndepFun A (fun ω ↦ B ω * C ω ^ 2) P :=
      hA_BC.comp measurable_id (measurable_fst.mul (measurable_snd.pow_const 2))
    rw [heq, hpair.integral_fun_mul_eq_mul_integral
      hA.aestronglyMeasurable (hB.mul (hC.pow_const 2)).aestronglyMeasurable, hA0, zero_mul]
  have hf3_zero : ∫ ω, (f31 ω + f32 ω) ∂P = 0 := by
    rw [integral_add (f := f31) (g := f32) hf31 hf32]
    dsimp only [f31, f32]
    rw [integral_add3_of_integrable (i31 hAm hBm) (i31 hAm hCm) (i31 hBm hAm),
      integral_add3_of_integrable (i31 hBm hCm) (i31 hCm hAm) (i31 hCm hBm)]
    simp only [integral_const_mul]
    rw [hint_cb_lin hAB hA hB hB0, hint_cb_lin hAC hA hC hC0, hint_cb_lin hAB.symm hB hA hA0,
      hint_cb_lin hBC hB hC hC0, hint_cb_lin hAC.symm hC hA hA0, hint_cb_lin hBC.symm hC hB hB0]
    ring
  have hf4_zero : ∫ ω, f4 ω ∂P = 0 := by
    dsimp only [f4]
    rw [integral_add3_of_integrable (i211 hAm hBm hCm) (i211 hBm hAm hCm) (i211 hCm hAm hBm)]
    simp only [integral_const_mul]
    rw [hint_sq_ll1 hAB_C hA hB hC hC0, hint_sq_ll2 hA_BC hA hB hC hA0, hcab]
    ring
  rw [hsum, integral_add (f := fun ω ↦ f1 ω + f2 ω) (g := fun ω ↦ (f31 ω + f32 ω) + f4 ω)
      (hf1.add hf2) ((hf31.add hf32).add hf4),
    integral_add (f := f1) (g := f2) hf1 hf2,
    integral_add (f := fun ω ↦ f31 ω + f32 ω) (g := f4) (hf31.add hf32) hf4,
    hf3_zero, hf4_zero, add_zero, add_zero]
  dsimp only [f1, f2]
  rw [integral_add3_of_integrable i4A i4B i4C, integral_add3_of_integrable i22AB i22AC i22BC]
  simp only [integral_const_mul, mul_assoc]
  rw [hint_sq_sq hAB hA hB, hint_sq_sq hAC hA hC, hint_sq_sq hBC hB hC]
  ring

/-- Mean, variance, and fourth-moment identities for `A + B + C` when `A, B, C` are mutually
independent, mean-zero, and have finite fourth moments. -/
private lemma add3_moments_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hAB : IndepFun A B P)
    (hAB_C : IndepFun (fun ω ↦ (A ω, B ω)) C P)
    (hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) P)
    (hAm : MemLp A 4 P) (hBm : MemLp B 4 P) (hCm : MemLp C 4 P)
    (hA0 : ∫ ω, A ω ∂P = 0) (hB0 : ∫ ω, B ω ∂P = 0) (hC0 : ∫ ω, C ω ∂P = 0) :
    MemLp (fun ω ↦ A ω + B ω + C ω) 4 P ∧
      ∫ ω, (A ω + B ω + C ω) ∂P = 0 ∧
      variance (fun ω ↦ A ω + B ω + C ω) P = variance A P + variance B P + variance C P ∧
      ∫ ω, (A ω + B ω + C ω) ^ 4 ∂P =
        (∫ ω, A ω ^ 4 ∂P) + (∫ ω, B ω ^ 4 ∂P) + (∫ ω, C ω ^ 4 ∂P) +
          6 * (∫ ω, A ω ^ 2 ∂P) * (∫ ω, B ω ^ 2 ∂P) +
          6 * (∫ ω, A ω ^ 2 ∂P) * (∫ ω, C ω ^ 2 ∂P) +
          6 * (∫ ω, B ω ^ 2 ∂P) * (∫ ω, C ω ^ 2 ∂P) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hAi : Integrable A P := hAm.integrable h14
  have hBi : Integrable B P := hBm.integrable h14
  have hCi : Integrable C P := hCm.integrable h14
  have hABi : Integrable (fun ω ↦ A ω + B ω) P := hAi.add hBi
  have hmean : ∫ ω, (A ω + B ω + C ω) ∂P = 0 := by
    rw [integral_add hABi hCi, integral_add hAi hBi, hA0, hB0, hC0]; ring
  have hAm2 : MemLp A 2 P := hAm.mono_exponent (by norm_num)
  have hBm2 : MemLp B 2 P := hBm.mono_exponent (by norm_num)
  have hCm2 : MemLp C 2 P := hCm.mono_exponent (by norm_num)
  have hABC_indep : IndepFun (fun ω ↦ A ω + B ω) C P :=
    hAB_C.comp (measurable_fst.add measurable_snd) measurable_id
  have hvar : variance (fun ω ↦ A ω + B ω + C ω) P =
      variance A P + variance B P + variance C P := by
    have h1 : variance (A + B) P = variance A P + variance B P := hAB.variance_add hAm2 hBm2
    have h2 : variance ((A + B) + C) P = variance (A + B) P + variance C P :=
      hABC_indep.variance_add (hAm2.add hBm2) hCm2
    change variance ((A + B) + C) P = _
    rw [h2, h1]
  exact ⟨(hAm.add hBm).add hCm, hmean, hvar,
    integral_add3_pow_four_of_indep hA hB hC hAB hAB_C hA_BC hAm hBm hCm hA0 hB0 hC0⟩

end ThreeSummandMoments

section NonVacuityWitness

private abbrev WitnessIdx := Fin 2 × ℕ × Fin 3 × ℕ
private abbrev WitnessOmega := WitnessIdx → ℝ

private abbrev witnessP : Measure WitnessOmega :=
  Measure.infinitePi fun _ : WitnessIdx ↦ rademacherMeasure

private abbrev radStream : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure

/-- Recursive binary Rademacher tree evaluator. -/
private def evalRad : ℕ → (ℕ → ℝ) → ℝ
  | 0, r => r 0
  | n + 1, r =>
      (1 / √2) * evalRad n (fun m ↦ r (2 * m + 1)) +
        (1 / √2) * evalRad n (fun m ↦ r (2 * m + 2)) +
        (1 / 4 : ℝ) ^ (n + 1) * r 0

private lemma measurable_evalRad : ∀ n : ℕ, Measurable (evalRad n)
  | 0 => measurable_pi_apply 0
  | n + 1 => by
      have hL : Measurable (fun r : ℕ → ℝ ↦ evalRad n fun m ↦ r (2 * m + 1)) :=
        (measurable_evalRad n).comp (Measurable.of_eval fun m ↦ measurable_pi_apply (2 * m + 1))
      have hR : Measurable (fun r : ℕ → ℝ ↦ evalRad n fun m ↦ r (2 * m + 2)) :=
        (measurable_evalRad n).comp (Measurable.of_eval fun m ↦ measurable_pi_apply (2 * m + 2))
      exact ((measurable_const.mul hL).add (measurable_const.mul hR)).add
        (measurable_const.mul (measurable_pi_apply 0))

private abbrev witnessCopy (s : Fin 2) (n : ℕ) (i : Fin 2) (ω : WitnessOmega) : ℝ :=
  evalRad n fun m ↦ ω (s, n, i.succ, m)

private abbrev witnessNoise (s : Fin 2) (n : ℕ) (ω : WitnessOmega) : ℝ :=
  (1 / 4 : ℝ) ^ (n + 1) * ω (s, n, 0, 0)

private abbrev witnessVar (s : Fin 2) : ℕ → WitnessOmega → ℝ
  | 0, ω => ω (s, 0, 0, 1)
  | n + 1, ω =>
      (1 / √2) * witnessCopy s n 0 ω + (1 / √2) * witnessCopy s n 1 ω + witnessNoise s n ω

private abbrev witnessWeight : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / √2
private abbrev witnessWeightLim : Fin 2 → ℝ := fun _ ↦ 1 / √2

private lemma measurable_witnessCopy (s : Fin 2) (n : ℕ) (i : Fin 2) :
    Measurable (witnessCopy s n i) :=
  (measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private lemma measurable_witnessNoise (s : Fin 2) (n : ℕ) :
    Measurable (witnessNoise s n) :=
  measurable_const.mul (measurable_pi_apply _)

private lemma measurable_witnessVar (s : Fin 2) : ∀ n : ℕ, Measurable (witnessVar s n)
  | 0 => measurable_pi_apply _
  | n + 1 =>
      ((measurable_const.mul (measurable_witnessCopy s n 0)).add
        (measurable_const.mul (measurable_witnessCopy s n 1))).add
        (measurable_witnessNoise s n)

private lemma witnessCopy_hasLaw_evalRad (s : Fin 2) (n : ℕ) (i : Fin 2) :
    HasLaw (witnessCopy s n i) (radStream.map (evalRad n)) witnessP where
  aemeasurable := (measurable_witnessCopy s n i).aemeasurable
  map_eq := by
    have hinj : Function.Injective (fun m : ℕ ↦ (s, n, i.succ, m)) := fun _ _ h ↦
      congr_arg (fun x ↦ x.2.2.2) h
    have hmp := measurePreserving_pull_infinitePi (ν := rademacherMeasure) hinj
    change (witnessP.map (evalRad n ∘ fun ω m ↦ ω (s, n, i.succ, m))) = radStream.map (evalRad n)
    rw [← Measure.map_map (measurable_evalRad n) hmp.measurable, hmp.map_eq]

private lemma witnessStep_iIndepFun (s : Fin 2) (n : ℕ) :
    iIndepFun (Option.elim · (fun ω : WitnessOmega ↦ ω (s, n, 0, 0))
      ![witnessCopy s n 0, witnessCopy s n 1]) witnessP := by
  refine iIndepFun_infinitePi_optionFinTwo
    (S₀ := {(s, n, 0, 0)})
    (S₁ := {idx | idx.1 = s ∧ idx.2.1 = n ∧ idx.2.2.1 = 1})
    (S₂ := {idx | idx.1 = s ∧ idx.2.1 = n ∧ idx.2.2.1 = 2})
    ?_ ?_ ?_
    (g₀ := fun z ↦ z ⟨(s, n, 0, 0), rfl⟩)
    (g₁ := fun z ↦ evalRad n fun m ↦ z ⟨(s, n, 1, m), ⟨rfl, rfl, rfl⟩⟩)
    (g₂ := fun z ↦ evalRad n fun m ↦ z ⟨(s, n, 2, m), ⟨rfl, rfl, rfl⟩⟩)
    (measurable_pi_apply _)
    ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  · rw [Set.disjoint_singleton_left]; simp
  · rw [Set.disjoint_singleton_left]; simp
  · rw [Set.disjoint_left]; intro idx h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1.2.2] at h2; exact absurd h2.2.2 (by decide)

private lemma witnessVar_hasLaw_evalRad (s : Fin 2) :
    ∀ n : ℕ, HasLaw (witnessVar s n) (radStream.map (evalRad n)) witnessP
  | 0 => {
      aemeasurable := (measurable_witnessVar s 0).aemeasurable
      map_eq := by
        change witnessP.map (fun ω : WitnessOmega ↦ ω (s, 0, 0, 1)) =
          radStream.map (fun r : ℕ → ℝ ↦ r 0)
        rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  | n + 1 => {
      aemeasurable := (measurable_witnessVar s (n + 1)).aemeasurable
      map_eq := by
        let ψ : ℝ × ℝ × ℝ → ℝ := fun t ↦
          (1 / √2) * t.2.1 + (1 / √2) * t.2.2 + (1 / 4 : ℝ) ^ (n + 1) * t.1
        have hψ : Measurable ψ :=
          ((measurable_const.mul (measurable_fst.comp measurable_snd)).add
            (measurable_const.mul (measurable_snd.comp measurable_snd))).add
            (measurable_const.mul measurable_fst)
        let T_P : WitnessOmega → ℝ × ℝ × ℝ := fun ω ↦
          (ω (s, n, 0, 0), (witnessCopy s n 0 ω, witnessCopy s n 1 ω))
        let T_R : (ℕ → ℝ) → ℝ × ℝ × ℝ := fun r ↦
          (r 0, (evalRad n (fun m ↦ r (2 * m + 1)), evalRad n (fun m ↦ r (2 * m + 2))))
        have hT_P_meas : Measurable T_P :=
          (measurable_pi_apply _).prodMk
            ((measurable_witnessCopy s n 0).prodMk (measurable_witnessCopy s n 1))
        have hT_R_meas : Measurable T_R :=
          (measurable_pi_apply 0).prodMk
            (((measurable_evalRad n).comp
              (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).prodMk
              ((measurable_evalRad n).comp
                (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))
        have hT_P_indep := witnessStep_iIndepFun s n
        have hT_R_indep : iIndepFun (Option.elim · (fun r : ℕ → ℝ ↦ r 0)
            ![fun r ↦ evalRad n (fun m ↦ r (2 * m + 1)),
              fun r ↦ evalRad n (fun m ↦ r (2 * m + 2))]) radStream := by
          refine iIndepFun_infinitePi_optionFinTwo
            (S₀ := {0}) (S₁ := Set.range fun m : ℕ ↦ 2 * m + 1)
            (S₂ := Set.range fun m : ℕ ↦ 2 * m + 2)
            ?_ ?_ ?_
            (g₀ := fun z ↦ z ⟨0, rfl⟩)
            (g₁ := fun z ↦ evalRad n fun m ↦ z ⟨2 * m + 1, ⟨m, rfl⟩⟩)
            (g₂ := fun z ↦ evalRad n fun m ↦ z ⟨2 * m + 2, ⟨m, rfl⟩⟩)
            (measurable_pi_apply _)
            ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
            ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
          · rw [Set.disjoint_singleton_left]; rintro ⟨m, hm⟩; dsimp only at hm; omega
          · rw [Set.disjoint_singleton_left]; rintro ⟨m, hm⟩; dsimp only at hm; omega
          · rw [Set.disjoint_left]; rintro _ ⟨m₁, rfl⟩ ⟨m₂, hm₂⟩; dsimp only at hm₂; omega
        have hlaw_P : witnessP.map T_P =
            rademacherMeasure.prod
              ((radStream.map (evalRad n)).prod (radStream.map (evalRad n))) := by
          rw [map_prod3_of_iIndepFun hT_P_indep (measurable_pi_apply _)
            (measurable_witnessCopy s n 0) (measurable_witnessCopy s n 1),
            Measure.infinitePi_map_eval, (witnessCopy_hasLaw_evalRad s n 0).map_eq,
            (witnessCopy_hasLaw_evalRad s n 1).map_eq]
        have hlaw_R : radStream.map T_R =
            rademacherMeasure.prod
              ((radStream.map (evalRad n)).prod (radStream.map (evalRad n))) := by
          have hinj1 : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by
            dsimp only at h; omega
          have hinj2 : Function.Injective (fun m : ℕ ↦ 2 * m + 2) := fun _ _ h ↦ by
            dsimp only at h; omega
          have hmp1 := measurePreserving_pull_infinitePi (ν := rademacherMeasure) hinj1
          have hmp2 := measurePreserving_pull_infinitePi (ν := rademacherMeasure) hinj2
          have hm1 : radStream.map (evalRad n ∘ fun r m ↦ r (2 * m + 1)) =
              radStream.map (evalRad n) := by
            rw [← Measure.map_map (measurable_evalRad n) hmp1.measurable, hmp1.map_eq]
          have hm2 : radStream.map (evalRad n ∘ fun r m ↦ r (2 * m + 2)) =
              radStream.map (evalRad n) := by
            rw [← Measure.map_map (measurable_evalRad n) hmp2.measurable, hmp2.map_eq]
          rw [map_prod3_of_iIndepFun hT_R_indep (measurable_pi_apply 0)
            ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
            ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)),
            Measure.infinitePi_map_eval]
          exact congrArg (rademacherMeasure.prod ·) (congrArg₂ Measure.prod hm1 hm2)
        have hP_eq : witnessVar s (n + 1) = ψ ∘ T_P := by
          ext ω; rfl
        have hR_eq : evalRad (n + 1) = ψ ∘ T_R := by
          ext r; simp [evalRad, ψ, T_R]
        rw [hP_eq, hR_eq, ← Measure.map_map hψ hT_P_meas, ← Measure.map_map hψ hT_R_meas,
          hlaw_P, hlaw_R] }

private lemma witnessVar_identDistrib_copy (s : Fin 2) (n : ℕ) (i : Fin 2) :
    IdentDistrib (witnessCopy s n i) (witnessVar s n) witnessP witnessP where
  aemeasurable_fst := (measurable_witnessCopy s n i).aemeasurable
  aemeasurable_snd := (measurable_witnessVar s n).aemeasurable
  map_eq := (witnessCopy_hasLaw_evalRad s n i).map_eq.trans
    (witnessVar_hasLaw_evalRad s n).map_eq.symm

private lemma witnessVar_identDistrib_sides (n : ℕ) :
    IdentDistrib (witnessVar 0 n) (witnessVar 1 n) witnessP witnessP where
  aemeasurable_fst := (measurable_witnessVar 0 n).aemeasurable
  aemeasurable_snd := (measurable_witnessVar 1 n).aemeasurable
  map_eq := (witnessVar_hasLaw_evalRad 0 n).map_eq.trans
    (witnessVar_hasLaw_evalRad 1 n).map_eq.symm

private def sliceVar : ℕ → ((ℕ × Fin 3 × ℕ) → ℝ) → ℝ
  | 0, z => z (0, 0, 1)
  | n + 1, z =>
      (1 / √2) * evalRad n (fun m ↦ z (n, (0 : Fin 2).succ, m)) +
        (1 / √2) * evalRad n (fun m ↦ z (n, (1 : Fin 2).succ, m)) +
        (1 / 4 : ℝ) ^ (n + 1) * z (n, 0, 0)

private lemma measurable_sliceVar : ∀ n : ℕ, Measurable (sliceVar n)
  | 0 => measurable_pi_apply _
  | n + 1 =>
      ((measurable_const.mul ((measurable_evalRad n).comp
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _))).add
        (measurable_const.mul ((measurable_evalRad n).comp
          (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))).add
        (measurable_const.mul (measurable_pi_apply _))

private lemma witnessVar_iIndepFun (s : Fin 2) (n : ℕ) :
    iIndepFun (Option.elim · (witnessVar s n) (witnessCopy s n)) witnessP := by
  let S₀ : Set WitnessIdx := {idx | idx.1 = s ∧ idx.2.1 ≤ n ∧ (idx.2.1 < n ∨ idx.2.2.1 = 0)}
  have hdisj0 : ∀ k : Fin 3, k ≠ 0 →
      Disjoint S₀ {idx | idx.1 = s ∧ idx.2.1 = n ∧ idx.2.2.1 = k} := by
    intro k hk; rw [Set.disjoint_left]; intro idx h0 hk'
    simp only [S₀, Set.mem_ofPred_eq] at h0 hk'
    rcases h0.2.2 with hlt | h0'
    · exact Nat.ne_of_lt hlt hk'.2.1
    · exact hk (hk'.2.2.symm.trans h0')
  have heq : (fun q : Option (Fin 2) ↦ q.elim (witnessVar s n) (witnessCopy s n)) =
      fun q ↦ q.elim
        (fun ω : WitnessOmega ↦ sliceVar n fun t ↦
          if t.1 ≤ n ∧ (t.1 < n ∨ t.2.1 = 0) then ω (s, t) else 0)
        ![witnessCopy s n 0, witnessCopy s n 1] := by
    ext q ω; rcases q with _ | i
    · cases n with
      | zero => simp only [Option.elim_none, sliceVar, le_refl, lt_self_iff_false, false_or,
          and_self, ↓reduceIte]
      | succ m =>
          simp only [Option.elim_none, sliceVar, witnessVar, witnessCopy, witnessNoise,
            Nat.lt_succ_self, Nat.le_of_lt, or_true, true_or, and_self, ↓reduceIte,
            Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    · fin_cases i <;> rfl
  rw [heq]
  refine iIndepFun_infinitePi_optionFinTwo
    (μ := fun _ : WitnessIdx ↦ rademacherMeasure)
    (S₀ := S₀)
    (S₁ := {idx | idx.1 = s ∧ idx.2.1 = n ∧ idx.2.2.1 = 1})
    (S₂ := {idx | idx.1 = s ∧ idx.2.1 = n ∧ idx.2.2.1 = 2})
    (hdisj0 1 (by decide)) (hdisj0 2 (by decide)) ?_
    (g₀ := fun z ↦ sliceVar n fun t ↦
      if h : t.1 ≤ n ∧ (t.1 < n ∨ t.2.1 = 0) then z ⟨(s, t), ⟨rfl, h⟩⟩ else 0)
    (g₁ := fun z ↦ evalRad n fun m ↦ z ⟨(s, n, 1, m), ⟨rfl, rfl, rfl⟩⟩)
    (g₂ := fun z ↦ evalRad n fun m ↦ z ⟨(s, n, 2, m), ⟨rfl, rfl, rfl⟩⟩)
    ?_
    ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    ((measurable_evalRad n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  · rw [Set.disjoint_left]; intro idx h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1.2.2] at h2; exact absurd h2.2.2 (by decide)
  · refine (measurable_sliceVar n).comp (Measurable.of_eval fun t ↦ ?_)
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const

private lemma witness_isApproxLinearRecursion (s : Fin 2) :
    IsApproxLinearRecursion witnessP (witnessVar s) (witnessCopy s) witnessWeight
      (witnessNoise s) := by
  rw [isApproxLinearRecursion_iff]
  refine ⟨le_rfl, fun n ↦ (measurable_witnessVar s n).aemeasurable,
    fun n i ↦ (measurable_witnessCopy s n i).aemeasurable,
    fun n ↦ (measurable_witnessNoise s n).aemeasurable,
    fun n ω ↦ ?_, witnessVar_iIndepFun s, witnessVar_identDistrib_copy s⟩
  simp [Fin.sum_univ_two]

private lemma witness_indepTwoRecursions :
    IndepTwoRecursions witnessP (witnessVar 0) (witnessCopy 0) (witnessNoise 0)
      (witnessVar 1) (witnessCopy 1) (witnessNoise 1) := by
  rw [indepTwoRecursions_iff]
  intro n
  have hdisj : Disjoint {idx : WitnessIdx | idx.1 = 0} {idx : WitnessIdx | idx.1 = 1} := by
    rw [Set.disjoint_left]; intro idx h0 h1; exact absurd (h0.symm.trans h1) (by decide)
  let Φ (s : Fin 2) (z : ({idx : WitnessIdx | idx.1 = s} : Set WitnessIdx) → ℝ) :
      ℝ × (Fin 2 → ℝ) × ℝ :=
    (sliceVar n (fun t ↦ z ⟨(s, t), rfl⟩),
      fun i ↦ evalRad n (fun m ↦ z ⟨(s, n, i.succ, m), rfl⟩),
      (1 / 4 : ℝ) ^ (n + 1) * z ⟨(s, n, 0, 0), rfl⟩)
  have hΦ : ∀ s : Fin 2, Measurable (Φ s) := fun s ↦
    ((measurable_sliceVar n).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).prodMk
      ((Measurable.of_eval fun _ ↦ (measurable_evalRad n).comp
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).prodMk
        (measurable_const.mul (measurable_pi_apply _)))
  have heq : ∀ s : Fin 2,
      (fun ω : WitnessOmega ↦
        (witnessVar s n ω, (fun i ↦ witnessCopy s n i ω), witnessNoise s n ω)) =
      fun ω ↦ Φ s (fun i : ({idx : WitnessIdx | idx.1 = s} : Set WitnessIdx) ↦ ω i) := fun s ↦
    funext fun ω ↦ by cases n <;> rfl
  rw [heq 0, heq 1]
  exact indepFun_infinitePi_sets (μ := fun _ : WitnessIdx ↦ rademacherMeasure) hdisj (hΦ 0) (hΦ 1)

private lemma witnessNoise_moments (s : Fin 2) (n : ℕ) :
    MemLp (witnessNoise s n) 4 witnessP ∧
      ∫ ω, witnessNoise s n ω ∂witnessP = 0 ∧
      variance (witnessNoise s n) witnessP = (1 / 16 : ℝ) ^ (n + 1) ∧
      ∫ ω, witnessNoise s n ω ^ 4 ∂witnessP = (1 / 256 : ℝ) ^ (n + 1) := by
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : WitnessIdx ↦ rademacherMeasure) (s, n, 0, 0)
  have hlaw : HasLaw (fun ω : WitnessOmega ↦ ω (s, n, 0, 0)) rademacherMeasure witnessP :=
    ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  have hid : MemLp (fun ω : WitnessOmega ↦ ω (s, n, 0, 0)) 4 witnessP :=
    (memLp_iff_of_hasLaw (p := 4) hlaw).2 (memLp_id_rademacher 4)
  refine ⟨hid.const_mul _, ?_, ?_, ?_⟩
  · rw [integral_const_mul, hlaw.integral_eq, integral_id_rademacher, mul_zero]
  · rw [variance_const_mul, hlaw.variance_eq, variance_id_rademacher, mul_one,
      ← pow_mul, show (n + 1) * 2 = 2 * (n + 1) by ring, pow_mul]; norm_num
  · have heq : (fun ω ↦ witnessNoise s n ω ^ 4) =
        fun ω ↦ ((1 / 4 : ℝ) ^ (n + 1)) ^ 4 * (fun x : ℝ ↦ x ^ 4) (ω (s, n, 0, 0)) := by
      ext ω; simp [mul_pow]
    rw [heq, integral_const_mul,
      ← integral_map (f := fun x : ℝ ↦ x ^ 4) hlaw.aemeasurable (by fun_prop), hlaw.map_eq,
      integral_pow_four_rademacher, mul_one,
      ← pow_mul, show (n + 1) * 4 = 4 * (n + 1) by ring, pow_mul]; norm_num

private lemma witnessVar_moments (s : Fin 2) :
    ∀ n : ℕ,
      MemLp (witnessVar s n) 4 witnessP ∧
      ∫ ω, witnessVar s n ω ∂witnessP = 0 ∧
      1 ≤ variance (witnessVar s n) witnessP ∧
      variance (witnessVar s n) witnessP ≤ 2 - (1 / 2 : ℝ) ^ n ∧
      ∫ ω, witnessVar s n ω ^ 4 ∂witnessP ≤ 16
  | 0 => by
      have hmp := measurePreserving_eval_infinitePi
        (fun _ : WitnessIdx ↦ rademacherMeasure) (s, 0, 0, 1)
      have hlaw : HasLaw (witnessVar s 0) rademacherMeasure witnessP :=
        ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
      refine ⟨(memLp_iff_of_hasLaw (p := 4) hlaw).2 (memLp_id_rademacher 4), ?_, ?_, ?_, ?_⟩
      · rw [hlaw.integral_eq, integral_id_rademacher]
      · rw [hlaw.variance_eq, variance_id_rademacher]
      · rw [hlaw.variance_eq, variance_id_rademacher]; norm_num
      · change ∫ ω, (fun x : ℝ ↦ x ^ 4) (witnessVar s 0 ω) ∂witnessP ≤ 16
        rw [← integral_map (f := fun x : ℝ ↦ x ^ 4) hlaw.aemeasurable (by fun_prop), hlaw.map_eq,
          integral_pow_four_rademacher]; norm_num
  | n + 1 => by
      obtain ⟨hXm, hX0, hXv1, hXv2, hX4⟩ := witnessVar_moments s n
      obtain ⟨hNm, hN0, hNv, hN4⟩ := witnessNoise_moments s n
      have hCm : ∀ i : Fin 2, MemLp (witnessCopy s n i) 4 witnessP := fun i ↦
        memLp_of_identDistrib (p := 4) (witnessVar_identDistrib_copy s n i) hXm
      have hC0 : ∀ i : Fin 2, ∫ ω, witnessCopy s n i ω ∂witnessP = 0 :=
        fun i ↦ (witnessVar_identDistrib_copy s n i).integral_eq.trans hX0
      have hCv : ∀ i : Fin 2,
          variance (witnessCopy s n i) witnessP = variance (witnessVar s n) witnessP :=
        fun i ↦ (witnessVar_identDistrib_copy s n i).variance_eq
      have hC4 : ∀ i : Fin 2,
          ∫ ω, witnessCopy s n i ω ^ 4 ∂witnessP = ∫ ω, witnessVar s n ω ^ 4 ∂witnessP :=
        fun i ↦
          ((witnessVar_identDistrib_copy s n i).comp (measurable_id.pow_const 4)).integral_eq
      have hC2 : ∀ i : Fin 2,
          ∫ ω, witnessCopy s n i ω ^ 2 ∂witnessP = variance (witnessVar s n) witnessP := by
        intro i; rw [← hCv i, variance_eq_sub ((hCm i).mono_exponent (by norm_num))]
        dsimp only [Pi.pow_apply]; rw [hC0 i]; ring
      have hN2 : ∫ ω, witnessNoise s n ω ^ 2 ∂witnessP = (1 / 16 : ℝ) ^ (n + 1) := by
        rw [← hNv, variance_eq_sub (hNm.mono_exponent (by norm_num))]
        dsimp only [Pi.pow_apply]; rw [hN0]; ring
      let A : WitnessOmega → ℝ := fun ω ↦ (1 / √2) * witnessCopy s n 0 ω
      let B : WitnessOmega → ℝ := fun ω ↦ (1 / √2) * witnessCopy s n 1 ω
      let C : WitnessOmega → ℝ := witnessNoise s n
      have hAB_ind : IndepFun A B witnessP :=
        ((witnessVar_iIndepFun s n).indepFun
          (show (some 0 : Option (Fin 2)) ≠ some 1 by decide)).comp
          (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
      have hAB_C : IndepFun (fun ω ↦ (A ω, B ω)) C witnessP :=
        (indepFun_optionFinTwo_head (witnessStep_iIndepFun s n)
          (measurable_pi_apply _) (measurable_witnessCopy s n 0)
          (measurable_witnessCopy s n 1)).symm.comp
          ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))
          (measurable_const.mul measurable_id)
      have hA_BC : IndepFun A (fun ω ↦ (B ω, C ω)) witnessP :=
        (indepFun_optionFinTwo_mid (witnessStep_iIndepFun s n)
          (measurable_pi_apply _) (measurable_witnessCopy s n 0)
          (measurable_witnessCopy s n 1)).comp
          (measurable_const.mul measurable_id)
          ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))
      obtain ⟨hmem, hmean, hvar, hfourth⟩ := add3_moments_of_indep
        (A := A) (B := B) (C := C)
        (measurable_const.mul (measurable_witnessCopy s n 0))
        (measurable_const.mul (measurable_witnessCopy s n 1))
        (measurable_witnessNoise s n)
        hAB_ind hAB_C hA_BC
        ((hCm 0).const_mul _) ((hCm 1).const_mul _) hNm
        (by dsimp only [A]; rw [integral_const_mul, hC0 0, mul_zero])
        (by dsimp only [B]; rw [integral_const_mul, hC0 1, mul_zero])
        hN0
      have hhalf : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, sq_sqrt (by norm_num)]
      have hquarter : (1 / √2) ^ 4 = (1 / 4 : ℝ) := by
        rw [show (1 / √2) ^ 4 = ((1 / √2) ^ 2) ^ 2 by ring, hhalf]; norm_num
      have hvar_eq : variance (witnessVar s (n + 1)) witnessP =
          variance (witnessVar s n) witnessP + (1 / 16 : ℝ) ^ (n + 1) := by
        change variance (fun ω ↦ A ω + B ω + C ω) witnessP = _
        rw [hvar]; simp only [A, B, C, variance_const_mul, hhalf, hCv 0, hCv 1, hNv]; ring
      have hpow16_le_pow2 : (1 / 16 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (n + 1)
      have hpow16_le_one : (1 / 16 : ℝ) ^ (n + 1) ≤ 1 / 16 := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have hpow256_le_one : (1 / 256 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hv_nonneg : 0 ≤ variance (witnessVar s n) witnessP := by linarith
      have hv_le_two : variance (witnessVar s n) witnessP ≤ 2 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      refine ⟨hmem, hmean, ?_, ?_, ?_⟩
      · rw [hvar_eq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (n + 1)]
      · rw [hvar_eq]
        have h2n : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
        linarith
      · change ∫ ω, (A ω + B ω + C ω) ^ 4 ∂witnessP ≤ 16
        rw [hfourth]
        simp only [A, B, mul_pow, integral_const_mul, hquarter, hhalf, hC4, hC2]
        simp only [C, hN4, hN2]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (n + 1)]

private lemma witness_hasLinearLimit : HasLinearLimit witnessWeight witnessWeightLim := by
  rw [hasLinearLimit_iff]
  refine ⟨fun _ ↦ tendsto_const_nhds, 0, 1, by decide, ?_, ?_⟩ <;> simp

private lemma witness_lambdaSq_lim : lambdaSq witnessWeightLim = 1 := by
  simp only [lambdaSq_def, Fin.sum_univ_two, div_pow, one_pow,
    sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

private lemma witness_cond1 (s : Fin 2) :
    LinearRecursionCond1 witnessP (witnessVar s) witnessWeight (witnessNoise s)
      witnessWeightLim (1 / 16) (1 / 2) 1 1 := by
  rw [linearRecursionCond1_iff]
  refine ⟨witness_hasLinearLimit, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ ?_⟩
  obtain ⟨hXm, _, hXv1, _, _⟩ := witnessVar_moments s n
  obtain ⟨hNm, _, hNv, _⟩ := witnessNoise_moments s n
  refine ⟨hXm.mono_exponent (by norm_num), hNm.mono_exponent (by norm_num), ?_, ?_⟩
  · rw [witness_lambdaSq_lim]; simp only [one_pow, one_mul, mul_one]
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 - 1 / 16) (by norm_num) (n := 2 * n)]
  · rw [witness_lambdaSq_lim, hNv]; simp only [one_pow, one_mul, mul_one]
    have h1 : (1 / 16 : ℝ) ^ (n + 1) ≤ (1 / 16 : ℝ) ^ n :=
      mul_le_of_le_one_right (pow_nonneg (by norm_num) n) (by norm_num)
    have h2 : (1 / 16 : ℝ) ^ n ≤ (1 - (1 / 2 : ℝ)) ^ (2 * n) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    linarith

private lemma witness_cond2 (s : Fin 2) :
    LinearRecursionCond2 witnessP (witnessVar s) (witnessNoise s)
      witnessWeightLim (1 / 16) (1 / 2) 0 (1 / 2) 2 1 := by
  rw [linearRecursionCond2_iff]
  refine ⟨le_rfl, by norm_num, ?_, ?_, by norm_num, by norm_num, fun n ↦ ?_⟩
  · rw [phi2_def]; norm_num
  · rw [phi4_def]; norm_num
  · obtain ⟨hXm, hX0, _, _, hX4⟩ := witnessVar_moments s n
    obtain ⟨hNm, hN0, _, hN4⟩ := witnessNoise_moments s n
    refine ⟨hXm, hNm, ?_, ?_⟩
    · simp only [hX0, sub_zero, witness_lambdaSq_lim, one_pow, add_zero, mul_one]; linarith
    · simp only [hN0, sub_zero, witness_lambdaSq_lim, one_pow, one_mul, hN4]
      have h1 : (1 / 256 : ℝ) ^ (n + 1) ≤ (1 / 256 : ℝ) ^ n :=
        mul_le_of_le_one_right (pow_nonneg (by norm_num) n) (by norm_num)
      have h2 : (1 / 256 : ℝ) ^ n ≤ (1 - (1 / 2 : ℝ)) ^ (4 * n) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      linarith

private lemma witness_init_ne_gaussianReal (s : Fin 2) :
    witnessP.map (stdize witnessP (witnessVar s 0)) ≠ gaussianReal 0 1 := by
  have hev : radStream.map (evalRad 0) = rademacherMeasure := Measure.infinitePi_map_eval _ 0
  have hstd : stdize witnessP (witnessVar s 0) = witnessVar s 0 := by
    ext ω; rw [stdize_def, (witnessVar_moments s 0).2.1,
      (witnessVar_hasLaw_evalRad s 0).variance_eq, hev, variance_id_rademacher,
      sqrt_one, sub_zero, div_one]
  rw [hstd, (witnessVar_hasLaw_evalRad s 0).map_eq, hev]; exact rademacherMeasure_ne_gaussianReal

/-- Joint non-vacuity witness for the two-effect normal approximation theorem
(`arXiv:1911.06444v1`, Theorem 1.4): there exists a genuine
non-Gaussian, non-degenerate two-effect linear recursion system satisfying
`IsApproxLinearRecursion`, `IndepTwoRecursions`, `LinearRecursionCond1`, `LinearRecursionCond2`,
`psiCoeff < 1`, and the variance balance condition for all `n : ℕ`. -/
public theorem exists_nonvacuous_twoEffect_system :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (k l : ℕ) (X : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ)
      (a : ℕ → Fin k → ℝ) (Δ : ℕ → Ω → ℝ) (aLim : Fin k → ℝ)
      (Y : ℕ → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
      (b : ℕ → Fin l → ℝ) (Λ : ℕ → Ω → ℝ) (bLim : Fin l → ℝ)
      (δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ)
      (δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ),
      IsApproxLinearRecursion P X Xcopy a Δ ∧
        IsApproxLinearRecursion P Y Ycopy b Λ ∧
        IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ ∧
        LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2 ∧
        LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2 ∧
        LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4 ∧
        LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4 ∧
        psiCoeff δY2 δX2 δX4 δΛ2 < 1 ∧
        psiCoeff δX2 δY2 δY4 δΔ2 < 1 ∧
        (∀ n : ℕ, |variance (X n) P - variance (Y n) P| ≤
          (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n))) ∧
        (∀ n : ℕ, 0 < variance (X n) P ∧ 0 < variance (Y n) P) ∧
        P.map (stdize P (X 0)) ≠ gaussianReal 0 1 ∧
        P.map (stdize P (Y 0)) ≠ gaussianReal 0 1 := by
  refine ⟨WitnessOmega, inferInstance, witnessP, inferInstance, 2, 2,
    witnessVar 0, witnessCopy 0, witnessWeight, witnessNoise 0, witnessWeightLim,
    witnessVar 1, witnessCopy 1, witnessWeight, witnessNoise 1, witnessWeightLim,
    1 / 16, 1 / 2, 1, 1, 0, 1 / 2, 2, 1,
    1 / 16, 1 / 2, 1, 1, 0, 1 / 2, 2, 1,
    witness_isApproxLinearRecursion 0, witness_isApproxLinearRecursion 1,
    witness_indepTwoRecursions, witness_cond1 0, witness_cond1 1,
    witness_cond2 0, witness_cond2 1, ?_, ?_, ?_, ?_,
    witness_init_ne_gaussianReal 0, witness_init_ne_gaussianReal 1⟩
  · rw [psiCoeff_def]; norm_num
  · rw [psiCoeff_def]; norm_num
  · intro n; rw [(witnessVar_identDistrib_sides n).variance_eq, sub_self, abs_zero]
    exact div_nonneg (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
      (le_max_of_le_left (lambdaSq_nonneg _))
  · intro n; exact ⟨by linarith [(witnessVar_moments 0 n).2.2.1],
      by linarith [(witnessVar_moments 1 n).2.2.1]⟩

end NonVacuityWitness

end Papers.arxiv_1911_06444
