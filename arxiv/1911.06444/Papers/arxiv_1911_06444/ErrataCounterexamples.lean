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

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Moments
import Papers.arxiv_1911_06444.AuxiliaryBounds
import Papers.arxiv_1911_06444.SteinZeroBiasBridge

/-!
# Formalization Notes: Statement Discrepancy Characterization and Counterexamples

Formal definitions and counterexamples on genuine two-effect linear recursion systems satisfying
all standing hypotheses of `arXiv:1911.06444v1` (proved under standard Lean axioms):
1. `Papers.arxiv_1911_06444.gammaTermYPrinted`, `Papers.arxiv_1911_06444.gammaSumPrinted`,
   `Papers.arxiv_1911_06444.erratum1_printed_decomposition_iff`, and
   `Papers.arxiv_1911_06444.erratum1_counterexample`: characterization and explicit
   counterexample for the printed `Γ_{Y,Λ,n}` formula on line 836 of `arXiv:1911.06444v1`.
2. `Papers.arxiv_1911_06444.erratum2_boundLU_counterexample`: explicit counterexample at `n = 1`
   to the printed index-`n` statement of Lemma 2.2 (lines 537–548 of `arXiv:1911.06444v1`).

## Main declarations

* `Papers.arxiv_1911_06444.gammaTermYPrinted`
* `Papers.arxiv_1911_06444.gammaSumPrinted`
* `Papers.arxiv_1911_06444.erratum1_printed_decomposition_iff`
* `Papers.arxiv_1911_06444.erratum1_counterexample`
* `Papers.arxiv_1911_06444.erratum2_boundLU_counterexample`

## Source correspondence

* Section 1 (`arXiv:1911.06444v1`): standing assumptions for Theorem 1.4.
* Section 2 (`arXiv:1911.06444v1`): Lemma 2.2 (lines 537–548).
* Section 3 (`arXiv:1911.06444v1`): perturbation remainder decomposition (lines 821–837).

## Formalization notes

* Line 836 of `arXiv:1911.06444v1` writes `(Δ_n - E Δ_n) / σ_{Y,n}` instead of
  `(Λ_n - E Λ_n) / σ_{Y,n}` in `Γ_{Y,Λ,n}`, breaking the decomposition of `Z~_{n+1}` whenever
  `Δ_n - E Δ_n ≠ Λ_n - E Λ_n`.
* Lines 537–548 of `arXiv:1911.06444v1` state Lemma 2.2 with index `n` on both sides for all
  `n ≥ 1`, which fails at `n = 1` when `X_0, Y_0` are Rademacher and `X_1, Y_1` are standard
  Gaussian.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_06444

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section PrivateHelpers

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
  dsimp only [Pi.pow_apply, id_eq]
  rw [integral_id_rademacher, integral_rademacher]; norm_num

private lemma integral_pow_four_rademacher : ∫ x, x ^ 4 ∂rademacherMeasure = 1 := by
  rw [integral_rademacher]; norm_num

private lemma rademacherMeasure_compl_pair : rademacherMeasure ({-1, 1} : Set ℝ)ᶜ = 0 := by
  have hm : MeasurableSet (({-1, 1} : Set ℝ)ᶜ) := by measurability
  rw [rademacherMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

private lemma memLp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → ℝ} {p : ℝ≥0∞}
    (h : HasLaw X μ P) (hμ : MemLp id p μ) : MemLp X p P :=
  (memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable).mp (h.map_eq ▸ hμ)

private lemma integral_comp_measurable_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : HasLaw X μ P) (hf : Measurable f) :
    ∫ ω, f (X ω) ∂P = ∫ x, f x ∂μ := by
  rw [← hX.map_eq, integral_map hX.aemeasurable hf.aestronglyMeasurable]

/-- Coordinate projections on `Measure.infinitePi μ` are mutually independent. -/
private lemma iIndepFun_infinitePi_eval {ι : Type*} {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (Measure.infinitePi μ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hinter : (⋂ i ∈ S, (fun ω : ι → ℝ ↦ ω i) ⁻¹' sets i) = Set.pi (↑S) sets := by
    ext ω; simp
  rw [hinter]
  refine (Measure.infinitePi_pi μ hsets).trans (Finset.prod_congr rfl fun i hi ↦ ?_)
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
    have hpre : (fun (ω : ι → ℝ) (m : ℕ) ↦ ω (f m)) ⁻¹' (Set.pi (↑s) t) =
        ⋂ m ∈ s, (fun ω : ι → ℝ ↦ ω (f m)) ⁻¹' t m := by ext ω; simp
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
  let X₀ : (ι → ℝ) → ℝ := fun ω ↦ g₀ (fun i : S₀ ↦ ω i)
  let X₁ : (ι → ℝ) → ℝ := fun ω ↦ g₁ (fun i : S₁ ↦ ω i)
  let X₂ : (ι → ℝ) → ℝ := fun ω ↦ g₂ (fun i : S₂ ↦ ω i)
  have h12_indep : IndepFun X₁ X₂ (Measure.infinitePi μ) := indepFun_infinitePi_sets h12 hg₁ hg₂
  let g₁₂ : ((S₁ ∪ S₂ : Set ι) → ℝ) → ℝ × ℝ := fun z ↦
    (g₁ (fun i : S₁ ↦ z ⟨i.1, Or.inl i.2⟩), g₂ (fun i : S₂ ↦ z ⟨i.1, Or.inr i.2⟩))
  have hg₁₂ : Measurable g₁₂ :=
    (hg₁.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).prodMk
      (hg₂.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _))
  have h0_12 : IndepFun X₀ (fun ω ↦ (X₁ ω, X₂ ω)) (Measure.infinitePi μ) :=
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
    refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨?_, ?_, ?_⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · split_ifs with hq
      · exact h0 hq
      · trivial
    · split_ifs with hq
      · exact h1 hq
      · trivial
    · split_ifs with hq
      · exact h2 hq
      · trivial
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rw [hinter_eq, h0_12.measure_inter_preimage_eq_mul (T none) (T (some 0) ×ˢ T (some 1))
    (hT_meas none) ((hT_meas (some 0)).prod (hT_meas (some 1)))]
  have hpair_pre : ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' (T (some 0) ×ˢ T (some 1))) =
      (X₁ ⁻¹' T (some 0)) ∩ (X₂ ⁻¹' T (some 1)) := by ext ω; simp
  rw [hpair_pre, h12_indep.measure_inter_preimage_eq_mul _ _ (hT_meas _) (hT_meas _)]
  have hprod_all :
      (Measure.infinitePi μ) (X₀ ⁻¹' T none) *
        ((Measure.infinitePi μ) (X₁ ⁻¹' T (some 0)) *
          (Measure.infinitePi μ) (X₂ ⁻¹' T (some 1))) =
        ∏ q : Option (Fin 2), (Measure.infinitePi μ) ((Option.elim q X₀ ![X₁, X₂]) ⁻¹' T q) := by
    simp [Fintype.prod_option, Fin.prod_univ_two]
  rw [hprod_all, ← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun q hq ↦ ?_
    simp [T, hq, X₀, X₁, X₂]
  · intro q _ hq
    simp [T, hq]

private lemma integrable_pow_four_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : MemLp U 4 P) : Integrable (fun ω ↦ U ω ^ 4) P := by
  have h := hU.integrable_norm_rpow (by norm_num) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h4 : (4 : ℝ≥0∞).toReal = (4 : ℕ) := by norm_num
  dsimp only
  rw [h4, Real.rpow_natCast, Real.norm_eq_abs]
  exact (by decide : Even 4).pow_abs (U ω)

private abbrev WitnessIdx := Fin 2 × ℕ × Fin 3 × ℕ
private abbrev WitnessOmega := WitnessIdx → ℝ

private def witnessWeight : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / √2
private def witnessWeightLim : Fin 2 → ℝ := fun _ ↦ 1 / √2

private lemma witness_hasLinearLimit : HasLinearLimit witnessWeight witnessWeightLim := by
  refine hasLinearLimit_iff.mpr ⟨fun _ ↦ tendsto_const_nhds, 0, 1, by decide, ?_, ?_⟩
  · simp [witnessWeightLim]
  · simp [witnessWeightLim]

private lemma witness_lambdaSq_lim : lambdaSq witnessWeightLim = 1 := by
  simp only [lambdaSq_def, witnessWeightLim, Fin.sum_univ_two, div_pow, one_pow,
    sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

private def erratum2Marginal (idx : WitnessIdx) : Measure ℝ :=
  if idx.2.1 = 0 ∧ ((idx.2.2.1 = 1 ∧ idx.2.2.2 = 0) ∨ (idx.2.2.1 = 2 ∧ idx.2.2.2 = 0) ∨
      (idx.2.2.1 = 0 ∧ idx.2.2.2 = 1)) then
    rademacherMeasure
  else
    gaussianReal 0 1

private instance isProbabilityMeasure_erratum2Marginal (idx : WitnessIdx) :
    IsProbabilityMeasure (erratum2Marginal idx) := by
  dsimp only [erratum2Marginal]; split_ifs <;> infer_instance

private def erratum2P : Measure WitnessOmega := Measure.infinitePi erratum2Marginal
private def gaussStream : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

private instance isProbabilityMeasure_erratum2P : IsProbabilityMeasure erratum2P := by
  dsimp only [erratum2P]; infer_instance

private instance isProbabilityMeasure_gaussStream : IsProbabilityMeasure gaussStream := by
  dsimp only [gaussStream]; infer_instance

private lemma iIndepFun_erratum2_threeCoords (i₀ i₁ i₂ : WitnessIdx)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    iIndepFun (Option.elim · (fun ω : WitnessOmega ↦ ω i₀)
      ![fun ω : WitnessOmega ↦ ω i₁, fun ω : WitnessOmega ↦ ω i₂]) erratum2P := by
  dsimp only [erratum2P]
  refine iIndepFun_infinitePi_optionFinTwo (μ := erratum2Marginal)
    (S₀ := ({i₀} : Set WitnessIdx)) (S₁ := ({i₁} : Set WitnessIdx))
    (S₂ := ({i₂} : Set WitnessIdx))
    (Set.disjoint_singleton.mpr h01) (Set.disjoint_singleton.mpr h02)
    (Set.disjoint_singleton.mpr h12)
    (g₀ := fun z ↦ z ⟨i₀, rfl⟩) (g₁ := fun z ↦ z ⟨i₁, rfl⟩) (g₂ := fun z ↦ z ⟨i₂, rfl⟩)
    (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _)

/-- Recursive binary Gaussian tree evaluator starting at `N(0, 1/16)`. -/
private def evalGauss : ℕ → (ℕ → ℝ) → ℝ
  | 0, r => (1 / 4 : ℝ) * r 0
  | m + 1, r =>
      (1 / √2) * evalGauss m (fun j ↦ r (2 * j + 1)) +
        (1 / √2) * evalGauss m (fun j ↦ r (2 * j + 2)) +
        (1 / 4 : ℝ) ^ (m + 2) * r 0

private lemma measurable_evalGauss : ∀ m : ℕ, Measurable (evalGauss m)
  | 0 => measurable_const.mul (measurable_pi_apply 0)
  | m + 1 => by
      have hL : Measurable (fun r : ℕ → ℝ ↦ evalGauss m fun j ↦ r (2 * j + 1)) :=
        (measurable_evalGauss m).comp (Measurable.of_eval fun j ↦ measurable_pi_apply (2 * j + 1))
      have hR : Measurable (fun r : ℕ → ℝ ↦ evalGauss m fun j ↦ r (2 * j + 2)) :=
        (measurable_evalGauss m).comp (Measurable.of_eval fun j ↦ measurable_pi_apply (2 * j + 2))
      exact ((measurable_const.mul hL).add (measurable_const.mul hR)).add
        (measurable_const.mul (measurable_pi_apply 0))

/-- Variance sequence `v_0 = 1/16`, `v_{m+1} = v_m + (1/16)^(m+2)` for `evalGauss m`. -/
private def gaussVar : ℕ → ℝ≥0
  | 0 => NNReal.mk (1 / 16) (by norm_num)
  | m + 1 => gaussVar m + NNReal.mk ((1 / 16 : ℝ) ^ (m + 2)) (by positivity)

private lemma gaussVar_bounds :
    ∀ m : ℕ, (1 / 16 : ℝ) ≤ (gaussVar m : ℝ) ∧ (gaussVar m : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (m + 1)
  | 0 => by
      change (1 / 16 : ℝ) ≤ (1 / 16 : ℝ) ∧ (1 / 16 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 1
      norm_num
  | m + 1 => by
      obtain ⟨h1, h2⟩ := gaussVar_bounds m
      have hval : (gaussVar (m + 1) : ℝ) = (gaussVar m : ℝ) + (1 / 16 : ℝ) ^ (m + 2) := rfl
      rw [hval]
      have hpos : 0 ≤ (1 / 16 : ℝ) ^ (m + 2) := by positivity
      have hle : (1 / 16 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (m + 2)
      have h2m : (1 / 2 : ℝ) ^ (m + 1) = 2 * (1 / 2 : ℝ) ^ (m + 2) := by rw [pow_succ']; ring
      exact ⟨by linarith, by linarith⟩

private lemma gaussVar_le_one (m : ℕ) : (gaussVar m : ℝ) ≤ 1 := by
  have h := (gaussVar_bounds m).2
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
  linarith

private lemma gaussVar_step (m : ℕ) :
    (NNReal.mk ((1 / √2) ^ 2) (sq_nonneg _) * gaussVar m +
      NNReal.mk ((1 / √2) ^ 2) (sq_nonneg _) * gaussVar m) +
      NNReal.mk (((1 / 4 : ℝ) ^ (m + 2)) ^ 2) (sq_nonneg _) * 1 = gaussVar (m + 1) := by
  ext
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, gaussVar]
  have hhalf : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, one_pow, sq_sqrt (by norm_num)]
  have hpow : ((1 / 4 : ℝ) ^ (m + 2)) ^ 2 = (1 / 16 : ℝ) ^ (m + 2) := by
    rw [← pow_mul, show (m + 2) * 2 = 2 * (m + 2) by ring, pow_mul]; norm_num
  rw [hhalf, hpow]; ring

private lemma hasLaw_binaryGaussStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℕ) {A B C : Ω → ℝ}
    (hmA : Measurable A) (hmB : Measurable B) (hmC : Measurable C)
    (hA : HasLaw A (gaussianReal 0 (gaussVar m)) P)
    (hB : HasLaw B (gaussianReal 0 (gaussVar m)) P)
    (hC : HasLaw C (gaussianReal 0 1) P)
    (htri : iIndepFun (Option.elim · C ![A, B]) P) :
    HasLaw (((fun ω ↦ (1 / √2) * A ω) + (fun ω ↦ (1 / √2) * B ω)) +
      (fun ω ↦ (1 / 4 : ℝ) ^ (m + 2) * C ω)) (gaussianReal 0 (gaussVar (m + 1))) P := by
  have h12 : IndepFun (fun ω ↦ (1 / √2) * A ω) (fun ω ↦ (1 / √2) * B ω) P :=
    (htri.indepFun (show (some 0 : Option (Fin 2)) ≠ some 1 by decide)).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have h12_0 : IndepFun ((fun ω ↦ (1 / √2) * A ω) + (fun ω ↦ (1 / √2) * B ω))
      (fun ω ↦ (1 / 4 : ℝ) ^ (m + 2) * C ω) P := by
    have h3 := iIndepFun.indepFun_finset {none} {some 0, some 1} (by decide) htri
      (fun q ↦ by
        rcases q with _ | i
        · exact hmC
        · fin_cases i
          · exact hmA
          · exact hmB)
    exact h3.symm.comp
      ((measurable_const.mul (measurable_pi_apply ⟨some 0, by simp⟩)).add
        (measurable_const.mul (measurable_pi_apply ⟨some 1, by simp⟩)))
      (measurable_const.mul (measurable_pi_apply ⟨none, by simp⟩))
  have hsum12 : HasLaw ((fun ω ↦ (1 / √2) * A ω) + (fun ω ↦ (1 / √2) * B ω))
      (gaussianReal (1 / √2 * 0 + 1 / √2 * 0)
        (NNReal.mk ((1 / √2) ^ 2) (sq_nonneg _) * gaussVar m +
          NNReal.mk ((1 / √2) ^ 2) (sq_nonneg _) * gaussVar m)) P :=
    ⟨((measurable_const.mul hmA).add (measurable_const.mul hmB)).aemeasurable,
      gaussianReal_add_gaussianReal_of_indepFun h12
        (gaussianReal_const_mul hA (1 / √2)) (gaussianReal_const_mul hB (1 / √2))⟩
  have hsum := gaussianReal_add_gaussianReal_of_indepFun h12_0 hsum12
    (gaussianReal_const_mul hC ((1 / 4 : ℝ) ^ (m + 2)))
  have hm_eq : (1 / √2 * 0 + 1 / √2 * 0) + (1 / 4 : ℝ) ^ (m + 2) * 0 = 0 := by ring
  rw [hm_eq, gaussVar_step m] at hsum
  exact ⟨(((measurable_const.mul hmA).add (measurable_const.mul hmB)).add
    (measurable_const.mul hmC)).aemeasurable, hsum⟩

private lemma evalGauss_hasLaw :
    ∀ m : ℕ, HasLaw (evalGauss m) (gaussianReal 0 (gaussVar m)) gaussStream
  | 0 => by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) 0
      have h0 : HasLaw (fun r : ℕ → ℝ ↦ r 0) (gaussianReal 0 1) gaussStream :=
        ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
      have hmul := gaussianReal_const_mul h0 (1 / 4 : ℝ)
      have heq : evalGauss 0 = fun r : ℕ → ℝ ↦ (1 / 4 : ℝ) * r 0 := rfl
      rw [heq]
      convert hmul using 2
      · norm_num
      · apply Subtype.ext; change (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 * 1; norm_num
  | m + 1 => by
      have hinj1 : Function.Injective (fun j : ℕ ↦ 2 * j + 1) :=
        fun j₁ j₂ h ↦ by dsimp at h; omega
      have hinj2 : Function.Injective (fun j : ℕ ↦ 2 * j + 2) :=
        fun j₁ j₂ h ↦ by dsimp at h; omega
      have hmp1 := measurePreserving_pull_infinitePi (ν := gaussianReal 0 1) hinj1
      have hmp2 := measurePreserving_pull_infinitePi (ν := gaussianReal 0 1) hinj2
      have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) 0
      have ih := evalGauss_hasLaw m
      have htri : iIndepFun (Option.elim · (fun r : ℕ → ℝ ↦ r 0)
          ![fun r ↦ evalGauss m (fun j ↦ r (2 * j + 1)),
            fun r ↦ evalGauss m (fun j ↦ r (2 * j + 2))]) gaussStream := by
        refine iIndepFun_infinitePi_optionFinTwo
          (S₀ := {0}) (S₁ := Set.range fun j : ℕ ↦ 2 * j + 1)
          (S₂ := Set.range fun j : ℕ ↦ 2 * j + 2) ?_ ?_ ?_
          (g₀ := fun z ↦ z ⟨0, rfl⟩)
          (g₁ := fun z ↦ evalGauss m fun j ↦ z ⟨2 * j + 1, ⟨j, rfl⟩⟩)
          (g₂ := fun z ↦ evalGauss m fun j ↦ z ⟨2 * j + 2, ⟨j, rfl⟩⟩)
          (measurable_pi_apply _)
          ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
          ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
        · rw [Set.disjoint_singleton_left]; rintro ⟨j, hj⟩; dsimp at hj; omega
        · rw [Set.disjoint_singleton_left]; rintro ⟨j, hj⟩; dsimp at hj; omega
        · rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩; dsimp at hj₂; omega
      exact hasLaw_binaryGaussStep m
        ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
        ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
        (measurable_pi_apply 0)
        (ih.comp hmp1.hasLaw) (ih.comp hmp2.hasLaw)
        ⟨hmp0.measurable.aemeasurable, hmp0.map_eq⟩ htri

private def erratum2Copy (s : Fin 2) : ℕ → Fin 2 → WitnessOmega → ℝ
  | 0, i, ω => ω (s, 0, i.succ, 0)
  | m + 1, i, ω => evalGauss m fun j ↦ ω (s, m + 1, i.succ, j)

private def erratum2Noise (s : Fin 2) : ℕ → WitnessOmega → ℝ
  | 0, ω =>
      (1 / 4 : ℝ) * ω (s, 0, 0, 0) -
        ((1 / √2) * erratum2Copy s 0 0 ω + (1 / √2) * erratum2Copy s 0 1 ω)
  | m + 1, ω => (1 / 4 : ℝ) ^ (m + 2) * ω (s, m + 1, 0, 0)

private def erratum2Var (s : Fin 2) : ℕ → WitnessOmega → ℝ
  | 0, ω => ω (s, 0, 0, 1)
  | n + 1, ω =>
      (1 / √2) * erratum2Copy s n 0 ω + (1 / √2) * erratum2Copy s n 1 ω + erratum2Noise s n ω

private lemma measurable_erratum2Copy (s : Fin 2) :
    ∀ (n : ℕ) (i : Fin 2), Measurable (erratum2Copy s n i)
  | 0, _ => measurable_pi_apply _
  | m + 1, _ => (measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private lemma measurable_erratum2Noise (s : Fin 2) : ∀ n : ℕ, Measurable (erratum2Noise s n)
  | 0 =>
      (measurable_const.mul (measurable_pi_apply _)).sub
        ((measurable_const.mul (measurable_erratum2Copy s 0 0)).add
          (measurable_const.mul (measurable_erratum2Copy s 0 1)))
  | _ + 1 => measurable_const.mul (measurable_pi_apply _)

private lemma measurable_erratum2Var (s : Fin 2) : ∀ n : ℕ, Measurable (erratum2Var s n)
  | 0 => measurable_pi_apply _
  | n + 1 =>
      ((measurable_const.mul (measurable_erratum2Copy s n 0)).add
        (measurable_const.mul (measurable_erratum2Copy s n 1))).add
        (measurable_erratum2Noise s n)

private lemma erratum2Var_succ_zero_eq (s : Fin 2) (ω : WitnessOmega) :
    erratum2Var s 1 ω = (1 / 4 : ℝ) * ω (s, 0, 0, 0) := by
  simp only [erratum2Var, erratum2Noise]; ring

private lemma erratum2_eval_map (idx : WitnessIdx) :
    erratum2P.map (fun ω : WitnessOmega ↦ ω idx) = erratum2Marginal idx :=
  Measure.infinitePi_map_eval erratum2Marginal idx

private lemma erratum2_coord_gaussian (s : Fin 2) (n : ℕ) :
    HasLaw (fun ω : WitnessOmega ↦ ω (s, n, 0, 0)) (gaussianReal 0 1) erratum2P where
  aemeasurable := (measurable_pi_apply _).aemeasurable
  map_eq := by
    have hm : erratum2Marginal (s, n, 0, 0) = gaussianReal 0 1 := by simp [erratum2Marginal]
    exact (erratum2_eval_map (s, n, 0, 0)).trans hm

private lemma erratum2Copy_zero_hasLaw (s : Fin 2) (i : Fin 2) :
    HasLaw (erratum2Copy s 0 i) rademacherMeasure erratum2P where
  aemeasurable := (measurable_erratum2Copy s 0 i).aemeasurable
  map_eq := by
    have hm : erratum2Marginal (s, 0, i.succ, 0) = rademacherMeasure := by
      fin_cases i <;> simp [erratum2Marginal]
    exact (erratum2_eval_map (s, 0, i.succ, 0)).trans hm

private lemma erratum2Var_zero_hasLaw (s : Fin 2) :
    HasLaw (erratum2Var s 0) rademacherMeasure erratum2P where
  aemeasurable := (measurable_erratum2Var s 0).aemeasurable
  map_eq := by
    have hm : erratum2Marginal (s, 0, 0, 1) = rademacherMeasure := by simp [erratum2Marginal]
    exact (erratum2_eval_map (s, 0, 0, 1)).trans hm

private lemma erratum2Copy_succ_hasLaw (s : Fin 2) (m : ℕ) (i : Fin 2) :
    HasLaw (erratum2Copy s (m + 1) i) (gaussianReal 0 (gaussVar m)) erratum2P where
  aemeasurable := (measurable_erratum2Copy s (m + 1) i).aemeasurable
  map_eq := by
    let pull : WitnessOmega → ℕ → ℝ := fun ω j ↦ ω (s, m + 1, i.succ, j)
    have hpull_meas : Measurable pull := Measurable.of_eval fun j ↦ measurable_pi_apply _
    have hpull_map : erratum2P.map pull = gaussStream := by
      refine Measure.eq_infinitePi _ fun t U hU ↦ ?_
      rw [Measure.map_apply hpull_meas (.pi t.countable_toSet fun _ _ ↦ hU _)]
      have hpre : pull ⁻¹' (Set.pi (↑t) U) =
          ⋂ j ∈ t, (fun ω : WitnessOmega ↦ ω (s, m + 1, i.succ, j)) ⁻¹' U j := by
        ext ω; simp [pull]
      have hinj : Function.Injective (fun j : ℕ ↦ (s, m + 1, i.succ, j)) := fun j₁ j₂ h ↦ by
        simp only [Prod.mk.injEq, true_and] at h; exact h
      have hind : iIndepFun (fun (j : ℕ) (ω : WitnessOmega) ↦ ω (s, m + 1, i.succ, j))
          erratum2P :=
        (iIndepFun_infinitePi_eval (μ := erratum2Marginal)).precomp hinj
      rw [hpre, hind.measure_inter_preimage_eq_mul t fun j _ ↦ hU j]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hm : erratum2Marginal (s, m + 1, i.succ, j) = gaussianReal 0 1 := by
        simp [erratum2Marginal]
      have hev : erratum2P ((fun ω : WitnessOmega ↦ ω (s, m + 1, i.succ, j)) ⁻¹' U j) =
          (erratum2P.map (fun ω : WitnessOmega ↦ ω (s, m + 1, i.succ, j))) (U j) :=
        (Measure.map_apply (measurable_pi_apply (s, m + 1, i.succ, j)) (hU j)).symm
      rw [hev, erratum2_eval_map, hm]
    change erratum2P.map (evalGauss m ∘ pull) = _
    rw [← Measure.map_map (measurable_evalGauss m) hpull_meas, hpull_map,
      (evalGauss_hasLaw m).map_eq]

private lemma erratum2Var_succ_hasLaw (s : Fin 2) :
    ∀ m : ℕ, HasLaw (erratum2Var s (m + 1)) (gaussianReal 0 (gaussVar m)) erratum2P
  | 0 => by
      have hmul := gaussianReal_const_mul (erratum2_coord_gaussian s 0) (1 / 4 : ℝ)
      have heq : erratum2Var s 1 = fun ω ↦ (1 / 4 : ℝ) * ω (s, 0, 0, 0) :=
        funext (erratum2Var_succ_zero_eq s)
      rw [heq]
      convert hmul using 2
      · norm_num
      · apply Subtype.ext; change (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 * 1; norm_num
  | m + 1 => by
      have htri : iIndepFun (Option.elim · (fun ω : WitnessOmega ↦ ω (s, m + 1, 0, 0))
          ![erratum2Copy s (m + 1) 0, erratum2Copy s (m + 1) 1]) erratum2P := by
        dsimp only [erratum2P]
        refine iIndepFun_infinitePi_optionFinTwo
          (μ := erratum2Marginal)
          (S₀ := ({(s, m + 1, 0, 0)} : Set WitnessIdx))
          (S₁ := ({idx : WitnessIdx | idx.1 = s ∧ idx.2.1 = m + 1 ∧ idx.2.2.1 = 1}))
          (S₂ := ({idx : WitnessIdx | idx.1 = s ∧ idx.2.1 = m + 1 ∧ idx.2.2.1 = 2}))
          ?_ ?_ ?_
          (g₀ := fun z ↦ z ⟨(s, m + 1, 0, 0), rfl⟩)
          (g₁ := fun z ↦ evalGauss m fun j ↦ z ⟨(s, m + 1, 1, j), ⟨rfl, rfl, rfl⟩⟩)
          (g₂ := fun z ↦ evalGauss m fun j ↦ z ⟨(s, m + 1, 2, j), ⟨rfl, rfl, rfl⟩⟩)
          (measurable_pi_apply _)
          ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
          ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
        · rw [Set.disjoint_singleton_left]; simp
        · rw [Set.disjoint_singleton_left]; simp
        · rw [Set.disjoint_left]; intro idx h1 h2
          rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
          rw [h1] at h2; exact absurd h2 (by decide)
      exact hasLaw_binaryGaussStep m
        (measurable_erratum2Copy s (m + 1) 0) (measurable_erratum2Copy s (m + 1) 1)
        (measurable_pi_apply _)
        (erratum2Copy_succ_hasLaw s m 0) (erratum2Copy_succ_hasLaw s m 1)
        (erratum2_coord_gaussian s (m + 1)) htri

private lemma erratum2_identDistrib_copy (s : Fin 2) (n : ℕ) (i : Fin 2) :
    IdentDistrib (erratum2Copy s n i) (erratum2Var s n) erratum2P erratum2P where
  aemeasurable_fst := (measurable_erratum2Copy s n i).aemeasurable
  aemeasurable_snd := (measurable_erratum2Var s n).aemeasurable
  map_eq := by
    cases n with
    | zero =>
        exact (erratum2Copy_zero_hasLaw s i).map_eq.trans
          (erratum2Var_zero_hasLaw s).map_eq.symm
    | succ m =>
        exact (erratum2Copy_succ_hasLaw s m i).map_eq.trans
          (erratum2Var_succ_hasLaw s m).map_eq.symm

private lemma erratum2_identDistrib_sides (n : ℕ) :
    IdentDistrib (erratum2Var 0 n) (erratum2Var 1 n) erratum2P erratum2P where
  aemeasurable_fst := (measurable_erratum2Var 0 n).aemeasurable
  aemeasurable_snd := (measurable_erratum2Var 1 n).aemeasurable
  map_eq := by
    cases n with
    | zero =>
        exact (erratum2Var_zero_hasLaw 0).map_eq.trans (erratum2Var_zero_hasLaw 1).map_eq.symm
    | succ m =>
        exact (erratum2Var_succ_hasLaw 0 m).map_eq.trans (erratum2Var_succ_hasLaw 1 m).map_eq.symm

private lemma erratum2_isApproxLinearRecursion (s : Fin 2) :
    IsApproxLinearRecursion erratum2P (erratum2Var s) (erratum2Copy s)
      witnessWeight (erratum2Noise s) := by
  refine isApproxLinearRecursion_iff.mpr ⟨le_rfl,
    fun n ↦ (measurable_erratum2Var s n).aemeasurable,
    fun n i ↦ (measurable_erratum2Copy s n i).aemeasurable,
    fun n ↦ (measurable_erratum2Noise s n).aemeasurable,
    fun n ω ↦ ?_, fun n ↦ ?_, erratum2_identDistrib_copy s⟩
  · simp [erratum2Var, witnessWeight, Fin.sum_univ_two]
  · cases n with
    | zero =>
        have hcopy0 : erratum2Copy s 0 = ![erratum2Copy s 0 0, erratum2Copy s 0 1] := by
          ext i; fin_cases i <;> rfl
        rw [hcopy0]
        exact iIndepFun_erratum2_threeCoords (s, 0, 0, 1) (s, 0, 1, 0) (s, 0, 2, 0)
          (by simp) (by simp) (by simp)
    | succ m =>
        let S₀ : Set WitnessIdx := {idx : WitnessIdx | idx.1 = s ∧ idx.2.1 = m}
        let lift : (S₀ → ℝ) → WitnessOmega :=
          fun z idx ↦ if h : idx ∈ S₀ then z ⟨idx, h⟩ else 0
        have hlift : Measurable lift := Measurable.of_eval fun idx ↦ by
          dsimp only [lift]; split_ifs
          · exact measurable_pi_apply _
          · exact measurable_const
        have heq_v : erratum2Var s (m + 1) =
            fun ω : WitnessOmega ↦ erratum2Var s (m + 1) (lift fun i : S₀ ↦ ω i.1) := by
          ext ω; cases m <;> simp [erratum2Var, erratum2Copy, erratum2Noise, lift, S₀]
        have hcopy_eq : erratum2Copy s (m + 1) =
            ![erratum2Copy s (m + 1) 0, erratum2Copy s (m + 1) 1] := by
          ext i; fin_cases i <;> rfl
        rw [heq_v, hcopy_eq]
        change iIndepFun
          (Option.elim · (fun ω : WitnessOmega ↦ erratum2Var s (m + 1) (lift fun i : S₀ ↦ ω i.1))
            ![erratum2Copy s (m + 1) 0, erratum2Copy s (m + 1) 1])
          (Measure.infinitePi erratum2Marginal)
        refine iIndepFun_infinitePi_optionFinTwo
          (μ := erratum2Marginal)
          (S₀ := S₀)
          (S₁ := ({idx : WitnessIdx | idx.1 = s ∧ idx.2.1 = m + 1 ∧ idx.2.2.1 = 1}))
          (S₂ := ({idx : WitnessIdx | idx.1 = s ∧ idx.2.1 = m + 1 ∧ idx.2.2.1 = 2}))
          ?_ ?_ ?_
          (g₀ := fun z ↦ erratum2Var s (m + 1) (lift z))
          (g₁ := fun z ↦ evalGauss m fun j ↦ z ⟨(s, m + 1, 1, j), ⟨rfl, rfl, rfl⟩⟩)
          (g₂ := fun z ↦ evalGauss m fun j ↦ z ⟨(s, m + 1, 2, j), ⟨rfl, rfl, rfl⟩⟩)
          ((measurable_erratum2Var s (m + 1)).comp hlift)
          ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
          ((measurable_evalGauss m).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
        · rw [Set.disjoint_left]; intro idx h0 h1
          exact Nat.ne_of_lt (Nat.lt_succ_self m) (h0.2.symm.trans h1.2.1)
        · rw [Set.disjoint_left]; intro idx h0 h2
          exact Nat.ne_of_lt (Nat.lt_succ_self m) (h0.2.symm.trans h2.2.1)
        · rw [Set.disjoint_left]; intro idx h1 h2
          rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
          rw [h1] at h2; exact absurd h2 (by decide)

private lemma erratum2_indepTwoRecursions :
    IndepTwoRecursions erratum2P (erratum2Var 0) (erratum2Copy 0) (erratum2Noise 0)
      (erratum2Var 1) (erratum2Copy 1) (erratum2Noise 1) := by
  refine indepTwoRecursions_iff.mpr fun n ↦ ?_
  have hdisj : Disjoint {idx : WitnessIdx | idx.1 = 0} {idx : WitnessIdx | idx.1 = 1} := by
    rw [Set.disjoint_left]; intro idx h0 h1
    change idx.1 = 0 at h0; change idx.1 = 1 at h1; rw [h0] at h1; exact absurd h1 (by decide)
  let lift (s : Fin 2) : ({idx : WitnessIdx | idx.1 = s} → ℝ) → WitnessOmega :=
    fun z idx ↦ if h : idx.1 = s then z ⟨idx, h⟩ else 0
  have hlift : ∀ s : Fin 2, Measurable (lift s) := fun s ↦ Measurable.of_eval fun idx ↦ by
    dsimp only [lift]; split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have heq : ∀ (s : Fin 2) (ω : WitnessOmega),
      (erratum2Var s n ω, (fun i : Fin 2 ↦ erratum2Copy s n i ω), erratum2Noise s n ω) =
        (erratum2Var s n (lift s fun idx : {idx : WitnessIdx | idx.1 = s} ↦ ω idx.1),
          (fun i : Fin 2 ↦
            erratum2Copy s n i (lift s fun idx : {idx : WitnessIdx | idx.1 = s} ↦ ω idx.1)),
          erratum2Noise s n (lift s fun idx : {idx : WitnessIdx | idx.1 = s} ↦ ω idx.1)) := by
    intro s ω; cases n with
    | zero => ext <;> simp [erratum2Var, erratum2Copy, erratum2Noise, lift]
    | succ m =>
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · cases m <;> simp [erratum2Var, erratum2Copy, erratum2Noise, lift]
        · ext i; simp [erratum2Copy, lift]
        · simp [erratum2Noise, lift]
  have hm_copy : ∀ s : Fin 2,
      Measurable (fun z : ({idx : WitnessIdx | idx.1 = s} → ℝ) ↦
        fun i : Fin 2 ↦ erratum2Copy s n i (lift s z)) := fun s ↦
    Measurable.of_eval fun i ↦ (measurable_erratum2Copy s n i).comp (hlift s)
  rw [funext (heq 0), funext (heq 1)]
  refine indepFun_infinitePi_sets (μ := erratum2Marginal) hdisj
    (g := fun z : ({idx : WitnessIdx | idx.1 = 0} → ℝ) ↦
      (erratum2Var 0 n (lift 0 z), (fun i : Fin 2 ↦ erratum2Copy 0 n i (lift 0 z)),
        erratum2Noise 0 n (lift 0 z)))
    (h := fun z : ({idx : WitnessIdx | idx.1 = 1} → ℝ) ↦
      (erratum2Var 1 n (lift 1 z), (fun i : Fin 2 ↦ erratum2Copy 1 n i (lift 1 z)),
        erratum2Noise 1 n (lift 1 z))) ?_ ?_
  · exact ((measurable_erratum2Var 0 n).comp (hlift 0)).prodMk
      ((hm_copy 0).prodMk ((measurable_erratum2Noise 0 n).comp (hlift 0)))
  · exact ((measurable_erratum2Var 1 n).comp (hlift 1)).prodMk
      ((hm_copy 1).prodMk ((measurable_erratum2Noise 1 n).comp (hlift 1)))

private lemma erratum2Var_memLp (s : Fin 2) (n : ℕ) (p : ℝ≥0) :
    MemLp (erratum2Var s n) p erratum2P := by
  cases n with
  | zero => exact memLp_of_hasLaw (erratum2Var_zero_hasLaw s) (memLp_id_rademacher p)
  | succ m => exact memLp_of_hasLaw (erratum2Var_succ_hasLaw s m) (memLp_id_gaussianReal p)

private lemma erratum2Noise_memLp (s : Fin 2) (n : ℕ) (p : ℝ≥0) :
    MemLp (erratum2Noise s n) p erratum2P := by
  cases n with
  | zero =>
      have hg := memLp_of_hasLaw (erratum2_coord_gaussian s 0) (memLp_id_gaussianReal p)
      have hc0 := memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 0) (memLp_id_rademacher p)
      have hc1 := memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 1) (memLp_id_rademacher p)
      exact (hg.const_mul _).sub ((hc0.const_mul _).add (hc1.const_mul _))
  | succ m =>
      exact (memLp_of_hasLaw (erratum2_coord_gaussian s (m + 1))
        (memLp_id_gaussianReal p)).const_mul _

private lemma erratum2Noise_zero_integral (s : Fin 2) :
    ∫ ω, erratum2Noise s 0 ω ∂erratum2P = 0 := by
  have hg_law := erratum2_coord_gaussian s 0
  have hgi : Integrable (fun ω : WitnessOmega ↦ (1 / 4 : ℝ) * ω (s, 0, 0, 0)) erratum2P :=
    ((memLp_of_hasLaw hg_law (memLp_id_gaussianReal 2)).const_mul _).integrable one_le_two
  have hc0i : Integrable (fun ω ↦ (1 / √2) * erratum2Copy s 0 0 ω) erratum2P :=
    ((memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 0) (memLp_id_rademacher 2)).const_mul
      _).integrable one_le_two
  have hc1i : Integrable (fun ω ↦ (1 / √2) * erratum2Copy s 0 1 ω) erratum2P :=
    ((memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 1) (memLp_id_rademacher 2)).const_mul
      _).integrable one_le_two
  have hsum_i : Integrable
      (fun ω ↦ (1 / √2) * erratum2Copy s 0 0 ω + (1 / √2) * erratum2Copy s 0 1 ω) erratum2P :=
    hc0i.add hc1i
  have heq : erratum2Noise s 0 =
      (fun ω : WitnessOmega ↦ (1 / 4 : ℝ) * ω (s, 0, 0, 0)) -
        ((fun ω ↦ (1 / √2) * erratum2Copy s 0 0 ω) +
          (fun ω ↦ (1 / √2) * erratum2Copy s 0 1 ω)) := rfl
  rw [heq]
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [integral_sub hgi hsum_i, integral_add hc0i hc1i]
  simp only [integral_const_mul, hg_law.integral_eq, integral_id_gaussianReal,
    (erratum2Copy_zero_hasLaw s 0).integral_eq, (erratum2Copy_zero_hasLaw s 1).integral_eq,
    integral_id_rademacher]
  ring

private lemma erratum2_cond1 (s : Fin 2) :
    LinearRecursionCond1 erratum2P (erratum2Var s) witnessWeight (erratum2Noise s)
      witnessWeightLim (1 / 16) (1 / 2) (1 / 4) 2 := by
  refine linearRecursionCond1_iff.mpr ⟨witness_hasLinearLimit, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun n ↦ ?_⟩
  refine ⟨erratum2Var_memLp s n 2, erratum2Noise_memLp s n 2, ?_, ?_⟩
  · rw [witness_lambdaSq_lim, one_pow, mul_one]
    have hpow : (1 - (1 / 16 : ℝ)) ^ (2 * n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hv : (1 / 16 : ℝ) ≤ variance (erratum2Var s n) erratum2P := by
      cases n with
      | zero => rw [(erratum2Var_zero_hasLaw s).variance_eq, variance_id_rademacher]; norm_num
      | succ m =>
          rw [(erratum2Var_succ_hasLaw s m).variance_eq, variance_id_gaussianReal]
          exact (gaussVar_bounds m).1
    nlinarith
  · rw [witness_lambdaSq_lim, one_pow, mul_one]
    cases n with
    | zero =>
        have hg_law := erratum2_coord_gaussian s 0
        have htri := iIndepFun_erratum2_threeCoords (s, 0, 0, 0) (s, 0, 1, 0) (s, 0, 2, 0)
          (by simp) (by simp) (by simp)
        have h12 : IndepFun (fun ω ↦ (-(1 / √2)) * erratum2Copy s 0 0 ω)
            (fun ω ↦ (-(1 / √2)) * erratum2Copy s 0 1 ω) erratum2P :=
          (htri.indepFun (show (some 0 : Option (Fin 2)) ≠ some 1 by decide)).comp
            (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
        have h0_12 : IndepFun (fun ω : WitnessOmega ↦ (1 / 4 : ℝ) * ω (s, 0, 0, 0))
            (fun ω ↦ (-(1 / √2)) * erratum2Copy s 0 0 ω +
              (-(1 / √2)) * erratum2Copy s 0 1 ω) erratum2P := by
          have h3 := iIndepFun.indepFun_finset {none} {some 0, some 1} (by decide) htri
            (fun q ↦ by
              rcases q with _ | i
              · exact measurable_pi_apply _
              · fin_cases i
                · exact measurable_erratum2Copy s 0 0
                · exact measurable_erratum2Copy s 0 1)
          exact h3.comp (measurable_const.mul (measurable_pi_apply ⟨none, by simp⟩))
            ((measurable_const.mul (measurable_pi_apply ⟨some 0, by simp⟩)).add
              (measurable_const.mul (measurable_pi_apply ⟨some 1, by simp⟩)))
        have heq : erratum2Noise s 0 =
            (fun ω : WitnessOmega ↦ (1 / 4 : ℝ) * ω (s, 0, 0, 0)) +
              ((fun ω ↦ (-(1 / √2)) * erratum2Copy s 0 0 ω) +
                (fun ω ↦ (-(1 / √2)) * erratum2Copy s 0 1 ω)) := by
          ext ω; simp [erratum2Noise]; ring
        have hgm : MemLp (fun ω : WitnessOmega ↦ (1 / 4 : ℝ) * ω (s, 0, 0, 0)) 2 erratum2P :=
          (memLp_of_hasLaw hg_law (memLp_id_gaussianReal 2)).const_mul _
        have hc0m : MemLp (fun ω ↦ (-(1 / √2)) * erratum2Copy s 0 0 ω) 2 erratum2P :=
          (memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 0) (memLp_id_rademacher 2)).const_mul _
        have hc1m : MemLp (fun ω ↦ (-(1 / √2)) * erratum2Copy s 0 1 ω) 2 erratum2P :=
          (memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 1) (memLp_id_rademacher 2)).const_mul _
        rw [heq, h0_12.variance_add hgm (hc0m.add hc1m), h12.variance_add hc0m hc1m]
        simp only [variance_const_mul, hg_law.variance_eq,
          (erratum2Copy_zero_hasLaw s 0).variance_eq, (erratum2Copy_zero_hasLaw s 1).variance_eq,
          variance_id_gaussianReal, variance_id_rademacher]
        have hhalf : (-(1 / √2)) ^ 2 = (1 / 2 : ℝ) := by
          rw [neg_sq, div_pow, one_pow, sq_sqrt (by norm_num)]
        rw [hhalf]; norm_num
    | succ m =>
        have hg_law := erratum2_coord_gaussian s (m + 1)
        have hnoise : erratum2Noise s (m + 1) =
            fun ω : WitnessOmega ↦ (1 / 4 : ℝ) ^ (m + 2) * ω (s, m + 1, 0, 0) := rfl
        rw [hnoise, variance_const_mul, hg_law.variance_eq,
          variance_id_gaussianReal, NNReal.coe_one, mul_one]
        have hpow : ((1 / 4 : ℝ) ^ (m + 2)) ^ 2 = (1 / 16 : ℝ) ^ (m + 2) := by
          rw [← pow_mul, show (m + 2) * 2 = 2 * (m + 2) by ring, pow_mul]; norm_num
        rw [hpow]
        have h1 : (1 / 16 : ℝ) ^ (m + 2) ≤ (1 / 16 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
        have h2 : (1 / 16 : ℝ) ^ (m + 1) ≤ (1 - (1 / 2 : ℝ)) ^ (2 * (m + 1)) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) (m + 1)
        have hpos : 0 ≤ (1 - (1 / 2 : ℝ)) ^ (2 * (m + 1)) := by positivity
        linarith

private lemma erratum2_cond2 (s : Fin 2) :
    LinearRecursionCond2 erratum2P (erratum2Var s) (erratum2Noise s)
      witnessWeightLim (1 / 16) (1 / 2) 0 (1 / 2) 2 4 := by
  refine linearRecursionCond2_iff.mpr ⟨le_rfl, by norm_num, ?_, ?_, by norm_num, by norm_num,
    fun n ↦ ?_⟩
  · rw [phi2_def]; norm_num
  · rw [phi4_def]; norm_num
  · refine ⟨erratum2Var_memLp s n 4, erratum2Noise_memLp s n 4, ?_, ?_⟩
    · rw [witness_lambdaSq_lim, one_pow, add_zero, one_pow, mul_one, mul_one]
      have hm4 : Measurable (fun x : ℝ ↦ x ^ 4) := by fun_prop
      cases n with
      | zero =>
          rw [(erratum2Var_zero_hasLaw s).integral_eq, integral_id_rademacher]
          simp only [sub_zero]
          rw [integral_comp_measurable_of_hasLaw (erratum2Var_zero_hasLaw s) hm4,
            integral_pow_four_rademacher]
          norm_num
      | succ m =>
          have hsub4 : Measurable (fun x : ℝ ↦ (x - 0) ^ 4) := by fun_prop
          rw [(erratum2Var_succ_hasLaw s m).integral_eq, integral_id_gaussianReal,
            integral_comp_measurable_of_hasLaw (erratum2Var_succ_hasLaw s m) hsub4,
            TauCeti.Probability.integral_sub_pow_four_gaussianReal]
          have hv1 := gaussVar_le_one m
          have hv0 : 0 ≤ (gaussVar m : ℝ) := (gaussVar m).coe_nonneg
          nlinarith
    · rw [witness_lambdaSq_lim, one_pow, mul_one]
      have hsub4 : Measurable (fun x : ℝ ↦ (x - 0) ^ 4) := by fun_prop
      cases n with
      | zero =>
          have hg_law := erratum2_coord_gaussian s 0
          rw [erratum2Noise_zero_integral s]
          simp only [sub_zero]
          have h2pow4 : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b ↦ by
            have hpos : 0 ≤ (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * (a ^ 2 + b ^ 2)) := by positivity
            linarith [show 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
              (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * (a ^ 2 + b ^ 2)) by ring]
          have hpt : ∀ ω, erratum2Noise s 0 ω ^ 4 ≤
              64 * (((1 / 4 : ℝ) * ω (s, 0, 0, 0)) ^ 4 +
                (((1 / √2) * erratum2Copy s 0 0 ω) ^ 4 +
                  ((1 / √2) * erratum2Copy s 0 1 ω) ^ 4)) := fun ω ↦ by
            dsimp only [erratum2Noise]
            set x := (1 / 4 : ℝ) * ω (s, 0, 0, 0)
            set y := (1 / √2) * erratum2Copy s 0 0 ω
            set z := (1 / √2) * erratum2Copy s 0 1 ω
            have h1 : (x - (y + z)) ^ 4 ≤ 8 * (x ^ 4 + (-(y + z)) ^ 4) := by
              simpa [sub_eq_add_neg] using h2pow4 x (-(y + z))
            have h2 : (-(y + z)) ^ 4 ≤ 8 * (y ^ 4 + z ^ 4) := by
              have hneg : (-(y + z)) ^ 4 = (y + z) ^ 4 := by ring
              rw [hneg]; exact h2pow4 y z
            have hx4 : 0 ≤ x ^ 4 := by positivity
            linarith [show 8 * (x ^ 4 + 8 * (y ^ 4 + z ^ 4)) =
              64 * (x ^ 4 + (y ^ 4 + z ^ 4)) - 56 * x ^ 4 by ring]
          have hgm4 := integrable_pow_four_of_memLp_four
            ((memLp_of_hasLaw hg_law (memLp_id_gaussianReal 4)).const_mul (1 / 4 : ℝ))
          have hc0m4 := integrable_pow_four_of_memLp_four
            ((memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 0) (memLp_id_rademacher 4)).const_mul
              (1 / √2))
          have hc1m4 := integrable_pow_four_of_memLp_four
            ((memLp_of_hasLaw (erratum2Copy_zero_hasLaw s 1) (memLp_id_rademacher 4)).const_mul
              (1 / √2))
          have hsum_m4 : Integrable
              (fun ω ↦ ((1 / √2) * erratum2Copy s 0 0 ω) ^ 4 +
                ((1 / √2) * erratum2Copy s 0 1 ω) ^ 4) erratum2P := hc0m4.add hc1m4
          refine (integral_mono
            (integrable_pow_four_of_memLp_four (erratum2Noise_memLp s 0 4))
            ((hgm4.add hsum_m4).const_mul 64) hpt).trans ?_
          rw [integral_const_mul]
          dsimp only [Pi.add_apply]
          rw [integral_add hgm4 hsum_m4, integral_add hc0m4 hc1m4]
          have hquarter : (1 / √2) ^ 4 = (1 / 4 : ℝ) := by
            have hhalf : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by
              rw [div_pow, one_pow, sq_sqrt (by norm_num)]
            rw [show (1 / √2) ^ 4 = ((1 / √2) ^ 2) ^ 2 by ring, hhalf]; norm_num
          have hm4 : Measurable (fun x : ℝ ↦ x ^ 4) := by fun_prop
          have hg4 : ∫ ω, ((1 / 4 : ℝ) * ω (s, 0, 0, 0)) ^ 4 ∂erratum2P =
              (1 / 256 : ℝ) * 3 := by
            have heq : (fun ω : WitnessOmega ↦ ((1 / 4 : ℝ) * ω (s, 0, 0, 0)) ^ 4) =
                fun ω ↦ (1 / 256 : ℝ) * (ω (s, 0, 0, 0) - 0) ^ 4 := by ext ω; ring
            rw [heq, integral_const_mul,
              integral_comp_measurable_of_hasLaw hg_law hsub4,
              TauCeti.Probability.integral_sub_pow_four_gaussianReal]
            norm_num
          have hri : ∀ i : Fin 2, ∫ ω, ((1 / √2) * erratum2Copy s 0 i ω) ^ 4 ∂erratum2P = 1 / 4 :=
            fun i ↦ by
              have heq : (fun ω ↦ ((1 / √2) * erratum2Copy s 0 i ω) ^ 4) =
                  fun ω ↦ (1 / √2) ^ 4 * erratum2Copy s 0 i ω ^ 4 := by ext ω; ring
              rw [heq, integral_const_mul, hquarter,
                integral_comp_measurable_of_hasLaw (erratum2Copy_zero_hasLaw s i) hm4,
                integral_pow_four_rademacher, mul_one]
          rw [hg4, hri 0, hri 1]; norm_num
      | succ m =>
          have hg_law := erratum2_coord_gaussian s (m + 1)
          have hmean0 : ∫ ω, erratum2Noise s (m + 1) ω ∂erratum2P = 0 := by
            simp only [erratum2Noise, integral_const_mul, hg_law.integral_eq,
              integral_id_gaussianReal, mul_zero]
          rw [hmean0]
          simp only [sub_zero]
          have heq : (fun ω ↦ erratum2Noise s (m + 1) ω ^ 4) =
              fun ω ↦ ((1 / 4 : ℝ) ^ (m + 2)) ^ 4 * (ω (s, m + 1, 0, 0) - 0) ^ 4 := by
            ext ω; simp [erratum2Noise, mul_pow]
          rw [heq, integral_const_mul,
            integral_comp_measurable_of_hasLaw hg_law hsub4,
            TauCeti.Probability.integral_sub_pow_four_gaussianReal]
          have hpow : ((1 / 4 : ℝ) ^ (m + 2)) ^ 4 = (1 / 256 : ℝ) ^ (m + 2) := by
            rw [← pow_mul, show (m + 2) * 4 = 4 * (m + 2) by ring, pow_mul]; norm_num
          rw [hpow, NNReal.coe_one, one_pow, mul_one]
          have h1 : (1 / 256 : ℝ) ^ (m + 2) ≤ (1 / 256 : ℝ) ^ (m + 1) := by
            rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
          have h2 : (1 / 256 : ℝ) ^ (m + 1) ≤ (1 - (1 / 2 : ℝ)) ^ (4 * (m + 1)) := by
            rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) (m + 1)
          have hpos : 0 ≤ (1 - (1 / 2 : ℝ)) ^ (4 * (m + 1)) := by positivity
          linarith

private lemma erratum2_stdize_succ_zero_hasLaw (s : Fin 2) :
    HasLaw (stdize erratum2P (erratum2Var s 1)) (gaussianReal 0 1) erratum2P := by
  have h1 := erratum2Var_succ_hasLaw s 0
  have hint : ∫ ω, erratum2Var s 1 ω ∂erratum2P = 0 := by
    rw [h1.integral_eq, integral_id_gaussianReal]
  have hvar : variance (erratum2Var s 1) erratum2P = 1 / 16 := by
    rw [h1.variance_eq, variance_id_gaussianReal]; rfl
  have heq : stdize erratum2P (erratum2Var s 1) = fun ω ↦ erratum2Var s 1 ω / (1 / 4 : ℝ) := by
    ext ω
    rw [stdize_def, hint, hvar, sub_zero]
    have hsqrt : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [hsqrt]
  rw [heq]
  have hdiv := gaussianReal_div_const h1 (1 / 4 : ℝ)
  convert hdiv using 2
  · norm_num
  · apply Subtype.ext; change (1 : ℝ) = (1 / 16 : ℝ) / ((1 / 4 : ℝ) ^ 2); norm_num

end PrivateHelpers

section Errata

/-- Printed second-effect perturbation remainder on line 836 of `arXiv:1911.06444v1`,
`(σ_{Y,n} / σ_{n+1}) ((Δ_n - E[Δ_n]) / σ_{Y,n}) = (Δ_n - E[Δ_n]) / σ_{n+1}`, which
erroneously writes `Δ_n` in place of `Λ_n`. -/
@[expose] def gammaTermYPrinted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Δ n ω - ∫ ω', Δ n ω' ∂P) / √(variance (twoEffectSum X Y (n + 1)) P)

/-- Definitional equation for `gammaTermYPrinted`. -/
lemma gammaTermYPrinted_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaTermYPrinted P X Y Δ n ω =
      (Δ n ω - ∫ ω', Δ n ω' ∂P) / √(variance (twoEffectSum X Y (n + 1)) P) :=
  rfl

/-- Printed total perturbation remainder `Γ_{X,Δ,n} + Γ_{Y,Λ,n}^{printed}` from line 836
of `arXiv:1911.06444v1`. -/
@[expose] def gammaSumPrinted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  gammaTermX P X Y Δ n ω + gammaTermYPrinted P X Y Δ n ω

/-- Definitional equation for `gammaSumPrinted`. -/
lemma gammaSumPrinted_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaSumPrinted P X Y Δ n ω = gammaTermX P X Y Δ n ω + gammaTermYPrinted P X Y Δ n ω :=
  rfl

/-- The printed perturbation remainder `gammaSumPrinted` satisfies the decomposition identity on
line 824 of `arXiv:1911.06444v1` if and only if `Δ_n - E[Δ_n] = Λ_n - E[Λ_n]`. -/
theorem erratum1_printed_decomposition_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hXm : ∀ n, MemLp (X n) 2 P) (hYm : ∀ n, MemLp (Y n) 2 P)
    (hΔm : ∀ n, MemLp (Δ n) 2 P) (hΛm : ∀ n, MemLp (Λ n) 2 P)
    {n : ℕ} (hlam : twoEffectLambda a b n ≠ 0)
    (hσX : 0 < variance (X n) P) (hσY : 0 < variance (Y n) P)
    (hσZ : 0 < variance (twoEffectSum X Y (n + 1)) P) (ω : Ω) :
    stdize P (twoEffectSum X Y (n + 1)) ω =
      rRatioX P X Y a b n * uTermX P Xcopy a b n ω +
        rRatioY P X Y a b n * uTermY P Ycopy a b n ω +
        gammaSumPrinted P X Y Δ n ω ↔
    Δ n ω - ∫ ω', Δ n ω' ∂P = Λ n ω - ∫ ω', Λ n ω' ∂P := by
  rw [stdize_twoEffectSum_succ_eq P hX hY hXm hYm hΔm hΛm hlam hσX hσY ω,
    gammaSum_def, gammaSumPrinted_def]
  have hσZ_ne : √(variance (twoEffectSum X Y (n + 1)) P) ≠ 0 := (sqrt_pos.mpr hσZ).ne'
  constructor
  · intro h
    have h1 : gammaTermY P X Y Λ n ω = gammaTermYPrinted P X Y Δ n ω := by linarith
    rw [gammaTermY_def, gammaTermYPrinted_def, div_eq_div_iff hσZ_ne hσZ_ne] at h1
    exact (mul_right_cancel₀ hσZ_ne h1).symm
  · intro h
    have h1 : gammaTermY P X Y Λ n ω = gammaTermYPrinted P X Y Δ n ω := by
      rw [gammaTermY_def, gammaTermYPrinted_def, h]
    linarith

/-- Explicit counterexample on a genuine two-effect linear recursion system satisfying all
standing hypotheses of Theorem 1.4 where the printed `Γ_{Y,Λ,0}` formula on line 836 of
`arXiv:1911.06444v1` violates the decomposition `Z~_1 = r_{X,0} U_{X,1} + r_{Y,0} U_{Y,1} + Γ_0`. -/
theorem erratum1_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (k l : ℕ) (X : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ)
      (a : ℕ → Fin k → ℝ) (Δ : ℕ → Ω → ℝ) (aLim : Fin k → ℝ)
      (Y : ℕ → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
      (b : ℕ → Fin l → ℝ) (Λ : ℕ → Ω → ℝ) (bLim : Fin l → ℝ)
      (δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ)
      (δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ) (ω : Ω),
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
        stdize P (twoEffectSum X Y 1) ω ≠
          rRatioX P X Y a b 0 * uTermX P Xcopy a b 0 ω +
            rRatioY P X Y a b 0 * uTermY P Ycopy a b 0 ω +
            gammaSumPrinted P X Y Δ 0 ω := by
  let ω₀ : WitnessOmega := fun idx ↦ if idx.1 = 0 then 1 else -1
  refine ⟨WitnessOmega, inferInstance, erratum2P, inferInstance, 2, 2,
    erratum2Var 0, erratum2Copy 0, witnessWeight, erratum2Noise 0, witnessWeightLim,
    erratum2Var 1, erratum2Copy 1, witnessWeight, erratum2Noise 1, witnessWeightLim,
    1 / 16, 1 / 2, 1 / 4, 2, 0, 1 / 2, 2, 4,
    1 / 16, 1 / 2, 1 / 4, 2, 0, 1 / 2, 2, 4, ω₀,
    erratum2_isApproxLinearRecursion 0, erratum2_isApproxLinearRecursion 1,
    erratum2_indepTwoRecursions, erratum2_cond1 0, erratum2_cond1 1,
    erratum2_cond2 0, erratum2_cond2 1, ?_, ?_, ?_, ?_⟩
  · rw [psiCoeff_def]; norm_num
  · rw [psiCoeff_def]; norm_num
  · intro n
    rw [(erratum2_identDistrib_sides n).variance_eq, sub_self, abs_zero]
    exact div_nonneg (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
      (le_max_of_le_left (lambdaSq_nonneg _))
  · have hlam : twoEffectLambda witnessWeight witnessWeight 0 ≠ 0 := by
      have hsq : twoEffectLambdaSq witnessWeight witnessWeight 0 = 2 := by
        rw [twoEffectLambdaSq_def]
        change lambdaSq witnessWeightLim + lambdaSq witnessWeightLim = 2
        rw [witness_lambdaSq_lim]; norm_num
      rw [twoEffectLambda_def, hsq]; exact (sqrt_pos.mpr (by norm_num)).ne'
    have hc1_0 := linearRecursionCond1_iff.mp (erratum2_cond1 0)
    have hc1_1 := linearRecursionCond1_iff.mp (erratum2_cond1 1)
    have hσX := variance_pos_of_cond1 (erratum2_cond1 0) 0
    have hσY := variance_pos_of_cond1 (erratum2_cond1 1) 0
    have hZ_indep : IndepFun (erratum2Var 0 1) (erratum2Var 1 1) erratum2P :=
      ((indepTwoRecursions_iff.mp erratum2_indepTwoRecursions) 1).comp
        measurable_fst measurable_fst
    have hσZ : 0 < variance (twoEffectSum (erratum2Var 0) (erratum2Var 1) 1) erratum2P := by
      have heq : twoEffectSum (erratum2Var 0) (erratum2Var 1) 1 =
          erratum2Var 0 1 + erratum2Var 1 1 := by ext ω; simp [twoEffectSum_def]
      rw [heq, hZ_indep.variance_add (hc1_0.2.2.2.2.2.2 1).1 (hc1_1.2.2.2.2.2.2 1).1]
      exact add_pos (variance_pos_of_cond1 (erratum2_cond1 0) 1)
        (variance_pos_of_cond1 (erratum2_cond1 1) 1)
    rw [ne_eq, erratum1_printed_decomposition_iff erratum2P
      (erratum2_isApproxLinearRecursion 0) (erratum2_isApproxLinearRecursion 1)
      (fun n ↦ (hc1_0.2.2.2.2.2.2 n).1) (fun n ↦ (hc1_1.2.2.2.2.2.2 n).1)
      (fun n ↦ (hc1_0.2.2.2.2.2.2 n).2.1) (fun n ↦ (hc1_1.2.2.2.2.2.2 n).2.1)
      hlam hσX hσY hσZ ω₀]
    rw [erratum2Noise_zero_integral 0, erratum2Noise_zero_integral 1]
    simp only [erratum2Noise, erratum2Copy, ω₀, ↓reduceIte, Fin.isValue, one_ne_zero, sub_zero]
    intro h
    have h1 : 1 / √2 = 1 / 8 := by linarith
    have hsq : (1 / √2) ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [h1]
    rw [div_pow, one_pow, sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Explicit counterexample at `n = 1` (`1 ≥ 1`) to Lemma 2.2
(`arXiv:1911.06444v1`, lines 537–548): on a genuine two-effect linear recursion system satisfying
all standing assumptions where `X_0, Y_0` are Rademacher and `X_1, Y_1` are centered Gaussian,
`W₁(ℒ(U_1), ℒ(U_1*)) > 0` while `W₁(ℒ(X~_1), ℒ(X~_1*)) + W₁(ℒ(Y~_1), ℒ(Y~_1*)) = 0 + 0 = 0`. -/
theorem erratum2_boundLU_counterexample :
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
        ¬ (TauCeti.wassersteinEDist 1
              (P.map (uSeq P Xcopy Ycopy a b 1))
              (zeroBiasMeasure (P.map (uSeq P Xcopy Ycopy a b 1))) ≤
            TauCeti.wassersteinEDist 1
              (P.map (stdize P (X 1)))
              (zeroBiasMeasure (P.map (stdize P (X 1)))) +
            TauCeti.wassersteinEDist 1
              (P.map (stdize P (Y 1)))
              (zeroBiasMeasure (P.map (stdize P (Y 1))))) := by
  refine ⟨WitnessOmega, inferInstance, erratum2P, inferInstance, 2, 2,
    erratum2Var 0, erratum2Copy 0, witnessWeight, erratum2Noise 0, witnessWeightLim,
    erratum2Var 1, erratum2Copy 1, witnessWeight, erratum2Noise 1, witnessWeightLim,
    1 / 16, 1 / 2, 1 / 4, 2, 0, 1 / 2, 2, 4,
    1 / 16, 1 / 2, 1 / 4, 2, 0, 1 / 2, 2, 4,
    erratum2_isApproxLinearRecursion 0, erratum2_isApproxLinearRecursion 1,
    erratum2_indepTwoRecursions, erratum2_cond1 0, erratum2_cond1 1,
    erratum2_cond2 0, erratum2_cond2 1, ?_, ?_, ?_, ?_⟩
  · rw [psiCoeff_def]; norm_num
  · rw [psiCoeff_def]; norm_num
  · intro n
    rw [(erratum2_identDistrib_sides n).variance_eq, sub_self, abs_zero]
    exact div_nonneg (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
      (le_max_of_le_left (lambdaSq_nonneg _))
  · rw [(erratum2_stdize_succ_zero_hasLaw 0).map_eq, (erratum2_stdize_succ_zero_hasLaw 1).map_eq,
      zeroBiasMeasure_gaussianReal one_ne_zero, TauCeti.wassersteinEDist_self, add_zero,
      nonpos_iff_eq_zero,
      TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top]
    intro hzb
    let U₁ := uSeq erratum2P (erratum2Copy 0) (erratum2Copy 1) witnessWeight witnessWeight 1
    have hU₁_eq : ∀ ω, U₁ ω =
        (1 / 2 : ℝ) * ω (0, 0, 1, 0) + (1 / 2 : ℝ) * ω (0, 0, 2, 0) +
          (1 / 2 : ℝ) * ω (1, 0, 1, 0) + (1 / 2 : ℝ) * ω (1, 0, 2, 0) := by
      intro ω
      have hstd_copy : ∀ (s : Fin 2) (i : Fin 2),
          stdize erratum2P (erratum2Copy s 0 i) ω = erratum2Copy s 0 i ω := fun s i ↦ by
        rw [stdize_def, (erratum2Copy_zero_hasLaw s i).integral_eq, integral_id_rademacher,
          (erratum2Copy_zero_hasLaw s i).variance_eq, variance_id_rademacher,
          sqrt_one, sub_zero, div_one]
      have hlam : twoEffectLambda witnessWeight witnessWeight 0 = √2 := by
        have hsq : twoEffectLambdaSq witnessWeight witnessWeight 0 = 2 := by
          rw [twoEffectLambdaSq_def]
          change lambdaSq witnessWeightLim + lambdaSq witnessWeightLim = 2
          rw [witness_lambdaSq_lim]; norm_num
        rw [twoEffectLambda_def, hsq]
      have hwt : (1 / √2) / √2 = (1 / 2 : ℝ) := by
        rw [div_div, Real.mul_self_sqrt (by norm_num)]
      simp only [U₁, uSeq_succ, uNext_def, uTermX_def, uTermY_def, Fin.sum_univ_two,
        hstd_copy, hlam, witnessWeight, hwt]
      simp only [erratum2Copy, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    have hU₁_meas : Measurable U₁ := by
      have heq : U₁ = fun ω ↦ (1 / 2 : ℝ) * ω (0, 0, 1, 0) + (1 / 2 : ℝ) * ω (0, 0, 2, 0) +
          (1 / 2 : ℝ) * ω (1, 0, 1, 0) + (1 / 2 : ℝ) * ω (1, 0, 2, 0) := funext hU₁_eq
      rw [heq]; fun_prop
    have hμU : IsProbabilityMeasure (erratum2P.map U₁) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hU₁_meas.aemeasurable MeasurableSet.univ]; simp⟩
    have hm5 : MeasurableSet ({-2, -1, 0, 1, 2} : Set ℝ) := by
      repeat' apply MeasurableSet.insert
      exact measurableSet_singleton _
    have hm2 : MeasurableSet ({-1, 1} : Set ℝ) := (measurableSet_singleton _).insert _
    have hcompl : erratum2P (U₁ ⁻¹' {-2, -1, 0, 1, 2})ᶜ = 0 := by
      have hae : ∀ idx : WitnessIdx, erratum2Marginal idx = rademacherMeasure →
          erratum2P ((fun ω : WitnessOmega ↦ ω idx) ⁻¹' ({-1, 1} : Set ℝ)ᶜ) = 0 := by
        intro idx hm
        have hev : erratum2P ((fun ω : WitnessOmega ↦ ω idx) ⁻¹' ({-1, 1} : Set ℝ)ᶜ) =
            (erratum2P.map (fun ω : WitnessOmega ↦ ω idx)) ({-1, 1} : Set ℝ)ᶜ :=
          (Measure.map_apply (measurable_pi_apply idx) hm2.compl).symm
        rw [hev, erratum2_eval_map, hm]; exact rademacherMeasure_compl_pair
      have hsub : (U₁ ⁻¹' {-2, -1, 0, 1, 2})ᶜ ⊆
          ((fun ω : WitnessOmega ↦ ω (0, 0, 1, 0)) ⁻¹' ({-1, 1} : Set ℝ)ᶜ) ∪
          ((fun ω : WitnessOmega ↦ ω (0, 0, 2, 0)) ⁻¹' ({-1, 1} : Set ℝ)ᶜ) ∪
          ((fun ω : WitnessOmega ↦ ω (1, 0, 1, 0)) ⁻¹' ({-1, 1} : Set ℝ)ᶜ) ∪
          ((fun ω : WitnessOmega ↦ ω (1, 0, 2, 0)) ⁻¹' ({-1, 1} : Set ℝ)ᶜ) := by
        intro ω hω; by_contra hnot
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, not_or, not_not] at hnot
        obtain ⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩ := hnot
        apply hω
        simp only [Set.mem_preimage, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx0 hx1 hy0 hy1 ⊢
        rw [hU₁_eq]
        rcases hx0 with h | h <;> rcases hx1 with h' | h' <;>
          rcases hy0 with k | k <;> rcases hy1 with k' | k' <;>
          simp only [h, h', k, k'] <;> norm_num
      have hunion_null : ∀ A B : Set WitnessOmega,
          erratum2P A = 0 → erratum2P B = 0 → erratum2P (A ∪ B) = 0 := fun A B hA hB ↦
        le_antisymm ((measure_union_le (μ := erratum2P) A B).trans (by rw [hA, hB]; simp)) zero_le
      refine measure_mono_null hsub
        (hunion_null _ _ (hunion_null _ _ (hunion_null _ _ ?_ ?_) ?_) ?_)
      · exact hae (0, 0, 1, 0) (by simp [erratum2Marginal])
      · exact hae (0, 0, 2, 0) (by simp [erratum2Marginal])
      · exact hae (1, 0, 1, 0) (by simp [erratum2Marginal])
      · exact hae (1, 0, 2, 0) (by simp [erratum2Marginal])
    have hSupp : (erratum2P.map U₁) ({-2, -1, 0, 1, 2} : Set ℝ) = 1 := by
      rw [Measure.map_apply hU₁_meas hm5, ← prob_compl_eq_zero_iff (hU₁_meas hm5)]; exact hcompl
    have hGauss_zero : gaussianReal 0 1 ({-2, -1, 0, 1, 2} : Set ℝ) = 0 := by
      refine gaussianReal_absolutelyContinuous 0 one_ne_zero ?_
      have hc : ({-2, -1, 0, 1, 2} : Set ℝ).Countable := by simp
      exact hc.measure_zero volume
    have hU_ne_gauss : erratum2P.map U₁ ≠ gaussianReal 0 1 := by
      intro heq; rw [heq, hGauss_zero] at hSupp; norm_num at hSupp
    have hU_mem2 : MemLp id 2 (erratum2P.map U₁) := by
      refine MemLp.of_bound aestronglyMeasurable_id 2 ?_
      rw [ae_iff]
      dsimp only [id_eq]
      have hset : {a : ℝ | ¬‖a‖ ≤ 2} = {a : ℝ | ‖a‖ ≤ 2}ᶜ := rfl
      rw [hset,
        Measure.map_apply hU₁_meas (measurableSet_le measurable_norm measurable_const).compl]
      have hsub : U₁ ⁻¹' {x : ℝ | ‖x‖ ≤ 2}ᶜ ⊆ (U₁ ⁻¹' {-2, -1, 0, 1, 2})ᶜ := by
        intro ω hω hmem; apply hω
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
          Real.norm_eq_abs] at hmem ⊢
        rcases hmem with h | h | h | h | h <;> rw [h] <;> norm_num
      exact measure_mono_null hsub hcompl
    have hm_half : ∀ s i, MemLp (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy s 0 i ω) 2 erratum2P :=
      fun s i ↦ by
        have hsm := (memLp_of_hasLaw (erratum2Copy_zero_hasLaw s i)
          (memLp_id_rademacher 2)).const_mul (1 / 2 : ℝ)
        simpa only [smul_eq_mul] using hsm
    have hU_mean : ∫ x, x ∂(erratum2P.map U₁) = 0 := by
      change ∫ x, id x ∂(erratum2P.map U₁) = 0
      rw [integral_map hU₁_meas.aemeasurable aestronglyMeasurable_id]
      have h0 : ∀ s i, ∫ ω, erratum2Copy s 0 i ω ∂erratum2P = 0 := fun s i ↦ by
        rw [(erratum2Copy_zero_hasLaw s i).integral_eq, integral_id_rademacher]
      have heq : (fun ω ↦ id (U₁ ω)) =
          fun ω ↦ (((1 / 2 : ℝ) * erratum2Copy 0 0 0 ω + (1 / 2 : ℝ) * erratum2Copy 0 0 1 ω) +
            (1 / 2 : ℝ) * erratum2Copy 1 0 0 ω) + (1 / 2 : ℝ) * erratum2Copy 1 0 1 ω := by
        ext ω; rw [id_eq, hU₁_eq]; rfl
      have hint : ∀ s i, Integrable (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy s 0 i ω) erratum2P :=
        fun s i ↦ (hm_half s i).integrable one_le_two
      rw [heq,
        integral_add
          (f := fun ω ↦
            ((1 / 2 : ℝ) * erratum2Copy 0 0 0 ω + (1 / 2 : ℝ) * erratum2Copy 0 0 1 ω) +
            (1 / 2 : ℝ) * erratum2Copy 1 0 0 ω)
          (((hint 0 0).add (hint 0 1)).add (hint 1 0)) (hint 1 1),
        integral_add
          (f := fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 0 0 0 ω + (1 / 2 : ℝ) * erratum2Copy 0 0 1 ω)
          ((hint 0 0).add (hint 0 1)) (hint 1 0),
        integral_add (f := fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 0 0 0 ω) (hint 0 0) (hint 0 1)]
      simp only [integral_const_mul, h0]; ring
    have hU_sq : ∫ x, x ^ 2 ∂(erratum2P.map U₁) = 1 := by
      have hvar_eq : variance U₁ erratum2P = ∫ x, x ^ 2 ∂(erratum2P.map U₁) := by
        have hmemU : MemLp U₁ 2 erratum2P :=
          (memLp_map_measure_iff aestronglyMeasurable_id hU₁_meas.aemeasurable).mp hU_mem2
        rw [variance_eq_sub hmemU]
        dsimp only [Pi.pow_apply]
        have hmeanU : ∫ ω, U₁ ω ∂erratum2P = 0 := by
          change ∫ ω, id (U₁ ω) ∂erratum2P = 0
          rw [← integral_map hU₁_meas.aemeasurable aestronglyMeasurable_id]; exact hU_mean
        rw [hmeanU]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
        have hsq_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (erratum2P.map U₁) := by fun_prop
        change ∫ ω, (fun x : ℝ ↦ x ^ 2) (U₁ ω) ∂erratum2P = _
        rw [← integral_map hU₁_meas.aemeasurable hsq_meas]
      rw [← hvar_eq]
      have hm := hm_half
      have hv_copy : ∀ s i, variance (erratum2Copy s 0 i) erratum2P = 1 := fun s i ↦ by
        rw [(erratum2Copy_zero_hasLaw s i).variance_eq, variance_id_rademacher]
      dsimp only [erratum2P] at hm hv_copy ⊢
      have hind_side : ∀ s : Fin 2, IndepFun (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy s 0 0 ω)
          (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy s 0 1 ω) (Measure.infinitePi erratum2Marginal) :=
        fun s ↦
          indepFun_infinitePi_sets (S := ({(s, 0, 1, 0)} : Set WitnessIdx))
            (T := ({(s, 0, 2, 0)} : Set WitnessIdx))
            (by rw [Set.disjoint_singleton_left]; simp)
            (g := fun z : ({(s, 0, 1, 0)} : Set WitnessIdx) → ℝ ↦
              (1 / 2 : ℝ) * z ⟨(s, 0, 1, 0), rfl⟩)
            (h := fun z : ({(s, 0, 2, 0)} : Set WitnessIdx) → ℝ ↦
              (1 / 2 : ℝ) * z ⟨(s, 0, 2, 0), rfl⟩)
            ((measurable_const (a := (1 / 2 : ℝ))).mul (measurable_pi_apply _))
            ((measurable_const (a := (1 / 2 : ℝ))).mul (measurable_pi_apply _))
      have hdisj_XY : Disjoint ({(0, 0, 1, 0), (0, 0, 2, 0)} : Set WitnessIdx)
          ({(1, 0, 1, 0), (1, 0, 2, 0)} : Set WitnessIdx) := by
        rw [Set.disjoint_left]; intro x hx1 hx2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
        rcases hx1 with rfl | rfl <;> simp at hx2
      have hg_meas : Measurable (fun z : ({(0, 0, 1, 0), (0, 0, 2, 0)} : Set WitnessIdx) → ℝ ↦
          (1 / 2 : ℝ) * z ⟨(0, 0, 1, 0), by simp⟩ +
            (1 / 2 : ℝ) * z ⟨(0, 0, 2, 0), by simp⟩) := by fun_prop
      have hh_meas : Measurable (fun z : ({(1, 0, 1, 0), (1, 0, 2, 0)} : Set WitnessIdx) → ℝ ↦
          (1 / 2 : ℝ) * z ⟨(1, 0, 1, 0), by simp⟩ +
            (1 / 2 : ℝ) * z ⟨(1, 0, 2, 0), by simp⟩) := by fun_prop
      have hind_XY : IndepFun
          ((fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 0 0 0 ω) +
            (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 0 0 1 ω))
          ((fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 1 0 0 ω) +
            (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 1 0 1 ω))
          (Measure.infinitePi erratum2Marginal) :=
        indepFun_infinitePi_sets hdisj_XY hg_meas hh_meas
      have heq : U₁ =
          ((fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 0 0 0 ω) +
            (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 0 0 1 ω)) +
          ((fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 1 0 0 ω) +
            (fun ω ↦ (1 / 2 : ℝ) * erratum2Copy 1 0 1 ω)) := by
        ext ω; rw [hU₁_eq]
        simp only [Pi.add_apply, erratum2Copy, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring
      rw [heq, hind_XY.variance_add ((hm 0 0).add (hm 0 1)) ((hm 1 0).add (hm 1 1)),
        (hind_side 0).variance_add (hm 0 0) (hm 0 1),
        (hind_side 1).variance_add (hm 1 0) (hm 1 1)]
      simp only [variance_const_mul, hv_copy]
      norm_num
    exact hU_ne_gauss ((zeroBiasMeasure_eq_self_iff_eq_gaussianReal
      hU_mem2 hU_mean one_ne_zero (by simpa using hU_sq)).mp hzb.symm)

end Errata

end Papers.arxiv_1911_06444
