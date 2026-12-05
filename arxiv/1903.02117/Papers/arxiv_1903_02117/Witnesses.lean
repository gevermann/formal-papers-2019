module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Ion Necoara, "Random
   minibatch subgradient algorithms for convex problems with functional constraints",
   arXiv:1903.02117 (v2), https://arxiv.org/abs/1903.02117, DOI:
   https://doi.org/10.1007/s00245-019-09609-7. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_02117.Problem
public import Papers.arxiv_1903_02117.ParallelDet
public import Papers.arxiv_1903_02117.ParallelConv
public import Papers.arxiv_1903_02117.Sequential

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Non-Vacuity Witnesses and Sharpness Counterexamples

Non-degenerate intended-domain joint-hypothesis witnesses on `EuclideanSpace ℝ (Fin 2)` for both
the parallel and sequential random minibatch projection algorithms, together with compiling
counterexamples for the three source-errata hypotheses, formalized under standard Lean axioms.

## Main declarations

- **Concrete 2D benchmark problem**: `witnessY2`, `witnessY2_def`, `witnessF2`, `witnessF2_def`,
  `witnessG2`, `witnessG2_def`, `witness2_isProblemAssumption`, `witness2_optVal`,
  `witness2_zero_mem_optSet`, `witness2_nonempty_diff`, `witness2_infDist_sq_le`.
- **Non-degenerate trajectory witnesses**: `exists_nontrivial_parallel_witness`,
  `exists_nontrivial_sequential_witness`.
- **Source-errata counterexamples**: `lemma_c_without_nonempty_diff_counterexample`,
  `stepsize_k1_gamma_counterexample`, `sequential_without_substep_regularity_counterexample`.

## Source correspondence

Read against `random-projection_rate_final.tex` (`arXiv:1903.02117v2`):
- Joint satisfiability of Assumptions 1–2, Section 2.3, Theorem 2, and Theorem 3:
  `witness2_isProblemAssumption`, `exists_nontrivial_parallel_witness`,
  `exists_nontrivial_sequential_witness`.
- Lemma 1 (lines 253–276) without an infeasible point `y ∈ Y \ X`:
  `lemma_c_without_nonempty_diff_counterexample`.
- Eqs. (20)–(21) and (33) (lines 559–579 and 837–849, `1 - γ_k ≥ 1 / 3` at `k = 1`):
  `stepsize_k1_gamma_counterexample`.
- Lines 783–799 (sequential contraction without substep regularity):
  `sequential_without_substep_regularity_counterexample`.

## Formalization notes

Constructs compiling counterexamples on genuine Euclidean carriers satisfying every standing
hypothesis of `arXiv:1903.02117v2` (including full `μ`-strong convexity of `f` on `Y`) for:
(1) Lemma 1 when `Y \ X = ∅`, (2) Eqs. (21) and (33) at `k = 1`, and (3) the sequential
contraction claim under `HasCondRegularity` alone without substep conditional regularity.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped InnerProductSpace MeasureTheory ENNReal

namespace Papers.arxiv_1903_02117

/-! ### 1. Private analytic, projection, and product-measure helpers -/

section PrivateHelpers

private lemma convexOn_norm_sq {n : ℕ} :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) := by
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖u‖ - ‖v‖)]
    rw [hab, one_mul] at hsq
    simpa only [smul_eq_mul] using (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq⟩

private lemma convexOn_half_norm_sq {n : ℕ} :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
  (convexOn_norm_sq (n := n)).smul (by norm_num)

private lemma mem_hilbertSubdiff_half_norm_sq_iff {n : ℕ}
    {x s : EuclideanSpace ℝ (Fin n)} :
    s ∈ Optimization.hilbertSubdiff (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x ↔ s = x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  constructor
  · intro hs
    have hself := hs s
    have hsq : (1 / 2 : ℝ) * ‖s - x‖ ^ 2 ≤ 0 := by
      have hid : ‖s - x‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪s, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real s x
      have hin : ⟪s, s - x⟫_ℝ = ‖s‖ ^ 2 - ⟪s, x⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hzero : ‖s - x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · intro hs y
    rw [hs]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
    have hid : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real y x
    have hin : ⟪x, y - x⟫_ℝ = ⟪y, x⟫_ℝ - ‖x‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith

private lemma mem_hilbertSubdiff_norm_sq_iff {n : ℕ}
    {x s : EuclideanSpace ℝ (Fin n)} :
    s ∈ Optimization.hilbertSubdiff (fun z ↦ ‖z‖ ^ 2) x ↔ s = (2 : ℝ) • x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  constructor
  · intro hs
    have hself := hs (x + (1 / 2 : ℝ) • (s - (2 : ℝ) • x))
    rw [add_sub_cancel_left] at hself
    have hnorm_add :
        ‖x + (1 / 2 : ℝ) • (s - (2 : ℝ) • x)‖ ^ 2 =
          ‖x‖ ^ 2 + ⟪x, s - (2 : ℝ) • x⟫_ℝ + (1 / 4 : ℝ) * ‖s - (2 : ℝ) • x‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        mul_pow]
      ring
    have hin :
        ⟪s, (1 / 2 : ℝ) • (s - (2 : ℝ) • x)⟫_ℝ =
          (1 / 2 : ℝ) * ‖s - (2 : ℝ) • x‖ ^ 2 + ⟪x, s - (2 : ℝ) • x⟫_ℝ := by
      rw [real_inner_smul_right]
      have hsub : ⟪s, s - (2 : ℝ) • x⟫_ℝ =
          ‖s - (2 : ℝ) • x‖ ^ 2 + 2 * ⟪x, s - (2 : ℝ) • x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left]
        ring
      linarith
    have hsq : (1 / 4 : ℝ) * ‖s - (2 : ℝ) • x‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖s - (2 : ℝ) • x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · intro hs y
    rw [hs]
    have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    have hid : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real y x
    have hin : ⟪(2 : ℝ) • x, y - x⟫_ℝ = 2 * ⟪y, x⟫_ℝ - 2 * ‖x‖ ^ 2 := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    linarith

private lemma stronglyConvexOn_half_norm_sq {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x,
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪s, y - x⟫_ℝ + ((1 : ℝ) / 2) * ‖y - x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  intro x _ y _ s hs
  rw [mem_hilbertSubdiff_half_norm_sq_iff.mp hs, norm_sub_sq_real y x, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

private lemma stronglyConvexOn_norm_sq {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff (fun z ↦ ‖z‖ ^ 2) x,
      ‖x‖ ^ 2 + ⟪s, y - x⟫_ℝ + ((1 : ℝ) / 2) * ‖y - x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  intro x _ y _ s hs
  rw [mem_hilbertSubdiff_norm_sq_iff.mp hs, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  have hid := norm_sub_sq_real y x
  nlinarith [sq_nonneg ‖y - x‖]

private lemma hilbertSubdiff_posPart_of_mem_hilbertSubdiff {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < posPart (h x)) (hd : d ∈ Optimization.hilbertSubdiff h x) :
    d ∈ Optimization.hilbertSubdiff (fun z ↦ posPart (h z)) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [posPart_of_nonneg (posPart_pos_iff.mp hpos).le]
  exact (Optimization.mem_hilbertSubdiff_iff.mp hd y).trans (le_posPart (h y))

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma optSet_singleton_zero {n : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hfeas_eq : feasibleSet Y g = {0}) (hf0 : f 0 = 0) :
    optVal Y f g = 0 ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ optSet Y f g := by
  have hfeas0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ feasibleSet Y g := by
    rw [hfeas_eq]
    exact Set.mem_singleton 0
  have hoptVal : optVal Y f g = 0 := by
    rw [optVal_def, hfeas_eq, Set.image_singleton, hf0, csInf_singleton]
  have hopt0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ optSet Y f g := by
    rw [mem_optSet_iff, hoptVal]
    exact ⟨hfeas0, hf0⟩
  exact ⟨hoptVal, hopt0⟩

private lemma aesm_unit {Ω_u E : Type*} [Subsingleton Ω_u] (m : MeasurableSpace Ω_u)
    [NormedAddCommGroup E] {m₀ : MeasurableSpace Ω_u} (P : Measure[m₀] Ω_u)
    (u₀ : Ω_u) (F : Ω_u → E) : AEStronglyMeasurable[m] F P := by
  have heq : F = fun _ ↦ F u₀ := funext fun u ↦ by rw [Subsingleton.elim u u₀]
  rw [heq]
  exact aestronglyMeasurable_const

private noncomputable def unifTwoMeasure {α : Type*} [MeasurableSpace α] (a₀ a₁ : α) :
    Measure α :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁

private lemma isProbabilityMeasure_unifTwoMeasure {α : Type*} [MeasurableSpace α]
    (a₀ a₁ : α) : IsProbabilityMeasure (unifTwoMeasure a₀ a₁) :=
  ⟨by simp [unifTwoMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_unifTwoMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a₀ a₁ : α) (φ : α → ℝ) :
    ∫ x, φ x ∂unifTwoMeasure a₀ a₁ = (1 / 2 : ℝ) * φ a₀ + (1 / 2 : ℝ) * φ a₁ := by
  have hint0 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac a₀) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint1 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac a₁) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [unifTwoMeasure, integral_add_measure hint0 hint1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

private noncomputable def coordFiltration (𝓧 : Type*) [m𝓧 : MeasurableSpace 𝓧] (step : ℕ) :
    Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧)) where
  seq k := ⨆ j ∈ {j : ℕ | j < step * k},
    MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s j) m𝓧
  mono' k₁ k₂ hk := by
    refine iSup₂_le fun j hj ↦ le_iSup_of_le j (le_iSup_of_le ?_ le_rfl)
    exact Nat.lt_of_lt_of_le (show j < step * k₁ from hj) (Nat.mul_le_mul_left step hk)
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

private lemma measurable_eval_coordFiltration {𝓧 : Type*} [MeasurableSpace 𝓧]
    (step k j : ℕ) (hj : j < step * k) :
    Measurable[coordFiltration 𝓧 step k] (fun s : ℕ → 𝓧 ↦ s j) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

private lemma indep_iSup_lt_eval {𝓧 : Type*} [m𝓧 : MeasurableSpace 𝓧] (μ₀ : Measure 𝓧)
    [IsProbabilityMeasure μ₀] (m idx : ℕ) (hm : m ≤ idx) :
    @Indep (ℕ → 𝓧)
      (⨆ j ∈ {j : ℕ | j < m}, MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s j) m𝓧)
      (MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s idx) m𝓧)
      (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧))
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  have hind : iIndep (fun j ↦ MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s j) m𝓧)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)).iIndep
  have hdisj : Disjoint {j : ℕ | j < m} ({idx} : Set ℕ) :=
    Set.disjoint_singleton_right.mpr (by change ¬ (idx < m); omega)
  have hsup := indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le) hind hdisj
  simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using hsup

private lemma indep_coordFiltration_eval {𝓧 : Type*} [m𝓧 : MeasurableSpace 𝓧]
    (μ₀ : Measure 𝓧) [IsProbabilityMeasure μ₀] (step k idx : ℕ) (hm : step * k ≤ idx) :
    @Indep (ℕ → 𝓧) (coordFiltration 𝓧 step k)
      (MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s idx) m𝓧)
      (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧))
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  exact indep_iSup_lt_eval μ₀ (step * k) idx hm

private lemma condExp_eval_infinitePi {𝓧 : Type*} [m𝓧 : MeasurableSpace 𝓧] [Finite 𝓧]
    [MeasurableSingletonClass 𝓧] (μ₀ : Measure 𝓧) [IsProbabilityMeasure μ₀]
    (ℱ : Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧))) (k idx : ℕ)
    (hInd : @Indep (ℕ → 𝓧) (ℱ k) (MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s idx) m𝓧)
      (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧))
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)))
    (φ : 𝓧 → ℝ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ₀))[fun s ↦ φ (s idx) | ℱ k] =ᵐ[
        Measure.infinitePi (fun _ : ℕ ↦ μ₀)]
      fun _ ↦ ∫ x, φ x ∂μ₀ := by
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hm_eval : Measurable (fun s : ℕ → 𝓧 ↦ s idx) := measurable_pi_apply idx
  have hbd : ∃ C : ℝ, ∀ x : 𝓧, ‖φ x‖ ≤ C := by
    rcases isEmpty_or_nonempty 𝓧 with hE | hNE
    · exact ⟨0, fun x ↦ (hE.false x).elim⟩
    · obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x ↦ ‖φ x‖)
      exact ⟨‖φ x₀‖, hx₀⟩
  obtain ⟨C, hC⟩ := hbd
  have hInt : Integrable (fun s : ℕ → 𝓧 ↦ φ (s idx))
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) :=
    Integrable.of_bound (hφ_meas.comp hm_eval).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun s ↦ hC (s idx))
  have hInt_eq : ∫ s, φ (s idx) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀)) = ∫ x, φ x ∂μ₀ := by
    have hmap : (Measure.infinitePi (fun _ : ℕ ↦ μ₀)).map (fun s : ℕ → 𝓧 ↦ s idx) = μ₀ :=
      Measure.infinitePi_map_eval _ idx
    calc
      ∫ s, φ (s idx) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀)) =
          ∫ x, φ x ∂((Measure.infinitePi (fun _ : ℕ ↦ μ₀)).map (fun s : ℕ → 𝓧 ↦ s idx)) :=
        (integral_map hm_eval.aemeasurable hφ_meas.aestronglyMeasurable).symm
      _ = ∫ x, φ x ∂μ₀ := by rw [hmap]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hInt
    (fun s _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    aestronglyMeasurable_const).symm
  rw [setIntegral_const, smul_eq_mul, ← hInt_eq]
  exact (hInd.setIntegral_eq_mul (ℱ.le k) hm_eval.aemeasurable hs
    hφ_meas.aestronglyMeasurable).symm

end PrivateHelpers

/-! ### 2. Concrete 2D benchmark problem on `EuclideanSpace ℝ (Fin 2)` -/

section Concrete2D

/-- Base constraint set `Y = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessY2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Definitional unfolding of `witnessY2`. -/
theorem witnessY2_def : witnessY2 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Objective function `f(x) = (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessF2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `witnessF2`. -/
theorem witnessF2_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessF2 x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- Coordinate nonpositivity functional constraints `g_a(x) = ⟪e_a, x⟫_ℝ` on
`EuclideanSpace ℝ (Fin 2)` for `a : Fin 2`. -/
noncomputable def witnessG2 (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) 0 x

/-- Definitional unfolding of `witnessG2`. -/
theorem witnessG2_def (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessG2 a x = linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) 0 x := rfl

private lemma witnessG2_eq_linearConstraint (a : Fin 2) :
    witnessG2 a = linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) 0 :=
  funext (witnessG2_def a)

private lemma witnessG2_apply (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessG2 a x = x a := by
  rw [witnessG2_def, linearConstraint_def, EuclideanSpace.basisFun_inner, add_zero]

private lemma zero_mem_feasibleSet_witness2 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet witnessY2 witnessG2 := by
  rw [mem_feasibleSet_iff, witnessY2_def, Metric.mem_closedBall, dist_zero_right, norm_zero]
  exact ⟨zero_le_one, fun a ↦ by simp [witnessG2_apply]⟩

/-- The optimal value of the 2D benchmark problem `(witnessY2, witnessF2, witnessG2)` is `0`. -/
theorem witness2_optVal : optVal witnessY2 witnessF2 witnessG2 = 0 := by
  rw [optVal_def]
  have h0 : (0 : ℝ) ∈ witnessF2 '' feasibleSet witnessY2 witnessG2 :=
    ⟨0, zero_mem_feasibleSet_witness2, by simp [witnessF2_def]⟩
  refine le_antisymm (csInf_le ⟨0, fun y hy ↦ ?_⟩ h0) (le_csInf ⟨0, h0⟩ fun y hy ↦ ?_)
  · rcases hy with ⟨x, _, rfl⟩
    rw [witnessF2_def]
    positivity
  · rcases hy with ⟨x, _, rfl⟩
    rw [witnessF2_def]
    positivity

/-- The origin `0` belongs to the optimal solution set `optSet witnessY2 witnessF2 witnessG2`. -/
theorem witness2_zero_mem_optSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ optSet witnessY2 witnessF2 witnessG2 := by
  rw [mem_optSet_iff, witness2_optVal]
  exact ⟨zero_mem_feasibleSet_witness2, by simp [witnessF2_def]⟩

/-- The 2D benchmark problem `(witnessY2, witnessF2, witnessG2)` satisfies `IsProblemAssumption`
with parameters `μ = 1`, `Mf = 1`, and `Mg = 1`. -/
theorem witness2_isProblemAssumption :
    IsProblemAssumption witnessY2 witnessF2 witnessG2 1 1 1 := by
  rw [isProblemAssumption_def]
  have hf_fun : witnessF2 = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    funext witnessF2_def
  refine ⟨?_, ?_, ?_, one_pos, one_pos, one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witnessY2_def]
    exact Metric.isClosed_closedBall
  · rw [witnessY2_def]
    exact convex_closedBall 0 1
  · exact ⟨0, zero_mem_feasibleSet_witness2⟩
  · rw [hf_fun]
    exact convexOn_half_norm_sq (n := 2)
  · rw [hf_fun]
    exact stronglyConvexOn_half_norm_sq
  · rw [Optimization.hasBoundedSubgradOn_iff]
    intro x hx s hs
    rw [hf_fun, mem_hilbertSubdiff_half_norm_sq_iff] at hs
    rw [hs]
    simpa [witnessY2_def, Metric.mem_closedBall, dist_zero_right] using hx
  · intro a
    rw [witnessG2_eq_linearConstraint]
    exact convexOn_linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) 0
  · intro a
    rw [witnessG2_eq_linearConstraint]
    refine hasBoundedSubgradOn_linearConstraint witnessY2 (EuclideanSpace.basisFun (Fin 2) ℝ a) 0 1
      ?_
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 a]

/-- The benchmark constraint set `witnessY2` contains points outside `feasibleSet`, witnessed by
`!₂[(1 / 2 : ℝ), 0]`. -/
theorem witness2_nonempty_diff : (witnessY2 \ feasibleSet witnessY2 witnessG2).Nonempty := by
  refine ⟨!₂[(1 / 2 : ℝ), 0], ?_, ?_⟩
  · rw [witnessY2_def, Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  · intro hfeas
    have hle := mem_feasibleSet_g_le hfeas 0
    rw [witnessG2_apply] at hle
    norm_num at hle

/-- Pointwise quadratic error bound on `witnessY2`: for every `y ∈ witnessY2`,
`dist(y, X)^2 ≤ g_0^+(y)^2 + g_1^+(y)^2`. -/
theorem witness2_infDist_sq_le {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ witnessY2) :
    Metric.infDist y (feasibleSet witnessY2 witnessG2) ^ 2 ≤
      posPart (witnessG2 0 y) ^ 2 + posPart (witnessG2 1 y) ^ 2 := by
  let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ min (y i) 0)
  have hy'_norm : ‖y'‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    have hy_norm : ∑ i : Fin 2, y i ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, sq_le_one_iff₀ (norm_nonneg _)]
      simpa [witnessY2_def, Metric.mem_closedBall, dist_zero_right] using hy
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hy_norm
    have hmin_sq : (min (y i) 0) ^ 2 ≤ y i ^ 2 := by
      rcases le_total (y i) 0 with h | h
      · simp [min_eq_left h]
      · simp [min_eq_right h, sq_nonneg]
    simpa [y'] using hmin_sq
  have hy'_feas : y' ∈ feasibleSet witnessY2 witnessG2 := by
    rw [mem_feasibleSet_iff, witnessY2_def, Metric.mem_closedBall, dist_zero_right]
    refine ⟨hy'_norm, fun a ↦ ?_⟩
    rw [witnessG2_apply]
    exact min_le_right _ _
  have hdist_sq : Metric.infDist y (feasibleSet witnessY2 witnessG2) ^ 2 ≤ ‖y - y'‖ ^ 2 :=
    infDist_sq_le_norm_sub_sq hy'_feas
  have hdiff_sq : ‖y - y'‖ ^ 2 = posPart (witnessG2 0 y) ^ 2 + posPart (witnessG2 1 y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcomp : ∀ i : Fin 2, (y - y') i = posPart (witnessG2 i y) := fun i ↦ by
      rw [PiLp.sub_apply, witnessG2_apply, posPart_def]
      change y i - min (y i) 0 = max (y i) 0
      rcases le_total (y i) 0 with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h]
    rw [hcomp 0, hcomp 1]
  linarith

end Concrete2D

/-! ### 3. Non-degenerate parallel and sequential trajectory witnesses -/

section TrajectoryWitnesses

private lemma stronglyMeasurable_fin2_branch {Ω E : Type*} [NormedAddCommGroup E]
    {m : MeasurableSpace Ω} {ωk : Ω → Fin 2} (hω : Measurable[m] ωk)
    {v : Ω → E} (hv : StronglyMeasurable[m] v)
    (F : Fin 2 → E → E) (hF : ∀ a : Fin 2, Continuous (F a)) :
    StronglyMeasurable[m] (fun s ↦ F (ωk s) (v s)) := by
  have hset : MeasurableSet[m] {s : Ω | ωk s = 0} := hω (measurableSet_singleton 0)
  have h0 : StronglyMeasurable[m] (fun s ↦ F 0 (v s)) := (hF 0).comp_stronglyMeasurable hv
  have h1 : StronglyMeasurable[m] (fun s ↦ F 1 (v s)) := (hF 1).comp_stronglyMeasurable hv
  have heq : (fun s ↦ F (ωk s) (v s)) = fun s ↦ if ωk s = 0 then F 0 (v s) else F 1 (v s) := by
    ext s
    rcases fin2_eq_zero_or_one (ωk s) with h | h <;> simp [h]
  rw [heq]
  exact StronglyMeasurable.ite hset h0 h1

private noncomputable def parStepVec (a : Fin 2) (vk : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let d := EuclideanSpace.basisFun (Fin 2) ℝ a
  vk - (posPart (witnessG2 a vk) / ‖d‖ ^ 2) • d

private lemma continuous_parStepVec (a : Fin 2) : Continuous (parStepVec a) := by
  have hg : Continuous (witnessG2 a) := by
    have hfun : witnessG2 a = fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ a, x⟫_ℝ :=
      funext fun x ↦ by rw [witnessG2_def, linearConstraint_def, add_zero]
    rw [hfun]
    exact continuous_const.inner continuous_id
  have hpos : Continuous (fun x ↦ posPart (witnessG2 a x)) := by
    have hfun : (fun x ↦ posPart (witnessG2 a x)) = fun x ↦ max (witnessG2 a x) 0 :=
      funext fun x ↦ posPart_def _
    rw [hfun]
    exact hg.max continuous_const
  exact continuous_id.sub ((hpos.div_const _).smul continuous_const)

private lemma continuous_parIterStep (b : Bool) (αk : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      let vk := Optimization.metricProj witnessY2 (x - αk • x)
      let ω0 : Fin 2 := if b then 0 else 1
      let ω1 : Fin 2 := if b then 1 else 0
      Optimization.metricProj witnessY2
        ((1 / (2 : ℝ)) • (parStepVec ω0 vk + parStepVec ω1 vk))) := by
  let ω0 : Fin 2 := if b then 0 else 1
  let ω1 : Fin 2 := if b then 1 else 0
  have hv : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Optimization.metricProj witnessY2 (x - αk • x)) :=
    (Optimization.continuous_metricProj witnessY2).comp
      (continuous_id.sub (continuous_id.const_smul αk))
  exact (Optimization.continuous_metricProj witnessY2).comp (Continuous.const_smul
    (((continuous_parStepVec ω0).comp hv).add ((continuous_parStepVec ω1).comp hv)) (1 / (2 : ℝ)))

private noncomputable def parTrajX (α : ℕ → ℝ) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => !₂[(1 / 2 : ℝ), 0]
  | k + 1, s =>
    let xk := parTrajX α k s
    let vk := Optimization.metricProj witnessY2 (xk - α k • xk)
    let ω0 : Fin 2 := if s k then 0 else 1
    let ω1 : Fin 2 := if s k then 1 else 0
    Optimization.metricProj witnessY2
      ((1 / (2 : ℝ)) • (parStepVec ω0 vk + parStepVec ω1 vk))

private noncomputable def parTrajV (α : ℕ → ℝ) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => !₂[(1 / 2 : ℝ), 0]
  | k + 1, s => Optimization.metricProj witnessY2 (parTrajX α k s - α k • parTrajX α k s)

private lemma stronglyMeasurable_parTrajX (α : ℕ → ℝ) :
    ∀ k : ℕ, StronglyMeasurable[coordFiltration Bool 1 k] (parTrajX α k)
  | 0 => stronglyMeasurable_const
  | k + 1 => by
    have ih := (stronglyMeasurable_parTrajX α k).mono
      ((coordFiltration Bool 1).mono (Nat.le_succ k))
    have hset : MeasurableSet[coordFiltration Bool 1 (k + 1)] {s : ℕ → Bool | s k = true} :=
      (measurable_eval_coordFiltration 1 (k + 1) k (by omega)) (measurableSet_singleton true)
    have ht := (continuous_parIterStep true (α k)).comp_stronglyMeasurable ih
    have hf := (continuous_parIterStep false (α k)).comp_stronglyMeasurable ih
    have heq : parTrajX α (k + 1) = fun s ↦
        if s k = true then
          (let xk := parTrajX α k s
           let vk := Optimization.metricProj witnessY2 (xk - α k • xk)
           Optimization.metricProj witnessY2
             ((1 / (2 : ℝ)) • (parStepVec 0 vk + parStepVec 1 vk)))
        else
          (let xk := parTrajX α k s
           let vk := Optimization.metricProj witnessY2 (xk - α k • xk)
           Optimization.metricProj witnessY2
             ((1 / (2 : ℝ)) • (parStepVec 1 vk + parStepVec 0 vk))) := by
      ext s
      cases hsk : s k <;> simp [parTrajX, hsk]
    rw [heq]
    exact StronglyMeasurable.ite hset ht hf

/-- Non-degenerate parallel random minibatch witness on `EuclideanSpace ℝ (Fin 2)` with without-
replacement sampling, satisfying all hypotheses of `theorem_mainparalg` and deducing its rates. -/
theorem exists_nontrivial_parallel_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀)
      (sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x v : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (ω : ℕ → Fin 2 → Ω → Fin 2)
      (z d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      IsProblemAssumption witnessY2 witnessF2 witnessG2 1 1 1 ∧
      (∀ s, x 0 s = !₂[(1 / 2 : ℝ), 0]) ∧
      HasCondRegularity P ℱ witnessY2 witnessG2 2 ω 3 ∧
      IsParallelTraj P ℱ witnessY2 witnessF2 witnessG2
        (fun k : ℕ ↦ 4 / ((k : ℝ) + 1)) 1 sf x v ω z d ∧
      (∀ k : ℕ, 1 ≤ k → ∀ s,
        stepOverlapCoeff witnessG2 (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ 1 / 2) ∧
      (1 : ℝ) < 3 * 1 ^ 2 * (1 / 2) ∧
      (let qN := (1 : ℝ) * (2 - 1 * (1 / 2)) / (3 * 1 ^ 2)
       let bNp := (1 - qN)⁻¹ - 1
       ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t →
         (∫ s, |witnessF2 (weightedAvgX t x s) - optVal witnessY2 witnessF2 witnessG2| ∂P) ≤
           C₁ / (t : ℝ) + C₂ / (Real.sqrt bNp * (t : ℝ)) ∧
         (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet witnessY2 witnessG2) ∂P) ≤
           C₂ / (Real.sqrt bNp * (t : ℝ))) := by
  let Ω := ℕ → Bool
  let μ₀ : Measure Bool := unifTwoMeasure true false
  have hμ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_unifTwoMeasure true false
  let P : Measure[MeasurableSpace.pi] Ω := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hP : IsProbabilityMeasure P := inferInstance
  let ℱ : Filtration ℕ MeasurableSpace.pi := coordFiltration Bool 1
  let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 1)
  let sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let ω : ℕ → Fin 2 → Ω → Fin 2 :=
    fun k i s ↦ if k = 0 then i else if s (k - 1) then i else 1 - i
  let x := parTrajX α
  let v := parTrajV α
  let d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun k i s ↦ EuclideanSpace.basisFun (Fin 2) ℝ (ω k i s)
  let z : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun k i s ↦ v k s - (1 * posPart (witnessG2 (ω k i s) (v k s)) / ‖d k i s‖ ^ 2) • d k i s
  have hReg : HasCondRegularity P ℱ witnessY2 witnessG2 2 ω 3 := by
    rw [hasCondRegularity_def]
    refine ⟨by norm_num, fun y hy k hk i ↦ ?_⟩
    have hk_ne : k ≠ 0 := by omega
    let φ : Bool → ℝ := fun b ↦ posPart (witnessG2 (if b then i else 1 - i) y) ^ 2
    have hInd := indep_coordFiltration_eval μ₀ 1 (k - 1) (k - 1) (by omega)
    have hce := condExp_eval_infinitePi μ₀ ℱ (k - 1) (k - 1) hInd φ
    have hint_φ : ∫ b : Bool, φ b ∂μ₀ =
        (1 / 2 : ℝ) * (posPart (witnessG2 0 y) ^ 2 + posPart (witnessG2 1 y) ^ 2) := by
      rw [integral_unifTwoMeasure]
      fin_cases i <;> simp [φ] <;> ring
    have hfun_eq : (fun t : Ω ↦ posPart (witnessG2 (ω k i t) y) ^ 2) = fun t : Ω ↦ φ (t (k - 1)) :=
      funext fun t ↦ by simp [ω, hk_ne, φ]
    filter_upwards [hce] with s hs
    rw [hfun_eq, hs, hint_φ]
    have hdist := witness2_infDist_sq_le hy
    have hnn : 0 ≤ posPart (witnessG2 0 y) ^ 2 + posPart (witnessG2 1 y) ^ 2 := by positivity
    linarith
  have hTraj : IsParallelTraj P ℱ witnessY2 witnessF2 witnessG2 α 1 sf x v ω z d := by
    rw [isParallelTraj_iff]
    refine ⟨fun s ↦ ?_, fun u _ ↦ ?_, fun k hk s ↦ ?_, fun k hk s ↦ ?_,
      fun k ↦ (stronglyMeasurable_parTrajX α k).aestronglyMeasurable, fun k hk ↦ ?_,
      fun k hk i y _ ↦ ?_⟩
    · rw [witnessY2_def, Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [x, parTrajX]
    · have hfun : witnessF2 = fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
        funext witnessF2_def
      rw [hfun, mem_hilbertSubdiff_half_norm_sq_iff]
      rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [isParallelFeasStep_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ rfl, ?_⟩
      · split_ifs with hpos
        · refine hilbertSubdiff_posPart_of_mem_hilbertSubdiff hpos ?_
          rw [witnessG2_eq_linearConstraint, hilbertSubdiff_linearConstraint_eq_singleton,
            Set.mem_singleton_iff]
        · exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero (ω (m + 1) i s)
      · change parTrajX α (m + 1) s =
          Optimization.metricProj witnessY2 ((1 / (2 : ℝ)) • ∑ i : Fin 2, z (m + 1) i s)
        have hsum : (1 / (2 : ℝ)) • ∑ i : Fin 2, z (m + 1) i s =
            (1 / (2 : ℝ)) • (parStepVec (if s m then 0 else 1) (v (m + 1) s) +
              parStepVec (if s m then 1 else 0) (v (m + 1) s)) := by
          rw [Fin.sum_univ_two]
          simp [z, parStepVec, d, ω]
        rw [hsum]
        rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change AEStronglyMeasurable[ℱ m] (parTrajV α (m + 1)) P
      exact ((Optimization.continuous_metricProj witnessY2).comp
        (continuous_id.sub (continuous_id.const_smul (α m)))).comp_stronglyMeasurable
        (stronglyMeasurable_parTrajX α m) |>.aestronglyMeasurable
    · have hk_ne : k ≠ 0 := by omega
      let ψ : Bool → ℝ := fun b ↦ witnessG2 (if b then i else 1 - i) y
      have heq : (fun s : Ω ↦ witnessG2 (ω k i s) y) = fun s ↦ ψ (s (k - 1)) :=
        funext fun s ↦ by simp [ω, hk_ne, ψ]
      rw [heq]
      exact ((measurable_of_countable ψ).comp (measurable_pi_apply (k - 1))).aestronglyMeasurable
  have hOverlap : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff witnessG2 (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ 1 / 2 := by
    intro k hk s
    rw [stepOverlapCoeff_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hk_ne : k ≠ 0 := by omega
    have hnorm0 : ‖d k 0 s‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 (ω k 0 s)
    have hnorm1 : ‖d k 1 s‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 (ω k 1 s)
    have hne : ω k 0 s ≠ ω k 1 s := by
      dsimp [ω]
      cases s (k - 1) <;> simp [hk_ne]
    have horth : ⟪d k 0 s, d k 1 s⟫_ℝ = 0 :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 hne
    set c₀ : ℝ := posPart (witnessG2 (ω k 0 s) (v k s))
    set c₁ : ℝ := posPart (witnessG2 (ω k 1 s) (v k s))
    have hnum :
        ‖(1 / (2 : ℝ)) • ((c₀ / ‖d k 0 s‖ ^ 2) • d k 0 s +
            (c₁ / ‖d k 1 s‖ ^ 2) • d k 1 s)‖ ^ 2 =
          (1 / 4 : ℝ) * (c₀ ^ 2 + c₁ ^ 2) := by
      rw [hnorm0, hnorm1, one_pow, div_one, div_one, norm_smul, Real.norm_of_nonneg (by norm_num),
        mul_pow, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hnorm0, hnorm1, one_pow, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero, mul_zero,
        add_zero]
      ring
    have hden :
        (1 / (2 : ℝ)) * (c₀ ^ 2 / ‖d k 0 s‖ ^ 2 + c₁ ^ 2 / ‖d k 1 s‖ ^ 2) =
          (1 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2) := by
      rw [hnorm0, hnorm1, one_pow, div_one, div_one]
    change ‖(1 / (2 : ℝ)) • ((c₀ / ‖d k 0 s‖ ^ 2) • d k 0 s +
        (c₁ / ‖d k 1 s‖ ^ 2) • d k 1 s)‖ ^ 2 /
        ((1 / (2 : ℝ)) * (c₀ ^ 2 / ‖d k 0 s‖ ^ 2 + c₁ ^ 2 / ‖d k 1 s‖ ^ 2)) ≤ 1 / 2
    rw [hnum, hden]
    by_cases hS : c₀ ^ 2 + c₁ ^ 2 = 0
    · simp [hS]
    · rw [show ((1 / 4 : ℝ) * (c₀ ^ 2 + c₁ ^ 2)) / ((1 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2)) =
        1 / 2 by field_simp [hS]; ring]
  have hRates := theorem_mainparalg (P := P) witness2_isProblemAssumption hReg (by norm_num)
    hTraj (fun k ↦ by simp [α]) ⟨by norm_num, by norm_num⟩ hOverlap (by norm_num)
    ⟨by norm_num, by norm_num⟩
  exact ⟨Ω, MeasurableSpace.pi, P, ℱ, sf, x, v, ω, z, d, hP, witness2_isProblemAssumption,
    fun _ ↦ rfl, hReg, hTraj, hOverlap, by norm_num, hRates⟩

private noncomputable def seqSubVec (a : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Optimization.metricProj witnessY2 (parStepVec a u)

private lemma continuous_seqSubVec (a : Fin 2) : Continuous (seqSubVec a) :=
  (Optimization.continuous_metricProj witnessY2).comp (continuous_parStepVec a)

private noncomputable def seqSubsteps (vk : EuclideanSpace ℝ (Fin 2)) (a₀ a₁ : Fin 2) :
    Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => vk
  | ⟨1, _⟩ => seqSubVec a₀ vk
  | ⟨2, _⟩ => seqSubVec a₁ (seqSubVec a₀ vk)

private noncomputable def seqTrajX (α : ℕ → ℝ) :
    ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => !₂[(1 / 2 : ℝ), 0]
  | k + 1, s =>
    let xk := seqTrajX α k s
    let vk := Optimization.metricProj witnessY2 (xk - α k • xk)
    seqSubVec (s (2 * k + 1)) (seqSubVec (s (2 * k)) vk)

private noncomputable def seqTrajV (α : ℕ → ℝ) :
    ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => !₂[(1 / 2 : ℝ), 0]
  | k + 1, s => Optimization.metricProj witnessY2 (seqTrajX α k s - α k • seqTrajX α k s)

private noncomputable def seqTrajZ (α : ℕ → ℝ) :
    ℕ → Fin 3 → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, j, s => seqSubsteps (seqTrajV α 0 s) 0 1 j
  | k + 1, j, s => seqSubsteps (seqTrajV α (k + 1) s) (s (2 * k)) (s (2 * k + 1)) j

private lemma stronglyMeasurable_seqTrajX (α : ℕ → ℝ) :
    ∀ k : ℕ, StronglyMeasurable[coordFiltration (Fin 2) 2 k] (seqTrajX α k)
  | 0 => stronglyMeasurable_const
  | k + 1 => by
    have ih := (stronglyMeasurable_seqTrajX α k).mono
      ((coordFiltration (Fin 2) 2).mono (Nat.le_succ k))
    have hv : StronglyMeasurable[coordFiltration (Fin 2) 2 (k + 1)] (seqTrajV α (k + 1)) := by
      have hv_eq : seqTrajV α (k + 1) = fun s ↦
          Optimization.metricProj witnessY2 (seqTrajX α k s - α k • seqTrajX α k s) := rfl
      rw [hv_eq]
      exact ((Optimization.continuous_metricProj witnessY2).comp
        (continuous_id.sub (continuous_id.const_smul (α k)))).comp_stronglyMeasurable ih
    have hz1 : StronglyMeasurable[coordFiltration (Fin 2) 2 (k + 1)]
        (fun s ↦ seqSubVec (s (2 * k)) (seqTrajV α (k + 1) s)) :=
      stronglyMeasurable_fin2_branch
        (measurable_eval_coordFiltration 2 (k + 1) (2 * k) (by omega)) hv seqSubVec
        continuous_seqSubVec
    have hx_eq : seqTrajX α (k + 1) =
        fun s ↦ seqSubVec (s (2 * k + 1)) (seqSubVec (s (2 * k)) (seqTrajV α (k + 1) s)) := rfl
    rw [hx_eq]
    exact stronglyMeasurable_fin2_branch
      (measurable_eval_coordFiltration 2 (k + 1) (2 * k + 1) (by omega)) hz1 seqSubVec
      continuous_seqSubVec

/-- Non-degenerate sequential random minibatch witness on `EuclideanSpace ℝ (Fin 2)` with i.i.d.
uniform draws, deriving `HasSeqCondRegularity` via `hasSeqCondRegularity_of_indep` and deducing
the convergence rates of `theorem_seq`. -/
theorem exists_nontrivial_sequential_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀)
      (𝒢 : ℕ → Fin 2 → MeasurableSpace Ω)
      (sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x v : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (ω : ℕ → Fin 2 → Ω → Fin 2)
      (z : ℕ → Fin 3 → Ω → EuclideanSpace ℝ (Fin 2))
      (d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      IsProblemAssumption witnessY2 witnessF2 witnessG2 1 1 1 ∧
      (∀ s, x 0 s = !₂[(1 / 2 : ℝ), 0]) ∧
      HasCondRegularity P ℱ witnessY2 witnessG2 2 ω 2 ∧
      HasSeqCondRegularity P ℱ 𝒢 witnessY2 witnessG2 ω 2 ∧
      IsSequentialTraj P ℱ 𝒢 witnessY2 witnessF2 witnessG2
        (fun k : ℕ ↦ 4 / ((k : ℝ) + 1)) 1 sf x v ω z d ∧
      (1 : ℝ) < 2 * 1 ^ 2 ∧
      (let q := (1 : ℝ) * (2 - 1) / (2 * 1 ^ 2)
       let bNs := ((1 - q) ^ 2)⁻¹ - 1
       ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t →
         (∫ s, |witnessF2 (weightedAvgX t x s) - optVal witnessY2 witnessF2 witnessG2| ∂P) ≤
           C₁ / (t : ℝ) + C₂ / (Real.sqrt bNs * (t : ℝ)) ∧
         (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet witnessY2 witnessG2) ∂P) ≤
           C₂ / (Real.sqrt bNs * (t : ℝ))) := by
  let Ω := ℕ → Fin 2
  let μ₀ : Measure (Fin 2) := unifTwoMeasure 0 1
  have hμ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_unifTwoMeasure 0 1
  let P : Measure[MeasurableSpace.pi] Ω := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hP : IsProbabilityMeasure P := inferInstance
  let ℱ : Filtration ℕ MeasurableSpace.pi := coordFiltration (Fin 2) 2
  let 𝒢 : ℕ → Fin 2 → MeasurableSpace Ω := fun k i ↦
    ⨆ j ∈ {j : ℕ | j < 2 * (k - 1) + i.val},
      MeasurableSpace.comap (fun s : Ω ↦ s j) inferInstance
  let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 1)
  let sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let ω : ℕ → Fin 2 → Ω → Fin 2 := fun k i s ↦ if k = 0 then i else s (2 * (k - 1) + i.val)
  let x := seqTrajX α
  let v := seqTrajV α
  let z := seqTrajZ α
  let d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun k i s ↦ EuclideanSpace.basisFun (Fin 2) ℝ (ω k i s)
  have h𝒢_sand : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 2, ℱ (k - 1) ≤ 𝒢 k i ∧ 𝒢 k i ≤ MeasurableSpace.pi := by
    intro k _ i
    dsimp only [ℱ, coordFiltration, 𝒢]
    refine ⟨iSup₂_le fun j hj ↦ le_iSup_of_le j (le_iSup_of_le
        (Nat.lt_of_lt_of_le (show j < 2 * (k - 1) from hj) (Nat.le_add_right _ _)) le_rfl),
      iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le⟩
  have hInd_G : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 2,
      @Measurable Ω (Fin 2) MeasurableSpace.pi inferInstance (ω k i) ∧
        Indep (𝒢 k i) (MeasurableSpace.comap (ω k i) inferInstance) P := by
    intro k hk i
    have hk_ne : k ≠ 0 := by omega
    have hω_eq : ω k i = fun s : Ω ↦ s (2 * (k - 1) + i.val) := funext fun s ↦ by simp [ω, hk_ne]
    rw [hω_eq]
    exact ⟨measurable_pi_apply _, indep_iSup_lt_eval μ₀ (2 * (k - 1) + i.val)
      (2 * (k - 1) + i.val) le_rfl⟩
  have hReg : HasCondRegularity P ℱ witnessY2 witnessG2 2 ω 2 := by
    rw [hasCondRegularity_def]
    refine ⟨by norm_num, fun y hy k hk i ↦ ?_⟩
    have hk_ne : k ≠ 0 := by omega
    let φ : Fin 2 → ℝ := fun a ↦ posPart (witnessG2 a y) ^ 2
    have hInd := (hInd_G k hk i).2
    have hInd_F : Indep (ℱ (k - 1)) (MeasurableSpace.comap (ω k i) inferInstance) P :=
      indep_of_indep_of_le_left hInd (h𝒢_sand k hk i).1
    have hω_eq : ω k i = fun s : Ω ↦ s (2 * (k - 1) + i.val) := funext fun s ↦ by simp [ω, hk_ne]
    rw [hω_eq] at hInd_F
    have hce := condExp_eval_infinitePi μ₀ ℱ (k - 1) (2 * (k - 1) + i.val)
      hInd_F φ
    have hint_φ : ∫ a : Fin 2, φ a ∂μ₀ =
        (1 / 2 : ℝ) * (posPart (witnessG2 0 y) ^ 2 + posPart (witnessG2 1 y) ^ 2) := by
      rw [integral_unifTwoMeasure]
      dsimp [φ]
      ring
    have hfun_eq : (fun t : Ω ↦ posPart (witnessG2 (ω k i t) y) ^ 2) =
        fun t : Ω ↦ φ (t (2 * (k - 1) + i.val)) := funext fun t ↦ by simp [ω, hk_ne, φ]
    filter_upwards [hce] with s hs
    rw [hfun_eq, hs, hint_φ]
    linarith [witness2_infDist_sq_le hy]
  have hSeqReg : HasSeqCondRegularity P ℱ 𝒢 witnessY2 witnessG2 ω 2 :=
    hasSeqCondRegularity_of_indep hReg h𝒢_sand hInd_G
      fun y _ k _ i ↦ (measurable_of_countable _).aestronglyMeasurable
  have hv_sm : ∀ k : ℕ, 1 ≤ k → StronglyMeasurable[ℱ (k - 1)] (v k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change StronglyMeasurable[ℱ m] (v (m + 1))
    have hv_eq : v (m + 1) = fun s ↦
        Optimization.metricProj witnessY2 (seqTrajX α m s - α m • seqTrajX α m s) := rfl
    rw [hv_eq]
    exact ((Optimization.continuous_metricProj witnessY2).comp
      (continuous_id.sub (continuous_id.const_smul (α m)))).comp_stronglyMeasurable
      (stronglyMeasurable_seqTrajX α m)
  have hz_sm : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 2,
      StronglyMeasurable[𝒢 k i] (z k i.castSucc) := by
    intro k hk i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    fin_cases i
    · refine (hv_sm (m + 1) hk).mono (h𝒢_sand (m + 1) hk 0).1
    · have hv_g1 : StronglyMeasurable[𝒢 (m + 1) 1] (v (m + 1)) :=
        (hv_sm (m + 1) hk).mono (h𝒢_sand (m + 1) hk 1).1
      have hω0_g1 : Measurable[𝒢 (m + 1) 1] (ω (m + 1) 0) := by
        have hω0_eq : ω (m + 1) 0 = fun s : Ω ↦ s (2 * m) := funext fun s ↦ rfl
        rw [hω0_eq]
        refine measurable_iff_comap_le.mpr (le_iSup_of_le (2 * m) (le_iSup_of_le ?_ le_rfl))
        change 2 * m < 2 * (m + 1 - 1) + (1 : Fin 2).val
        omega
      have hstep : z (m + 1) (1 : Fin 2).castSucc =
          fun s ↦ seqSubVec (ω (m + 1) 0 s) (v (m + 1) s) :=
        funext fun s ↦ rfl
      change StronglyMeasurable[𝒢 (m + 1) 1] (z (m + 1) (1 : Fin 2).castSucc)
      rw [hstep]
      exact stronglyMeasurable_fin2_branch hω0_g1 hv_g1 seqSubVec continuous_seqSubVec
  have hTraj : IsSequentialTraj P ℱ 𝒢 witnessY2 witnessF2 witnessG2 α 1 sf x v ω z d := by
    rw [isSequentialTraj_iff]
    refine ⟨fun s ↦ ?_, fun u _ ↦ ?_, fun k hk s ↦ ?_, fun k hk s ↦ ?_,
      fun k ↦ (stronglyMeasurable_seqTrajX α k).aestronglyMeasurable,
      fun k hk ↦ (hv_sm k hk).aestronglyMeasurable,
      fun k hk i ↦ (hz_sm k hk i).aestronglyMeasurable, fun k hk j ↦ ?_, fun k hk i y _ ↦ ?_⟩
    · rw [witnessY2_def, Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [x, seqTrajX]
    · have hfun : witnessF2 = fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
        funext witnessF2_def
      rw [hfun, mem_hilbertSubdiff_half_norm_sq_iff]
      rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [isSequentialFeasStep_iff]
      refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_, rfl⟩
      · split_ifs with hpos
        · refine hilbertSubdiff_posPart_of_mem_hilbertSubdiff hpos ?_
          rw [witnessG2_eq_linearConstraint, hilbertSubdiff_linearConstraint_eq_singleton,
            Set.mem_singleton_iff]
        · exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero (ω (m + 1) i s)
      · fin_cases i <;> simp [z, seqTrajZ, seqSubsteps, seqSubVec, parStepVec, d, ω]
    · fin_cases j
      · exact ((hz_sm k hk 0).mono (h𝒢_sand k hk 0).2).aestronglyMeasurable
      · exact ((hz_sm k hk 1).mono (h𝒢_sand k hk 1).2).aestronglyMeasurable
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hlast : z (m + 1) ⟨2, by omega⟩ = x (m + 1) := funext fun s ↦ rfl
        rw [hlast]
        exact ((stronglyMeasurable_seqTrajX α (m + 1)).mono (ℱ.le (m + 1))).aestronglyMeasurable
    · exact ((measurable_of_countable (fun a : Fin 2 ↦ witnessG2 a y)).comp
        (hInd_G k hk i).1).aestronglyMeasurable
  have hRates := theorem_seq (P := P) witness2_isProblemAssumption hSeqReg (by norm_num) hTraj
    (fun k ↦ by simp [α]) (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨Ω, MeasurableSpace.pi, P, ℱ, 𝒢, sf, x, v, ω, z, d, hP, witness2_isProblemAssumption,
    fun _ ↦ rfl, hReg, hSeqReg, hTraj, by norm_num, hRates⟩

end TrajectoryWitnesses

/-! ### 4. Compiling errata counterexamples -/

section ErrataCounterexamples

/-- Counterexample showing `c * Mg ^ 2 < 1` is possible when `Y \ feasibleSet Y g = ∅`: with
`Y = {0}`, `g ≡ 0`, `f x = ‖x‖ ^ 2`, `c = 1`, and `Mg = 1 / 2`, all standing assumptions of
`IsProblemAssumption` and `HasCondRegularity` hold while `c * Mg ^ 2 = 1 / 4 < 1`. -/
theorem lemma_c_without_nonempty_diff_counterexample :
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
    let ω : ℕ → Fin 1 → Unit → Unit := fun _ _ _ ↦ ()
    IsProbabilityMeasure P ∧
    IsProblemAssumption Y f g 1 1 (1 / 2) ∧
    HasCondRegularity P ℱ Y g 1 ω 1 ∧
    (1 : ℝ) * (1 / 2) ^ 2 < 1 := by
  intro Y f g P ℱ ω
  have hfeas0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleSet Y g := by
    rw [mem_feasibleSet_iff]
    exact ⟨Set.mem_singleton 0, fun _ ↦ le_rfl⟩
  have hfeas_eq : feasibleSet Y g = {0} :=
    Set.Subset.antisymm (feasibleSet_subset_Y Y g) (Set.singleton_subset_iff.mpr hfeas0)
  obtain ⟨_, hopt0⟩ := optSet_singleton_zero (f := f) hfeas_eq (by norm_num [f])
  refine ⟨inferInstance, ?_, ?_, by norm_num⟩
  · rw [isProblemAssumption_def]
    refine ⟨isClosed_singleton, convex_singleton 0, ⟨0, hfeas0⟩, one_pos, one_pos,
      by norm_num, convexOn_norm_sq, stronglyConvexOn_norm_sq, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [Optimization.hasBoundedSubgradOn_iff]
      intro x hx s hs
      obtain rfl := Set.mem_singleton_iff.mp hx
      rw [mem_hilbertSubdiff_norm_sq_iff.mp hs, smul_zero, norm_zero]
      exact zero_le_one
    · exact convexOn_const 0 convex_univ
    · rw [Optimization.hasBoundedSubgradOn_iff]
      intro x _ s hs
      have hs0 := Optimization.mem_hilbertSubdiff_iff.mp hs (x + s)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hs0
      have hzero : ‖s‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      rw [sq_eq_zero_iff.mp hzero]
      norm_num
  · rw [hasCondRegularity_def]
    refine ⟨one_pos, fun y hy k hk i ↦ ?_⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 1)) (feasibleSet Y g) = 0 := by
      rw [hfeas_eq, Metric.infDist_singleton, dist_self]
    have hce0 : P[fun t : Unit ↦ posPart (g (ω k i t) 0) ^ 2 | ℱ (k - 1)] =ᵐ[P] 0 := by
      have hzero : (fun t : Unit ↦ posPart (g (ω k i t) 0) ^ 2) = 0 := by
        ext t
        simp [g, posPart_of_nonpos]
      rw [hzero]
      exact condExp_zero.eventuallyEq
    filter_upwards [hce0] with s hs
    simp only [hinf, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hs, Pi.zero_apply,
      mul_zero, le_refl]

private noncomputable def errataTrajX (e₁ : EuclideanSpace ℝ (Fin 1)) (α : ℕ → ℝ) (β : ℝ) :
    ℕ → Unit → EuclideanSpace ℝ (Fin 1)
  | 0, _ => e₁
  | k + 1, s =>
    let Y := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    let xk := errataTrajX e₁ α β k s
    let vk := Optimization.metricProj Y (xk - α k • xk)
    let dk := -e₁
    Optimization.metricProj Y
      (vk - (β * posPart (linearConstraint (-e₁) 1 vk) / ‖dk‖ ^ 2) • dk)

private noncomputable def errataTrajV (e₁ : EuclideanSpace ℝ (Fin 1)) (α : ℕ → ℝ) (β : ℝ) :
    ℕ → Unit → EuclideanSpace ℝ (Fin 1)
  | 0, _ => e₁
  | k + 1, s =>
    let Y := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    let xk := errataTrajX e₁ α β k s
    Optimization.metricProj Y (xk - α k • xk)

/-- Counterexample showing that at `k = 1` with `α k = 4 / (μ * (k + 1))` (so `1 - α 1 * μ / 2 =
0`), all standing assumptions of `arXiv:1903.02117v2` (including `μ`-strong convexity of `f` on
`Y`) hold on `EuclideanSpace ℝ (Fin 1)` with `c * Mg ^ 2 * L > 1`, yet the `k = 1` recursion
inequality with factor `1 + 6 / b` fails strictly for both the parallel and sequential
algorithms. -/
theorem stepsize_k1_gamma_counterexample :
    ∃ (sf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x v : ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (zPar : ℕ → Fin 1 → Unit → EuclideanSpace ℝ (Fin 1))
      (zSeq : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1))
      (d : ℕ → Fin 1 → Unit → EuclideanSpace ℝ (Fin 1)),
      let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let Y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
      let g : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ linearConstraint (-e₁) 1 x
      let μ : ℝ := 1
      let Mf : ℝ := 1
      let Mg : ℝ := 1
      let c : ℝ := 1 + (1 / 100 : ℝ) ^ 4
      let β : ℝ := 99 / 100
      let L : ℝ := 1
      let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 1)
      let P : Measure Unit := Measure.dirac ()
      let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
        ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
      let 𝒢 : ℕ → Fin 1 → MeasurableSpace Unit := fun _ _ ↦ ⊤
      let ω : ℕ → Fin 1 → Unit → Unit := fun _ _ _ ↦ ()
      IsProbabilityMeasure P ∧
      IsProblemAssumption Y f g μ Mf Mg ∧
      e₁ ∈ optSet Y f g ∧
      HasCondRegularity P ℱ Y g 1 ω c ∧
      HasSeqCondRegularity P ℱ 𝒢 Y g ω c ∧
      IsParallelTraj P ℱ Y f g α β sf x v ω zPar d ∧
      IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω zSeq d ∧
      (∀ k : ℕ, 1 ≤ k → ∀ s,
        stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L) ∧
      1 < c * Mg ^ 2 * L ∧
      1 - α 1 * μ / 2 = 0 ∧
      (∀ s : Unit,
        let q := β * (2 - β) / (c * Mg ^ 2)
        let b := (1 - q)⁻¹ - 1
        (4 / μ ^ 2) * (1 + 6 / b) * Mf ^ 2 <
          ‖v 2 s - e₁‖ ^ 2 +
            (2 / μ) * (f (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) +
            (b / 6) * Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [e₁]
  have hnege₁_norm : ‖-e₁‖ = 1 := by rw [norm_neg, he₁_norm]
  have hnege₁_ne : -e₁ ≠ 0 := fun h0 ↦ by
    have := congr_arg norm h0; rw [hnege₁_norm, norm_zero] at this; norm_num at this
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ linearConstraint (-e₁) 1 x
  let c : ℝ := 1 + (1 / 100 : ℝ) ^ 4
  let β : ℝ := 99 / 100
  let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 1)
  let P : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
  let 𝒢 : ℕ → Fin 1 → MeasurableSpace Unit := fun _ _ ↦ ⊤
  let ω : ℕ → Fin 1 → Unit → Unit := fun _ _ _ ↦ ()
  let sf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let x := errataTrajX e₁ α β
  let v := errataTrajV e₁ α β
  let d : ℕ → Fin 1 → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ -e₁
  let zPar : ℕ → Fin 1 → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun k _ s ↦ v k s - (β * posPart (g () (v k s)) / ‖d k 0 s‖ ^ 2) • d k 0 s
  let zSeq : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) := fun k j s ↦
    match j with
    | ⟨0, _⟩ => v k s
    | ⟨1, _⟩ => x k s
  have hg_apply : ∀ u : EuclideanSpace ℝ (Fin 1), g () u = 1 - u 0 := fun u ↦ by
    rw [show g () u = ⟪-e₁, u⟫_ℝ + 1 from rfl, inner_neg_left, PiLp.inner_apply, Fin.sum_univ_one]
    simp [e₁]; ring
  have hnorm_sq1 : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ^ 2 = u 0 ^ 2 := fun u ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hfe₁ : e₁ ∈ feasibleSet Y g := by
    rw [mem_feasibleSet_iff]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, he₁_norm],
      fun _ ↦ by rw [hg_apply]; simp [e₁]⟩
  have hfeas_eq : feasibleSet Y g = {e₁} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hfe₁)
    have hyY : ‖y‖ ≤ 1 := by simpa [Y, Metric.mem_closedBall, dist_zero_right] using hy.1
    have hy_sq : y 0 ^ 2 ≤ 1 := by
      rw [← hnorm_sq1]; exact (pow_le_pow_left₀ (norm_nonneg y) hyY 2).trans_eq (one_pow 2)
    have hgle : 1 - y 0 ≤ 0 := by simpa [hg_apply] using mem_feasibleSet_g_le hy ()
    have hy0 : y 0 = 1 := by nlinarith
    exact Set.mem_singleton_iff.mpr (by ext i; fin_cases i; simpa [e₁] using hy0)
  have hoptVal : optVal Y f g = 1 / 2 := by
    rw [optVal_def, hfeas_eq, Set.image_singleton, csInf_singleton]
    simp [f, he₁_norm]
  have hopte₁ : e₁ ∈ optSet Y f g := by
    rw [mem_optSet_iff, hoptVal]; exact ⟨hfe₁, by simp [f, he₁_norm]⟩
  have hAssump : IsProblemAssumption Y f g 1 1 1 := by
    rw [isProblemAssumption_def]
    refine ⟨Metric.isClosed_closedBall, convex_closedBall 0 1, ⟨e₁, hfe₁⟩, one_pos, one_pos,
      one_pos, convexOn_half_norm_sq, stronglyConvexOn_half_norm_sq, ?_,
      fun _ ↦ convexOn_linearConstraint (-e₁) 1,
      fun _ ↦ hasBoundedSubgradOn_linearConstraint Y (-e₁) 1 1 hnege₁_norm.le⟩
    rw [Optimization.hasBoundedSubgradOn_iff]
    intro u hu s hs
    rw [mem_hilbertSubdiff_half_norm_sq_iff.mp hs]
    simpa [Y, Metric.mem_closedBall, dist_zero_right] using hu
  have hinf_eq : ∀ y ∈ Y, Metric.infDist y (feasibleSet Y g) ^ 2 = posPart (g () y) ^ 2 := by
    intro y hy
    have hyY : ‖y‖ ≤ 1 := by simpa [Y, Metric.mem_closedBall, dist_zero_right] using hy
    have hy_sq : y 0 ^ 2 ≤ 1 := by
      rw [← hnorm_sq1]; exact (pow_le_pow_left₀ (norm_nonneg y) hyY 2).trans_eq (one_pow 2)
    have hy_le1 : y 0 ≤ 1 := by nlinarith
    rw [hfeas_eq, Metric.infDist_singleton, dist_eq_norm, hnorm_sq1, PiLp.sub_apply, hg_apply,
      posPart_of_nonneg (by linarith)]
    simp [e₁]; ring
  have hReg : HasCondRegularity P ℱ Y g 1 ω c := by
    rw [hasCondRegularity_def]
    refine ⟨by norm_num [c], fun y hy k _ _ ↦ ?_⟩
    have hce : P[fun _ : Unit ↦ posPart (g () y) ^ 2 | ℱ (k - 1)] =
        fun _ ↦ posPart (g () y) ^ 2 :=
      condExp_const (μ := P) (m := ℱ (k - 1)) le_top (posPart (g () y) ^ 2)
    filter_upwards [ae_of_all P fun s ↦ congrFun hce s] with s hs
    rw [hs, hinf_eq y hy]
    have hc1 : 1 ≤ c := by norm_num [c]
    nlinarith [sq_nonneg (posPart (g () y))]
  have hSeqReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c := by
    rw [hasSeqCondRegularity_def]
    refine ⟨by norm_num [c], fun _ _ _ ↦ ⟨le_top, le_top⟩, fun y hy k _ _ ↦ ?_⟩
    have hce : P[fun _ : Unit ↦ posPart (g () y) ^ 2 | ℱ 0] =
        fun _ ↦ posPart (g () y) ^ 2 :=
      condExp_const (μ := P) (m := ℱ 0) le_top (posPart (g () y) ^ 2)
    filter_upwards [ae_of_all P fun s ↦ congrFun hce s] with s hs
    rw [hs, hinf_eq y hy]
    have hc1 : 1 ≤ c := by norm_num [c]
    nlinarith [sq_nonneg (posPart (g () y))]
  have hPar : IsParallelTraj P ℱ Y f g α β sf x v ω zPar d := by
    rw [isParallelTraj_iff]
    refine ⟨fun s ↦ ?_, fun u _ ↦ mem_hilbertSubdiff_half_norm_sq_iff.mpr rfl,
      fun k hk s ↦ ?_, fun k hk s ↦ ?_,
      fun k ↦ aesm_unit (ℱ k) P () (x k),
      fun k _ ↦ aesm_unit (ℱ (k - 1)) P () (v k),
      fun k _ i y _ ↦ aesm_unit inferInstance P () (fun s ↦ g (ω k i s) y)⟩
    · dsimp only [x, errataTrajX]
      rw [Metric.mem_closedBall, dist_zero_right, he₁_norm]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [isParallelFeasStep_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · fin_cases i
        split_ifs with hpos
        · refine hilbertSubdiff_posPart_of_mem_hilbertSubdiff hpos ?_
          rw [show g () = linearConstraint (-e₁) 1 from rfl,
            hilbertSubdiff_linearConstraint_eq_singleton, Set.mem_singleton_iff]
        · exact hnege₁_ne
      · fin_cases i; rfl
      · simp only [Fin.sum_univ_one, Nat.cast_one, div_one, one_smul]; rfl
  have hSeq : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω zSeq d := by
    rw [isSequentialTraj_iff]
    refine ⟨fun s ↦ ?_, fun u _ ↦ mem_hilbertSubdiff_half_norm_sq_iff.mpr rfl,
      fun k hk s ↦ ?_, fun k hk s ↦ ?_,
      fun k ↦ aesm_unit (ℱ k) P () (x k),
      fun k _ ↦ aesm_unit (ℱ (k - 1)) P () (v k),
      fun k _ i ↦ aesm_unit (𝒢 k i) P () (zSeq k i.castSucc),
      fun k _ j ↦ aesm_unit inferInstance P () (zSeq k j),
      fun k _ i y _ ↦ aesm_unit inferInstance P () (fun s ↦ g (ω k i s) y)⟩
    · dsimp only [x, errataTrajX]
      rw [Metric.mem_closedBall, dist_zero_right, he₁_norm]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [isSequentialFeasStep_iff]
      refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_, rfl⟩
      · fin_cases i
        split_ifs with hpos
        · refine hilbertSubdiff_posPart_of_mem_hilbertSubdiff hpos ?_
          rw [show g () = linearConstraint (-e₁) 1 from rfl,
            hilbertSubdiff_linearConstraint_eq_singleton, Set.mem_singleton_iff]
        · exact hnege₁_ne
      · fin_cases i; rfl
  have hv1 : v 1 () = -e₁ := by
    have harg : x 0 () - α 0 • x 0 () = (-3 : ℝ) • e₁ := by
      dsimp only [x, errataTrajX, α]
      rw [show e₁ - (4 / ((0 : ℕ) + 1 : ℝ)) • e₁ = (1 - 4 / ((0 : ℕ) + 1 : ℝ)) • e₁ by
        rw [sub_smul, one_smul]]
      congr 1; norm_num
    change Optimization.metricProj Y (x 0 () - α 0 • x 0 ()) = -e₁
    rw [harg]
    set p := Optimization.metricProj Y ((-3 : ℝ) • e₁)
    have hpY : p ∈ Y := Optimization.metricProj_mem ⟨0, by simp⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1) _
    have hnegY : -e₁ ∈ Y := by rw [Metric.mem_closedBall, dist_zero_right, hnege₁_norm]
    have hproj := norm_metricProj_sub_sq_le Metric.isClosed_closedBall (convex_closedBall 0 1)
      ((-3 : ℝ) • e₁) hnegY
    have hp0_ge : -1 ≤ p 0 := by
      have hp_norm : ‖p‖ ≤ 1 := by simpa [Y, Metric.mem_closedBall, dist_zero_right] using hpY
      have hp_sq : p 0 ^ 2 ≤ 1 := by
        rw [← hnorm_sq1]; exact (pow_le_pow_left₀ (norm_nonneg p) hp_norm 2).trans_eq (one_pow 2)
      nlinarith
    have hrhs1 : ‖(-3 : ℝ) • e₁ - (-e₁)‖ ^ 2 = 4 := by
      rw [hnorm_sq1]; simp [e₁]; norm_num
    have hrhs2 : ‖p - (-3 : ℝ) • e₁‖ ^ 2 = (p 0 + 3) ^ 2 := by
      rw [hnorm_sq1]; simp [e₁]
    have hsq0 : ‖p - (-e₁)‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hx1 : x 1 () = (98 / 100 : ℝ) • e₁ := by
    have hgv1 : g () (v 1 ()) = 2 := by rw [hg_apply, hv1]; simp [e₁]; norm_num
    have harg : v 1 () - (β * posPart (g () (v 1 ())) / ‖-e₁‖ ^ 2) • (-e₁) =
        (98 / 100 : ℝ) • e₁ := by
      rw [hgv1, hnege₁_norm, hv1, posPart_of_nonneg (by norm_num)]
      simp only [one_pow, div_one, smul_neg, sub_neg_eq_add, β]
      rw [show -e₁ + ((99 / 100 : ℝ) * 2) • e₁ = (-1 + (99 / 100 : ℝ) * 2) • e₁ by
        rw [add_smul, neg_smul, one_smul]]
      congr 1; norm_num
    have hmem : (98 / 100 : ℝ) • e₁ ∈ Y := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₁_norm]
      norm_num
    change Optimization.metricProj Y
      (v 1 () - (β * posPart (g () (v 1 ())) / ‖-e₁‖ ^ 2) • (-e₁)) = (98 / 100 : ℝ) • e₁
    rw [harg, Optimization.metricProj_eq_self hmem]
  have hv2 : v 2 () = (-98 / 100 : ℝ) • e₁ := by
    have harg : x 1 () - α 1 • x 1 () = (-98 / 100 : ℝ) • e₁ := by
      rw [hx1]; dsimp only [α]
      rw [smul_smul, ← sub_smul]; congr 1; norm_num
    have hmem : (-98 / 100 : ℝ) • e₁ ∈ Y := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₁_norm]
      norm_num
    change Optimization.metricProj Y (x 1 () - α 1 • x 1 ()) = (-98 / 100 : ℝ) • e₁
    rw [harg, Optimization.metricProj_eq_self hmem]
  refine ⟨sf, x, v, zPar, zSeq, d, inferInstance, hAssump, hopte₁, hReg, hSeqReg, hPar, hSeq,
    fun k _ s ↦ stepOverlapCoeff_le_one one_pos _ _ _ _, by norm_num [c], by norm_num [α],
    fun s ↦ ?_⟩
  obtain rfl : s = () := rfl
  have hv2_sq : ‖v 2 () - e₁‖ ^ 2 = (198 / 100 : ℝ) ^ 2 := by
    rw [hnorm_sq1, hv2]; simp [e₁]; norm_num
  have hx1_sq : Metric.infDist (x 1 ()) (feasibleSet Y g) ^ 2 = (2 / 100 : ℝ) ^ 2 := by
    rw [hfeas_eq, Metric.infDist_singleton, dist_eq_norm, hnorm_sq1, hx1]; simp [e₁]; norm_num
  have hproje₁ : f (Optimization.metricProj (feasibleSet Y g) (x 1 ())) - optVal Y f g = 0 := by
    rw [hfeas_eq]
    have hmem : Optimization.metricProj {e₁} (x 1 ()) ∈ ({e₁} : Set (EuclideanSpace ℝ (Fin 1))) :=
      Optimization.metricProj_mem (Set.singleton_nonempty e₁) isClosed_singleton
        (convex_singleton e₁) _
    rw [Set.mem_singleton_iff.mp hmem, hoptVal]; simp [f, he₁_norm]
  rw [hv2_sq, hx1_sq, hproje₁]
  norm_num [c, β]

/-- Counterexample showing `HasCondRegularity` alone does not imply the `N`-step sequential
contraction bound `(1 - q) ^ N * dist^2(v_k, X)` when substeps share identical random draws
(`ω k i = ω k j`), violating substep conditional regularity. -/
theorem sequential_without_substep_regularity_counterexample :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀)
      (ω : ℕ → Fin 2 → Ω → Fin 2) (xk : Ω → EuclideanSpace ℝ (Fin 1))
      (zk : Ω → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (dk : Ω → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let Y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
      let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun a x ↦ if a = 0 then x 0 else -(x 0)
      let v1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let q : ℝ := (1 : ℝ) * (2 - 1) / (2 * 1 ^ 2)
      IsProbabilityMeasure P ∧
      IsProblemAssumption Y f g 1 1 1 ∧
      HasCondRegularity P ℱ Y g 2 ω 2 ∧
      (∀ k i j, ω k i = ω k j) ∧
      (1 : ℝ) < 2 * 1 ^ 2 ∧
      (∀ s, IsSequentialFeasStep Y g 1 v1 (xk s) (fun i ↦ ω 1 i s) (zk s) (dk s)) ∧
      (1 - q) ^ 2 * ∫ _, Metric.infDist v1 (feasibleSet Y g) ^ 2 ∂P <
        ∫ s, Metric.infDist (xk s) (feasibleSet Y g) ^ 2 ∂P := by
  let Ω := ℕ → Fin 2
  let μ₀ : Measure (Fin 2) := unifTwoMeasure 0 1
  have hμ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_unifTwoMeasure 0 1
  let P : Measure[MeasurableSpace.pi] Ω := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hP : IsProbabilityMeasure P := inferInstance
  let ℱ : Filtration ℕ MeasurableSpace.pi := coordFiltration (Fin 2) 1
  let ω : ℕ → Fin 2 → Ω → Fin 2 := fun k _ s ↦ if k = 0 then 0 else s (k - 1)
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun a x ↦ if a = 0 then x 0 else -(x 0)
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [e₁]
  have hg_lin : ∀ a : Fin 2, g a = linearConstraint (if a = 0 then e₁ else -e₁) 0 := by
    intro a
    ext x
    fin_cases a <;> simp [g, linearConstraint_def, PiLp.inner_apply, e₁]
  have hfeas0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleSet Y g := by
    rw [mem_feasibleSet_iff]
    refine ⟨by simp [Y], fun a ↦ ?_⟩
    fin_cases a <;> simp [g]
  have hfeas_eq : feasibleSet Y g = {0} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hfeas0)
    have h0 : y 0 ≤ 0 := by simpa [g] using mem_feasibleSet_g_le hy 0
    have h1 : -(y 0) ≤ 0 := by simpa [g] using mem_feasibleSet_g_le hy 1
    have hy0 : y 0 = 0 := le_antisymm h0 (by linarith)
    exact Set.mem_singleton_iff.mpr (by ext i; fin_cases i; exact hy0)
  obtain ⟨_, hopt0⟩ := optSet_singleton_zero (f := f) hfeas_eq (by norm_num [f])
  have hAssump : IsProblemAssumption Y f g 1 1 1 := by
    rw [isProblemAssumption_def]
    refine ⟨Metric.isClosed_closedBall, convex_closedBall 0 1, ⟨0, hfeas0⟩, one_pos, one_pos,
      one_pos, convexOn_half_norm_sq, stronglyConvexOn_half_norm_sq, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · rw [Optimization.hasBoundedSubgradOn_iff]
      intro u hu s hs
      rw [mem_hilbertSubdiff_half_norm_sq_iff.mp hs]
      simpa [Y, Metric.mem_closedBall, dist_zero_right] using hu
    · rw [hg_lin a]
      exact convexOn_linearConstraint _ 0
    · rw [hg_lin a]
      refine hasBoundedSubgradOn_linearConstraint Y _ 0 1 ?_
      fin_cases a <;> simp [he₁_norm]
  have hReg : HasCondRegularity P ℱ Y g 2 ω 2 := by
    rw [hasCondRegularity_def]
    refine ⟨by norm_num, fun y _ k hk i ↦ ?_⟩
    have hk_ne : k ≠ 0 := by omega
    let φ : Fin 2 → ℝ := fun a ↦ posPart (g a y) ^ 2
    have hInd := indep_coordFiltration_eval μ₀ 1 (k - 1) (k - 1) (by omega)
    have hce := condExp_eval_infinitePi μ₀ ℱ (k - 1) (k - 1) hInd φ
    have hsum_sq : posPart (g 0 y) ^ 2 + posPart (g 1 y) ^ 2 = ‖y‖ ^ 2 := by
      have hsq : ‖y‖ ^ 2 = y 0 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have hg0 : g 0 y = y 0 := by simp [g]
      have hg1 : g 1 y = -(y 0) := by simp [g]
      rw [hsq, hg0, hg1, posPart_sq, posPart_sq]
      rcases lt_trichotomy (y 0) 0 with h | h | h
      · have hnot : ¬ (0 ≤ y 0) := not_le.mpr h
        have hneg : 0 ≤ -(y 0) := by linarith
        simp [hnot, hneg]
      · simp [h]
      · have hnot : ¬ (0 ≤ -(y 0)) := by linarith
        simp [h.le, hnot]
    have hint_φ : ∫ a : Fin 2, φ a ∂μ₀ = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      rw [integral_unifTwoMeasure]
      dsimp [φ]
      linarith
    have hfun_eq : (fun t : Ω ↦ posPart (g (ω k i t) y) ^ 2) = fun t : Ω ↦ φ (t (k - 1)) :=
      funext fun t ↦ by simp [ω, hk_ne, φ]
    filter_upwards [hce] with s hs
    rw [hfun_eq, hs, hint_φ]
    have hinf : Metric.infDist y (feasibleSet Y g) ^ 2 = ‖y‖ ^ 2 := by
      rw [hfeas_eq, Metric.infDist_singleton, dist_zero_right]
    linarith
  let xk : Ω → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s 0 = 0 then 0 else e₁
  let zk : Ω → Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun s j ↦ if j = 0 then e₁ else if s 0 = 0 then 0 else e₁
  let dk : Ω → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e₁
  have hStep : ∀ s : Ω,
      IsSequentialFeasStep Y g 1 e₁ (xk s) (fun i ↦ ω 1 i s) (zk s) (dk s) := by
    intro s
    rw [isSequentialFeasStep_iff]
    have hsub0 : e₁ ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g 0 x)) e₁ := by
      refine hilbertSubdiff_posPart_of_mem_hilbertSubdiff ?_ ?_
      · simp [g, e₁, posPart_of_nonneg]
      · rw [hg_lin 0, hilbertSubdiff_linearConstraint_eq_singleton, Set.mem_singleton_iff]
        rfl
    have hne : e₁ ≠ 0 := fun h0 ↦ by
      have := congr_arg norm h0
      rw [he₁_norm, norm_zero] at this
      norm_num at this
    have he₁_Y : e₁ ∈ Y := by rw [Metric.mem_closedBall, dist_zero_right, he₁_norm]
    have h0_Y : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Y := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
      exact zero_le_one
    have hω_eq : ∀ i : Fin 2, ω 1 i s = s 0 := fun i ↦ by
      dsimp only [ω]
      exact ite_eq_right (by decide : (1 : ℕ) ≠ 0)
    have hzk0 : zk s 0 = e₁ := by dsimp only [zk]; exact ite_eq_left rfl
    have hzk1_0 : s 0 = 0 → zk s 1 = 0 := fun hs0 ↦ by
      dsimp only [zk]; rw [ite_eq_right (by decide), ite_eq_left hs0]
    have hzk1_1 : s 0 = 1 → zk s 1 = e₁ := fun hs0 ↦ by
      dsimp only [zk]; rw [ite_eq_right (by decide), ite_eq_right (by rw [hs0]; decide)]
    have hzk2_0 : s 0 = 0 → zk s 2 = 0 := fun hs0 ↦ by
      dsimp only [zk]; rw [ite_eq_right (by decide), ite_eq_left hs0]
    have hzk2_1 : s 0 = 1 → zk s 2 = e₁ := fun hs0 ↦ by
      dsimp only [zk]; rw [ite_eq_right (by decide), ite_eq_right (by rw [hs0]; decide)]
    have hg0e : g 0 e₁ = 1 := by simp [g, e₁]
    have hg1e : g 1 e₁ = -1 := by simp [g, e₁]
    have hg00 : g 0 0 = 0 := by simp [g]
    refine ⟨hzk0, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> rcases fin2_eq_zero_or_one (s 0) with hs0 | hs0
      · change (if 0 < posPart (g (ω 1 0 s) (zk s 0)) then _ else _)
        rw [hω_eq 0, hs0, hzk0, hg0e, posPart_of_nonneg zero_le_one]
        rw [ite_eq_left zero_lt_one]
        exact hsub0
      · change (if 0 < posPart (g (ω 1 0 s) (zk s 0)) then _ else _)
        rw [hω_eq 0, hs0, hzk0, hg1e, posPart_of_nonpos (by norm_num)]
        rw [ite_eq_right (lt_irrefl 0)]
        exact hne
      · change (if 0 < posPart (g (ω 1 1 s) (zk s 1)) then _ else _)
        rw [hω_eq 1, hs0, hzk1_0 hs0, hg00, posPart_of_nonpos le_rfl]
        rw [ite_eq_right (lt_irrefl 0)]
        exact hne
      · change (if 0 < posPart (g (ω 1 1 s) (zk s 1)) then _ else _)
        rw [hω_eq 1, hs0, hzk1_1 hs0, hg1e, posPart_of_nonpos (by norm_num)]
        rw [ite_eq_right (lt_irrefl 0)]
        exact hne
    · fin_cases i <;> rcases fin2_eq_zero_or_one (s 0) with hs0 | hs0
      · change zk s 1 = Optimization.metricProj Y
          (zk s 0 - (1 * posPart (g (ω 1 0 s) (zk s 0)) / ‖dk s 0‖ ^ 2) • dk s 0)
        rw [hzk1_0 hs0, hzk0, hω_eq 0, hs0, hg0e, posPart_of_nonneg zero_le_one]
        dsimp only [dk]
        rw [he₁_norm, one_pow, one_mul, div_one, one_smul, sub_self,
          Optimization.metricProj_eq_self h0_Y]
      · change zk s 1 = Optimization.metricProj Y
          (zk s 0 - (1 * posPart (g (ω 1 0 s) (zk s 0)) / ‖dk s 0‖ ^ 2) • dk s 0)
        rw [hzk1_1 hs0, hzk0, hω_eq 0, hs0, hg1e, posPart_of_nonpos (by norm_num)]
        dsimp only [dk]
        rw [mul_zero, zero_div, zero_smul, sub_zero, Optimization.metricProj_eq_self he₁_Y]
      · change zk s 2 = Optimization.metricProj Y
          (zk s 1 - (1 * posPart (g (ω 1 1 s) (zk s 1)) / ‖dk s 1‖ ^ 2) • dk s 1)
        rw [hzk2_0 hs0, hzk1_0 hs0, hω_eq 1, hs0, hg00, posPart_of_nonpos le_rfl]
        dsimp only [dk]
        rw [mul_zero, zero_div, zero_smul, sub_zero, Optimization.metricProj_eq_self h0_Y]
      · change zk s 2 = Optimization.metricProj Y
          (zk s 1 - (1 * posPart (g (ω 1 1 s) (zk s 1)) / ‖dk s 1‖ ^ 2) • dk s 1)
        rw [hzk2_1 hs0, hzk1_1 hs0, hω_eq 1, hs0, hg1e, posPart_of_nonpos (by norm_num)]
        dsimp only [dk]
        rw [mul_zero, zero_div, zero_smul, sub_zero, Optimization.metricProj_eq_self he₁_Y]
    · change xk s = zk s 2
      by_cases hs0 : s 0 = 0 <;> simp [xk, zk, hs0]
  have hInt_lhs : ∫ s : Ω, Metric.infDist e₁ (feasibleSet Y g) ^ 2 ∂P = 1 := by
    have hinf : Metric.infDist e₁ (feasibleSet Y g) ^ 2 = 1 := by
      rw [hfeas_eq, Metric.infDist_singleton, dist_zero_right, he₁_norm, one_pow]
    simp [hinf]
  have hInt_rhs : ∫ s : Ω, Metric.infDist (xk s) (feasibleSet Y g) ^ 2 ∂P = 1 / 2 := by
    let ψ : Fin 2 → ℝ := fun a ↦ if a = 0 then 0 else 1
    have hfun : (fun s : Ω ↦ Metric.infDist (xk s) (feasibleSet Y g) ^ 2) = fun s ↦ ψ (s 0) :=
      funext fun s ↦ by
        rw [hfeas_eq, Metric.infDist_singleton, dist_zero_right]
        by_cases hs0 : s 0 = 0
        · simp [xk, hs0, ψ]
        · simp [xk, hs0, ψ, he₁_norm]
    have hmap : P.map (fun s : Ω ↦ s 0) = μ₀ := Measure.infinitePi_map_eval _ 0
    rw [hfun, ← integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_countable ψ).aestronglyMeasurable, hmap, integral_unifTwoMeasure]
    norm_num [ψ]
  refine ⟨Ω, MeasurableSpace.pi, P, ℱ, ω, xk, zk, dk, hP, hAssump, hReg, fun _ _ _ ↦ rfl,
    by norm_num, hStep, ?_⟩
  rw [hInt_lhs, hInt_rhs]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_1903_02117
