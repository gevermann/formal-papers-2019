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
public import Papers.arxiv_1903_02117.IdealCase
public import Papers.arxiv_1903_02117.Sequential
public import Papers.arxiv_1903_02117.Witnesses

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Active-Constraint and Ideal-Case Witnesses

Non-degenerate intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)` whose functional constraints
are strictly active at the optimum (`min_{x ∈ X} f(x) > min_{x ∈ Y} f(x)`, with `0 ∈ Y` achieving
`f(0) = 0 < 1 / 16 = optVal`), instantiating Theorem 2 (`theorem_mainparalg`), Theorem 3
(`theorem_seq`), and Remark 3 (`rem_idealcase`), formalized under standard Lean axioms.

## Main declarations

- **Active-constraint 2D benchmark**: `activeY2`, `activeY2_def`, `activeG2`, `activeG2_def`,
  `activeOpt2`, `activeOpt2_def`, `active2_isProblemAssumption`, `active2_optVal`,
  `active2_opt_mem_optSet`, `active2_strictly_active`, `active2_infDist_sq_le`.
- **Active-constraint & ideal-case trajectory witnesses**:
  `exists_active_constraint_parallel_witness`, `exists_active_constraint_sequential_witness`,
  `exists_idealcase_witness`.

## Source correspondence

Read against `random-projection_rate_final.tex` (`arXiv:1903.02117v2`):
- Joint satisfiability with strictly active functional constraints for Theorem 2 (lines 638–642),
  Theorem 3 (lines 875–878), and Remark 3 (lines 663–674): `active2_isProblemAssumption`,
  `active2_strictly_active`, `exists_active_constraint_parallel_witness`,
  `exists_active_constraint_sequential_witness`, `exists_idealcase_witness`.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped InnerProductSpace MeasureTheory ENNReal

namespace Papers.arxiv_1903_02117

section ActivePrivateHelpers

private lemma convexOn_half_norm_sq_act {n : ℕ} :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have hsq : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hq : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) := by
        nlinarith [mul_nonneg ha hb, sq_nonneg (‖u‖ - ‖v‖)]
      rw [hab, one_mul] at hq
      simpa only [smul_eq_mul] using (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hq⟩
  exact hsq.smul (by norm_num)

private lemma mem_hilbertSubdiff_half_norm_sq_act {n : ℕ}
    {x s : EuclideanSpace ℝ (Fin n)} :
    s ∈ Optimization.hilbertSubdiff (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x ↔ s = x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  constructor
  · intro hs
    have hself := hs s
    have hsq : (1 / 2 : ℝ) * ‖s - x‖ ^ 2 ≤ 0 := by
      have hid := norm_sub_sq_real s x
      have hin : ⟪s, s - x⟫_ℝ = ‖s‖ ^ 2 - ⟪s, x⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hzero : ‖s - x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · intro hs y
    rw [hs]
    have hid := norm_sub_sq_real y x
    have hin : ⟪x, y - x⟫_ℝ = ⟪y, x⟫_ℝ - ‖x‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    nlinarith [sq_nonneg ‖y - x‖]

private lemma stronglyConvexOn_half_norm_sq_act {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x,
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪s, y - x⟫_ℝ + ((1 : ℝ) / 2) * ‖y - x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  intro x _ y _ s hs
  rw [mem_hilbertSubdiff_half_norm_sq_act.mp hs, norm_sub_sq_real y x, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

private lemma hilbertSubdiff_posPart_of_mem_act {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < posPart (h x)) (hd : d ∈ Optimization.hilbertSubdiff h x) :
    d ∈ Optimization.hilbertSubdiff (fun z ↦ posPart (h z)) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [posPart_of_nonneg (posPart_pos_iff.mp hpos).le]
  exact (Optimization.mem_hilbertSubdiff_iff.mp hd y).trans (le_posPart (h y))

private lemma fin2_cases_act (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private noncomputable def unifTwoAct {α : Type*} [MeasurableSpace α] (a₀ a₁ : α) : Measure α :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁

private lemma isProb_unifTwoAct {α : Type*} [MeasurableSpace α] (a₀ a₁ : α) :
    IsProbabilityMeasure (unifTwoAct a₀ a₁) :=
  ⟨by simp [unifTwoAct, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_unifTwoAct {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a₀ a₁ : α) (φ : α → ℝ) :
    ∫ x, φ x ∂unifTwoAct a₀ a₁ = (1 / 2 : ℝ) * φ a₀ + (1 / 2 : ℝ) * φ a₁ := by
  have h0 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac a₀) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h1 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac a₁) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [unifTwoAct, integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private noncomputable def coordFiltAct (𝓧 : Type*) [m𝓧 : MeasurableSpace 𝓧] (step : ℕ) :
    Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧)) where
  seq k := ⨆ j ∈ {j : ℕ | j < step * k},
    MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s j) m𝓧
  mono' k₁ _ hk := iSup₂_le fun j hj ↦ le_iSup_of_le j (le_iSup_of_le
    (Nat.lt_of_lt_of_le (show j < step * k₁ from hj) (Nat.mul_le_mul_left step hk)) le_rfl)
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

private lemma measurable_eval_coordFiltAct {𝓧 : Type*} [MeasurableSpace 𝓧]
    (step k j : ℕ) (hj : j < step * k) :
    Measurable[coordFiltAct 𝓧 step k] (fun s : ℕ → 𝓧 ↦ s j) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

private lemma indep_iSup_lt_act {𝓧 : Type*} [m𝓧 : MeasurableSpace 𝓧] (μ₀ : Measure 𝓧)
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

private lemma condExp_eval_infPi_act {𝓧 : Type*} [m𝓧 : MeasurableSpace 𝓧] [Finite 𝓧]
    [MeasurableSingletonClass 𝓧] (μ₀ : Measure 𝓧) [IsProbabilityMeasure μ₀]
    (ℱ : Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧))) (k idx : ℕ)
    (hInd : @Indep (ℕ → 𝓧) (ℱ k) (MeasurableSpace.comap (fun s : ℕ → 𝓧 ↦ s idx) m𝓧)
      (@MeasurableSpace.pi ℕ (fun _ ↦ 𝓧) (fun _ ↦ m𝓧))
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀))) (φ : 𝓧 → ℝ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ₀))[fun s ↦ φ (s idx) | ℱ k] =ᵐ[
        Measure.infinitePi (fun _ : ℕ ↦ μ₀)] fun _ ↦ ∫ x, φ x ∂μ₀ := by
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hm_eval : Measurable (fun s : ℕ → 𝓧 ↦ s idx) := measurable_pi_apply idx
  have hbd : ∃ C : ℝ, ∀ x : 𝓧, ‖φ x‖ ≤ C := by
    rcases isEmpty_or_nonempty 𝓧 with hE | hNE
    · exact ⟨0, fun x ↦ (hE.false x).elim⟩
    · obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x ↦ ‖φ x‖); exact ⟨‖φ x₀‖, hx₀⟩
  obtain ⟨C, hC⟩ := hbd
  have hInt : Integrable (fun s : ℕ → 𝓧 ↦ φ (s idx)) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) :=
    Integrable.of_bound (hφ_meas.comp hm_eval).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun s ↦ hC (s idx))
  have hInt_eq : ∫ s, φ (s idx) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀)) = ∫ x, φ x ∂μ₀ := by
    have hmap : (Measure.infinitePi (fun _ : ℕ ↦ μ₀)).map (fun s : ℕ → 𝓧 ↦ s idx) = μ₀ :=
      Measure.infinitePi_map_eval _ idx
    rw [← integral_map hm_eval.aemeasurable hφ_meas.aestronglyMeasurable, hmap]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hInt
    (fun s _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    aestronglyMeasurable_const).symm
  rw [setIntegral_const, smul_eq_mul, ← hInt_eq]
  exact (hInd.setIntegral_eq_mul (ℱ.le k) hm_eval.aemeasurable hs
    hφ_meas.aestronglyMeasurable).symm

private lemma sm_fin2_branch_act {Ω E : Type*} [NormedAddCommGroup E] {m : MeasurableSpace Ω}
    {ωk : Ω → Fin 2} (hω : Measurable[m] ωk) {v : Ω → E} (hv : StronglyMeasurable[m] v)
    (F : Fin 2 → E → E) (hF : ∀ a : Fin 2, Continuous (F a)) :
    StronglyMeasurable[m] (fun s ↦ F (ωk s) (v s)) := by
  have hset : MeasurableSet[m] {s : Ω | ωk s = 0} := hω (measurableSet_singleton 0)
  have heq : (fun s ↦ F (ωk s) (v s)) = fun s ↦ if ωk s = 0 then F 0 (v s) else F 1 (v s) := by
    ext s; rcases fin2_cases_act (ωk s) with h | h <;> simp [h]
  rw [heq]
  exact StronglyMeasurable.ite hset ((hF 0).comp_stronglyMeasurable hv)
    ((hF 1).comp_stronglyMeasurable hv)

end ActivePrivateHelpers

/-! ### 1. Active-constraint 2D benchmark problem -/

section ActiveBenchmark

/-- Closed convex box `Y = [-1 / 2, 1 / 2]^2 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def activeY2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, -(1 / 2 : ℝ) ≤ x i ∧ x i ≤ 1 / 2}

/-- Definitional unfolding of `activeY2`. -/
theorem activeY2_def :
    activeY2 = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, -(1 / 2 : ℝ) ≤ x i ∧ x i ≤ 1 / 2} :=
  rfl

/-- Active linear inequality constraints `g_a(x) = x_a + 1 / 4 ≤ 0` on
`EuclideanSpace ℝ (Fin 2)` for `a : Fin 2`. -/
noncomputable def activeG2 (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) (1 / 4) x

/-- Definitional unfolding of `activeG2`. -/
theorem activeG2_def (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    activeG2 a x = linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) (1 / 4) x := rfl

/-- Unique constrained minimizer `x* = (-1 / 4, -1 / 4)` of `witnessF2` on
`feasibleSet activeY2 activeG2`. -/
noncomputable def activeOpt2 : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(1 / 4 : ℝ), -(1 / 4 : ℝ)]

/-- Definitional unfolding of `activeOpt2`. -/
theorem activeOpt2_def : activeOpt2 = !₂[-(1 / 4 : ℝ), -(1 / 4 : ℝ)] := rfl

private lemma activeG2_eq_linearConstraint (a : Fin 2) :
    activeG2 a = linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) (1 / 4) :=
  funext (activeG2_def a)

private lemma activeG2_apply (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    activeG2 a x = x a + 1 / 4 := by
  rw [activeG2_def, linearConstraint_def, EuclideanSpace.basisFun_inner]

private lemma isClosed_activeY2 : IsClosed activeY2 := by
  have heq : activeY2 = ⋂ i : Fin 2,
      ({x : EuclideanSpace ℝ (Fin 2) | -(1 / 2 : ℝ) ≤ x i} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x i ≤ 1 / 2}) := by
    ext x; simp [activeY2_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := PiLp.continuous_apply 2 _ i
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

private lemma convex_activeY2 : Convex ℝ activeY2 := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hx1, hx2⟩; rcases hy i with ⟨hy1, hy2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma norm_le_one_of_mem_activeY2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ activeY2) :
    ‖x‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rcases hx 0 with ⟨h0l, h0u⟩; rcases hx 1 with ⟨h1l, h1u⟩
  nlinarith

private lemma activeOpt2_mem_feasibleSet : activeOpt2 ∈ feasibleSet activeY2 activeG2 := by
  rw [mem_feasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
  · fin_cases i <;> norm_num [activeOpt2_def]
  · rw [activeG2_apply]; fin_cases a <;> norm_num [activeOpt2_def]

/-- The optimal value of the active-constraint 2D problem `(activeY2, witnessF2, activeG2)` is
`1 / 16`. -/
theorem active2_optVal : optVal activeY2 witnessF2 activeG2 = 1 / 16 := by
  rw [optVal_def]
  have hopt_val : witnessF2 activeOpt2 = 1 / 16 := by
    rw [witnessF2_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [activeOpt2_def]
  have hmem : (1 / 16 : ℝ) ∈ witnessF2 '' feasibleSet activeY2 activeG2 :=
    ⟨activeOpt2, activeOpt2_mem_feasibleSet, hopt_val⟩
  have hlb : ∀ y ∈ witnessF2 '' feasibleSet activeY2 activeG2, (1 / 16 : ℝ) ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    have h0 : x 0 + 1 / 4 ≤ 0 := by simpa [activeG2_apply] using mem_feasibleSet_g_le hx 0
    have h1 : x 1 + 1 / 4 ≤ 0 := by simpa [activeG2_apply] using mem_feasibleSet_g_le hx 1
    rw [witnessF2_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  exact le_antisymm (csInf_le ⟨1 / 16, hlb⟩ hmem) (le_csInf ⟨1 / 16, hmem⟩ hlb)

/-- `activeOpt2` belongs to `optSet activeY2 witnessF2 activeG2`. -/
theorem active2_opt_mem_optSet : activeOpt2 ∈ optSet activeY2 witnessF2 activeG2 := by
  rw [mem_optSet_iff, active2_optVal]
  refine ⟨activeOpt2_mem_feasibleSet, ?_⟩
  rw [witnessF2_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [activeOpt2_def]

/-- Strict constraint activity: the unconstrained minimizer `0` belongs to `activeY2` and achieves
strictly smaller objective value than the constrained optimum `optVal activeY2 witnessF2 activeG2`.
-/
theorem active2_strictly_active :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ activeY2 ∧
      witnessF2 0 < optVal activeY2 witnessF2 activeG2 := by
  refine ⟨fun i ↦ by norm_num, ?_⟩
  rw [active2_optVal, witnessF2_def, norm_zero]
  norm_num

/-- The active-constraint 2D problem `(activeY2, witnessF2, activeG2)` satisfies
`IsProblemAssumption` with parameters `μ = 1`, `Mf = 1`, and `Mg = 1`. -/
theorem active2_isProblemAssumption :
    IsProblemAssumption activeY2 witnessF2 activeG2 1 1 1 := by
  rw [isProblemAssumption_def]
  have hf_fun : witnessF2 = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    funext witnessF2_def
  refine ⟨isClosed_activeY2, convex_activeY2, ⟨activeOpt2, activeOpt2_mem_feasibleSet⟩,
    one_pos, one_pos, one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_fun]; exact convexOn_half_norm_sq_act (n := 2)
  · rw [hf_fun]; exact stronglyConvexOn_half_norm_sq_act
  · rw [Optimization.hasBoundedSubgradOn_iff]
    intro x hx s hs
    rw [hf_fun, mem_hilbertSubdiff_half_norm_sq_act] at hs
    rw [hs]; exact norm_le_one_of_mem_activeY2 hx
  · intro a; rw [activeG2_eq_linearConstraint]
    exact convexOn_linearConstraint (EuclideanSpace.basisFun (Fin 2) ℝ a) (1 / 4)
  · intro a; rw [activeG2_eq_linearConstraint]
    refine hasBoundedSubgradOn_linearConstraint activeY2
      (EuclideanSpace.basisFun (Fin 2) ℝ a) (1 / 4) 1 ?_
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 a]

/-- Pointwise quadratic error bound on `activeY2`: for every `y ∈ activeY2`,
`dist(y, X)^2 ≤ g_0^+(y)^2 + g_1^+(y)^2`. -/
theorem active2_infDist_sq_le {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ activeY2) :
    Metric.infDist y (feasibleSet activeY2 activeG2) ^ 2 ≤
      posPart (activeG2 0 y) ^ 2 + posPart (activeG2 1 y) ^ 2 := by
  let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ min (y i) (-(1 / 4 : ℝ)))
  have hy'_feas : y' ∈ feasibleSet activeY2 activeG2 := by
    rw [mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
    · rcases hy i with ⟨hl, _⟩
      exact ⟨le_min hl (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
    · rw [activeG2_apply]; change min (y a) (-(1 / 4 : ℝ)) + 1 / 4 ≤ 0
      linarith [min_le_right (y a) (-(1 / 4 : ℝ))]
  have hdist_sq : Metric.infDist y (feasibleSet activeY2 activeG2) ^ 2 ≤ ‖y - y'‖ ^ 2 :=
    infDist_sq_le_norm_sub_sq hy'_feas
  have hdiff_sq : ‖y - y'‖ ^ 2 = posPart (activeG2 0 y) ^ 2 + posPart (activeG2 1 y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcomp : ∀ i : Fin 2, (y - y') i = posPart (activeG2 i y) := fun i ↦ by
      rw [PiLp.sub_apply, activeG2_apply, posPart_def]
      change y i - min (y i) (-(1 / 4 : ℝ)) = max (y i + 1 / 4) 0
      rcases le_total (y i) (-(1 / 4 : ℝ)) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    rw [hcomp 0, hcomp 1]
  linarith

end ActiveBenchmark

/-! ### 2. Active-constraint parallel, sequential, and ideal-case witnesses -/

section ActiveTrajectoryWitnesses

private noncomputable def actParStepVec (β : ℝ) (a : Fin 2) (vk : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let d := EuclideanSpace.basisFun (Fin 2) ℝ a
  vk - (β * posPart (activeG2 a vk) / ‖d‖ ^ 2) • d

private lemma continuous_actParStepVec (β : ℝ) (a : Fin 2) : Continuous (actParStepVec β a) := by
  have hg : Continuous (activeG2 a) := by
    have hfun : activeG2 a = fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ a, x⟫_ℝ + (1 / 4 : ℝ) :=
      funext fun x ↦ by rw [activeG2_def, linearConstraint_def]
    rw [hfun]; exact (continuous_const.inner continuous_id).add continuous_const
  have hpos : Continuous (fun x ↦ posPart (activeG2 a x)) := by
    have hfun : (fun x ↦ posPart (activeG2 a x)) = fun x ↦ max (activeG2 a x) 0 :=
      funext fun x ↦ posPart_def _
    rw [hfun]; exact hg.max continuous_const
  exact continuous_id.sub (((continuous_const.mul hpos).div_const _).smul continuous_const)

private lemma continuous_actParIter (β : ℝ) (b : Bool) (αk : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      let vk := Optimization.metricProj activeY2 (x - αk • x)
      let ω0 : Fin 2 := if b then 0 else 1
      let ω1 : Fin 2 := if b then 1 else 0
      Optimization.metricProj activeY2
        ((1 / (2 : ℝ)) • (actParStepVec β ω0 vk + actParStepVec β ω1 vk))) := by
  let ω0 : Fin 2 := if b then 0 else 1
  let ω1 : Fin 2 := if b then 1 else 0
  have hv : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Optimization.metricProj activeY2 (x - αk • x)) :=
    (Optimization.continuous_metricProj activeY2).comp
      (continuous_id.sub (continuous_id.const_smul αk))
  exact (Optimization.continuous_metricProj activeY2).comp (Continuous.const_smul
    (((continuous_actParStepVec β ω0).comp hv).add
      ((continuous_actParStepVec β ω1).comp hv)) (1 / (2 : ℝ)))

private noncomputable def actParTrajX (α : ℕ → ℝ) (β : ℝ) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, s =>
    let xk := actParTrajX α β k s
    let vk := Optimization.metricProj activeY2 (xk - α k • xk)
    let ω0 : Fin 2 := if s k then 0 else 1
    let ω1 : Fin 2 := if s k then 1 else 0
    Optimization.metricProj activeY2
      ((1 / (2 : ℝ)) • (actParStepVec β ω0 vk + actParStepVec β ω1 vk))

private noncomputable def actParTrajV (α : ℕ → ℝ) (β : ℝ) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, s => Optimization.metricProj activeY2 (actParTrajX α β k s - α k • actParTrajX α β k s)

private lemma sm_actParTrajX (α : ℕ → ℝ) (β : ℝ) :
    ∀ k : ℕ, StronglyMeasurable[coordFiltAct Bool 1 k] (actParTrajX α β k)
  | 0 => stronglyMeasurable_const
  | k + 1 => by
    have ih := (sm_actParTrajX α β k).mono ((coordFiltAct Bool 1).mono (Nat.le_succ k))
    have hset : MeasurableSet[coordFiltAct Bool 1 (k + 1)] {s : ℕ → Bool | s k = true} :=
      (measurable_eval_coordFiltAct 1 (k + 1) k (by omega)) (measurableSet_singleton true)
    have heq : actParTrajX α β (k + 1) = fun s ↦
        if s k = true then
          (let xk := actParTrajX α β k s
           let vk := Optimization.metricProj activeY2 (xk - α k • xk)
           Optimization.metricProj activeY2
             ((1 / (2 : ℝ)) • (actParStepVec β 0 vk + actParStepVec β 1 vk)))
        else
          (let xk := actParTrajX α β k s
           let vk := Optimization.metricProj activeY2 (xk - α k • xk)
           Optimization.metricProj activeY2
             ((1 / (2 : ℝ)) • (actParStepVec β 1 vk + actParStepVec β 0 vk))) := by
      ext s; cases hsk : s k <;> simp [actParTrajX, hsk]
    rw [heq]
    exact StronglyMeasurable.ite hset
      ((continuous_actParIter β true (α k)).comp_stronglyMeasurable ih)
      ((continuous_actParIter β false (α k)).comp_stronglyMeasurable ih)

private lemma active_par_setup (β c : ℝ) (hc2 : 2 ≤ c) :
    let Ω := ℕ → Bool
    let μ₀ : Measure Bool := unifTwoAct true false
    let P : Measure[MeasurableSpace.pi] Ω := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let ℱ : Filtration ℕ MeasurableSpace.pi := coordFiltAct Bool 1
    let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 1)
    let sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let ω : ℕ → Fin 2 → Ω → Fin 2 :=
      fun k i s ↦ if k = 0 then i else if s (k - 1) then i else 1 - i
    let x := actParTrajX α β
    let v := actParTrajV α β
    let d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) :=
      fun k i s ↦ EuclideanSpace.basisFun (Fin 2) ℝ (ω k i s)
    let z : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) :=
      fun k i s ↦ v k s - (β * posPart (activeG2 (ω k i s) (v k s)) / ‖d k i s‖ ^ 2) • d k i s
    IsProbabilityMeasure P ∧
      HasCondRegularity P ℱ activeY2 activeG2 2 ω c ∧
      IsParallelTraj P ℱ activeY2 witnessF2 activeG2 α β sf x v ω z d ∧
      (∀ k : ℕ, 1 ≤ k → ∀ s,
        stepOverlapCoeff activeG2 (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ 1 / 2) := by
  intro Ω μ₀ P ℱ α sf ω x v d z
  have hμ₀ : IsProbabilityMeasure μ₀ := isProb_unifTwoAct true false
  have hP : IsProbabilityMeasure P := inferInstance
  have hReg : HasCondRegularity P ℱ activeY2 activeG2 2 ω c := by
    rw [hasCondRegularity_def]
    refine ⟨by linarith, fun y hy k hk i ↦ ?_⟩
    have hk_ne : k ≠ 0 := by omega
    let φ : Bool → ℝ := fun b ↦ posPart (activeG2 (if b then i else 1 - i) y) ^ 2
    have hInd := indep_iSup_lt_act μ₀ (1 * (k - 1)) (k - 1) (by omega)
    have hce := condExp_eval_infPi_act μ₀ ℱ (k - 1) (k - 1) hInd φ
    have hint_φ : ∫ b : Bool, φ b ∂μ₀ =
        (1 / 2 : ℝ) * (posPart (activeG2 0 y) ^ 2 + posPart (activeG2 1 y) ^ 2) := by
      rw [integral_unifTwoAct]; fin_cases i <;> simp [φ] <;> ring
    have hfun_eq : (fun t : Ω ↦ posPart (activeG2 (ω k i t) y) ^ 2) = fun t : Ω ↦ φ (t (k - 1)) :=
      funext fun t ↦ by simp [ω, hk_ne, φ]
    filter_upwards [hce] with s hs
    rw [hfun_eq, hs, hint_φ]
    have hdist := active2_infDist_sq_le hy
    have hnn : 0 ≤ posPart (activeG2 0 y) ^ 2 + posPart (activeG2 1 y) ^ 2 := by positivity
    nlinarith
  have hTraj : IsParallelTraj P ℱ activeY2 witnessF2 activeG2 α β sf x v ω z d := by
    rw [isParallelTraj_iff]
    refine ⟨fun _ ↦ active2_strictly_active.1, fun u _ ↦ ?_, fun k hk s ↦ ?_, fun k hk s ↦ ?_,
      fun k ↦ (sm_actParTrajX α β k).aestronglyMeasurable, fun k hk ↦ ?_, fun k hk i y _ ↦ ?_⟩
    · have hfun : witnessF2 = fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
        funext witnessF2_def
      rw [hfun, mem_hilbertSubdiff_half_norm_sq_act]; rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [isParallelFeasStep_iff]
      refine ⟨fun i ↦ ?_, fun _ ↦ rfl, ?_⟩
      · split_ifs with hpos
        · refine hilbertSubdiff_posPart_of_mem_act hpos ?_
          rw [activeG2_eq_linearConstraint, hilbertSubdiff_linearConstraint_eq_singleton,
            Set.mem_singleton_iff]
        · exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero (ω (m + 1) i s)
      · change actParTrajX α β (m + 1) s =
          Optimization.metricProj activeY2 ((1 / (2 : ℝ)) • ∑ i : Fin 2, z (m + 1) i s)
        have hsum : (1 / (2 : ℝ)) • ∑ i : Fin 2, z (m + 1) i s =
            (1 / (2 : ℝ)) • (actParStepVec β (if s m then 0 else 1) (v (m + 1) s) +
              actParStepVec β (if s m then 1 else 0) (v (m + 1) s)) := by
          rw [Fin.sum_univ_two]; simp [z, actParStepVec, d, ω]
        rw [hsum]; rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change AEStronglyMeasurable[ℱ m] (actParTrajV α β (m + 1)) P
      exact ((Optimization.continuous_metricProj activeY2).comp
        (continuous_id.sub (continuous_id.const_smul (α m)))).comp_stronglyMeasurable
        (sm_actParTrajX α β m) |>.aestronglyMeasurable
    · have hk_ne : k ≠ 0 := by omega
      let ψ : Bool → ℝ := fun b ↦ activeG2 (if b then i else 1 - i) y
      have heq : (fun s : Ω ↦ activeG2 (ω k i s) y) = fun s ↦ ψ (s (k - 1)) :=
        funext fun s ↦ by simp [ω, hk_ne, ψ]
      rw [heq]
      exact ((measurable_of_countable ψ).comp (measurable_pi_apply (k - 1))).aestronglyMeasurable
  have hOverlap : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff activeG2 (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ 1 / 2 := by
    intro k hk s
    rw [stepOverlapCoeff_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hk_ne : k ≠ 0 := by omega
    have hnorm0 : ‖d k 0 s‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 (ω k 0 s)
    have hnorm1 : ‖d k 1 s‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 (ω k 1 s)
    have hne : ω k 0 s ≠ ω k 1 s := by dsimp [ω]; cases s (k - 1) <;> simp [hk_ne]
    have horth : ⟪d k 0 s, d k 1 s⟫_ℝ = 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 hne
    set c₀ : ℝ := posPart (activeG2 (ω k 0 s) (v k s))
    set c₁ : ℝ := posPart (activeG2 (ω k 1 s) (v k s))
    have hnum : ‖(1 / (2 : ℝ)) • ((c₀ / ‖d k 0 s‖ ^ 2) • d k 0 s +
        (c₁ / ‖d k 1 s‖ ^ 2) • d k 1 s)‖ ^ 2 = (1 / 4 : ℝ) * (c₀ ^ 2 + c₁ ^ 2) := by
      rw [hnorm0, hnorm1, one_pow, div_one, div_one, norm_smul, Real.norm_of_nonneg (by norm_num),
        mul_pow, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hnorm0, hnorm1, one_pow, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero, mul_zero, add_zero]
      ring
    have hden : (1 / (2 : ℝ)) * (c₀ ^ 2 / ‖d k 0 s‖ ^ 2 + c₁ ^ 2 / ‖d k 1 s‖ ^ 2) =
        (1 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2) := by rw [hnorm0, hnorm1, one_pow, div_one, div_one]
    change ‖(1 / (2 : ℝ)) • ((c₀ / ‖d k 0 s‖ ^ 2) • d k 0 s +
        (c₁ / ‖d k 1 s‖ ^ 2) • d k 1 s)‖ ^ 2 /
        ((1 / (2 : ℝ)) * (c₀ ^ 2 / ‖d k 0 s‖ ^ 2 + c₁ ^ 2 / ‖d k 1 s‖ ^ 2)) ≤ 1 / 2
    rw [hnum, hden]
    by_cases hS : c₀ ^ 2 + c₁ ^ 2 = 0
    · simp [hS]
    · rw [show ((1 / 4 : ℝ) * (c₀ ^ 2 + c₁ ^ 2)) / ((1 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2)) =
        1 / 2 by field_simp [hS]; ring]
  exact ⟨hP, hReg, hTraj, hOverlap⟩

/-- Strictly active-constraint parallel minibatch witness on `EuclideanSpace ℝ (Fin 2)` with
`witnessF2 0 < optVal activeY2 witnessF2 activeG2`, satisfying all hypotheses of
`theorem_mainparalg` and deducing its rates. -/
theorem exists_active_constraint_parallel_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀)
      (sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x v : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (ω : ℕ → Fin 2 → Ω → Fin 2)
      (z d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      IsProblemAssumption activeY2 witnessF2 activeG2 1 1 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ activeY2 ∧
      witnessF2 0 < optVal activeY2 witnessF2 activeG2 ∧
      HasCondRegularity P ℱ activeY2 activeG2 2 ω 3 ∧
      IsParallelTraj P ℱ activeY2 witnessF2 activeG2
        (fun k : ℕ ↦ 4 / ((k : ℝ) + 1)) 1 sf x v ω z d ∧
      (∀ k : ℕ, 1 ≤ k → ∀ s,
        stepOverlapCoeff activeG2 (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ 1 / 2) ∧
      (1 : ℝ) < 3 * 1 ^ 2 * (1 / 2) ∧
      (let qN := (1 : ℝ) * (2 - 1 * (1 / 2)) / (3 * 1 ^ 2)
       let bNp := (1 - qN)⁻¹ - 1
       ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t →
         (∫ s, |witnessF2 (weightedAvgX t x s) - optVal activeY2 witnessF2 activeG2| ∂P) ≤
           C₁ / (t : ℝ) + C₂ / (Real.sqrt bNp * (t : ℝ)) ∧
         (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet activeY2 activeG2) ∂P) ≤
           C₂ / (Real.sqrt bNp * (t : ℝ))) := by
  obtain ⟨hP, hReg, hTraj, hOverlap⟩ := active_par_setup 1 3 (by norm_num)
  have hRates := theorem_mainparalg active2_isProblemAssumption hReg (by norm_num) hTraj
    (fun k ↦ by simp) ⟨by norm_num, by norm_num⟩ hOverlap (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, hP, active2_isProblemAssumption,
    active2_strictly_active.1, active2_strictly_active.2, hReg, hTraj, hOverlap,
    by norm_num, hRates⟩

/-- Ideal-case Remark 3 (`q_N = 1 ≥ 1`) active-constraint parallel minibatch witness on
`EuclideanSpace ℝ (Fin 2)` with extrapolated stepsize `β = 1 / L = 2` (`c = 2`, `L = 1 / 2`),
satisfying all hypotheses of `rem_idealcase` and deducing exact 1-step feasibility and `O(1 / t)`
suboptimality. -/
theorem exists_idealcase_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀)
      (sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x v : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (ω : ℕ → Fin 2 → Ω → Fin 2)
      (z d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      IsProblemAssumption activeY2 witnessF2 activeG2 1 1 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ activeY2 ∧
      witnessF2 0 < optVal activeY2 witnessF2 activeG2 ∧
      HasCondRegularity P ℱ activeY2 activeG2 2 ω 2 ∧
      IsParallelTraj P ℱ activeY2 witnessF2 activeG2
        (fun k : ℕ ↦ 4 / ((k : ℝ) + 1)) 2 sf x v ω z d ∧
      (∀ k : ℕ, 1 ≤ k → ∀ s,
        stepOverlapCoeff activeG2 (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ 1 / 2) ∧
      (1 : ℝ) ≤ (2 : ℝ) * (2 - 2 * (1 / 2)) / (2 * 1 ^ 2) ∧
      (∀ t : ℕ, 1 ≤ t →
        ∫ s, Metric.infDist (x t s) (feasibleSet activeY2 activeG2) ^ 2 ∂P = 0 ∧
        ∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet activeY2 activeG2) ^ 2 ∂P = 0) ∧
      (∃ C > 0, ∀ t : ℕ, 1 ≤ t →
        (∫ s, |witnessF2 (weightedAvgX t x s) - optVal activeY2 witnessF2 activeG2| ∂P) ≤
          C / (t : ℝ)) := by
  obtain ⟨hP, hReg, hTraj, hOverlap⟩ := active_par_setup 2 2 le_rfl
  obtain ⟨hFeas, hRate⟩ := rem_idealcase active2_isProblemAssumption hReg (by norm_num) hTraj
    (fun k ↦ by simp) ⟨by norm_num, by norm_num⟩ hOverlap ⟨by norm_num, by norm_num⟩
    (by norm_num)
  exact ⟨_, _, _, _, _, _, _, _, _, _, hP, active2_isProblemAssumption,
    active2_strictly_active.1, active2_strictly_active.2, hReg, hTraj, hOverlap,
    by norm_num, hFeas, hRate⟩

private noncomputable def actSeqSubVec (a : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Optimization.metricProj activeY2 (actParStepVec 1 a u)

private lemma continuous_actSeqSubVec (a : Fin 2) : Continuous (actSeqSubVec a) :=
  (Optimization.continuous_metricProj activeY2).comp (continuous_actParStepVec 1 a)

private noncomputable def actSeqSubsteps (vk : EuclideanSpace ℝ (Fin 2)) (a₀ a₁ : Fin 2) :
    Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => vk
  | ⟨1, _⟩ => actSeqSubVec a₀ vk
  | ⟨2, _⟩ => actSeqSubVec a₁ (actSeqSubVec a₀ vk)

private noncomputable def actSeqTrajX (α : ℕ → ℝ) :
    ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, s =>
    let xk := actSeqTrajX α k s
    let vk := Optimization.metricProj activeY2 (xk - α k • xk)
    actSeqSubVec (s (2 * k + 1)) (actSeqSubVec (s (2 * k)) vk)

private noncomputable def actSeqTrajV (α : ℕ → ℝ) :
    ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, s => Optimization.metricProj activeY2 (actSeqTrajX α k s - α k • actSeqTrajX α k s)

private noncomputable def actSeqTrajZ (α : ℕ → ℝ) :
    ℕ → Fin 3 → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, j, s => actSeqSubsteps (actSeqTrajV α 0 s) 0 1 j
  | k + 1, j, s => actSeqSubsteps (actSeqTrajV α (k + 1) s) (s (2 * k)) (s (2 * k + 1)) j

private lemma sm_actSeqTrajX (α : ℕ → ℝ) :
    ∀ k : ℕ, StronglyMeasurable[coordFiltAct (Fin 2) 2 k] (actSeqTrajX α k)
  | 0 => stronglyMeasurable_const
  | k + 1 => by
    have ih := (sm_actSeqTrajX α k).mono ((coordFiltAct (Fin 2) 2).mono (Nat.le_succ k))
    have hv : StronglyMeasurable[coordFiltAct (Fin 2) 2 (k + 1)] (actSeqTrajV α (k + 1)) :=
      ((Optimization.continuous_metricProj activeY2).comp
        (continuous_id.sub (continuous_id.const_smul (α k)))).comp_stronglyMeasurable ih
    have hz1 : StronglyMeasurable[coordFiltAct (Fin 2) 2 (k + 1)]
        (fun s ↦ actSeqSubVec (s (2 * k)) (actSeqTrajV α (k + 1) s)) :=
      sm_fin2_branch_act (measurable_eval_coordFiltAct 2 (k + 1) (2 * k) (by omega)) hv
        actSeqSubVec continuous_actSeqSubVec
    exact sm_fin2_branch_act (measurable_eval_coordFiltAct 2 (k + 1) (2 * k + 1) (by omega)) hz1
      actSeqSubVec continuous_actSeqSubVec

/-- Strictly active-constraint sequential minibatch witness on `EuclideanSpace ℝ (Fin 2)` with
`witnessF2 0 < optVal activeY2 witnessF2 activeG2`, deriving `HasSeqCondRegularity` via
`hasSeqCondRegularity_of_indep` and deducing the rates of `theorem_seq`. -/
theorem exists_active_constraint_sequential_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀)
      (𝒢 : ℕ → Fin 2 → MeasurableSpace Ω)
      (sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x v : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (ω : ℕ → Fin 2 → Ω → Fin 2)
      (z : ℕ → Fin 3 → Ω → EuclideanSpace ℝ (Fin 2))
      (d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      IsProblemAssumption activeY2 witnessF2 activeG2 1 1 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ activeY2 ∧
      witnessF2 0 < optVal activeY2 witnessF2 activeG2 ∧
      HasCondRegularity P ℱ activeY2 activeG2 2 ω 2 ∧
      HasSeqCondRegularity P ℱ 𝒢 activeY2 activeG2 ω 2 ∧
      IsSequentialTraj P ℱ 𝒢 activeY2 witnessF2 activeG2
        (fun k : ℕ ↦ 4 / ((k : ℝ) + 1)) 1 sf x v ω z d ∧
      (1 : ℝ) < 2 * 1 ^ 2 ∧
      (let q := (1 : ℝ) * (2 - 1) / (2 * 1 ^ 2)
       let bNs := ((1 - q) ^ 2)⁻¹ - 1
       ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t →
         (∫ s, |witnessF2 (weightedAvgX t x s) - optVal activeY2 witnessF2 activeG2| ∂P) ≤
           C₁ / (t : ℝ) + C₂ / (Real.sqrt bNs * (t : ℝ)) ∧
         (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet activeY2 activeG2) ∂P) ≤
           C₂ / (Real.sqrt bNs * (t : ℝ))) := by
  let Ω := ℕ → Fin 2
  let μ₀ : Measure (Fin 2) := unifTwoAct 0 1
  have hμ₀ : IsProbabilityMeasure μ₀ := isProb_unifTwoAct 0 1
  let P : Measure[MeasurableSpace.pi] Ω := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hP : IsProbabilityMeasure P := inferInstance
  let ℱ : Filtration ℕ MeasurableSpace.pi := coordFiltAct (Fin 2) 2
  let 𝒢 : ℕ → Fin 2 → MeasurableSpace Ω := fun k i ↦
    ⨆ j ∈ {j : ℕ | j < 2 * (k - 1) + i.val},
      MeasurableSpace.comap (fun s : Ω ↦ s j) inferInstance
  let α : ℕ → ℝ := fun k ↦ 4 / ((k : ℝ) + 1)
  let sf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let ω : ℕ → Fin 2 → Ω → Fin 2 := fun k i s ↦ if k = 0 then i else s (2 * (k - 1) + i.val)
  let x := actSeqTrajX α; let v := actSeqTrajV α; let z := actSeqTrajZ α
  let d : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun k i s ↦ EuclideanSpace.basisFun (Fin 2) ℝ (ω k i s)
  have h𝒢_sand : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 2, ℱ (k - 1) ≤ 𝒢 k i ∧ 𝒢 k i ≤ MeasurableSpace.pi := by
    intro k _ i; dsimp only [ℱ, coordFiltAct, 𝒢]
    exact ⟨iSup₂_le fun j hj ↦ le_iSup_of_le j (le_iSup_of_le
        (Nat.lt_of_lt_of_le (show j < 2 * (k - 1) from hj) (Nat.le_add_right _ _)) le_rfl),
      iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le⟩
  have hInd_G : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 2,
      @Measurable Ω (Fin 2) MeasurableSpace.pi inferInstance (ω k i) ∧
        Indep (𝒢 k i) (MeasurableSpace.comap (ω k i) inferInstance) P := by
    intro k hk i; have hk_ne : k ≠ 0 := by omega
    have hω_eq : ω k i = fun s : Ω ↦ s (2 * (k - 1) + i.val) := funext fun s ↦ by simp [ω, hk_ne]
    rw [hω_eq]
    exact ⟨measurable_pi_apply _, indep_iSup_lt_act μ₀ (2 * (k - 1) + i.val)
      (2 * (k - 1) + i.val) le_rfl⟩
  have hReg : HasCondRegularity P ℱ activeY2 activeG2 2 ω 2 := by
    rw [hasCondRegularity_def]
    refine ⟨by norm_num, fun y hy k hk i ↦ ?_⟩
    have hk_ne : k ≠ 0 := by omega
    let φ : Fin 2 → ℝ := fun a ↦ posPart (activeG2 a y) ^ 2
    have hInd_F := indep_of_indep_of_le_left (hInd_G k hk i).2 (h𝒢_sand k hk i).1
    have hω_eq : ω k i = fun s : Ω ↦ s (2 * (k - 1) + i.val) := funext fun s ↦ by simp [ω, hk_ne]
    rw [hω_eq] at hInd_F
    have hce := condExp_eval_infPi_act μ₀ ℱ (k - 1) (2 * (k - 1) + i.val) hInd_F φ
    have hint_φ : ∫ a : Fin 2, φ a ∂μ₀ =
        (1 / 2 : ℝ) * (posPart (activeG2 0 y) ^ 2 + posPart (activeG2 1 y) ^ 2) := by
      rw [integral_unifTwoAct]; dsimp [φ]; ring
    have hfun_eq : (fun t : Ω ↦ posPart (activeG2 (ω k i t) y) ^ 2) =
        fun t : Ω ↦ φ (t (2 * (k - 1) + i.val)) := funext fun t ↦ by simp [ω, hk_ne, φ]
    filter_upwards [hce] with s hs
    rw [hfun_eq, hs, hint_φ]; linarith [active2_infDist_sq_le hy]
  have hSeqReg : HasSeqCondRegularity P ℱ 𝒢 activeY2 activeG2 ω 2 :=
    hasSeqCondRegularity_of_indep hReg h𝒢_sand hInd_G
      fun _ _ _ _ _ ↦ (measurable_of_countable _).aestronglyMeasurable
  have hv_sm : ∀ k : ℕ, 1 ≤ k → StronglyMeasurable[ℱ (k - 1)] (v k) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ((Optimization.continuous_metricProj activeY2).comp
      (continuous_id.sub (continuous_id.const_smul (α m)))).comp_stronglyMeasurable
      (sm_actSeqTrajX α m)
  have hz_sm : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 2, StronglyMeasurable[𝒢 k i] (z k i.castSucc) := by
    intro k hk i; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    fin_cases i
    · exact (hv_sm (m + 1) hk).mono (h𝒢_sand (m + 1) hk 0).1
    · have hv_g1 := (hv_sm (m + 1) hk).mono (h𝒢_sand (m + 1) hk 1).1
      have hω0_g1 : Measurable[𝒢 (m + 1) 1] (ω (m + 1) 0) := by
        rw [show ω (m + 1) 0 = fun s : Ω ↦ s (2 * m) from rfl]
        refine measurable_iff_comap_le.mpr (le_iSup_of_le (2 * m) (le_iSup_of_le ?_ le_rfl))
        change 2 * m < 2 * (m + 1 - 1) + (1 : Fin 2).val; omega
      exact sm_fin2_branch_act hω0_g1 hv_g1 actSeqSubVec continuous_actSeqSubVec
  have hTraj : IsSequentialTraj P ℱ 𝒢 activeY2 witnessF2 activeG2 α 1 sf x v ω z d := by
    rw [isSequentialTraj_iff]
    refine ⟨fun _ ↦ active2_strictly_active.1, fun u _ ↦ ?_, fun k hk s ↦ ?_, fun k hk s ↦ ?_,
      fun k ↦ (sm_actSeqTrajX α k).aestronglyMeasurable,
      fun k hk ↦ (hv_sm k hk).aestronglyMeasurable,
      fun k hk i ↦ (hz_sm k hk i).aestronglyMeasurable, fun k hk j ↦ ?_, fun k hk i y _ ↦ ?_⟩
    · have hfun : witnessF2 = fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
        funext witnessF2_def
      rw [hfun, mem_hilbertSubdiff_half_norm_sq_act]; rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [isSequentialFeasStep_iff]
      refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_, rfl⟩
      · split_ifs with hpos
        · refine hilbertSubdiff_posPart_of_mem_act hpos ?_
          rw [activeG2_eq_linearConstraint, hilbertSubdiff_linearConstraint_eq_singleton,
            Set.mem_singleton_iff]
        · exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero (ω (m + 1) i s)
      · fin_cases i <;> simp [z, actSeqTrajZ, actSeqSubsteps, actSeqSubVec, actParStepVec, d, ω]
    · fin_cases j
      · exact ((hz_sm k hk 0).mono (h𝒢_sand k hk 0).2).aestronglyMeasurable
      · exact ((hz_sm k hk 1).mono (h𝒢_sand k hk 1).2).aestronglyMeasurable
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact ((sm_actSeqTrajX α (m + 1)).mono (ℱ.le (m + 1))).aestronglyMeasurable
    · exact ((measurable_of_countable (fun a : Fin 2 ↦ activeG2 a y)).comp
        (hInd_G k hk i).1).aestronglyMeasurable
  have hRates := theorem_seq (P := P) active2_isProblemAssumption hSeqReg (by norm_num) hTraj
    (fun k ↦ by simp [α]) (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨Ω, MeasurableSpace.pi, P, ℱ, 𝒢, sf, x, v, ω, z, d, hP, active2_isProblemAssumption,
    active2_strictly_active.1, active2_strictly_active.2, hReg, hSeqReg, hTraj,
    by norm_num, hRates⟩

end ActiveTrajectoryWitnesses

end Papers.arxiv_1903_02117
