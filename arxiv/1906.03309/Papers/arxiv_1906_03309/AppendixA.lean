module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.MeasureTheory.OptimalTransport.BoundedDensityApprox
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

import Mathlib.MeasureTheory.Measure.Portmanteau

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Appendix A: Closure of Probability Measures with Bounded Densities in `W_p(ℝ^d)`

Formalizes Appendix A (`Theorem 8`, `\label{th:8}`) of Kramkov–Xu (`arXiv:1906.03309`):
for `p ≥ 1` and `ν ∈ 𝒲_p(ℝ^d)`, the `W_p`-closure of the family `𝒬_∞(ν)` of probability
measures having bounded Borel densities with respect to `ν` equals
`𝒮_p(ν) = {μ ∈ 𝒲_p(ℝ^d) | supp μ ⊆ supp ν}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

section GeneralSpace

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]

/-- Family `𝒬_∞(ν)` of probability measures in `𝒲_p(Z)` admitting a bounded nonnegative
measurable density with respect to `ν`. -/
def QInfty (p : ℝ) (ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :
    Set (TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :=
  {μ | ∃ (V : Z → ℝ) (C : ℝ), Measurable V ∧ (∀ z, 0 ≤ V z ∧ V z ≤ C) ∧
    ((μ : ProbabilityMeasure Z) : Measure Z) =
      ((ν : ProbabilityMeasure Z) : Measure Z).withDensity (fun z ↦ ENNReal.ofReal (V z))}

/-- Family `𝒮_p(ν)` of probability measures in `𝒲_p(Z)` whose support is contained in
`supp ν`. -/
def SSpace (p : ℝ) (ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :
    Set (TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :=
  {μ | ((μ : ProbabilityMeasure Z) : Measure Z).support ⊆
    ((ν : ProbabilityMeasure Z) : Measure Z).support}

@[simp] theorem mem_QInfty_iff {p : ℝ} {ν μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z} :
    μ ∈ QInfty p ν ↔
      ∃ (V : Z → ℝ) (C : ℝ), Measurable V ∧ (∀ z, 0 ≤ V z ∧ V z ≤ C) ∧
        ((μ : ProbabilityMeasure Z) : Measure Z) =
          ((ν : ProbabilityMeasure Z) : Measure Z).withDensity
            (fun z ↦ ENNReal.ofReal (V z)) :=
  Iff.rfl

@[simp] theorem mem_SSpace_iff {p : ℝ} {ν μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z} :
    μ ∈ SSpace p ν ↔
      ((μ : ProbabilityMeasure Z) : Measure Z).support ⊆
        ((ν : ProbabilityMeasure Z) : Measure Z).support :=
  Iff.rfl

private theorem support_subset_of_isClosed_of_compl_eq_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} {F : Set α} (hF : IsClosed F) (hnull : μ Fᶜ = 0) :
    μ.support ⊆ F := by
  intro x hx
  by_contra hxF
  exact ((Measure.mem_support_iff_forall x).1 hx Fᶜ
    ((isOpen_compl_iff.2 hF).mem_nhds hxF)).ne' hnull

theorem QInfty_subset_SSpace [SecondCountableTopology Z] {p : ℝ}
    (ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :
    QInfty p ν ⊆ SSpace p ν := by
  rintro μ ⟨V, C, _, _, hdens⟩
  have hac : ((μ : ProbabilityMeasure Z) : Measure Z) ≪
      ((ν : ProbabilityMeasure Z) : Measure Z) := by
    rw [hdens]
    exact withDensity_absolutelyContinuous _ _
  have hnull : ((μ : ProbabilityMeasure Z) : Measure Z)
      ((ν : ProbabilityMeasure Z) : Measure Z).supportᶜ = 0 :=
    hac Measure.measure_compl_support
  exact support_subset_of_isClosed_of_compl_eq_zero Measure.isClosed_support hnull

variable [BorelSpace Z] [SecondCountableTopology Z] [StandardBorelSpace Z]

theorem isClosed_SSpace (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :
    IsClosed (SSpace p ν) := by
  rw [← isSeqClosed_iff_isClosed]
  intro μs μ hmem hlim
  rw [mem_SSpace_iff]
  let ps : ℕ → ProbabilityMeasure Z := fun n ↦ (μs n : ProbabilityMeasure Z)
  let p₀ : ProbabilityMeasure Z := (μ : ProbabilityMeasure Z)
  have hweak : Tendsto ps atTop (𝓝 p₀) :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hlim
  let F : Set Z := ((ν : ProbabilityMeasure Z) : Measure Z).support
  have hF_closed : IsClosed F := Measure.isClosed_support
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hF_closed
  have hseq1 : ∀ n, (ps n : Measure Z) F = 1 := by
    intro n
    have hn : (ps n : Measure Z) Fᶜ = 0 := by
      have hsub : (ps n : Measure Z).support ⊆ F := hmem n
      have hle : (ps n : Measure Z) Fᶜ ≤ (ps n : Measure Z) (ps n : Measure Z).supportᶜ :=
        measure_mono (Set.compl_subset_compl.2 hsub)
      exact le_antisymm (hle.trans_eq Measure.measure_compl_support) bot_le
    have hcompl := measure_compl (μ := (ps n : Measure Z))
      hF_closed.measurableSet (measure_ne_top _ _)
    rw [measure_univ, hn] at hcompl
    have hle1 : (ps n : Measure Z) F ≤ 1 := by
      rw [← measure_univ (μ := (ps n : Measure Z))]
      exact measure_mono (subset_univ _)
    exact le_antisymm hle1 (tsub_eq_zero_iff_le.1 hcompl.symm)
  have h1_le : (1 : ℝ≥0∞) ≤ (p₀ : Measure Z) F := by
    simpa [hseq1] using hlimsup
  have heq1 : (p₀ : Measure Z) F = 1 := by
    have hle1 : (p₀ : Measure Z) F ≤ 1 := by
      rw [← measure_univ (μ := (p₀ : Measure Z))]
      exact measure_mono (subset_univ _)
    exact le_antisymm hle1 h1_le
  have hnull : (p₀ : Measure Z) Fᶜ = 0 := by
    rw [measure_compl hF_closed.measurableSet (measure_ne_top _ _), measure_univ, heq1, tsub_self]
  exact support_subset_of_isClosed_of_compl_eq_zero hF_closed hnull

theorem SSpace_subset_closure_QInfty (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :
    SSpace p ν ⊆ closure (QInfty p ν) := by
  intro μ hμ
  obtain ⟨ηs, V, C, hprops, hlim⟩ :=
    MeasureTheory.exists_seq_boundedDensity_tendsto_wassersteinSpace ν μ hμ
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  exact ⟨V n, C n, (hprops n).1, (hprops n).2.1, (hprops n).2.2⟩

/-- **Theorem 8 (Appendix A, general Polish space version)**:
For `1 ≤ p` and `ν ∈ 𝒲_p(Z)`, the `W_p`-closure of `𝒬_∞(ν)` equals `𝒮_p(ν)`. -/
theorem closure_QInfty_eq_SSpace (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) :
    closure (QInfty p ν) = SSpace p ν :=
  Subset.antisymm
    (closure_minimal (QInfty_subset_SSpace ν) (isClosed_SSpace p ν))
    (SSpace_subset_closure_QInfty p ν)

end GeneralSpace

/-- **Theorem 8 (`\label{th:8}`, Appendix A)**:
For `p ≥ 1` (`[Fact (1 ≤ ENNReal.ofReal p)]`) and `ν ∈ 𝒲_p(ℝ^d)`, the `W_p`-closure of
`𝒬_∞(ν)` equals `𝒮_p(ν) = {μ ∈ 𝒲_p(ℝ^d) | supp μ ⊆ supp ν}`. -/
theorem theorem_8 {d : ℕ} (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (ν : TauCeti.WassersteinSpace (ENNReal.ofReal p) (EuclideanSpace ℝ (Fin d))) :
    closure (QInfty p ν) = SSpace p ν :=
  closure_QInfty_eq_SSpace p ν

end Papers.arxiv_1906_03309
