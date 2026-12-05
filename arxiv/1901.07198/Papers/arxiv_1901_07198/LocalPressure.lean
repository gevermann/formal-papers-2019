module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Sebastián A. Pérez, "A
   formula for the local metric pressure", arXiv:1901.07198, https://arxiv.org/abs/1901.07198v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_07198.Defs
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.BrinKatok
public import PaperLib.Dynamics.ThermodynamicFormalism.VariationalPrinciple
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Invariant Representatives, Lemma 2.1, and Theorem A (`arXiv:1901.07198v1`)

This module formalizes Section 2 and Theorem A of Maria Carvalho & Sebastián A. Pérez,
*A formula for the local metric pressure* (`arXiv:1901.07198v1`):

- Construction of everywhere `f`-invariant Borel local pressure representatives
  `invariantLocalPressure` (in `EReal`) and `invariantLocalPressureReal` (in `ℝ`) via orbit
  infima of upper local entropy and `f`-invariant conditional expectation.
- **Lemma 2.1** in both unconditional extended-real form (holding even when
  `h_μ(f) = ⊤`) and finite-entropy / finite-pressure real-valued form (`lemma_2_1`,
  `lemma_2_1_of_entropy_lt_top`), including genuine real-valued `ε → 0⁺` convergence of `liminf`
  and `limsup` of `(-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n`.
- **Theorem A** under the repaired finiteness hypotheses
  (`localPressure_formula_exists_invariant`,
  `localPressure_formula_exists_invariant_of_pressure_lt_top`,
  `localPressure_formula_exists_invariant_of_coverEntropy_lt_top`).

## Main declarations

- `Papers.arxiv_1901_07198.invariantLocalEntropy`,
  `Papers.arxiv_1901_07198.invariantLocalPressure`,
  `Papers.arxiv_1901_07198.invariantLocalPressureReal`.
- `Papers.arxiv_1901_07198.ae_hasLocalPressure_localPressure_of_integrable`,
  `Papers.arxiv_1901_07198.ae_localPressure_comp_eq_of_integrable`,
  `Papers.arxiv_1901_07198.ergodic_ae_hasLocalPressure_freeEnergy`,
  `Papers.arxiv_1901_07198.lemma_2_1_of_entropy_lt_top`,
  `Papers.arxiv_1901_07198.lemma_2_1`.
- `Papers.arxiv_1901_07198.localPressure_formula_exists_invariant`,
  `Papers.arxiv_1901_07198.localPressure_formula_exists_invariant_of_pressure_lt_top`,
  `Papers.arxiv_1901_07198.localPressure_formula_exists_invariant_of_coverEntropy_lt_top`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1901.07198v1`):
-  (Lemma 2.1, lines 211–236): `ae_hasLocalPressure_localPressure_of_integrable`,
  `ae_localPressure_comp_eq_of_integrable`, `ergodic_ae_hasLocalPressure_freeEnergy`,
  `lemma_2_1_of_entropy_lt_top`, `lemma_2_1`.
-  (Theorem A, lines 135–139): `localPressure_formula_exists_invariant`,
  `localPressure_formula_exists_invariant_of_pressure_lt_top`,
  `localPressure_formula_exists_invariant_of_coverEntropy_lt_top`.

## Formalization Notes

Theorem A (, `arXiv:1901.07198v1` lines 135–139) omits a finite-entropy or
finite-pressure hypothesis (`kolmogorovSinaiEntropy f μ < ⊤` or
`topologicalPressure f φ Set.univ < ⊤`), even though finite pressure is assumed in Section 2
(line 199) and finite topological entropy is assumed in Corollary I (, line 165).
Without finiteness, the local pressure can equal `⊤` everywhere for an ergodic non-atomic
invariant probability measure on a compact metric space and admit no real-valued `μ`-integrable
representative (see `Witnesses.lean` and `README.md#formalization-notes`). Here we prove both the
unconditional
extended-real identities and the repaired `μ`-integrable Theorem A under finite entropy/pressure.
-/

public section

namespace Papers.arxiv_1901_07198

open Dynamics Filter Function MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal EReal Topology

/-! ### Section 1: Everywhere Invariant Borel Representatives -/

section InvariantRepresentative

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Orbit-infimum local entropy `⨅ k : ℕ, brinKatokUpperEntropy μ f (f^[k] x)`, which is
everywhere `f`-invariant when `f` is continuous and `μ`-preserving and agrees `μ`-a.e. with
`brinKatokUpperEntropy μ f`. -/
noncomputable def invariantLocalEntropy (f : X → X) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ⨅ k : ℕ, brinKatokUpperEntropy μ f (f^[k] x)

/-- Definitional unfolding of `invariantLocalEntropy`. -/
lemma invariantLocalEntropy_def (f : X → X) (μ : Measure X) (x : X) :
    invariantLocalEntropy f μ x = ⨅ k : ℕ, brinKatokUpperEntropy μ f (f^[k] x) := by rfl

/-- Everywhere `f`-invariance of `invariantLocalEntropy`. -/
theorem invariantLocalEntropy_comp [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (x : X) :
    invariantLocalEntropy f μ (f x) = invariantLocalEntropy f μ x := by
  rw [invariantLocalEntropy_def, invariantLocalEntropy_def]
  refine le_antisymm (le_iInf fun k ↦ ?_) (le_iInf fun k ↦ ?_)
  · exact (iInf_le (fun j ↦ brinKatokUpperEntropy μ f (f^[j] (f x))) k).trans <| by
      rw [← Function.iterate_succ_apply]
      have hsucc : f^[k + 1] x = f (f^[k] x) := Function.iterate_succ_apply' f k x
      rw [hsucc]
      exact brinKatokUpperEntropy_comp_le hf hmp (f^[k] x)
  · rw [← Function.iterate_succ_apply]
    exact iInf_le (fun j ↦ brinKatokUpperEntropy μ f (f^[j] x)) (k + 1)

/-- Everywhere `f`-invariant Borel local pressure representative in `EReal`:
`invariantLocalEntropy f μ x + μ[φ | MeasurableSpace.invariants f] x`. -/
noncomputable def invariantLocalPressure (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) : EReal :=
  (invariantLocalEntropy f μ x : EReal) + (μ[φ | MeasurableSpace.invariants f] x : EReal)

/-- Definitional unfolding of `invariantLocalPressure`. -/
lemma invariantLocalPressure_def (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    invariantLocalPressure f φ μ x =
      (invariantLocalEntropy f μ x : EReal) + (μ[φ | MeasurableSpace.invariants f] x : EReal) := by
  rfl

/-- Real-valued everywhere `f`-invariant Borel local pressure representative:
`(invariantLocalEntropy f μ x).toReal + μ[φ | MeasurableSpace.invariants f] x`. -/
noncomputable def invariantLocalPressureReal (f : X → X) (φ : X → ℝ) (μ : Measure X)
    (x : X) : ℝ :=
  (invariantLocalEntropy f μ x).toReal + μ[φ | MeasurableSpace.invariants f] x

/-- Definitional unfolding of `invariantLocalPressureReal`. -/
lemma invariantLocalPressureReal_def (f : X → X) (φ : X → ℝ) (μ : Measure X) (x : X) :
    invariantLocalPressureReal f φ μ x =
      (invariantLocalEntropy f μ x).toReal + μ[φ | MeasurableSpace.invariants f] x := by rfl

/-- Everywhere `f`-invariance of `invariantLocalPressure`. -/
theorem invariantLocalPressure_comp [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (φ : X → ℝ) (x : X) :
    invariantLocalPressure f φ μ (f x) = invariantLocalPressure f φ μ x := by
  have hcond : μ[φ | MeasurableSpace.invariants f] (f x) =
      μ[φ | MeasurableSpace.invariants f] x :=
    congrFun (MeasurableSpace.comp_eq_of_measurable_invariants
      stronglyMeasurable_condExp.measurable) x
  rw [invariantLocalPressure_def, invariantLocalEntropy_comp hf hmp x, hcond,
    invariantLocalPressure_def]

/-- Everywhere `f`-invariance of `invariantLocalPressureReal`. -/
theorem invariantLocalPressureReal_comp [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (φ : X → ℝ) (x : X) :
    invariantLocalPressureReal f φ μ (f x) = invariantLocalPressureReal f φ μ x := by
  have hcond : μ[φ | MeasurableSpace.invariants f] (f x) =
      μ[φ | MeasurableSpace.invariants f] x :=
    congrFun (MeasurableSpace.comp_eq_of_measurable_invariants
      stronglyMeasurable_condExp.measurable) x
  rw [invariantLocalPressureReal_def, invariantLocalEntropy_comp hf hmp x, hcond,
    invariantLocalPressureReal_def]

/-- Almost-everywhere equality between `invariantLocalEntropy` and `brinKatokUpperEntropy`. -/
theorem ae_eq_invariantLocalEntropy [SecondCountableTopology X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, invariantLocalEntropy f μ x = brinKatokUpperEntropy μ f x := by
  have hiter : ∀ k : ℕ, ∀ᵐ x ∂μ, brinKatokUpperEntropy μ f (f^[k] x) =
      brinKatokUpperEntropy μ f x := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun _ ↦ rfl
    | succ k ih =>
      have hk1 : ∀ᵐ x ∂μ, brinKatokUpperEntropy μ f (f^[k] (f x)) =
          brinKatokUpperEntropy μ f (f x) :=
        hmp.quasiMeasurePreserving.ae ih
      filter_upwards [hk1, ae_brinKatokUpperEntropy_comp_eq hf hmp] with x h1 h2
      rw [Function.iterate_succ_apply, h1, h2]
  filter_upwards [ae_all_iff.mpr hiter] with x hx
  rw [invariantLocalEntropy_def]
  exact le_antisymm (iInf_le (fun k ↦ brinKatokUpperEntropy μ f (f^[k] x)) 0)
    (le_iInf fun k ↦ (hx k).symm.le)

/-- Measurability of `invariantLocalEntropy` on second-countable Borel spaces. -/
theorem measurable_invariantLocalEntropy [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} [SFinite μ] {f : X → X} (hf : Measurable f) :
    Measurable fun x : X ↦ invariantLocalEntropy f μ x := by
  simp_rw [invariantLocalEntropy_def]
  exact Measurable.iInf fun k ↦ (measurable_brinKatokUpperEntropy hf).comp (hf.iterate k)

/-- Measurability of `invariantLocalPressureReal` on second-countable Borel spaces. -/
theorem measurable_invariantLocalPressureReal [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} [SFinite μ] {f : X → X} (hf : Measurable f) (φ : X → ℝ) :
    Measurable fun x : X ↦ invariantLocalPressureReal f φ μ x := by
  simp_rw [invariantLocalPressureReal_def]
  exact (measurable_invariantLocalEntropy hf).ennreal_toReal.add
    (stronglyMeasurable_condExp.measurable.mono (MeasurableSpace.invariants_le f) le_rfl)

end InvariantRepresentative

/-! ### Section 2: Lemma 2.1 and Theorem A -/

section MainResults

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma integrable_of_continuous_compact {φ : X → ℝ} (hφ : Continuous φ)
    {μ : Measure X} [IsFiniteMeasure μ] : Integrable φ μ := by
  rcases isEmpty_or_nonempty X with hX | _
  · exact Integrable.of_bound hφ.measurable.aestronglyMeasurable 0
      (Eventually.of_forall fun x ↦ isEmptyElim x)
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hφ).isBounded
    exact Integrable.of_bound hφ.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ hM (φ x) (mem_image_of_mem φ (Set.mem_univ x)))

private lemma kolmogorovSinaiEntropy_lt_top_of_topologicalPressure_lt_top {f : X → X}
    (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ) {μ : Measure X} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving f μ μ) (hP : topologicalPressure f φ Set.univ < ⊤) :
    kolmogorovSinaiEntropy f μ < ⊤ := by
  have hne : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h
    have hu := measure_univ (μ := μ); rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu
    exact zero_ne_one hu
  have hle : freeEnergy f φ μ ≤ topologicalPressure f φ Set.univ :=
    freeEnergy_le_topologicalPressure hf hφ hmp
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  rw [freeEnergy_of_kolmogorovSinaiEntropy_eq_top hnot] at hle
  exact hP.not_ge hle

/-- **Unconditional extended-real Lemma 2.1(a)**: on a compact Borel metric space, for continuous
`f`, `f`-invariant Borel probability measure `μ`, and `μ`-integrable `φ`, `localPressure f φ μ x`
is well-defined (`HasLocalPressure`) and equals `h_μ(x, f) + φ̃(x)` `μ`-almost everywhere. -/
theorem ae_hasLocalPressure_localPressure_of_integrable {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (hf : Continuous f) (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, HasLocalPressure f φ μ x (localPressure f φ μ x) ∧
      localPressure f φ μ x =
        (brinKatokUpperEntropy μ f x : EReal) +
          (μ[φ | MeasurableSpace.invariants f] x : EReal) := by
  filter_upwards [ae_brinKatokLowerEntropy_eq_brinKatokUpperEntropy hf hmp,
    hmp.ae_tendsto_birkhoffAverage_condExp hφ] with x hloc hbirk
  have hlow := localLowerPressure_eq_brinKatokLowerEntropy_add_of_tendsto (μ := μ) hbirk
  have hup := localUpperPressure_eq_brinKatokUpperEntropy_add_of_tendsto (μ := μ) hbirk
  rw [hloc] at hlow
  rw [hasLocalPressure_iff, localPressure_def]
  exact ⟨⟨hlow.trans hup.symm, rfl⟩, hup⟩

/-- **Unconditional extended-real Lemma 2.1(b)**: `localPressure f φ μ` is `f`-invariant `μ`-a.e. -/
theorem ae_localPressure_comp_eq_of_integrable {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (hf : Continuous f) (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, localPressure f φ μ (f x) = localPressure f φ μ x := by
  have hae := ae_hasLocalPressure_localPressure_of_integrable hf hmp hφ
  have hcomp_eq : ∀ᵐ x ∂μ, brinKatokUpperEntropy μ f x = invariantLocalEntropy f μ x :=
    (ae_eq_invariantLocalEntropy hf hmp).mono fun _ h ↦ h.symm
  have hae2 : ∀ᵐ x ∂μ, localPressure f φ μ x = invariantLocalPressure f φ μ x := by
    filter_upwards [hae, hcomp_eq] with x hx hinv
    rw [hx.2, hinv, invariantLocalPressure_def]
  filter_upwards [hae2, hmp.quasiMeasurePreserving.ae hae2] with x hx hfx
  rw [hfx, hx, invariantLocalPressure_comp hf hmp φ x]

/-- **Unconditional extended-real Lemma 2.1(d)**: when `μ` is ergodic, `HasLocalPressure` holds
with constant value `freeEnergy f φ μ = h_μ(f) + ∫ φ dμ` `μ`-a.e. (even when `h_μ(f) = ⊤`). -/
theorem ergodic_ae_hasLocalPressure_freeEnergy {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (hf : Continuous f) (hErg : Ergodic f μ) {φ : X → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, HasLocalPressure f φ μ x (freeEnergy f φ μ) := by
  filter_upwards [PaperLib.Ergodic.ae_hasLocalEntropy_kolmogorovSinaiEntropy hf hErg,
    hErg.ae_tendsto_birkhoffAverage_integral hφ] with x hloc hbirk
  have hlow := localLowerPressure_eq_brinKatokLowerEntropy_add_of_tendsto (μ := μ) hbirk
  have hup := localUpperPressure_eq_brinKatokUpperEntropy_add_of_tendsto (μ := μ) hbirk
  rw [hloc.1] at hlow
  rw [hloc.2] at hup
  rw [hasLocalPressure_iff]
  exact ⟨hlow.trans (freeEnergy_def f φ μ).symm, hup.trans (freeEnergy_def f φ μ).symm⟩

/-- **Finite-entropy real Lemma 2.1**: for continuous `f`, `μ`-integrable `φ`,
and an `f`-invariant Borel probability measure `μ` with `kolmogorovSinaiEntropy f μ < ⊤`:
(a) `P_μ(x, f, φ)` is well-defined and finite `μ`-a.e., equal to `h_μ(x, f) + φ̃(x)` (with genuine
real-valued `liminf` and `limsup` scale limits as `ε → 0⁺`);
(b) `x ↦ (localPressure f φ μ x).toReal` is `f`-invariant `μ`-a.e.;
(c) `x ↦ (localPressure f φ μ x).toReal` is `μ`-integrable with integral `h_μ(f) + ∫ φ dμ`;
(d) if `μ` is ergodic, `(localPressure f φ μ x).toReal = h_μ(f) + ∫ φ dμ` `μ`-a.e. -/
theorem lemma_2_1_of_entropy_lt_top {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) {φ : X → ℝ} (hφ_int : Integrable φ μ)
    (hks_fin : kolmogorovSinaiEntropy f μ < ⊤) :
    (∀ᵐ x ∂μ, HasLocalPressure f φ μ x (((localPressure f φ μ x).toReal : ℝ) : EReal) ∧
        (localPressure f φ μ x).toReal =
          (brinKatokUpperEntropy μ f x).toReal + μ[φ | MeasurableSpace.invariants f] x ∧
        Tendsto (fun ε : ℝ ↦
          liminf (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (localPressure f φ μ x).toReal) ∧
        Tendsto (fun ε : ℝ ↦
          limsup (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (localPressure f φ μ x).toReal)) ∧
      (∀ᵐ x ∂μ, (localPressure f φ μ (f x)).toReal = (localPressure f φ μ x).toReal) ∧
      Integrable (fun x ↦ (localPressure f φ μ x).toReal) μ ∧
      (∫ x, (localPressure f φ μ x).toReal ∂μ =
        (kolmogorovSinaiEntropy f μ).toReal + ∫ x, φ x ∂μ) ∧
      (Ergodic f μ → ∀ᵐ x ∂μ,
        (localPressure f φ μ x).toReal = (kolmogorovSinaiEntropy f μ).toReal + ∫ x, φ x ∂μ) := by
  have hae_pos : ∀ᵐ x ∂μ, ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε) :=
    ae_pos_measure_bowenBall hf
  have hae_fin : ∀ᵐ x ∂μ,
      HasLocalPressure f φ μ x (((localPressure f φ μ x).toReal : ℝ) : EReal) ∧
        (localPressure f φ μ x).toReal =
          (brinKatokUpperEntropy μ f x).toReal + μ[φ | MeasurableSpace.invariants f] x ∧
        Tendsto (fun ε : ℝ ↦
          liminf (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (localPressure f φ μ x).toReal) ∧
        Tendsto (fun ε : ℝ ↦
          limsup (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (localPressure f φ μ x).toReal) := by
    filter_upwards [ae_hasLocalPressure_localPressure_of_integrable hf hmp hφ_int,
      ae_lt_top_brinKatokUpperEntropy hf hmp hks_fin, hae_pos] with x ⟨hloc, heq⟩ hx_lt hpos
    have hcoe : (brinKatokUpperEntropy μ f x : EReal) =
        ((brinKatokUpperEntropy μ f x).toReal : EReal) := by
      rw [← ENNReal.ofReal_toReal hx_lt.ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx_lt.ne]
    have hP_coe : localPressure f φ μ x =
        (((brinKatokUpperEntropy μ f x).toReal + μ[φ | MeasurableSpace.invariants f] x : ℝ) :
          EReal) := by
      rw [heq, hcoe, EReal.coe_add]
    have htoReal : (localPressure f φ μ x).toReal =
        (brinKatokUpperEntropy μ f x).toReal + μ[φ | MeasurableSpace.invariants f] x := by
      rw [hP_coe, EReal.toReal_coe]
    have hloc_real : HasLocalPressure f φ μ x (((localPressure f φ μ x).toReal : ℝ) : EReal) := by
      rwa [htoReal, ← hP_coe]
    exact ⟨hloc_real, htoReal,
      (hloc_real.tendsto_liminf_neg_log_add_birkhoffSum_div hpos).2,
      hloc_real.tendsto_limsup_neg_log_add_birkhoffSum_div hpos⟩
  have hae_inv : ∀ᵐ x ∂μ, (localPressure f φ μ (f x)).toReal = (localPressure f φ μ x).toReal :=
    (ae_localPressure_comp_eq_of_integrable hf hmp hφ_int).mono fun _ h ↦ congrArg EReal.toReal h
  have hsum_int : Integrable (fun x ↦ (brinKatokUpperEntropy μ f x).toReal +
      μ[φ | MeasurableSpace.invariants f] x) μ :=
    (integrable_toReal_brinKatokUpperEntropy hf hmp hks_fin).add integrable_condExp
  have hint : Integrable (fun x ↦ (localPressure f φ μ x).toReal) μ :=
    hsum_int.congr (hae_fin.mono fun _ h ↦ h.2.1.symm)
  have hint_eq : ∫ x, (localPressure f φ μ x).toReal ∂μ =
      (kolmogorovSinaiEntropy f μ).toReal + ∫ x, φ x ∂μ := by
    rw [integral_congr_ae (hae_fin.mono fun _ h ↦ h.2.1),
      integral_add (integrable_toReal_brinKatokUpperEntropy hf hmp hks_fin) integrable_condExp,
      integral_toReal_brinKatokUpperEntropy_eq_toReal_kolmogorovSinaiEntropy hf hmp hks_fin,
      integral_condExp (MeasurableSpace.invariants_le f)]
  refine ⟨hae_fin, hae_inv, hint, hint_eq, fun hErg ↦ ?_⟩
  filter_upwards [ergodic_ae_hasLocalPressure_freeEnergy hf hErg hφ_int] with x hx
  rw [hasLocalPressure_iff] at hx
  rw [localPressure_def, hx.2, freeEnergy_eq_coe_measureFreeEnergy hks_fin.ne, EReal.toReal_coe,
    measureFreeEnergy_def]

/-- **Lemma 2.1**: under Section 2's standing hypothesis
`topologicalPressure f φ Set.univ < ⊤` (`main.tex` line 199) for continuous `f` and `φ` on a
compact Borel metric space and an `f`-invariant Borel probability measure `μ`, the local pressure
`P_μ(x, f, φ)` is well-defined and finite `μ`-a.e., `f`-invariant `μ`-a.e., `μ`-integrable with
integral `h_μ(f) + ∫ φ dμ`, and constant equal to `h_μ(f) + ∫ φ dμ` `μ`-a.e. when `μ` is ergodic. -/
theorem lemma_2_1 {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) {φ : X → ℝ} (hφ : Continuous φ)
    (hP_fin : topologicalPressure f φ Set.univ < ⊤) :
    (∀ᵐ x ∂μ, HasLocalPressure f φ μ x (((localPressure f φ μ x).toReal : ℝ) : EReal) ∧
        (localPressure f φ μ x).toReal =
          (brinKatokUpperEntropy μ f x).toReal + μ[φ | MeasurableSpace.invariants f] x ∧
        Tendsto (fun ε : ℝ ↦
          liminf (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (localPressure f φ μ x).toReal) ∧
        Tendsto (fun ε : ℝ ↦
          limsup (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (localPressure f φ μ x).toReal)) ∧
      (∀ᵐ x ∂μ, (localPressure f φ μ (f x)).toReal = (localPressure f φ μ x).toReal) ∧
      Integrable (fun x ↦ (localPressure f φ μ x).toReal) μ ∧
      (∫ x, (localPressure f φ μ x).toReal ∂μ =
        (kolmogorovSinaiEntropy f μ).toReal + ∫ x, φ x ∂μ) ∧
      (Ergodic f μ → ∀ᵐ x ∂μ,
        (localPressure f φ μ x).toReal = (kolmogorovSinaiEntropy f μ).toReal + ∫ x, φ x ∂μ) :=
  lemma_2_1_of_entropy_lt_top hf hmp (integrable_of_continuous_compact hφ)
    (kolmogorovSinaiEntropy_lt_top_of_topologicalPressure_lt_top hf hφ hmp hP_fin)

/-- **Theorem A (, sharp finite-entropy version)**: on a compact Borel metric
space, for continuous `f`, continuous `φ`, and an `f`-invariant Borel probability measure `μ` with
`kolmogorovSinaiEntropy f μ < ⊤` (without needing non-atomicity), there exists a `μ`-integrable,
everywhere `f`-invariant Borel map `P : X → ℝ` such that `P x` equals the local pressure
`P_μ(x, f, φ)` `μ`-a.e. (including genuine real-valued `liminf`/`limsup` scale limits as
`ε → 0⁺`), `∫ x, P x ∂μ = measureFreeEnergy f φ μ`, and if `μ` is ergodic then
`P x = measureFreeEnergy f φ μ` `μ`-a.e. -/
theorem localPressure_formula_exists_invariant {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (hf : Continuous f) (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : Continuous φ) (hks_fin : kolmogorovSinaiEntropy f μ < ⊤) :
    ∃ P : X → ℝ, Measurable P ∧ Integrable P μ ∧ (∀ x : X, P (f x) = P x) ∧
      (∀ᵐ x ∂μ, HasLocalPressure f φ μ x (P x : EReal) ∧
        Tendsto (fun ε : ℝ ↦
          liminf (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (P x)) ∧
        Tendsto (fun ε : ℝ ↦
          limsup (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (P x))) ∧
      (∫ x, P x ∂μ = measureFreeEnergy f φ μ) ∧
      (Ergodic f μ → ∀ᵐ x ∂μ, P x = measureFreeEnergy f φ μ) := by
  have hφ_int : Integrable φ μ := integrable_of_continuous_compact hφ
  let P : X → ℝ := invariantLocalPressureReal f φ μ
  have hmeas : Measurable P := measurable_invariantLocalPressureReal hf.measurable φ
  have hae_ent : ∀ᵐ x ∂μ, invariantLocalEntropy f μ x = brinKatokUpperEntropy μ f x :=
    ae_eq_invariantLocalEntropy hf hmp
  have hae_eq : ∀ᵐ x ∂μ, P x =
      (brinKatokUpperEntropy μ f x).toReal + μ[φ | MeasurableSpace.invariants f] x :=
    hae_ent.mono fun x hx ↦ by dsimp [P]; rw [invariantLocalPressureReal_def, hx]
  have hint : Integrable P μ :=
    ((integrable_toReal_brinKatokUpperEntropy hf hmp hks_fin).add integrable_condExp).congr
      (hae_eq.mono fun _ h ↦ h.symm)
  have hinv : ∀ x : X, P (f x) = P x := invariantLocalPressureReal_comp hf hmp φ
  have hae_loc : ∀ᵐ x ∂μ, HasLocalPressure f φ μ x (P x : EReal) ∧
      Tendsto (fun ε : ℝ ↦
        liminf (fun n : ℕ ↦
          (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
        (𝓝[>] 0) (𝓝 (P x)) ∧
      Tendsto (fun ε : ℝ ↦
        limsup (fun n : ℕ ↦
          (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
        (𝓝[>] 0) (𝓝 (P x)) := by
    filter_upwards [ae_hasLocalPressure_localPressure_of_integrable hf hmp hφ_int,
      ae_lt_top_brinKatokUpperEntropy hf hmp hks_fin, hae_eq,
      ae_pos_measure_bowenBall hf] with x ⟨hloc, heq⟩ hx_lt hxP hpos
    have hcoe : (brinKatokUpperEntropy μ f x : EReal) =
        ((brinKatokUpperEntropy μ f x).toReal : EReal) := by
      rw [← ENNReal.ofReal_toReal hx_lt.ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx_lt.ne]
    have hP_coe : localPressure f φ μ x = (P x : EReal) := by
      rw [heq, hcoe, ← EReal.coe_add, hxP]
    have hloc_P : HasLocalPressure f φ μ x (P x : EReal) := hP_coe ▸ hloc
    exact ⟨hloc_P, (hloc_P.tendsto_liminf_neg_log_add_birkhoffSum_div hpos).2,
      hloc_P.tendsto_limsup_neg_log_add_birkhoffSum_div hpos⟩
  have hint_eq : ∫ x, P x ∂μ = measureFreeEnergy f φ μ := by
    rw [integral_congr_ae hae_eq,
      integral_add (integrable_toReal_brinKatokUpperEntropy hf hmp hks_fin) integrable_condExp,
      integral_toReal_brinKatokUpperEntropy_eq_toReal_kolmogorovSinaiEntropy hf hmp hks_fin,
      integral_condExp (MeasurableSpace.invariants_le f), measureFreeEnergy_def]
  refine ⟨P, hmeas, hint, hinv, hae_loc, hint_eq, fun hErg ↦ ?_⟩
  filter_upwards [hae_loc, ergodic_ae_hasLocalPressure_freeEnergy hf hErg hφ_int] with x h1 h2
  rw [hasLocalPressure_iff] at h1 h2
  have heq : (P x : EReal) = freeEnergy f φ μ := h1.1.2.symm.trans h2.2
  rw [freeEnergy_eq_coe_measureFreeEnergy hks_fin.ne, EReal.coe_eq_coe_iff] at heq
  exact heq

/-- **Theorem A (, finite-pressure version)**: specialization of
`localPressure_formula_exists_invariant` under Section 2's standing hypothesis
`topologicalPressure f φ Set.univ < ⊤` (`main.tex` line 199). -/
theorem localPressure_formula_exists_invariant_of_pressure_lt_top {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    {φ : X → ℝ} (hφ : Continuous φ) (hP_fin : topologicalPressure f φ Set.univ < ⊤) :
    ∃ P : X → ℝ, Measurable P ∧ Integrable P μ ∧ (∀ x : X, P (f x) = P x) ∧
      (∀ᵐ x ∂μ, HasLocalPressure f φ μ x (P x : EReal) ∧
        Tendsto (fun ε : ℝ ↦
          liminf (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (P x)) ∧
        Tendsto (fun ε : ℝ ↦
          limsup (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (P x))) ∧
      (∫ x, P x ∂μ = measureFreeEnergy f φ μ) ∧
      (Ergodic f μ → ∀ᵐ x ∂μ, P x = measureFreeEnergy f φ μ) :=
  localPressure_formula_exists_invariant hf hmp hφ
    (kolmogorovSinaiEntropy_lt_top_of_topologicalPressure_lt_top hf hφ hmp hP_fin)

/-- **Theorem A (, finite-topological-entropy version)**:
specialization of `localPressure_formula_exists_invariant` under `coverEntropy f Set.univ < ⊤`
(generalizing the source statement by dropping non-atomicity). -/
theorem localPressure_formula_exists_invariant_of_coverEntropy_lt_top {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) {φ : X → ℝ} (hφ : Continuous φ)
    (hent : coverEntropy f (Set.univ : Set X) < ⊤) :
    ∃ P : X → ℝ, Measurable P ∧ Integrable P μ ∧ (∀ x : X, P (f x) = P x) ∧
      (∀ᵐ x ∂μ, HasLocalPressure f φ μ x (P x : EReal) ∧
        Tendsto (fun ε : ℝ ↦
          liminf (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (P x)) ∧
        Tendsto (fun ε : ℝ ↦
          limsup (fun n : ℕ ↦
            (-Real.log (μ.real (bowenBall f n x ε)) + birkhoffSum f φ n x) / (n : ℝ)) atTop)
          (𝓝[>] 0) (𝓝 (P x))) ∧
      (∫ x, P x ∂μ = measureFreeEnergy f φ μ) ∧
      (Ergodic f μ → ∀ᵐ x ∂μ, P x = measureFreeEnergy f φ μ) := by
  rcases isEmpty_or_nonempty X with hX | _
  · have hu := measure_univ (μ := μ); rw [Set.univ_eq_empty_iff.mpr hX, measure_empty] at hu
    exact absurd hu zero_ne_one
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hφ).isBounded
    have hP_fin : topologicalPressure f φ Set.univ < ⊤ :=
      (topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _) hent fun x _ ↦ by
        simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (Set.mem_univ x))).lt_top
    exact localPressure_formula_exists_invariant_of_pressure_lt_top hf hmp hφ hP_fin

end MainResults

end Papers.arxiv_1901_07198
