module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Rodríguez-Gálvez, Ragnar Thobaben,
   Mikael Skoglund, "The Convex Information Bottleneck Lagrangian", arXiv:1911.11000 (v2),
   https://arxiv.org/abs/1911.11000, DOI: https://doi.org/10.3390/e22010098. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.Kernel.RadonNikodym
public import Papers.arxiv_1911_11000.Defs

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# The Information Bottleneck in Supervised Learning

Formalization of Section 2 (`sec:ib_supervised_learning`) and Appendix A (`app:min_jce`) of
`arXiv:1911.11000v2`:

1. **Expected cost, empirical cost, and generalization gap** (Definitions 5–6): `expectedCost`,
   `empiricalCost`, `generalizationGap`, linearity, and $J = \hat{J} + \mathrm{gen}$.
2. **General measure-theoretic predictive marginalization, cross-entropy cost, and Proposition 1**
   (Section 2.1, Definition 7, Proposition 1, Appendix A including Footnote 2 differential entropy):
   `predictiveKernel`, standard-Borel disintegration (`ibTYMeasure`, `ibTMarginal`,
   `ibPosteriorKernel`), `refEntropy`, `refCrossEntropy`, `kernelRnDeriv`,
   `kernelInstCrossEntropyCost`, `kernelRepCrossEntropyCost`, discrete-target classification
   `discreteTargetCrossEntropyCost` on arbitrary continuous `(α, T.Rep)`, exact KL decomposition
   $J_{\mathrm{CE}}(p_{(X,Y)}; \theta) = H_{\nu_Y}(Y) - I(T; Y) +
   \int D_{\mathrm{KL}}(q_{Y \mid T = t} \Vert q_{\hat{Y} \mid T = t})\,dq_T(t)$, lower bound
   $H_{\nu_Y}(Y) - J_{\mathrm{CE}}(p_{(X,Y)}; \theta) \le I(T; Y)$ with a.e. posterior equality
   characterization, Bayes-optimal attainment at `ibPosteriorKernel`, and `FinitePMFSpecialization`.
3. **Nuisance variables and Achille–Soatto DPI bounds** (Definition 8): `IsNuisance`, independence
   equivalence, $I_P(\Xi; T) \le I_P(X; T)$, and $I_P(\Xi; T) + I_P(T; Y) \le I_P(X; T)$.

## Main declarations & source correspondence (`main.tex`)

* Section 2.1 (L162–163, `def:cost_function`, `def:generalization_gap`): `predictiveKernel`,
  `predictiveKernel_apply'`, `expectedCost`, `empiricalCost`, `generalizationGap`,
  `expectedCost_eq_empiricalCost_add_generalizationGap`.
* Section 2.2 & Appendix A (`def:cross_entropy_cost`, `prop:min_jce_max_ity`, `app:min_jce`,
  Footnote 2 L451): `ibTYMeasure`, `ibTMarginal`, `ibPosteriorKernel`,
  `klDiv_ibTYMeasure_compProd_eq_lintegral`, `mutualInfoRV_ibT_ibY_eq_lintegral_klDiv`,
  `refEntropy`, `refCrossEntropy`, `kernelRnDeriv`, `kernelInstCrossEntropyCost`,
  `kernelRepCrossEntropyCost`, `kernelRepCrossEntropyCost_eq_refEntropy_sub_ibRelevance_add_klDiv`,
  `refEntropy_sub_kernelRepCrossEntropyCost_le_ibRelevance`,
  `refEntropy_sub_kernelRepCrossEntropyCost_eq_ibRelevance_iff`,
  `kernelRepCrossEntropyCost_ibPosteriorKernel`, `discreteInstCrossEntropyCost`,
  `discreteTargetCrossEntropyCost`,
  `shannonEntropy_sub_discreteTargetCrossEntropyCost_le_ibRelevance`,
  `predictivePMF`, `repJointPMF`, `repMarginalPMF`, `repPosteriorPMF`, `instRepCrossEntropyCost`,
  `repCrossEntropyCost`, `entropy_sub_repCrossEntropyCost_le_mutualInfo`, `bayesOptimalDecoder`.
* Section 2.2 (`def:nuisance` & L220) & non-vacuity: `IsNuisance`, `isNuisance_iff_indepFun`,
  `mutualInfoRV_nuisance_le_of_condIndepFun`, `mutualInfoRV_nuisance_add_le_of_condIndepFun`,
  `exists_real_discreteTargetCrossEntropyCost_strict_and_eq`,
  `exists_bool_repCrossEntropyCost_strict_and_eq`.

## Formalization notes

In `main.tex` L202 (`def:cross_entropy_cost`, `arXiv:1911.11000v2`), the displayed formula for
$\mathscr{j}_{\mathrm{CE}}$ omits $\log$; Appendix A L447 (`eq:prop1_kldiv_pos`) uses
$-\log q_{\hat{Y} \mid T = t}(y \mid t; \theta)$, adopted here. See `README.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_1911_11000

/-! ### Cost functions and generalization gap (Definitions 5 and 6) -/

section EmpiricalCost
variable {α β : Type*}
/-- **Definition 5, Part 2 (`def:cost_function`)**: empirical cost
$\hat{J}(\mathcal{D}_n; \theta) = \frac{1}{n} \sum_{i=1}^n \mathscr{j}(x_i, y_i; \theta)$ of an
instantaneous cost function `j : α × β → ℝ` over a dataset `D : Fin n → α × β`. -/
def empiricalCost {n : ℕ} (D : Fin n → α × β) (j : α × β → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, j (D i)
lemma empiricalCost_def {n : ℕ} (D : Fin n → α × β) (j : α × β → ℝ) :
    empiricalCost D j = (n : ℝ)⁻¹ * ∑ i : Fin n, j (D i) := rfl
@[simp] theorem empiricalCost_zero {n : ℕ} (D : Fin n → α × β) : empiricalCost D 0 = 0 := by
  simp [empiricalCost_def]
/-- On a nonempty dataset (`n ≠ 0`), the empirical cost of a constant loss `c` equals `c`. -/
theorem empiricalCost_const {n : ℕ} (hn : n ≠ 0) (D : Fin n → α × β) (c : ℝ) :
    empiricalCost D (fun _ ↦ c) = c := by
  rw [empiricalCost_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
/-- Additivity of `empiricalCost` with respect to the instantaneous loss `j`. -/
theorem empiricalCost_add {n : ℕ} (D : Fin n → α × β) (j₁ j₂ : α × β → ℝ) :
    empiricalCost D (j₁ + j₂) = empiricalCost D j₁ + empiricalCost D j₂ := by
  simp only [empiricalCost_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]
/-- Scalar homogeneity of `empiricalCost` with respect to the instantaneous loss `j`. -/
theorem empiricalCost_smul {n : ℕ} (D : Fin n → α × β) (c : ℝ) (j : α × β → ℝ) :
    empiricalCost D (c • j) = c * empiricalCost D j := by
  simp only [empiricalCost_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
end EmpiricalCost

section CostAndGeneralization
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
/-- **Definition 5, Part 1 (`def:cost_function`)**: expected cost
$J(p_{(X,Y)}; \theta) = \mathbb{E}_{(x,y) \sim p_{(X,Y)}}[\mathscr{j}(x, y; \theta)]$ of an
instantaneous cost function `j : α × β → ℝ` under a joint distribution `ρ : Measure (α × β)`. -/
def expectedCost (ρ : Measure (α × β)) (j : α × β → ℝ) : ℝ := ∫ p, j p ∂ρ
lemma expectedCost_def (ρ : Measure (α × β)) (j : α × β → ℝ) :
    expectedCost ρ j = ∫ p, j p ∂ρ := rfl
@[simp] theorem expectedCost_zero (ρ : Measure (α × β)) : expectedCost ρ 0 = 0 := by
  simp [expectedCost_def]
@[simp] theorem expectedCost_const (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (c : ℝ) :
    expectedCost ρ (fun _ ↦ c) = c := by simp [expectedCost_def]
/-- Additivity of `expectedCost` on `ρ`-integrable instantaneous cost functions. -/
theorem expectedCost_add (ρ : Measure (α × β)) {j₁ j₂ : α × β → ℝ}
    (hj₁ : Integrable j₁ ρ) (hj₂ : Integrable j₂ ρ) :
    expectedCost ρ (j₁ + j₂) = expectedCost ρ j₁ + expectedCost ρ j₂ := integral_add hj₁ hj₂
/-- Scalar homogeneity of `expectedCost`. -/
theorem expectedCost_smul (ρ : Measure (α × β)) (c : ℝ) (j : α × β → ℝ) :
    expectedCost ρ (c • j) = c * expectedCost ρ j := integral_smul c j
/-- **Definition 6 (`def:generalization_gap`)**: generalization gap
$\mathrm{gen}(\mathcal{D}_n; \theta) = J(p_{(X,Y)}; \theta) - \hat{J}(\mathcal{D}_n; \theta)$
between the expected cost under `ρ` and the empirical cost on `D`. -/
def generalizationGap (ρ : Measure (α × β)) {n : ℕ} (D : Fin n → α × β) (j : α × β → ℝ) : ℝ :=
  expectedCost ρ j - empiricalCost D j
lemma generalizationGap_def (ρ : Measure (α × β)) {n : ℕ} (D : Fin n → α × β) (j : α × β → ℝ) :
    generalizationGap ρ D j = expectedCost ρ j - empiricalCost D j := rfl
/-- Decomposition $J = \hat{J} + \mathrm{gen}$ (`def:generalization_gap`). -/
theorem expectedCost_eq_empiricalCost_add_generalizationGap (ρ : Measure (α × β)) {n : ℕ}
    (D : Fin n → α × β) (j : α × β → ℝ) :
    expectedCost ρ j = empiricalCost D j + generalizationGap ρ D j := by
  rw [generalizationGap_def]; ring
@[simp] theorem generalizationGap_zero (ρ : Measure (α × β)) {n : ℕ} (D : Fin n → α × β) :
    generalizationGap ρ D 0 = 0 := by simp [generalizationGap_def]
/-- For a probability measure `ρ` and `n ≠ 0`, constant losses incur zero generalization gap. -/
theorem generalizationGap_const (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {n : ℕ}
    (hn : n ≠ 0) (D : Fin n → α × β) (c : ℝ) :
    generalizationGap ρ D (fun _ ↦ c) = 0 := by
  rw [generalizationGap_def, expectedCost_const, empiricalCost_const hn, sub_self]
/-- Additivity of `generalizationGap` on `ρ`-integrable cost functions. -/
theorem generalizationGap_add (ρ : Measure (α × β)) {n : ℕ} (D : Fin n → α × β)
    {j₁ j₂ : α × β → ℝ} (hj₁ : Integrable j₁ ρ) (hj₂ : Integrable j₂ ρ) :
    generalizationGap ρ D (j₁ + j₂) = generalizationGap ρ D j₁ + generalizationGap ρ D j₂ := by
  rw [generalizationGap_def, expectedCost_add ρ hj₁ hj₂, empiricalCost_add,
    generalizationGap_def, generalizationGap_def]; ring
/-- Scalar homogeneity of `generalizationGap`. -/
theorem generalizationGap_smul (ρ : Measure (α × β)) {n : ℕ} (D : Fin n → α × β)
    (c : ℝ) (j : α × β → ℝ) :
    generalizationGap ρ D (c • j) = c * generalizationGap ρ D j := by
  rw [generalizationGap_def, expectedCost_smul, empiricalCost_smul, generalizationGap_def]; ring
end CostAndGeneralization

/-! ### General kernel predictive marginalization and posterior disintegration (Section 2) -/

section PredictiveAndPosteriorKernels
universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- **Predictive conditional distribution (`sec:ib_supervised_learning`, L162–163)**:
$q_{\hat{Y} \mid X} = \mathbb{E}_{t \sim q_{T \mid X}}[q_{\hat{Y} \mid T = t}]$ obtained by
composing `T : MarkovEncoder.{u, v} α` with decoder `qYhat : Kernel T.Rep β`. -/
def predictiveKernel (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) : Kernel α β :=
  qYhat ∘ₖ T.kernel
lemma predictiveKernel_def (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) :
    predictiveKernel T qYhat = qYhat ∘ₖ T.kernel := rfl
instance instIsMarkovKernelPredictiveKernel (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β)
    [IsMarkovKernel qYhat] : IsMarkovKernel (predictiveKernel T qYhat) := by
  rw [predictiveKernel_def]; infer_instance

/-- Measure-level evaluation `(predictiveKernel T qYhat) x = (T.kernel x).bind qYhat`. -/
theorem predictiveKernel_apply (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) (x : α) :
    predictiveKernel T qYhat x = (T.kernel x).bind qYhat := Kernel.comp_apply qYhat T.kernel x

/-- Pointwise set-evaluation marginalization (`sec:ib_supervised_learning`, L162–163). -/
theorem predictiveKernel_apply' (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) (x : α)
    {s : Set β} (hs : MeasurableSet s) :
    predictiveKernel T qYhat x s = ∫⁻ t, qYhat t s ∂(T.kernel x) :=
  Kernel.comp_apply' qYhat T.kernel x hs

/-- Joint measure of $(T, Y)$ on `T.Rep × β` induced by `ρ` and encoder `T`. -/
def ibTYMeasure (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : Measure (T.Rep × β) :=
  (ibJointMeasure ρ T).map (fun ω ↦ (ibT T ω, ibY T ω))
lemma ibTYMeasure_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    ibTYMeasure ρ T = (ibJointMeasure ρ T).map (fun ω ↦ (ibT T ω, ibY T ω)) := rfl
instance instIsFiniteMeasureIbTYMeasure (ρ : Measure (α × β)) [IsFiniteMeasure ρ]
    (T : MarkovEncoder.{u, v} α) : IsFiniteMeasure (ibTYMeasure ρ T) := by
  rw [ibTYMeasure_def, ibJointMeasure_def]; infer_instance
instance instIsProbabilityMeasureIbTYMeasure (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) : IsProbabilityMeasure (ibTYMeasure ρ T) :=
  ⟨by rw [ibTYMeasure_def, Measure.map_apply ((measurable_ibT T).prodMk (measurable_ibY T)) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Marginal representation distribution $q_T$ of $T$ on `T.Rep`. -/
def ibTMarginal (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : Measure T.Rep :=
  (ibTYMeasure ρ T).fst
lemma ibTMarginal_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    ibTMarginal ρ T = (ibTYMeasure ρ T).fst := rfl
instance instIsFiniteMeasureIbTMarginal (ρ : Measure (α × β)) [IsFiniteMeasure ρ]
    (T : MarkovEncoder.{u, v} α) : IsFiniteMeasure (ibTMarginal ρ T) := by
  rw [ibTMarginal_def]; infer_instance
instance instIsProbabilityMeasureIbTMarginal (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) : IsProbabilityMeasure (ibTMarginal ρ T) := by
  rw [ibTMarginal_def]; infer_instance
@[simp] theorem fst_ibTYMeasure (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    (ibTYMeasure ρ T).fst = ibTMarginal ρ T := rfl
@[simp] theorem snd_ibTYMeasure (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) : (ibTYMeasure ρ T).snd = ρ.snd := by
  rw [ibTYMeasure_def, Measure.snd,
    Measure.map_map measurable_snd ((measurable_ibT T).prodMk (measurable_ibY T)),
    show Prod.snd ∘ (fun ω : (α × β) × T.Rep ↦ (ibT T ω, ibY T ω)) = Prod.snd ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_snd measurable_fst]
  change (ibJointMeasure ρ T).fst.snd = ρ.snd; rw [fst_ibJointMeasure]
@[simp] theorem mutualInfo_ibTYMeasure (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    mutualInfo (ibTYMeasure ρ T) = mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) := by
  rw [mutualInfoRV_def, ibTYMeasure_def]

/-- Posterior Markov kernel $q_{Y \mid T}$ on a standard Borel target space `β`. -/
def ibPosteriorKernel [StandardBorelSpace β] [Nonempty β] (ρ : Measure (α × β))
    [IsFiniteMeasure ρ] (T : MarkovEncoder.{u, v} α) : Kernel T.Rep β :=
  (ibTYMeasure ρ T).condKernel
lemma ibPosteriorKernel_def [StandardBorelSpace β] [Nonempty β] (ρ : Measure (α × β))
    [IsFiniteMeasure ρ] (T : MarkovEncoder.{u, v} α) :
    ibPosteriorKernel ρ T = (ibTYMeasure ρ T).condKernel := rfl
instance instIsMarkovKernelIbPosteriorKernel [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (T : MarkovEncoder.{u, v} α) :
    IsMarkovKernel (ibPosteriorKernel ρ T) := by rw [ibPosteriorKernel_def]; infer_instance
@[simp] theorem compProd_ibTMarginal_ibPosteriorKernel [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (T : MarkovEncoder.{u, v} α) :
    ibTMarginal ρ T ⊗ₘ ibPosteriorKernel ρ T = ibTYMeasure ρ T := by
  rw [ibTMarginal_def, ibPosteriorKernel_def]; exact (ibTYMeasure ρ T).disintegrate _

/-- **Measure-level KL chain decomposition**: `klDiv (ibTYMeasure ρ T) (ibTMarginal ρ T ⊗ₘ qYhat)`
equals $\int D_{\mathrm{KL}}(q_{Y \mid T = t} \Vert q_{\hat{Y} \mid T = t})\, d q_T(t)$. -/
theorem klDiv_ibTYMeasure_compProd_eq_lintegral [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (T : MarkovEncoder.{u, v} α)
    (qYhat : Kernel T.Rep β) [IsFiniteKernel qYhat] :
    klDiv (ibTYMeasure ρ T) (ibTMarginal ρ T ⊗ₘ qYhat) =
      ∫⁻ t, klDiv (ibPosteriorKernel ρ T t) (qYhat t) ∂(ibTMarginal ρ T) := by
  rw [← compProd_ibTMarginal_ibPosteriorKernel, TauCeti.klDiv_compProd_right]

/-- Posterior KL representation $I(T; Y) = \int D_{\mathrm{KL}}(q_{Y \mid T = t} \Vert p_Y)\,dq_T$.
-/
theorem mutualInfoRV_ibT_ibY_eq_lintegral_klDiv [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (T : MarkovEncoder.{u, v} α) :
    mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) =
      ∫⁻ t, klDiv (ibPosteriorKernel ρ T t) ρ.snd ∂(ibTMarginal ρ T) := by
  rw [← mutualInfo_ibTYMeasure, mutualInfo_def, fst_ibTYMeasure, snd_ibTYMeasure,
    ← Measure.compProd_const, klDiv_ibTYMeasure_compProd_eq_lintegral]; rfl

/-- Measure-level golden formula $D_{\mathrm{KL}}(P_{TY} \Vert q_T \otimes \nu) = I(T; Y) +
D_{\mathrm{KL}}(p_Y \Vert \nu)$. -/
theorem klDiv_ibTYMeasure_fst_prod_eq_mutualInfo_add (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) (ν : Measure β) [IsProbabilityMeasure ν] :
    klDiv (ibTYMeasure ρ T) ((ibTMarginal ρ T).prod ν) =
      mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) + klDiv ρ.snd ν := by
  simpa only [fst_ibTYMeasure, snd_ibTYMeasure, mutualInfo_ibTYMeasure] using
    klDiv_fst_prod_eq_mutualInfo_add (ibTYMeasure ρ T) ν
end PredictiveAndPosteriorKernels

/-! ### General measure-theoretic cross-entropy cost and Proposition 1 (Definition 7, Appendix A) -/

section GeneralCrossEntropyAndProp1
universe u v

/-- **Differential / discrete reference-measure entropy (`app:min_jce`, Footnote 2 L451)**:
$H_{\nu_Y}(\mu) = -\int \log\bigl(\frac{d\mu}{d\nu_Y}(y)\bigr)\, d\mu(y)$. -/
def refEntropy {β : Type*} [MeasurableSpace β] (νY : Measure β) (μ : Measure β) : ℝ :=
  - ∫ y, Real.log ((μ.rnDeriv νY y).toReal) ∂μ
lemma refEntropy_def {β : Type*} [MeasurableSpace β] (νY : Measure β) (μ : Measure β) :
    refEntropy νY μ = - ∫ y, Real.log ((μ.rnDeriv νY y).toReal) ∂μ := rfl

/-- Relative to counting measure on finite `β`, `refEntropy` recovers `shannonEntropyReal`. -/
theorem refEntropy_count_eq_shannonEntropyReal {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure β) [IsFiniteMeasure μ] :
    refEntropy Measure.count μ = shannonEntropyReal μ := by
  rw [refEntropy_def, integral_fintype Integrable.of_finite, shannonEntropyReal_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.rnDeriv_eq_measure_singleton_div (by simp) (by simp), Measure.count_singleton,
    div_one, smul_eq_mul, Real.negMulLog, Measure.real]; ring

/-- **Reference-measure cross-entropy (`def:cross_entropy_cost`, L195)**:
$\mathbb{C}_{\nu_Y}(p \Vert q) = -\int \log\bigl(\frac{dq}{d\nu_Y}(y)\bigr)\, dp(y)$. -/
def refCrossEntropy {β : Type*} [MeasurableSpace β] (νY : Measure β) (p q : Measure β) : ℝ :=
  - ∫ y, Real.log ((q.rnDeriv νY y).toReal) ∂p
lemma refCrossEntropy_def {β : Type*} [MeasurableSpace β] (νY : Measure β) (p q : Measure β) :
    refCrossEntropy νY p q = - ∫ y, Real.log ((q.rnDeriv νY y).toReal) ∂p := rfl

/-- Jointly measurable Radon–Nikodym transition density $q(y \mid t) = \frac{d(q(t))}{d\nu_Y}(y)$ of
`q : Kernel γ β` against an `SFinite` reference measure `νY` via `νY.toFinite`. -/
def kernelRnDeriv {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated γ β]
    (νY : Measure β) [SFinite νY] (q : Kernel γ β) (t : γ) (y : β) : ℝ≥0∞ :=
  q.rnDeriv (Kernel.const γ νY.toFinite) t y * νY.toFinite.rnDeriv νY y
lemma kernelRnDeriv_def {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated γ β]
    (νY : Measure β) [SFinite νY] (q : Kernel γ β) (t : γ) (y : β) :
    kernelRnDeriv νY q t y =
      q.rnDeriv (Kernel.const γ νY.toFinite) t y * νY.toFinite.rnDeriv νY y := rfl
@[fun_prop] theorem measurable_kernelRnDeriv {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated γ β] (νY : Measure β) [SFinite νY]
    (q : Kernel γ β) : Measurable fun p : γ × β ↦ kernelRnDeriv νY q p.1 p.2 :=
  (q.measurable_rnDeriv _).mul ((Measure.measurable_rnDeriv _ _).comp measurable_snd)

/-- For every `t : γ`, `kernelRnDeriv νY q t` agrees `νY`-a.e. with `(q t).rnDeriv νY`. -/
theorem kernelRnDeriv_ae_eq_rnDeriv {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated γ β]
    (νY : Measure β) [SigmaFinite νY] (q : Kernel γ β) [IsFiniteKernel q] (t : γ) :
    kernelRnDeriv νY q t =ᵐ[νY] (q t).rnDeriv νY := by
  rw [← ae_toFinite]
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := q) (η := Kernel.const γ νY.toFinite)
    (a := t), Measure.rnDeriv_mul_rnDeriv' (μ := q t) (toFinite_absolutelyContinuous νY)]
    with y hy1 hy2
  rw [kernelRnDeriv_def, hy1, Kernel.const_apply, ← hy2, Pi.mul_apply]

/-- Against `Measure.count` on countable `β`, `kernelRnDeriv` recovers singleton mass `q t {y}`. -/
theorem kernelRnDeriv_count_apply {γ β : Type*} [MeasurableSpace γ] [Countable β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : Kernel γ β) [IsFiniteKernel q] (t : γ) (y : β) :
    kernelRnDeriv Measure.count q t y = q t {y} := by
  have hy_eq : kernelRnDeriv Measure.count q t y = (q t).rnDeriv Measure.count y := by
    by_contra hne
    have h0 : (Measure.count : Measure β) {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 hne)
        (kernelRnDeriv_ae_eq_rnDeriv Measure.count q t)
    simp at h0
  rw [hy_eq, Measure.rnDeriv_eq_measure_singleton_div (by simp) (by simp),
    Measure.count_singleton, div_one]

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]

/-- **Definition 7 (`def:cross_entropy_cost`, repaired L202 / Appendix A L447)**: instantaneous
representation cross-entropy cost relative to `νY`. -/
def kernelInstCrossEntropyCost (νY : Measure β) [SFinite νY] (T : MarkovEncoder.{u, v} α)
    (qYhat : Kernel T.Rep β) (p : α × β) : ℝ :=
  ∫ t, -Real.log ((kernelRnDeriv νY qYhat t p.2).toReal) ∂(T.kernel p.1)
lemma kernelInstCrossEntropyCost_def (νY : Measure β) [SFinite νY] (T : MarkovEncoder.{u, v} α)
    (qYhat : Kernel T.Rep β) (p : α × β) :
    kernelInstCrossEntropyCost νY T qYhat p =
      ∫ t, -Real.log ((kernelRnDeriv νY qYhat t p.2).toReal) ∂(T.kernel p.1) := rfl

/-- **Definition 7 (`def:cross_entropy_cost`, L198–200)**: general measure-theoretic representation
cross-entropy cost relative to `νY`. -/
def kernelRepCrossEntropyCost (ρ : Measure (α × β)) (νY : Measure β) [SFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) : ℝ :=
  ∫ ω, -Real.log ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal) ∂(ibJointMeasure ρ T)
lemma kernelRepCrossEntropyCost_def (ρ : Measure (α × β)) (νY : Measure β) [SFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) :
    kernelRepCrossEntropyCost ρ νY T qYhat =
      ∫ ω, -Real.log ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal)
        ∂(ibJointMeasure ρ T) := rfl

/-- **Definition 7 instantaneous-expectation identity (`def:cross_entropy_cost`, Eq. (6) L199)**. -/
theorem kernelRepCrossEntropyCost_eq_expectedCost (ρ : Measure (α × β)) [SFinite ρ]
    (νY : Measure β) [SFinite νY] (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β)
    (hint : Integrable (fun ω ↦ -Real.log ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal))
      (ibJointMeasure ρ T)) :
    kernelRepCrossEntropyCost ρ νY T qYhat =
      expectedCost ρ (kernelInstCrossEntropyCost νY T qYhat) := by
  rw [kernelRepCrossEntropyCost_def, ibJointMeasure_def, Measure.integral_compProd hint,
    expectedCost_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [Kernel.comap_apply, kernelInstCrossEntropyCost_def]; rfl)

/-- **Definition 7 posterior cross-entropy identity (`def:cross_entropy_cost`, Eq. (6) L198)**:
$J_{\mathrm{CE}}(p_{(X,Y)}; \theta) =
\int \mathbb{C}_{\nu_Y}(q_{Y \mid T = t} \Vert q_{\hat{Y} \mid T = t})\, d q_T(t)$. -/
theorem kernelRepCrossEntropyCost_eq_integral_refCrossEntropy [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsFiniteKernel qYhat]
    (hac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ νY)
    (hint : Integrable (fun ω ↦ -Real.log ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal))
      (ibJointMeasure ρ T)) :
    kernelRepCrossEntropyCost ρ νY T qYhat =
      ∫ t, refCrossEntropy νY (ibPosteriorKernel ρ T t) (qYhat t) ∂(ibTMarginal ρ T) := by
  let g : T.Rep × β → ℝ := fun ty ↦ -Real.log ((kernelRnDeriv νY qYhat ty.1 ty.2).toReal)
  have hg_meas : Measurable g := (measurable_kernelRnDeriv νY qYhat).ennreal_toReal.log.neg
  have hφ_meas : Measurable (fun ω : (α × β) × T.Rep ↦ (ibT T ω, ibY T ω)) :=
    (measurable_ibT T).prodMk (measurable_ibY T)
  have hg_int : Integrable g (ibTMarginal ρ T ⊗ₘ ibPosteriorKernel ρ T) := by
    rw [compProd_ibTMarginal_ibPosteriorKernel, ibTYMeasure_def,
      integrable_map_measure hg_meas.aestronglyMeasurable hφ_meas.aemeasurable]; exact hint
  rw [kernelRepCrossEntropyCost_def,
    ← integral_map hφ_meas.aemeasurable hg_meas.aestronglyMeasurable, ← ibTYMeasure_def,
    ← compProd_ibTMarginal_ibPosteriorKernel, Measure.integral_compProd hg_int]
  refine integral_congr_ae ?_; filter_upwards [hac] with t ht_ac
  rw [refCrossEntropy_def, ← integral_neg]; refine integral_congr_ae ?_
  filter_upwards [ht_ac.ae_le (kernelRnDeriv_ae_eq_rnDeriv νY qYhat t)] with y hy; simp [g, hy]

private lemma ibTYMeasure_ac_compProd [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsFiniteKernel qYhat]
    (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t) :
    ibTYMeasure ρ T ≪ ibTMarginal ρ T ⊗ₘ qYhat := by
  rw [← compProd_ibTMarginal_ibPosteriorKernel]
  exact Measure.absolutelyContinuous_compProd_right_iff.2 hpost_ac
omit [StandardBorelSpace β] in
private lemma klDiv_ibTYMeasure_fst_prod_snd (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) :
    klDiv (ibTYMeasure ρ T) ((ibTMarginal ρ T).prod ρ.snd) =
      mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) := by
  rw [← mutualInfo_ibTYMeasure, mutualInfo_def, fst_ibTYMeasure, snd_ibTYMeasure]
omit [StandardBorelSpace β] in
private lemma integrable_log_rnDeriv_snd_ibTYMeasure (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (νY : Measure β) (T : MarkovEncoder.{u, v} α)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd) :
    Integrable (fun ty : T.Rep × β ↦ Real.log ((ρ.snd.rnDeriv νY ty.2).toReal))
      (ibTYMeasure ρ T) := by
  have hmeas : Measurable (fun y : β ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.log
  have h : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal))
      ((ibTYMeasure ρ T).map Prod.snd) := by
    change Integrable _ (ibTYMeasure ρ T).snd; rwa [snd_ibTYMeasure]
  exact (integrable_map_measure hmeas.aestronglyMeasurable measurable_snd.aemeasurable).1 h
private lemma ae_llr_ibTYMeasure_compProd [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hY_ac : ρ.snd ≪ νY) (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    llr (ibTYMeasure ρ T) (ibTMarginal ρ T ⊗ₘ qYhat) =ᵐ[ibTYMeasure ρ T]
      fun ty ↦ llr (ibTYMeasure ρ T) ((ibTMarginal ρ T).prod ρ.snd) ty +
        Real.log ((ρ.snd.rnDeriv νY ty.2).toReal) +
        (-Real.log ((kernelRnDeriv νY qYhat ty.1 ty.2).toReal)) := by
  let P_TY := ibTYMeasure ρ T; let μ_T := ibTMarginal ρ T
  let Q_TY := μ_T ⊗ₘ qYhat; let M_TY := μ_T.prod ρ.snd
  let R_TY := μ_T ⊗ₘ Kernel.const T.Rep νY.toFinite
  have hPQ_ac : P_TY ≪ Q_TY := ibTYMeasure_ac_compProd ρ T qYhat hpost_ac
  have hPM_ac : P_TY ≪ M_TY :=
    (klDiv_ne_top_iff.1 ((klDiv_ibTYMeasure_fst_prod_snd ρ T).symm ▸ hMI_fin)).1
  have hPR_ac : P_TY ≪ R_TY := hPM_ac.trans (by
    rw [show M_TY = μ_T ⊗ₘ Kernel.const T.Rep ρ.snd from Measure.compProd_const.symm]
    exact Measure.absolutelyContinuous_compProd_right_iff.2
      (Filter.Eventually.of_forall fun _ ↦ hY_ac.trans (absolutelyContinuous_toFinite νY)))
  have hR_snd : R_TY.map Prod.snd = νY.toFinite := by
    change (μ_T ⊗ₘ Kernel.const T.Rep νY.toFinite).map Prod.snd = νY.toFinite
    rw [Measure.compProd_const, Measure.map_snd_prod, measure_univ, one_smul]
  have hw_pos_R : ∀ᵐ ty ∂R_TY, 0 < νY.toFinite.rnDeriv νY ty.2 ∧
      νY.toFinite.rnDeriv νY ty.2 < ∞ := ae_of_ae_map measurable_snd.aemeasurable (by
    rw [hR_snd]; exact (Measure.rnDeriv_pos (toFinite_absolutelyContinuous νY)).and
      ((toFinite_absolutelyContinuous νY).ae_le (Measure.rnDeriv_lt_top νY.toFinite νY)))
  have hY_mul_R : ∀ᵐ ty ∂R_TY,
      ρ.snd.rnDeriv νY.toFinite ty.2 * νY.toFinite.rnDeriv νY ty.2 = ρ.snd.rnDeriv νY ty.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      rw [hR_snd]
      exact Measure.rnDeriv_mul_rnDeriv' (μ := ρ.snd) (toFinite_absolutelyContinuous νY))
  have hQ_rn := ProbabilityTheory.rnDeriv_measure_compProd_right μ_T qYhat
    (Kernel.const T.Rep νY.toFinite)
  have hM_rn : M_TY.rnDeriv R_TY =ᵐ[R_TY] fun ty ↦ ρ.snd.rnDeriv νY.toFinite ty.2 := by
    have h1 : (μ_T ⊗ₘ Kernel.const T.Rep ρ.snd).rnDeriv (μ_T ⊗ₘ Kernel.const T.Rep νY.toFinite)
        =ᵐ[μ_T ⊗ₘ Kernel.const T.Rep νY.toFinite] fun ty ↦
          (Kernel.const T.Rep ρ.snd).rnDeriv (Kernel.const T.Rep νY.toFinite) ty.1 ty.2 :=
      ProbabilityTheory.rnDeriv_measure_compProd_right μ_T _ _
    have h2 : ∀ᵐ ty ∂(μ_T ⊗ₘ Kernel.const T.Rep νY.toFinite),
        (Kernel.const T.Rep ρ.snd).rnDeriv (Kernel.const T.Rep νY.toFinite) ty.1 ty.2 =
          ρ.snd.rnDeriv νY.toFinite ty.2 :=
      Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (Kernel.measurable_rnDeriv _ _)
        ((Measure.measurable_rnDeriv _ _).comp measurable_snd))
        (Filter.Eventually.of_forall fun _ ↦ Kernel.rnDeriv_eq_rnDeriv_measure)
    have h12 := h1.trans h2; change (μ_T ⊗ₘ Kernel.const T.Rep ρ.snd).rnDeriv R_TY =ᵐ[R_TY] _ at h12
    rwa [Measure.compProd_const] at h12
  filter_upwards [Measure.rnDeriv_pos hPR_ac, hPR_ac.ae_le (Measure.rnDeriv_lt_top P_TY R_TY),
    hPR_ac.ae_le hw_pos_R, hPR_ac.ae_le (Measure.rnDeriv_mul_rnDeriv hPQ_ac),
    hPR_ac.ae_le (Measure.rnDeriv_mul_rnDeriv hPM_ac), hPR_ac.ae_le hQ_rn, hPR_ac.ae_le hM_rn,
    hPR_ac.ae_le hY_mul_R] with ty hPR0 hPRt ⟨hw0, hwt⟩ hPQ_mul hPM_mul hQ hM hY_mul
  have hprod_ne : (P_TY.rnDeriv R_TY ty * νY.toFinite.rnDeriv νY ty.2).toReal ≠ 0 := by
    rw [ENNReal.toReal_mul]
    exact mul_ne_zero (ENNReal.toReal_pos hPR0.ne' hPRt.ne).ne'
      (ENNReal.toReal_pos hw0.ne' hwt.ne).ne'
  have hfacQ : P_TY.rnDeriv Q_TY ty * kernelRnDeriv νY qYhat ty.1 ty.2 =
      P_TY.rnDeriv R_TY ty * νY.toFinite.rnDeriv νY ty.2 := by
    rw [kernelRnDeriv_def, ← hQ, ← mul_assoc, ← Pi.mul_apply, hPQ_mul]
  have hfacM : P_TY.rnDeriv M_TY ty * ρ.snd.rnDeriv νY ty.2 =
      P_TY.rnDeriv R_TY ty * νY.toFinite.rnDeriv νY ty.2 := by
    rw [← hY_mul, ← hM, ← mul_assoc, ← Pi.mul_apply, hPM_mul]
  have hneQ := mul_ne_zero_iff.1 (ENNReal.toReal_mul ▸ hfacQ ▸ hprod_ne)
  have hneM := mul_ne_zero_iff.1 (ENNReal.toReal_mul ▸ hfacM ▸ hprod_ne)
  have hlog_eq : Real.log ((P_TY.rnDeriv Q_TY ty * kernelRnDeriv νY qYhat ty.1 ty.2).toReal) =
      Real.log ((P_TY.rnDeriv M_TY ty * ρ.snd.rnDeriv νY ty.2).toReal) := by rw [hfacQ, hfacM]
  rw [ENNReal.toReal_mul, Real.log_mul hneQ.1 hneQ.2,
    ENNReal.toReal_mul, Real.log_mul hneM.1 hneM.2] at hlog_eq
  simp only [llr_def]; linarith
private lemma klDiv_ibTYMeasure_compProd_ne_top [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hY_ac : ρ.snd ≪ νY) (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hloss_int : Integrable (fun ω ↦ -Real.log
      ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal)) (ibJointMeasure ρ T))
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    klDiv (ibTYMeasure ρ T) (ibTMarginal ρ T ⊗ₘ qYhat) ≠ ⊤ := by
  have hPM_int := (klDiv_ne_top_iff.1 ((klDiv_ibTYMeasure_fst_prod_snd ρ T).symm ▸ hMI_fin)).2
  have hg_int : Integrable (fun ty : T.Rep × β ↦
      -Real.log ((kernelRnDeriv νY qYhat ty.1 ty.2).toReal)) (ibTYMeasure ρ T) :=
    (integrable_map_measure
      (measurable_kernelRnDeriv νY qYhat).ennreal_toReal.log.neg.aestronglyMeasurable
      ((measurable_ibT T).prodMk (measurable_ibY T)).aemeasurable).2 hloss_int
  exact klDiv_ne_top (ibTYMeasure_ac_compProd ρ T qYhat hpost_ac) ((integrable_congr
    (ae_llr_ibTYMeasure_compProd ρ νY T qYhat hY_ac hpost_ac hMI_fin)).2
    ((hPM_int.add (integrable_log_rnDeriv_snd_ibTYMeasure ρ νY T hY_int)).add hg_int))

/-- **Proposition 1 exact KL decomposition (`prop:min_jce_max_ity`, Appendix A `L444–453`,
Footnote 2 `L451`)** relative to σ-finite `νY`. -/
theorem kernelRepCrossEntropyCost_eq_refEntropy_sub_ibRelevance_add_klDiv [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hY_ac : ρ.snd ≪ νY) (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hloss_int : Integrable (fun ω ↦ -Real.log
      ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal)) (ibJointMeasure ρ T))
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    kernelRepCrossEntropyCost ρ νY T qYhat = refEntropy νY ρ.snd - ibRelevance ρ T +
      (∫⁻ t, klDiv (ibPosteriorKernel ρ T t) (qYhat t) ∂(ibTMarginal ρ T)).toReal := by
  have hPQ_ac := ibTYMeasure_ac_compProd ρ T qYhat hpost_ac
  have hMI_eq := klDiv_ibTYMeasure_fst_prod_snd ρ T
  have hPM_ac := (klDiv_ne_top_iff.1 (hMI_eq ▸ hMI_fin)).1
  have hPM_int := (klDiv_ne_top_iff.1 (hMI_eq ▸ hMI_fin)).2
  have hY_int' := integrable_log_rnDeriv_snd_ibTYMeasure ρ νY T hY_int
  let g : T.Rep × β → ℝ := fun ty ↦ -Real.log ((kernelRnDeriv νY qYhat ty.1 ty.2).toReal)
  have hg_meas : Measurable g := (measurable_kernelRnDeriv νY qYhat).ennreal_toReal.log.neg
  have hφ_meas : Measurable (fun ω : (α × β) × T.Rep ↦ (ibT T ω, ibY T ω)) :=
    (measurable_ibT T).prodMk (measurable_ibY T)
  have hg_int : Integrable g (ibTYMeasure ρ T) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hφ_meas.aemeasurable).2 hloss_int
  have hkl_split : (klDiv (ibTYMeasure ρ T) (ibTMarginal ρ T ⊗ₘ qYhat)).toReal =
      (∫ ty, llr (ibTYMeasure ρ T) ((ibTMarginal ρ T).prod ρ.snd) ty ∂(ibTYMeasure ρ T)) +
      (∫ ty, Real.log ((ρ.snd.rnDeriv νY ty.2).toReal) ∂(ibTYMeasure ρ T)) +
      (∫ ty, g ty ∂(ibTYMeasure ρ T)) := by
    rw [toReal_klDiv_of_measure_eq hPQ_ac (by simp),
      integral_congr_ae (ae_llr_ibTYMeasure_compProd ρ νY T qYhat hY_ac hpost_ac hMI_fin)]
    exact (integral_add (hPM_int.add hY_int') hg_int).trans
      (congrArg (· + _) (integral_add hPM_int hY_int'))
  have h1 : ∫ ty, llr (ibTYMeasure ρ T) ((ibTMarginal ρ T).prod ρ.snd) ty ∂(ibTYMeasure ρ T) =
      ibRelevance ρ T := by
    rw [← toReal_klDiv_of_measure_eq hPM_ac (by simp), hMI_eq, ibRelevance_def]
  have h2 : ∫ ty, Real.log ((ρ.snd.rnDeriv νY ty.2).toReal) ∂(ibTYMeasure ρ T) =
      -refEntropy νY ρ.snd := by
    rw [← integral_map measurable_snd.aemeasurable
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.log.aestronglyMeasurable,
      show (ibTYMeasure ρ T).map Prod.snd = ρ.snd from snd_ibTYMeasure ρ T, refEntropy_def, neg_neg]
  have h3 : ∫ ty, g ty ∂(ibTYMeasure ρ T) = kernelRepCrossEntropyCost ρ νY T qYhat := by
    rw [kernelRepCrossEntropyCost_def,
      ← integral_map hφ_meas.aemeasurable hg_meas.aestronglyMeasurable]; rfl
  rw [← klDiv_ibTYMeasure_compProd_eq_lintegral, hkl_split, h1, h2, h3]; ring

/-- **Proposition 1 variational lower bound (`prop:min_jce_max_ity`, Appendix A `L447–448`)**. -/
theorem refEntropy_sub_kernelRepCrossEntropyCost_le_ibRelevance [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hY_ac : ρ.snd ≪ νY) (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hloss_int : Integrable (fun ω ↦ -Real.log
      ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal)) (ibJointMeasure ρ T))
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    refEntropy νY ρ.snd - kernelRepCrossEntropyCost ρ νY T qYhat ≤ ibRelevance ρ T := by
  have hid := kernelRepCrossEntropyCost_eq_refEntropy_sub_ibRelevance_add_klDiv ρ νY T qYhat hY_ac
    hpost_ac hY_int hloss_int hMI_fin
  linarith [ENNReal.toReal_nonneg
    (a := ∫⁻ t, klDiv (ibPosteriorKernel ρ T t) (qYhat t) ∂(ibTMarginal ρ T))]

/-- **Proposition 1 equality characterization (`prop:min_jce_max_ity`)** relative to `νY`. -/
theorem refEntropy_sub_kernelRepCrossEntropyCost_eq_ibRelevance_iff [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hY_ac : ρ.snd ≪ νY) (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hloss_int : Integrable (fun ω ↦ -Real.log
      ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal)) (ibJointMeasure ρ T))
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    refEntropy νY ρ.snd - kernelRepCrossEntropyCost ρ νY T qYhat = ibRelevance ρ T ↔
      ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t = qYhat t := by
  have hid := kernelRepCrossEntropyCost_eq_refEntropy_sub_ibRelevance_add_klDiv ρ νY T qYhat hY_ac
    hpost_ac hY_int hloss_int hMI_fin
  have hPQ_fin := klDiv_ibTYMeasure_compProd_ne_top ρ νY T qYhat hY_ac hpost_ac hY_int hloss_int
    hMI_fin
  rw [← klDiv_ibTYMeasure_compProd_eq_lintegral] at hid
  have hiff : (refEntropy νY ρ.snd - kernelRepCrossEntropyCost ρ νY T qYhat = ibRelevance ρ T) ↔
      (klDiv (ibTYMeasure ρ T) (ibTMarginal ρ T ⊗ₘ qYhat)).toReal = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, ENNReal.toReal_eq_zero_iff, or_iff_left hPQ_fin,
    ← compProd_ibTMarginal_ibPosteriorKernel]
  have hself : klDiv (ibTMarginal ρ T) (ibTMarginal ρ T) = 0 := klDiv_self _
  rw [← hself, TauCeti.klDiv_compProd_eq_klDiv_iff (hself ▸ ENNReal.zero_ne_top)]

/-- Integrability of the joint log-loss at `ibPosteriorKernel`. -/
theorem integrable_neg_log_kernelRnDeriv_ibPosteriorKernel [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (hY_ac : ρ.snd ≪ νY)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    Integrable (fun ω ↦ -Real.log
      ((kernelRnDeriv νY (ibPosteriorKernel ρ T) (ibT T ω) (ibY T ω)).toReal))
      (ibJointMeasure ρ T) := by
  let g : T.Rep × β → ℝ :=
    fun ty ↦ -Real.log ((kernelRnDeriv νY (ibPosteriorKernel ρ T) ty.1 ty.2).toReal)
  have hg_meas : Measurable g :=
    (measurable_kernelRnDeriv νY (ibPosteriorKernel ρ T)).ennreal_toReal.log.neg
  change Integrable (g ∘ fun ω ↦ (ibT T ω, ibY T ω)) (ibJointMeasure ρ T)
  rw [← integrable_map_measure hg_meas.aestronglyMeasurable
    ((measurable_ibT T).prodMk (measurable_ibY T)).aemeasurable, ← ibTYMeasure_def]
  have hae := ae_llr_ibTYMeasure_compProd ρ νY T (ibPosteriorKernel ρ T) hY_ac
    (Filter.Eventually.of_forall fun _ ↦ Measure.AbsolutelyContinuous.rfl) hMI_fin
  rw [compProd_ibTMarginal_ibPosteriorKernel] at hae
  have hae_g : g =ᵐ[ibTYMeasure ρ T] fun ty ↦
      -llr (ibTYMeasure ρ T) ((ibTMarginal ρ T).prod ρ.snd) ty -
        Real.log ((ρ.snd.rnDeriv νY ty.2).toReal) := by
    filter_upwards [hae, llr_self (ibTYMeasure ρ T)] with ty h1 h0
    simp only [Pi.zero_apply] at h0; dsimp only [g]; linarith
  exact (integrable_congr hae_g).2
    (((klDiv_ne_top_iff.1 ((klDiv_ibTYMeasure_fst_prod_snd ρ T).symm ▸ hMI_fin)).2).neg.sub
      (integrable_log_rnDeriv_snd_ibTYMeasure ρ νY T hY_int))

/-- **Bayes-optimal decoder attainment (`prop:min_jce_max_ity`)** at `ibPosteriorKernel`. -/
theorem kernelRepCrossEntropyCost_ibPosteriorKernel [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder.{u, v} α) (hY_ac : ρ.snd ≪ νY)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    kernelRepCrossEntropyCost ρ νY T (ibPosteriorKernel ρ T) =
      refEntropy νY ρ.snd - ibRelevance ρ T := by
  have heq := (refEntropy_sub_kernelRepCrossEntropyCost_eq_ibRelevance_iff ρ νY T
    (ibPosteriorKernel ρ T) hY_ac
    (Filter.Eventually.of_forall fun _ ↦ Measure.AbsolutelyContinuous.rfl) hY_int
    (integrable_neg_log_kernelRnDeriv_ibPosteriorKernel ρ νY T hY_ac hY_int hMI_fin) hMI_fin).2
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  linarith

/-- **Proposition 1 encoder optimization equivalence (`prop:min_jce_max_ity`)**. -/
theorem kernelRepCrossEntropyCost_ibPosteriorKernel_le_iff [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    {T₁ T₂ : MarkovEncoder.{u, v} α} (hY_ac : ρ.snd ≪ νY)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hMI₁ : mutualInfoRV (ibT T₁) (ibY T₁) (ibJointMeasure ρ T₁) ≠ ⊤)
    (hMI₂ : mutualInfoRV (ibT T₂) (ibY T₂) (ibJointMeasure ρ T₂) ≠ ⊤) :
    kernelRepCrossEntropyCost ρ νY T₁ (ibPosteriorKernel ρ T₁) ≤
        kernelRepCrossEntropyCost ρ νY T₂ (ibPosteriorKernel ρ T₂) ↔
      ibRelevance ρ T₂ ≤ ibRelevance ρ T₁ := by
  rw [kernelRepCrossEntropyCost_ibPosteriorKernel ρ νY T₁ hY_ac hY_int hMI₁,
    kernelRepCrossEntropyCost_ibPosteriorKernel ρ νY T₂ hY_ac hY_int hMI₂]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
end GeneralCrossEntropyAndProp1

/-! ### Discrete-target classification on arbitrary continuous inputs & representations -/

section DiscreteTargetCrossEntropy
universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- Instantaneous cross-entropy cost for discrete-label classification on arbitrary `(α, T.Rep)`. -/
def discreteInstCrossEntropyCost (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β)
    (p : α × β) : ℝ := ∫ t, -Real.log ((qYhat t).real {p.2}) ∂(T.kernel p.1)
lemma discreteInstCrossEntropyCost_def (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β)
    (p : α × β) : discreteInstCrossEntropyCost T qYhat p =
      ∫ t, -Real.log ((qYhat t).real {p.2}) ∂(T.kernel p.1) := rfl

/-- Representation cross-entropy cost for discrete-label classification on arbitrary `(α, T.Rep)`.
-/
def discreteTargetCrossEntropyCost (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α)
    (qYhat : Kernel T.Rep β) : ℝ :=
  ∫ ω, -Real.log ((qYhat (ibT T ω)).real {ibY T ω}) ∂(ibJointMeasure ρ T)
lemma discreteTargetCrossEntropyCost_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α)
    (qYhat : Kernel T.Rep β) : discreteTargetCrossEntropyCost ρ T qYhat =
      ∫ ω, -Real.log ((qYhat (ibT T ω)).real {ibY T ω}) ∂(ibJointMeasure ρ T) := rfl

/-- `discreteInstCrossEntropyCost` coincides with `kernelInstCrossEntropyCost Measure.count`. -/
theorem discreteInstCrossEntropyCost_eq_kernelInstCrossEntropyCost [Countable β]
    [MeasurableSingletonClass β] (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β)
    [IsFiniteKernel qYhat] (p : α × β) :
    discreteInstCrossEntropyCost T qYhat p =
      kernelInstCrossEntropyCost Measure.count T qYhat p := by
  rw [discreteInstCrossEntropyCost_def, kernelInstCrossEntropyCost_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only; rw [kernelRnDeriv_count_apply, Measure.real])

/-- `discreteTargetCrossEntropyCost` coincides with `kernelRepCrossEntropyCost ρ Measure.count`. -/
theorem discreteTargetCrossEntropyCost_eq_kernelRepCrossEntropyCost [Countable β]
    [MeasurableSingletonClass β] (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α)
    (qYhat : Kernel T.Rep β) [IsFiniteKernel qYhat] :
    discreteTargetCrossEntropyCost ρ T qYhat =
      kernelRepCrossEntropyCost ρ Measure.count T qYhat := by
  rw [discreteTargetCrossEntropyCost_def, kernelRepCrossEntropyCost_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [kernelRnDeriv_count_apply, Measure.real])

/-- Population expectation form of `discreteTargetCrossEntropyCost`. -/
theorem discreteTargetCrossEntropyCost_eq_expectedCost [Countable β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [SFinite ρ] (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β)
    [IsFiniteKernel qYhat] (hint : Integrable
      (fun ω ↦ -Real.log ((qYhat (ibT T ω)).real {ibY T ω})) (ibJointMeasure ρ T)) :
    discreteTargetCrossEntropyCost ρ T qYhat =
      expectedCost ρ (discreteInstCrossEntropyCost T qYhat) := by
  rw [discreteTargetCrossEntropyCost_eq_kernelRepCrossEntropyCost,
    funext (discreteInstCrossEntropyCost_eq_kernelInstCrossEntropyCost T qYhat)]
  exact kernelRepCrossEntropyCost_eq_expectedCost ρ Measure.count T qYhat
    (by simpa only [kernelRnDeriv_count_apply, Measure.real] using hint)

/-- Nonnegativity of `discreteTargetCrossEntropyCost` for any Markov decoder `qYhat`. -/
theorem discreteTargetCrossEntropyCost_nonneg (ρ : Measure (α × β))
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat] :
    0 ≤ discreteTargetCrossEntropyCost ρ T qYhat := by
  rw [discreteTargetCrossEntropyCost_def]
  exact integral_nonneg fun ω ↦ neg_nonneg.2 (Real.log_nonpos measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))

/-- For finite `β`, $I(T; Y) < \infty$ on arbitrary `(α, T.Rep)`. -/
theorem mutualInfoRV_ibT_ibY_ne_top_of_finite_target [Finite β] [MeasurableSingletonClass β]
    [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (T : MarkovEncoder.{u, v} α) :
    mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤ := by
  let _ : Fintype β := Fintype.ofFinite β; let P := ibJointMeasure ρ T
  have hcomm := mutualInfoRV_comm (measurable_ibT (β := β) T).aemeasurable
    (measurable_ibY T).aemeasurable (P := P)
  have hproj : mutualInfoRV (id ∘ ibY (β := β) T)
      (Prod.fst ∘ fun ω : (α × β) × T.Rep ↦ (ibT T ω, ())) P ≤
      mutualInfoRV (ibY T) (fun ω ↦ (ibT T ω, ())) P :=
    mutualInfoRV_comp_le (measurable_ibY T).aemeasurable
      ((measurable_ibT T).prodMk measurable_const).aemeasurable measurable_id measurable_fst
  have hchain := mutualInfoRV_prod_right_eq_add (P := P) (measurable_ibY (β := β) T).aemeasurable
    (measurable_ibT T).aemeasurable (aemeasurable_const (b := ()))
  have hunit : mutualInfoRV (ibY (β := β) T) (fun _ ↦ ()) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (measurable_ibY T).aemeasurable aemeasurable_const).2
      (indepFun_const_right (ibY T) ())
  have hbdd := condMutualInfoRV_le_ofReal_shannonEntropyRVReal (P := P)
    (measurable_ibY (β := β) T).aemeasurable (measurable_ibT T).aemeasurable
    (aemeasurable_const (b := ()))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hcomm.trans_le ((hproj.trans_eq (by rw [hchain, hunit, zero_add])).trans hbdd))

/-- **Proposition 1 exact KL decomposition for discrete classification** on arbitrary `(α, T.Rep)`.
-/
theorem discreteTargetCrossEntropyCost_eq_shannonEntropy_sub_ibRelevance_add [Fintype β]
    [MeasurableSingletonClass β] [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hloss_int : Integrable (fun ω ↦ -Real.log ((qYhat (ibT T ω)).real {ibY T ω}))
      (ibJointMeasure ρ T)) :
    discreteTargetCrossEntropyCost ρ T qYhat = shannonEntropyReal ρ.snd - ibRelevance ρ T +
      (∫⁻ t, klDiv (ibPosteriorKernel ρ T t) (qYhat t) ∂(ibTMarginal ρ T)).toReal := by
  rw [discreteTargetCrossEntropyCost_eq_kernelRepCrossEntropyCost,
    ← refEntropy_count_eq_shannonEntropyReal ρ.snd]
  exact kernelRepCrossEntropyCost_eq_refEntropy_sub_ibRelevance_add_klDiv ρ Measure.count T qYhat
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by simp) hpost_ac
    Integrable.of_finite (by simpa only [kernelRnDeriv_count_apply, Measure.real] using hloss_int)
    (mutualInfoRV_ibT_ibY_ne_top_of_finite_target ρ T)

/-- **Proposition 1 variational lower bound for discrete classification** on arbitrary `(α, T.Rep)`.
-/
theorem shannonEntropy_sub_discreteTargetCrossEntropyCost_le_ibRelevance [Fintype β]
    [MeasurableSingletonClass β] [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hloss_int : Integrable (fun ω ↦ -Real.log ((qYhat (ibT T ω)).real {ibY T ω}))
      (ibJointMeasure ρ T)) :
    shannonEntropyReal ρ.snd - discreteTargetCrossEntropyCost ρ T qYhat ≤ ibRelevance ρ T := by
  have hid := discreteTargetCrossEntropyCost_eq_shannonEntropy_sub_ibRelevance_add ρ T qYhat
    hpost_ac hloss_int
  linarith [ENNReal.toReal_nonneg
    (a := ∫⁻ t, klDiv (ibPosteriorKernel ρ T t) (qYhat t) ∂(ibTMarginal ρ T))]

/-- **Proposition 1 equality characterization for discrete classification** on arbitrary
`(α, T.Rep)`. -/
theorem shannonEntropy_sub_discreteTargetCrossEntropyCost_eq_ibRelevance_iff [Fintype β]
    [MeasurableSingletonClass β] [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hloss_int : Integrable (fun ω ↦ -Real.log ((qYhat (ibT T ω)).real {ibY T ω}))
      (ibJointMeasure ρ T)) :
    shannonEntropyReal ρ.snd - discreteTargetCrossEntropyCost ρ T qYhat = ibRelevance ρ T ↔
      ∀ᵐ t ∂(ibTMarginal ρ T), qYhat t = ibPosteriorKernel ρ T t := by
  rw [discreteTargetCrossEntropyCost_eq_kernelRepCrossEntropyCost,
    ← refEntropy_count_eq_shannonEntropyReal ρ.snd]
  exact (refEntropy_sub_kernelRepCrossEntropyCost_eq_ibRelevance_iff ρ Measure.count T qYhat
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by simp) hpost_ac
    Integrable.of_finite (by simpa only [kernelRnDeriv_count_apply, Measure.real] using hloss_int)
    (mutualInfoRV_ibT_ibY_ne_top_of_finite_target ρ T)).trans
    ⟨fun h ↦ h.mono fun _ ht ↦ ht.symm, fun h ↦ h.mono fun _ ht ↦ ht.symm⟩

/-- Bayes-optimal posterior attainment for discrete classification on arbitrary `(α, T.Rep)`. -/
theorem discreteTargetCrossEntropyCost_ibPosteriorKernel [Fintype β] [MeasurableSingletonClass β]
    [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (T : MarkovEncoder.{u, v} α) :
    discreteTargetCrossEntropyCost ρ T (ibPosteriorKernel ρ T) =
      shannonEntropyReal ρ.snd - ibRelevance ρ T := by
  rw [discreteTargetCrossEntropyCost_eq_kernelRepCrossEntropyCost,
    ← refEntropy_count_eq_shannonEntropyReal ρ.snd]
  exact kernelRepCrossEntropyCost_ibPosteriorKernel ρ Measure.count T
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by simp)
    Integrable.of_finite (mutualInfoRV_ibT_ibY_ne_top_of_finite_target ρ T)

/-- Encoder optimization equivalence for discrete classification on arbitrary `(α, T.Rep)`. -/
theorem discreteTargetCrossEntropyCost_ibPosteriorKernel_le_iff [Finite β]
    [MeasurableSingletonClass β] [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {T₁ T₂ : MarkovEncoder.{u, v} α} :
    discreteTargetCrossEntropyCost ρ T₁ (ibPosteriorKernel ρ T₁) ≤
        discreteTargetCrossEntropyCost ρ T₂ (ibPosteriorKernel ρ T₂) ↔
      ibRelevance ρ T₂ ≤ ibRelevance ρ T₁ := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [discreteTargetCrossEntropyCost_ibPosteriorKernel,
    discreteTargetCrossEntropyCost_ibPosteriorKernel]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
end DiscreteTargetCrossEntropy

/-! ### Finite-PMF specialization (`FinitePMFSpecialization`) -/

section FinitePMFSpecialization
section RepresentationPMF
variable {α β γ : Type*}

/-- Marginalized predictive conditional distribution `(qTgivenX x).bind qYhatGivenT`. -/
def predictivePMF (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β) (x : α) : PMF β :=
  (qTgivenX x).bind qYhatGivenT
lemma predictivePMF_def (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β) (x : α) :
    predictivePMF qTgivenX qYhatGivenT x = (qTgivenX x).bind qYhatGivenT := rfl
/-- Finite-representation expansion of `predictivePMF`. -/
theorem predictivePMF_apply_fintype [Fintype γ] (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (x : α) (y : β) :
    predictivePMF qTgivenX qYhatGivenT x y = ∑ t : γ, qTgivenX x t * qYhatGivenT t y := by
  rw [predictivePMF_def, PMF.bind_apply, tsum_fintype]

/-- Joint discrete PMF of $((X, Y), T)$ induced by `pXY` and `qTgivenX`. -/
def repJointPMF (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) : PMF ((α × β) × γ) :=
  pXY.bind fun xy ↦ (qTgivenX xy.1).map fun t ↦ (xy, t)
lemma repJointPMF_def (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) :
    repJointPMF pXY qTgivenX = pXY.bind fun xy ↦ (qTgivenX xy.1).map fun t ↦ (xy, t) := rfl
@[simp] theorem repJointPMF_apply (pXY : PMF (α × β)) (qTgivenX : α → PMF γ)
    (x : α) (y : β) (t : γ) : repJointPMF pXY qTgivenX ((x, y), t) = pXY (x, y) * qTgivenX x t := by
  classical
  rw [repJointPMF_def, PMF.bind_apply, tsum_eq_single (x, y)]
  · congr 1; rw [PMF.map_apply, tsum_eq_single t] <;> [simp; (intro t' ht'; simp [ht'.symm])]
  · rintro ⟨x', y'⟩ hxy
    have h0 : ((qTgivenX x').map fun t' ↦ ((x', y'), t')) ((x, y), t) = 0 := by
      rw [PMF.map_apply]; refine (tsum_congr fun t' ↦ ?_).trans tsum_zero
      simp [show ((x, y), t) ≠ ((x', y'), t') from fun h ↦ hxy (Prod.ext_iff.1 h).1.symm]
    rw [h0, mul_zero]

/-- Marginal representation distribution `(pXY.map Prod.fst).bind qTgivenX`. -/
def repMarginalPMF (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) : PMF γ :=
  (pXY.map Prod.fst).bind qTgivenX
lemma repMarginalPMF_def (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) :
    repMarginalPMF pXY qTgivenX = (pXY.map Prod.fst).bind qTgivenX := rfl
@[simp] theorem map_fst_repJointPMF (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) :
    (repJointPMF pXY qTgivenX).map Prod.fst = pXY := by
  rw [repJointPMF_def, PMF.map_bind]
  have hrow : (fun xy : α × β ↦ ((qTgivenX xy.1).map fun t ↦ (xy, t)).map Prod.fst) = PMF.pure := by
    funext xy; rw [PMF.map_comp,
      show (Prod.fst ∘ fun t : γ ↦ (xy, t)) = Function.const γ xy from rfl, PMF.map_const]
  rw [hrow, PMF.bind_pure]
@[simp] theorem map_snd_repJointPMF (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) :
    (repJointPMF pXY qTgivenX).map Prod.snd = repMarginalPMF pXY qTgivenX := by
  rw [repJointPMF_def, repMarginalPMF_def, PMF.bind_map, PMF.map_bind]
  congr 1; funext xy
  rw [PMF.map_comp, show (Prod.snd ∘ fun t : γ ↦ (xy, t)) = id from rfl, PMF.map_id]; rfl
private lemma map_snd_map_yt_repJointPMF (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) :
    ((repJointPMF pXY qTgivenX).map fun ω ↦ (ω.1.2, ω.2)).map Prod.snd =
      repMarginalPMF pXY qTgivenX := by
  rw [PMF.map_comp, show (Prod.snd ∘ fun ω : (α × β) × γ ↦ (ω.1.2, ω.2)) = Prod.snd from rfl,
    map_snd_repJointPMF]
private lemma map_yt_repJointPMF_apply_fintype [Fintype α] (pXY : PMF (α × β))
    (qTgivenX : α → PMF γ) (y : β) (t : γ) :
    ((repJointPMF pXY qTgivenX).map fun ω ↦ (ω.1.2, ω.2)) (y, t) =
      ∑ x : α, pXY (x, y) * qTgivenX x t := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [tsum_eq_single y]
  · rw [tsum_eq_single t] <;> [simp; (intro t' ht'; simp [Ne.symm ht'])]
  · intro y' hy'; exact (tsum_congr fun _ ↦ by simp [Ne.symm hy']).trans tsum_zero

/-- Finite-alphabet expansion of `repMarginalPMF`. -/
theorem repMarginalPMF_apply_fintype [Fintype α] [Fintype β] (pXY : PMF (α × β))
    (qTgivenX : α → PMF γ) (t : γ) :
    repMarginalPMF pXY qTgivenX t = ∑ x : α, ∑ y : β, pXY (x, y) * qTgivenX x t := by
  classical
  rw [repMarginalPMF_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : pXY.map Prod.fst x = ∑ y : β, pXY (x, y) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_eq_single x (fun x' _ hx' ↦ Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx'])
        (by simp)]; simp
  rw [hx, Finset.sum_mul]

/-- Posterior PMF $q_{Y \mid T = t}$ when $q_T(t) \ne 0$. -/
def repPosteriorPMF (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (t : γ)
    (ht : repMarginalPMF pXY qTgivenX t ≠ 0) : PMF β :=
  (((repJointPMF pXY qTgivenX).map fun ω ↦ (ω.1.2, ω.2)).fiberCond Prod.snd t
    (by rwa [map_snd_map_yt_repJointPMF])).map Prod.fst

/-- Finite-source evaluation of `repPosteriorPMF`. -/
theorem repPosteriorPMF_apply_fintype [Fintype α] (pXY : PMF (α × β)) (qTgivenX : α → PMF γ)
    (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0) (y : β) :
    repPosteriorPMF pXY qTgivenX t ht y =
      (∑ x : α, pXY (x, y) * qTgivenX x t) * (repMarginalPMF pXY qTgivenX t)⁻¹ := by
  classical
  set pYT : PMF (β × γ) := (repJointPMF pXY qTgivenX).map fun ω ↦ (ω.1.2, ω.2)
  have ht' : pYT.map Prod.snd t ≠ 0 := by rwa [map_snd_map_yt_repJointPMF]
  change (pYT.fiberCond Prod.snd t ht').map Prod.fst y = _
  rw [PMF.map_apply, tsum_eq_single (y, t)]
  · rw [ite_eq_left_iff.2 fun h ↦ (h rfl).elim, PMF.fiberCond_apply, Set.indicator_of_mem rfl,
      map_snd_map_yt_repJointPMF, map_yt_repJointPMF_apply_fintype]
  · rintro ⟨y', t'⟩ hyt; by_cases hy : y = y'
    · subst hy; simp [PMF.fiberCond_apply, show t' ≠ t from fun h ↦ hyt (congrArg (Prod.mk y) h)]
    · simp [hy]

/-- Product rule $q_T(t)\, q_{Y \mid T = t}(y) = \sum_x p_{(X,Y)}(x, y)\, q_{T \mid X}(t \mid x)$.
-/
theorem mul_repPosteriorPMF_apply_fintype [Fintype α] (pXY : PMF (α × β)) (qTgivenX : α → PMF γ)
    (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0) (y : β) :
    repMarginalPMF pXY qTgivenX t * repPosteriorPMF pXY qTgivenX t ht y =
      ∑ x : α, pXY (x, y) * qTgivenX x t := by
  rw [repPosteriorPMF_apply_fintype, mul_comm (repMarginalPMF pXY qTgivenX t), mul_assoc,
    ENNReal.inv_mul_cancel ht ((repMarginalPMF pXY qTgivenX).apply_ne_top t), mul_one]

/-- **Definition 7 (`def:cross_entropy_cost`, repaired)**: finite-`PMF` instantaneous loss. -/
def instRepCrossEntropyCost [Fintype γ] (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (xy : α × β) : ℝ :=
  ∑ t : γ, (qTgivenX xy.1 t).toReal * (-Real.log (qYhatGivenT t xy.2).toReal)
lemma instRepCrossEntropyCost_def [Fintype γ] (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (xy : α × β) : instRepCrossEntropyCost qTgivenX qYhatGivenT xy =
      ∑ t : γ, (qTgivenX xy.1 t).toReal * (-Real.log (qYhatGivenT t xy.2).toReal) := rfl

/-- **Definition 7 (`def:cross_entropy_cost`)**: finite-`PMF` representation cross-entropy cost. -/
def repCrossEntropyCost [Fintype α] [Fintype β] [Fintype γ]
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β) : ℝ :=
  ∑ x : α, ∑ y : β, ∑ t : γ,
    (pXY (x, y)).toReal * (qTgivenX x t).toReal * (-Real.log (qYhatGivenT t y).toReal)
lemma repCrossEntropyCost_def [Fintype α] [Fintype β] [Fintype γ]
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β) :
    repCrossEntropyCost pXY qTgivenX qYhatGivenT = ∑ x : α, ∑ y : β, ∑ t : γ,
      (pXY (x, y)).toReal * (qTgivenX x t).toReal * (-Real.log (qYhatGivenT t y).toReal) := rfl

/-- Nonnegativity of `repCrossEntropyCost`. -/
theorem repCrossEntropyCost_nonneg [Fintype α] [Fintype β] [Fintype γ]
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β) :
    0 ≤ repCrossEntropyCost pXY qTgivenX qYhatGivenT :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (neg_nonneg.mpr
      (Real.log_nonpos ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top ((qYhatGivenT t).coe_le_one y))))

/-- **Definition 7 expectation form (`def:cross_entropy_cost`)** on finite `PMF`s. -/
theorem repCrossEntropyCost_eq_expected_instRepCrossEntropyCost
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β) :
    repCrossEntropyCost pXY qTgivenX qYhatGivenT =
      expectedCost pXY.toMeasure (instRepCrossEntropyCost qTgivenX qYhatGivenT) := by
  rw [expectedCost_def, PMF.integral_eq_sum, Fintype.sum_prod_type, repCrossEntropyCost_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    simp only [smul_eq_mul, instRepCrossEntropyCost_def, Finset.mul_sum, mul_assoc]

/-- **Definition 7 posterior cross-entropy form (`def:cross_entropy_cost`)** on finite `PMF`s. -/
theorem repCrossEntropyCost_eq_sum_pmfCrossEntropy [Fintype α] [Fintype β] [Fintype γ]
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (hsupp : ∀ (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatGivenT t).support) :
    repCrossEntropyCost pXY qTgivenX qYhatGivenT =
      ∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
        (repMarginalPMF pXY qTgivenX t).toReal *
          (pmfCrossEntropy (repPosteriorPMF pXY qTgivenX t ht) (qYhatGivenT t)).toReal else 0 := by
  have hregroup : repCrossEntropyCost pXY qTgivenX qYhatGivenT = ∑ t : γ, ∑ y : β,
      (∑ x : α, (pXY (x, y)).toReal * (qTgivenX x t).toReal) *
        (-Real.log (qYhatGivenT t y).toReal) := by
    rw [repCrossEntropyCost_def, Finset.sum_comm]; conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
  rw [hregroup]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : repMarginalPMF pXY qTgivenX t = 0
  · rw [dite_eq_right (not_not.2 ht)]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    have h0 : ∑ x : α, (pXY (x, y)).toReal * (qTgivenX x t).toReal = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hle : pXY (x, y) * qTgivenX x t ≤ repMarginalPMF pXY qTgivenX t := by
          rw [repMarginalPMF_apply_fintype]
          exact (Finset.single_le_sum (f := fun y' ↦ pXY (x, y') * qTgivenX x t)
            (fun _ _ ↦ zero_le) (Finset.mem_univ y)).trans (Finset.single_le_sum
              (f := fun x' ↦ ∑ y', pXY (x', y') * qTgivenX x' t)
              (fun _ _ ↦ zero_le) (Finset.mem_univ x))
        rw [← ENNReal.toReal_mul, le_antisymm (hle.trans_eq ht) zero_le, ENNReal.toReal_zero]
    rw [h0, zero_mul]
  · rw [dite_eq_left ht, pmfCrossEntropy_fintype (hsupp t ht),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun y _ ↦ by
        nlinarith [ENNReal.toReal_nonneg (a := repPosteriorPMF pXY qTgivenX t ht y),
          Real.log_nonpos ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((qYhatGivenT t).coe_le_one y))]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsum_tr : ∑ x : α, (pXY (x, y)).toReal * (qTgivenX x t).toReal =
        (repMarginalPMF pXY qTgivenX t).toReal * (repPosteriorPMF pXY qTgivenX t ht y).toReal := by
      rw [← ENNReal.toReal_mul, mul_repPosteriorPMF_apply_fintype pXY qTgivenX t ht y,
        ENNReal.toReal_sum fun x _ ↦
          ENNReal.mul_ne_top (pXY.apply_ne_top _) ((qTgivenX x).apply_ne_top _)]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul.symm
    rw [hsum_tr]; ring
end RepresentationPMF

section MutualInfoPosterior
variable {α β γ : Type*} [MeasurableSpace α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- **Appendix A (`eq:prop1_def`)** on finite `PMF`s:
$I(T; Y) = H(Y) - \sum_{t : q_T(t) \ne 0} q_T(t)\, H(q_{Y \mid T = t})$. -/
theorem mutualInfoRV_repJointPMF_eq_entropy_sub_posterior
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) :
    (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (repJointPMF pXY qTgivenX).toMeasure).toReal =
      pmfShannonEntropyReal (pXY.map Prod.snd) -
        ∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
          (repMarginalPMF pXY qTgivenX t).toReal *
            pmfShannonEntropyReal (repPosteriorPMF pXY qTgivenX t ht) else 0 := by
  let P := (repJointPMF pXY qTgivenX).toMeasure
  let pYT : PMF (β × γ) := (repJointPMF pXY qTgivenX).map fun ω ↦ (ω.1.2, ω.2)
  have hT_meas : Measurable (fun ω : (α × β) × γ ↦ ω.2) := measurable_snd
  have hY_meas : Measurable (fun ω : (α × β) × γ ↦ ω.1.2) := measurable_fst.snd
  rw [mutualInfoRV_comm hT_meas.aemeasurable hY_meas.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY_meas.aemeasurable hT_meas.aemeasurable]
  have hmapYT := PMF.toMeasure_map (fun ω ↦ (ω.1.2, ω.2)) (repJointPMF pXY qTgivenX)
    (hY_meas.prodMk hT_meas)
  have hpY : (repJointPMF pXY qTgivenX).map (fun ω ↦ ω.1.2) = pXY.map Prod.snd := by
    nth_rw 2 [← map_fst_repJointPMF pXY qTgivenX]; rw [PMF.map_comp]; rfl
  have hHY : shannonEntropyRVReal (fun ω ↦ ω.1.2) P = pmfShannonEntropyReal (pXY.map Prod.snd) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map (fun ω ↦ ω.1.2) (repJointPMF pXY qTgivenX)
      hY_meas, hpY, shannonEntropyReal_toMeasure]
  have hpYT_snd : pYT.toMeasure.snd = (repMarginalPMF pXY qTgivenX).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd pYT measurable_snd, map_snd_map_yt_repJointPMF]
  have hchain_meas := shannonEntropyReal_eq_snd_add_condEntropyReal pYT.toMeasure
  rw [shannonEntropyReal_toMeasure, hpYT_snd, shannonEntropyReal_toMeasure] at hchain_meas
  have hgroup := pmfShannonEntropyReal_grouping pYT Prod.snd
  have hm_snd : pYT.map Prod.snd = repMarginalPMF pXY qTgivenX :=
    map_snd_map_yt_repJointPMF pXY qTgivenX
  nth_rw 1 [hm_snd] at hgroup
  have hsum_eq :
      (∑ t : γ, if ht : pYT.map Prod.snd t ≠ 0 then
        (pYT.map Prod.snd t).toReal * pmfShannonEntropyReal (pYT.fiberCond Prod.snd t ht) else 0) =
      ∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
        (repMarginalPMF pXY qTgivenX t).toReal *
          pmfShannonEntropyReal (repPosteriorPMF pXY qTgivenX t ht) else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      by_cases ht : repMarginalPMF pXY qTgivenX t = 0
      · simp [ht, show pYT.map Prod.snd t = 0 from hm_snd ▸ ht]
      · have ht' : pYT.map Prod.snd t ≠ 0 := hm_snd ▸ ht
        rw [dite_eq_left ht', dite_eq_left ht, hm_snd]; congr 1; symm
        refine (pmfShannonEntropyReal_map_eq_iff (pYT.fiberCond Prod.snd t ht') Prod.fst).2 ?_
        rintro ⟨y₁, t₁⟩ h₁ ⟨y₂, t₂⟩ h₂ (hy : y₁ = y₂)
        rw [PMF.support_fiberCond] at h₁ h₂; exact Prod.ext hy (h₁.1.trans h₂.1.symm)
  rw [hHY, condEntropyRVReal_def, hmapYT]; linarith [hchain_meas, hgroup, hsum_eq]
end MutualInfoPosterior

section CrossEntropyAndMutualInfo
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]

private lemma pmf_ac_of_support_subset {X : Type*} [MeasurableSpace X]
    {p q : PMF X} (hsub : p.support ⊆ q.support) : p.toMeasure ≪ q.toMeasure :=
  Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ by
    rw [p.toMeasure_apply hs]; rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_; by_cases hxs : x ∈ s
    · have hpx : p x = 0 := by
        by_contra hne; exact hsub ((p.mem_support_iff x).2 hne) (by simpa [hxs] using hqs x)
      simp [hxs, hpx]
    · simp [hxs]

/-- **Proposition 1 exact KL decomposition (`prop:min_jce_max_ity`, `eq:prop1_mult_div`)** on
finite `PMF`s. -/
theorem repCrossEntropyCost_eq_entropy_sub_mutualInfo_add_klDiv
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (hsupp : ∀ (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatGivenT t).support) :
    repCrossEntropyCost pXY qTgivenX qYhatGivenT =
      pmfShannonEntropyReal (pXY.map Prod.snd) -
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (repJointPMF pXY qTgivenX).toMeasure).toReal +
        ∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
          (repMarginalPMF pXY qTgivenX t).toReal *
            (klDiv (repPosteriorPMF pXY qTgivenX t ht).toMeasure
              (qYhatGivenT t).toMeasure).toReal else 0 := by
  rw [repCrossEntropyCost_eq_sum_pmfCrossEntropy pXY qTgivenX qYhatGivenT hsupp,
    mutualInfoRV_repJointPMF_eq_entropy_sub_posterior pXY qTgivenX]
  have hsplit :
      (∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
        (repMarginalPMF pXY qTgivenX t).toReal *
          (pmfCrossEntropy (repPosteriorPMF pXY qTgivenX t ht) (qYhatGivenT t)).toReal else 0) =
      (∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
        (repMarginalPMF pXY qTgivenX t).toReal *
          pmfShannonEntropyReal (repPosteriorPMF pXY qTgivenX t ht) else 0) +
      (∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
        (repMarginalPMF pXY qTgivenX t).toReal *
          (klDiv (repPosteriorPMF pXY qTgivenX t ht).toMeasure
            (qYhatGivenT t).toMeasure).toReal else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs with ht
    · set pPost := repPosteriorPMF pXY qTgivenX t ht
      rw [pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, ENNReal.toReal_add
          (pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal pPost ▸ ENNReal.ofReal_ne_top)
          (klDiv_ne_top (pmf_ac_of_support_subset (hsupp t ht)) Integrable.of_finite),
        toReal_pmfShannonEntropy, mul_add]
    · simp
  linarith [hsplit]
/-- **Proposition 1 variational lower bound (`prop:min_jce_max_ity`, `eq:prop1_kldiv_pos`)** on
finite `PMF`s. -/
theorem entropy_sub_repCrossEntropyCost_le_mutualInfo
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (hsupp : ∀ (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatGivenT t).support) :
    pmfShannonEntropyReal (pXY.map Prod.snd) - repCrossEntropyCost pXY qTgivenX qYhatGivenT ≤
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
        (repJointPMF pXY qTgivenX).toMeasure).toReal := by
  have hid := repCrossEntropyCost_eq_entropy_sub_mutualInfo_add_klDiv pXY qTgivenX qYhatGivenT hsupp
  have hkl_nn : 0 ≤ ∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
      (repMarginalPMF pXY qTgivenX t).toReal * (klDiv (repPosteriorPMF pXY qTgivenX t ht).toMeasure
        (qYhatGivenT t).toMeasure).toReal else 0 := Finset.sum_nonneg fun t _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg; exact le_rfl]
  linarith
/-- **Proposition 1 equality characterization (`prop:min_jce_max_ity`)** on finite `PMF`s. -/
theorem entropy_sub_repCrossEntropyCost_eq_mutualInfo_iff
    (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (hsupp : ∀ (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatGivenT t).support) :
    pmfShannonEntropyReal (pXY.map Prod.snd) - repCrossEntropyCost pXY qTgivenX qYhatGivenT =
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
        (repJointPMF pXY qTgivenX).toMeasure).toReal ↔
      ∀ (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
        qYhatGivenT t = repPosteriorPMF pXY qTgivenX t ht := by
  have hid := repCrossEntropyCost_eq_entropy_sub_mutualInfo_add_klDiv pXY qTgivenX qYhatGivenT hsupp
  have hiff_sum :
      (pmfShannonEntropyReal (pXY.map Prod.snd) - repCrossEntropyCost pXY qTgivenX qYhatGivenT =
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (repJointPMF pXY qTgivenX).toMeasure).toReal) ↔
      (∑ t : γ, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
        (repMarginalPMF pXY qTgivenX t).toReal *
          (klDiv (repPosteriorPMF pXY qTgivenX t ht).toMeasure
            (qYhatGivenT t).toMeasure).toReal else 0) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff_sum, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ by
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · exact le_rfl]
  refine ⟨fun h t ht ↦ ?_, fun h t _ ↦ ?_⟩
  · have h0 := h t (Finset.mem_univ t); rw [dite_eq_left ht, mul_eq_zero] at h0
    have hq_pos := (ENNReal.toReal_pos ht ((repMarginalPMF pXY qTgivenX).apply_ne_top t)).ne'
    have hkl_fin := klDiv_ne_top (pmf_ac_of_support_subset (hsupp t ht)) Integrable.of_finite
    exact (PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1
      (((ENNReal.toReal_eq_zero_iff _).1 (h0.resolve_left hq_pos)).resolve_right hkl_fin))).symm
  · split_ifs with ht <;> [rw [h t ht, klDiv_self, ENNReal.toReal_zero, mul_zero]; rfl]
/-- Bayes-optimal `PMF` decoder matching `repPosteriorPMF` on the support of `repMarginalPMF`. -/
def bayesOptimalDecoder [Nonempty β] (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (t : γ) : PMF β :=
  by classical exact if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
    repPosteriorPMF pXY qTgivenX t ht else PMF.pure (Classical.arbitrary β)
/-- At `bayesOptimalDecoder`, `repCrossEntropyCost` equals $H(Y) - I(T; Y)$. -/
theorem repCrossEntropyCost_bayesOptimalDecoder [Nonempty β] (pXY : PMF (α × β))
    (qTgivenX : α → PMF γ) :
    repCrossEntropyCost pXY qTgivenX (bayesOptimalDecoder pXY qTgivenX) =
      pmfShannonEntropyReal (pXY.map Prod.snd) -
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (repJointPMF pXY qTgivenX).toMeasure).toReal := by
  have hmatch : ∀ (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      bayesOptimalDecoder pXY qTgivenX t = repPosteriorPMF pXY qTgivenX t ht := fun t ht ↦ by
    classical simp [bayesOptimalDecoder, ht]
  have heq := (entropy_sub_repCrossEntropyCost_eq_mutualInfo_iff pXY qTgivenX
    (bayesOptimalDecoder pXY qTgivenX) (fun t ht ↦ by rw [hmatch t ht])).2 hmatch
  linarith
/-- **Proposition 1 optimization equivalence (`prop:min_jce_max_ity`)** on finite `PMF`s. -/
theorem repCrossEntropyCost_bayesOptimalDecoder_le_iff [Nonempty β]
    (pXY : PMF (α × β)) (qTgivenX₁ qTgivenX₂ : α → PMF γ) :
    repCrossEntropyCost pXY qTgivenX₁ (bayesOptimalDecoder pXY qTgivenX₁) ≤
        repCrossEntropyCost pXY qTgivenX₂ (bayesOptimalDecoder pXY qTgivenX₂) ↔
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (repJointPMF pXY qTgivenX₂).toMeasure).toReal ≤
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (repJointPMF pXY qTgivenX₁).toMeasure).toReal := by
  rw [repCrossEntropyCost_bayesOptimalDecoder, repCrossEntropyCost_bayesOptimalDecoder]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
end CrossEntropyAndMutualInfo

section MarkovEncoderBridge
universe u v
/-- Canonical `MarkovEncoder` associated to a discrete transition family `qTgivenX : α → PMF γ`. -/
def pmfMarkovEncoder {α : Type u} {γ : Type (max u v)}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (qTgivenX : α → PMF γ) : MarkovEncoder.{u, v} α where
  Rep := γ
  kernel := Kernel.ofFunOfCountable fun x ↦ (qTgivenX x).toMeasure
  instMarkov := ⟨fun x ↦ by change IsProbabilityMeasure (qTgivenX x).toMeasure; infer_instance⟩
/-- `ibJointMeasure` of `pmfMarkovEncoder qTgivenX` equals `(repJointPMF pXY qTgivenX).toMeasure`.
-/
theorem ibJointMeasure_pmfMarkovEncoder {α : Type u} {β : Type v} {γ : Type (max u v)}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Finite γ] [MeasurableSpace γ] [StandardBorelSpace γ] [MeasurableSingletonClass γ]
    [Nonempty γ] (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) :
    ibJointMeasure pXY.toMeasure (pmfMarkovEncoder.{u, v} qTgivenX) =
      (repJointPMF pXY qTgivenX).toMeasure := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  dsimp only [pmfMarkovEncoder]
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun x ↦ (qTgivenX x).toMeasure) :=
    ⟨fun x ↦ by change IsProbabilityMeasure (qTgivenX x).toMeasure; infer_instance⟩
  refine Measure.ext fun s _ ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ⟨⟨x, y⟩, t⟩ _ ↦ ?_
  rw [(repJointPMF pXY qTgivenX).toMeasure_apply_singleton _ (measurableSet_singleton _),
    repJointPMF_apply, ibJointMeasure_def, Measure.compProd_apply (measurableSet_singleton _),
    lintegral_fintype, Finset.sum_eq_single (x, y)]
  · rw [pXY.toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm]; congr 1
    rw [Kernel.comap_apply,
      show Prod.mk (x, y) ⁻¹' ({((x, y), t)} : Set ((α × β) × γ)) = {t} by ext t'; simp]
    exact (qTgivenX x).toMeasure_apply_singleton t (measurableSet_singleton t)
  · rintro ⟨x', y'⟩ _ hne; rw [Kernel.comap_apply]
    change (qTgivenX x').toMeasure (Prod.mk (x', y') ⁻¹' ({((x, y), t)} : Set ((α × β) × γ))) *
      pXY.toMeasure {(x', y')} = 0
    rw [show Prod.mk (x', y') ⁻¹' ({((x, y), t)} : Set ((α × β) × γ)) = ∅ by
      ext t'; simp [hne], measure_empty, zero_mul]
  · simp
/-- **Proposition 1 bound for `ibRelevance` (`prop:min_jce_max_ity`)** on finite `PMF`s. -/
theorem entropy_sub_repCrossEntropyCost_le_ibRelevance
    {α : Type u} {β : Type v} {γ : Type (max u v)}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [StandardBorelSpace γ] [MeasurableSingletonClass γ]
    [Nonempty γ] (pXY : PMF (α × β)) (qTgivenX : α → PMF γ) (qYhatGivenT : γ → PMF β)
    (hsupp : ∀ (t : γ) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatGivenT t).support) :
    pmfShannonEntropyReal (pXY.map Prod.snd) - repCrossEntropyCost pXY qTgivenX qYhatGivenT ≤
      ibRelevance pXY.toMeasure (pmfMarkovEncoder.{u, v} qTgivenX) := by
  rw [ibRelevance_def, ibJointMeasure_pmfMarkovEncoder]
  exact entropy_sub_repCrossEntropyCost_le_mutualInfo pXY qTgivenX qYhatGivenT hsupp
end MarkovEncoderBridge
end FinitePMFSpecialization

/-! ### Nuisance variables and Achille–Soatto DPI bounds (Definition 8) -/

section NuisanceAndDPI
variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
/-- **Definition 8 (`def:nuisance`)**: `Ξ` is a nuisance for `Y` under `P` if $I_P(\Xi; Y) = 0$. -/
def IsNuisance (P : Measure Ω) (Ξ : Ω → δ) (Y : Ω → β) : Prop := mutualInfoRV Ξ Y P = 0
lemma isNuisance_def (P : Measure Ω) (Ξ : Ω → δ) (Y : Ω → β) :
    IsNuisance P Ξ Y = (mutualInfoRV Ξ Y P = 0) := rfl
@[simp] lemma isNuisance_iff (P : Measure Ω) (Ξ : Ω → δ) (Y : Ω → β) :
    IsNuisance P Ξ Y ↔ mutualInfoRV Ξ Y P = 0 := Iff.rfl
/-- **Definition 8 independence equivalence (`def:nuisance`)**: `IsNuisance P Ξ Y ↔ Ξ ⟂ᵢ[P] Y`. -/
theorem isNuisance_iff_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {Ξ : Ω → δ} {Y : Ω → β} (hΞ : AEMeasurable Ξ P) (hY : AEMeasurable Y P) :
    IsNuisance P Ξ Y ↔ Ξ ⟂ᵢ[P] Y := mutualInfoRV_eq_zero_iff_indepFun hΞ hY
/-- Symmetry of the nuisance relation (`IsNuisance P Ξ Y ↔ IsNuisance P Y Ξ`). -/
theorem isNuisance_symm {P : Measure Ω} [IsProbabilityMeasure P]
    {Ξ : Ω → δ} {Y : Ω → β} (hΞ : AEMeasurable Ξ P) (hY : AEMeasurable Y P) :
    IsNuisance P Ξ Y ↔ IsNuisance P Y Ξ := by
  rw [isNuisance_iff, isNuisance_iff, mutualInfoRV_comm hΞ hY]
/-- **Achille–Soatto nuisance compression bound (`sec:ib_supervised_learning`, L220)**: along
$(\Xi, Y) \leftrightarrow X \leftrightarrow T$, $I_P(\Xi; T) \le I_P(X; T)$. -/
theorem mutualInfoRV_nuisance_le_of_condIndepFun
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    [StandardBorelSpace δ] [Nonempty δ] {Ξ : Ω → δ} {X : Ω → α} {Y : Ω → β} {T : Ω → γ}
    (hΞ : Measurable Ξ) (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      (fun ω ↦ (Ξ ω, Y ω)) T P) :
    mutualInfoRV Ξ T P ≤ mutualInfoRV X T P := by
  rw [mutualInfoRV_comm hΞ.aemeasurable hT.aemeasurable]
  exact (mutualInfoRV_comp_le hT.aemeasurable (hΞ.prodMk hY).aemeasurable measurable_id
    measurable_fst).trans (mutualInfoRV_le_left_of_condIndepFun hX (hΞ.prodMk hY) hT hmarkov)
/-- **Strengthened Achille–Soatto nuisance decomposition bound**: when `IsNuisance P Ξ Y` and
$(\Xi, Y) \leftrightarrow X \leftrightarrow T$, $I_P(\Xi; T) + I_P(T; Y) \le I_P(X; T)$. -/
theorem mutualInfoRV_nuisance_add_le_of_condIndepFun
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    [StandardBorelSpace δ] [Nonempty δ] {Ξ : Ω → δ} {X : Ω → α} {Y : Ω → β} {T : Ω → γ}
    (hΞ : Measurable Ξ) (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T)
    (hnuis : IsNuisance P Ξ Y)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      (fun ω ↦ (Ξ ω, Y ω)) T P) :
    mutualInfoRV Ξ T P + mutualInfoRV T Y P ≤ mutualInfoRV X T P := by
  have hind : Ξ ⟂ᵢ[P] Y := (isNuisance_iff_indepFun hΞ.aemeasurable hY.aemeasurable).1 hnuis
  have hcond : mutualInfoRV Ξ T P ≤ condMutualInfoRV T Ξ Y P := by
    rw [← condMutualInfoRV_comm (P := P) hΞ.aemeasurable hT.aemeasurable hY.aemeasurable]
    exact mutualInfoRV_le_condMutualInfoRV_of_indepFun (P := P) hΞ.aemeasurable hT.aemeasurable
      hY.aemeasurable hind
  calc mutualInfoRV Ξ T P + mutualInfoRV T Y P
      ≤ condMutualInfoRV T Ξ Y P + mutualInfoRV T Y P := by gcongr
    _ = mutualInfoRV T (fun ω ↦ (Ξ ω, Y ω)) P := (add_comm _ _).trans
        (mutualInfoRV_prod_right_eq_add (P := P) hT.aemeasurable hΞ.aemeasurable
          hY.aemeasurable).symm
    _ ≤ mutualInfoRV X T P := mutualInfoRV_le_left_of_condIndepFun hX (hΞ.prodMk hY) hT hmarkov
end NuisanceAndDPI

/-! ### Non-vacuity witnesses on continuous `ℝ` and discrete `Bool` -/

section NonVacuityWitness
private def boolDiagPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun xy ↦ if xy.1 = xy.2 then (2⁻¹ : ℝ≥0∞) else 0) (by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [ENNReal.inv_two_add_inv_two])
/-- **Intended-domain continuous-input / continuous-representation non-vacuity witness on `ℝ`**:
exhibits a law `ρ` on `ℝ × Bool` with continuous input `X ∈ ℝ`, encoder `T : MarkovEncoder ℝ`
with `T.Rep = ℝ`, and decoders `qEq, qStrict` satisfying `0 < ibRelevance ρ T`, equality at
`qEq`, and strict inequality with `0 < discreteTargetCrossEntropyCost ρ T qStrict` at `qStrict`. -/
theorem exists_real_discreteTargetCrossEntropyCost_strict_and_eq :
    ∃ (ρ : Measure (ℝ × Bool)) (_ : IsProbabilityMeasure ρ)
      (T : MarkovEncoder.{0, 0} ℝ) (qEq qStrict : Kernel T.Rep Bool)
      (_ : IsMarkovKernel qEq) (_ : IsMarkovKernel qStrict),
      T.Rep = ℝ ∧
      (∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qEq t) ∧
      (∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qStrict t) ∧
      Integrable (fun ω ↦ -Real.log ((qEq (ibT T ω)).real {ibY T ω})) (ibJointMeasure ρ T) ∧
      Integrable (fun ω ↦ -Real.log ((qStrict (ibT T ω)).real {ibY T ω})) (ibJointMeasure ρ T) ∧
      0 < ibRelevance ρ T ∧ 0 < discreteTargetCrossEntropyCost ρ T qStrict ∧
      shannonEntropyReal ρ.snd - discreteTargetCrossEntropyCost ρ T qEq = ibRelevance ρ T ∧
      shannonEntropyReal ρ.snd - discreteTargetCrossEntropyCost ρ T qStrict < ibRelevance ρ T := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hf_meas : Measurable f := by fun_prop
  let ρ : Measure (ℝ × Bool) := diagonalBoolMeasure.map (Prod.map f id)
  have : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.map_apply (hf_meas.prodMap measurable_id) .univ, Set.preimage_univ, measure_univ]⟩
  let T : MarkovEncoder.{0, 0} ℝ := { Rep := ℝ, kernel := Kernel.deterministic id measurable_id }
  let qEq : Kernel T.Rep Bool := ibPosteriorKernel ρ T
  let qStrict : Kernel T.Rep Bool := Kernel.const T.Rep uniformBoolMeasure
  have : IsProbabilityMeasure (ibJointMeasure ρ T) := instIsProbabilityMeasureIbJointMeasure ρ T
  have : IsProbabilityMeasure (ibTYMeasure ρ T) := instIsProbabilityMeasureIbTYMeasure ρ T
  have hHY : shannonEntropyReal ρ.snd = Real.log 2 := by
    have hρ_snd : ρ.snd = uniformBoolMeasure := by
      rw [Measure.snd, Measure.map_map measurable_snd (hf_meas.prodMap measurable_id)]
      exact snd_diagonalBoolMeasure
    rw [hρ_snd, shannonEntropyReal_def, Fintype.sum_bool]
    have hhalf : ∀ b : Bool, uniformBoolMeasure.real {b} = (2 : ℝ)⁻¹ := fun b ↦ by
      rw [Measure.real, uniformBoolMeasure_singleton]; simp
    simp only [hhalf, Real.negMulLog, Real.log_inv]; ring
  let g : ℝ → Bool := fun x ↦ if x ∈ Set.Ici (0 : ℝ) then true else false
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hgf : ∀ b : Bool, g (f b) = b := fun b ↦ by cases b <;> simp [f, g]
  have hTY_map : (ibTYMeasure ρ T).map (Prod.map g id) = diagonalBoolMeasure := by
    have hm1 : Measurable (fun ω : (ℝ × Bool) × T.Rep ↦ (ibT T ω, ibY T ω)) :=
      (measurable_ibT T).prodMk (measurable_ibY T)
    rw [ibTYMeasure_def, Measure.map_map (hg_meas.prodMap measurable_id) hm1]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply ((hg_meas.prodMap measurable_id).comp hm1) hs, ibJointMeasure_def,
      Measure.compProd_apply (((hg_meas.prodMap measurable_id).comp hm1) hs),
      lintegral_map (Kernel.measurable_kernel_prodMk_left
        (((hg_meas.prodMap measurable_id).comp hm1) hs)) (hf_meas.prodMap measurable_id),
      ← lintegral_indicator_one hs]
    refine lintegral_congr fun ⟨b₁, b₂⟩ ↦ ?_; dsimp only [Prod.map, id, T]
    rw [Kernel.comap_apply, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurable_prodMk_left
        (((hg_meas.prodMap measurable_id).comp hm1) hs))]
    by_cases hb : (b₁, b₂) ∈ s <;> simp [ibT_apply, ibY_apply, hgf, hb]
  have hMI_pos : 0 < ibRelevance ρ T := by
    have hMI_ge : ENNReal.ofReal (Real.log 2) ≤
        mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) := by
      rw [← mutualInfo_diagonalBoolMeasure, ← hTY_map, ← mutualInfo_ibTYMeasure]
      exact mutualInfo_map_prodMap_le _ hg_meas measurable_id
    rw [ibRelevance_def]
    have hlog_le : Real.log 2 ≤ (mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T)).toReal := by
      rw [← ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
      exact ENNReal.toReal_mono (mutualInfoRV_ibT_ibY_ne_top_of_finite_target ρ T) hMI_ge
    exact lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlog_le
  have hStrict_const : (fun ω : (ℝ × Bool) × T.Rep ↦
      -Real.log ((qStrict (ibT T ω)).real {ibY T ω})) = fun _ ↦ Real.log 2 := by
    funext ω; simp [qStrict, Measure.real, uniformBoolMeasure_singleton, Real.log_inv]
  have hStrict_cost : discreteTargetCrossEntropyCost ρ T qStrict = Real.log 2 := by
    rw [discreteTargetCrossEntropyCost_def, hStrict_const, integral_const, probReal_univ, one_smul]
  have : IsMarkovKernel (ibPosteriorKernel ρ T) := instIsMarkovKernelIbPosteriorKernel ρ T
  have hEq_int : Integrable (fun ω ↦ -Real.log ((qEq (ibT T ω)).real {ibY T ω}))
      (ibJointMeasure ρ T) := by
    have h := integrable_neg_log_kernelRnDeriv_ibPosteriorKernel ρ Measure.count T
      (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by simp)
      Integrable.of_finite (mutualInfoRV_ibT_ibY_ne_top_of_finite_target ρ T)
    simpa only [qEq, kernelRnDeriv_count_apply, Measure.real] using h
  exact ⟨ρ, inferInstance, T, qEq, qStrict, inferInstance, inferInstance,
    rfl, Filter.Eventually.of_forall fun _ ↦ Measure.AbsolutelyContinuous.rfl,
    Filter.Eventually.of_forall fun _ ↦ TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      fun b ↦ by simp [qStrict, uniformBoolMeasure_singleton],
    hEq_int, hStrict_const ▸ integrable_const _, hMI_pos,
    hStrict_cost ▸ Real.log_pos (by norm_num : (1 : ℝ) < 2),
    by linarith [discreteTargetCrossEntropyCost_ibPosteriorKernel ρ T],
    by linarith [hHY, hStrict_cost, hMI_pos]⟩
/-- **Intended-domain non-vacuity witness on `Bool`** (`FinitePMFSpecialization`). -/
theorem exists_bool_repCrossEntropyCost_strict_and_eq :
    ∃ (pXY : PMF (Bool × Bool)) (qTgivenX : Bool → PMF Bool)
      (qYhatEq qYhatStrict : Bool → PMF Bool),
      (∀ (t : Bool) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
        (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatEq t).support) ∧
      (∀ (t : Bool) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
        (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatStrict t).support) ∧
      0 < (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
        (repJointPMF pXY qTgivenX).toMeasure).toReal ∧
      0 < repCrossEntropyCost pXY qTgivenX qYhatStrict ∧
      pmfShannonEntropyReal (pXY.map Prod.snd) - repCrossEntropyCost pXY qTgivenX qYhatEq =
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (repJointPMF pXY qTgivenX).toMeasure).toReal ∧
      pmfShannonEntropyReal (pXY.map Prod.snd) - repCrossEntropyCost pXY qTgivenX qYhatStrict <
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (repJointPMF pXY qTgivenX).toMeasure).toReal := by
  let pXY := boolDiagPMF; let qTgivenX : Bool → PMF Bool := PMF.pure
  let qYhatEq : Bool → PMF Bool := PMF.pure
  let qYhatStrict : Bool → PMF Bool := fun _ ↦ PMF.uniformFintype Bool
  have hpY : pXY.map Prod.snd = PMF.uniformFintype Bool := by
    ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    cases b <;> simp [pXY, boolDiagPMF, PMF.uniformFintype_apply]
  have hqT : repMarginalPMF pXY qTgivenX = PMF.uniformFintype Bool := by
    ext t; rw [repMarginalPMF_apply_fintype]
    cases t <;> simp [pXY, boolDiagPMF, qTgivenX, PMF.uniformFintype_apply]
  have hpost : ∀ (t : Bool) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      repPosteriorPMF pXY qTgivenX t ht = PMF.pure t := fun t ht ↦ by
    ext y; rw [repPosteriorPMF_apply_fintype, hqT, PMF.uniformFintype_apply, Fintype.card_bool]
    have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    cases t <;> cases y <;> simp [pXY, boolDiagPMF, qTgivenX, h2]
  have hsuppEq : ∀ (t : Bool) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatEq t).support := fun t ht ↦ by
    rw [hpost t ht]
  have hsuppStrict : ∀ (t : Bool) (ht : repMarginalPMF pXY qTgivenX t ≠ 0),
      (repPosteriorPMF pXY qTgivenX t ht).support ⊆ (qYhatStrict t).support := fun _ _ ↦ by
    dsimp [qYhatStrict]; rw [PMF.support_uniformFintype]; exact Set.subset_univ _
  have hHY : pmfShannonEntropyReal (pXY.map Prod.snd) = Real.log 2 := by
    rw [hpY, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_bool, Nat.cast_ofNat]
  have hMI : (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
      (repJointPMF pXY qTgivenX).toMeasure).toReal = Real.log 2 := by
    rw [mutualInfoRV_repJointPMF_eq_entropy_sub_posterior, hHY]
    have h0 : (∑ t : Bool, if ht : repMarginalPMF pXY qTgivenX t ≠ 0 then
        (repMarginalPMF pXY qTgivenX t).toReal *
          pmfShannonEntropyReal (repPosteriorPMF pXY qTgivenX t ht) else 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        split_ifs with ht <;> [rw [hpost t ht, pmfShannonEntropyReal_pure, mul_zero]; rfl]
    linarith
  have heq := (entropy_sub_repCrossEntropyCost_eq_mutualInfo_iff pXY qTgivenX qYhatEq hsuppEq).2
    fun t ht ↦ (hpost t ht).symm
  have hlt : pmfShannonEntropyReal (pXY.map Prod.snd) -
      repCrossEntropyCost pXY qTgivenX qYhatStrict <
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (repJointPMF pXY qTgivenX).toMeasure).toReal :=
    lt_of_le_of_ne (entropy_sub_repCrossEntropyCost_le_mutualInfo pXY qTgivenX qYhatStrict
      hsuppStrict) fun hEq ↦ by
      have hall := (entropy_sub_repCrossEntropyCost_eq_mutualInfo_iff pXY qTgivenX qYhatStrict
        hsuppStrict).1 hEq
      have ht0 : repMarginalPMF pXY qTgivenX false ≠ 0 := by
        rw [hqT, PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
      have hval := congrArg (fun p : PMF Bool ↦ p true) (hpost false ht0 ▸ hall false ht0)
      simp [qYhatStrict, PMF.uniformFintype_apply] at hval
  exact ⟨pXY, qTgivenX, qYhatEq, qYhatStrict, hsuppEq, hsuppStrict,
    hMI ▸ Real.log_pos (by norm_num), by linarith [hHY, hMI, hlt], heq, hlt⟩
end NonVacuityWitness
end Papers.arxiv_1911_11000
end
