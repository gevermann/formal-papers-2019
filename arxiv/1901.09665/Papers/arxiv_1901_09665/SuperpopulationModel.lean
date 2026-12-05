module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Superpopulation Species Sampling and Structural Distribution

This module formalizes under standard Lean axioms the measure-theoretic superpopulation
species-sampling model on countable support $\mathbb{N}$ and its size-biased structural
distribution.

## Main declarations

* `Papers.arxiv_1901_09665.IsRandomDiscreteDist`,
  `Papers.arxiv_1901_09665.IsInfiniteDiscreteDist`: random discrete distributions $P = (P_j)$
  on $\mathbb{N}$ satisfying $P_j \ge 0$ and $\sum_j P_j = 1$ almost surely (and $P_j > 0$ a.s.
  in the strictly positive infinite-support case).
* `Papers.arxiv_1901_09665.speciesSampleKernel`,
  `Papers.arxiv_1901_09665.superpopJointMeasure`, `sampleProd_nonneg`, `sampleProd_le_one`:
  the Markov kernel generating conditionally i.i.d. samples of size $n$ from $P$, bounds on
  finite sample product weights, and the joint probability measure $\mu \otimes \kappa_n$ on
  $\Omega \times (\mathrm{Fin}\,n \to \mathbb{N})$.
* `Papers.arxiv_1901_09665.superpopFirstPickFreq`,
  `Papers.arxiv_1901_09665.structuralMeasure`: the population frequency $\tilde{P}_1 = P_{X_0}$
  of the first sampled individual and its law (the structural distribution), together with the
  size-biased expectation identities `lintegral_tsum_eq_structuralMeasure`,
  `lintegral_tsum_eq_structuralMeasure_of_zero`, and `integral_tsum_eq_structuralMeasure`.

## Source correspondence

* Structural distribution identity (§1, Eq. (6)):
  `IsInfiniteDiscreteDist.lintegral_tsum_eq_structuralMeasure`,
  `IsRandomDiscreteDist.lintegral_tsum_eq_structuralMeasure_of_zero`,
  `IsRandomDiscreteDist.integral_tsum_eq_structuralMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Finset

namespace Papers.arxiv_1901_09665

/-! ### 1. Random discrete distributions and species-sampling joint measure -/

/-- A measurable sequence $P : \Omega \to \mathbb{N} \to \mathbb{R}$ on a probability space
$(\Omega, \mu)$ is a random discrete distribution if $P_j \ge 0$ for all $j$ and $\sum_j P_j = 1$
$\mu$-almost everywhere. -/
def IsRandomDiscreteDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → ℕ → ℝ) :
    Prop :=
  IsProbabilityMeasure μ ∧ Measurable P ∧ ∀ᵐ ω ∂μ, (∀ j, 0 ≤ P ω j) ∧ HasSum (P ω) 1

/-- A random discrete distribution is strictly positive on $\mathbb{N}$ if additionally
$P_j > 0$ for every $j \in \mathbb{N}$ almost everywhere. -/
def IsInfiniteDiscreteDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → ℕ → ℝ) :
    Prop :=
  IsRandomDiscreteDist μ P ∧ ∀ᵐ ω ∂μ, ∀ j, 0 < P ω j

/-- Definitional unfolding of `IsRandomDiscreteDist`. -/
theorem isRandomDiscreteDist_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) :
    IsRandomDiscreteDist μ P ↔
      IsProbabilityMeasure μ ∧ Measurable P ∧ ∀ᵐ ω ∂μ, (∀ j, 0 ≤ P ω j) ∧ HasSum (P ω) 1 := by
  rfl

/-- Definitional unfolding of `IsInfiniteDiscreteDist`. -/
theorem isInfiniteDiscreteDist_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) :
    IsInfiniteDiscreteDist μ P ↔ IsRandomDiscreteDist μ P ∧ ∀ᵐ ω ∂μ, ∀ j, 0 < P ω j := by
  rfl

/-- Underlying probability-measure property of a random discrete distribution. -/
theorem IsRandomDiscreteDist.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) :
    IsProbabilityMeasure μ :=
  hP.1

/-- Measurability of a random discrete distribution $P : \Omega \to \mathbb{N} \to \mathbb{R}$. -/
theorem IsRandomDiscreteDist.measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) :
    Measurable P :=
  hP.2.1

/-- Almost-everywhere nonnegativity of the weights of a random discrete distribution. -/
theorem IsRandomDiscreteDist.ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) :
    ∀ᵐ ω ∂μ, ∀ j, 0 ≤ P ω j :=
  hP.2.2.mono fun _ h ↦ h.1

/-- Almost-everywhere unit sum of the weights of a random discrete distribution. -/
theorem IsRandomDiscreteDist.ae_hasSum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) :
    ∀ᵐ ω ∂μ, HasSum (P ω) 1 :=
  hP.2.2.mono fun _ h ↦ h.2

/-- Almost-everywhere upper bound $P_j \le 1$ for a random discrete distribution. -/
theorem IsRandomDiscreteDist.ae_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) :
    ∀ᵐ ω ∂μ, ∀ j, P ω j ≤ 1 := by
  filter_upwards [hP.2.2] with ω ⟨h0, hsum⟩ j
  exact (Summable.le_tsum hsum.summable j fun k _ ↦ h0 k).trans_eq hsum.tsum_eq

/-- Almost-everywhere `tsum` identity $\sum_j P_j = 1$ for a random discrete distribution. -/
theorem IsRandomDiscreteDist.ae_tsum_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) :
    ∀ᵐ ω ∂μ, ∑' j, P ω j = 1 :=
  hP.ae_hasSum.mono fun _ h ↦ h.tsum_eq

/-- Almost everywhere, a random discrete distribution has at least one strictly positive atom. -/
theorem IsRandomDiscreteDist.ae_exists_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) :
    ∀ᵐ ω ∂μ, ∃ j, 0 < P ω j := by
  filter_upwards [hP.2.2] with ω ⟨h0, hsum⟩
  by_contra! hall
  have hzero : ∀ j, P ω j = 0 := fun j ↦ le_antisymm (hall j) (h0 j)
  have h1 : (∑' j, P ω j) = 1 := hsum.tsum_eq
  simp [hzero] at h1

/-- Projection of `IsInfiniteDiscreteDist` to `IsRandomDiscreteDist`. -/
theorem IsInfiniteDiscreteDist.isRandomDiscreteDist {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsInfiniteDiscreteDist μ P) :
    IsRandomDiscreteDist μ P :=
  hP.1

/-- Almost-everywhere strict positivity of an infinite-support random discrete distribution. -/
theorem IsInfiniteDiscreteDist.ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsInfiniteDiscreteDist μ P) :
    ∀ᵐ ω ∂μ, ∀ j, 0 < P ω j :=
  hP.2

private def discreteSimplexSet : Set (ℕ → ℝ) :=
  {p : ℕ → ℝ | (∀ j, 0 ≤ p j) ∧ HasSum p 1}

private theorem measurableSet_discreteSimplexSet : MeasurableSet discreteSimplexSet := by
  have heq : discreteSimplexSet =
      {p : ℕ → ℝ | ∀ j, 0 ≤ p j} ∩
        {p : ℕ → ℝ | Tendsto (fun N ↦ ∑ j ∈ Finset.range N, p j) atTop (𝓝 1)} := by
    ext p
    simp only [discreteSimplexSet, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_congr_right fun h0 ↦ hasSum_iff_tendsto_nat_of_nonneg h0 1
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const (measurable_pi_apply j)
  · exact measurableSet_tendsto (𝓝 1) fun N ↦
      Finset.measurable_sum (Finset.range N) fun j _ ↦ measurable_pi_apply j

lemma hasSum_sampleProd {p : ℕ → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1) :
    ∀ n : ℕ, HasSum (fun x : Fin n → ℕ ↦ ∏ i : Fin n, p (x i)) 1
  | 0 => by
    have hsum := hasSum_fintype (fun x : Fin 0 → ℕ ↦ ∏ i : Fin 0, p (x i))
    have hval : (∑ x : Fin 0 → ℕ, ∏ i : Fin 0, p (x i)) = 1 := by
      rw [Fintype.sum_unique]
      simp
    rwa [hval] at hsum
  | n + 1 => by
    have ih := hasSum_sampleProd h0 h1 n
    have hnorm1 : Summable fun j ↦ ‖p j‖ := by
      simpa [Real.norm_of_nonneg (h0 _)] using h1.summable
    have hnormn : Summable fun y : Fin n → ℕ ↦ ‖∏ i : Fin n, p (y i)‖ := by
      refine Summable.congr ih.summable fun y ↦ ?_
      exact (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ h0 (y i))).symm
    have hsumm : Summable fun q : ℕ × (Fin n → ℕ) ↦ p q.1 * ∏ i : Fin n, p (q.2 i) :=
      summable_mul_of_summable_norm hnorm1 hnormn
    have hmul : HasSum (fun q : ℕ × (Fin n → ℕ) ↦ p q.1 * ∏ i : Fin n, p (q.2 i)) 1 := by
      simpa only [mul_one] using h1.mul ih hsumm
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) := (Fin.consEquiv fun _ ↦ ℕ).symm
    have hcons_prod : ∀ q : ℕ × (Fin n → ℕ),
        (∏ i : Fin (n + 1), p (e.symm q i)) = p q.1 * ∏ i : Fin n, p (q.2 i) := by
      rintro ⟨j, y⟩
      change (∏ i : Fin (n + 1), p (Fin.cons (α := fun _ ↦ ℕ) j y i)) =
        p j * ∏ i : Fin n, p (y i)
      rw [Fin.prod_univ_succ]
      rfl
    have hmul' : HasSum (fun q : ℕ × (Fin n → ℕ) ↦ ∏ i : Fin (n + 1), p (e.symm q i)) 1 :=
      hmul.congr_fun hcons_prod
    exact (Equiv.hasSum_iff e.symm).mp hmul'

lemma sampleProd_le_one {p : ℕ → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1)
    {n : ℕ} (x : Fin n → ℕ) :
    ∏ i : Fin n, p (x i) ≤ 1 := by
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦
    (Summable.le_tsum h1.summable j fun k _ ↦ h0 k).trans_eq h1.tsum_eq
  exact Finset.prod_le_one₀ (fun i _ ↦ h0 (x i)) (fun i _ ↦ hp1 (x i))

lemma sampleProd_nonneg {p : ℕ → ℝ} (h0 : ∀ j, 0 ≤ p j)
    {n : ℕ} (x : Fin n → ℕ) :
    0 ≤ ∏ i : Fin n, p (x i) :=
  Finset.prod_nonneg fun i _ ↦ h0 (x i)

private noncomputable def rawSampleKernel (n : ℕ) :
    ProbabilityTheory.Kernel (ℕ → ℝ) (Fin n → ℕ) :=
  ProbabilityTheory.Kernel.sum fun x : Fin n → ℕ ↦
    { toFun := fun p ↦ ENNReal.ofReal (∏ i : Fin n, p (x i)) • Measure.dirac x
      measurable' :=
        (ENNReal.measurable_ofReal.comp
          (Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply (x i))).smul_measure
          (Measure.dirac x) }

/-- Conditional i.i.d. species-sampling Markov kernel of sample size $n$: for any sequence
$p : \mathbb{N} \to \mathbb{R}$ on the countable probability simplex
$\{p \mid \forall j,\,0 \le p_j \land \sum_j p_j = 1\}$, assigns mass $\prod_{i=0}^{n-1} p_{x_i}$
to each sample tuple $x : \mathrm{Fin}\,n \to \mathbb{N}$, and defaults to the Dirac mass at
the constant zero tuple outside the simplex. -/
noncomputable def speciesSampleKernel (n : ℕ) :
    ProbabilityTheory.Kernel (ℕ → ℝ) (Fin n → ℕ) := by
  classical
  exact ProbabilityTheory.Kernel.piecewise measurableSet_discreteSimplexSet
    (rawSampleKernel n)
    (ProbabilityTheory.Kernel.const (ℕ → ℝ) (Measure.dirac (fun _ ↦ 0)))

/-- Evaluation of `speciesSampleKernel` on a valid discrete probability vector. -/
theorem speciesSampleKernel_apply_of_hasSum {n : ℕ} {p : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1) :
    speciesSampleKernel n p =
      Measure.sum (fun x : Fin n → ℕ ↦
        ENNReal.ofReal (∏ i : Fin n, p (x i)) • Measure.dirac x) := by
  classical
  have hp : p ∈ discreteSimplexSet := ⟨h0, h1⟩
  simp only [speciesSampleKernel, Kernel.piecewise_apply, hp, ↓reduceIte, rawSampleKernel,
    Kernel.sum_apply]
  rfl

/-- Evaluation of `speciesSampleKernel` outside the countable probability simplex. -/
theorem speciesSampleKernel_apply_of_not_hasSum {n : ℕ} {p : ℕ → ℝ}
    (hp : ¬ ((∀ j, 0 ≤ p j) ∧ HasSum p 1)) :
    speciesSampleKernel n p = Measure.dirac (fun _ ↦ 0) := by
  classical
  have hp' : p ∉ discreteSimplexSet := hp
  simp [speciesSampleKernel, Kernel.piecewise_apply, hp']

/-- `speciesSampleKernel n` is a Markov kernel for every sample size $n$. -/
instance isMarkovKernel_speciesSampleKernel (n : ℕ) :
    IsMarkovKernel (speciesSampleKernel n) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  by_cases hp : (∀ j, 0 ≤ p j) ∧ HasSum p 1
  · rw [speciesSampleKernel_apply_of_hasSum hp.1 hp.2, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    have hsum := hasSum_sampleProd hp.1 hp.2 n
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ sampleProd_nonneg hp.1 x) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]
  · rw [speciesSampleKernel_apply_of_not_hasSum hp]
    exact measure_univ

/-- Evaluation of `speciesSampleKernel` at a singleton sample tuple `{x}` for valid `p`. -/
@[simp, grind =]
theorem speciesSampleKernel_singleton_of_hasSum {n : ℕ} {p : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1) (x : Fin n → ℕ) :
    speciesSampleKernel n p {x} = ENNReal.ofReal (∏ i : Fin n, p (x i)) := by
  rw [speciesSampleKernel_apply_of_hasSum h0 h1,
    Measure.sum_apply _ (measurableSet_singleton x)]
  rw [tsum_eq_single x]
  · simp [smul_apply]
  · intro y hy
    simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x), hy]

/-- Evaluation of `speciesSampleKernel` on an arbitrary set
$S \subseteq (\mathrm{Fin}\,n \to \mathbb{N})$ for valid $p$. -/
theorem speciesSampleKernel_apply_set_of_hasSum {n : ℕ} {p : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1) (S : Set (Fin n → ℕ)) :
    speciesSampleKernel n p S =
      ∑' x : Fin n → ℕ, S.indicator (fun x ↦ ENNReal.ofReal (∏ i : Fin n, p (x i))) x := by
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [speciesSampleKernel_apply_of_hasSum h0 h1, Measure.sum_apply _ hS]
  congr 1 with x
  by_cases hx : x ∈ S <;> simp [smul_apply, Measure.dirac_apply' _ hS, hx]

/-- Lebesgue integral against `speciesSampleKernel` for valid $p$. -/
theorem lintegral_speciesSampleKernel_of_hasSum {n : ℕ} {p : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1) (g : (Fin n → ℕ) → ℝ≥0∞) :
    ∫⁻ x, g x ∂speciesSampleKernel n p =
      ∑' x : Fin n → ℕ, ENNReal.ofReal (∏ i : Fin n, p (x i)) * g x := by
  have hg : Measurable g := measurable_of_countable g
  rw [speciesSampleKernel_apply_of_hasSum h0 h1, lintegral_sum_measure]
  congr 1 with x
  rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]

/-- Bochner integral against `speciesSampleKernel` for valid $p$. -/
theorem integral_speciesSampleKernel_of_hasSum {n : ℕ} {p : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1) (g : (Fin n → ℕ) → ℝ) :
    ∫ x, g x ∂speciesSampleKernel n p =
      ∑' x : Fin n → ℕ, (∏ i : Fin n, p (x i)) * g x := by
  rw [speciesSampleKernel_apply_of_hasSum h0 h1]
  have hc : ∀ x : Fin n → ℕ, ENNReal.ofReal (∏ i : Fin n, p (x i)) ≠ ∞ :=
    fun _ ↦ ENNReal.ofReal_ne_top
  simpa only [Function.id_def, ENNReal.toReal_ofReal (sampleProd_nonneg h0 _), smul_eq_mul] using
    (integral_sum_dirac (f := g) (x := fun x : Fin n → ℕ ↦ x) hc)

/-- The superpopulation joint measure on $\Omega \times (\mathrm{Fin}\,n \to \mathbb{N})$, defined
as the composition-product $\mu \otimes (\kappa_n \circ P)$ when $P$ is measurable and $0$
otherwise. -/
noncomputable def superpopJointMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) (n : ℕ) : Measure (Ω × (Fin n → ℕ)) := by
  classical
  exact if hP : Measurable P then
    μ ⊗ₘ ProbabilityTheory.Kernel.comap (speciesSampleKernel n) P hP
  else 0

/-- Definitional unfolding of `superpopJointMeasure`. -/
theorem superpopJointMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) (n : ℕ)
    (d : Decidable (Measurable P)) :
    superpopJointMeasure μ P n =
      @dite _ (Measurable P) d
        (fun hP ↦ μ ⊗ₘ ProbabilityTheory.Kernel.comap (speciesSampleKernel n) P hP)
        (fun _ ↦ 0) := by
  classical
  unfold superpopJointMeasure
  by_cases hP : Measurable P
  · rw [dite_eq_left hP, dite_eq_left hP]
  · rw [dite_eq_right hP, dite_eq_right hP]

/-- Simplification of `superpopJointMeasure` when $P$ is measurable. -/
theorem superpopJointMeasure_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : Measurable P) (n : ℕ) :
    superpopJointMeasure μ P n =
      μ ⊗ₘ ProbabilityTheory.Kernel.comap (speciesSampleKernel n) P hP := by
  classical
  unfold superpopJointMeasure
  exact dite_eq_left hP

/-- Under a random discrete distribution $P$, the joint superpopulation measure of sample size $n$
is a probability measure. -/
theorem IsRandomDiscreteDist.isProbabilityMeasure_superpopJointMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (n : ℕ) :
    IsProbabilityMeasure (superpopJointMeasure μ P n) := by
  let _ := hP.isProbabilityMeasure
  rw [superpopJointMeasure_of_measurable hP.measurable]
  infer_instance

/-- Lebesgue integral formula for `superpopJointMeasure`. -/
theorem IsRandomDiscreteDist.lintegral_superpopJointMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} {f : Ω × (Fin n → ℕ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂superpopJointMeasure μ P n =
      ∫⁻ ω, (∑' x : Fin n → ℕ, ENNReal.ofReal (∏ i : Fin n, P ω (x i)) * f (ω, x)) ∂μ := by
  let _ := hP.isProbabilityMeasure
  rw [superpopJointMeasure_of_measurable hP.measurable, Measure.lintegral_compProd hf]
  refine lintegral_congr_ae ?_
  filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
  rw [Kernel.comap_apply, lintegral_speciesSampleKernel_of_hasSum h0 h1]

lemma integrable_sampleProd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P)
    {n : ℕ} (x : Fin n → ℕ) :
    Integrable (fun ω ↦ ∏ i : Fin n, P ω (x i)) μ := by
  let _ := hP.isProbabilityMeasure
  have hmeas : Measurable fun ω ↦ ∏ i : Fin n, P ω (x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_pi_apply (x i)).comp hP.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
  rw [Real.norm_of_nonneg (sampleProd_nonneg h0 x)]
  exact sampleProd_le_one h0 h1 x

/-- Joint probability of observing an exact sample tuple $x : \mathrm{Fin}\,n \to \mathbb{N}$:
$\mathbb{P}(X = x) = \int_\Omega \prod_{i=0}^{n-1} P_\omega(x_i)\,d\mu(\omega)$. -/
theorem IsRandomDiscreteDist.superpopJointMeasure_real_univ_prod_singleton
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (x : Fin n → ℕ) :
    (superpopJointMeasure μ P n).real (Set.univ ×ˢ {x}) =
      ∫ ω, (∏ i : Fin n, P ω (x i)) ∂μ := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  rw [measureReal_def, superpopJointMeasure_of_measurable hP.measurable,
    Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton x),
    setLIntegral_univ]
  have hae : (fun ω ↦ Kernel.comap (speciesSampleKernel n) P hP.measurable ω {x}) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (∏ i : Fin n, P ω (x i)) := by
    filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
    exact speciesSampleKernel_singleton_of_hasSum h0 h1 x
  rw [lintegral_congr_ae hae,
    ← integral_eq_lintegral_of_nonneg_ae (hP.ae_nonneg.mono fun ω h0 ↦ sampleProd_nonneg h0 x)
      (integrable_sampleProd hP x).aestronglyMeasurable]

/-- Marginal probability of a sample event $S \subseteq (\mathrm{Fin}\,n \to \mathbb{N})$ under
`superpopJointMeasure`. -/
theorem IsRandomDiscreteDist.superpopJointMeasure_real_preimage_snd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (S : Set (Fin n → ℕ)) :
    (superpopJointMeasure μ P n).real (Prod.snd ⁻¹' S) =
      ∫ ω, (∑' x : Fin n → ℕ, S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x) ∂μ := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hpre : (Prod.snd ⁻¹' S : Set (Ω × (Fin n → ℕ))) = Set.univ ×ˢ S := by
    ext z; simp
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [hpre, measureReal_def, superpopJointMeasure_of_measurable hP.measurable,
    Measure.compProd_apply_prod MeasurableSet.univ hS, setLIntegral_univ]
  have hae : (fun ω ↦ Kernel.comap (speciesSampleKernel n) P hP.measurable ω S) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal
        (∑' x : Fin n → ℕ, S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x) := by
    filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
    rw [Kernel.comap_apply, speciesSampleKernel_apply_set_of_hasSum h0 h1 S]
    have hsumS : Summable fun x : Fin n → ℕ ↦
        S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x :=
      Summable.of_nonneg_of_le
        (fun x ↦ Set.indicator_nonneg (fun y _ ↦ sampleProd_nonneg h0 y) x)
        (fun x ↦ Set.indicator_le_self' (fun y _ ↦ sampleProd_nonneg h0 y) x)
        (hasSum_sampleProd h0 h1 n).summable
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ Set.indicator_nonneg (fun y _ ↦ sampleProd_nonneg h0 y) x) hsumS]
    congr 1 with x
    by_cases hx : x ∈ S <;> simp [hx]
  have h_ae_eq_toReal :
      (fun ω ↦ ∑' x : Fin n → ℕ, S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x) =ᵐ[μ]
      fun ω ↦ (∑' x : Fin n → ℕ,
        ENNReal.ofReal (S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x)).toReal := by
    filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
    have hsumS : Summable fun x : Fin n → ℕ ↦
        S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x :=
      Summable.of_nonneg_of_le
        (fun x ↦ Set.indicator_nonneg (fun y _ ↦ sampleProd_nonneg h0 y) x)
        (fun x ↦ Set.indicator_le_self' (fun y _ ↦ sampleProd_nonneg h0 y) x)
        (hasSum_sampleProd h0 h1 n).summable
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ Set.indicator_nonneg (fun y _ ↦ sampleProd_nonneg h0 y) x) hsumS,
      ENNReal.toReal_ofReal (tsum_nonneg fun x ↦
        Set.indicator_nonneg (fun y _ ↦ sampleProd_nonneg h0 y) x)]
  have haestrong : AEStronglyMeasurable
      (fun ω ↦ ∑' x : Fin n → ℕ, S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x) μ := by
    have hm : Measurable fun ω ↦ (∑' x : Fin n → ℕ,
        ENNReal.ofReal (S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x)).toReal := by
      refine (Measurable.tsum fun x ↦ ?_).ennreal_toReal
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx]
        exact ENNReal.measurable_ofReal.comp
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (measurable_pi_apply (x i)).comp hP.measurable)
      · simp [Set.indicator_of_notMem hx]
    exact hm.aestronglyMeasurable.congr h_ae_eq_toReal.symm
  rw [lintegral_congr_ae hae,
    ← integral_eq_lintegral_of_nonneg_ae
      (hP.ae_nonneg.mono fun ω h0 ↦
        tsum_nonneg fun x ↦ Set.indicator_nonneg (fun y _ ↦ sampleProd_nonneg h0 y) x)
      haestrong]

/-- Finite-set version of `superpopJointMeasure_real_preimage_snd`. -/
theorem IsRandomDiscreteDist.superpopJointMeasure_real_preimage_snd_finset
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (F : Finset (Fin n → ℕ)) :
    (superpopJointMeasure μ P n).real (Prod.snd ⁻¹' (F : Set (Fin n → ℕ))) =
      ∑ x ∈ F, ∫ ω, (∏ i : Fin n, P ω (x i)) ∂μ := by
  rw [hP.superpopJointMeasure_real_preimage_snd (F : Set (Fin n → ℕ)),
    ← integral_finsetSum F fun x _ ↦ integrable_sampleProd hP x]
  refine integral_congr_ae ?_
  filter_upwards with ω
  rw [tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [hx]
  · intro x hx
    simp [hx]

private lemma setIntegral_superpopJointMeasure_singleton
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (x : Fin n → ℕ)
    {g : Ω × (Fin n → ℕ) → ℝ}
    (hg : IntegrableOn g (Set.univ ×ˢ {x}) (superpopJointMeasure μ P n)) :
    ∫ z in Set.univ ×ˢ {x}, g z ∂superpopJointMeasure μ P n =
      ∫ ω, (∏ i : Fin n, P ω (x i)) * g (ω, x) ∂μ := by
  let _ := hP.isProbabilityMeasure
  rw [superpopJointMeasure_of_measurable hP.measurable] at hg ⊢
  rw [Measure.setIntegral_compProd MeasurableSet.univ (measurableSet_singleton x) hg,
    setIntegral_univ]
  refine integral_congr_ae ?_
  filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
  rw [Kernel.comap_apply, speciesSampleKernel_apply_of_hasSum h0 h1]
  have hrestr : (Measure.sum fun y : Fin n → ℕ ↦
      ENNReal.ofReal (∏ i : Fin n, P ω (y i)) • Measure.dirac y).restrict {x} =
      ENNReal.ofReal (∏ i : Fin n, P ω (x i)) • Measure.dirac x := by
    ext T hT
    rw [Measure.restrict_apply hT, Measure.sum_apply _ (hT.inter (measurableSet_singleton x)),
      smul_apply, Measure.dirac_apply' _ hT, smul_eq_mul]
    rw [tsum_eq_single x]
    · by_cases hxT : x ∈ T <;>
        simp [smul_apply, hxT]
    · intro y hy
      simp [smul_apply, Measure.dirac_apply' _ (hT.inter (measurableSet_singleton x)), hy]
  rw [hrestr, integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (sampleProd_nonneg h0 x)]

/-- Decomposition of a set integral over `Prod.snd ⁻¹' S` for a bounded measurable real-valued
integrand under `superpopJointMeasure`. -/
theorem IsRandomDiscreteDist.setIntegral_superpopJointMeasure_preimage_snd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (S : Set (Fin n → ℕ))
    {g : Ω × (Fin n → ℕ) → ℝ}
    (hg_meas : AEStronglyMeasurable g (superpopJointMeasure μ P n))
    {C : ℝ} (hg_bound : ∀ᵐ z ∂superpopJointMeasure μ P n, ‖g z‖ ≤ C) :
    ∫ z in Prod.snd ⁻¹' S, g z ∂superpopJointMeasure μ P n =
      ∑' x : S, ∫ ω, (∏ i : Fin n, P ω (x.1 i)) * g (ω, x.1) ∂μ := by
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hg_int : Integrable g (superpopJointMeasure μ P n) :=
    Integrable.of_bound hg_meas C hg_bound
  have hunion : (Prod.snd ⁻¹' S : Set (Ω × (Fin n → ℕ))) =
      ⋃ x : S, Set.univ ×ˢ ({x.1} : Set (Fin n → ℕ)) := by
    ext ⟨ω, y⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_univ,
      Set.mem_singleton_iff, true_and, Subtype.exists]
    exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨x, hx, hyx⟩ ↦ hyx ▸ hx⟩
  have hmeas_cyl : ∀ x : S, MeasurableSet ((Set.univ : Set Ω) ×ˢ ({x.1} : Set (Fin n → ℕ))) :=
    fun x ↦ MeasurableSet.univ.prod (measurableSet_singleton x.1)
  have hdisj : Pairwise fun x y : S ↦
      Disjoint ((Set.univ : Set Ω) ×ˢ ({x.1} : Set (Fin n → ℕ)))
        ((Set.univ : Set Ω) ×ˢ ({y.1} : Set (Fin n → ℕ))) := by
    intro x y hxy
    rw [Set.disjoint_left]
    rintro ⟨_, z⟩ ⟨_, hzx⟩ ⟨_, hzy⟩
    exact hxy (Subtype.ext (hzx.symm.trans hzy))
  rw [hunion, integral_iUnion hmeas_cyl hdisj hg_int.integrableOn]
  congr 1 with x
  exact setIntegral_superpopJointMeasure_singleton hP x.1 hg_int.integrableOn

/-! ### 2. Size-biased first pick $\tilde{P}_1$ and structural distribution -/

/-- Population frequency $\tilde{P}_1 = P_\omega(x_0)$ of the species observed in the first draw
of a sample of size $n > 0$. -/
def superpopFirstPickFreq {Ω : Type*} (P : Ω → ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (z : Ω × (Fin n → ℕ)) : ℝ :=
  P z.1 (z.2 ⟨0, hn⟩)

/-- Definitional unfolding of `superpopFirstPickFreq`. -/
@[simp, grind =]
theorem superpopFirstPickFreq_apply {Ω : Type*} (P : Ω → ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (z : Ω × (Fin n → ℕ)) :
    superpopFirstPickFreq P hn z = P z.1 (z.2 ⟨0, hn⟩) := by
  rfl

/-- Measurability of `superpopFirstPickFreq` whenever $P$ is measurable. -/
theorem measurable_superpopFirstPickFreq {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ℕ → ℝ} (hP : Measurable P) {n : ℕ} (hn : 0 < n) :
    Measurable (superpopFirstPickFreq P hn) := by
  have heval : Measurable fun q : (ℕ → ℝ) × ℕ ↦ q.1 q.2 :=
    measurable_from_prod_countable_left fun j ↦ measurable_pi_apply j
  exact heval.comp ((hP.comp measurable_fst).prodMk
    ((measurable_pi_apply (⟨0, hn⟩ : Fin n)).comp measurable_snd))

/-- The structural distribution of a random discrete superpopulation $(P_j)_{j \ge 0}$, defined
as the law of the first size-biased pick $\tilde{P}_1 = P_{X_0}$ under a sample of size $1$. -/
noncomputable def structuralMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) : Measure ℝ :=
  (superpopJointMeasure μ P 1).map (superpopFirstPickFreq P Nat.one_pos)

/-- Definitional unfolding of `structuralMeasure`. -/
theorem structuralMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) :
    structuralMeasure μ P =
      (superpopJointMeasure μ P 1).map (superpopFirstPickFreq P Nat.one_pos) := by
  rfl

/-- Under a random discrete distribution $P$, `structuralMeasure μ P` is a probability measure
on $\mathbb{R}$. -/
theorem IsRandomDiscreteDist.isProbabilityMeasure_structuralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) :
    IsProbabilityMeasure (structuralMeasure μ P) := by
  let _ := hP.isProbabilityMeasure_superpopJointMeasure 1
  rw [structuralMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_superpopFirstPickFreq hP.measurable Nat.one_pos).aemeasurable).mpr inferInstance

/-- Lebesgue integral against `structuralMeasure μ P`:
$\int_{\mathbb{R}} g(q)\,d\nu(q) =
  \int_\Omega \sum_{j=0}^\infty P_\omega(j)\,g(P_\omega(j))\,d\mu(\omega)$. -/
theorem IsRandomDiscreteDist.lintegral_structuralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂structuralMeasure μ P =
      ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (P ω j) * g (P ω j)) ∂μ := by
  rw [structuralMeasure_def,
    lintegral_map hg (measurable_superpopFirstPickFreq hP.measurable Nat.one_pos),
    hP.lintegral_superpopJointMeasure
      (f := fun z ↦ g (superpopFirstPickFreq P Nat.one_pos z))
      (hg.comp (measurable_superpopFirstPickFreq hP.measurable Nat.one_pos))]
  refine lintegral_congr_ae ?_
  filter_upwards with ω
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  rw [← e.tsum_eq]
  congr 1 with x
  simp [e, superpopFirstPickFreq]

/-- For every positive sample size $n > 0$, `superpopFirstPickFreq P hn` has law
`structuralMeasure μ P` under `superpopJointMeasure μ P n`. -/
theorem IsRandomDiscreteDist.hasLaw_superpopFirstPickFreq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (hn : 0 < n) :
    HasLaw (superpopFirstPickFreq P hn) (structuralMeasure μ P) (superpopJointMeasure μ P n) := by
  have hm : Measurable (superpopFirstPickFreq P hn) :=
    measurable_superpopFirstPickFreq hP.measurable hn
  refine ⟨hm.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, ← lintegral_indicator_one hA,
    hP.lintegral_structuralMeasure (measurable_one.indicator hA),
    ← lintegral_indicator_one (hm hA),
    hP.lintegral_superpopJointMeasure
      (f := (superpopFirstPickFreq P hn ⁻¹' A).indicator 1)
      (measurable_one.indicator (hm hA))]
  refine lintegral_congr_ae ?_
  filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) := (Fin.consEquiv fun _ ↦ ℕ).symm
  rw [← e.symm.tsum_eq]
  have hsplit : ∀ q : ℕ × (Fin m → ℕ),
      ENNReal.ofReal (∏ i : Fin (m + 1), P ω (e.symm q i)) *
        ((superpopFirstPickFreq P hn ⁻¹' A).indicator 1 (ω, e.symm q)) =
      (ENNReal.ofReal (P ω q.1) * A.indicator 1 (P ω q.1)) *
        ENNReal.ofReal (∏ i : Fin m, P ω (q.2 i)) := by
    rintro ⟨j, y⟩
    have hcons : (e.symm (j, y) : Fin (m + 1) → ℕ) = Fin.cons (α := fun _ ↦ ℕ) j y := rfl
    have hcons0 : e.symm (j, y) ⟨0, hn⟩ = j := by
      rw [hcons]
      exact Fin.cons_zero (α := fun _ ↦ ℕ) j y
    have hprod : (∏ i : Fin (m + 1), P ω (e.symm (j, y) i)) =
        P ω j * ∏ i : Fin m, P ω (y i) := by
      rw [hcons, Fin.prod_univ_succ]
      rfl
    rw [hprod, ENNReal.ofReal_mul (h0 j), mul_assoc]
    have hind : ENNReal.ofReal (∏ i : Fin m, P ω (y i)) *
          (superpopFirstPickFreq P hn ⁻¹' A).indicator 1 (ω, e.symm (j, y)) =
        A.indicator 1 (P ω j) * ENNReal.ofReal (∏ i : Fin m, P ω (y i)) := by
      by_cases hj : P ω j ∈ A
      · have hmem : (ω, e.symm (j, y)) ∈ superpopFirstPickFreq P hn ⁻¹' A := by
          change P ω (e.symm (j, y) ⟨0, hn⟩) ∈ A
          rw [hcons0]
          exact hj
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hj]
        simp
      · have hnot : (ω, e.symm (j, y)) ∉ superpopFirstPickFreq P hn ⁻¹' A := by
          change P ω (e.symm (j, y) ⟨0, hn⟩) ∉ A
          rw [hcons0]
          exact hj
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hj, mul_zero, zero_mul]
    rw [hind, ← mul_assoc]
  simp_rw [hsplit]
  rw [tsum_prod']
  congr 1 with j
  have hsum_m := hasSum_sampleProd h0 h1 m
  change (∑' b : Fin m → ℕ,
      (ENNReal.ofReal (P ω j) * A.indicator 1 (P ω j)) * ENNReal.ofReal (∏ i : Fin m, P ω (b i))) =
    ENNReal.ofReal (P ω j) * A.indicator 1 (P ω j)
  rw [ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ sampleProd_nonneg h0 y) hsum_m.summable,
    hsum_m.tsum_eq, ENNReal.ofReal_one, mul_one]

/-- Almost everywhere under `structuralMeasure μ P`, the first-pick frequency lies in $(0, 1]$. -/
theorem IsRandomDiscreteDist.ae_mem_Ioc_structuralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) :
    ∀ᵐ q ∂structuralMeasure μ P, q ∈ Set.Ioc 0 1 := by
  change structuralMeasure μ P (Set.Ioc 0 1)ᶜ = 0
  rw [← lintegral_indicator_one measurableSet_Ioc.compl,
    hP.lintegral_structuralMeasure (measurable_one.indicator measurableSet_Ioc.compl)]
  have hae : (fun ω ↦ ∑' j : ℕ,
      ENNReal.ofReal (P ω j) * (Set.Ioc (0 : ℝ) 1)ᶜ.indicator 1 (P ω j)) =ᵐ[μ] 0 := by
    filter_upwards [hP.ae_nonneg, hP.ae_le_one] with ω h0 h1
    simp only [Pi.zero_apply]
    refine tsum_eq_zero_iff.mpr fun j ↦ ?_
    rcases eq_or_lt_of_le (h0 j) with hj0 | hjpos
    · simp [← hj0]
    · have hmem : P ω j ∈ Set.Ioc 0 1 := ⟨hjpos, h1 j⟩
      simp [hmem]
  rw [lintegral_congr_ae hae]
  exact lintegral_zero

/-- Almost everywhere under `structuralMeasure μ P`, the first-pick frequency lies in $[0, 1]$. -/
theorem IsRandomDiscreteDist.ae_mem_Icc_structuralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) :
    ∀ᵐ q ∂structuralMeasure μ P, q ∈ Set.Icc 0 1 :=
  hP.ae_mem_Ioc_structuralMeasure.mono fun _ hq ↦ Set.Ioc_subset_Icc_self hq

/-- The complement of $[0, 1]$ has measure zero under `structuralMeasure μ P`. -/
theorem IsRandomDiscreteDist.structuralMeasure_compl_Icc_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) :
    structuralMeasure μ P (Set.Icc 0 1)ᶜ = 0 :=
  ae_iff.mp hP.ae_mem_Icc_structuralMeasure

/-- Moments of `structuralMeasure μ P`:
$\int q^m\,d\nu(q) = \int_\Omega (\sum_{j=0}^\infty P_\omega(j)^{m+1})\,d\mu(\omega)$. -/
theorem IsRandomDiscreteDist.integral_pow_structuralMeasure_eq_integral_tsum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (m : ℕ) :
    ∫ q, q ^ m ∂structuralMeasure μ P =
      ∫ ω, (∑' j : ℕ, P ω j ^ (m + 1)) ∂μ := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_structuralMeasure
  have hnonneg_q : ∀ᵐ q ∂structuralMeasure μ P, 0 ≤ q ^ m :=
    hP.ae_mem_Icc_structuralMeasure.mono fun q hq ↦ pow_nonneg hq.1 m
  have hmeas_q : Measurable fun q : ℝ ↦ q ^ m := measurable_id.pow_const m
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_q hmeas_q.aestronglyMeasurable,
    hP.lintegral_structuralMeasure (g := fun a ↦ ENNReal.ofReal (a ^ m))
      (ENNReal.measurable_ofReal.comp hmeas_q)]
  have hsum_le : ∀ {p : ℕ → ℝ}, (∀ j, 0 ≤ p j) → HasSum p 1 →
      Summable fun j ↦ p j ^ (m + 1) := by
    intro p h0 h1
    refine Summable.of_nonneg_of_le (fun j ↦ pow_nonneg (h0 j) _) (fun j ↦ ?_) h1.summable
    have hp1 : p j ≤ 1 := (Summable.le_tsum h1.summable j fun k _ ↦ h0 k).trans_eq h1.tsum_eq
    calc
      p j ^ (m + 1) = p j * p j ^ m := pow_succ' (p j) m
      _ ≤ p j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (h0 j) hp1) (h0 j)
      _ = p j := mul_one _
  have hae : (fun ω ↦ ∑' j : ℕ, ENNReal.ofReal (P ω j) * ENNReal.ofReal (P ω j ^ m)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (∑' j : ℕ, P ω j ^ (m + 1)) := by
    filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg (h0 j) _) (hsum_le h0 h1)]
    congr 1 with j
    rw [← ENNReal.ofReal_mul (h0 j), ← pow_succ']
  have hae_toReal : (fun ω ↦ ∑' j : ℕ, P ω j ^ (m + 1)) =ᵐ[μ]
      fun ω ↦ (∑' j : ℕ, ENNReal.ofReal (P ω j ^ (m + 1))).toReal := by
    filter_upwards [hP.2.2] with ω ⟨h0, h1⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg (h0 j) _) (hsum_le h0 h1),
      ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ pow_nonneg (h0 j) _)]
  have hm_sum : AEStronglyMeasurable (fun ω ↦ ∑' j : ℕ, P ω j ^ (m + 1)) μ := by
    have hm : Measurable fun ω ↦ (∑' j : ℕ, ENNReal.ofReal (P ω j ^ (m + 1))).toReal :=
      (Measurable.tsum fun j ↦ ENNReal.measurable_ofReal.comp
        (((measurable_pi_apply j).comp hP.measurable).pow_const (m + 1))).ennreal_toReal
    exact hm.aestronglyMeasurable.congr hae_toReal.symm
  rw [lintegral_congr_ae hae,
    ← integral_eq_lintegral_of_nonneg_ae
      (hP.ae_nonneg.mono fun ω h0 ↦ tsum_nonneg fun j ↦ pow_nonneg (h0 j) _) hm_sum]

/-- Moments of `structuralMeasure μ P` as a series of atom-moment expectations:
$\int q^m\,d\nu(q) = \sum_{j=0}^\infty \int_\Omega P_\omega(j)^{m+1}\,d\mu(\omega)$. -/
theorem IsRandomDiscreteDist.integral_pow_structuralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (m : ℕ) :
    ∫ q, q ^ m ∂structuralMeasure μ P =
      ∑' j : ℕ, ∫ ω, P ω j ^ (m + 1) ∂μ := by
  let _ := hP.isProbabilityMeasure
  rw [hP.integral_pow_structuralMeasure_eq_integral_tsum m]
  have hm_j : ∀ j : ℕ, AEStronglyMeasurable (fun ω ↦ P ω j ^ (m + 1)) μ := fun j ↦
    (((measurable_pi_apply j).comp hP.measurable).pow_const (m + 1)).aestronglyMeasurable
  refine MeasureTheory.integral_tsum hm_j ?_
  rw [← lintegral_tsum fun j ↦ (hm_j j).eNorm]
  have hle : (∫⁻ ω, ∑' j : ℕ, ‖P ω j ^ (m + 1)‖ₑ ∂μ) ≤ 1 := by
    have hae : ∀ᵐ ω ∂μ, (∑' j : ℕ, ‖P ω j ^ (m + 1)‖ₑ) ≤ 1 := by
      filter_upwards [hP.2.2, hP.ae_le_one] with ω ⟨h0, h1⟩ hp1
      have heq : (fun j ↦ ‖P ω j ^ (m + 1)‖ₑ) = fun j ↦ ENNReal.ofReal (P ω j ^ (m + 1)) := by
        ext j
        exact Real.eNorm_eq_ofReal (pow_nonneg (h0 j) _)
      rw [heq]
      calc
        (∑' j : ℕ, ENNReal.ofReal (P ω j ^ (m + 1)))
          ≤ ∑' j : ℕ, ENNReal.ofReal (P ω j) := by
            refine tsum_le_tsum (fun j ↦ ENNReal.ofReal_le_ofReal ?_)
            calc
              P ω j ^ (m + 1) = P ω j * P ω j ^ m := pow_succ' _ _
              _ ≤ P ω j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (h0 j) (hp1 j)) (h0 j)
              _ = P ω j := mul_one _
        _ = ENNReal.ofReal (∑' j : ℕ, P ω j) :=
            (ENNReal.ofReal_tsum_of_nonneg h0 h1.summable).symm
        _ = 1 := by simp [h1.tsum_eq]
    calc
      (∫⁻ ω, ∑' j : ℕ, ‖P ω j ^ (m + 1)‖ₑ ∂μ) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae hae
      _ = 1 := by simp
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

/-- **Structural distribution expectation identity** (nonnegative extended-real form on strictly
positive infinite-support random discrete distributions): for any measurable
$f : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$,
$\int_\Omega \sum_{j=0}^\infty f(P_\omega(j))\,d\mu(\omega) = \int q^{-1} f(q)\,d\nu(q)$. -/
theorem IsInfiniteDiscreteDist.lintegral_tsum_eq_structuralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsInfiniteDiscreteDist μ P) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∑' j : ℕ, f (P ω j)) ∂μ =
      ∫⁻ q, ENNReal.ofReal q⁻¹ * f q ∂structuralMeasure μ P := by
  have hm : Measurable fun q : ℝ ↦ ENNReal.ofReal q⁻¹ * f q :=
    (ENNReal.measurable_ofReal.comp measurable_inv).mul hf
  rw [hP.1.lintegral_structuralMeasure hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hP.ae_pos] with ω hpos
  congr 1 with j
  rw [← mul_assoc, ← ENNReal.ofReal_mul (hpos j).le, mul_inv_cancel₀ (hpos j).ne',
    ENNReal.ofReal_one, one_mul]

/-- **Structural distribution expectation identity** (nonnegative extended-real form on arbitrary
random discrete distributions when $f(0) = 0$): zero-weight atoms contribute $0$ on both sides, so
$\int_\Omega \sum_{j=0}^\infty f(P_\omega(j))\,d\mu(\omega) = \int q^{-1} f(q)\,d\nu(q)$ holds
without requiring strict positivity of every $P_j$. -/
theorem IsRandomDiscreteDist.lintegral_tsum_eq_structuralMeasure_of_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf0 : f 0 = 0) :
    ∫⁻ ω, (∑' j : ℕ, f (P ω j)) ∂μ =
      ∫⁻ q, ENNReal.ofReal q⁻¹ * f q ∂structuralMeasure μ P := by
  have hm : Measurable fun q : ℝ ↦ ENNReal.ofReal q⁻¹ * f q :=
    (ENNReal.measurable_ofReal.comp measurable_inv).mul hf
  rw [hP.lintegral_structuralMeasure hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hP.ae_nonneg] with ω h0
  congr 1 with j
  rcases eq_or_lt_of_le (h0 j) with hj0 | hjpos
  · simp [← hj0, hf0]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul hjpos.le, mul_inv_cancel₀ hjpos.ne',
      ENNReal.ofReal_one, one_mul]

/-- **Structural distribution expectation identity** (Bochner real-valued form): for any random
discrete distribution $P$ and measurable $f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$,
$0 \le f(x)$ on $[0, 1]$, and $f(x) \le C x$ on $(0, 1]$ for some $C \ge 0$,
$\int_\Omega (\sum_{j=0}^\infty f(P_\omega(j)))\,d\mu(\omega) = \int q^{-1} f(q)\,d\nu(q)$. -/
theorem IsRandomDiscreteDist.integral_tsum_eq_structuralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {f : ℝ → ℝ} (hf : Measurable f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ f x)
    (hf_bound : ∃ C ≥ 0, ∀ x ∈ Set.Ioc 0 1, f x ≤ C * x) :
    ∫ ω, (∑' j : ℕ, f (P ω j)) ∂μ =
      ∫ q, q⁻¹ * f q ∂structuralMeasure μ P := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_structuralMeasure
  rcases hf_bound with ⟨C, _hC0, hC⟩
  have hf_le_Cx : ∀ x ∈ Set.Icc 0 1, f x ≤ C * x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [hf0]
    · exact hC x ⟨hxpos, hx.2⟩
  have hsum_f : ∀ {p : ℕ → ℝ}, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ 1) → HasSum p 1 →
      Summable fun j ↦ f (p j) := by
    intro p h0 h1 hsum
    refine Summable.of_nonneg_of_le
      (fun j ↦ hf_nonneg (p j) ⟨h0 j, h1 j⟩)
      (fun j ↦ hf_le_Cx (p j) ⟨h0 j, h1 j⟩)
      (hsum.summable.mul_left C)
  have hae_toReal : (fun ω ↦ ∑' j : ℕ, f (P ω j)) =ᵐ[μ]
      fun ω ↦ (∑' j : ℕ, ENNReal.ofReal (f (P ω j))).toReal := by
    filter_upwards [hP.ae_nonneg, hP.ae_le_one, hP.ae_hasSum] with ω h0 h1 hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ hf_nonneg (P ω j) ⟨h0 j, h1 j⟩) (hsum_f h0 h1 hsum),
      ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ hf_nonneg (P ω j) ⟨h0 j, h1 j⟩)]
  have hm_lhs : AEStronglyMeasurable (fun ω ↦ ∑' j : ℕ, f (P ω j)) μ := by
    have hm : Measurable fun ω ↦ (∑' j : ℕ, ENNReal.ofReal (f (P ω j))).toReal :=
      (Measurable.tsum fun j ↦ ENNReal.measurable_ofReal.comp
        (hf.comp ((measurable_pi_apply j).comp hP.measurable))).ennreal_toReal
    exact hm.aestronglyMeasurable.congr hae_toReal.symm
  have hnonneg_lhs : ∀ᵐ ω ∂μ, 0 ≤ ∑' j : ℕ, f (P ω j) := by
    filter_upwards [hP.ae_nonneg, hP.ae_le_one] with ω h0 h1
    exact tsum_nonneg fun j ↦ hf_nonneg (P ω j) ⟨h0 j, h1 j⟩
  have hm_rhs : Measurable fun q : ℝ ↦ q⁻¹ * f q := measurable_inv.mul hf
  have hnonneg_rhs : ∀ᵐ q ∂structuralMeasure μ P, 0 ≤ q⁻¹ * f q := by
    filter_upwards [hP.ae_mem_Ioc_structuralMeasure] with q hq
    exact mul_nonneg (inv_nonneg.mpr hq.1.le) (hf_nonneg q (Set.Ioc_subset_Icc_self hq))
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_lhs hm_lhs,
    integral_eq_lintegral_of_nonneg_ae hnonneg_rhs hm_rhs.aestronglyMeasurable]
  have hlhs_lintegral :
      (∫⁻ ω, ENNReal.ofReal (∑' j : ℕ, f (P ω j)) ∂μ) =
        ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (f (P ω j))) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hP.ae_nonneg, hP.ae_le_one, hP.ae_hasSum] with ω h0 h1 hsum
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ hf_nonneg (P ω j) ⟨h0 j, h1 j⟩) (hsum_f h0 h1 hsum)
  have hrhs_lintegral :
      (∫⁻ q, ENNReal.ofReal (q⁻¹ * f q) ∂structuralMeasure μ P) =
        ∫⁻ q, ENNReal.ofReal q⁻¹ * ENNReal.ofReal (f q) ∂structuralMeasure μ P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hP.ae_mem_Ioc_structuralMeasure] with q hq
    exact ENNReal.ofReal_mul (inv_nonneg.mpr hq.1.le)
  rw [hlhs_lintegral, hrhs_lintegral]
  congr 1
  exact hP.lintegral_tsum_eq_structuralMeasure_of_zero (f := fun x ↦ ENNReal.ofReal (f x))
    (ENNReal.measurable_ofReal.comp hf) (by simp [hf0])

end Papers.arxiv_1901_09665
