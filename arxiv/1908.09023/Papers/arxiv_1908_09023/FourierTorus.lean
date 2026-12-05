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

public import Papers.arxiv_1908_09023.ErdosMeasures
public import Papers.arxiv_1908_09023.PisotTorus

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Fourier–Stieltjes Matrix Products, Pisot Torus Lift, and Rajchman Absolute-Continuity Criterion

This module formalizes Section 6 of Peter J. Grabner, *Purity results for some arithmetically
defined measures*, `arXiv:1908.09023v3`, under standard Lean axioms:

1. **Fourier–Stieltjes transform and Riemann–Lebesgue bridge**:
   the Fourier–Stieltjes transform `measureFourier` of Borel measures on $\mathbb{R}$, continuity
   for finite measures, and decay along `Filter.cocompact ℝ` for measures absolutely continuous
   with respect to Lebesgue measure via Radon–Nikodym densities and the Riemann–Lebesgue lemma.
2. **Infinite weighted matrix-product representations**:
   finite-truncation valuation maps `phiPlusTrunc`, uniform and weak convergence of truncated
   pushforward measures to `erdosMeasure`, and the infinite left-to-right weighted matrix-product
   formulas for `measureFourier (erdosMeasure A β)` and `measureFourier (initialErdosMeasure A β)`.
3. **Minkowski Galois-conjugate lift and Pisot torus map**:
   the continuous two-sided conjugate lift `widetildePhi` into `pisotConjugateSubspace β`,
   compactness of its range, the induced Pisot torus map `torusMap` and torus pushforward measure
   `torusMeasure`, uniform convergence of the two-sided series truncations `torusMapTrunc` modulo
   $1$ via integer Newton power-sum traces, and the finite-to-one property of `torusQuot ∘ pisotRho`
   on `Set.range (widetildePhi A hβ)`.
4. **Asymptotic Fourier limits along Pisot powers**:
   weak convergence of the truncated torus pushforwards, exact identification of the $n$-th
   truncated torus Fourier coefficient at $m$ with $\widehat{\nu}(z \beta^{n+1})$ for
   $z = \sum_{q=0}^{r-1} m_q \beta^q \in \mathbb{Z}[\beta]$, and convergence
   $\lim_{k \to \infty} \widehat{\nu}(z \beta^k) = \widehat{\psi}(m)$.
5. **Companion hyperbolic toral semiconjugacy and ergodicity**:
   semiconjugacy $\Phi \circ \sigma = B \circ \Phi$ between the two-sided shift and the companion
   toral endomorphism `pisotToralMap`, $B$-invariance of `torusMeasure` for irreducible automata,
   and ergodicity of `pisotToralMap` with respect to `torusMeasure` for primitive automata.
6. **Pisot–Rajchman absolute-continuity characterization**:
   equivalence between Lebesgue absolute continuity $\nu \ll \mathrm{Leb}$, Haar equidistribution
   $\psi = \mathrm{vol}_{\mathbb{T}^r}$ of the torus measure, and vanishing of
   $\lim_{k \to \infty} \widehat{\nu}(z \beta^k) = 0$ for every nonzero $z \in \mathbb{Z}[\beta]$.

## Main declarations

* `measureFourier`, `tendsto_measureFourier_cocompact_of_absolutelyContinuous`:
  Fourier–Stieltjes transform on $\mathbb{R}$ and Riemann–Lebesgue decay for $\nu \ll \mathrm{Leb}$.
* `phiPlusTrunc`, `tendsto_probabilityMeasure_map_phiPlusTrunc`,
  `measureFourier_erdosMeasure_eq_infiniteWeightedProduct`,
  `measureFourier_initialErdosMeasure_eq_infiniteWeightedProduct`:
  infinite weighted matrix-product formulas for $\widehat{\nu}(t)$ and $\widehat{\nu}_I(t)$.
* `widetildePhi`, `torusMap`, `torusMapTrunc`, `torusMeasure`,
  `tendstoUniformly_torusMapTrunc`, `finite_preimage_torusQuot_pisotRho_inter_range_widetildePhi`:
  Minkowski conjugate lift $\widetilde{\Phi}$, torus map $\Phi$, uniform truncation
  $\Phi_n \to \Phi$, finite-to-one fiber property, and torus pushforward measure $\psi = \Phi_*\mu$.
* `tendsto_probabilityMeasure_map_torusMapTrunc`, `torusFourierCoeff_map_torusMapTrunc`,
  `tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow`,
  `exists_tendsto_measureFourier_erdosMeasure_mul_pow`:
  convergence $\lim_{k \to \infty} \widehat{\nu}(z \beta^k) = \widehat{\psi}(m)$ for
  $z \in \mathbb{Z}[\beta]$.
* `torusMap_shiftTwoSided`, `measurePreserving_pisotToralMap_torusMeasure`,
  `ergodic_pisotToralMap_torusMeasure`:
  semiconjugacy $\Phi \circ \sigma = B \circ \Phi$, $B$-invariance, and ergodicity of $\psi$.
* `torusMeasure_eq_volume_iff_absolutelyContinuous_erdosMeasure`,
  `absolutelyContinuous_erdosMeasure_iff_forall_tendsto_measureFourier_zero`:
  equivalence of $\psi = \mathrm{vol}_{\mathbb{T}^r}$, $\nu \ll \mathrm{Leb}$, and vanishing of
  $\lim_{k \to \infty} \widehat{\nu}(z \beta^k)$ for all $z \in \mathbb{Z}[\beta] \setminus \{0\}$.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 6 (`Sofic.tex`, lines 701–874):
  - Equation (18) (lines 704–710) and Remark 2 (lines 750–762): `measureFourier` and
    `tendsto_measureFourier_cocompact_of_absolutelyContinuous`.
  - Proposition 1 (Equations (20) and (21), lines 720–749): `phiPlusTrunc`,
    `tendsto_probabilityMeasure_map_phiPlusTrunc`,
    `measureFourier_erdosMeasure_eq_infiniteWeightedProduct`, and
    `measureFourier_initialErdosMeasure_eq_infiniteWeightedProduct`.
  - Equation (22) (lines 764–775) and proof of Theorem 5 (lines 841–866): `widetildePhi`,
    `torusMap`, `torusMapTrunc`, `tendstoUniformly_torusMapTrunc`, `torusMeasure`, and
    `finite_preimage_torusQuot_pisotRho_inter_range_widetildePhi`.
  - Theorem 4 (Equation (23), lines 790–814):
    `tendsto_probabilityMeasure_map_torusMapTrunc`, `torusFourierCoeff_map_torusMapTrunc`,
    `tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow`, and
    `exists_tendsto_measureFourier_erdosMeasure_mul_pow`.
  - Remark 4 (lines 815–833): `torusMap_shiftTwoSided`,
    `measurePreserving_pisotToralMap_torusMeasure`, and `ergodic_pisotToralMap_torusMeasure`.
  - Theorem 5 (Equation (24), lines 834–874):
    `torusMeasure_eq_volume_iff_absolutelyContinuous_erdosMeasure` and
    `absolutelyContinuous_erdosMeasure_iff_forall_tendsto_measureFourier_zero`.

## Formalization Notes

* In `Sofic.tex` lines 804–811, $\Phi_n((x_k)_{k \in \mathbb{Z}}) =
  (\sum_{k=-n}^\infty x_k \beta^{-k+m} \bmod 1)_{m=0}^{r-1}$ sums from $k = -n$ while
  $\phi^+((y_k)_{k \ge 1}) = \sum_{k=1}^\infty y_k \beta^{-k}$ starts at $k = 1$, so reindexing by
  $\sigma^{-(n+1)}$ gives the finite-truncation identity $\widehat{\psi}_n(m) =
  \widehat{\nu}(z \beta^{n+1})$ (rather than $\widehat{\nu}(z \beta^n)$), yielding the identical
  asymptotic limit $\lim_{k \to \infty} \widehat{\nu}(z \beta^k) = \widehat{\psi}(m)$.
* In `Sofic.tex` Remark 4 (lines 831–832), $B$-invariance of $\psi$ holds for any irreducible
  automaton on a nonempty state set, while ergodicity of $B$ with respect to $\psi$ uses
  primitivity of the transition matrix so that the two-sided shift is ergodic with respect to the
  Parry measure $\mu$.
-/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal FourierTransform Matrix Topology

namespace Papers.arxiv_1908_09023

/-! ### 1. Fourier–Stieltjes transform on `ℝ` and Riemann–Lebesgue decay -/

section MeasureFourier

/-- The Fourier–Stieltjes transform `∫ x : ℝ, exp (-2 * π * I * x * t) ∂ν` of a Borel measure `ν`
on `ℝ` at frequency `t : ℝ`. -/
noncomputable def measureFourier (ν : Measure ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑t) ∂ν

/-- Definitional unfolding of `measureFourier`. -/
theorem measureFourier_def (ν : Measure ℝ) (t : ℝ) :
    measureFourier ν t = ∫ x : ℝ, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑t) ∂ν := by rfl

private theorem exp_fourier_eq_ofReal_mul_I (x t : ℝ) :
    Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑t) =
      Complex.exp (((-2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private theorem norm_exp_fourier (x t : ℝ) :
    ‖Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑t)‖ = 1 := by
  rw [exp_fourier_eq_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_exp_fourier_fst (t : ℝ) :
    Continuous fun x : ℝ ↦ Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑t) := by fun_prop

private theorem continuous_exp_fourier_snd (x : ℝ) :
    Continuous fun t : ℝ ↦ Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑t) := by fun_prop

/-- Evaluating `measureFourier ν` at frequency `0` yields `1` for any probability measure `ν`. -/
@[simp, grind =]
theorem measureFourier_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    measureFourier ν 0 = 1 := by simp [measureFourier_def]

/-- For any finite Borel measure `ν` on `ℝ`, `measureFourier ν` is continuous on `ℝ`. -/
theorem continuous_measureFourier (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Continuous (measureFourier ν) :=
  continuous_of_dominated
    (fun t ↦ (continuous_exp_fourier_fst t).aestronglyMeasurable)
    (fun t ↦ ae_of_all ν fun x ↦ (norm_exp_fourier x t).le)
    (integrable_const (1 : ℝ))
    (ae_of_all ν fun x ↦ continuous_exp_fourier_snd x)

/-- Riemann–Lebesgue lemma for finite absolutely continuous Borel measures on `ℝ`: if `ν` is finite
and `ν ≪ volume`, then `measureFourier ν t → 0` along `Filter.cocompact ℝ`. -/
theorem tendsto_measureFourier_cocompact_of_absolutelyContinuous {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hac : ν ≪ (volume : Measure ℝ)) :
    Tendsto (measureFourier ν) (Filter.cocompact ℝ) (nhds 0) := by
  have heq : measureFourier ν =
      fun t : ℝ ↦ ∫ x : ℝ, 𝐞 (-(x * t)) • ((ν.rnDeriv volume x).toReal : ℂ) := by
    ext t
    rw [measureFourier_def, ← integral_rnDeriv_smul hac]
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, Complex.real_smul]
    have hexp : Complex.exp (↑(2 * Real.pi * -(x * t)) * Complex.I) =
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑t) := by
      congr 1; push_cast; ring
    rw [hexp, smul_eq_mul, mul_comm]
  rw [heq]
  exact Real.tendsto_integral_exp_smul_cocompact fun x : ℝ ↦ ((ν.rnDeriv volume x).toReal : ℂ)

end MeasureFourier

/-! ### 2. Truncated valuations, weak convergence, and infinite weighted matrix products -/

section WeightedProductFourier

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {g : ι → X → E}
    (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hgt : ∀ i ∈ t, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : Integrable (fun x ↦ ∑ i ∈ t, g i x) μ := by
      clear ha ih hg
      induction t using Finset.induction with
      | empty => simp
      | @insert b u hb ihu =>
        simp_rw [Finset.sum_insert hb]
        exact (hgt b (Finset.mem_insert_self b u)).add
          (ihu fun i hi ↦ hgt i (Finset.mem_insert_of_mem hi))
    rw [integral_add (hg a (Finset.mem_insert_self a t)) hsum, ih hgt]

private theorem tendsto_probabilityMeasure_map_of_tendsto
    {Ω Ω' : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace Ω'] [MeasurableSpace Ω'] [BorelSpace Ω']
    (μ : ProbabilityMeasure Ω) {fs : ℕ → Ω → Ω'} {f : Ω → Ω'}
    (hfs : ∀ n, Continuous (fs n)) (hf : Continuous f)
    (hpt : ∀ ω, Tendsto (fun n ↦ fs n ω) atTop (nhds (f ω))) :
    Tendsto (fun n ↦ ProbabilityMeasure.map μ (fs n))
      atTop (nhds (ProbabilityMeasure.map μ f)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
  have hint_n : ∀ n,
      ∫ y, g y ∂(ProbabilityMeasure.map μ (fs n) : Measure Ω') =
        ∫ ω, g (fs n ω) ∂(μ : Measure Ω) := fun n ↦ by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (hfs n).measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have hint_f :
      ∫ y, g y ∂(ProbabilityMeasure.map μ f : Measure Ω') =
        ∫ ω, g (f ω) ∂(μ : Measure Ω) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hf.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  simp_rw [hint_n, hint_f]
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ ‖g‖)
    (fun n ↦ (g.continuous.comp (hfs n)).aestronglyMeasurable)
    (integrable_const ‖g‖)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm (fs n ω))
    (Filter.Eventually.of_forall fun ω ↦ (g.continuous.tendsto (f ω)).comp (hpt ω))

variable {V : Type*}

/-- Finite `N`-term geometric valuation `∑ k : Fin N, x_k / β ^ (k + 1)` on `oneSidedShift A`. -/
noncomputable def phiPlusTrunc (A : LabeledAutomaton V) (β : ℝ) (N : ℕ)
    (x : oneSidedShift A) : ℝ :=
  ∑ k : Fin N, (x.1 k : ℝ) / β ^ ((k : ℕ) + 1)

/-- Definitional unfolding of `phiPlusTrunc`. -/
theorem phiPlusTrunc_def (A : LabeledAutomaton V) (β : ℝ) (N : ℕ) (x : oneSidedShift A) :
    phiPlusTrunc A β N x = ∑ k : Fin N, (x.1 k : ℝ) / β ^ ((k : ℕ) + 1) := by rfl

/-- `phiPlusTrunc A β N x` agrees with `phiLang β` evaluated on the length-`N` prefix of `x`. -/
theorem phiPlusTrunc_eq_phiLang_ofFn (A : LabeledAutomaton V) (β : ℝ) (N : ℕ)
    (x : oneSidedShift A) :
    phiPlusTrunc A β N x = phiLang β (List.ofFn fun k : Fin N ↦ x.1 k) := by
  rw [phiPlusTrunc_def, phiLang_def]
  let f : ℕ → ℝ := fun k ↦ (x.1 k : ℝ) / β ^ (k + 1)
  calc ∑ k : Fin N, (x.1 k : ℝ) / β ^ ((k : ℕ) + 1)
      = ∑ k ∈ Finset.range N, f k := Fin.sum_univ_eq_sum_range f N
    _ = ∑ k ∈ Finset.range (List.ofFn fun j : Fin N ↦ x.1 j).length, f k := by simp
    _ = ∑ k : Fin (List.ofFn fun j : Fin N ↦ x.1 j).length,
          ((List.ofFn fun j : Fin N ↦ x.1 j)[k.1] : ℝ) / β ^ ((k : ℕ) + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [f]

/-- `phiPlusTrunc A β N` is continuous on `oneSidedShift A`. -/
theorem continuous_phiPlusTrunc (A : LabeledAutomaton V) (β : ℝ) (N : ℕ) :
    Continuous (phiPlusTrunc A β N) := by
  rw [show phiPlusTrunc A β N = fun x ↦ ∑ k : Fin N, (x.1 k : ℝ) / β ^ ((k : ℕ) + 1) from rfl]
  refine continuous_sum_finset Finset.univ fun k _ ↦ ?_
  have hc : Continuous fun x : oneSidedShift A ↦ (x.1 (k : ℕ) : ℝ) :=
    continuous_bot.comp ((continuous_apply (k : ℕ)).comp continuous_subtype_val)
  exact hc.div_const _

/-- `phiPlusTrunc A β N` is Borel measurable on `oneSidedShift A`. -/
theorem measurable_phiPlusTrunc (A : LabeledAutomaton V) (β : ℝ) (N : ℕ) :
    Measurable (phiPlusTrunc A β N) :=
  (continuous_phiPlusTrunc A β N).measurable

/-- Uniform convergence of `phiPlusTrunc A β N` to `phiPlus A β` on `oneSidedShift A` for
`β > 1`. -/
theorem tendstoUniformly_phiPlusTrunc (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β) :
    TendstoUniformly (phiPlusTrunc A β) (phiPlus A β) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let R : ℝ := (∑ a ∈ A.alphabet, |(a : ℝ)|) / (β - 1)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hR0 : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.mpr hβ).le
  have hlim : Tendsto (fun N : ℕ ↦ R / β ^ N) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
        (inv_lt_one_of_one_lt₀ hβ)).const_mul R
  filter_upwards [(Metric.tendsto_nhds.mp hlim ε hε)] with N hN x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hR0 (pow_nonneg hβ0.le N))] at hN
  rw [Real.dist_eq, phiPlusTrunc_eq_phiLang_ofFn]
  exact (abs_phiPlus_sub_phiLang_prefix_le A hβ N x).trans_lt hN

/-- Pointwise convergence of `phiPlusTrunc A β N x` to `phiPlus A β x` for `β > 1`. -/
theorem tendsto_phiPlusTrunc (A : LabeledAutomaton V) {β : ℝ} (hβ : 1 < β)
    (x : oneSidedShift A) :
    Tendsto (fun N : ℕ ↦ phiPlusTrunc A β N x) atTop (nhds (phiPlus A β x)) :=
  (tendstoUniformly_phiPlusTrunc A hβ).tendsto_at x

/-- Weak convergence of the truncated pushforward probability measures
`ProbabilityMeasure.map ⟨parryMeasure A, _⟩ (phiPlusTrunc A β N)` to `erdosMeasure A β` when `A`
is irreducible on a nonempty state space and `β > 1`. -/
theorem tendsto_probabilityMeasure_map_phiPlusTrunc [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ}
    (hβ : 1 < β) :
    Tendsto
      (fun N : ℕ ↦
        ProbabilityMeasure.map
          (⟨parryMeasure A, isProbabilityMeasure_parryMeasure A hirr⟩ :
            ProbabilityMeasure (oneSidedShift A))
          (phiPlusTrunc A β N))
      atTop
      (nhds (⟨erdosMeasure A β, isProbabilityMeasure_erdosMeasure A hirr hβ⟩ :
        ProbabilityMeasure ℝ)) := by
  have h := tendsto_probabilityMeasure_map_of_tendsto
    (⟨parryMeasure A, isProbabilityMeasure_parryMeasure A hirr⟩ :
      ProbabilityMeasure (oneSidedShift A))
    (continuous_phiPlusTrunc A β) (continuous_phiPlus A hβ) (tendsto_phiPlusTrunc A hβ)
  have hlim : ProbabilityMeasure.map
      (⟨parryMeasure A, isProbabilityMeasure_parryMeasure A hirr⟩ :
        ProbabilityMeasure (oneSidedShift A)) (phiPlus A β) =
      (⟨erdosMeasure A β, isProbabilityMeasure_erdosMeasure A hirr hβ⟩ :
        ProbabilityMeasure ℝ) := Subtype.ext (erdosMeasure_def A β).symm
  rwa [hlim] at h

private def vecOfShiftSlice {S : Set (ℕ → ℤ)} {alphabet : Finset ℤ}
    (hS : ∀ x : S, ∀ k : ℕ, x.1 k ∈ alphabet) (N : ℕ) (x : S) :
    List.Vector alphabet N :=
  List.Vector.ofFn fun k : Fin N ↦ ⟨x.1 k, hS x k⟩

private theorem getElem_toList_map_val {α : Type*} {s : Finset α} {N : ℕ}
    (v : List.Vector s N) (k : Fin N) :
    (v.toList.map Subtype.val)[k.1]'(by simp [k.2]) = (v.get k).1 := by
  simp [List.Vector.get_eq_get_toList]

private theorem prefix_eq_toList_map_iff {S : Set (ℕ → ℤ)} {alphabet : Finset ℤ}
    (hS : ∀ y : S, ∀ k : ℕ, y.1 k ∈ alphabet) {N : ℕ} (x : S) (v : List.Vector alphabet N) :
    (∀ (i : ℕ) (hi : i < (v.toList.map Subtype.val).length),
        x.1 i = (v.toList.map Subtype.val)[i]) ↔
      vecOfShiftSlice hS N x = v := by
  constructor
  · intro hx
    ext k
    have hk := hx k.1 (by simp [k.2])
    rw [getElem_toList_map_val] at hk
    simpa [vecOfShiftSlice] using hk
  · rintro rfl i hi
    have hi' : i < N := by simpa using hi
    let k : Fin N := ⟨i, hi'⟩
    rw [getElem_toList_map_val (vecOfShiftSlice hS N x) k]
    simp [vecOfShiftSlice, k]

private theorem vecOfWord_exp_eq {alphabet : Finset ℤ} (β t : ℝ) {N : ℕ}
    (v : List.Vector alphabet N) :
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(∑ k : Fin N, ((v.get k : ℤ) : ℝ) / β ^ ((k : ℕ) + 1)) * ↑t) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑t *
        ∑ k : Fin N, ((v.get k : ℤ) : ℂ) * (β : ℂ) ^ (-((k : ℕ) + 1 : ℤ))) := by
  apply congrArg Complex.exp
  rw [mul_right_comm (-2 * ↑Real.pi * Complex.I) _ (t : ℂ)]
  apply congrArg (-2 * ↑Real.pi * Complex.I * (t : ℂ) * ·)
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzpow : (β : ℂ) ^ (-((k : ℕ) + 1 : ℤ)) = ((β : ℂ) ^ ((k : ℕ) + 1))⁻¹ := by
    rw [show -((k : ℕ) + 1 : ℤ) = -(((k : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow, hzpow, div_eq_mul_inv]

private theorem ofReal_vecMul_wordMatrixReal_dotProduct [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (u₀ : V → ℝ) (w : List ℤ) :
    (((u₀ ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A : ℝ) : ℂ) =
      ((fun i ↦ (u₀ i : ℂ)) ᵥ* ((wordMatrix A w).map (Nat.cast : ℕ → ℂ))) ⬝ᵥ
        (fun i ↦ (rightPerronVec A i : ℂ)) := by
  simp only [dotProduct, Matrix.vecMul]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wordMatrixReal_apply, Matrix.map_apply, Complex.ofReal_natCast]

private theorem vecMul_dotProduct_smul [Fintype V] (u w : V → ℂ) (c : ℂ) (B : Matrix V V ℂ) :
    (u ᵥ* (c • B)) ⬝ᵥ w = c * ((u ᵥ* B) ⬝ᵥ w) := by
  rw [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]

private theorem vecMul_dotProduct_sum {ι : Type*} [Fintype V] (u w : V → ℂ) (s : Finset ι)
    (B : ι → Matrix V V ℂ) :
    (u ᵥ* ∑ x ∈ s, B x) ⬝ᵥ w = ∑ x ∈ s, (u ᵥ* B x) ⬝ᵥ w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.vecMul_add, add_dotProduct, ih]

private theorem vecMul_partialWeightedProduct_dotProduct [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (u₀ : V → ℝ) (β t : ℝ) (N : ℕ) :
    ((fun i ↦ (u₀ i : ℂ)) ᵥ* partialWeightedProduct A β t N) ⬝ᵥ
        (fun i ↦ (rightPerronVec A i : ℂ)) =
      ∑ v : List.Vector A.alphabet N,
        ((((perronEigenvalue A)⁻¹ ^ N *
            ((u₀ ᵥ* wordMatrixReal A (v.toList.map Subtype.val)) ⬝ᵥ rightPerronVec A) : ℝ) : ℂ) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ↑(∑ k : Fin N, ((v.get k : ℤ) : ℝ) / β ^ ((k : ℕ) + 1)) * ↑t)) := by
  rw [partialWeightedProduct_eq_sum_words A β t N, vecMul_dotProduct_smul, vecMul_dotProduct_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [vecMul_dotProduct_smul, vecOfWord_exp_eq, ← ofReal_vecMul_wordMatrixReal_dotProduct,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  ring

/-- Finite-truncation weighted matrix-product identity for the pushforward of `parryMeasure A`
under `phiPlusTrunc A β N`. -/
theorem measureFourier_map_phiPlusTrunc_eq_partialWeightedProduct
    [Fintype V] [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (β t : ℝ) (N : ℕ) :
    measureFourier ((parryMeasure A).map (phiPlusTrunc A β N)) t =
      ((fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* partialWeightedProduct A β t N) ⬝ᵥ
        (fun i ↦ (rightPerronVec A i : ℂ)) := by
  have _ : IsProbabilityMeasure (parryMeasure A) := isProbabilityMeasure_parryMeasure A hirr
  rw [measureFourier_def, integral_map (measurable_phiPlusTrunc A β N).aemeasurable
    (continuous_exp_fourier_fst t).aestronglyMeasurable]
  let c : List.Vector A.alphabet N → ℂ := fun v ↦
    Complex.exp (-2 * ↑Real.pi * Complex.I *
      ↑(∑ k : Fin N, ((v.get k : ℤ) : ℝ) / β ^ ((k : ℕ) + 1)) * ↑t)
  have hpart : (fun x : oneSidedShift A ↦
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(phiPlusTrunc A β N x) * ↑t)) =
      fun x : oneSidedShift A ↦
        ∑ v : List.Vector A.alphabet N,
          (oneSidedCylinder A (v.toList.map Subtype.val)).indicator (fun _ ↦ c v) x := by
    ext x
    let vx := vecOfShiftSlice (fun y k ↦ mem_alphabet_of_mem_oneSidedShift A y.2 k) N x
    rw [Finset.sum_eq_single vx]
    · have hmem : x ∈ oneSidedCylinder A (vx.toList.map Subtype.val) :=
        (mem_oneSidedCylinder_iff A).mpr
          ((prefix_eq_toList_map_iff _ x vx).mpr rfl)
      rw [Set.indicator_of_mem hmem]
      dsimp only [c, vx, vecOfShiftSlice, phiPlusTrunc]
      simp
    · intro v _ hne
      have hnot : x ∉ oneSidedCylinder A (v.toList.map Subtype.val) := by
        rw [mem_oneSidedCylinder_iff, prefix_eq_toList_map_iff]
        exact hne.symm
      exact Set.indicator_of_notMem hnot _
    · intro hnot
      exact absurd (Finset.mem_univ vx) hnot
  rw [hpart, integral_sum_finset (parryMeasure A) Finset.univ _ fun v _ ↦
    (integrable_const (c v)).indicator (measurableSet_oneSidedCylinder A _),
    vecMul_partialWeightedProduct_dotProduct]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_oneSidedCylinder A _), Complex.real_smul,
    parryMeasure_real_oneSidedCylinder A hirr (v.toList.map Subtype.val)]
  have hlen : (v.toList.map Subtype.val).length = N := by simp
  rw [hlen]

/-- Infinite weighted matrix-product representation of `measureFourier (erdosMeasure A β) t` for a
primitive automaton on a nonempty state set and `β > 1`. -/
theorem measureFourier_erdosMeasure_eq_infiniteWeightedProduct
    [Fintype V] [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    measureFourier (erdosMeasure A β) t =
      ((fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* infiniteWeightedProduct A β t) ⬝ᵥ
        (fun i ↦ (rightPerronVec A i : ℂ)) := by
  have hirr := hprim.isIrreducible
  have _ : IsProbabilityMeasure (parryMeasure A) := isProbabilityMeasure_parryMeasure A hirr
  have hlhs : Tendsto
      (fun N : ℕ ↦ measureFourier ((parryMeasure A).map (phiPlusTrunc A β N)) t)
      atTop (nhds (measureFourier (erdosMeasure A β) t)) := by
    have hmap : ∀ N : ℕ,
        measureFourier ((parryMeasure A).map (phiPlusTrunc A β N)) t =
          ∫ x : oneSidedShift A,
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(phiPlusTrunc A β N x) * ↑t)
              ∂(parryMeasure A) := fun N ↦ by
      rw [measureFourier_def, integral_map (measurable_phiPlusTrunc A β N).aemeasurable
        (continuous_exp_fourier_fst t).aestronglyMeasurable]
    have hlim : measureFourier (erdosMeasure A β) t =
        ∫ x : oneSidedShift A,
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(phiPlus A β x) * ↑t) ∂(parryMeasure A) := by
      rw [measureFourier_def, erdosMeasure_def, integral_map (measurable_phiPlus A hβ).aemeasurable
        (continuous_exp_fourier_fst t).aestronglyMeasurable]
    simp_rw [hmap, hlim]
    exact tendsto_integral_of_dominated_convergence (fun _ : oneSidedShift A ↦ (1 : ℝ))
      (fun N ↦ ((continuous_exp_fourier_fst t).comp
        (continuous_phiPlusTrunc A β N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N ↦ Filter.Eventually.of_forall fun x ↦ (norm_exp_fourier _ t).le)
      (Filter.Eventually.of_forall fun x ↦
        ((continuous_exp_fourier_fst t).tendsto (phiPlus A β x)).comp
          (tendsto_phiPlusTrunc A hβ x))
  have hcont : Continuous fun B : Matrix V V ℂ ↦
      ((fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (rightPerronVec A i : ℂ)) :=
    (continuous_const.matrix_vecMul continuous_id).dotProduct continuous_const
  have hrhs : Tendsto
      (fun N : ℕ ↦ measureFourier ((parryMeasure A).map (phiPlusTrunc A β N)) t)
      atTop (nhds (((fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* infiniteWeightedProduct A β t) ⬝ᵥ
        (fun i ↦ (rightPerronVec A i : ℂ)))) := by
    simp_rw [measureFourier_map_phiPlusTrunc_eq_partialWeightedProduct A hirr β t]
    exact hcont.continuousAt.tendsto.comp (tendsto_partialWeightedProduct A hprim hβ t)
  exact tendsto_nhds_unique hlhs hrhs

/-- Infinite weighted matrix-product representation of `measureFourier (initialErdosMeasure A β) t`
for a primitive automaton with nonempty initial state set and `β > 1`. -/
theorem measureFourier_initialErdosMeasure_eq_infiniteWeightedProduct
    [Fintype V] [DecidableEq V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty) {β : ℝ}
    (hβ : 1 < β) (t : ℝ) :
    measureFourier (initialErdosMeasure A β) t =
      ((initialVec A ⬝ᵥ rightPerronVec A : ℝ) : ℂ)⁻¹ *
        (((fun i ↦ (initialVec A i : ℂ)) ᵥ* infiniteWeightedProduct A β t) ⬝ᵥ
          (fun i ↦ (rightPerronVec A i : ℂ))) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hirr := hprim.isIrreducible
  have _ : IsProbabilityMeasure (initialMeasure A) :=
    isProbabilityMeasure_initialMeasure A hirr hI
  let truncInit : ℕ → initialShift A → ℝ := fun N x ↦ phiPlusTrunc A β N (inclInitial A x)
  have hcont_trunc : ∀ N, Continuous (truncInit N) := fun N ↦
    (continuous_phiPlusTrunc A β N).comp (continuous_inclInitial A)
  have hfin : ∀ N : ℕ,
      ∫ x : initialShift A,
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(truncInit N x) * ↑t) ∂(initialMeasure A) =
        ((initialVec A ⬝ᵥ rightPerronVec A : ℝ) : ℂ)⁻¹ *
          (((fun i ↦ (initialVec A i : ℂ)) ᵥ* partialWeightedProduct A β t N) ⬝ᵥ
            (fun i ↦ (rightPerronVec A i : ℂ))) := fun N ↦ by
    let c : List.Vector A.alphabet N → ℂ := fun v ↦
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(∑ k : Fin N, ((v.get k : ℤ) : ℝ) / β ^ ((k : ℕ) + 1)) * ↑t)
    have hpart : (fun x : initialShift A ↦
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(truncInit N x) * ↑t)) =
        fun x : initialShift A ↦
          ∑ v : List.Vector A.alphabet N,
            (initialCylinder A (v.toList.map Subtype.val)).indicator (fun _ ↦ c v) x := by
      ext x
      let vx := vecOfShiftSlice (fun y k ↦ mem_alphabet_of_mem_initialShift A y.2 k) N x
      rw [Finset.sum_eq_single vx]
      · have hmem : x ∈ initialCylinder A (vx.toList.map Subtype.val) :=
          (mem_initialCylinder_iff A).mpr
            ((prefix_eq_toList_map_iff _ x vx).mpr rfl)
        rw [Set.indicator_of_mem hmem]
        dsimp only [c, vx, vecOfShiftSlice, truncInit, phiPlusTrunc]
        simp [coe_inclInitial_apply]
      · intro v _ hne
        have hnot : x ∉ initialCylinder A (v.toList.map Subtype.val) := by
          rw [mem_initialCylinder_iff, prefix_eq_toList_map_iff]
          exact hne.symm
        exact Set.indicator_of_notMem hnot _
      · intro hnot
        exact absurd (Finset.mem_univ vx) hnot
    rw [hpart, integral_sum_finset (initialMeasure A) Finset.univ _ fun v _ ↦
      (integrable_const (c v)).indicator (measurableSet_initialCylinder A _),
      vecMul_partialWeightedProduct_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_initialCylinder A _), Complex.real_smul,
      initialMeasure_real_initialCylinder A hirr hI (v.toList.map Subtype.val)]
    have hlen : (v.toList.map Subtype.val).length = N := by simp
    have hcoeff :
        ((((perronEigenvalue A)⁻¹ ^ N *
            (((initialVec A ᵥ* wordMatrixReal A (v.toList.map Subtype.val)) ⬝ᵥ rightPerronVec A) /
              (initialVec A ⬝ᵥ rightPerronVec A)) : ℝ) : ℂ)) =
          ((initialVec A ⬝ᵥ rightPerronVec A : ℝ) : ℂ)⁻¹ *
            ((((perronEigenvalue A)⁻¹ ^ N *
              ((initialVec A ᵥ* wordMatrixReal A (v.toList.map Subtype.val)) ⬝ᵥ
                rightPerronVec A) : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      rw [div_eq_mul_inv]
      ring
    rw [hlen, hcoeff]
    dsimp only [c]
    ring
  have hlhs : Tendsto
      (fun N : ℕ ↦ ∫ x : initialShift A,
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(truncInit N x) * ↑t) ∂(initialMeasure A))
      atTop (nhds (measureFourier (initialErdosMeasure A β) t)) := by
    have hlim : measureFourier (initialErdosMeasure A β) t =
        ∫ x : initialShift A,
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(phiInitial A β x) * ↑t)
            ∂(initialMeasure A) := by
      rw [measureFourier_def, initialErdosMeasure_def,
        integral_map (measurable_phiInitial A hβ).aemeasurable
          (continuous_exp_fourier_fst t).aestronglyMeasurable]
    rw [hlim]
    refine tendsto_integral_of_dominated_convergence (fun _ : initialShift A ↦ (1 : ℝ))
      (fun N ↦ ((continuous_exp_fourier_fst t).comp (hcont_trunc N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N ↦ Filter.Eventually.of_forall fun x ↦ (norm_exp_fourier _ t).le)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [← phiPlus_inclInitial A β x]
    exact ((continuous_exp_fourier_fst t).tendsto (phiPlus A β (inclInitial A x))).comp
      (tendsto_phiPlusTrunc A hβ (inclInitial A x))
  have hcont : Continuous fun B : Matrix V V ℂ ↦
      ((initialVec A ⬝ᵥ rightPerronVec A : ℝ) : ℂ)⁻¹ *
        (((fun i ↦ (initialVec A i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (rightPerronVec A i : ℂ))) :=
    continuous_const.mul
      ((continuous_const.matrix_vecMul continuous_id).dotProduct continuous_const)
  have hrhs : Tendsto
      (fun N : ℕ ↦ ∫ x : initialShift A,
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(truncInit N x) * ↑t) ∂(initialMeasure A))
      atTop (nhds (((initialVec A ⬝ᵥ rightPerronVec A : ℝ) : ℂ)⁻¹ *
        (((fun i ↦ (initialVec A i : ℂ)) ᵥ* infiniteWeightedProduct A β t) ⬝ᵥ
          (fun i ↦ (rightPerronVec A i : ℂ))))) := by
    simp_rw [hfin]
    exact hcont.continuousAt.tendsto.comp (tendsto_partialWeightedProduct A hprim hβ t)
  exact tendsto_nhds_unique hlhs hrhs

end WeightedProductFourier

/-! ### 3. Two-sided Minkowski conjugate lift, torus map, and uniform truncation -/

section TorusLift

variable {V : Type*}

private theorem summable_neg_conjugate_series (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) (x : twoSidedShift A) {γ : ℂ}
    (hγ : γ ∈ pisotConjugates β) (hne : γ ≠ (β : ℂ)) :
    Summable fun k : ℕ ↦ (x.1 (-(k : ℤ)) : ℂ) * γ ^ k := by
  let M : ℝ := ∑ a ∈ A.alphabet, |(a : ℝ)|
  have hlt : ‖γ‖ < 1 := norm_lt_one_of_mem_pisotConjugates hβ hγ hne
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg γ) hlt).mul_left M) fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  have habs : |(x.1 (-(k : ℤ)) : ℝ)| ≤ M :=
    Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun a _ ↦ abs_nonneg _)
      (mem_alphabet_of_mem_twoSidedShift A x.2 (-(k : ℤ)))
  exact mul_le_mul_of_nonneg_right habs (pow_nonneg (norm_nonneg γ) k)

private theorem star_eq_ofReal_iff {z : ℂ} {r : ℝ} :
    star z = (r : ℂ) ↔ z = (r : ℂ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  simpa using congrArg star h

/-- Two-sided Minkowski Galois-conjugate lift `widetildePhi A hβ : twoSidedShift A →
pisotConjugateSubspace β` sending `x` to `phiPlus A β (projPlus A x)` at `γ = β` and to
`- ∑' k : ℕ, x_{-k} * γ ^ k` at every Galois conjugate `γ ≠ β`. -/
noncomputable def widetildePhi (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) : pisotConjugateSubspace β :=
  ⟨fun γ ↦
    if γ = ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩ then (phiPlus A β (projPlus A x) : ℂ)
    else -∑' k : ℕ, (x.1 (-(k : ℤ)) : ℂ) * γ.1 ^ k,
  mem_pisotConjugateSubspace_iff.mpr fun γ ↦ by
    dsimp only
    let β₀ : ↥(pisotConjugates β) := ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩
    let γ' : ↥(pisotConjugates β) := ⟨star γ.1, star_mem_pisotConjugates_iff.mpr γ.2⟩
    by_cases hγ : γ = β₀
    · have hγ' : γ' = β₀ := Subtype.ext (star_eq_ofReal_iff.mpr (congrArg Subtype.val hγ))
      rw [ite_eq_left_iff.mpr fun h ↦ (h hγ').elim, ite_eq_left_iff.mpr fun h ↦ (h hγ).elim,
        Complex.star_def, Complex.conj_ofReal]
    · have hγ' : γ' ≠ β₀ := fun h ↦
        hγ (Subtype.ext (star_eq_ofReal_iff.mp (congrArg Subtype.val h)))
      rw [ite_eq_right_iff.mpr fun h ↦ (hγ' h).elim, ite_eq_right_iff.mpr fun h ↦ (hγ h).elim,
        star_neg, neg_inj, Complex.star_def, Complex.conj_tsum]
      refine tsum_congr fun k ↦ ?_
      simp⟩

/-- Coordinatewise evaluation of `widetildePhi`. -/
@[simp, grind =]
theorem widetildePhi_apply (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) (γ : ↥(pisotConjugates β)) :
    (widetildePhi A hβ x).1 γ =
      if γ.1 = (β : ℂ) then (phiPlus A β (projPlus A x) : ℂ)
      else -∑' k : ℕ, (x.1 (-(k : ℤ)) : ℂ) * γ.1 ^ k := by
  change (if γ = ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩ then _ else _) = _
  simp [Subtype.ext_iff]

/-- Definitional unfolding of `widetildePhi` on underlying functions. -/
theorem widetildePhi_def (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) :
    (widetildePhi A hβ x : ↥(pisotConjugates β) → ℂ) =
      fun γ ↦
        if γ.1 = (β : ℂ) then (phiPlus A β (projPlus A x) : ℂ)
        else -∑' k : ℕ, (x.1 (-(k : ℤ)) : ℂ) * γ.1 ^ k := by
  ext γ
  exact widetildePhi_apply A hβ x γ

/-- The dominant `β`-coordinate of `widetildePhi A hβ x` recovers `phiPlus A β (projPlus A x)`. -/
@[grind =]
theorem pisotBetaCoord_widetildePhi (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) :
    pisotBetaCoord hβ (widetildePhi A hβ x) = phiPlus A β (projPlus A x) := by
  simp

/-- `widetildePhi A hβ` is continuous on `twoSidedShift A`. -/
theorem continuous_widetildePhi (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Continuous (widetildePhi A hβ) := by
  refine Continuous.subtype_mk (continuous_pi fun γ ↦ ?_) _
  by_cases hγ : γ = ⟨(β : ℂ), ofReal_mem_pisotConjugates hβ⟩
  · simp only [hγ, ↓reduceIte]
    exact Complex.continuous_ofReal.comp
      ((continuous_phiPlus A hβ.one_lt).comp (continuous_projPlus A))
  · simp only [hγ, ↓reduceIte]
    have hγ_ne : γ.1 ≠ (β : ℂ) := fun h ↦ hγ (Subtype.ext h)
    refine Continuous.neg ?_
    let M : ℝ := ∑ a ∈ A.alphabet, |(a : ℝ)|
    have hlt : ‖γ.1‖ < 1 := norm_lt_one_of_mem_pisotConjugates hβ γ.2 hγ_ne
    refine continuous_tsum
      (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg γ.1) hlt).mul_left M)
      (fun k x ↦ ?_)
    · have hc : Continuous fun x : twoSidedShift A ↦ (x.1 (-(k : ℤ)) : ℂ) :=
        continuous_bot.comp ((continuous_apply (-(k : ℤ))).comp continuous_subtype_val)
      exact hc.mul continuous_const
    · rw [norm_mul, norm_pow, Complex.norm_intCast]
      have habs : |(x.1 (-(k : ℤ)) : ℝ)| ≤ M :=
        Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun a _ ↦ abs_nonneg _)
          (mem_alphabet_of_mem_twoSidedShift A x.2 (-(k : ℤ)))
      exact mul_le_mul_of_nonneg_right habs (pow_nonneg (norm_nonneg γ.1) k)

/-- `widetildePhi A hβ` is Borel measurable on `twoSidedShift A`. -/
theorem measurable_widetildePhi (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Measurable (widetildePhi A hβ) :=
  (continuous_widetildePhi A hβ).measurable

/-- Compactness of `Set.range (widetildePhi A hβ)` in `pisotConjugateSubspace β`. -/
theorem isCompact_range_widetildePhi (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    IsCompact (Set.range (widetildePhi A hβ)) :=
  isCompact_range (continuous_widetildePhi A hβ)

/-- The Pisot torus map `torusMap A hβ : twoSidedShift A → UnitAddTorus (Fin (pisotDegree β))`,
defined by projecting `pisotRho β (widetildePhi A hβ x)` modulo `ℤ ^ (pisotDegree β)`. -/
noncomputable def torusMap (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) : UnitAddTorus (Fin (pisotDegree β)) :=
  torusQuot (pisotDegree β) (pisotRho β (widetildePhi A hβ x))

/-- Definitional unfolding of `torusMap`. -/
theorem torusMap_def (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) :
    torusMap A hβ x = torusQuot (pisotDegree β) (pisotRho β (widetildePhi A hβ x)) := by rfl

/-- `torusMap A hβ` is continuous on `twoSidedShift A`. -/
theorem continuous_torusMap (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Continuous (torusMap A hβ) := by
  have heq : torusMap A hβ =
      torusQuot (pisotDegree β) ∘ pisotRhoEquiv hβ ∘ widetildePhi A hβ := by
    ext x m; simp [torusMap_def]
  rw [heq]
  exact (continuous_torusQuot _).comp
    ((pisotRhoEquiv hβ).continuous.comp (continuous_widetildePhi A hβ))

/-- `torusMap A hβ` is Borel measurable on `twoSidedShift A`. -/
theorem measurable_torusMap (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Measurable (torusMap A hβ) :=
  (continuous_torusMap A hβ).measurable

/-- Finite two-sided truncation `torusMapTrunc A hβ n : twoSidedShift A →
UnitAddTorus (Fin (pisotDegree β))` summing digits from index `-n` to `∞` modulo `1`. -/
noncomputable def torusMapTrunc (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (n : ℕ) (x : twoSidedShift A) : UnitAddTorus (Fin (pisotDegree β)) :=
  torusQuot (pisotDegree β) fun m ↦
    pisotBetaCoord hβ (widetildePhi A hβ x) * β ^ (m : ℕ) +
      ∑ k ∈ Finset.range (n + 1), (x.1 (-(k : ℤ)) : ℝ) * β ^ (k + (m : ℕ))

/-- Explicit two-sided series formula for `torusMapTrunc`. -/
theorem torusMapTrunc_def (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (n : ℕ) (x : twoSidedShift A) :
    torusMapTrunc A hβ n x =
      torusQuot (pisotDegree β) fun m ↦
        phiPlus A β (projPlus A x) * β ^ (m : ℕ) +
          ∑ k ∈ Finset.range (n + 1), (x.1 (-(k : ℤ)) : ℝ) * β ^ (k + (m : ℕ)) := by
  simp [torusMapTrunc]

/-- `torusMapTrunc A hβ n` is continuous on `twoSidedShift A`. -/
theorem continuous_torusMapTrunc (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (n : ℕ) : Continuous (torusMapTrunc A hβ n) := by
  refine (continuous_torusQuot _).comp (continuous_pi fun m ↦ ?_)
  refine (((pisotBetaCoord hβ).continuous.comp (continuous_widetildePhi A hβ)).mul
    continuous_const).add ?_
  refine continuous_sum_finset (Finset.range (n + 1)) fun k _ ↦ ?_
  have hc : Continuous fun x : twoSidedShift A ↦ (x.1 (-(k : ℤ)) : ℝ) :=
    continuous_bot.comp ((continuous_apply (-(k : ℤ))).comp continuous_subtype_val)
  exact hc.mul continuous_const

/-- `torusMapTrunc A hβ n` is Borel measurable on `twoSidedShift A`. -/
theorem measurable_torusMapTrunc (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (n : ℕ) : Measurable (torusMapTrunc A hβ n) :=
  (continuous_torusMapTrunc A hβ n).measurable

private theorem pisotRho_widetildePhi_apply (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) (x : twoSidedShift A) (m : Fin (pisotDegree β)) :
    pisotRho β (widetildePhi A hβ x) m =
      phiPlus A β (projPlus A x) * β ^ (m : ℕ) -
        ∑ γ ∈ (pisotConjugates β).erase (β : ℂ),
          ∑' k : ℕ, (x.1 (-(k : ℤ)) : ℝ) * (γ ^ (k + (m : ℕ))).re := by
  classical
  let g : ℂ → ℂ := fun γ ↦ γ ^ (m : ℕ) *
    if γ = (β : ℂ) then (phiPlus A β (projPlus A x) : ℂ)
    else -∑' k : ℕ, (x.1 (-(k : ℤ)) : ℂ) * γ ^ k
  have hsum_eq : (∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * (widetildePhi A hβ x).1 γ) =
      ∑ γ ∈ pisotConjugates β, g γ := by
    simp_rw [widetildePhi_apply]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (pisotConjugates β) g
  rw [pisotRho_apply, hsum_eq, ← Finset.add_sum_erase (pisotConjugates β) g
    (ofReal_mem_pisotConjugates hβ), Complex.add_re]
  have hdom : (g (β : ℂ)).re = phiPlus A β (projPlus A x) * β ^ (m : ℕ) := by
    simp only [g, ↓reduceIte, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hdom, Complex.re_sum]
  have herase : (∑ γ ∈ (pisotConjugates β).erase (β : ℂ), (g γ).re) =
      -∑ γ ∈ (pisotConjugates β).erase (β : ℂ),
        ∑' k : ℕ, (x.1 (-(k : ℤ)) : ℝ) * (γ ^ (k + (m : ℕ))).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hmem := Finset.mem_of_mem_erase hγ
    have hne := Finset.ne_of_mem_erase hγ
    simp only [g, hne, ↓reduceIte, mul_neg, Complex.neg_re, neg_inj, ← tsum_mul_left]
    have hsum_γ : Summable fun k : ℕ ↦ γ ^ (m : ℕ) * ((x.1 (-(k : ℤ)) : ℂ) * γ ^ k) :=
      (summable_neg_conjugate_series A hβ x hmem hne).mul_left (γ ^ (m : ℕ))
    rw [Complex.re_tsum hsum_γ]
    refine tsum_congr fun k ↦ ?_
    have hmul : γ ^ (m : ℕ) * ((x.1 (-(k : ℤ)) : ℂ) * γ ^ k) =
        (x.1 (-(k : ℤ)) : ℝ) * γ ^ (k + (m : ℕ)) := by
      rw [Complex.ofReal_intCast, pow_add]; ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [herase, sub_eq_add_neg]

private theorem summable_erase_conjugate_re (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) (x : twoSidedShift A) (m : Fin (pisotDegree β)) {γ : ℂ}
    (hγ : γ ∈ (pisotConjugates β).erase (β : ℂ)) :
    Summable fun k : ℕ ↦ (x.1 (-(k : ℤ)) : ℝ) * (γ ^ (k + (m : ℕ))).re := by
  have hmem := Finset.mem_of_mem_erase hγ
  have hne := Finset.ne_of_mem_erase hγ
  have hsum_c : Summable fun k : ℕ ↦ ((x.1 (-(k : ℤ)) : ℂ) * γ ^ k) * γ ^ (m : ℕ) :=
    (summable_neg_conjugate_series A hβ x hmem hne).mul_right (γ ^ (m : ℕ))
  have hre := Complex.hasSum_re hsum_c.hasSum
  refine ⟨_, hre.congr_fun fun k ↦ ?_⟩
  have hmul : ((x.1 (-(k : ℤ)) : ℂ) * γ ^ k) * γ ^ (m : ℕ) =
      (x.1 (-(k : ℤ)) : ℝ) * γ ^ (k + (m : ℕ)) := by
    rw [Complex.ofReal_intCast, pow_add]; ring
  rw [hmul, Complex.re_ofReal_mul]

/-- Uniform convergence of `torusMapTrunc A hβ n` to `torusMap A hβ` on `twoSidedShift A` as
`n → ∞`, proved via integer Newton power-sum traces and contraction of non-dominant Pisot
conjugates. -/
theorem tendstoUniformly_torusMapTrunc (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) :
    TendstoUniformly (torusMapTrunc A hβ) (torusMap A hβ) atTop := by
  classical
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ_bound⟩ := exists_norm_le_of_mem_pisotConjugates hβ
  let M : ℝ := ∑ a ∈ A.alphabet, |(a : ℝ)|
  let s : Finset ℂ := (pisotConjugates β).erase (β : ℂ)
  let C : ℝ := (s.card : ℝ) * M * (1 - ρ)⁻¹
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hC0 : 0 ≤ C := by positivity
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ C * ρ ^ (n + 1)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (tendsto_add_atTop_nat 1)).const_mul C
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 (n + 1)))] at hn
  let tailVec : Fin (pisotDegree β) → ℝ := fun m ↦
    ∑ γ ∈ s, ∑' k : ℕ,
      (x.1 (-((k + (n + 1) : ℕ) : ℤ)) : ℝ) * (γ ^ (k + (n + 1) + (m : ℕ))).re
  have hquot_eq : torusMapTrunc A hβ n x - torusMap A hβ x =
      torusQuot (pisotDegree β) tailVec := by
    let truncReal : Fin (pisotDegree β) → ℝ := fun m ↦
      phiPlus A β (projPlus A x) * β ^ (m : ℕ) +
        ∑ k ∈ Finset.range (n + 1), (x.1 (-(k : ℤ)) : ℝ) * β ^ (k + (m : ℕ))
    let intVec : Fin (pisotDegree β) → ℤ := fun m ↦
      ∑ k ∈ Finset.range (n + 1), x.1 (-(k : ℤ)) * pisotPowerTrace β (k + (m : ℕ))
    have hvec : truncReal - pisotRho β (widetildePhi A hβ x) =
        tailVec + fun m ↦ (intVec m : ℝ) := by
      ext m
      simp only [Pi.sub_apply, Pi.add_apply, truncReal, tailVec, intVec,
        pisotRho_widetildePhi_apply A hβ x m]
      have hsplit_s : (∑ γ ∈ s, ∑' k : ℕ, (x.1 (-(k : ℤ)) : ℝ) * (γ ^ (k + (m : ℕ))).re) =
          (∑ γ ∈ s, ∑ k ∈ Finset.range (n + 1),
              (x.1 (-(k : ℤ)) : ℝ) * (γ ^ (k + (m : ℕ))).re) +
            ∑ γ ∈ s, ∑' k : ℕ,
              (x.1 (-((k + (n + 1) : ℕ) : ℤ)) : ℝ) * (γ ^ (k + (n + 1) + (m : ℕ))).re := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun γ hγ ↦
          ((summable_erase_conjugate_re A hβ x m hγ).sum_add_tsum_nat_add (n + 1)).symm
      rw [hsplit_s, Finset.sum_comm (s := s), Int.cast_sum]
      have htrace_sum : (∑ k ∈ Finset.range (n + 1), (x.1 (-(k : ℤ)) : ℝ) * β ^ (k + (m : ℕ))) +
            (∑ k ∈ Finset.range (n + 1), ∑ γ ∈ s,
              (x.1 (-(k : ℤ)) : ℝ) * (γ ^ (k + (m : ℕ))).re) =
          ∑ k ∈ Finset.range (n + 1),
            ((x.1 (-(k : ℤ)) * pisotPowerTrace β (k + (m : ℕ)) : ℤ) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_add, pow_add_sum_erase_pisotConjugates_re hβ (k + (m : ℕ)),
          Int.cast_mul]
      linarith [htrace_sum]
    rw [torusMapTrunc_def, torusMap_def, ← map_sub (torusQuot (pisotDegree β))]
    change torusQuot (pisotDegree β) (truncReal - pisotRho β (widetildePhi A hβ x)) = _
    rw [hvec, torusQuot_add_intCast]
  rw [dist_comm, dist_eq_norm, hquot_eq]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 (n + 1)))).mpr
    (fun m ↦ ?_) |>.trans_lt hn
  rw [torusQuot_apply]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs]
  dsimp only [tailVec]
  calc |∑ γ ∈ s, ∑' k : ℕ,
        (x.1 (-((k + (n + 1) : ℕ) : ℤ)) : ℝ) * (γ ^ (k + (n + 1) + (m : ℕ))).re|
      ≤ ∑ γ ∈ s, |∑' k : ℕ,
          (x.1 (-((k + (n + 1) : ℕ) : ℤ)) : ℝ) * (γ ^ (k + (n + 1) + (m : ℕ))).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ ∈ s, M * (1 - ρ)⁻¹ * ρ ^ (n + 1) := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        have hγ_le : ‖γ‖ ≤ ρ :=
          hρ_bound γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ)
        have hsum_k : Summable fun k : ℕ ↦
            (x.1 (-((k + (n + 1) : ℕ) : ℤ)) : ℝ) * (γ ^ (k + (n + 1) + (m : ℕ))).re :=
          (summable_erase_conjugate_re A hβ x m hγ).comp_injective (add_left_injective (n + 1))
        have hgeom : Summable fun k : ℕ ↦ (M * ρ ^ (n + 1)) * ρ ^ k :=
          (summable_geometric_of_lt_one hρ0 hρ1).mul_left (M * ρ ^ (n + 1))
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hsum_k.norm).trans ?_
        refine (hsum_k.norm.tsum_le_tsum (fun k ↦ ?_) hgeom).trans ?_
        · rw [Real.norm_eq_abs, abs_mul]
          have habs_x : |(x.1 (-((k + (n + 1) : ℕ) : ℤ)) : ℝ)| ≤ M :=
            Finset.single_le_sum (f := fun a : ℤ ↦ |(a : ℝ)|) (fun a _ ↦ abs_nonneg _)
              (mem_alphabet_of_mem_twoSidedShift A x.2 _)
          have habs_γ : |(γ ^ (k + (n + 1) + (m : ℕ))).re| ≤ ρ ^ (n + 1) * ρ ^ k := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_pow]
            refine (pow_le_pow_left₀ (norm_nonneg γ) hγ_le _).trans ?_
            rw [show k + (n + 1) + (m : ℕ) = ((n + 1) + k) + (m : ℕ) by omega, pow_add, pow_add]
            exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hρ0 _))
              (pow_le_one₀ hρ0 hρ1.le)
          calc |(x.1 (-((k + (n + 1) : ℕ) : ℤ)) : ℝ)| * |(γ ^ (k + (n + 1) + (m : ℕ))).re|
              ≤ M * (ρ ^ (n + 1) * ρ ^ k) :=
                mul_le_mul habs_x habs_γ (abs_nonneg _) hM0
            _ = (M * ρ ^ (n + 1)) * ρ ^ k := by ring
        · rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
          exact le_of_eq (by ring)
    _ = C * ρ ^ (n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C]; ring

/-- Pointwise convergence of `torusMapTrunc A hβ n x` to `torusMap A hβ x` as `n → ∞`. -/
theorem tendsto_torusMapTrunc (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) :
    Tendsto (fun n : ℕ ↦ torusMapTrunc A hβ n x) atTop (nhds (torusMap A hβ x)) :=
  (tendstoUniformly_torusMapTrunc A hβ).tendsto_at x

/-- Finite-to-one property of `torusQuot (pisotDegree β) ∘ pisotRho β` on the compact set
`Set.range (widetildePhi A hβ)`: every fiber over `t : UnitAddTorus (Fin (pisotDegree β))`
intersected with `Set.range (widetildePhi A hβ)` is finite. -/
theorem finite_preimage_torusQuot_pisotRho_inter_range_widetildePhi (A : LabeledAutomaton V)
    {β : ℝ} (hβ : TauCeti.IsPisot β) (t : UnitAddTorus (Fin (pisotDegree β))) :
    (Set.range (widetildePhi A hβ) ∩
      (fun w ↦ torusQuot (pisotDegree β) (pisotRho β w)) ⁻¹' {t}).Finite := by
  set S := Set.range (widetildePhi A hβ) ∩
    (fun w ↦ torusQuot (pisotDegree β) (pisotRho β w)) ⁻¹' {t}
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨w₀, hw₀⟩
  · rw [hEmpty]; exact Set.finite_empty
  · have hK_compact : IsCompact (pisotRho β '' Set.range (widetildePhi A hβ)) := by
      rw [← coe_pisotRhoEquiv hβ]
      exact (isCompact_range_widetildePhi A hβ).image (pisotRhoEquiv hβ).continuous
    obtain ⟨R, hR⟩ := hK_compact.isBounded.exists_pos_norm_le
    let B : ℕ := ⌊2 * R⌋₊
    let F : Set (Fin (pisotDegree β) → ℤ) :=
      Set.univ.pi fun _ : Fin (pisotDegree β) ↦ Set.Icc (-(B : ℤ)) (B : ℤ)
    have hF_fin : F.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    refine Set.Finite.of_finite_image ?_ (pisotRho_bijective hβ).1.injOn
    refine (hF_fin.image fun k : Fin (pisotDegree β) → ℤ ↦
      fun m : Fin (pisotDegree β) ↦ pisotRho β w₀ m + (k m : ℝ)).subset ?_
    rintro _ ⟨w, ⟨hw_range, hw_t⟩, rfl⟩
    have hw_norm : ‖pisotRho β w‖ ≤ R := hR.2 (pisotRho β w) ⟨w, hw_range, rfl⟩
    have hw₀_norm : ‖pisotRho β w₀‖ ≤ R := hR.2 (pisotRho β w₀) ⟨w₀, hw₀.1, rfl⟩
    have hex : ∀ m : Fin (pisotDegree β), ∃ k : ℤ,
        k ∈ Set.Icc (-(B : ℤ)) (B : ℤ) ∧ pisotRho β w₀ m + (k : ℝ) = pisotRho β w m := by
      intro m
      have hquot_m : ((pisotRho β w m - pisotRho β w₀ m : ℝ) : UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.mk_sub, ← torusQuot_apply, ← torusQuot_apply]
        have h1 : torusQuot (pisotDegree β) (pisotRho β w) = t := hw_t
        have h2 : torusQuot (pisotDegree β) (pisotRho β w₀) = t := hw₀.2
        rw [h1, h2, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hquot_m
      obtain ⟨k, hk⟩ := hquot_m
      have hk_eq : (k : ℝ) = pisotRho β w m - pisotRho β w₀ m := by simpa using hk
      have hk_abs : |(k : ℝ)| ≤ 2 * R := by
        rw [hk_eq, ← Real.norm_eq_abs, ← Pi.sub_apply]
        calc ‖(pisotRho β w - pisotRho β w₀) m‖
            ≤ ‖pisotRho β w - pisotRho β w₀‖ := norm_le_pi_norm _ m
          _ ≤ ‖pisotRho β w‖ + ‖pisotRho β w₀‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hw_norm hw₀_norm
          _ = 2 * R := by ring
      have hk_lt : |(k : ℝ)| < ((B : ℤ) + 1 : ℝ) := by
        simpa [B] using hk_abs.trans_lt (Nat.lt_floor_add_one (2 * R))
      have hk_int : |k| < (B : ℤ) + 1 := by exact_mod_cast hk_lt
      rw [abs_lt] at hk_int
      exact ⟨k, ⟨by omega, by omega⟩, by linarith⟩
    choose k hk_mem hk_eq using hex
    exact ⟨k, fun m _ ↦ hk_mem m, funext hk_eq⟩

/-- The torus measure `torusMeasure A hβ = (twoSidedParryMeasure A).map (torusMap A hβ)` on
`UnitAddTorus (Fin (pisotDegree β))`. -/
noncomputable def torusMeasure [Fintype V] (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) : Measure (UnitAddTorus (Fin (pisotDegree β))) :=
  (twoSidedParryMeasure A).map (torusMap A hβ)

/-- Definitional unfolding of `torusMeasure`. -/
theorem torusMeasure_def [Fintype V] (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) :
    torusMeasure A hβ = (twoSidedParryMeasure A).map (torusMap A hβ) := by rfl

/-- `torusMeasure A hβ` is a Borel probability measure on `UnitAddTorus (Fin (pisotDegree β))` when
`A` is irreducible on a nonempty state set. -/
theorem isProbabilityMeasure_torusMeasure [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    IsProbabilityMeasure (torusMeasure A hβ) := by
  have _ := isProbabilityMeasure_twoSidedParryMeasure A hirr
  rw [torusMeasure_def]; infer_instance

end TorusLift

/-! ### 4. Asymptotic Fourier limits along Pisot powers and torus Fourier coefficients -/

section TorusFourierLimits

variable {V : Type*}

/-- Weak convergence of the truncated torus pushforward probability measures
`ProbabilityMeasure.map ⟨twoSidedParryMeasure A, _⟩ (torusMapTrunc A hβ n)` to `torusMeasure A hβ`
as `n → ∞`. -/
theorem tendsto_probabilityMeasure_map_torusMapTrunc [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ}
    (hβ : TauCeti.IsPisot β) :
    Tendsto
      (fun n : ℕ ↦
        ProbabilityMeasure.map
          (⟨twoSidedParryMeasure A, isProbabilityMeasure_twoSidedParryMeasure A hirr⟩ :
            ProbabilityMeasure (twoSidedShift A))
          (torusMapTrunc A hβ n))
      atTop
      (nhds (⟨torusMeasure A hβ, isProbabilityMeasure_torusMeasure A hirr hβ⟩ :
        ProbabilityMeasure (UnitAddTorus (Fin (pisotDegree β))))) := by
  have h := tendsto_probabilityMeasure_map_of_tendsto
    (⟨twoSidedParryMeasure A, isProbabilityMeasure_twoSidedParryMeasure A hirr⟩ :
      ProbabilityMeasure (twoSidedShift A))
    (continuous_torusMapTrunc A hβ) (continuous_torusMap A hβ) (tendsto_torusMapTrunc A hβ)
  have hlim : ProbabilityMeasure.map
      (⟨twoSidedParryMeasure A, isProbabilityMeasure_twoSidedParryMeasure A hirr⟩ :
        ProbabilityMeasure (twoSidedShift A)) (torusMap A hβ) =
      (⟨torusMeasure A hβ, isProbabilityMeasure_torusMeasure A hirr hβ⟩ :
        ProbabilityMeasure (UnitAddTorus (Fin (pisotDegree β)))) := Subtype.ext rfl
  rwa [hlim] at h

private theorem coe_shiftTwoSided_symm_iterate_apply (A : LabeledAutomaton V) (d : ℕ)
    (x : twoSidedShift A) (k : ℤ) :
    (((shiftTwoSided A).symm)^[d] x).1 k = x.1 (k - d) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', coe_shiftTwoSided_symm_apply, ih]
    exact congrArg x.1 (by omega)

private theorem shiftPlus_iterate_projPlus_shiftTwoSided_symm_iterate (A : LabeledAutomaton V)
    (d : ℕ) (x : twoSidedShift A) :
    (shiftPlus A)^[d] (projPlus A (((shiftTwoSided A).symm)^[d] x)) = projPlus A x := by
  ext k
  rw [coe_shiftPlus_iterate_apply, coe_projPlus_apply, coe_shiftTwoSided_symm_iterate_apply,
    coe_projPlus_apply]
  exact congrArg x.1 (by omega)

private theorem torusMapTrunc_real_eq_shift_phiPlus (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) (n : ℕ) (x : twoSidedShift A) (q : Fin (pisotDegree β)) :
    phiPlus A β (projPlus A x) * β ^ (q : ℕ) +
        ∑ k ∈ Finset.range (n + 1), (x.1 (-(k : ℤ)) : ℝ) * β ^ (k + (q : ℕ)) =
      phiPlus A β (projPlus A (((shiftTwoSided A).symm)^[n + 1] x)) *
        β ^ (n + 1) * β ^ (q : ℕ) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ.one_lt
  have hβ_ne : β ≠ 0 := hβ0.ne'
  let y := ((shiftTwoSided A).symm)^[n + 1] x
  have hphi := phiPlus_eq_phiLang_add_shiftPlus_iterate A hβ.one_lt (n + 1) (projPlus A y)
  rw [shiftPlus_iterate_projPlus_shiftTwoSided_symm_iterate A (n + 1) x] at hphi
  have hmul_phi : phiPlus A β (projPlus A y) * β ^ (n + 1) =
      phiLang β (List.ofFn fun i : Fin (n + 1) ↦ (projPlus A y).1 i) * β ^ (n + 1) +
        phiPlus A β (projPlus A x) := by
    rw [hphi, add_mul, div_mul_cancel₀ _ (pow_ne_zero (n + 1) hβ_ne)]
  have hlang : phiLang β (List.ofFn fun i : Fin (n + 1) ↦ (projPlus A y).1 i) * β ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (x.1 (-(k : ℤ)) : ℝ) * β ^ k := by
    rw [← phiPlusTrunc_eq_phiLang_ofFn A β (n + 1) (projPlus A y), phiPlusTrunc_def,
      Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ (x.1 (-(k : ℤ)) : ℝ) * β ^ k) (n + 1),
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev, coe_projPlus_apply, y,
      coe_shiftTwoSided_symm_iterate_apply]
    have hidx : ((n + 1 - ((k : ℕ) + 1) : ℕ) : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = -(k : ℤ) := by
      have hk := k.2; omega
    have hpow : β ^ (n + 1) = β ^ (n + 1 - ((k : ℕ) + 1) + 1) * β ^ (k : ℕ) := by
      rw [← pow_add]; exact congrArg (β ^ ·) (by have hk := k.2; omega)
    rw [hidx, hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hβ_ne)]
  rw [hmul_phi, hlang, add_comm, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, mul_assoc]

private theorem map_shiftTwoSided_symm_twoSidedParryMeasure [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) :
    (twoSidedParryMeasure A).map (shiftTwoSided A).symm = twoSidedParryMeasure A := by
  have hmp := measurePreserving_shiftTwoSided A hirr
  calc (twoSidedParryMeasure A).map (shiftTwoSided A).symm
      = ((twoSidedParryMeasure A).map (shiftTwoSided A)).map (shiftTwoSided A).symm := by
          rw [hmp.map_eq]
    _ = (twoSidedParryMeasure A).map ((shiftTwoSided A).symm ∘ shiftTwoSided A) :=
          Measure.map_map (measurable_shiftTwoSided_symm A) (measurable_shiftTwoSided A)
    _ = twoSidedParryMeasure A := by
          rw [show (shiftTwoSided A).symm ∘ shiftTwoSided A = id from
            funext (shiftTwoSided A).left_inv, Measure.map_id]

private theorem map_shiftTwoSided_symm_iterate_twoSidedParryMeasure [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) (d : ℕ) :
    (twoSidedParryMeasure A).map (((shiftTwoSided A).symm)^[d]) = twoSidedParryMeasure A := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ', ← Measure.map_map (measurable_shiftTwoSided_symm A)
      ((measurable_shiftTwoSided_symm A).iterate d), ih,
      map_shiftTwoSided_symm_twoSidedParryMeasure A hirr]

/-- Exact finite-truncation Fourier identity: for an irreducible automaton `A` on a nonempty state
set, the `m`-th torus Fourier coefficient of `(twoSidedParryMeasure A).map (torusMapTrunc A hβ n)`
equals `measureFourier (erdosMeasure A β) (pisotLinearComb β m * β ^ (n + 1))`. -/
theorem torusFourierCoeff_map_torusMapTrunc [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ}
    (hβ : TauCeti.IsPisot β) (n : ℕ) (m : Fin (pisotDegree β) → ℤ) :
    torusFourierCoeff ((twoSidedParryMeasure A).map (torusMapTrunc A hβ n)) m =
      measureFourier (erdosMeasure A β) (pisotLinearComb β m * β ^ (n + 1)) := by
  rw [torusFourierCoeff_def, integral_map (measurable_torusMapTrunc A hβ n).aemeasurable
    (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable]
  let g : twoSidedShift A → ℝ := fun x ↦
    phiPlus A β (projPlus A (((shiftTwoSided A).symm)^[n + 1] x))
  have hg_meas : Measurable g :=
    (measurable_phiPlus A hβ.one_lt).comp
      ((measurable_projPlus A).comp ((measurable_shiftTwoSided_symm A).iterate (n + 1)))
  have herdos_map : erdosMeasure A β = (twoSidedParryMeasure A).map g := by
    calc erdosMeasure A β
        = ((twoSidedParryMeasure A).map (projPlus A)).map (phiPlus A β) := by
            rw [erdosMeasure_def, ← map_projPlus_twoSidedParryMeasure A]
      _ = (((twoSidedParryMeasure A).map (((shiftTwoSided A).symm)^[n + 1])).map
            (projPlus A)).map (phiPlus A β) := by
            rw [map_shiftTwoSided_symm_iterate_twoSidedParryMeasure A hirr (n + 1)]
      _ = ((twoSidedParryMeasure A).map
            (projPlus A ∘ ((shiftTwoSided A).symm)^[n + 1])).map (phiPlus A β) := by
            rw [Measure.map_map (measurable_projPlus A)
              ((measurable_shiftTwoSided_symm A).iterate (n + 1))]
      _ = (twoSidedParryMeasure A).map g := by
            rw [Measure.map_map (measurable_phiPlus A hβ.one_lt)
              ((measurable_projPlus A).comp
                ((measurable_shiftTwoSided_symm A).iterate (n + 1)))]
            rfl
  rw [herdos_map, measureFourier_def, integral_map hg_meas.aemeasurable
    (continuous_exp_fourier_fst _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [torusMapTrunc_def, mFourier_torusQuot]
  congr 1
  simp_rw [torusMapTrunc_real_eq_shift_phiPlus A hβ n x, Pi.neg_apply, pisotLinearComb_def]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [g]
  ring

/-- For any irreducible automaton `A` on a nonempty state set, Pisot number `β`, and integer
coefficient tuple `m : Fin (pisotDegree β) → ℤ`, `measureFourier (erdosMeasure A β)
(pisotLinearComb β m * β ^ k)` converges as `k → ∞` to `torusFourierCoeff (torusMeasure A hβ) m`.
-/
theorem tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ}
    (hβ : TauCeti.IsPisot β) (m : Fin (pisotDegree β) → ℤ) :
    Tendsto (fun k : ℕ ↦ measureFourier (erdosMeasure A β) (pisotLinearComb β m * β ^ k))
      atTop (nhds (torusFourierCoeff (torusMeasure A hβ) m)) := by
  have hweak := tendsto_iff_forall_torusFourierCoeff_tendsto.mp
    (tendsto_probabilityMeasure_map_torusMapTrunc A hirr hβ) m
  have hweak' : Tendsto
      (fun n : ℕ ↦ measureFourier (erdosMeasure A β) (pisotLinearComb β m * β ^ (n + 1)))
      atTop (nhds (torusFourierCoeff (torusMeasure A hβ) m)) := by
    refine hweak.congr fun n ↦ ?_
    have hco : (ProbabilityMeasure.map
        (⟨twoSidedParryMeasure A, isProbabilityMeasure_twoSidedParryMeasure A hirr⟩ :
          ProbabilityMeasure (twoSidedShift A))
        (torusMapTrunc A hβ n) : Measure (UnitAddTorus (Fin (pisotDegree β)))) =
        (twoSidedParryMeasure A).map (torusMapTrunc A hβ n) := rfl
    rw [hco, torusFourierCoeff_map_torusMapTrunc A hirr hβ n m]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hweak'

/-- For every `z ∈ ℤ[β]` and Pisot number `β`, `measureFourier (erdosMeasure A β) (z * β ^ k)`
converges as `k → ∞` to the torus Fourier coefficient `torusFourierCoeff (torusMeasure A hβ) m`
for the power-basis coordinate tuple `m` of `z`. -/
theorem exists_tendsto_measureFourier_erdosMeasure_mul_pow [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ}
    (hβ : TauCeti.IsPisot β) {z : ℝ} (hz : z ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    ∃ m : Fin (pisotDegree β) → ℤ,
      z = pisotLinearComb β m ∧
        Tendsto (fun k : ℕ ↦ measureFourier (erdosMeasure A β) (z * β ^ k))
          atTop (nhds (torusFourierCoeff (torusMeasure A hβ) m)) := by
  obtain ⟨m, rfl⟩ := exists_pisotLinearComb_of_mem_adjoin hβ hz
  exact ⟨m, rfl, tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow A hirr hβ m⟩

end TorusFourierLimits

/-! ### 5. Companion hyperbolic toral endomorphism semiconjugacy and ergodicity -/

section ToralSemiconjugacy

variable {V : Type*}

private def pisotConstOne (β : ℝ) : pisotConjugateSubspace β :=
  ⟨fun _ ↦ 1, mem_pisotConjugateSubspace_iff.mpr fun _ ↦ by simp⟩

private theorem pisotRho_pisotConstOne {β : ℝ} (hβ : TauCeti.IsPisot β)
    (m : Fin (pisotDegree β)) :
    pisotRho β (pisotConstOne β) m = (pisotPowerTrace β (m : ℕ) : ℝ) := by
  classical
  rw [pisotRho_apply]
  have hsum : (∑ γ : ↥(pisotConjugates β), γ.1 ^ (m : ℕ) * (pisotConstOne β).1 γ) =
      ∑ γ ∈ pisotConjugates β, γ ^ (m : ℕ) := by
    simp only [pisotConstOne, mul_one]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (pisotConjugates β) fun γ ↦ γ ^ (m : ℕ)
  rw [hsum, ← pisotPowerTrace_cast_complex hβ (m : ℕ), Complex.intCast_re]

private theorem widetildePhi_shiftTwoSided (A : LabeledAutomaton V) {β : ℝ}
    (hβ : TauCeti.IsPisot β) (x : twoSidedShift A) :
    widetildePhi A hβ (shiftTwoSided A x) =
      pisotMulConj β (widetildePhi A hβ x) - (x.1 1 : ℝ) • pisotConstOne β := by
  apply Subtype.ext; ext γ
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply,
    pisotMulConj_apply, pisotConstOne, widetildePhi_apply, Complex.real_smul, mul_one,
    Complex.ofReal_intCast]
  by_cases hγ : γ.1 = (β : ℂ)
  · simp only [hγ, ↓reduceIte, projPlus_shiftTwoSided,
      phiPlus_shiftPlus A hβ.one_lt (projPlus A x), coe_projPlus_apply]
    push_cast; ring
  · simp only [hγ, ↓reduceIte, coe_shiftTwoSided_apply]
    have hsum_shift : Summable fun k : ℕ ↦ (x.1 (-(k : ℤ) + 1) : ℂ) * γ.1 ^ k := by
      have hmem := shift_mem_twoSidedShift A x.2
      exact summable_neg_conjugate_series A hβ ⟨fun k ↦ x.1 (k + 1), hmem⟩ γ.2 hγ
    rw [hsum_shift.tsum_eq_zero_add]
    have htail : (∑' k : ℕ, (x.1 (-(((k + 1 : ℕ) : ℤ)) + 1) : ℂ) * γ.1 ^ (k + 1)) =
        γ.1 * ∑' k : ℕ, (x.1 (-(k : ℤ)) : ℂ) * γ.1 ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [show -(((k + 1 : ℕ) : ℤ)) + 1 = -(k : ℤ) by omega, pow_succ]; ring
    rw [htail]
    simp only [Nat.cast_zero, neg_zero, zero_add, pow_zero, mul_one]
    ring

/-- The torus map `torusMap A hβ` intertwines the two-sided shift `shiftTwoSided A` with the
companion hyperbolic toral endomorphism `pisotToralMap β`. -/
theorem torusMap_shiftTwoSided (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (x : twoSidedShift A) :
    torusMap A hβ (shiftTwoSided A x) = pisotToralMap β (torusMap A hβ x) := by
  rw [torusMap_def, widetildePhi_shiftTwoSided A hβ x, map_sub (pisotRho β),
    LinearMap.map_smul (pisotRho β), map_sub (torusQuot (pisotDegree β))]
  have hint : torusQuot (pisotDegree β) ((x.1 1 : ℝ) • pisotRho β (pisotConstOne β)) = 0 := by
    have hvec : ((x.1 1 : ℝ) • pisotRho β (pisotConstOne β)) =
        fun m : Fin (pisotDegree β) ↦ ((x.1 1 * pisotPowerTrace β (m : ℕ) : ℤ) : ℝ) := by
      ext m
      rw [Pi.smul_apply, smul_eq_mul, pisotRho_pisotConstOne hβ m, Int.cast_mul]
    rw [hvec, torusQuot_intCast]
  rw [hint, sub_zero, torusQuot_pisotRho_pisotMulConj hβ, ← torusMap_def]

/-- For an irreducible automaton `A` on a nonempty state set, `pisotToralMap β` preserves the
torus measure `torusMeasure A hβ`. -/
theorem measurePreserving_pisotToralMap_torusMeasure [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ}
    (hβ : TauCeti.IsPisot β) :
    MeasurePreserving (pisotToralMap β) (torusMeasure A hβ) (torusMeasure A hβ) :=
  (⟨measurable_torusMap A hβ, rfl⟩ :
      MeasurePreserving (torusMap A hβ) (twoSidedParryMeasure A) (torusMeasure A hβ)).of_semiconj
    (measurePreserving_shiftTwoSided A hirr)
    (torusMap_shiftTwoSided A hβ)
    (measurable_pisotToralMap β)

/-- For a primitive automaton `A` on a nonempty state set, `pisotToralMap β` is ergodic with
respect to `torusMeasure A hβ`. -/
theorem ergodic_pisotToralMap_torusMeasure [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) {β : ℝ}
    (hβ : TauCeti.IsPisot β) :
    Ergodic (pisotToralMap β) (torusMeasure A hβ) :=
  (⟨measurable_torusMap A hβ, rfl⟩ :
      MeasurePreserving (torusMap A hβ) (twoSidedParryMeasure A)
        (torusMeasure A hβ)).ergodic_of_ergodic_semiconj
    (ergodic_shiftTwoSided A hprim)
    (measurable_pisotToralMap β)
    (torusMap_shiftTwoSided A hβ)

end ToralSemiconjugacy

/-! ### 6. Pisot–Rajchman criterion for Lebesgue absolute continuity of `erdosMeasure` -/

section RajchmanCriterion

variable {V : Type*}

private theorem tendsto_mul_pow_cocompact_of_ne_zero {β : ℝ} (hβ : 1 < β) {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun k : ℕ ↦ z * β ^ k) atTop (Filter.cocompact ℝ) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  have heq : (fun k : ℕ ↦ dist (z * β ^ k) 0) = fun k : ℕ ↦ |z| * β ^ k := by
    ext k; rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
  rw [heq]
  exact Tendsto.const_mul_atTop (abs_pos.mpr hz) (tendsto_pow_atTop_atTop_of_one_lt hβ)

private theorem forall_tendsto_zero_of_absolutelyContinuous_erdosMeasure
    [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (hac : erdosMeasure A β ≪ (volume : Measure ℝ)) :
    ∀ z ∈ Algebra.adjoin ℤ ({β} : Set ℝ), z ≠ 0 →
      Tendsto (fun k : ℕ ↦ measureFourier (erdosMeasure A β) (z * β ^ k)) atTop (nhds 0) := by
  have _ : IsProbabilityMeasure (erdosMeasure A β) :=
    isProbabilityMeasure_erdosMeasure A hirr hβ.one_lt
  intro z _ hz
  exact (tendsto_measureFourier_cocompact_of_absolutelyContinuous hac).comp
    (tendsto_mul_pow_cocompact_of_ne_zero hβ.one_lt hz)

private theorem torusMeasure_eq_volume_of_forall_tendsto_zero
    [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (hlim : ∀ z ∈ Algebra.adjoin ℤ ({β} : Set ℝ), z ≠ 0 →
      Tendsto (fun k : ℕ ↦ measureFourier (erdosMeasure A β) (z * β ^ k)) atTop (nhds 0)) :
    torusMeasure A hβ = (volume : Measure (UnitAddTorus (Fin (pisotDegree β)))) := by
  have _ : IsProbabilityMeasure (torusMeasure A hβ) :=
    isProbabilityMeasure_torusMeasure A hirr hβ
  rw [eq_volume_iff_forall_torusFourierCoeff_eq_zero]
  intro m hm
  exact tendsto_nhds_unique
    (tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow A hirr hβ m)
    (hlim (pisotLinearComb β m) (pisotLinearComb_mem_adjoin β m)
      (mt (pisotLinearComb_eq_zero_iff hβ m).mp hm))

private theorem absolutelyContinuous_erdosMeasure_of_torusMeasure_eq_volume
    [Fintype V] (A : LabeledAutomaton V) {β : ℝ} (hβ : TauCeti.IsPisot β)
    (hvol : torusMeasure A hβ = (volume : Measure (UnitAddTorus (Fin (pisotDegree β))))) :
    erdosMeasure A β ≪ (volume : Measure ℝ) := by
  let μ₀ : Measure (pisotConjugateSubspace β) :=
    (twoSidedParryMeasure A).map (widetildePhi A hβ)
  have htorus : (μ₀.map (pisotRhoEquiv hβ)).map (torusQuot (pisotDegree β)) = volume := by
    dsimp only [μ₀]
    rw [Measure.map_map (pisotRhoEquiv hβ).continuous.measurable (measurable_widetildePhi A hβ),
      Measure.map_map (measurable_torusQuot _)
        ((pisotRhoEquiv hβ).continuous.measurable.comp (measurable_widetildePhi A hβ)),
      ← hvol, torusMeasure_def]
    congr 1; ext x m; simp [torusMap_def]
  have hac_beta : μ₀.map (pisotBetaCoord hβ) ≪ (volume : Measure ℝ) :=
    absolutelyContinuous_map_pisotBetaCoord_of_map_torusQuot_pisotRho hβ htorus
  have hbeta_eq : μ₀.map (pisotBetaCoord hβ) = erdosMeasure A β := by
    dsimp only [μ₀]
    rw [Measure.map_map (pisotBetaCoord hβ).continuous.measurable (measurable_widetildePhi A hβ)]
    have hcomp : pisotBetaCoord hβ ∘ widetildePhi A hβ = phiPlus A β ∘ projPlus A := by
      ext x; exact pisotBetaCoord_widetildePhi A hβ x
    rw [hcomp, ← Measure.map_map (measurable_phiPlus A hβ.one_lt) (measurable_projPlus A),
      map_projPlus_twoSidedParryMeasure A, erdosMeasure_def]
  rwa [← hbeta_eq]

/-- For an irreducible automaton `A` on a nonempty state set and a Pisot number `β`, the torus
measure `torusMeasure A hβ` equals Haar probability measure `volume` on
`UnitAddTorus (Fin (pisotDegree β))` if and only if `erdosMeasure A β` is absolutely continuous
with respect to Lebesgue measure on `ℝ`. -/
theorem torusMeasure_eq_volume_iff_absolutelyContinuous_erdosMeasure
    [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    torusMeasure A hβ = (volume : Measure (UnitAddTorus (Fin (pisotDegree β)))) ↔
      erdosMeasure A β ≪ (volume : Measure ℝ) :=
  ⟨absolutelyContinuous_erdosMeasure_of_torusMeasure_eq_volume A hβ, fun hac ↦
    torusMeasure_eq_volume_of_forall_tendsto_zero A hirr hβ
      (forall_tendsto_zero_of_absolutelyContinuous_erdosMeasure A hirr hβ hac)⟩

/-- Pisot–Rajchman criterion for generalized Erdős measures: for an irreducible automaton `A` on a
nonempty state set and a Pisot number `β`, `erdosMeasure A β` is absolutely continuous with respect
to Lebesgue measure on `ℝ` if and only if `measureFourier (erdosMeasure A β) (z * β ^ k) → 0` as
`k → ∞` for every nonzero `z ∈ ℤ[β]`. -/
theorem absolutelyContinuous_erdosMeasure_iff_forall_tendsto_measureFourier_zero
    [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) {β : ℝ} (hβ : TauCeti.IsPisot β) :
    erdosMeasure A β ≪ (volume : Measure ℝ) ↔
      ∀ z ∈ Algebra.adjoin ℤ ({β} : Set ℝ), z ≠ 0 →
        Tendsto (fun k : ℕ ↦ measureFourier (erdosMeasure A β) (z * β ^ k)) atTop (nhds 0) :=
  ⟨forall_tendsto_zero_of_absolutelyContinuous_erdosMeasure A hirr hβ, fun hlim ↦
    absolutelyContinuous_erdosMeasure_of_torusMeasure_eq_volume A hβ
      (torusMeasure_eq_volume_of_forall_tendsto_zero A hirr hβ hlim)⟩

end RajchmanCriterion

end Papers.arxiv_1908_09023
