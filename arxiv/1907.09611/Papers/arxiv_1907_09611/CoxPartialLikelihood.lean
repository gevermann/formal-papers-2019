module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_1907_09611.AsymptoticNormality
public import Papers.arxiv_1907_09611.CoxHessian
public import Papers.arxiv_1907_09611.CoxPointwise

import PaperLib.Analysis.Convex.UniformConvergence
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cox proportional hazards partial likelihood Bernstein–von Mises regularity and asymptotics

This module proves that the normalized Cox proportional hazards partial likelihood loss
`coxNormalizedLoss` satisfies all deterministic convex Bernstein–von Mises hypotheses almost surely
(`theorem:cox`) from Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of
generalized posteriors* (`arXiv:1907.09611`, v2), derives the resulting posterior concentration,
Laplace approximation, and `L¹`/`tvDist` asymptotic normality corollary (both under existence of a
strictly positive regular conditional survival kernel and via `P.map (X 0)`-a.e. conditional
distribution positivity), and constructs two concrete joint non-vacuity witnesses under
standard Lean axioms: a discrete planar Rademacher–exponential witness (`D = 2`) and a continuous
atomless uniform–exponential witness (`D = 1`).

## Main declarations
* `cox_satisfies_altogether`: almost sure verification (`theorem:cox`) of measurability, `C³`
  regularity on any open ball around `θ₀`, global convexity, everywhere pointwise convergence to
  `coxPopulationLoss`, stationary positive-definite Hessian at `θ₀`, and uniform third-derivative
  bounds under a positive regular conditional survival kernel.
* `cox_bvm_laplace_and_concentration`: almost sure `AltogetherAsymptotics` (stationary point
  convergence, ball concentration, Laplace approximation, and `L¹`/`tvDist` asymptotic normality)
  for the Cox partial likelihood posterior under any Lebesgue prior density continuous and positive
  at `θ₀`.
* `cox_satisfies_altogether_of_ae`, `cox_bvm_laplace_and_concentration_of_ae`: helper variants
  assuming `P.map (X 0)`-a.e. conditional survival positivity
  `0 < ProbabilityTheory.condDistrib (Y 0) (X 0) P x (Set.Ici y)`.
* `cox_rademacherExponential_witness`: concrete two-dimensional non-degenerate witness on
  `EuclideanSpace ℝ (Fin 2)` with Rademacher covariates, unit-rate exponential survival times, fair
  Bernoulli censoring, and standard Gaussian prior.
* `cox_uniformExponential_witness`: concrete one-dimensional continuous-covariate witness on
  `EuclideanSpace ℝ (Fin 1)` with atomless `Uniform([0, 1])` covariates (`P.map (X 0) {x} = 0`),
  unit-rate exponential survival times, fair Bernoulli censoring, and standard Gaussian prior.

## Source correspondence
* `section:cox`, `theorem:cox` (`arXiv:1907.09611v2`) — `cox_satisfies_altogether`,
  `cox_bvm_laplace_and_concentration`, `cox_satisfies_altogether_of_ae`,
  `cox_bvm_laplace_and_concentration_of_ae`.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Almost sure regularity and asymptotic normality for Cox partial likelihood -/

section CoxTheorem

/-- **Cox proportional hazards partial likelihood regularity (`theorem:cox`)**: for i.i.d.
observations `(X_i, Y_i, Z_i)` with bounded covariates `X_i ∈ 𝒳`, nonnegative times `Y_i ≥ 0`
having a continuous c.d.f., binary event indicators `Z_i ∈ {0, 1}` with `P(Z_0 = 1) > 0`,
nondegenerate covariance `Var(⟪a, X_0⟫) > 0` for `a ≠ 0`, a regular conditional kernel `κ`
disintegrating `P.map (X_0, Y_0)` over `P.map X_0` with strictly positive survival
`κ x [y, ∞) > 0` on `𝒳 × [0, ∞)`, and a population critical point `θ₀`, the normalized Cox
partial likelihood loss `coxNormalizedLoss` satisfies all convex regularity, convergence,
curvature, and uniform third-derivative conditions on any subset `E` (in particular, any open ball
containing `θ₀`) with probability `1`. -/
theorem cox_satisfies_altogether {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y Z : ℕ → Ω → ℝ}
    {𝒳 E : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hZ_meas : ∀ i, Measurable (Z i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P)
    (h𝒳_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hY_nonneg : ∀ i ω, 0 ≤ Y i ω) (hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))))
    (hZ1 : 0 < P {ω | Z 0 ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X 0 ω⟫_ℝ; P])
    (hsurv : ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin D)) ℝ,
      ProbabilityTheory.IsMarkovKernel κ ∧
      P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = (P.map (X 0)) ⊗ₘ κ ∧
      ∀ y ≥ 0, ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y))
    (hgrad₀ : coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀ = 0) :
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ coxNormalizedLoss X Y Z n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ coxNormalizedLoss X Y Z n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ coxNormalizedLoss X Y Z n θ ω)) ∧
      (∀ θ : EuclideanSpace ℝ (Fin D),
        Tendsto (fun n ↦ coxNormalizedLoss X Y Z n θ ω) atTop
          (𝓝 (coxPopulationLoss P (X 0) (Y 0) (Z 0) θ))) ∧
      coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀ = 0 ∧
      (coordHessian (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E,
        frobeniusNormThree (fun η ↦ coxNormalizedLoss X Y Z n η ω) θ ≤ C) := by
  obtain ⟨C_𝒳, hC_𝒳⟩ := h𝒳_bdd.subset_closedBall 0
  let m : ℝ := max C_𝒳 0
  have hm : 0 ≤ m := le_max_right C_𝒳 0
  have hX_norm : ∀ i ω, ‖X i ω‖ ≤ m := fun i ω ↦
    (by simpa [dist_zero_right] using mem_closedBall.mp (hC_𝒳 (hX_mem i ω)) :
      ‖X i ω‖ ≤ C_𝒳).trans (le_max_left C_𝒳 0)
  have hZ_bdd : ∀ i ω, 0 ≤ Z i ω ∧ Z i ω ≤ 1 := fun i ω ↦ by
    rcases hZ_bin i ω with hZ | hZ <;> simp [hZ]
  have hZ_abs : ∀ i ω, |Z i ω| ≤ 1 := fun i ω ↦ by
    rcases hZ_bin i ω with hZ | hZ <;> simp [hZ]
  have hH₀_pos : (coordHessian (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀).PosDef :=
    posDef_coordHessian_coxPopulationLoss (hX_meas 0) (hY_meas 0) (hZ_meas 0) h𝒳_bdd
      (hX_mem 0) (hY_nonneg 0) (hZ_bin 0) hF hZ1 hX_var hsurv θ₀
  have hf_cont : Continuous (coxPopulationLoss P (X 0) (Y 0) (Z 0)) :=
    (contDiff_coxPopulationLoss (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
      (hZ_meas 0).aemeasurable hF hm (hX_norm 0) (hZ_abs 0)).continuous
  obtain ⟨D_dense, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin D))
  have h_emp_dense : ∀ᵐ ω ∂P, ∀ θ ∈ D_dense,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) atTop
          (𝓝 (∫ ω', coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω' ∂P)) :=
    (ae_ball_iff hD_count).mpr fun θ _ ↦
      (coxEmpiricalAvgRisk_ae_tendsto hX_meas hY_meas hZ_meas hindep hident h𝒳_bdd hX_mem
        hY_nonneg hZ_bin hF θ).2
  let u : EuclideanSpace ℝ (Fin D) × ℝ × ℝ → EuclideanSpace ℝ (Fin D) :=
    fun p ↦ p.2.2 • p.1
  have hu_meas : Measurable u :=
    ((continuous_snd.comp continuous_snd).smul continuous_fst).measurable
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin D) := fun i ω ↦ Z i ω • X i ω
  have hW_int : Integrable (W 0) P := by
    refine (integrable_const m).mono'
      (((hZ_meas 0).smul (hX_meas 0)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [W]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hZ_abs 0 ω) (hX_norm 0 ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hW_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) W) := fun i j hij ↦
    (hindep.indepFun hij).comp hu_meas hu_meas
  have hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i ↦ (hident i).comp hu_meas
  have hW_slln := ProbabilityTheory.strong_law_ae W hW_int hW_indep hW_ident
  filter_upwards [h_emp_dense, hW_slln] with ω h_emp hW
  have h_dense_lim : ∀ θ ∈ D_dense,
      Tendsto (fun n ↦ coxNormalizedLoss X Y Z n θ ω) atTop
        (𝓝 (coxPopulationLoss P (X 0) (Y 0) (Z 0) θ)) := fun θ hθ ↦ by
    simp only [coxNormalizedLoss_apply, coxPopulationLoss_apply]
    exact (h_emp θ hθ).sub ((tendsto_const_nhds (x := θ)).inner hW)
  have h_univ_lim : ∀ θ : EuclideanSpace ℝ (Fin D),
      Tendsto (fun n ↦ coxNormalizedLoss X Y Z n θ ω) atTop
        (𝓝 (coxPopulationLoss P (X 0) (Y 0) (Z 0) θ)) := by
    obtain ⟨g, _, _, hg_lim, _, hg_uniq⟩ := ConvexOn.tendsto_of_tendsto_dense isOpen_univ
      (Set.subset_univ D_dense) (by rw [hD_dense.closure_eq])
      (fun n ↦ convexOn_coxNormalizedLoss X Y Z n ω fun i _ ↦ (hZ_bdd i ω).1) h_dense_lim
    intro θ
    rw [hg_uniq _ hf_cont.continuousOn (fun _ _ ↦ rfl) θ (Set.mem_univ θ)]
    exact hg_lim θ (Set.mem_univ θ)
  refine ⟨fun n ↦ (contDiff_coxNormalizedLoss X Y Z n ω).continuous.measurable,
    fun n ↦ ((contDiff_coxNormalizedLoss X Y Z n ω).of_le le_top).contDiffOn,
    fun n ↦ convexOn_coxNormalizedLoss X Y Z n ω fun i _ ↦ (hZ_bdd i ω).1,
    h_univ_lim, hgrad₀, hH₀_pos, ⟨√((D : ℝ) ^ 3) * (8 * m ^ 3), fun n θ _ ↦ ?_⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have hfn0 : (fun η ↦ coxNormalizedLoss X Y Z 0 η ω) = 0 := by
      ext η; simp [coxNormalizedLoss_apply]
    have h0 : frobeniusNormThree (fun η ↦ coxNormalizedLoss X Y Z 0 η ω) θ = 0 := by
      rw [hfn0, frobeniusNormThree_apply]
      have hc : ∀ i j l : Fin D,
          TauCeti.coordinateDeriv [i, j, l] (0 : EuclideanSpace ℝ (Fin D) → ℝ) θ = 0 :=
        fun i j l ↦ by
          change TauCeti.coordinateDeriv [i, j, l] (fun _ ↦ (0 : ℝ)) θ = 0
          rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [i, j, l] contDiffAt_const]
          dsimp only [List.length_cons, List.length_nil]
          rw [iteratedFDeriv_const_of_ne (by norm_num : (3 : ℕ) ≠ 0)]
          simp
      simp [hc]
    rw [h0]
    positivity
  · rw [frobeniusNormThree_apply]
    have hsum_le : (∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
        (TauCeti.coordinateDeriv [i, j, k]
          (fun η ↦ coxNormalizedLoss X Y Z n η ω) θ) ^ 2) ≤
        (D : ℝ) ^ 3 * (8 * m ^ 3) ^ 2 := by
      have hterm : ∀ i j k : Fin D,
          (TauCeti.coordinateDeriv [i, j, k]
            (fun η ↦ coxNormalizedLoss X Y Z n η ω) θ) ^ 2 ≤ (8 * m ^ 3) ^ 2 :=
        fun i j k ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_coordinateDeriv_three_coxNormalizedLoss_le X Y Z (Nat.pos_of_ne_zero hn) ω hm
              (fun r _ ↦ hX_norm r ω) (fun r _ ↦ hZ_bdd r ω) i j k θ) 2
      calc ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
              (TauCeti.coordinateDeriv [i, j, k]
                (fun η ↦ coxNormalizedLoss X Y Z n η ω) θ) ^ 2
          ≤ ∑ _i : Fin D, ∑ _j : Fin D, ∑ _k : Fin D, (8 * m ^ 3) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun k _ ↦ hterm i j k
        _ = (D : ℝ) ^ 3 * (8 * m ^ 3) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc √(∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
            (TauCeti.coordinateDeriv [i, j, k]
              (fun η ↦ coxNormalizedLoss X Y Z n η ω) θ) ^ 2)
        ≤ √((D : ℝ) ^ 3 * (8 * m ^ 3) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = √((D : ℝ) ^ 3) * (8 * m ^ 3) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **Cox partial likelihood Bernstein–von Mises, Laplace approximation, and concentration**:
combining `cox_satisfies_altogether` with `altogether_of_convex` yields almost sure stationary
point convergence, posterior concentration on balls around `θ₀`, Laplace approximation of the
marginal likelihood, and `L¹`/`tvDist` asymptotic normality for any Lebesgue prior density `π`
continuous and positive at `θ₀`. -/
theorem cox_bvm_laplace_and_concentration {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y Z : ℕ → Ω → ℝ}
    {𝒳 E : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : EuclideanSpace ℝ (Fin D)}
    {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hZ_meas : ∀ i, Measurable (Z i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P)
    (h𝒳_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hY_nonneg : ∀ i ω, 0 ≤ Y i ω) (hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))))
    (hZ1 : 0 < P {ω | Z 0 ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X 0 ω⟫_ℝ; P])
    (hsurv : ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin D)) ℝ,
      ProbabilityTheory.IsMarkovKernel κ ∧
      P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = (P.map (X 0)) ⊗ₘ κ ∧
      ∀ y ≥ 0, ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y))
    (hgrad₀ : coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀ = 0)
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E)
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ coxNormalizedLoss X Y Z n θ ω) (coxPopulationLoss P (X 0) (Y 0) (Z 0)) := by
  obtain ⟨c_E, r_E, _, hE_eq⟩ := hE_ball
  have hE_open : IsOpen E := hE_eq ▸ Metric.isOpen_ball
  have hE_bdd : Bornology.IsBounded E := hE_eq ▸ Metric.isBounded_ball
  have hπ_int1' : ∫ θ in Set.univ, π θ = 1 := by simpa only [setIntegral_univ] using hπ_int1
  filter_upwards [cox_satisfies_altogether (E := E) hX_meas hY_meas hZ_meas hindep hident h𝒳_bdd
    hX_mem hY_nonneg hZ_bin hF hZ1 hX_var hsurv hgrad₀] with ω hω
  rcases hω with ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩
  exact altogether_of_convex MeasurableSet.univ (Set.subset_univ E) hE_open hE_bdd hθ₀_E hπ_meas
    (fun θ _ ↦ hπ_nn θ) hπ_int1' hπ_cont hπ_pos hmeas hcd (fun θ _ ↦ hlim θ) hpd hf3 hconv hgrad

/-- Helper variant of `cox_satisfies_altogether` assuming `P.map (X 0)`-a.e. conditional survival
positivity `0 < ProbabilityTheory.condDistrib (Y 0) (X 0) P x (Set.Ici y)`. -/
theorem cox_satisfies_altogether_of_ae {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y Z : ℕ → Ω → ℝ}
    {𝒳 E : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hZ_meas : ∀ i, Measurable (Z i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P)
    (h𝒳_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hY_nonneg : ∀ i ω, 0 ≤ Y i ω) (hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))))
    (hZ1 : 0 < P {ω | Z 0 ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X 0 ω⟫_ℝ; P])
    (hsurv : ∀ y ≥ 0, ∀ᵐ x ∂(P.map (X 0)),
      0 < ProbabilityTheory.condDistrib (Y 0) (X 0) P x (Set.Ici y))
    (hgrad₀ : coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀ = 0) :
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ coxNormalizedLoss X Y Z n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ coxNormalizedLoss X Y Z n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ coxNormalizedLoss X Y Z n θ ω)) ∧
      (∀ θ : EuclideanSpace ℝ (Fin D),
        Tendsto (fun n ↦ coxNormalizedLoss X Y Z n θ ω) atTop
          (𝓝 (coxPopulationLoss P (X 0) (Y 0) (Z 0) θ))) ∧
      coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀ = 0 ∧
      (coordHessian (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E,
        frobeniusNormThree (fun η ↦ coxNormalizedLoss X Y Z n η ω) θ ≤ C) := by
  obtain ⟨κ, hκ_markov, hκ_eq, hκ_pos⟩ :=
    exists_kernel_pos_of_ae_condDistrib_pos (hX_meas 0) (hY_meas 0) hsurv
  exact cox_satisfies_altogether hX_meas hY_meas hZ_meas hindep hident h𝒳_bdd hX_mem hY_nonneg
    hZ_bin hF hZ1 hX_var ⟨κ, hκ_markov, hκ_eq, fun y hy x _ ↦ hκ_pos y hy x⟩ hgrad₀

/-- Helper variant of `cox_bvm_laplace_and_concentration` assuming `P.map (X 0)`-a.e. conditional
survival positivity `0 < ProbabilityTheory.condDistrib (Y 0) (X 0) P x (Set.Ici y)`. -/
theorem cox_bvm_laplace_and_concentration_of_ae {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y Z : ℕ → Ω → ℝ}
    {𝒳 E : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : EuclideanSpace ℝ (Fin D)}
    {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hZ_meas : ∀ i, Measurable (Z i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P)
    (h𝒳_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hY_nonneg : ∀ i ω, 0 ≤ Y i ω) (hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))))
    (hZ1 : 0 < P {ω | Z 0 ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X 0 ω⟫_ℝ; P])
    (hsurv : ∀ y ≥ 0, ∀ᵐ x ∂(P.map (X 0)),
      0 < ProbabilityTheory.condDistrib (Y 0) (X 0) P x (Set.Ici y))
    (hgrad₀ : coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) θ₀ = 0)
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E)
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ coxNormalizedLoss X Y Z n θ ω) (coxPopulationLoss P (X 0) (Y 0) (Z 0)) := by
  obtain ⟨κ, hκ_markov, hκ_eq, hκ_pos⟩ :=
    exists_kernel_pos_of_ae_condDistrib_pos (hX_meas 0) (hY_meas 0) hsurv
  exact cox_bvm_laplace_and_concentration hX_meas hY_meas hZ_meas hindep hident h𝒳_bdd hX_mem
    hY_nonneg hZ_bin hF hZ1 hX_var ⟨κ, hκ_markov, hκ_eq, fun y hy x _ ↦ hκ_pos y hy x⟩
    hgrad₀ hE_ball hθ₀_E hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos

end CoxTheorem

/-! ### 2. Non-degenerate Rademacher–exponential joint witness (`D = 2`) -/

section CoxWitness

private lemma integral_rademacherSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂rademacherSquareMeasure =
      (1 / 4 : ℝ) • (f (WithLp.toLp 2 ![1, 1]) + f (WithLp.toLp 2 ![1, -1]) +
        f (WithLp.toLp 2 ![-1, 1]) + f (WithLp.toLp 2 ![-1, -1])) := by
  have hd (p : EuclideanSpace ℝ (Fin 2)) : Integrable f (Measure.dirac p) :=
    integrable_dirac (by simp)
  have h12 := (hd (WithLp.toLp 2 ![1, 1])).add_measure (hd (WithLp.toLp 2 ![1, -1]))
  have h123 := h12.add_measure (hd (WithLp.toLp 2 ![-1, 1]))
  rw [rademacherSquareMeasure_def, integral_smul_nnreal_measure,
    integral_add_measure h123 (hd (WithLp.toLp 2 ![-1, -1])),
    integral_add_measure h12 (hd (WithLp.toLp 2 ![-1, 1])),
    integral_add_measure (hd (WithLp.toLp 2 ![1, 1])) (hd (WithLp.toLp 2 ![1, -1])),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, one_div, NNReal.coe_inv, NNReal.coe_ofNat]

private lemma integral_id_rademacherSquare :
    ∫ x : EuclideanSpace ℝ (Fin 2), x ∂rademacherSquareMeasure = 0 := by
  rw [integral_rademacherSquare]
  ext i
  fin_cases i <;> simp

private lemma inner_rademacher_eval (a : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    ⟪a, WithLp.toLp 2 ![u, v]⟫_ℝ = a 0 * u + a 1 * v := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma cox_stdGaussian_bvm {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y Z : ℕ → Ω → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin D))} {r : ℝ} (hr : 0 < r)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hZ_meas : ∀ i, Measurable (Z i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P)
    (h𝒳_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hY_nonneg : ∀ i ω, 0 ≤ Y i ω) (hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))))
    (hZ1 : 0 < P {ω | Z 0 ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X 0 ω⟫_ℝ; P])
    (hsurv : ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin D)) ℝ,
      ProbabilityTheory.IsMarkovKernel κ ∧
      P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = (P.map (X 0)) ⊗ₘ κ ∧
      ∀ y ≥ 0, ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y))
    (hgrad₀ : coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) 0 = 0) :
    (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin D)))).withDensity
        (fun θ ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 θ)) =
      stdGaussian (EuclideanSpace ℝ (Fin D)) ∧
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ (Metric.ball 0 r) 0
      (TauCeti.Probability.multivariateGaussianPDFReal 0 1)
      (fun n θ ↦ coxNormalizedLoss X Y Z n θ ω) (coxPopulationLoss P (X 0) (Y 0) (Z 0)) := by
  set π : EuclideanSpace ℝ (Fin D) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
  have hπ_eq : ∀ x : EuclideanSpace ℝ (Fin D),
      π x = (2 * Real.pi) ^ (-(Fintype.card (Fin D) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
    fun x ↦ by
      dsimp only [π]; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
      have hlin : (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin (x - 0) = x := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [inv_one, hlin, Matrix.det_one, Real.one_rpow, mul_one, sub_zero,
        real_inner_self_eq_norm_sq]
  have hμ_std : (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin D)))).withDensity
      (fun θ ↦ ENNReal.ofReal (π θ)) = stdGaussian (EuclideanSpace ℝ (Fin D)) := by
    rw [Measure.restrict_univ, TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hπ_eq x])
  have hπ_meas : Measurable π := TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1
  have hπ_nn : ∀ θ : EuclideanSpace ℝ (Fin D), 0 ≤ π θ :=
    fun θ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 θ
  have hπ_cont : ContinuousAt π 0 :=
    (show Continuous π by rw [funext hπ_eq]; fun_prop).continuousAt
  have hπ_pos : 0 < π 0 :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos
      (by simp : (0 : ℝ) < (1 : Matrix (Fin D) (Fin D) ℝ).det) 0 0
  have hπ_int1 : ∫ θ, π θ = 1 := by
    have h1 : (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) Set.univ = 1 := by
      have hstd_eq := hμ_std; rw [Measure.restrict_univ] at hstd_eq
      rw [hstd_eq]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hπ_int : Integrable π volume := ⟨hπ_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hπ_nn), h1]
      exact ENNReal.one_lt_top⟩
    have h2 := ofReal_integral_eq_lintegral_ofReal hπ_int (Filter.Eventually.of_forall hπ_nn)
    rw [h1] at h2
    simpa [ENNReal.toReal_ofReal (integral_nonneg hπ_nn)] using congrArg ENNReal.toReal h2
  exact ⟨hμ_std, cox_bvm_laplace_and_concentration hX_meas hY_meas hZ_meas hindep hident h𝒳_bdd
    hX_mem hY_nonneg hZ_bin hF hZ1 hX_var hsurv hgrad₀ ⟨0, r, hr, rfl⟩
    (Metric.mem_ball_self hr) hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos⟩

/-- **Planar Rademacher–exponential Cox witness**: on `Ω₀ = ℝ² × ℝ × ℝ` with independent
Rademacher covariates `X ~ rademacherSquareMeasure`, unit-rate exponential survival times
`Y ~ expMeasure 1`, fair Bernoulli censoring `Z ~ (δ₀ + δ₁)/2`, and standard Gaussian prior
`stdGaussian (EuclideanSpace ℝ (Fin 2))`, every hypothesis of `cox_satisfies_altogether` holds
jointly at `θ₀ = 0` on `Metric.ball 0 r` (`r > 0`), yielding almost sure posterior concentration,
Laplace approximation, and `L¹`/`tvDist` asymptotic normality. -/
theorem cox_rademacherExponential_witness {r : ℝ} (hr : 0 < r) :
    let Ω₀ := EuclideanSpace ℝ (Fin 2) × ℝ × ℝ
    let ν_Z : Measure ℝ :=
      (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ)
    let ν₀ : Measure Ω₀ := rademacherSquareMeasure.prod ((expMeasure 1).prod ν_Z)
    let P : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ ν₀
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1],
        WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]}
    let X : ℕ → (ℕ → Ω₀) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ if (ω i).1 ∈ 𝒳 then (ω i).1 else WithLp.toLp 2 ![1, 1]
    let Y : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ max (ω i).2.1 0
    let Z : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ if (ω i).2.2 = 1 then 1 else 0
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 r
    let π : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let f_n : (ℕ → Ω₀) → ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ω n θ ↦ coxNormalizedLoss X Y Z n θ ω
    let f := coxPopulationLoss P (X 0) (Y 0) (Z 0)
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := coordHessian f 0
    IsProbabilityMeasure P ∧
      coordGradient f 0 = 0 ∧
      H₀.PosDef ∧
      ∀ᵐ ω ∂P, ∃ θ_n : ℕ → EuclideanSpace ℝ (Fin 2),
        Tendsto θ_n atTop (𝓝 0) ∧
          (∀ᶠ n in atTop, θ_n n ∈ E ∧ coordGradient (f_n ω n) (θ_n n) = 0) ∧
          Tendsto (fun n ↦ f_n ω n (θ_n n)) atTop (𝓝 (f 0)) ∧
          (∀ᶠ n : ℕ in atTop,
            0 < ∫ θ, Real.exp (-(n : ℝ) * f_n ω n θ) * π θ ∧
              Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n ω n θ) * π θ) volume ∧
              posteriorPartitionLIntegral μ (f_n ω) n < ∞) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            ∫ θ in Metric.ball 0 ε, posteriorDensity π (f_n ω) n θ) atTop (𝓝 1)) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            (generalizedPosteriorMeasure μ (f_n ω) n).real (Metric.ball 0 ε)) atTop (𝓝 1)) ∧
          Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp (-(n : ℝ) * f_n ω n θ) * π θ) /
            ((Real.exp (-(n : ℝ) * f_n ω n (θ_n n)) * π 0 / |H₀.det| ^ (1 / 2 : ℝ)) *
              (2 * Real.pi / (n : ℝ)) ^ ((2 : ℝ) / 2))) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π (f_n ω) θ_n n x -
            TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ tvDist
            ((generalizedPosteriorMeasure μ (f_n ω) n).map
              (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
            (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) := by
  dsimp only
  let Ω₀ := EuclideanSpace ℝ (Fin 2) × ℝ × ℝ
  let ν_Z : Measure ℝ :=
    (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ)
  have hνZ_prob : IsProbabilityMeasure ν_Z := by
    constructor
    simp only [ν_Z, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.coe_add, ENNReal.coe_eq_one]
    norm_num
  have hExp_prob : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let ν₀ : Measure Ω₀ := rademacherSquareMeasure.prod ((expMeasure 1).prod ν_Z)
  let P : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ ν₀
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1],
      WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]}
  have h𝒳_fin : 𝒳.Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  have h𝒳_bdd : Bornology.IsBounded 𝒳 := h𝒳_fin.isBounded
  let X : ℕ → (ℕ → Ω₀) → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ if (ω i).1 ∈ 𝒳 then (ω i).1 else WithLp.toLp 2 ![1, 1]
  let Y : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ max (ω i).2.1 0
  let Z : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ if (ω i).2.2 = 1 then 1 else 0
  let φ : Ω₀ → Ω₀ :=
    fun p ↦ (if p.1 ∈ 𝒳 then p.1 else WithLp.toLp 2 ![1, 1], max p.2.1 0,
      if p.2.2 = 1 then 1 else 0)
  have hφ_meas : Measurable φ := by
    refine Measurable.prodMk
      (Measurable.ite (h𝒳_fin.measurableSet.preimage measurable_fst)
        measurable_fst measurable_const)
      (Measurable.prodMk
        ((measurable_fst.comp measurable_snd).max measurable_const)
        (Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage
          (measurable_snd.comp measurable_snd)) measurable_const measurable_const))
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    measurable_fst.comp (hφ_meas.comp (measurable_pi_apply i))
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_fst.comp measurable_snd).comp (hφ_meas.comp (measurable_pi_apply i))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    (measurable_snd.comp measurable_snd).comp (hφ_meas.comp (measurable_pi_apply i))
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P := by
    simpa only [X, Y, Z, φ] using iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₀)
      (X := fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hrad_ae_mem : ∀ᵐ x ∂rademacherSquareMeasure, x ∈ 𝒳 := by
    rw [ae_iff]
    change rademacherSquareMeasure 𝒳ᶜ = 0
    rw [rademacherSquareMeasure_def, Measure.coe_nnreal_smul_apply, add_apply,
      add_apply, add_apply,
      Measure.dirac_apply' _ h𝒳_fin.measurableSet.compl,
      Measure.dirac_apply' _ h𝒳_fin.measurableSet.compl,
      Measure.dirac_apply' _ h𝒳_fin.measurableSet.compl,
      Measure.dirac_apply' _ h𝒳_fin.measurableSet.compl]
    have hm1 : WithLp.toLp 2 ![1, 1] ∈ 𝒳 := by simp [𝒳]
    have hm2 : WithLp.toLp 2 ![1, -1] ∈ 𝒳 := by simp [𝒳]
    have hm3 : WithLp.toLp 2 ![-1, 1] ∈ 𝒳 := by simp [𝒳]
    have hm4 : WithLp.toLp 2 ![-1, -1] ∈ 𝒳 := by simp [𝒳]
    simp [hm1, hm2, hm3, hm4]
  have hνZ_ae : ∀ᵐ z ∂ν_Z, z = 0 ∨ z = 1 := by
    have hms : MeasurableSet {z : ℝ | ¬ (z = 0 ∨ z = 1)} :=
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
    rw [ae_iff]
    simp only [ν_Z, add_apply, Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ hms]
    simp
  have hφ_ae : φ =ᵐ[ν₀] id := by
    have h1 : ∀ᵐ p : Ω₀ ∂ν₀, p.1 ∈ 𝒳 :=
      Measure.quasiMeasurePreserving_fst.ae hrad_ae_mem
    have h2 : ∀ᵐ p : Ω₀ ∂ν₀, 0 < p.2.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        (TauCeti.Probability.ae_pos_expMeasure 1)
    have h3 : ∀ᵐ p : Ω₀ ∂ν₀, p.2.2 = 0 ∨ p.2.2 = 1 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hνZ_ae
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    have h_fst : (if p.1 ∈ 𝒳 then p.1 else WithLp.toLp 2 ![1, 1]) = p.1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hp1 h
    have h_snd1 : max p.2.1 0 = p.2.1 := max_eq_left hp2.le
    have h_snd2 : (if p.2.2 = 1 then (1 : ℝ) else 0) = p.2.2 := by
      rcases hp3 with hp3 | hp3 <;> simp [hp3]
    dsimp only [φ, id]
    rw [h_fst, h_snd1, h_snd2]
  have hmap_all : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω, Z i ω)) = ν₀ := fun i ↦ by
    have hcomp : (fun ω : ℕ → Ω₀ ↦ (X i ω, Y i ω, Z i ω)) = φ ∘ (fun ω ↦ ω i) := rfl
    rw [hcomp, ← Measure.map_map hφ_meas (measurable_pi_apply i),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) i, Measure.map_congr hφ_ae, Measure.map_id]
  have hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P := fun i ↦
    { aemeasurable_fst := ((hX_meas i).prodMk ((hY_meas i).prodMk (hZ_meas i))).aemeasurable
      aemeasurable_snd := ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))).aemeasurable
      map_eq := by rw [hmap_all i, hmap_all 0] }
  have hmap_X0 : P.map (X 0) = rademacherSquareMeasure := by
    have hcomp : X 0 = Prod.fst ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmap_Y0 : P.map (Y 0) = expMeasure 1 := by
    have hcomp : Y 0 = (Prod.fst ∘ Prod.snd) ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_fst.comp measurable_snd)
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_Z0 : P.map (Z 0) = ν_Z := by
    have hcomp : Z 0 = (Prod.snd ∘ Prod.snd) ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_snd.comp measurable_snd)
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0,
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_XY0 : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) =
      rademacherSquareMeasure.prod (expMeasure 1) := by
    have hcomp : (fun ω ↦ (X 0 ω, Y 0 ω)) =
        Prod.map id Prod.fst ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap measurable_fst)
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0,
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hX_mem : ∀ i ω, X i ω ∈ 𝒳 := fun i ω ↦ by
    dsimp only [X]
    split_ifs with hx
    · exact hx
    · simp [𝒳]
  have hY_nonneg : ∀ i ω, 0 ≤ Y i ω := fun i ω ↦ le_max_right _ _
  have hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1 := fun i ω ↦ by
    dsimp only [Z]
    split_ifs <;> simp
  have hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))) := by
    rw [hmap_Y0]
    exact Measure.continuous_cdf_of_noAtoms (expMeasure 1)
  have hZ1 : 0 < P {ω | Z 0 ω = 1} := by
    have hpre : {ω | Z 0 ω = 1} = Z 0 ⁻¹' {1} := rfl
    rw [hpre, ← Measure.map_apply (hZ_meas 0) (measurableSet_singleton 1), hmap_Z0]
    simp only [ν_Z, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), Set.mem_singleton_iff,
      Set.indicator_apply]
    norm_num
  have hX_var : ∀ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X 0 ω⟫_ℝ; P] := by
    intro a ha
    have hLp : MemLp (fun ω ↦ ⟪a, X 0 ω⟫_ℝ) 2 P := by
      refine MemLp.of_bound ((continuous_const.inner continuous_id).measurable.comp
        (hX_meas 0)).aestronglyMeasurable (‖a‖ * Real.sqrt 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm a (X 0 ω)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a))
      rcases hX_mem 0 ω with h | h | h | h
      · simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      · simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      · simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      · rw [Set.mem_singleton_iff] at h
        simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    have hmean : ∫ ω, ⟪a, X 0 ω⟫_ℝ ∂P = 0 := by
      have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪a, x⟫_ℝ)
          (P.map (X 0)) :=
        (continuous_const.inner continuous_id).aestronglyMeasurable
      change ∫ ω, (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪a, x⟫_ℝ) (X 0 ω) ∂P = 0
      rw [← integral_map (hX_meas 0).aemeasurable hm, hmap_X0, integral_rademacherSquare]
      simp only [inner_rademacher_eval]
      ring
    have hsq : ∫ ω, (fun ω ↦ ⟪a, X 0 ω⟫_ℝ) ω ^ 2 ∂P = a 0 ^ 2 + a 1 ^ 2 := by
      have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪a, x⟫_ℝ ^ 2)
          (P.map (X 0)) :=
        ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable
      change ∫ ω, (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪a, x⟫_ℝ ^ 2) (X 0 ω) ∂P = a 0 ^ 2 + a 1 ^ 2
      rw [← integral_map (hX_meas 0).aemeasurable hm, hmap_X0, integral_rademacherSquare]
      simp only [inner_rademacher_eval]
      ring
    rw [variance_eq_sub hLp]
    change (∫ ω, (fun ω ↦ ⟪a, X 0 ω⟫_ℝ) ω ^ 2 ∂P) - (∫ ω, ⟪a, X 0 ω⟫_ℝ ∂P) ^ 2 > 0
    rw [hsq, hmean, zero_pow two_ne_zero, sub_zero]
    by_contra hle
    have hle' : a 0 ^ 2 + a 1 ^ 2 ≤ 0 := not_lt.mp hle
    have ha0 : a 0 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (a 1)]) (sq_nonneg _))
    have ha1 : a 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (a 0)]) (sq_nonneg _))
    apply ha
    ext i
    fin_cases i <;> simp [ha0, ha1]
  let κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2)) (expMeasure 1)
  have hκ_markov : ProbabilityTheory.IsMarkovKernel κ := inferInstance
  have hκ_eq : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = (P.map (X 0)) ⊗ₘ κ := by
    dsimp only [κ]
    rw [hmap_XY0, hmap_X0, Measure.compProd_const]
  have hκ_pos : ∀ y ≥ 0, ∀ _x ∈ 𝒳, 0 < κ _x (Set.Ici y) := by
    intro y hy _ _
    rw [ProbabilityTheory.Kernel.const_apply]
    have hIoi : (0 : ℝ≥0∞) < (expMeasure 1) (Set.Ioi y) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one y,
        ite_eq_left_iff.mpr fun h ↦ absurd hy h, ENNReal.ofReal_pos]
      exact Real.exp_pos _
    exact hIoi.trans_le (measure_mono Ioi_subset_Ici_self)
  have hsurv : ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ,
      ProbabilityTheory.IsMarkovKernel κ ∧
      P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = (P.map (X 0)) ⊗ₘ κ ∧
      ∀ y ≥ 0, ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y) :=
    ⟨κ, hκ_markov, hκ_eq, hκ_pos⟩
  have hgrad₀ : coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) 0 = 0 := by
    obtain ⟨C_𝒳, hC_𝒳⟩ := h𝒳_bdd.subset_closedBall 0
    let m : ℝ := max C_𝒳 0
    have hm : 0 ≤ m := le_max_right C_𝒳 0
    have hX_norm : ∀ ω, ‖X 0 ω‖ ≤ m := fun ω ↦
      (by simpa [dist_zero_right] using mem_closedBall.mp (hC_𝒳 (hX_mem 0 ω)) :
        ‖X 0 ω‖ ≤ C_𝒳).trans (le_max_left C_𝒳 0)
    have hZ_abs : ∀ ω, |Z 0 ω| ≤ 1 := fun ω ↦ by rcases hZ_bin 0 ω with h | h <;> simp [h]
    have hZX_int : ∫ ω, Z 0 ω • X 0 ω ∂P = 0 := by
      have hsm : AEStronglyMeasurable (fun p : Ω₀ ↦ p.2.2 • p.1) ν₀ :=
        ((continuous_snd.comp continuous_snd).smul continuous_fst).aestronglyMeasurable
      have h_eq := integral_map (f := fun p : Ω₀ ↦ p.2.2 • p.1)
        ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))).aemeasurable
        (by rw [hmap_all 0]; exact hsm)
      change ∫ ω, Z 0 ω • X 0 ω ∂P = 0
      rw [← h_eq, hmap_all 0]
      have hint_ν : Integrable (fun p : Ω₀ ↦ p.2.2 • p.1) ν₀ := by
        refine (integrable_const (Real.sqrt 2)).mono' hsm ?_
        have h1 : ∀ᵐ p : Ω₀ ∂ν₀, p.1 ∈ 𝒳 :=
          Measure.quasiMeasurePreserving_fst.ae hrad_ae_mem
        have h3 : ∀ᵐ p : Ω₀ ∂ν₀, p.2.2 = 0 ∨ p.2.2 = 1 :=
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hνZ_ae
        filter_upwards [h1, h3] with p hp1 hp3
        rw [norm_smul, Real.norm_eq_abs]
        have hn1 : ‖p.1‖ ≤ Real.sqrt 2 := by
          rcases hp1 with h | h | h | h
          · simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
          · simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
          · simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
          · rw [Set.mem_singleton_iff] at h
            simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
        have ha3 : |p.2.2| ≤ 1 := by rcases hp3 with h | h <;> simp [h]
        exact (mul_le_mul ha3 hn1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [integral_prod _ hint_ν]
      have h_inner : ∀ x : EuclideanSpace ℝ (Fin 2),
          (∫ q : ℝ × ℝ, q.2 • x ∂((expMeasure 1).prod ν_Z)) =
            (∫ q : ℝ × ℝ, q.2 ∂((expMeasure 1).prod ν_Z)) • x := fun x ↦
        integral_smul_const (fun q : ℝ × ℝ ↦ q.2) x
      simp_rw [h_inner]
      rw [integral_smul, integral_id_rademacherSquare, smul_zero]
    have hcr_eq : ∀ y : ℝ,
        coxRiskMeasure P (X 0) (Y 0) y = (expMeasure 1) (Set.Ici y) • rademacherSquareMeasure :=
      fun y ↦ by
        ext s hs
        rw [coxRiskMeasure_apply P (hX_meas 0) (Y 0) y hs, smul_apply, smul_eq_mul]
        have hpre : X 0 ⁻¹' s ∩ {ω | y ≤ Y 0 ω} = (fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹' (s ×ˢ Set.Ici y) :=
          rfl
        rw [hpre, ← Measure.map_apply ((hX_meas 0).prodMk (hY_meas 0)) (hs.prod measurableSet_Ici),
          hmap_XY0, Measure.prod_prod, mul_comm]
    have h_deriv_zero : ∀ y ≥ 0, ∀ j : Fin 2,
        TauCeti.coordinateDeriv [j] (coxPopulationLogRisk P (X 0) (Y 0) y) 0 = 0 := by
      intro y hy j
      have hac : P.map (X 0) ≪ coxRiskMeasure P (X 0) (Y 0) y :=
        map_absolutelyContinuous_coxRiskMeasure_of_kernel (hX_meas 0) (hY_meas 0).aemeasurable
          (hX_mem 0) κ hκ_eq (hκ_pos y hy)
      have hne : coxRiskMeasure P (X 0) (Y 0) y ≠ 0 :=
        coxRiskMeasure_ne_zero_of_map_ac (hX_meas 0).aemeasurable hac
      have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          interior (cumulantDomain (coxRiskMeasure P (X 0) (Y 0) y)) := by
        rw [cumulantDomain_coxRiskMeasure_eq_univ (hX_meas 0).aemeasurable hX_norm hne,
          interior_univ]
        trivial
      rw [← mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk
          (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable y,
        coordinateDeriv_one_mvCgf_eq_integral h0_int j,
        integral_mvTilt_eq_div, hcr_eq y]
      have hzero_exp : ∀ x : EuclideanSpace ℝ (Fin 2),
          x j * Real.exp ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ = x j := fun x ↦ by
        simp
      simp_rw [hzero_exp]
      rw [integral_smul_measure]
      have h_rad_j : ∫ x : EuclideanSpace ℝ (Fin 2), x j ∂rademacherSquareMeasure = 0 := by
        rw [integral_rademacherSquare]
        fin_cases j <;> simp
      rw [h_rad_j, smul_zero, zero_div]
    ext j
    rw [coordGradient_apply, coordGradient_coxPopulationLoss (hX_meas 0).aemeasurable
      (hY_meas 0).aemeasurable (hZ_meas 0).aemeasurable hF hm hX_norm hZ_abs 0 j, hZX_int]
    have h_ae0 : ∀ ω, TauCeti.coordinateDeriv [j]
        (coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω)) 0 * Z 0 ω = 0 := fun ω ↦ by
      rw [h_deriv_zero (Y 0 ω) (hY_nonneg 0 ω) j, zero_mul]
    simp [h_ae0]
  have hH₀_pos : (coordHessian (coxPopulationLoss P (X 0) (Y 0) (Z 0)) 0).PosDef :=
    posDef_coordHessian_coxPopulationLoss (hX_meas 0) (hY_meas 0) (hZ_meas 0) h𝒳_bdd
      (hX_mem 0) (hY_nonneg 0) (hZ_bin 0) hF hZ1 hX_var hsurv 0
  obtain ⟨hμ_std, hae_bvm⟩ := cox_stdGaussian_bvm hr hX_meas hY_meas hZ_meas hindep hident h𝒳_bdd
    hX_mem hY_nonneg hZ_bin hF hZ1 hX_var hsurv hgrad₀
  refine ⟨hP_prob, hgrad₀, hH₀_pos, hae_bvm.mono fun ω hω ↦ ?_⟩
  rw [altogetherAsymptotics_iff] at hω
  obtain ⟨θ_n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hω
  exact ⟨θ_n, h1, h2, h3,
    h4.mono fun n ⟨ha, hb, hc⟩ ↦
      ⟨by rwa [setIntegral_univ] at ha, integrableOn_univ.mp hb, hμ_std ▸ hc⟩,
    by simpa only [Set.indicator_univ] using h5, by simpa only [hμ_std] using h6,
    by simpa only [setIntegral_univ, Nat.cast_ofNat] using h7,
    by simpa only [Set.indicator_univ] using h8, by simpa only [hμ_std] using h9⟩

end CoxWitness

/-! ### 3. Continuous atomless uniform–exponential joint witness (`D = 1`) -/

section CoxContinuousWitness

private def uniformUnitEmbed : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ WithLp.toLp 2 ![t]

private lemma continuous_uniformUnitEmbed : Continuous uniformUnitEmbed :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)

private def uniformUnitMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map uniformUnitEmbed

private lemma isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  refine ⟨by
    rw [uniformUnitMeasure, Measure.map_apply continuous_uniformUnitEmbed.measurable
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, hvol]⟩

private lemma uniformUnitMeasure_singleton (x : EuclideanSpace ℝ (Fin 1)) :
    uniformUnitMeasure {x} = 0 := by
  rw [uniformUnitMeasure,
    Measure.map_apply continuous_uniformUnitEmbed.measurable (measurableSet_singleton x)]
  have hpre : uniformUnitEmbed ⁻¹' {x} = {x 0} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      simpa [uniformUnitEmbed] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    · intro h
      ext i
      fin_cases i
      simp [uniformUnitEmbed, h]
  rw [hpre, Measure.restrict_apply (measurableSet_singleton (x 0))]
  exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_singleton) bot_le

private lemma ae_mem_Icc_uniformUnitMeasure :
    ∀ᵐ x ∂uniformUnitMeasure, x ∈ ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1}) := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  rw [ae_iff]
  change uniformUnitMeasure ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1}ᶜ) = 0
  rw [uniformUnitMeasure, Measure.map_apply continuous_uniformUnitEmbed.measurable hm.compl,
    Measure.restrict_apply (hm.compl.preimage continuous_uniformUnitEmbed.measurable)]
  have hemp :
      (uniformUnitEmbed ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1}ᶜ) ∩
        Set.Icc (0 : ℝ) 1 = ∅ := by
    ext t
    simp [uniformUnitEmbed]
  rw [hemp, measure_empty]

private lemma integral_coord_uniformUnitMeasure :
    ∫ x : EuclideanSpace ℝ (Fin 1), x 0 ∂uniformUnitMeasure = 1 / 2 := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) uniformUnitMeasure :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).aestronglyMeasurable
  rw [uniformUnitMeasure, integral_map continuous_uniformUnitEmbed.measurable.aemeasurable hm]
  simp only [uniformUnitEmbed, Matrix.cons_val_zero]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

private lemma integral_coord_sq_uniformUnitMeasure :
    ∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ 2 ∂uniformUnitMeasure = 1 / 3 := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2)
      uniformUnitMeasure :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).pow 2).aestronglyMeasurable
  rw [uniformUnitMeasure, integral_map continuous_uniformUnitEmbed.measurable.aemeasurable hm]
  simp only [uniformUnitEmbed, Matrix.cons_val_zero]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

private lemma integral_fairBernoulli :
    ∫ z : ℝ, z ∂((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ)) = 1 / 2 := by
  have hs0 : Integrable (fun z : ℝ ↦ z) ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hs1 : Integrable (fun z : ℝ ↦ z) ((1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hs0 hs1, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

/-- **One-dimensional continuous uniform–exponential Cox witness**: on `Ω₀ = ℝ¹ × ℝ × ℝ` with
independent atomless uniform covariates `X ~ Uniform([0, 1])` (`P.map (X 0) {x} = 0` for all `x`),
unit-rate exponential survival times `Y ~ expMeasure 1`, fair Bernoulli censoring `Z ~ (δ₀ + δ₁)/2`,
and standard Gaussian prior `stdGaussian (EuclideanSpace ℝ (Fin 1))`, every hypothesis of
`cox_satisfies_altogether` holds jointly at `θ₀ = 0` on `Metric.ball 0 r` (`r > 0`), yielding
almost sure posterior concentration, Laplace approximation, and `L¹`/`tvDist` asymptotic
normality. -/
theorem cox_uniformExponential_witness {r : ℝ} (hr : 0 < r) :
    let Ω₀ := EuclideanSpace ℝ (Fin 1) × ℝ × ℝ
    let ν_X : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t ↦ WithLp.toLp 2 ![t])
    let ν_Z : Measure ℝ :=
      (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ)
    let ν₀ : Measure Ω₀ := ν_X.prod ((expMeasure 1).prod ν_Z)
    let P : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ ν₀
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let X : ℕ → (ℕ → Ω₀) → EuclideanSpace ℝ (Fin 1) :=
      fun i ω ↦ if (ω i).1 ∈ 𝒳 then (ω i).1 else 0
    let Y : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ max (ω i).2.1 0
    let Z : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ if (ω i).2.2 = 1 then 1 else 0
    let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 r
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let f_n : (ℕ → Ω₀) → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ω n θ ↦ coxNormalizedLoss X Y Z n θ ω
    let f := coxPopulationLoss P (X 0) (Y 0) (Z 0)
    let H₀ : Matrix (Fin 1) (Fin 1) ℝ := coordHessian f 0
    IsProbabilityMeasure P ∧
      (∀ x, P.map (X 0) {x} = 0) ∧
      coordGradient f 0 = 0 ∧
      H₀.PosDef ∧
      ∀ᵐ ω ∂P, ∃ θ_n : ℕ → EuclideanSpace ℝ (Fin 1),
        Tendsto θ_n atTop (𝓝 0) ∧
          (∀ᶠ n in atTop, θ_n n ∈ E ∧ coordGradient (f_n ω n) (θ_n n) = 0) ∧
          Tendsto (fun n ↦ f_n ω n (θ_n n)) atTop (𝓝 (f 0)) ∧
          (∀ᶠ n : ℕ in atTop,
            0 < ∫ θ, Real.exp (-(n : ℝ) * f_n ω n θ) * π θ ∧
              Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n ω n θ) * π θ) volume ∧
              posteriorPartitionLIntegral μ (f_n ω) n < ∞) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            ∫ θ in Metric.ball 0 ε, posteriorDensity π (f_n ω) n θ) atTop (𝓝 1)) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            (generalizedPosteriorMeasure μ (f_n ω) n).real (Metric.ball 0 ε)) atTop (𝓝 1)) ∧
          Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp (-(n : ℝ) * f_n ω n θ) * π θ) /
            ((Real.exp (-(n : ℝ) * f_n ω n (θ_n n)) * π 0 / |H₀.det| ^ (1 / 2 : ℝ)) *
              (2 * Real.pi / (n : ℝ)) ^ ((1 : ℝ) / 2))) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π (f_n ω) θ_n n x -
            TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ tvDist
            ((generalizedPosteriorMeasure μ (f_n ω) n).map
              (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
            (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) := by
  dsimp only
  let Ω₀ := EuclideanSpace ℝ (Fin 1) × ℝ × ℝ
  let ν_X : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t ↦ WithLp.toLp 2 ![t])
  have hνX_eq : ν_X = uniformUnitMeasure := rfl
  have hνX_prob : IsProbabilityMeasure ν_X := hνX_eq ▸ isProbabilityMeasure_uniformUnitMeasure
  let ν_Z : Measure ℝ :=
    (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ)
  have hνZ_prob : IsProbabilityMeasure ν_Z := by
    constructor
    simp only [ν_Z, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.coe_add, ENNReal.coe_eq_one]
    norm_num
  have hExp_prob : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let ν₀ : Measure Ω₀ := ν_X.prod ((expMeasure 1).prod ν_Z)
  let P : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ ν₀
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  have h𝒳_meas : MeasurableSet 𝒳 :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have h𝒳_norm_le : ∀ x ∈ 𝒳, ‖x‖ ≤ 1 := fun x hx ↦ by
    have h0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h0
  have h𝒳_bdd : Bornology.IsBounded 𝒳 := isBounded_iff_forall_norm_le.mpr ⟨1, h𝒳_norm_le⟩
  let X : ℕ → (ℕ → Ω₀) → EuclideanSpace ℝ (Fin 1) :=
    fun i ω ↦ if (ω i).1 ∈ 𝒳 then (ω i).1 else 0
  let Y : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ max (ω i).2.1 0
  let Z : ℕ → (ℕ → Ω₀) → ℝ := fun i ω ↦ if (ω i).2.2 = 1 then 1 else 0
  let φ : Ω₀ → Ω₀ :=
    fun p ↦ (if p.1 ∈ 𝒳 then p.1 else 0, max p.2.1 0, if p.2.2 = 1 then 1 else 0)
  have hφ_meas : Measurable φ := by
    refine Measurable.prodMk
      (Measurable.ite (h𝒳_meas.preimage measurable_fst) measurable_fst measurable_const)
      (Measurable.prodMk
        ((measurable_fst.comp measurable_snd).max measurable_const)
        (Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage
          (measurable_snd.comp measurable_snd)) measurable_const measurable_const))
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    measurable_fst.comp (hφ_meas.comp (measurable_pi_apply i))
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_fst.comp measurable_snd).comp (hφ_meas.comp (measurable_pi_apply i))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    (measurable_snd.comp measurable_snd).comp (hφ_meas.comp (measurable_pi_apply i))
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P := by
    simpa only [X, Y, Z, φ] using iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₀)
      (X := fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hνZ_ae : ∀ᵐ z ∂ν_Z, z = 0 ∨ z = 1 := by
    have hms : MeasurableSet {z : ℝ | ¬ (z = 0 ∨ z = 1)} :=
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
    rw [ae_iff]
    simp only [ν_Z, add_apply, Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ hms]
    simp
  have hφ_ae : φ =ᵐ[ν₀] id := by
    have h1 : ∀ᵐ p : Ω₀ ∂ν₀, p.1 ∈ 𝒳 :=
      Measure.quasiMeasurePreserving_fst.ae (hνX_eq ▸ ae_mem_Icc_uniformUnitMeasure)
    have h2 : ∀ᵐ p : Ω₀ ∂ν₀, 0 < p.2.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        (TauCeti.Probability.ae_pos_expMeasure 1)
    have h3 : ∀ᵐ p : Ω₀ ∂ν₀, p.2.2 = 0 ∨ p.2.2 = 1 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hνZ_ae
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    have h_fst : (if p.1 ∈ 𝒳 then p.1 else (0 : EuclideanSpace ℝ (Fin 1))) = p.1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hp1 h
    have h_snd1 : max p.2.1 0 = p.2.1 := max_eq_left hp2.le
    have h_snd2 : (if p.2.2 = 1 then (1 : ℝ) else 0) = p.2.2 := by
      rcases hp3 with hp3 | hp3 <;> simp [hp3]
    dsimp only [φ, id]
    rw [h_fst, h_snd1, h_snd2]
  have hmap_all : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω, Z i ω)) = ν₀ := fun i ↦ by
    have hcomp : (fun ω : ℕ → Ω₀ ↦ (X i ω, Y i ω, Z i ω)) = φ ∘ (fun ω ↦ ω i) := rfl
    rw [hcomp, ← Measure.map_map hφ_meas (measurable_pi_apply i),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) i, Measure.map_congr hφ_ae, Measure.map_id]
  have hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P := fun i ↦
    { aemeasurable_fst := ((hX_meas i).prodMk ((hY_meas i).prodMk (hZ_meas i))).aemeasurable
      aemeasurable_snd := ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))).aemeasurable
      map_eq := by rw [hmap_all i, hmap_all 0] }
  have hmap_X0 : P.map (X 0) = ν_X := by
    have hcomp : X 0 = Prod.fst ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmap_Y0 : P.map (Y 0) = expMeasure 1 := by
    have hcomp : Y 0 = (Prod.fst ∘ Prod.snd) ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_fst.comp measurable_snd)
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_Z0 : P.map (Z 0) = ν_Z := by
    have hcomp : Z 0 = (Prod.snd ∘ Prod.snd) ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_snd.comp measurable_snd)
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0,
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_XY0 : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = ν_X.prod (expMeasure 1) := by
    have hcomp : (fun ω ↦ (X 0 ω, Y 0 ω)) =
        Prod.map id Prod.fst ∘ (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap measurable_fst)
      ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))), hmap_all 0,
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hX0_noAtoms : ∀ x, P.map (X 0) {x} = 0 := fun x ↦ by
    rw [hmap_X0, hνX_eq]
    exact uniformUnitMeasure_singleton x
  have hX_mem : ∀ i ω, X i ω ∈ 𝒳 := fun i ω ↦ by
    dsimp only [X]
    split_ifs with hx
    · exact hx
    · simp [𝒳]
  have hY_nonneg : ∀ i ω, 0 ≤ Y i ω := fun i ω ↦ le_max_right _ _
  have hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1 := fun i ω ↦ by
    dsimp only [Z]
    split_ifs <;> simp
  have hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))) := by
    rw [hmap_Y0]
    exact Measure.continuous_cdf_of_noAtoms (expMeasure 1)
  have hZ1 : 0 < P {ω | Z 0 ω = 1} := by
    have hpre : {ω | Z 0 ω = 1} = Z 0 ⁻¹' {1} := rfl
    rw [hpre, ← Measure.map_apply (hZ_meas 0) (measurableSet_singleton 1), hmap_Z0]
    simp only [ν_Z, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), Set.mem_singleton_iff,
      Set.indicator_apply]
    norm_num
  have hX_var : ∀ a : EuclideanSpace ℝ (Fin 1), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X 0 ω⟫_ℝ; P] := by
    intro a ha
    have hLp : MemLp (fun ω ↦ ⟪a, X 0 ω⟫_ℝ) 2 P := by
      refine MemLp.of_bound ((continuous_const.inner continuous_id).measurable.comp
        (hX_meas 0)).aestronglyMeasurable ‖a‖ (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm a (X 0 ω)).trans
        ((mul_le_mul_of_nonneg_left (h𝒳_norm_le _ (hX_mem 0 ω)) (norm_nonneg a)).trans_eq
          (mul_one _))
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪a, x⟫_ℝ = a 0 * x 0 := fun x ↦ by
      simp [PiLp.inner_apply, mul_comm]
    have hmean : ∫ ω, ⟪a, X 0 ω⟫_ℝ ∂P = a 0 * (1 / 2) := by
      have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪a, x⟫_ℝ) (P.map (X 0)) :=
        (continuous_const.inner continuous_id).aestronglyMeasurable
      change ∫ ω, (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪a, x⟫_ℝ) (X 0 ω) ∂P = a 0 * (1 / 2)
      rw [← integral_map (hX_meas 0).aemeasurable hm, hmap_X0]
      simp_rw [hinner, integral_const_mul]
      rw [hνX_eq, integral_coord_uniformUnitMeasure]
    have hsq : ∫ ω, (fun ω ↦ ⟪a, X 0 ω⟫_ℝ) ω ^ 2 ∂P = a 0 ^ 2 * (1 / 3) := by
      have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪a, x⟫_ℝ ^ 2)
          (P.map (X 0)) :=
        ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable
      change ∫ ω, (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪a, x⟫_ℝ ^ 2) (X 0 ω) ∂P = a 0 ^ 2 * (1 / 3)
      rw [← integral_map (hX_meas 0).aemeasurable hm, hmap_X0]
      have hsq_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪a, x⟫_ℝ ^ 2 = a 0 ^ 2 * (x 0) ^ 2 :=
        fun x ↦ by rw [hinner, mul_pow]
      simp_rw [hsq_eq, integral_const_mul]
      rw [hνX_eq, integral_coord_sq_uniformUnitMeasure]
    rw [variance_eq_sub hLp]
    change (∫ ω, (fun ω ↦ ⟪a, X 0 ω⟫_ℝ) ω ^ 2 ∂P) - (∫ ω, ⟪a, X 0 ω⟫_ℝ ∂P) ^ 2 > 0
    rw [hsq, hmean]
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (by ext i; fin_cases i; exact h0)
    have hvar_eq : a 0 ^ 2 * (1 / 3) - (a 0 * (1 / 2)) ^ 2 = a 0 ^ 2 * (1 / 12) := by ring
    rw [hvar_eq]
    exact mul_pos (sq_pos_of_ne_zero ha0) (by norm_num)
  let κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 1)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 1)) (expMeasure 1)
  have hκ_markov : ProbabilityTheory.IsMarkovKernel κ := inferInstance
  have hκ_eq : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = (P.map (X 0)) ⊗ₘ κ := by
    dsimp only [κ]
    rw [hmap_XY0, hmap_X0, Measure.compProd_const]
  have hκ_pos : ∀ y ≥ 0, ∀ _x ∈ 𝒳, 0 < κ _x (Set.Ici y) := by
    intro y hy _ _
    rw [ProbabilityTheory.Kernel.const_apply]
    have hIoi : (0 : ℝ≥0∞) < (expMeasure 1) (Set.Ioi y) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one y,
        ite_eq_left_iff.mpr fun h ↦ absurd hy h, ENNReal.ofReal_pos]
      exact Real.exp_pos _
    exact hIoi.trans_le (measure_mono Ioi_subset_Ici_self)
  have hsurv : ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 1)) ℝ,
      ProbabilityTheory.IsMarkovKernel κ ∧
      P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = (P.map (X 0)) ⊗ₘ κ ∧
      ∀ y ≥ 0, ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y) :=
    ⟨κ, hκ_markov, hκ_eq, hκ_pos⟩
  have hgrad₀ : coordGradient (coxPopulationLoss P (X 0) (Y 0) (Z 0)) 0 = 0 := by
    have hX_norm : ∀ ω, ‖X 0 ω‖ ≤ (1 : ℝ) := fun ω ↦ h𝒳_norm_le _ (hX_mem 0 ω)
    have hZ_abs : ∀ ω, |Z 0 ω| ≤ 1 := fun ω ↦ by rcases hZ_bin 0 ω with h | h <;> simp [h]
    have hZ_int : ∫ ω, Z 0 ω ∂P = 1 / 2 := by
      have hm : AEStronglyMeasurable (fun z : ℝ ↦ z) (P.map (Z 0)) :=
        continuous_id.aestronglyMeasurable
      change ∫ ω, (fun z : ℝ ↦ z) (Z 0 ω) ∂P = 1 / 2
      rw [← integral_map (hZ_meas 0).aemeasurable hm, hmap_Z0]
      exact integral_fairBernoulli
    have hZX_int : (∫ ω, Z 0 ω • X 0 ω ∂P) 0 = 1 / 4 := by
      have hint_ZX : Integrable (fun ω ↦ Z 0 ω • X 0 ω) P := by
        refine (integrable_const (1 : ℝ)).mono'
          ((hZ_meas 0).smul (hX_meas 0)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hZ_abs ω) (hX_norm ω) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
      have hproj := ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hint_ZX
      change ∫ ω, (Z 0 ω • X 0 ω) 0 ∂P = (∫ ω, Z 0 ω • X 0 ω ∂P) 0 at hproj
      rw [← hproj]
      have hsm : AEStronglyMeasurable (fun p : Ω₀ ↦ p.2.2 * p.1 0) ν₀ :=
        ((continuous_snd.comp continuous_snd).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
            continuous_fst)).aestronglyMeasurable
      have h_eq := integral_map (f := fun p : Ω₀ ↦ p.2.2 * p.1 0)
        ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0))).aemeasurable
        (by rw [hmap_all 0]; exact hsm)
      have hcomp_eq : (fun ω ↦ (Z 0 ω • X 0 ω) 0) =
          fun ω ↦ (fun p : Ω₀ ↦ p.2.2 * p.1 0) (X 0 ω, Y 0 ω, Z 0 ω) := by
        ext ω; simp [PiLp.smul_apply, smul_eq_mul]
      rw [hcomp_eq, ← h_eq, hmap_all 0]
      have hint_ν : Integrable (fun p : Ω₀ ↦ p.2.2 * p.1 0) ν₀ := by
        refine (integrable_const (1 : ℝ)).mono' hsm ?_
        have h1 : ∀ᵐ p : Ω₀ ∂ν₀, p.1 ∈ 𝒳 :=
          Measure.quasiMeasurePreserving_fst.ae (hνX_eq ▸ ae_mem_Icc_uniformUnitMeasure)
        have h3 : ∀ᵐ p : Ω₀ ∂ν₀, p.2.2 = 0 ∨ p.2.2 = 1 :=
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hνZ_ae
        filter_upwards [h1, h3] with p hp1 hp3
        rw [Real.norm_eq_abs, abs_mul]
        have hn1 : |p.1 0| ≤ 1 := abs_le.mpr ⟨by linarith [hp1.1], hp1.2⟩
        have ha3 : |p.2.2| ≤ 1 := by rcases hp3 with h | h <;> simp [h]
        exact (mul_le_mul ha3 hn1 (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
      rw [integral_prod _ hint_ν]
      have h_inner : ∀ x : EuclideanSpace ℝ (Fin 1),
          (∫ q : ℝ × ℝ, q.2 * x 0 ∂((expMeasure 1).prod ν_Z)) =
            (∫ q : ℝ × ℝ, q.2 ∂((expMeasure 1).prod ν_Z)) * x 0 := fun x ↦
        integral_mul_const (x 0) (fun q : ℝ × ℝ ↦ q.2)
      simp_rw [h_inner]
      rw [integral_const_mul, hνX_eq, integral_coord_uniformUnitMeasure]
      have hZ_prod : ∫ q : ℝ × ℝ, q.2 ∂((expMeasure 1).prod ν_Z) = 1 / 2 := by
        have hm2 : AEStronglyMeasurable (fun z : ℝ ↦ z)
            (((expMeasure 1).prod ν_Z).map Prod.snd) :=
          continuous_id.aestronglyMeasurable
        change ∫ q : ℝ × ℝ, (fun z : ℝ ↦ z) q.2 ∂((expMeasure 1).prod ν_Z) = 1 / 2
        rw [← integral_map measurable_snd.aemeasurable hm2, Measure.map_snd_prod,
          measure_univ, one_smul]
        exact integral_fairBernoulli
      rw [hZ_prod]
      norm_num
    have hcr_eq : ∀ y : ℝ,
        coxRiskMeasure P (X 0) (Y 0) y = (expMeasure 1) (Set.Ici y) • ν_X := fun y ↦ by
      ext s hs
      rw [coxRiskMeasure_apply P (hX_meas 0) (Y 0) y hs, smul_apply, smul_eq_mul]
      have hpre : X 0 ⁻¹' s ∩ {ω | y ≤ Y 0 ω} = (fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹' (s ×ˢ Set.Ici y) :=
        rfl
      rw [hpre, ← Measure.map_apply ((hX_meas 0).prodMk (hY_meas 0)) (hs.prod measurableSet_Ici),
        hmap_XY0, Measure.prod_prod, mul_comm]
    have h_deriv_half : ∀ y ≥ 0,
        TauCeti.coordinateDeriv [0] (coxPopulationLogRisk P (X 0) (Y 0) y) 0 = 1 / 2 := by
      intro y hy
      have hac : P.map (X 0) ≪ coxRiskMeasure P (X 0) (Y 0) y :=
        map_absolutelyContinuous_coxRiskMeasure_of_kernel (hX_meas 0) (hY_meas 0).aemeasurable
          (hX_mem 0) κ hκ_eq (hκ_pos y hy)
      have hne : coxRiskMeasure P (X 0) (Y 0) y ≠ 0 :=
        coxRiskMeasure_ne_zero_of_map_ac (hX_meas 0).aemeasurable hac
      have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈
          interior (cumulantDomain (coxRiskMeasure P (X 0) (Y 0) y)) := by
        rw [cumulantDomain_coxRiskMeasure_eq_univ (hX_meas 0).aemeasurable hX_norm hne,
          interior_univ]
        trivial
      rw [← mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk
          (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable y,
        coordinateDeriv_one_mvCgf_eq_integral h0_int 0,
        integral_mvTilt_eq_div, expLaplace_eq_integral, hcr_eq y]
      have hzero_exp : ∀ x : EuclideanSpace ℝ (Fin 1),
          x 0 * Real.exp ⟪(0 : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ = x 0 := fun x ↦ by simp
      have hzero_one : ∀ x : EuclideanSpace ℝ (Fin 1),
          Real.exp ⟪(0 : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ = (1 : ℝ) := fun x ↦ by simp
      simp_rw [hzero_exp, hzero_one]
      rw [integral_smul_measure, integral_smul_measure, hνX_eq, integral_coord_uniformUnitMeasure]
      have h_one : ∫ _x : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ∂uniformUnitMeasure = 1 := by
        rw [integral_const, smul_eq_mul, mul_one, Measure.real,
          @measure_univ _ _ _ isProbabilityMeasure_uniformUnitMeasure, ENNReal.toReal_one]
      rw [h_one, smul_eq_mul, smul_eq_mul, mul_one]
      have hc_pos : 0 < ((expMeasure 1) (Set.Ici y)).toReal :=
        ENNReal.toReal_pos (hκ_pos y hy 0 (by simp [𝒳])).ne' (measure_ne_top _ _)
      exact mul_div_cancel_left₀ (1 / 2 : ℝ) hc_pos.ne'
    ext j
    rw [Fin.eq_zero j]
    rw [coordGradient_apply, coordGradient_coxPopulationLoss (hX_meas 0).aemeasurable
      (hY_meas 0).aemeasurable (hZ_meas 0).aemeasurable hF one_pos.le hX_norm hZ_abs 0 0, hZX_int]
    have h_ae_half : (fun ω ↦ TauCeti.coordinateDeriv [0]
        (coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω)) 0 * Z 0 ω) =
        fun ω ↦ (1 / 2 : ℝ) * Z 0 ω := by
      ext ω
      rw [h_deriv_half (Y 0 ω) (hY_nonneg 0 ω)]
    rw [h_ae_half, integral_const_mul, hZ_int]
    norm_num
  have hH₀_pos : (coordHessian (coxPopulationLoss P (X 0) (Y 0) (Z 0)) 0).PosDef :=
    posDef_coordHessian_coxPopulationLoss (hX_meas 0) (hY_meas 0) (hZ_meas 0) h𝒳_bdd
      (hX_mem 0) (hY_nonneg 0) (hZ_bin 0) hF hZ1 hX_var hsurv 0
  obtain ⟨hμ_std, hae_bvm⟩ := cox_stdGaussian_bvm hr hX_meas hY_meas hZ_meas hindep hident h𝒳_bdd
    hX_mem hY_nonneg hZ_bin hF hZ1 hX_var hsurv hgrad₀
  refine ⟨hP_prob, hX0_noAtoms, hgrad₀, hH₀_pos, hae_bvm.mono fun ω hω ↦ ?_⟩
  rw [altogetherAsymptotics_iff] at hω
  obtain ⟨θ_n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hω
  exact ⟨θ_n, h1, h2, h3,
    h4.mono fun n ⟨ha, hb, hc⟩ ↦
      ⟨by rwa [setIntegral_univ] at ha, integrableOn_univ.mp hb, hμ_std ▸ hc⟩,
    by simpa only [Set.indicator_univ] using h5, by simpa only [hμ_std] using h6,
    by simpa only [setIntegral_univ, Nat.cast_one] using h7,
    by simpa only [Set.indicator_univ] using h8, by simpa only [hμ_std] using h9⟩

end CoxContinuousWitness

end Papers.arxiv_1907_09611
