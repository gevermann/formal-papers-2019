module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1907_09611.SpinPseudolikelihood

import Mathlib.Probability.Moments.Variance

/-!
# Ising model pseudolikelihood and asymptotic normality

This module formalizes the lattice Ising model pseudolikelihood results from Section 7.4
(`section:ising`, `theorem:ising`, `theorem:ising-ergodic`) of Jeffrey W. Miller, *Asymptotic
normality, concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`, v2),
including Bernstein–von Mises, Laplace approximation, and posterior concentration corollaries and
an explicit stationary ergodic $\mathbb{Z}^1$ Rademacher witness, under standard Lean axioms.

## Main declarations
* `isingCovariates`, `isingCovariateMap`, `isingCovariates_eq_isingCovariateMap`,
  `measurable_isingCovariates`, `ising_condProb_loss_eq`, `norm_isingCovariates_le`,
  `contDiff_two_isingPopulationLoss`: covariates `(1, ∑_{j ∈ N_i} Y_j) ∈ ℝ²`, density identity,
  `2m` bounds, and $C^2$ regularity.
* `ising_nondegenerate_of_pos_variance`: non-degeneracy from `0 < Var(∑_{j ∈ N_0} Y_j)`.
* `ising_satisfies_altogether`, `ising_bvm_laplace_and_concentration`: `theorem:ising` + BvM.
* `ising_ergodic_convergence`, `ising_ergodic_satisfies_altogether`,
  `ising_ergodic_bvm_laplace_and_concentration`: ergodic Ising (`theorem:ising-ergodic`).
* `ising_rademacher_witness`: $\mathbb{Z}^1$ i.i.d. Rademacher witness with `Var(Y₁ + Y₂) = 2`.

## Source correspondence & errata
* `section:ising`, `theorem:ising`, `theorem:ising-ergodic` (`arXiv:1907.09611v2`). Errata: none.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Ising covariates, conditional density equivalence, and uniform bounds -/

/-- Two-dimensional Ising pseudolikelihood covariate vector `(1, ∑_{j ∈ N_i} Y_j) ∈ ℝ²`. -/
def isingCovariates {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ)) (Y : ℕ → Ω → ℝ) (i : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, latticeNeighborSum v Y i ω]

theorem isingCovariates_def {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ)) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) :
    isingCovariates v Y i ω = WithLp.toLp 2 ![1, latticeNeighborSum v Y i ω] := by rfl

@[simp, grind =] theorem isingCovariates_apply {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) (r : Fin 2) :
    isingCovariates v Y i ω r = ![1, latticeNeighborSum v Y i ω] r := by rfl

private lemma measurable_latticeNeighborSum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (v : ℕ ≃ (Fin m → ℤ)) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (i : ℕ) :
    Measurable (latticeNeighborSum v Y i) := by
  rw [funext (latticeNeighborSum_def v Y i)]
  exact Finset.measurable_sum Finset.univ fun r _ ↦ hY_meas _

/-- Measurability of `isingCovariates v Y i` when each site variable `Y k` is measurable. -/
theorem measurable_isingCovariates {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (v : ℕ ≃ (Fin m → ℤ)) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (i : ℕ) :
    Measurable (isingCovariates v Y i) := by
  have heq : isingCovariates v Y i = fun ω ↦
      EuclideanSpace.single (0 : Fin 2) 1 +
        latticeNeighborSum v Y i ω • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext ω k; fin_cases k <;> simp [isingCovariates_apply, EuclideanSpace.single]
  rw [heq]
  exact measurable_const.add ((measurable_latticeNeighborSum v hY_meas i).smul_const _)

/-- Sequence-functional covariate map `y ↦ (1, ∑_{r < 2m} y_{v⁻¹(v(i) + e_r)})` for the Ising
model. -/
def isingCovariateMap {m : ℕ} (v : ℕ ≃ (Fin m → ℤ)) (i : ℕ) (y : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, ∑ r : Fin (2 * m), y (v.symm (v i + latticeUnitSteps m r))]

theorem isingCovariateMap_def {m : ℕ} (v : ℕ ≃ (Fin m → ℤ)) (i : ℕ) (y : ℕ → ℝ) :
    isingCovariateMap v i y =
      WithLp.toLp 2 ![1, ∑ r : Fin (2 * m), y (v.symm (v i + latticeUnitSteps m r))] := by rfl

@[simp, grind =] theorem isingCovariateMap_apply {m : ℕ} (v : ℕ ≃ (Fin m → ℤ)) (i : ℕ)
    (y : ℕ → ℝ) (k : Fin 2) :
    isingCovariateMap v i y k =
      ![1, ∑ r : Fin (2 * m), y (v.symm (v i + latticeUnitSteps m r))] k := by rfl

/-- Pointwise agreement between `isingCovariates` and `isingCovariateMap`. -/
theorem isingCovariates_eq_isingCovariateMap {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    isingCovariates v Y i ω = isingCovariateMap v i (fun k ↦ Y k ω) := by
  rw [isingCovariates_def, isingCovariateMap_def, latticeNeighborSum_def]

private lemma inner_isingCovariates_eq {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    (Y : ℕ → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) (ω : Ω) :
    ⟪θ, isingCovariates v Y i ω⟫_ℝ = θ 0 + θ 1 * latticeNeighborSum v Y i ω := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, isingCovariates_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Equivalence between the 1D spin exponential-family density at `⟪θ, isingCovariates v Y i ω⟫`
and `isingCondProb (Y i ω) (θ 0 + θ 1 * latticeNeighborSum v Y i ω)`. -/
theorem ising_condProb_loss_eq {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    (Y : ℕ → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) (ω : Ω) :
    pseudolikDensity spinBaseMeasure id ⟪θ, isingCovariates v Y i ω⟫_ℝ (Y i ω) =
      isingCondProb (Y i ω) (θ 0 + θ 1 * latticeNeighborSum v Y i ω) := by
  rw [spin_pseudolikDensity_eq_isingCondProb, inner_isingCovariates_eq]

/-- Euclidean norm and entrywise `2m` bounds for `isingCovariates` of `{-1, 1}`-valued spins. -/
theorem norm_isingCovariates_le {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    {Y : ℕ → Ω → ℝ} (hspin : ∀ k ω, Y k ω = -1 ∨ Y k ω = 1) (i : ℕ) (ω : Ω) :
    ‖isingCovariates v Y i ω‖ ≤ Real.sqrt (1 + (2 * m : ℝ) ^ 2) ∧
      ∀ r : Fin 2, |isingCovariates v Y i ω r| ≤ (2 * m : ℝ) := by
  have hm : 1 ≤ m := one_le_of_equiv_int_pi v
  have habs_Y : ∀ k, |Y k ω| = 1 := fun k ↦ by rcases hspin k ω with h | h <;> simp [h]
  have hsum_le : |latticeNeighborSum v Y i ω| ≤ (2 * m : ℝ) := by
    rw [latticeNeighborSum_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [habs_Y])
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_; rw [Fin.sum_univ_two]
    simp only [isingCovariates_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      abs_one, one_pow, sq_abs]
    have hsq : latticeNeighborSum v Y i ω ^ 2 ≤ (2 * m : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
    linarith
  · fin_cases r
    · change |isingCovariates v Y i ω 0| ≤ (2 * m : ℝ)
      simp only [isingCovariates_apply, Matrix.cons_val_zero, abs_one]
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    · change |isingCovariates v Y i ω 1| ≤ (2 * m : ℝ)
      simpa [isingCovariates_apply] using hsum_le

/-- Global $C^2$ regularity of the Ising population pseudolikelihood loss for `{-1, 1}` spins. -/
theorem contDiff_two_isingPopulationLoss {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ)) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1) :
    ContDiff ℝ 2
      (pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0) (Y 0)) :=
  contDiff_two_spinPseudolikPopulationLoss P (Real.sqrt_nonneg _)
    (measurable_isingCovariates v hY_meas 0) (hY_meas 0)
    (fun ω ↦ (norm_isingCovariates_le v hspin 0 ω).1)
    (fun ω ↦ by rcases hspin 0 ω with h | h <;> simp [h])

/-! ### 2. Non-degeneracy from positive neighbor-sum variance -/

private def isingMatEntryFrob (r t : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A r t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

section L2MatrixHelper
open scoped Matrix.Norms.L2Operator

private lemma coordHessian_spin_entry_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin 2)} {S₀ : Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hX_meas : Measurable X₀) (hS_meas : Measurable S₀)
    (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B) (hS_bdd : ∀ ω, |S₀ ω| ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (r t : Fin 2) :
    coordHessian (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) θ₀ r t =
      ∫ ω, (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
        X₀ ω r * X₀ ω t) ∂P := by
  let entry : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A r t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  obtain ⟨hH_int, hH₀⟩ := coordHessian_spinPseudolikPopulationLoss_of_bounded P hB hX_meas
    hS_meas hX_bdd hS_bdd θ₀
  rw [hH₀]; exact (entry.integral_comp_comm hH_int).symm

end L2MatrixHelper

private lemma memLp_latticeNeighborSum_of_spins {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ)) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1) (i : ℕ) :
    MemLp (latticeNeighborSum v Y i) 2 P := by
  refine MemLp.of_bound (measurable_latticeNeighborSum v hY_meas i).aestronglyMeasurable
    (2 * m : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  have habs_Y : ∀ k, |Y k ω| = 1 := fun k ↦ by rcases hspin k ω with h | h <;> simp [h]
  rw [Real.norm_eq_abs, latticeNeighborSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [habs_Y])

private lemma frobeniusNormThree_zero_ising {D : ℕ} (θ : EuclideanSpace ℝ (Fin D)) :
    frobeniusNormThree (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : ℝ)) θ = 0 := by
  have hc : ∀ u t v : Fin D,
      TauCeti.coordinateDeriv [u, t, v] (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : ℝ)) θ = 0 :=
    fun u t v ↦ by
      rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [u, t, v] contDiffAt_const,
        iteratedFDeriv_const_of_ne (by simp : ([u, t, v] : List (Fin D)).length ≠ 0)]; simp
  rw [frobeniusNormThree_apply]; simp [hc]

/-- Positive neighbor-sum variance implies `isingCovariates v Y 0` is non-degenerate almost
surely: if `⟪a, isingCovariates v Y 0 ω⟫ = 0` almost surely then `a = 0`. -/
theorem ising_nondegenerate_of_pos_variance {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ)) {Y : ℕ → Ω → ℝ}
    (hmem : MemLp (latticeNeighborSum v Y 0) 2 P)
    (hvar : 0 < ProbabilityTheory.variance (latticeNeighborSum v Y 0) P) :
    ∀ a : EuclideanSpace ℝ (Fin 2),
      (∀ᵐ ω ∂P, ⟪a, isingCovariates v Y 0 ω⟫_ℝ = 0) → a = 0 := by
  intro a ha
  have ha_eq : ∀ᵐ ω ∂P, a 0 + a 1 * latticeNeighborSum v Y 0 ω = 0 := by
    filter_upwards [ha] with ω hω; simpa only [inner_isingCovariates_eq] using hω
  by_cases ha1 : a 1 = 0
  · obtain ⟨_, ha0⟩ := (ha_eq.mono fun ω hω ↦ by simpa [ha1] using hω).exists
    ext r; fin_cases r <;> simp [ha0, ha1]
  · have hae_shift : (fun ω ↦ latticeNeighborSum v Y 0 ω + a 0 / a 1) =ᵐ[P] 0 := by
      filter_upwards [ha_eq] with ω hω
      have hmul : a 1 * (latticeNeighborSum v Y 0 ω + a 0 / a 1) = 0 := by
        rw [mul_add, mul_div_cancel₀ _ ha1, add_comm]; exact hω
      exact (mul_eq_zero.mp hmul).resolve_left ha1
    have hv : ProbabilityTheory.variance (fun ω ↦ latticeNeighborSum v Y 0 ω + a 0 / a 1) P =
        0 := by rw [variance_congr hae_shift, variance_zero]
    rw [variance_add_const hmem.aestronglyMeasurable] at hv; linarith

/-! ### 3. Main Ising pseudolikelihood theorems (`theorem:ising`, `theorem:ising-ergodic`) -/

/-- **Ising model pseudolikelihood theorem (`theorem:ising`)**: under `{-1, 1}` spin values,
identically distributed covariate-response pairs `(X_i, Y_i)`, pointwise almost sure convergence
`f_n(θ) → f(θ)`, stationary population parameter `coordGradient f θ₀ = 0`, and strictly positive
neighbor-sum variance `0 < Var(∑_{j ∈ N_0} Y_j)`, almost surely `f_n` satisfies all hypotheses of
`altogether_of_convex` on any open ball `E` containing `θ₀`. -/
theorem ising_satisfies_altogether {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ)) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (isingCovariates v Y i ω, Y i ω))
      (fun ω ↦ (isingCovariates v Y 0 ω, Y 0 ω)) P P)
    (hf_conv : ∀ θ : EuclideanSpace ℝ (Fin 2), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y n θ ω)
        atTop (𝓝 (pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0)
          (Y 0) θ)))
    {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hgrad₀ : coordGradient (pseudolikSeqPopulationLoss spinBaseMeasure id P
      (isingCovariates v Y 0) (Y 0)) θ₀ = 0)
    (hvar : 0 < ProbabilityTheory.variance (latticeNeighborSum v Y 0) P)
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E) :
    let f_n := pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y
    let f := pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0) (Y 0)
    IsOpen E ∧ Bornology.IsBounded E ∧
      ∀ᵐ ω ∂P,
        (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧
        (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
        (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ f_n n θ ω)) ∧
        (∀ θ : EuclideanSpace ℝ (Fin 2), Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
        coordGradient f θ₀ = 0 ∧
        (coordHessian f θ₀).PosDef ∧
        (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
  rcases hE_ball with ⟨c_E, r_E, _, rfl⟩
  have hℰ_open : IsOpen (pseudolikDomain spinBaseMeasure id) :=
    spin_pseudolikDomain ▸ isOpen_univ
  have hdom : ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪θ, x⟫_ℝ ∈ pseudolikDomain spinBaseMeasure id :=
    fun _ _ _ _ ↦ spin_pseudolikDomain ▸ Set.mem_univ _
  have hX_meas0 : Measurable (isingCovariates v Y 0) := measurable_isingCovariates v hY_meas 0
  have hX_bdd0 : ∀ ω, ‖isingCovariates v Y 0 ω‖ ≤ Real.sqrt (1 + (2 * m : ℝ) ^ 2) := fun ω ↦
    (norm_isingCovariates_le v hspin 0 ω).1
  have hS_bdd0 : ∀ ω, |Y 0 ω| ≤ 1 := fun ω ↦ by rcases hspin 0 ω with h | h <;> simp [h]
  let M : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun r t ↦
    deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, isingCovariates v Y 0 ω⟫_ℝ *
      isingCovariates v Y 0 ω r * isingCovariates v Y 0 ω t
  have hM_rt : ∀ r t : Fin 2, Integrable (fun ω ↦ M ω r t) P := fun r t ↦ by
    have hc (k : Fin 2) : Measurable fun ω ↦ isingCovariates v Y 0 ω k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hX_meas0
    have hmeas : Measurable fun ω ↦ M ω r t :=
      (((measurable_deriv _).comp ((innerSL ℝ θ₀).continuous.measurable.comp hX_meas0)).mul
        (hc r)).mul (hc t)
    refine (integrable_const ((2 * m : ℝ) ^ 2)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hb2 := deriv_two_spin_cumulant_bounds ⟪θ₀, isingCovariates v Y 0 ω⟫_ℝ
    have hbX := (norm_isingCovariates_le v hspin 0 ω).2
    rw [Real.norm_eq_abs]; dsimp only [M]
    rw [Matrix.of_apply, abs_mul, abs_mul, abs_of_pos hb2.1]
    exact (mul_le_mul (mul_le_mul hb2.2 (hbX r) (abs_nonneg _) zero_le_one) (hbX t)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hH_int : Integrable M P := by
    rw [show M = fun ω ↦ ∑ r : Fin 2, ∑ t : Fin 2, M ω r t • Matrix.single r t (1 : ℝ) from by
      ext ω p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single]]
    exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun t _ ↦
      (hM_rt r t).smul_const _
  have hH₀ : coordHessian (pseudolikSeqPopulationLoss spinBaseMeasure id P
      (isingCovariates v Y 0) (Y 0)) θ₀ = ∫ ω, M ω ∂P := by
    ext r t
    rw [coordHessian_spin_entry_eq P (Real.sqrt_nonneg _) hX_meas0 (hY_meas 0) hX_bdd0 hS_bdd0
      θ₀ r t]
    exact (isingMatEntryFrob r t).integral_comp_comm hH_int
  have hnondeg := ising_nondegenerate_of_pos_variance v
    (memLp_latticeNeighborSum_of_spins v hY_meas hspin 0) hvar
  have hf3 : ∀ᵐ ω ∂P, ∃ C' : ℝ, ∀ n, ∀ θ ∈ Metric.ball c_E r_E,
      frobeniusNormThree (fun η ↦
        pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y n η ω) θ ≤ C' := by
    refine Eventually.of_forall fun ω ↦
      ⟨Real.sqrt (8 * (2 * (2 * m : ℝ) ^ 3) ^ 2), fun n θ _ ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · rw [show (fun η ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y
          0 η ω) = fun _ ↦ (0 : ℝ) from funext fun η ↦ pseudolikSeqEmpiricalLoss_zero _ _ _ _ _ _,
        frobeniusNormThree_zero_ising]; exact Real.sqrt_nonneg _
    · have hterm_le : ∀ r t u : Fin 2, |TauCeti.coordinateDeriv [r, t, u] (fun η ↦
            pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y n η ω) θ| ≤
          2 * (2 * m : ℝ) ^ 3 := fun r t u ↦ by
        rw [coordinateDeriv_three_pseudolikSeqEmpiricalLoss measurable_id hℰ_open
          spin_pseudolikMeasure_injOn (fun _ _ ↦ Set.mem_univ _) isOpen_univ hdom n ω
          (Set.mem_univ θ) r t u, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n)]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hcard : (Finset.range n).card • (2 * (2 * m : ℝ) ^ 3) =
            n * (2 * (2 * m : ℝ) ^ 3) := by simp [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul _ _ (2 * (2 * m : ℝ) ^ 3) fun i _ ↦ ?_).trans_eq hcard))
          (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])
        have hb := (norm_isingCovariates_le v hspin i ω).2
        have hk3 := abs_deriv_three_spin_cumulant_le ⟪θ, isingCovariates v Y i ω⟫_ℝ
        simp only [abs_mul]
        exact (mul_le_mul (mul_le_mul (mul_le_mul hk3 (hb r) (abs_nonneg _) zero_le_two)
          (hb t) (abs_nonneg _) (by positivity)) (hb u) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      rw [frobeniusNormThree_apply]; refine Real.sqrt_le_sqrt ?_
      refine (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun t _ ↦
        Finset.sum_le_sum fun u _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hterm_le r t u) 2).trans_eq
        (by simp; ring)
  have hmain := pseudolikSeq_satisfies_altogether measurable_id hℰ_open
    spin_pseudolikMeasure_injOn (fun _ _ ↦ Set.mem_univ _) hident isOpen_univ convex_univ hdom
    (fun θ _ ↦ hf_conv θ) hθ₀_E hgrad₀ hH_int hH₀ hnondeg (Set.subset_univ _) hf3
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, hmain.mono fun ω ⟨_, h1, h2, h3, h4, h5,
    h6, h7⟩ ↦ ⟨h1, h2, h3, fun θ ↦ h4 θ (Set.mem_univ θ), h5, h6, h7⟩⟩

/-- Full Bernstein–von Mises, Laplace approximation, and posterior concentration corollary for the
Ising model pseudolikelihood posterior (`theorem:ising` + `theorem:altogether`). -/
theorem ising_bvm_laplace_and_concentration {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ)) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (isingCovariates v Y i ω, Y i ω))
      (fun ω ↦ (isingCovariates v Y 0 ω, Y 0 ω)) P P)
    (hf_conv : ∀ θ : EuclideanSpace ℝ (Fin 2), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y n θ ω)
        atTop (𝓝 (pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0)
          (Y 0) θ)))
    {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hgrad₀ : coordGradient (pseudolikSeqPopulationLoss spinBaseMeasure id P
      (isingCovariates v Y 0) (Y 0)) θ₀ = 0)
    (hvar : 0 < ProbabilityTheory.variance (latticeNeighborSum v Y 0) P)
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E) {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1) (hπ_cont : ContinuousAt π θ₀)
    (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y n θ ω)
      (pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0) (Y 0)) := by
  obtain ⟨hE_open, hE_bdd, hsat⟩ :=
    ising_satisfies_altogether v hY_meas hspin hident hf_conv hgrad₀ hvar hE_ball hθ₀_E
  filter_upwards [hsat] with ω ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩
  exact altogether_of_convex MeasurableSet.univ (Set.subset_univ _) hE_open hE_bdd hθ₀_E hπ_meas
    (fun θ _ ↦ hπ_nn θ) (by simpa using hπ_int1) hπ_cont hπ_pos hmeas hcd (fun θ _ ↦ hlim θ) hpd
    hf3 hconv hgrad

/-- **Stationary ergodic Ising lattice convergence (`theorem:ising-ergodic`)**: an
$R$-monotone ordering of a coordinate-shift stationary, singly-ergodic `{-1, 1}` spin field has
identically distributed covariate-response pairs `(isingCovariates v Y i, Y i)` and satisfies the
almost sure pointwise log-pseudolikelihood convergence of `ising_satisfies_altogether`. -/
theorem ising_ergodic_convergence {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1)
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω))) :
    (∀ i, IdentDistrib (fun ω ↦ (isingCovariates v Y i ω, Y i ω))
      (fun ω ↦ (isingCovariates v Y 0 ω, Y 0 ω)) P P) ∧
      (∀ θ : EuclideanSpace ℝ (Fin 2), ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id
            (isingCovariates v Y) Y n θ ω)
          atTop (𝓝 (pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0)
            (Y 0) θ))) := by
  have hmemLp : ∀ θ : EuclideanSpace ℝ (Fin 2),
      MemLp (fun ω ↦ Real.log (isingCondProb (Y 0 ω)
        (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω))) 2 P := fun θ ↦ by
    have heq (ω) : Real.log (isingCondProb (Y 0 ω) (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω)) =
        ⟪θ, isingCovariates v Y 0 ω⟫_ℝ * Y 0 ω -
          pseudolikCumulant spinBaseMeasure id ⟪θ, isingCovariates v Y 0 ω⟫_ℝ := by
      rw [← ising_condProb_loss_eq v Y θ 0 ω, log_pseudolikDensity, id_eq]
    have hin_meas : Measurable fun ω ↦ ⟪θ, isingCovariates v Y 0 ω⟫_ℝ :=
      (innerSL ℝ θ).continuous.measurable.comp (measurable_isingCovariates v hY_meas 0)
    have hmeas : Measurable fun ω ↦ Real.log (isingCondProb (Y 0 ω)
        (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω)) := by
      simp_rw [heq]; exact (hin_meas.mul (hY_meas 0)).sub
        (contDiff_spin_cumulant.continuous.measurable.comp hin_meas)
    refine MemLp.of_bound hmeas.aestronglyMeasurable
      (2 * (‖θ‖ * Real.sqrt (1 + (2 * m : ℝ) ^ 2)) + Real.log 2) (Eventually.of_forall fun ω ↦ ?_)
    have hs : |Y 0 ω| = 1 := by rcases hspin 0 ω with h | h <;> simp [h]
    have hb := spin_cumulant_bounds ⟪θ, isingCovariates v Y 0 ω⟫_ℝ
    have hinn : |⟪θ, isingCovariates v Y 0 ω⟫_ℝ| ≤ ‖θ‖ * Real.sqrt (1 + (2 * m : ℝ) ^ 2) :=
      (abs_real_inner_le_norm θ _).trans
        (mul_le_mul_of_nonneg_left (norm_isingCovariates_le v hspin 0 ω).1 (norm_nonneg θ))
    rw [heq ω, Real.norm_eq_abs]
    have htri := abs_sub (⟪θ, isingCovariates v Y 0 ω⟫_ℝ * Y 0 ω)
      (pseudolikCumulant spinBaseMeasure id ⟪θ, isingCovariates v Y 0 ω⟫_ℝ)
    rw [abs_mul, hs, mul_one, abs_of_nonneg hb.1] at htri; linarith
  have hpair_id := (ising_ergodic_slln v hmono hY_meas hstat herg hmemLp 0).1
  let lift : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun p ↦ (WithLp.toLp 2 ![1, p.1], p.2)
  have hlift_meas : Measurable lift := by
    rw [show lift = fun p : ℝ × ℝ ↦ (EuclideanSpace.single (0 : Fin 2) 1 +
        p.1 • EuclideanSpace.single (1 : Fin 2) 1, p.2) from funext fun p ↦ Prod.ext
      (by ext k; fin_cases k <;> simp [lift, EuclideanSpace.single]) rfl]
    exact (measurable_const.add (measurable_fst.smul_const _)).prodMk measurable_snd
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · simpa only [Function.comp_def, lift, isingCovariates_def] using (hpair_id i).comp hlift_meas
  · filter_upwards [(ising_ergodic_slln_of_spins v hmono hY_meas hspin hstat herg θ).2] with ω hω
    have hfn : (fun n : ℕ ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id
          (isingCovariates v Y) Y n θ ω) = fun n : ℕ ↦ -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        Real.log (isingCondProb (Y i ω) (θ 0 + θ 1 * latticeNeighborSum v Y i ω)) :=
      funext fun n ↦ by simp_rw [pseudolikSeqEmpiricalLoss_apply, ising_condProb_loss_eq]
    have hp : pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0) (Y 0) θ =
        -∫ ω', Real.log (isingCondProb (Y 0 ω')
          (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω')) ∂P := by
      rw [pseudolikSeqPopulationLoss_apply]; simp_rw [ising_condProb_loss_eq]
    rwa [hfn, hp]

/-- Stationary ergodic Ising pseudolikelihood regularity (`theorem:ising-ergodic` +
`theorem:ising`) combining `ising_ergodic_convergence` with `ising_satisfies_altogether`. -/
theorem ising_ergodic_satisfies_altogether {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1)
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hgrad₀ : coordGradient (pseudolikSeqPopulationLoss spinBaseMeasure id P
      (isingCovariates v Y 0) (Y 0)) θ₀ = 0)
    (hvar : 0 < ProbabilityTheory.variance (latticeNeighborSum v Y 0) P)
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E) :
    let f_n := pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y
    let f := pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0) (Y 0)
    IsOpen E ∧ Bornology.IsBounded E ∧
      ∀ᵐ ω ∂P,
        (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧
        (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
        (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ f_n n θ ω)) ∧
        (∀ θ : EuclideanSpace ℝ (Fin 2), Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
        coordGradient f θ₀ = 0 ∧
        (coordHessian f θ₀).PosDef ∧
        (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) :=
  have ⟨hident, hf_conv⟩ := ising_ergodic_convergence v hmono hY_meas hspin hstat herg
  ising_satisfies_altogether v hY_meas hspin hident hf_conv hgrad₀ hvar hE_ball hθ₀_E

/-- Full Bernstein–von Mises, Laplace approximation, and posterior concentration corollary for
stationary ergodic `{-1, 1}` Ising lattice processes (`theorem:ising-ergodic`). -/
theorem ising_ergodic_bvm_laplace_and_concentration {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1)
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hgrad₀ : coordGradient (pseudolikSeqPopulationLoss spinBaseMeasure id P
      (isingCovariates v Y 0) (Y 0)) θ₀ = 0)
    (hvar : 0 < ProbabilityTheory.variance (latticeNeighborSum v Y 0) P)
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E) {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1) (hπ_cont : ContinuousAt π θ₀)
    (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y n θ ω)
      (pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0) (Y 0)) :=
  have ⟨hident, hf_conv⟩ := ising_ergodic_convergence v hmono hY_meas hspin hstat herg
  ising_bvm_laplace_and_concentration v hY_meas hspin hident hf_conv hgrad₀ hvar hE_ball hθ₀_E
    hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos

/-! ### 4. Concrete $\mathbb{Z}^1$ i.i.d. Rademacher Ising witness -/

/-- Non-vacuity witness on $\mathbb{Z}^1$: `z1RademacherProcess` along `z1ZigzagEquiv` (`θ₀ = 0`,
`E = Metric.ball 0 1`, standard Gaussian prior) satisfies `coordGradient f 0 = 0`,
`Var(latticeNeighborSum ... 0) = 2 > 0`, and almost sure `AltogetherAsymptotics`. -/
theorem ising_rademacher_witness :
    let v := z1ZigzagEquiv
    let P := z1RademacherMeasure
    let Y := z1RademacherProcess
    let π : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    let E := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let f := pseudolikSeqPopulationLoss spinBaseMeasure id P (isingCovariates v Y 0) (Y 0)
    coordGradient f 0 = 0 ∧
      ProbabilityTheory.variance (latticeNeighborSum v Y 0) P = 2 ∧
      ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E 0 π
        (fun n θ ↦ pseudolikSeqEmpiricalLoss spinBaseMeasure id (isingCovariates v Y) Y n θ ω)
        f := by
  intro v P Y π E f
  obtain ⟨hY_meas, hspin, hstat, herg, hint1, hint2, hint_prod, _, hsum0⟩ := z1Rademacher_moments
  obtain ⟨hπ_meas, hπ_nn, hπ_int1, hπ_cont, hπ_pos, _⟩ := stdGaussianPrior_props 2
  have hY_int (i : ℕ) : Integrable (Y i) P :=
    (integrable_const 1).mono' (hY_meas i).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Y]; rcases hspin i ω with h | h <;> simp [h])
  have hYY_int (i j : ℕ) : Integrable (fun ω ↦ Y i ω * Y j ω) P :=
    (integrable_const 1).mono' ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Y]
        rcases hspin i ω with hi | hi <;> rcases hspin j ω with hj | hj <;> simp [hi, hj])
  have hYsq_int (i : ℕ) : Integrable (fun ω ↦ (Y i ω) ^ 2) P := by simpa [sq] using hYY_int i i
  have hgrad₀ : coordGradient f 0 = 0 := by
    ext r; dsimp only [f]
    rw [coordGradient_spinPseudolikPopulationLoss P (Real.sqrt_nonneg _)
      (measurable_isingCovariates v hY_meas 0) (hY_meas 0)
      (fun ω ↦ (norm_isingCovariates_le v hspin 0 ω).1)
      (fun ω ↦ by rcases hspin 0 ω with h | h <;> simp [h]) 0 r, PiLp.zero_apply]
    have hkd : deriv (pseudolikCumulant spinBaseMeasure id) 0 = 0 := by
      rw [deriv_spin_cumulant_eq, mul_zero, logisticSigmoid_apply]; norm_num
    rw [show (fun ω ↦ (deriv (pseudolikCumulant spinBaseMeasure id)
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), isingCovariates v Y 0 ω⟫_ℝ - Y 0 ω) *
        isingCovariates v Y 0 ω r) = fun ω ↦ -(Y 0 ω * isingCovariates v Y 0 ω r) from
      funext fun ω ↦ by simp [inner_zero_left, hkd], integral_neg]
    fin_cases r
    · change -∫ ω, Y 0 ω * isingCovariates v Y 0 ω 0 ∂P = 0
      simp only [isingCovariates_apply, Matrix.cons_val_zero, mul_one, neg_eq_zero]; exact hint1 0
    · change -∫ ω, Y 0 ω * isingCovariates v Y 0 ω 1 ∂P = 0
      rw [show (fun ω ↦ Y 0 ω * isingCovariates v Y 0 ω 1) =
          fun ω ↦ Y 0 ω * Y 1 ω + Y 0 ω * Y 2 ω from funext fun ω ↦ by
        rw [isingCovariates_apply, Matrix.cons_val_one,
          show latticeNeighborSum v Y 0 ω = Y 1 ω + Y 2 ω from congrFun hsum0 ω]
        simp only [Matrix.cons_val_zero]; ring,
        integral_add (hYY_int 0 1) (hYY_int 0 2), hint_prod 0 1 (by norm_num),
        hint_prod 0 2 (by norm_num)]; norm_num
  have hvar2 : ProbabilityTheory.variance (latticeNeighborSum v Y 0) P = 2 := by
    rw [variance_eq_sub (memLp_latticeNeighborSum_of_spins v hY_meas hspin 0), hsum0]
    have hmean : ∫ ω, (Y 1 ω + Y 2 ω) ∂P = 0 := by
      rw [integral_add (hY_int 1) (hY_int 2), hint1 1, hint1 2, add_zero]
    have h12 : Integrable (fun ω ↦ (Y 1 ω) ^ 2 + 2 * (Y 1 ω * Y 2 ω)) P :=
      (hYsq_int 1).add ((hYY_int 1 2).const_mul 2)
    have hsq_int : ∫ ω, (Y 1 ω + Y 2 ω) ^ 2 ∂P = 2 := by
      rw [show (fun ω ↦ (Y 1 ω + Y 2 ω) ^ 2) = fun ω ↦ (Y 1 ω) ^ 2 + 2 * (Y 1 ω * Y 2 ω) +
            (Y 2 ω) ^ 2 from funext fun ω ↦ by ring,
        integral_add h12 (hYsq_int 2), integral_add (hYsq_int 1) ((hYY_int 1 2).const_mul 2),
        integral_const_mul, hint2 1, hint_prod 1 2 (by norm_num), hint2 2]; norm_num
    change (∫ ω, (Y 1 ω + Y 2 ω) ^ 2 ∂P) - (∫ ω, (Y 1 ω + Y 2 ω) ∂P) ^ 2 = 2
    rw [hsq_int, hmean]; norm_num
  exact ⟨hgrad₀, hvar2, ising_ergodic_bvm_laplace_and_concentration v monotone_z1ZigzagEquiv
    hY_meas hspin hstat herg hgrad₀ (by rw [hvar2]; norm_num) ⟨0, 1, zero_lt_one, rfl⟩
    (Metric.mem_ball_self zero_lt_one) hπ_meas hπ_nn hπ_int1 (hπ_cont 0) (hπ_pos 0)⟩

end Papers.arxiv_1907_09611
