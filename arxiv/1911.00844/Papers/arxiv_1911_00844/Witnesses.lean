module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Kungurtsev, "Distributed
   Stochastic Nonsmooth Nonconvex Optimization", arXiv:1911.00844v1,
   https://arxiv.org/abs/1911.00844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00844.Examples

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Joint Non-Vacuity Trajectory and Distributed Convergence Witnesses (`arXiv:1911.00844v1`)

Concrete joint non-vacuity witnesses for the differential-inclusion and distributed critical-point
convergence theorems of Vyacheslav Kungurtsev, *Distributed Stochastic Nonsmooth Nonconvex
Optimization*, `arXiv:1911.00844v1` (`main.tex`, Section 4):

1. **Time-oscillating Kushner–Yin trajectory witness (`ll. 424–461`)**:
   - `exists_kushnerYin_inclusion_nondegenerate`: concrete oscillating non-autonomous drift
     satisfying all hypotheses of `kushnerYin_inclusion_compact` on `[-1, 1]`.
2. **End-to-end 3-agent distributed convergence witnesses (`ll. 469–533`)**:
   - `exists_finThree_stochastic_convergence_witness`: joint non-vacuity witness on
     `Matrix.finThreeCycleAvgMatrix` with distinct agent initializations, strictly nonzero
     Rademacher martingale-difference noise, harmonic step sizes `1 / (k + 1)`, uniform
     iterate/subgradient bounds, and nonconvex nonsmooth `doubleWellGlobal`, yielding almost-sure
     `TracksInclusionICT` and `ConvergesToCriticalSet`.
   - `exists_finThree_cesaro_activeSet_convergence_witness`: joint non-vacuity witness for
     `meanIterate_convergence_of_cesaro_activeSet` where agent active sets disagree with the mean
     active set at step `0` and agree thereafter.

## Main declarations

- `Papers.arxiv_1911_00844.exists_kushnerYin_inclusion_nondegenerate`
- `Papers.arxiv_1911_00844.exists_finThree_stochastic_convergence_witness`
- `Papers.arxiv_1911_00844.exists_finThree_cesaro_activeSet_convergence_witness`

## Source correspondence

- `main.tex`, Theorem 1 (`ll. 424–461`), Theorem 2 (`ll. 469–505`),
  and Theorem 3 (`ll. 516–533`).

## Formalization Notes

- See `README.md` (`## Formalization Notes`); none specific to this module.
-/

public section

namespace Papers.arxiv_1911_00844

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 1. Time-Oscillating Kushner–Yin Trajectory Witness -/

section KushnerYinWitness

/-- Non-vacuity witness for `kushnerYin_inclusion_compact`: the oscillating non-autonomous
scheme `X (k + 1) = X k + (1 / (k + 1)) • (-(1 + (-1)^k) X k)` on `K = [-1, 1]` satisfies all
hypotheses of `kushnerYin_inclusion_compact` for `G(x) = {x}`, with `aptOmegaLimit = {0}` an
internally chain transitive set. -/
theorem exists_kushnerYin_inclusion_nondegenerate :
    let G : ℝ → Set ℝ := fun x ↦ {x}
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let g : ℕ → ℝ → ℝ := fun k x ↦ (1 + (-1 : ℝ) ^ k) * x
    let X : ℕ → ℝ := Nat.rec 1 fun k prev ↦ prev + γ k • (-g k prev)
    X 0 = 1 ∧ (∀ k, X k ∈ K) ∧
      ODE.IsMarchaudMap G ∧
      ODE.IsDiffInclusionICT G
        (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ X)) ∧
      Tendsto X atTop (𝓝 0) := by
  obtain ⟨h0, hK, hICT, htend⟩ := ODE.exists_cesaro_perturbed_lyapunov_witness
  obtain ⟨hG, _, _, _, _⟩ := ODE.exists_isDiffInclusionICT_and_not
  exact ⟨h0, hK, hG, hICT, htend⟩

end KushnerYinWitness

/-! ### 2. End-to-End Three-Agent Convergence Witnesses -/

section ThreeAgentWitnesses

private lemma norm_finOne (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [← Real.sqrt_sq (abs_nonneg (v 0)), PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs]

private lemma doubleWellBranch_hasGradientAt_finThree :
    ∀ _i : Fin 3, ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ θ,
      HasGradientAt (doubleWellBranch j) (doubleWellBranchGrad j θ) θ :=
  fun _ j _ θ ↦ hasGradientAt_doubleWellBranch j θ

private lemma doubleWellBranch_lipschitz_finThree :
    ∀ _i : Fin 3, ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ θ₁ θ₂,
      ‖doubleWellBranchGrad j θ₁ - doubleWellBranchGrad j θ₂‖ ≤ (7 : ℝ) * ‖θ₁ - θ₂‖ :=
  fun _ j _ θ₁ θ₂ ↦ lipschitz_doubleWellBranchGrad j θ₁ θ₂

private lemma doubleWellGlobal_eq_finset_sup' :
    doubleWellGlobal =
      globalObjective fun _ : Fin 3 ↦
        localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch := by
  ext θ
  rw [doubleWellGlobal_def, globalObjective_apply, globalObjective_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ doubleWellMax_def θ

private noncomputable def radBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_radBoolMeasure : IsProbabilityMeasure radBoolMeasure where
  measure_univ := by
    simp only [radBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_radBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂radBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [radBoolMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private noncomputable def radSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ radBoolMeasure)

private noncomputable def radStep (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then (1 / 4 : ℝ) else (-1 / 4 : ℝ)

private lemma stronglyMeasurable_radStep (k : ℕ) : StronglyMeasurable (radStep k) :=
  Measurable.stronglyMeasurable (by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton true).preimage (measurable_pi_apply k))

private noncomputable def radFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq
    | 0 => ⊥
    | k + 1 => Filtration.natural radStep stronglyMeasurable_radStep k
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact (Filtration.natural radStep stronglyMeasurable_radStep).mono (by omega)
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ i => exact (Filtration.natural radStep stronglyMeasurable_radStep).le i

private lemma radStep_isMartingaleDifference :
    let : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
    IsMartingaleDifference radStep radFiltration radSeqMeasure := by
  let : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
  let : IsProbabilityMeasure radSeqMeasure := by dsimp only [radSeqMeasure]; infer_instance
  have hm_bool : ∀ _ : ℕ, Measurable (fun b : Bool ↦ if b then (1 / 4 : ℝ) else (-1 / 4 : ℝ)) :=
    fun _ ↦ Measurable.of_discrete
  have hind : iIndepFun radStep radSeqMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ radBoolMeasure) hm_bool
  have hint : ∀ k, Integrable (radStep k) radSeqMeasure := fun k ↦
    Integrable.of_mem_Icc (-1 / 4) (1 / 4) (stronglyMeasurable_radStep k).aemeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [radStep]; split_ifs <;> norm_num)
  have heq0 : ∀ k, ∫ ω, radStep k ω ∂radSeqMeasure = 0 := fun k ↦ by
    have hmap : Measure.map (fun ω : ℕ → Bool ↦ ω k) radSeqMeasure = radBoolMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ radBoolMeasure) k
    have hint_eq : ∫ ω, radStep k ω ∂radSeqMeasure =
        ∫ b : Bool, (if b then (1 / 4 : ℝ) else (-1 / 4 : ℝ)) ∂radBoolMeasure := by
      rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
        (Measurable.of_discrete : Measurable (fun b : Bool ↦
          if b then (1 / 4 : ℝ) else (-1 / 4 : ℝ))).aestronglyMeasurable]
      rfl
    rw [hint_eq, integral_radBoolMeasure]
    norm_num
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, hint, fun k ↦ ?_⟩
  · have hle : MeasurableSpace.comap (radStep k) inferInstance ≤ radFiltration (k + 1) :=
      le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (radStep j) inferInstance) k (le_refl k)
    exact Measurable.stronglyMeasurable ((comap_measurable (radStep k)).mono hle le_rfl)
  · cases k with
    | zero =>
      change radSeqMeasure[radStep 0 | ⊥] =ᵐ[radSeqMeasure] 0
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by simp [heq0 0]
    | succ m =>
      change radSeqMeasure[radStep (m + 1) |
        Filtration.natural radStep stronglyMeasurable_radStep m] =ᵐ[radSeqMeasure] 0
      have hce := hind.condExp_natural_ae_eq_of_lt stronglyMeasurable_radStep (Nat.lt_succ_self m)
      exact hce.trans (ae_of_all _ fun _ ↦ heq0 (m + 1))

private lemma finThreeCycleAvgMatrix_nonneg (i j : Fin 3) :
    0 ≤ Matrix.finThreeCycleAvgMatrix i j := by
  rw [Matrix.finThreeCycleAvgMatrix_apply]
  split_ifs <;> norm_num

private lemma finThreeCycleAvgMatrix_beta_lt_one :
    max |Matrix.isHermitian_finThreeCycleAvgMatrix.eigenvalues₀
        ⟨1, by rw [Fintype.card_fin]; norm_num⟩|
      |Matrix.isHermitian_finThreeCycleAvgMatrix.eigenvalues₀
        ⟨3 - 1, by rw [Fintype.card_fin]; norm_num⟩| < 1 := by
  have heq := disagreementSpectralRadius_eq_paper_beta (by norm_num : 1 < 3)
    Matrix.isHermitian_finThreeCycleAvgMatrix finThreeCycleAvgMatrix_nonneg
    Matrix.finThreeCycleAvgMatrix_mulVec_one
    (Matrix.isDisagreementBasis_householderDisagreementBasis 2)
  rw [← heq]
  exact Matrix.finThreeCycleAvgMatrix_disagreementSpectralRadius.2

private lemma doubleWellGrad_step_abs_le_two {t γ g δM : ℝ} (ht : |t| ≤ 2) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hδ : |δM| ≤ 1 / 4)
    (hg : g = t ∨ g = t * (1 - 2 / (1 + t ^ 2) ^ 2)) :
    |t - γ * (g + δM)| ≤ 2 := by
  have hδ_lo : -(1 / 4 : ℝ) ≤ δM := (abs_le.mp hδ).1
  have hδ_hi : δM ≤ 1 / 4 := (abs_le.mp hδ).2
  have ht_lo : -2 ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ 2 := (abs_le.mp ht).2
  rcases hg with hg0 | hg1
  · rw [hg0]
    have hlin : t - γ * (t + δM) = (1 - γ) * t - γ * δM := by ring
    rw [hlin]
    calc |(1 - γ) * t - γ * δM|
        ≤ |(1 - γ) * t| + |γ * δM| := abs_sub _ _
      _ = (1 - γ) * |t| + γ * |δM| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hγ1), abs_of_nonneg hγ0]
      _ ≤ (1 - γ) * 2 + γ * (1 / 4) := by gcongr
      _ = 2 - (7 / 4) * γ := by ring
      _ ≤ 2 := by linarith
  · rw [hg1]
    let c : ℝ := 1 - 2 / (1 + t ^ 2) ^ 2
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hge1 : 1 ≤ (1 + t ^ 2) ^ 2 := by
      have h1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
      nlinarith
    have hc_le1 : c ≤ 1 := by
      dsimp only [c]
      have : 0 ≤ 2 / (1 + t ^ 2) ^ 2 := by positivity
      linarith
    have hc_ge_m1 : -1 ≤ c := by
      dsimp only [c]
      have : 2 / (1 + t ^ 2) ^ 2 ≤ 2 := div_le_self (by norm_num) hge1
      linarith
    by_cases hsmall : |t| ≤ 3 / 4
    · have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨hc_ge_m1, hc_le1⟩
      have hgc : |t * c| ≤ 3 / 4 := by
        rw [abs_mul]
        calc |t| * |c| ≤ (3 / 4) * 1 := mul_le_mul hsmall hc_abs (abs_nonneg c) (by norm_num)
          _ = 3 / 4 := mul_one _
      calc |t - γ * (t * c + δM)|
          ≤ |t| + |γ * (t * c + δM)| := abs_sub _ _
        _ = |t| + γ * |t * c + δM| := by rw [abs_mul, abs_of_nonneg hγ0]
        _ ≤ 3 / 4 + 1 * (|t * c| + |δM|) := by gcongr; exact abs_add_le _ _
        _ ≤ 3 / 4 + 1 * (3 / 4 + 1 / 4) := by gcongr
        _ = 7 / 4 := by norm_num
        _ ≤ 2 := by norm_num
    · have hgt34 : 3 / 4 < |t| := lt_of_not_ge hsmall
      have hsq_ge : 9 / 16 ≤ t ^ 2 := by
        have h1 : (3 / 4 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) hgt34.le 2
        rw [sq_abs] at h1
        linarith
      have hden_gt2 : 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith
      have hc_nn : 0 ≤ c := by
        dsimp only [c]
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hden_gt2
      by_cases hmid : |t| ≤ 7 / 4
      · rcases le_total 0 t with ht0 | ht0
        · have ht_up : t ≤ 7 / 4 := (abs_of_nonneg ht0) ▸ hmid
          have htc_ge : 0 ≤ t * c := mul_nonneg ht0 hc_nn
          have htc_le : t * c ≤ t := mul_le_of_le_one_right ht0 hc_le1
          have hlo : -2 ≤ t - γ * (t * c + δM) := by
            have h1 : γ * (t * c + δM) ≤ γ * (t + 1 / 4) :=
              mul_le_mul_of_nonneg_left (add_le_add htc_le hδ_hi) hγ0
            have h2 : γ * (t + 1 / 4) ≤ 1 * (t + 1 / 4) :=
              mul_le_mul_of_nonneg_right hγ1 (by linarith)
            linarith
          have hhi : t - γ * (t * c + δM) ≤ 2 := by
            have h1 : γ * (-1 / 4 : ℝ) ≤ γ * (t * c + δM) :=
              mul_le_mul_of_nonneg_left (by linarith) hγ0
            have h2 : -(1 / 4 : ℝ) ≤ γ * (-1 / 4) := by linarith
            linarith
          exact abs_le.mpr ⟨hlo, hhi⟩
        · have ht_lo' : -(7 / 4 : ℝ) ≤ t := by
            have := (abs_of_nonpos ht0) ▸ hmid
            linarith
          have htc_le : t * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht0 hc_nn
          have htc_ge : t ≤ t * c := by
            have : 0 ≤ (-t) * (1 - c) := mul_nonneg (by linarith) (by linarith)
            linarith
          have hlo : -2 ≤ t - γ * (t * c + δM) := by
            have h1 : γ * (t * c + δM) ≤ γ * (1 / 4) :=
              mul_le_mul_of_nonneg_left (by linarith) hγ0
            have h2 : γ * (1 / 4 : ℝ) ≤ 1 / 4 := by linarith
            linarith
          have hhi : t - γ * (t * c + δM) ≤ 2 := by
            have h1 : γ * (t - 1 / 4) ≤ γ * (t * c + δM) :=
              mul_le_mul_of_nonneg_left (by linarith) hγ0
            have h2 : 1 * (t - 1 / 4) ≤ γ * (t - 1 / 4) :=
              mul_le_mul_of_nonpos_right hγ1 (by linarith)
            linarith
          exact abs_le.mpr ⟨hlo, hhi⟩
      · have hgt74 : 7 / 4 < |t| := lt_of_not_ge hmid
        have hsq_ge2 : 49 / 16 ≤ t ^ 2 := by
          have h1 : (7 / 4 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) hgt74.le 2
          rw [sq_abs] at h1
          linarith
        have hden_ge4 : 4 ≤ (1 + t ^ 2) ^ 2 := by nlinarith
        have hc_ge_half : 1 / 2 ≤ c := by
          dsimp only [c]
          have hdiv : 2 / (1 + t ^ 2) ^ 2 ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        rcases le_total 0 t with ht0 | ht0
        · have ht_ge74 : 7 / 4 ≤ t := (abs_of_nonneg ht0) ▸ hgt74.le
          have htc_ge : 7 / 8 ≤ t * c := by
            calc (7 / 8 : ℝ) = (7 / 4) * (1 / 2) := by norm_num
              _ ≤ t * c := mul_le_mul ht_ge74 hc_ge_half (by norm_num) ht0
          have htc_le : t * c ≤ t := mul_le_of_le_one_right ht0 hc_le1
          have hpos_sum : 0 ≤ t * c + δM := by linarith
          have hlo : -2 ≤ t - γ * (t * c + δM) := by
            have h1 : γ * (t * c + δM) ≤ γ * (t + 1 / 4) :=
              mul_le_mul_of_nonneg_left (by linarith) hγ0
            have h2 : γ * (t + 1 / 4) ≤ 1 * (t + 1 / 4) :=
              mul_le_mul_of_nonneg_right hγ1 (by linarith)
            linarith
          have hhi : t - γ * (t * c + δM) ≤ 2 := by
            have h1 : 0 ≤ γ * (t * c + δM) := mul_nonneg hγ0 hpos_sum
            linarith
          exact abs_le.mpr ⟨hlo, hhi⟩
        · have ht_lem74 : t ≤ -(7 / 4 : ℝ) := by
            have := (abs_of_nonpos ht0) ▸ hgt74.le
            linarith
          have htc_le : t * c ≤ -(7 / 8 : ℝ) := by
            have h1 : (7 / 8 : ℝ) ≤ (-t) * c := by
              calc (7 / 8 : ℝ) = (7 / 4) * (1 / 2) := by norm_num
                _ ≤ (-t) * c := mul_le_mul (by linarith) hc_ge_half (by norm_num) (by linarith)
            linarith
          have htc_ge : t ≤ t * c := by
            have : 0 ≤ (-t) * (1 - c) := mul_nonneg (by linarith) (by linarith)
            linarith
          have hneg_sum : t * c + δM ≤ 0 := by linarith
          have hlo : -2 ≤ t - γ * (t * c + δM) := by
            have h1 : γ * (t * c + δM) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ0 hneg_sum
            linarith
          have hhi : t - γ * (t * c + δM) ≤ 2 := by
            have h1 : γ * (t - 1 / 4) ≤ γ * (t * c + δM) :=
              mul_le_mul_of_nonneg_left (by linarith) hγ0
            have h2 : 1 * (t - 1 / 4) ≤ γ * (t - 1 / 4) :=
              mul_le_mul_of_nonpos_right hγ1 (by linarith)
            linarith
          exact abs_le.mpr ⟨hlo, hhi⟩

private lemma algoStep_finThree_preserves_bound_two {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {x g δM : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)}
    (hx : ∀ i, ‖x i‖ ≤ 2)
    (hg : ∀ i, g i = doubleWellBranchGrad 0 (x i) ∨ g i = doubleWellBranchGrad 1 (x i))
    (hδ : ∀ i, ‖δM i‖ ≤ 1 / 4) :
    ∀ i, ‖algoStep Matrix.finThreeCycleAvgMatrix γ x (g + δM) i‖ ≤ 2 := by
  have hstep_le : ∀ j : Fin 3, ‖x j - γ • (g j + δM j)‖ ≤ 2 := fun j ↦ by
    have hxj : |x j 0| ≤ 2 := by simpa only [norm_finOne] using hx j
    have hδj : |δM j 0| ≤ 1 / 4 := by simpa only [norm_finOne] using hδ j
    have hgj : g j 0 = x j 0 ∨ g j 0 = x j 0 * (1 - 2 / (1 + (x j 0) ^ 2) ^ 2) := by
      rcases hg j with hj0 | hj1
      · left; simp [hj0]
      · right; simp [hj1]
    have habs := doubleWellGrad_step_abs_le_two hxj hγ0 hγ1 hδj hgj
    simpa only [norm_finOne, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] using
      habs
  intro i
  rw [algoStep_apply]
  have hrow1 : ∑ j : Fin 3, Matrix.finThreeCycleAvgMatrix i j = 1 := by
    have h1 := congrFun Matrix.finThreeCycleAvgMatrix_mulVec_one i
    simpa only [Matrix.mulVec, dotProduct, mul_one] using h1
  calc ‖∑ j : Fin 3, Matrix.finThreeCycleAvgMatrix i j • (x j - γ • (g j + δM j))‖
      ≤ ∑ j : Fin 3, ‖Matrix.finThreeCycleAvgMatrix i j • (x j - γ • (g j + δM j))‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin 3, Matrix.finThreeCycleAvgMatrix i j * ‖x j - γ • (g j + δM j)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (finThreeCycleAvgMatrix_nonneg i j)]
    _ ≤ ∑ j : Fin 3, Matrix.finThreeCycleAvgMatrix i j * 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hstep_le j) (finThreeCycleAvgMatrix_nonneg i j)
    _ = (∑ j : Fin 3, Matrix.finThreeCycleAvgMatrix i j) * 2 := (Finset.sum_mul _ _ _).symm
    _ = 2 := by rw [hrow1, one_mul]

/-- **End-to-end 3-agent nonconvex nonsmooth stochastic convergence witness**: on `Fin 3` over
`EuclideanSpace ℝ (Fin 1)` with `Matrix.finThreeCycleAvgMatrix`, distinct initial agent states
`![1, -1, 0]`, harmonic step sizes `1 / (k + 1)`, strictly nonzero Rademacher martingale-difference
noise (`‖δM‖ = 1 / 4 > 0`), and the nonconvex nonsmooth `doubleWellGlobal` objective, every
hypothesis of `ae_meanIterate_inclusion_of_finset_sup'_of_eigenvalues` and
`ae_meanIterate_convergence_of_finset_sup'_of_eigenvalues` is jointly satisfied, yielding
almost-sure `TracksInclusionICT` and `ConvergesToCriticalSet`. -/
theorem exists_finThree_stochastic_convergence_witness :
    let W := Matrix.finThreeCycleAvgMatrix
    let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let F := doubleWellGlobal
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (x g_est δM y : ℕ → Ω → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧
      ¬ ConvexOn ℝ Set.univ F ∧
      ¬ DifferentiableAt ℝ F (WithLp.toLp 2 ![1]) ∧
      (∀ ω, x 0 ω 0 ≠ x 0 ω 1) ∧
      (∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω)) ∧
      (∀ k ω, y k ω = g_est k ω + δM k ω) ∧
      (∀ k ω i, g_est k ω i ∈ NonsmoothOptimization.clarkeGradSet doubleWellMax (x k ω i)) ∧
      (∀ i, IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ) ∧
      (∀ k ω i, δM k ω i ≠ 0 ∧ ‖δM k ω i‖ = 1 / 4) ∧
      (∀ k ω i, ‖x k ω i‖ ≤ 2) ∧
      (∀ k ω i, ‖y k ω i‖ ≤ 3) ∧
      (∀ᵐ ω ∂μ, TracksInclusionICT (NonsmoothOptimization.clarkeGradSet F) γ (fun k ↦ x k ω) ∧
        ConvergesToCriticalSet F (fun k ↦ x k ω)) := by
  dsimp only
  let W := Matrix.finThreeCycleAvgMatrix
  let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
  let : IsProbabilityMeasure radSeqMeasure := by dsimp only [radSeqMeasure]; infer_instance
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let x₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1], WithLp.toLp 2 ![0]]
  let jSel : EuclideanSpace ℝ (Fin 1) → Fin 2 := fun θ ↦ if (θ 0) ^ 2 ≤ 1 then 1 else 0
  let δM : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ WithLp.toLp 2 fun _ ↦ radStep k ω • e₀
  let x : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    Nat.rec (fun _ ↦ x₀) fun k prev ω ↦
      algoStep W (γ k) (prev ω)
        ((WithLp.toLp 2 fun i ↦ doubleWellBranchGrad (jSel (prev ω i)) (prev ω i)) + δM k ω)
  let g_est : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ WithLp.toLp 2 fun i ↦ doubleWellBranchGrad (jSel (x k ω i)) (x k ω i)
  let y : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ g_est k ω + δM k ω
  have hjSel_mem : ∀ θ : EuclideanSpace ℝ (Fin 1),
      jSel θ ∈ activeSet Finset.univ Finset.univ_nonempty doubleWellBranch θ := fun θ ↦ by
    dsimp only [jSel]
    split_ifs with hle
    · rcases lt_or_eq_of_le hle with hlt | heq
      · rw [activeSet_doubleWellBranch_of_lt hlt]
        simp
      · rw [activeSet_doubleWellBranch_of_eq heq]
        simp
    · rw [activeSet_doubleWellBranch_of_gt (lt_of_not_ge hle)]
      simp
  have hg_mem_raw : ∀ k ω i,
      g_est k ω i ∈ NonsmoothOptimization.clarkeGradSet
        (localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch) (x k ω i) :=
    fun k ω i ↦ grad_mem_clarkeGradSet_of_mem_activeSet Finset.univ Finset.univ_nonempty
      (doubleWellBranch_hasGradientAt_finThree i) (doubleWellBranch_lipschitz_finThree i)
      (hjSel_mem (x k ω i))
  have hg_mem : ∀ k ω i,
      g_est k ω i ∈ NonsmoothOptimization.clarkeGradSet doubleWellMax (x k ω i) := by
    rw [funext doubleWellMax_def]
    exact hg_mem_raw
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_finOne]; simp [e₀]
  have hδM_norm : ∀ k ω i, ‖δM k ω i‖ = 1 / 4 := fun k ω i ↦ by
    change ‖radStep k ω • e₀‖ = 1 / 4
    have hrad : |radStep k ω| = 1 / 4 := by
      dsimp only [radStep]; split_ifs <;> norm_num
    rw [norm_smul, Real.norm_eq_abs, hrad, he₀_norm, mul_one]
  have hδM_ne : ∀ k ω i, δM k ω i ≠ 0 := fun k ω i h0 ↦ by
    have hn := hδM_norm k ω i
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hδM_md :
      ∀ i : Fin 3, IsMartingaleDifference (fun k ω ↦ δM k ω i) radFiltration radSeqMeasure :=
    fun _ ↦ by
      have hsm := radStep_isMartingaleDifference
      rw [isMartingaleDifference_iff]
      refine ⟨fun k ↦ (hsm.stronglyMeasurable_succ k).smul_const e₀,
        fun k ↦ (hsm.integrable k).smul_const e₀, fun k ↦ ?_⟩
      let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.toSpanSingleton ℝ e₀
      have hT_comp : (fun ω ↦ radStep k ω • e₀) = T ∘ radStep k := by
        ext ω; simp [T]
      change radSeqMeasure[(fun ω ↦ radStep k ω • e₀) | radFiltration k] =ᵐ[radSeqMeasure] 0
      rw [hT_comp]
      have hsm_k := T.comp_condExp_comm (hsm.integrable k) (m := radFiltration k)
      filter_upwards [hsm_k, hsm.condExp_ae_eq_zero k] with ω h1 h2
      simp only [Pi.zero_apply] at h2 ⊢
      change T (radSeqMeasure[radStep k | radFiltration k] ω) =
        radSeqMeasure[T ∘ radStep k | radFiltration k] ω at h1
      rw [← h1, h2, map_zero]
  have hδM_L2 : ∀ i : Fin 3, ∀ k : ℕ, MemLp (fun ω ↦ δM k ω i) 2 radSeqMeasure := fun i k ↦
    MemLp.of_bound
      (((hδM_md i).stronglyMeasurable_succ k).mono (radFiltration.le (k + 1))).aestronglyMeasurable
      (1 / 4) (Eventually.of_forall fun ω ↦ (hδM_norm k ω i).le)
  have hδM_bdd : ∀ i : Fin 3, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂radSeqMeasure ≤ 1 / 16 := fun i k ↦ by
    have heq : (fun ω ↦ ‖δM k ω i‖ ^ 2) = fun _ ↦ (1 / 16 : ℝ) := funext fun ω ↦ by
      rw [hδM_norm k ω i]; norm_num
    rw [heq, integral_const, probReal_univ, one_smul]
  have hx_bdd : ∀ k ω i, ‖x k ω i‖ ≤ 2 := fun k ω ↦ by
    induction k with
    | zero =>
      intro i
      rw [norm_finOne]
      fin_cases i <;> simp [x, x₀]
    | succ k ih =>
      have hγ0 : 0 ≤ γ k := by dsimp only [γ]; positivity
      have hγ1 : γ k ≤ 1 := by
        dsimp only [γ]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have hx_succ : x (k + 1) ω = algoStep W (γ k) (x k ω) (g_est k ω + δM k ω) := rfl
      rw [hx_succ]
      refine algoStep_finThree_preserves_bound_two hγ0 hγ1 ih (fun i ↦ ?_)
        (fun i ↦ (hδM_norm k ω i).le)
      by_cases hsq : (x k ω i 0) ^ 2 ≤ 1
      · right
        dsimp only [g_est, jSel]
        rw [WithLp.ofLp_toLp, ite_eq_left hsq]
      · left
        dsimp only [g_est, jSel]
        rw [WithLp.ofLp_toLp, ite_eq_right hsq]
  have hy_bdd : ∀ k ω i, ‖y k ω i‖ ≤ 3 := fun k ω i ↦ by
    have hg_le : ‖g_est k ω i‖ ≤ 2 := by
      have hx_i : |x k ω i 0| ≤ 2 := by simpa only [norm_finOne] using hx_bdd k ω i
      have hbranch : ∀ j : Fin 2, ‖doubleWellBranchGrad j (x k ω i)‖ ≤ 2 := fun j ↦ by
        rw [norm_finOne]
        fin_cases j
        · simpa only [Fin.zero_eta, doubleWellBranchGrad_apply, ↓reduceIte] using hx_i
        · simp only [Fin.mk_one, doubleWellBranchGrad_apply, one_ne_zero, ↓reduceIte, abs_mul]
          have hge1 : 1 ≤ (1 + (x k ω i 0) ^ 2) ^ 2 := by
            have : 1 ≤ 1 + (x k ω i 0) ^ 2 := by linarith [sq_nonneg (x k ω i 0)]
            nlinarith
          have hc : |1 - 2 / (1 + (x k ω i 0) ^ 2) ^ 2| ≤ 1 := abs_le.mpr
            ⟨by have : 2 / (1 + (x k ω i 0) ^ 2) ^ 2 ≤ 2 := div_le_self (by norm_num) hge1
                linarith,
             by have : 0 ≤ 2 / (1 + (x k ω i 0) ^ 2) ^ 2 := by positivity
                linarith⟩
          nlinarith [abs_nonneg (x k ω i 0)]
      exact hbranch (jSel (x k ω i))
    calc ‖y k ω i‖ = ‖g_est k ω i + δM k ω i‖ := rfl
      _ ≤ ‖g_est k ω i‖ + ‖δM k ω i‖ := norm_add_le _ _
      _ ≤ 2 + 1 / 4 := add_le_add hg_le (hδM_norm k ω i).le
      _ ≤ 3 := by norm_num
  have hx_range_bdd : ∀ᵐ ω ∂radSeqMeasure, ∀ i : Fin 3,
      Bornology.IsBounded (Set.range fun k ↦ x k ω i) :=
    Eventually.of_forall fun ω i ↦ (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨2, Set.range_subset_iff.mpr fun k ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx_bdd k ω i⟩
  have hy_ae_bdd : ∀ᵐ ω ∂radSeqMeasure, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B :=
    Eventually.of_forall fun ω ↦ ⟨3, fun k i ↦ hy_bdd k ω i⟩
  obtain ⟨_, _, hnot_conv, hnot_diff, _, hSard⟩ := doubleWellGlobal_properties
  have hSard' : interior ((globalObjective fun _ : Fin 3 ↦
        localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch) ''
      criticalSet (globalObjective fun _ : Fin 3 ↦
        localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch)) = ∅ := by
    rwa [← doubleWellGlobal_eq_finset_sup']
  have h_inc := ae_meanIterate_inclusion_of_finset_sup'_of_eigenvalues (by norm_num : 1 < 3)
    Matrix.isHermitian_finThreeCycleAvgMatrix finThreeCycleAvgMatrix_nonneg
    Matrix.finThreeCycleAvgMatrix_mulVec_one finThreeCycleAvgMatrix_beta_lt_one
    (fun _ ↦ by positivity) ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
    (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty) doubleWellBranch_hasGradientAt_finThree
    doubleWellBranch_lipschitz_finThree (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hg_mem_raw hδM_md hδM_L2
    (by norm_num : (0 : ℝ) ≤ 1 / 16) hδM_bdd hy_ae_bdd hx_range_bdd
  have h_conv := ae_meanIterate_convergence_of_finset_sup'_of_eigenvalues (by norm_num : 1 < 3)
    Matrix.isHermitian_finThreeCycleAvgMatrix finThreeCycleAvgMatrix_nonneg
    Matrix.finThreeCycleAvgMatrix_mulVec_one finThreeCycleAvgMatrix_beta_lt_one
    (fun _ ↦ by positivity) ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
    (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty) doubleWellBranch_hasGradientAt_finThree
    doubleWellBranch_lipschitz_finThree hSard' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hg_mem_raw hδM_md
    hδM_L2 (by norm_num : (0 : ℝ) ≤ 1 / 16) hδM_bdd hy_ae_bdd hx_range_bdd
  rw [← doubleWellGlobal_eq_finset_sup'] at h_inc h_conv
  refine ⟨ℕ → Bool, inferInstance, radSeqMeasure, radFiltration, x, g_est, δM, y,
    inferInstance, hnot_conv, hnot_diff, fun ω h01 ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hg_mem,
    hδM_md, fun k ω i ↦ ⟨hδM_ne k ω i, hδM_norm k ω i⟩, hx_bdd, hy_bdd, ?_⟩
  · have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h01
    simp [x, x₀] at hval
    norm_num at hval
  · filter_upwards [h_inc, h_conv] with ω hi hc
    exact ⟨hi, hc⟩

private lemma doubleWellGrad1_step_abs_le_nine_tenths {t γ : ℝ} (ht : |t| ≤ 9 / 10) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 2) :
    |t - γ * (t * (1 - 2 / (1 + t ^ 2) ^ 2))| ≤ 9 / 10 := by
  let c : ℝ := 1 - 2 / (1 + t ^ 2) ^ 2
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hge1 : 1 ≤ (1 + t ^ 2) ^ 2 := by
    have : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    nlinarith
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    have : 0 ≤ 2 / (1 + t ^ 2) ^ 2 := by positivity
    linarith
  have hc_ge_m1 : -1 ≤ c := by
    dsimp only [c]
    have : 2 / (1 + t ^ 2) ^ 2 ≤ 2 := div_le_self (by norm_num) hge1
    linarith
  have hfact : t - γ * (t * c) = (1 - γ * c) * t := by ring
  rw [hfact, abs_mul]
  by_cases hhalf : |t| ≤ 1 / 2
  · have h1 : |1 - γ * c| ≤ 3 / 2 := by
      have habs : |γ * c| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hγ0]
        calc γ * |c| ≤ (1 / 2) * 1 :=
              mul_le_mul hγ1 (abs_le.mpr ⟨hc_ge_m1, hc_le1⟩) (abs_nonneg c) (by norm_num)
          _ = 1 / 2 := mul_one _
      calc |1 - γ * c| ≤ |(1 : ℝ)| + |γ * c| := abs_sub _ _
        _ ≤ 1 + 1 / 2 := by rw [abs_one]; linarith
        _ = 3 / 2 := by norm_num
    calc |1 - γ * c| * |t| ≤ (3 / 2) * (1 / 2) :=
          mul_le_mul h1 hhalf (abs_nonneg t) (by norm_num)
      _ = 3 / 4 := by norm_num
      _ ≤ 9 / 10 := by norm_num
  · by_cases h34 : |t| ≤ 3 / 4
    · have hgt12 : 1 / 2 < |t| := lt_of_not_ge hhalf
      have hsq : 1 / 4 ≤ t ^ 2 := by
        have h1 : (1 / 2 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) hgt12.le 2
        rw [sq_abs] at h1
        linarith
      have hden : 25 / 16 ≤ (1 + t ^ 2) ^ 2 := by nlinarith
      have hc_ge : -(7 / 25 : ℝ) ≤ c := by
        dsimp only [c]
        have hdiv : 2 / (1 + t ^ 2) ^ 2 ≤ 32 / 25 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      have hlo : 0 ≤ 1 - γ * c := by nlinarith
      have hhi : 1 - γ * c ≤ 57 / 50 := by nlinarith
      rw [abs_of_nonneg hlo]
      calc (1 - γ * c) * |t| ≤ (57 / 50) * (3 / 4) :=
            mul_le_mul hhi h34 (abs_nonneg t) (by norm_num)
        _ = 171 / 200 := by norm_num
        _ ≤ 9 / 10 := by norm_num
    · have hgt34 : 3 / 4 < |t| := lt_of_not_ge h34
      have hsq : 9 / 16 ≤ t ^ 2 := by
        have h1 : (3 / 4 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) hgt34.le 2
        rw [sq_abs] at h1
        linarith
      have hden : 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith
      have hc_nn : 0 ≤ c := by
        dsimp only [c]
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hden
      have hlo : 0 ≤ 1 - γ * c := by nlinarith
      have hhi : 1 - γ * c ≤ 1 := by nlinarith
      rw [abs_of_nonneg hlo]
      calc (1 - γ * c) * |t| ≤ 1 * (9 / 10) :=
            mul_le_mul hhi ht (abs_nonneg t) zero_le_one
        _ = 9 / 10 := one_mul _

/-- **Joint non-vacuity witness for `meanIterate_convergence_of_cesaro_activeSet`**: on `Fin 3`
with `Matrix.finThreeCycleAvgMatrix`, slowly varying Robbins–Monro step sizes `γ k = 1 / (k + 1)`,
zero noise, nonconvex nonsmooth `doubleWellGlobal`, and initial state `![3 / 2, -1, -1 / 2]` whose
agent active sets differ from `activeSet (agentMean (x 0))` at step `0`, every iterate for `k ≥ 1`
remains strictly inside `(-1, 1)` where all active sets coincide with `{1}`, yielding
`ConvergesToCriticalSet doubleWellGlobal x`. -/
theorem exists_finThree_cesaro_activeSet_convergence_witness :
    let W := Matrix.finThreeCycleAvgMatrix
    let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let F := doubleWellGlobal
    ∃ (x g_est δM y : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1))
      (j_act : ℕ → Fin 3 → Fin 2),
      activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (Matrix.agentMean (x 0)) ≠
        activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (x 0 0) ∧
      (∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k)) ∧
      (∀ k, y k = g_est k + δM k) ∧
      (∀ k i, j_act k i ∈ activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (x k i)) ∧
      (∀ k i, g_est k i = doubleWellBranchGrad (j_act k i) (x k i)) ∧
      ConvergesToCriticalSet F x := by
  dsimp only
  let W := Matrix.finThreeCycleAvgMatrix
  let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let x₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![3 / 2], WithLp.toLp 2 ![-1], WithLp.toLp 2 ![-1 / 2]]
  let j_act : ℕ → Fin 3 → Fin 2 := fun k i ↦
    if k = 0 then (if i = 2 then 1 else 0) else 1
  let x : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    Nat.rec x₀ fun k prev ↦
      algoStep W (γ k) prev (WithLp.toLp 2 fun i ↦ doubleWellBranchGrad (j_act k i) (prev i))
  let g_est : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ doubleWellBranchGrad (j_act k i) (x k i)
  let δM : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) := fun k ↦ g_est k + δM k
  have hx1_val : x 1 = WithLp.toLp 2
      ![WithLp.toLp 2 ![-4 / 25], WithLp.toLp 2 ![-4 / 25], WithLp.toLp 2 ![-8 / 25]] := by
    have hprev0 : x 0 = x₀ := rfl
    have h0 : x 1 = algoStep W (γ 0) x₀ (g_est 0) := rfl
    rw [h0]
    ext i j
    fin_cases j
    fin_cases i <;>
      simp [algoStep_apply, W, γ, g_est, hprev0, x₀, j_act, Matrix.finThreeCycleAvgMatrix_apply,
        Fin.sum_univ_three] <;> norm_num
  have hx_ge1 : ∀ k ≥ 1, ∀ i : Fin 3, |x k i 0| ≤ 9 / 10 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    clear hk
    induction m with
    | zero =>
      intro i
      change |x 1 i 0| ≤ 9 / 10
      rw [hx1_val]
      fin_cases i <;> norm_num
    | succ m ih =>
      intro i
      have hsucc : x (m + 1 + 1) = algoStep W (γ (m + 1)) (x (m + 1)) (g_est (m + 1)) := rfl
      have hγ0 : 0 ≤ γ (m + 1) := by dsimp only [γ]; positivity
      have hγ1 : γ (m + 1) ≤ 1 / 2 := by
        dsimp only [γ]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep_le : ∀ j : Fin 3,
          |x (m + 1) j 0 - γ (m + 1) * g_est (m + 1) j 0| ≤ 9 / 10 := fun j ↦ by
        have hgj : g_est (m + 1) j 0 =
            x (m + 1) j 0 * (1 - 2 / (1 + (x (m + 1) j 0) ^ 2) ^ 2) := by
          simp [g_est, j_act]
        rw [hgj]
        exact doubleWellGrad1_step_abs_le_nine_tenths (ih j) hγ0 hγ1
      have hrow1 : ∑ j : Fin 3, W i j = 1 := by
        have h1 := congrFun Matrix.finThreeCycleAvgMatrix_mulVec_one i
        simpa only [W, Matrix.mulVec, dotProduct, mul_one] using h1
      have happly : x (m + 1 + 1) i 0 =
          ∑ j : Fin 3, W i j * (x (m + 1) j 0 - γ (m + 1) * g_est (m + 1) j 0) := by
        rw [hsucc, algoStep_apply]
        simp [smul_eq_mul]
      rw [happly]
      calc |∑ j : Fin 3, W i j * (x (m + 1) j 0 - γ (m + 1) * g_est (m + 1) j 0)|
          ≤ ∑ j : Fin 3, |W i j * (x (m + 1) j 0 - γ (m + 1) * g_est (m + 1) j 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin 3, W i j * |x (m + 1) j 0 - γ (m + 1) * g_est (m + 1) j 0| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (finThreeCycleAvgMatrix_nonneg i j)]
        _ ≤ ∑ j : Fin 3, W i j * (9 / 10) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hstep_le j) (finThreeCycleAvgMatrix_nonneg i j)
        _ = (∑ j : Fin 3, W i j) * (9 / 10) := (Finset.sum_mul _ _ _).symm
        _ = 9 / 10 := by rw [hrow1, one_mul]
  have hmean_0 : Matrix.agentMean (x 0) = 0 := by
    ext j; fin_cases j
    simp [Matrix.agentMean_apply, x, x₀, Fin.sum_univ_three]
    norm_num
  have hact_ne : activeSet Finset.univ Finset.univ_nonempty doubleWellBranch
        (Matrix.agentMean (x 0)) ≠
      activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (x 0 0) := by
    rw [hmean_0, activeSet_doubleWellBranch_of_lt (by simp),
      activeSet_doubleWellBranch_of_gt (by simp [x, x₀]; norm_num)]
    decide
  have hj_act : ∀ k i, j_act k i ∈
      activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (x k i) := fun k i ↦ by
    cases k with
    | zero =>
      fin_cases i
      · rw [activeSet_doubleWellBranch_of_gt (by simp [x, x₀]; norm_num)]
        simp [j_act]
      · rw [activeSet_doubleWellBranch_of_eq (by simp [x, x₀])]
        simp [j_act]
      · rw [activeSet_doubleWellBranch_of_lt (by simp [x, x₀]; norm_num)]
        simp [j_act]
    | succ m =>
      have hlt1 : (x (m + 1) i 0) ^ 2 < 1 := by
        have h := hx_ge1 (m + 1) (Nat.succ_pos m) i
        have hsq : |x (m + 1) i 0| ^ 2 ≤ (9 / 10 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at hsq
        linarith
      rw [activeSet_doubleWellBranch_of_lt hlt1]
      simp [j_act]
  have hmean_ge1 : ∀ k ≥ 1, (Matrix.agentMean (x k) 0) ^ 2 < 1 := fun k hk ↦ by
    have hsum : |Matrix.agentMean (x k) 0| ≤ 9 / 10 := by
      have h0 : Matrix.agentMean (x k) 0 = (3 : ℝ)⁻¹ * ∑ i : Fin 3, x k i 0 := by
        simp [Matrix.agentMean_apply, smul_eq_mul]
      rw [h0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)]
      calc (3 : ℝ)⁻¹ * |∑ i : Fin 3, x k i 0|
          ≤ (3 : ℝ)⁻¹ * ∑ i : Fin 3, |x k i 0| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (3 : ℝ)⁻¹ * ∑ _i : Fin 3, (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hx_ge1 k hk i) (by norm_num)
        _ = 9 / 10 := by simp
    have hsq : |Matrix.agentMean (x k) 0| ^ 2 ≤ (9 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [sq_abs] at hsq
    linarith
  have hcesaro_act : ∀ i : Fin 3, ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀,
      (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j),
        ({l | activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (Matrix.agentMean (x l)) ≠
          activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (x l i)} : Set ℕ).indicator
            (fun _ ↦ (1 : ℝ)) l < ε := fun i ε hε ↦ by
    obtain ⟨J₀, hJ₀⟩ := exists_nat_one_div_lt hε
    refine ⟨J₀ + 1, 0, fun k _ j hj ↦ ?_⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    let S : Set ℕ :=
      {l | activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (Matrix.agentMean (x l)) ≠
        activeSet Finset.univ Finset.univ_nonempty doubleWellBranch (x l i)}
    have hzero_ge1 : ∀ l ≥ 1, S.indicator (fun _ ↦ (1 : ℝ)) l = 0 := fun l hl ↦ by
      have hnot : l ∉ S := fun hmem ↦ by
        have hl_i : (x l i 0) ^ 2 < 1 := by
          have h := hx_ge1 l hl i
          have hsq : |x l i 0| ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs] at hsq
          linarith
        exact hmem (by
          rw [activeSet_doubleWellBranch_of_lt (hmean_ge1 l hl),
            activeSet_doubleWellBranch_of_lt hl_i])
      exact Set.indicator_of_notMem hnot _
    have hle1 : ∑ l ∈ Finset.Ico k (k + j), S.indicator (fun _ ↦ (1 : ℝ)) l ≤ 1 := by
      by_cases hk0 : k = 0
      · subst hk0
        have hmem0 : 0 ∈ Finset.Ico 0 (0 + j) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        rw [← Finset.add_sum_erase _ _ hmem0]
        have hrest : ∑ l ∈ (Finset.Ico 0 (0 + j)).erase 0, S.indicator (fun _ ↦ (1 : ℝ)) l = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hne0 := (Finset.mem_erase.mp hl).1
          exact hzero_ge1 l (Nat.pos_of_ne_zero hne0)
        rw [hrest, add_zero]
        by_cases h0 : 0 ∈ S
        · rw [Set.indicator_of_mem h0]
        · rw [Set.indicator_of_notMem h0]; norm_num
      · have heq0 : ∑ l ∈ Finset.Ico k (k + j), S.indicator (fun _ ↦ (1 : ℝ)) l = 0 :=
          Finset.sum_eq_zero fun l hl ↦ hzero_ge1 l (by have := (Finset.mem_Ico.mp hl).1; omega)
        rw [heq0]
        norm_num
    have hinv : (j : ℝ)⁻¹ < ε := by
      calc (j : ℝ)⁻¹ ≤ ((J₀ : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast (by omega : J₀ + 1 ≤ j))
        _ < ε := by simpa only [one_div] using hJ₀
    calc (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), S.indicator (fun _ ↦ (1 : ℝ)) l
        ≤ (j : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hj_pos.le)
      _ = (j : ℝ)⁻¹ := mul_one _
      _ < ε := hinv
  have hy_bdd : ∀ k i, ‖y k i‖ ≤ 2 := fun k i ↦ by
    have hxi : |x k i 0| ≤ 2 := by
      cases k with
      | zero => fin_cases i <;> simp [x, x₀] <;> norm_num
      | succ m => exact (hx_ge1 (m + 1) (Nat.succ_pos m) i).trans (by norm_num)
    have heq : y k i = g_est k i := by simp [y, δM]
    rw [heq, norm_finOne]
    simp only [g_est, doubleWellBranchGrad_apply]
    split_ifs
    · exact hxi
    · have hge1 : 1 ≤ (1 + (x k i 0) ^ 2) ^ 2 := by
        have : 1 ≤ 1 + (x k i 0) ^ 2 := by linarith [sq_nonneg (x k i 0)]
        nlinarith
      have hdiv_le : 2 / (1 + (x k i 0) ^ 2) ^ 2 ≤ 2 := div_le_self (by norm_num) hge1
      have hdiv_nn : 0 ≤ 2 / (1 + (x k i 0) ^ 2) ^ 2 := by positivity
      have hc : |1 - 2 / (1 + (x k i 0) ^ 2) ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul]
      nlinarith [abs_nonneg (x k i 0)]
  have hcons : ∀ i : Fin 3, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) :=
    tendsto_consensus_of_eigenvalues_algo (x := x) (y := y) (by norm_num : 1 < 3)
      Matrix.isHermitian_finThreeCycleAvgMatrix finThreeCycleAvgMatrix_nonneg
      Matrix.finThreeCycleAvgMatrix_mulVec_one finThreeCycleAvgMatrix_beta_lt_one
      ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ (fun k ↦ by
        dsimp only [y, δM]; rw [add_zero]) hy_bdd
  have hx_bdd : Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨1, Set.range_subset_iff.mpr fun k ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_finOne]
    cases k with
    | zero => rw [hmean_0]; simp
    | succ m =>
      have h := hmean_ge1 (m + 1) (Nat.succ_pos m)
      have hsq : |Matrix.agentMean (x (m + 1)) 0| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
      exact le_of_sq_le_sq hsq zero_le_one
  have hγ_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock γ j ≤ ProbabilityTheory.stepClock γ k + Δ →
        |γ j - γ k| ≤ ε * γ k := fun ε hε ↦ by
    refine ⟨ε, hε, 0, fun k _ j hkj hclk ↦ ?_⟩
    have hanti : ∀ l ∈ Finset.Ico k j, γ j ≤ γ l := fun l hl ↦ by
      dsimp only [γ]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact (Finset.mem_Ico.mp hl).2.le)
    have hsum_ge : ((j - k : ℕ) : ℝ) * γ j ≤
        ProbabilityTheory.stepClock γ j - ProbabilityTheory.stepClock γ k := by
      rw [ProbabilityTheory.stepClock_sub_of_le hkj]
      calc ((j - k : ℕ) : ℝ) * γ j = ∑ _l ∈ Finset.Ico k j, γ j := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ l ∈ Finset.Ico k j, γ l := Finset.sum_le_sum hanti
    have hdiff_le : ((j - k : ℕ) : ℝ) * γ j ≤ ε := by linarith
    have hγ_le : γ j ≤ γ k := by
      dsimp only [γ]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [abs_of_nonpos (sub_nonpos.mpr hγ_le), neg_sub]
    have heq : γ k - γ j = (((j - k : ℕ) : ℝ) * γ j) * γ k := by
      dsimp only [γ]; rw [Nat.cast_sub hkj]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiff_le (by dsimp only [γ]; positivity)
  obtain ⟨_, _, _, _, _, hSard⟩ := doubleWellGlobal_properties
  have hSard' : interior ((globalObjective fun _ : Fin 3 ↦
        localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch) ''
      criticalSet (globalObjective fun _ : Fin 3 ↦
        localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch)) = ∅ := by
    rwa [← doubleWellGlobal_eq_finset_sup']
  have hconv := meanIterate_convergence_of_cesaro_activeSet (x := x) (g_est := g_est)
    (δM := δM) (y := y) (by norm_num : 0 < 3)
    Matrix.isHermitian_finThreeCycleAvgMatrix Matrix.finThreeCycleAvgMatrix_mulVec_one
    (fun _ ↦ by positivity)
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.not_summable
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.tendsto_zero hγ_var
    (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty) doubleWellBranch_hasGradientAt_finThree
    doubleWellBranch_lipschitz_finThree hSard'
    (fun k ↦ by dsimp only [y, δM]; rw [add_zero])
    (fun _ ↦ rfl) j_act hj_act (fun _ _ ↦ rfl) hx_bdd hcons hcesaro_act
    (ODE.isKushnerClarkNoise_of_tendsto_zero (fun _ ↦ by positivity)
      (by simpa only [δM, agentMean_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 1))) atTop (𝓝 0))))
  rw [← doubleWellGlobal_eq_finset_sup'] at hconv
  exact ⟨x, g_est, δM, y, j_act, hact_ne,
    fun k ↦ by dsimp only [y, δM]; rw [add_zero],
    fun _ ↦ rfl, hj_act, fun _ _ ↦ rfl, hconv⟩

end ThreeAgentWitnesses

end Papers.arxiv_1911_00844
