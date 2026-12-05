module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Alexey Glazyrin, Ryan
   Matzke, Josiah Park, Oleksandr Vlasiuk, "Energy on spheres and discreteness of minimizing
   measures", arXiv:1908.10354 (v1), https://arxiv.org/abs/1908.10354, DOI:
   https://doi.org/10.1016/j.jfa.2021.108995. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MomentDuality.ExtremePoints
public import Papers.arxiv_1908_10354.GegenbauerExpansion

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Existence of Discrete Minimizers via Moment Extreme Points (Section 3 & Theorem 1.2)

Formalizes Section 3.1 (Theorems 3.1 and 3.2: Douglas and Karr extreme-point characterizations for
equality-constrained moment sets), Section 3.2 (Theorem 3.3, quantitative support-cardinality bound
for discrete minimizers of kernels with finitely many positive Gegenbauer coefficients), and
Theorem 1.2 of `arXiv:1908.10354v1`, together with a `d = 1` sharpness witness and an
intended-domain non-vacuity witness on `S²`.

## Main declarations

* `Papers.arxiv_1908_10354.douglas_extreme_point_span_eq_top`
* `Papers.arxiv_1908_10354.karr_extreme_point_iff`
* `Papers.arxiv_1908_10354.exists_discrete_minimizer_of_finite_pos_gegenbauer`
* `Papers.arxiv_1908_10354.exists_discrete_minimizer_of_finite_pos_gegenbauer_qualitative`
* `Papers.arxiv_1908_10354.exists_minimizer_ncard_gt_dim_one`
* `Papers.arxiv_1908_10354.exists_discrete_minimizer_nonvacuous_dim_three`

## Source correspondence

* `arXiv:1908.10354v1` (Section 1 & Section 3):
  * Theorem 3.1: `Papers.arxiv_1908_10354.douglas_extreme_point_span_eq_top`.
  * Theorem 3.2: `Papers.arxiv_1908_10354.karr_extreme_point_iff`.
  * Theorem 3.3:
    `Papers.arxiv_1908_10354.exists_discrete_minimizer_of_finite_pos_gegenbauer`.
  * Theorem 1.2:
    `Papers.arxiv_1908_10354.exists_discrete_minimizer_of_finite_pos_gegenbauer_qualitative`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators MvPolynomial

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Private Harmonic Helper -/

section Helpers

private lemma sum_sq_integral_sphereHarmonicBasis_zero {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (Sph d)) [IsProbabilityMeasure μ] :
    ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)),
      (∫ x : Sph d, sphereHarmonicBasis d 0 j x ∂μ) ^ 2 = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hfn : (fun p : Sph d × Sph d ↦
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)),
        sphereHarmonicBasis d 0 j p.1 * sphereHarmonicBasis d 0 j p.2) = fun _ ↦ (1 : ℝ) := by
    ext p
    have h := sum_orthonormalBasis_sphericalHarmonic_eq hd 0
      (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)) p.1 p.2
    have hdim : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 0) = 1 := by
      rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
        finrank_sphericalHarmonicLpSubmodule_eq hd 0]
      simp only [mul_zero, zero_add, Nat.choose_self, mul_one]
      split_ifs
      · simp
      · exact Nat.div_self (by omega)
    have hpoly : (Polynomial.sphericalGegenbauerPoly ℝ d 0).eval
        ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ = 1 := by
      simp [Polynomial.sphericalGegenbauerPoly_zero]
    rw [hdim, hpoly] at h
    simpa [sphereHarmonicBasis_def] using h
  have hi (j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0))) :
      Integrable (fun p : Sph d × Sph d ↦
        sphereHarmonicBasis d 0 j p.1 * sphereHarmonicBasis d 0 j p.2) (μ.prod μ) :=
    (((sphereHarmonicBasis d 0 j).continuous.comp continuous_fst).mul
      ((sphereHarmonicBasis d 0 j).continuous.comp continuous_snd)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint : ∫ p : Sph d × Sph d,
      (∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)),
        sphereHarmonicBasis d 0 j p.1 * sphereHarmonicBasis d 0 j p.2) ∂(μ.prod μ) = 1 := by
    rw [hfn, integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun j _ ↦ hi j] at hint
  refine Eq.trans ?_ hint
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_prod_mul (fun x ↦ sphereHarmonicBasis d 0 j x)
    (fun y ↦ sphereHarmonicBasis d 0 j y), sq]

end Helpers

/-! ### 1. Section 3.1: Douglas and Karr Extreme-Point Theorems -/

section MomentExtremePoints

/-- **Douglas's extreme-point characterization**: on a compact metric Borel space `Ω`, for
continuous test functions `f : Fin (n + 1) → C(Ω, ℝ)` with `f 0 = 1` and constants
`c : Fin (n + 1) → ℝ` with `c 0 = 1`, if `μ` is an extreme point of the moment-constrained set
`momentMeasureSet f c`, then `μ` is a probability measure and `{f_0, f_1, ..., f_n}` spans
`L¹(Ω, μ)`. -/
theorem douglas_extreme_point_span_eq_top {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {n : ℕ} {f : Fin (n + 1) → C(Ω, ℝ)}
    {c : Fin (n + 1) → ℝ} (hf0 : f 0 = 1) (hc0 : c 0 = 1) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0) :
    IsProbabilityMeasure μ ∧
      Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦ ContinuousMap.toLp 1 μ ℝ (f i)) = ⊤ :=
  ⟨isProbabilityMeasure_of_mem_momentMeasureSet ⟨0, hf0, hc0⟩ hμ.1,
    (mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top hμ.1).mp hμ⟩

/-- **Karr's extreme-point characterization**: on a compact metric Borel space `Ω`, for continuous
test functions `f : Fin (n + 1) → C(Ω, ℝ)` with `f 0 = 1` and constants `c : Fin (n + 1) → ℝ` with
`c 0 = 1`, a measure `μ ∈ momentMeasureSet f c` is an extreme point of `momentMeasureSet f c` if
and only if `μ` is a probability measure whose support is finite of cardinality at most `n + 1` and
whose evaluation vectors `x ↦ (f_0(x), ..., f_n(x))` over `x ∈ μ.support` are linearly independent.
-/
theorem karr_extreme_point_iff {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {n : ℕ} {f : Fin (n + 1) → C(Ω, ℝ)}
    {c : Fin (n + 1) → ℝ} (hf0 : f 0 = 1) (hc0 : c 0 = 1) {μ : Measure Ω}
    (hμ : μ ∈ momentMeasureSet f c) :
    μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0 ↔
      IsProbabilityMeasure μ ∧ μ.support.Finite ∧ μ.support.ncard ≤ n + 1 ∧
        LinearIndependent ℝ (fun (x : μ.support) (i : Fin (n + 1)) ↦ f i x) := by
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_of_mem_momentMeasureSet ⟨0, hf0, hc0⟩ hμ
  rw [show (IsProbabilityMeasure μ ∧ μ.support.Finite ∧ μ.support.ncard ≤ n + 1 ∧
      LinearIndependent ℝ (fun (x : μ.support) (i : Fin (n + 1)) ↦ f i x)) ↔
      (μ.support.Finite ∧ μ.support.ncard ≤ n + 1 ∧
      LinearIndependent ℝ (fun (x : μ.support) (i : Fin (n + 1)) ↦ f i x)) by
    simp [hprob]]
  simpa only [Fintype.card_fin] using mem_extremePoints_momentMeasureSet_iff hμ

end MomentExtremePoints

/-! ### 2. Section 3.2 & Section 1: Existence of Discrete Minimizers -/

section DiscreteMinimizerExistence

variable {d : ℕ}

/-- **Quantitative discrete minimizer existence**: for `2 ≤ d`, if `f ∈ C[-1, 1]` has only finitely
many positive Gegenbauer coefficients `N_+(f) = {n | 0 < sphereGegenbauerCoeff d n f}`, then there
exists a discrete probability measure `μ*` minimizing `I_f` over Borel probability measures on
`S^{d-1}` with support cardinality at most `∑ n ∈ N_+(f) ∪ {0}, dim H_n^d`. -/
theorem exists_discrete_minimizer_of_finite_pos_gegenbauer (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite) :
    ∃ μ : Measure (Sph d),
      IsSphereEnergyMinimizer f μ ∧
      μ.support.Finite ∧
      μ.support.ncard ≤
        ∑ n ∈ insert 0 hfin.toFinset,
          Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ν, hν_min⟩ := exists_isSphereEnergyMinimizer (d := d) (by omega) hf
  have hν_prob : IsProbabilityMeasure ν := (isSphereEnergyMinimizer_iff.mp hν_min).1
  have hsum := summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos hd hf hfin
  let S : Finset ℕ := insert 0 hfin.toFinset
  let ι : Type :=
    Σ n : S, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n.1))
  let g : ι → C(Sph d, ℝ) := fun ⟨n, j⟩ ↦ if n.1 = 0 then 1 else sphereHarmonicBasis d n.1 j
  let c : ι → ℝ := fun i ↦ ∫ x, g i x ∂ν
  have h1 : ∃ i₀ : ι, g i₀ = 1 ∧ c i₀ = 1 := by
    refine ⟨⟨⟨0, Finset.mem_insert_self 0 _⟩, ⟨0, finrank_sphericalHarmonicLpSubmodule_pos hd 0⟩⟩,
      ?_, ?_⟩
    · simp [g]
    · simp [c, g]
  have hν_mem : ν ∈ momentMeasureSet g c :=
    ⟨inferInstance, fun i ↦ (g i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _),
      fun _ ↦ rfl⟩
  let Φ : Measure (Sph d) → ℝ := fun μ ↦ -sphereEnergy f μ
  have hΦ_cont : ContinuousOn (fun p : ProbabilityMeasure (Sph d) ↦ Φ (p : Measure (Sph d)))
      (probMomentSet g c) :=
    (continuous_sphereEnergy_probabilityMeasure hf).neg.continuousOn
  have hparseval_eq_on_S {μ₁ μ₂ : Measure (Sph d)}
      (hμ₁ : μ₁ ∈ momentMeasureSet g c) (hμ₂ : μ₂ ∈ momentMeasureSet g c)
      {n : ℕ} (hn : n ∈ S) :
      (∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x, sphereHarmonicBasis d n j x ∂μ₁) ^ 2) =
        ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
          (∫ x, sphereHarmonicBasis d n j x ∂μ₂) ^ 2 := by
    have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_of_mem_momentMeasureSet h1 hμ₁
    have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_of_mem_momentMeasureSet h1 hμ₂
    by_cases hn0 : n = 0
    · subst hn0
      rw [sum_sq_integral_sphereHarmonicBasis_zero hd μ₁,
        sum_sq_integral_sphereHarmonicBasis_zero hd μ₂]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi1 := hμ₁.2.2 ⟨⟨n, hn⟩, j⟩
      have hi2 := hμ₂.2.2 ⟨⟨n, hn⟩, j⟩
      simp only [g, hn0, ↓reduceIte] at hi1 hi2
      rw [hi1, hi2]
  have hΦ_conv : ConvexOn ℝ≥0 (momentMeasureSet g c) Φ := by
    refine ⟨convex_momentMeasureSet g c, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
    let μ : Measure (Sph d) := a • μ₁ + b • μ₂
    have hμ_mem : μ ∈ momentMeasureSet g c := convex_momentMeasureSet g c hμ₁ hμ₂ ha hb hab
    have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_of_mem_momentMeasureSet h1 hμ₁
    have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_of_mem_momentMeasureSet h1 hμ₂
    have : IsProbabilityMeasure μ := isProbabilityMeasure_of_mem_momentMeasureSet h1 hμ_mem
    have hsum1 := summable_sphereEnergy_sphericalHarmonic hd hf hsum μ₁
    have hsum2 := summable_sphereEnergy_sphericalHarmonic hd hf hsum μ₂
    have hsumμ := summable_sphereEnergy_sphericalHarmonic hd hf hsum μ
    change -sphereEnergy f μ ≤ (a : ℝ) * (-sphereEnergy f μ₁) + (b : ℝ) * (-sphereEnergy f μ₂)
    rw [sphereEnergy_eq_tsum_sphericalHarmonic hd hf hsum μ,
      sphereEnergy_eq_tsum_sphericalHarmonic hd hf hsum μ₁,
      sphereEnergy_eq_tsum_sphericalHarmonic hd hf hsum μ₂,
      ← tsum_neg, ← tsum_neg, ← tsum_neg, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum1.neg.mul_left (a : ℝ)).tsum_add (hsum2.neg.mul_left (b : ℝ))]
    refine hsumμ.neg.tsum_le_tsum (fun n ↦ ?_)
      ((hsum1.neg.mul_left (a : ℝ)).add (hsum2.neg.mul_left (b : ℝ)))
    have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    by_cases hnS : n ∈ S
    · rw [hparseval_eq_on_S hμ_mem hμ₁ hnS, hparseval_eq_on_S hμ₂ hμ₁ hnS]
      have : -(sphereGegenbauerCoeff d n f *
          ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
            (∫ x, sphereHarmonicBasis d n j x ∂μ₁) ^ 2) =
          ((a : ℝ) + (b : ℝ)) * -(sphereGegenbauerCoeff d n f *
            ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
              (∫ x, sphereHarmonicBasis d n j x ∂μ₁) ^ 2) := by rw [habR, one_mul]
      linarith
    · have hc_nonpos : sphereGegenbauerCoeff d n f ≤ 0 := by
        by_contra hlt; push Not at hlt
        exact hnS (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hlt))
      have hterm_le :
          (∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
              (∫ x, sphereHarmonicBasis d n j x ∂μ) ^ 2) ≤
            (a : ℝ) *
              (∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
                (∫ x, sphereHarmonicBasis d n j x ∂μ₁) ^ 2) +
            (b : ℝ) *
              (∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n)),
                (∫ x, sphereHarmonicBasis d n j x ∂μ₂) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hint_lin : ∫ x, sphereHarmonicBasis d n j x ∂μ =
            (a : ℝ) * (∫ x, sphereHarmonicBasis d n j x ∂μ₁) +
              (b : ℝ) * (∫ x, sphereHarmonicBasis d n j x ∂μ₂) := by
          have hi1 : Integrable (fun x ↦ sphereHarmonicBasis d n j x) (a • μ₁) :=
            ((sphereHarmonicBasis d n j).continuous.integrable_of_hasCompactSupport
              (.of_compactSpace _)).smul_measure ENNReal.coe_ne_top
          have hi2 : Integrable (fun x ↦ sphereHarmonicBasis d n j x) (b • μ₂) :=
            ((sphereHarmonicBasis d n j).continuous.integrable_of_hasCompactSupport
              (.of_compactSpace _)).smul_measure ENNReal.coe_ne_top
          change ∫ x, sphereHarmonicBasis d n j x ∂(a • μ₁ + b • μ₂) = _
          rw [integral_add_measure hi1 hi2, integral_smul_nnreal_measure,
            integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, smul_eq_mul,
            smul_eq_mul]
        rw [hint_lin]
        have hsq_nn : 0 ≤ (a : ℝ) * (b : ℝ) *
            ((∫ x, sphereHarmonicBasis d n j x ∂μ₁) -
              (∫ x, sphereHarmonicBasis d n j x ∂μ₂)) ^ 2 :=
          mul_nonneg (mul_nonneg a.coe_nonneg b.coe_nonneg) (sq_nonneg _)
        nlinarith [habR]
      have hneg_nn : 0 ≤ -sphereGegenbauerCoeff d n f := neg_nonneg.mpr hc_nonpos
      nlinarith
  obtain ⟨μstar, hμstar_ext, hμstar_prob, hμstar_max⟩ :=
    exists_mem_extremePoints_momentMeasureSet_isMaxOn h1 hν_mem hΦ_cont hΦ_conv
  obtain ⟨hfin_supp, hcard, -⟩ :=
    (mem_extremePoints_momentMeasureSet_iff hμstar_ext.1).mp hμstar_ext
  have hcard_ι : Fintype.card ι =
      ∑ n ∈ S, Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) := by
    simp only [ι, Fintype.card_sigma, Fintype.card_fin,
      MvPolynomial.finrank_sphericalHarmonicLpSubmodule]
    exact Finset.sum_coe_sort S fun n ↦
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n)
  have hle_ν : sphereEnergy f μstar ≤ sphereEnergy f ν := by
    have hmax : Φ ν ≤ Φ μstar := hμstar_max hν_mem
    dsimp only [Φ] at hmax; linarith
  have hμstar_min : IsSphereEnergyMinimizer f μstar :=
    isSphereEnergyMinimizer_iff.mpr
      ⟨hμstar_prob, fun ρ hρ ↦ hle_ν.trans ((isSphereEnergyMinimizer_iff.mp hν_min).2 ρ hρ)⟩
  exact ⟨μstar, hμstar_min, hfin_supp, hcard_ι ▸ hcard⟩

/-- **Qualitative discrete minimizer existence**: for `2 ≤ d`, if `f ∈ C[-1, 1]` has only finitely
many positive Gegenbauer coefficients, then there exists a discrete (finitely supported) Borel
probability measure minimizing `I_f` on `S^{d-1}`. -/
theorem exists_discrete_minimizer_of_finite_pos_gegenbauer_qualitative (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite) :
    ∃ μ : Measure (Sph d), IsSphereEnergyMinimizer f μ ∧ μ.support.Finite := by
  obtain ⟨μ, hmin, hsupp, -⟩ := exists_discrete_minimizer_of_finite_pos_gegenbauer hd hf hfin
  exact ⟨μ, hmin, hsupp⟩

end DiscreteMinimizerExistence

/-! ### 3. Dimension Sharpness (`d = 1`) and Intended-Domain Non-Vacuity (`S²`) -/

section SharpnessAndNonVacuity

/-- **Dimension sharpness (`d = 1`)**: on `S⁰ ⊂ ℝ¹`, the continuous kernel `f(t) = t` has
`sphereGegenbauerCoeff 1 n f = 0` for all `n` (so `N_+(f) = ∅` and
`∑ n ∈ {0}, dim H_n^1 = 1`), yet every minimizer of `I_f` on `S⁰` has support cardinality `2 > 1`,
showing that `2 ≤ d` is indispensable for the quantitative support bound. -/
theorem exists_minimizer_ncard_gt_dim_one :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1 : ℝ) 1) ∧
      (∀ n : ℕ, sphereGegenbauerCoeff 1 n f = 0) ∧
      ∀ μ : Measure (Sph 1), IsSphereEnergyMinimizer f μ → 1 < μ.support.ncard := by
  let e₀ : Sph 1 := ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩
  have hprob : IsProbabilityMeasure
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac e₀ +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-e₀)) := by
    constructor
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hen0 : sphereEnergy id
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac e₀ +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-e₀)) = 0 := by
    let ν := ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac e₀ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-e₀)
    have hint (g : Sph 1 → ℝ) : ∫ x, g x ∂ν = (1 / 2 : ℝ) * g e₀ + (1 / 2 : ℝ) * g (-e₀) := by
      have h1 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac e₀) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-e₀)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]; simp
    change sphereEnergy id ν = 0
    rw [sphereEnergy_def]; simp_rw [hint]
    have h1 : ⟪(e₀ : Eucl 1), (e₀ : Eucl 1)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e₀.property, one_pow]
    have h2 : ⟪(e₀ : Eucl 1), ((-e₀ : Sph 1) : Eucl 1)⟫_ℝ = -1 := by
      change ⟪(e₀ : Eucl 1), -(e₀ : Eucl 1)⟫_ℝ = -1; rw [inner_neg_right, h1]
    have h3 : ⟪((-e₀ : Sph 1) : Eucl 1), (e₀ : Eucl 1)⟫_ℝ = -1 := by rw [real_inner_comm]; exact h2
    have h4 : ⟪((-e₀ : Sph 1) : Eucl 1), ((-e₀ : Sph 1) : Eucl 1)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (-e₀).property, one_pow]
    simp only [id_eq, h1, h2, h3, h4]
    ring
  refine ⟨id, continuousOn_id, fun n ↦ by simp [sphereGegenbauerCoeff_def], fun μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  have hle : sphereEnergy id μ ≤ 0 :=
    ((isSphereEnergyMinimizer_iff.mp hμ).2 _ hprob).trans_eq hen0
  by_contra hnot; push Not at hnot
  obtain ⟨z, hz⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hsub_pair : μ.support ⊆ ({e₀, -e₀} : Set (Sph 1)) := fun x _ ↦ by
    have hn : (x : Eucl 1) 0 = 1 ∨ (x : Eucl 1) 0 = -1 := by
      have h := mem_sphere_zero_iff_norm.mp x.property
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at h; simpa [Real.norm_eq_abs] using h
    rcases hn with h1 | hm1
    · exact Or.inl (Subtype.ext <| by ext i; fin_cases i; simp [e₀, h1])
    · exact Or.inr (Subtype.ext <| by ext i; fin_cases i; simp [e₀, hm1])
  have hfin : μ.support.Finite := ((Set.finite_singleton (-e₀)).insert e₀).subset hsub_pair
  have hcard1 : μ.support.ncard = 1 :=
    le_antisymm hnot ((Set.ncard_pos hfin).mpr ⟨z, hz⟩)
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard1
  have hcompl : μ ({w} : Set (Sph 1))ᶜ = 0 := by rw [← hw]; exact Measure.measure_compl_support
  have hdirac : μ = Measure.dirac w := by
    ext s hs
    have h1 := measure_inter_add_sdiff s (measurableSet_singleton w) (μ := μ)
    have h2 : μ (s \ {w}) = 0 := measure_mono_null (Set.sdiff_subset_compl s {w}) hcompl
    rw [h2, add_zero] at h1
    have hw1 : μ {w} = 1 := by
      have hu := measure_inter_add_sdiff (univ : Set (Sph 1)) (measurableSet_singleton w) (μ := μ)
      have hu2 : μ (univ \ {w}) = 0 := by simpa [Set.sdiff_eq] using hcompl
      simpa [hu2] using hu
    rw [← h1, Measure.dirac_apply' w hs]
    by_cases hws : w ∈ s
    · rw [indicator_of_mem hws, Pi.one_apply,
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hws), hw1]
    · rw [indicator_of_notMem hws, Set.inter_singleton_eq_empty.mpr hws, measure_empty]
  rw [hdirac, sphereEnergy_dirac] at hle
  norm_num at hle

/-- **Intended-domain joint non-vacuity (`S² ⊂ ℝ³`)**: the continuous kernel `f(t) = t - t^2` has
finitely many positive Gegenbauer coefficients (`N_+(f) ⊆ {0, 1}`), yielding a discrete minimizer
on `S²` with support cardinality at most `1 + 3 = 4`. -/
theorem exists_discrete_minimizer_nonvacuous_dim_three :
    ∃ μ : Measure (Sph 3),
      IsSphereEnergyMinimizer (fun t : ℝ ↦ t - t ^ 2) μ ∧
      μ.support.Finite ∧
      μ.support.ncard ≤ 4 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := (by fun_prop : Continuous f).continuousOn
  have hf_expand (t : ℝ) : f t =
      (-1 / 3 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 0).eval t +
      (1 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 1).eval t +
      (-2 / 3 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 2).eval t := by
    dsimp only [f]
    rw [Polynomial.sphericalGegenbauerPoly_zero, Polynomial.sphericalGegenbauerPoly_one,
      Polynomial.sphericalGegenbauerPoly_three_two]
    simp; ring
  have hcoeff (n : ℕ) (hn : 2 ≤ n) : sphereGegenbauerCoeff 3 n f ≤ 0 := by
    have hc : ContinuousOn (fun t : ℝ ↦
        (-1 / 3 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 0).eval t +
        (1 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 1).eval t) (Icc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous _).continuousOn
    have hc0 : ContinuousOn (fun t : ℝ ↦
        (-1 / 3 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 0).eval t) (Icc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous _).continuousOn
    have hc1 : ContinuousOn (fun t : ℝ ↦
        (1 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 1).eval t) (Icc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous _).continuousOn
    have hc2 : ContinuousOn (fun t : ℝ ↦
        (-2 / 3 : ℝ) * (Polynomial.sphericalGegenbauerPoly ℝ 3 2).eval t) (Icc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous _).continuousOn
    rw [show f = _ from funext hf_expand,
      sphereGegenbauerCoeff_add 3 n hc hc2,
      sphereGegenbauerCoeff_add 3 n hc0 hc1,
      sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_const_mul,
      sphereGegenbauerCoeff_const_mul,
      sphereGegenbauerCoeff_sphericalGegenbauerPoly (by decide) 0 n,
      sphereGegenbauerCoeff_sphericalGegenbauerPoly (by decide) 1 n,
      sphereGegenbauerCoeff_sphericalGegenbauerPoly (by decide) 2 n]
    have h0 : 0 ≠ n := by omega
    have h1 : 1 ≠ n := by omega
    simp only [h0, h1, ↓reduceIte, mul_zero, zero_add]
    split_ifs
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _))
    · norm_num
  have hfin : {n : ℕ | 0 < sphereGegenbauerCoeff 3 n f}.Finite :=
    (Set.finite_Iio 2).subset fun n hn ↦ by
      by_contra hge; exact not_lt.mpr (hcoeff n (not_lt.mp hge)) hn
  obtain ⟨μ, hmin, hsupp, hcard⟩ :=
    exists_discrete_minimizer_of_finite_pos_gegenbauer (d := 3) (by decide) hf hfin
  have hsub : insert 0 hfin.toFinset ⊆ ({0, 1} : Finset ℕ) := fun n hn ↦ by
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · simp
    · have hpos : 0 < sphereGegenbauerCoeff 3 n f := hfin.mem_toFinset.mp hn'
      have hlt2 : n < 2 := by
        by_contra hge; exact not_lt.mpr (hcoeff n (not_lt.mp hge)) hpos
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
  have hsum_le : ∑ n ∈ insert 0 hfin.toFinset,
        Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ n) ≤ 4 := by
    refine (Finset.sum_le_sum_of_subset
      (f := fun n ↦ Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ n)) hsub).trans ?_
    rw [Finset.sum_pair (by decide)]
    have h0 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0) = 1 := by
      rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
        finrank_sphericalHarmonicLpSubmodule_eq (by decide) 0]; norm_num
    have h1 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1) = 3 := by
      rw [← MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
        finrank_sphericalHarmonicLpSubmodule_eq (by decide) 1]; norm_num
    omega
  exact ⟨μ, hmin, hsupp, hcard.trans hsum_le⟩

end SharpnessAndNonVacuity

end Papers.arxiv_1908_10354
