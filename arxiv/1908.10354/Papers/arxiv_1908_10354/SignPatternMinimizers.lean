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

public import Papers.arxiv_1908_10354.GegenbauerExpansion

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gegenbauer Sign-Pattern Minimizers (Section 2.3)

Formalizes the three Gegenbauer sign-pattern characterizations of spherical energy minimizers from
Section 2.3 of `arXiv:1908.10354v1`:
1. Nonpositive coefficients `\widehat{f}_n ≤ 0` (`n ≥ 1`) yield Dirac minimizers `δ_z`, and strict
   minimum at `t = 1` (in particular `\widehat{f}_n < 0` for all `n ≥ 1`) forces every minimizer to
   be a Dirac mass.
2. Alternating signs `(-1)^(n+1) \widehat{f}_n ≥ 0` (`n ≥ 1`) yield equal-weight antipodal
   minimizers `(1/2) (δ_z + δ_{-z})`, and strict inequality forces every minimizer to have that
   form.
3. Vanishing even coefficients `\widehat{f}_{2n} = 0` with nonnegative odd coefficients
   `\widehat{f}_{2n-1} ≥ 0` (`n ≥ 1`) make every centrally symmetric probability measure a
   minimizer (including discrete antipodal measures).

## Main declarations

* `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_dirac_of_sphereGegenbauerCoeff_nonpos`
* `Papers.arxiv_1908_10354.exists_eq_dirac_of_strict_min_at_one`
* `Papers.arxiv_1908_10354.exists_eq_dirac_of_sphereGegenbauerCoeff_neg`
* `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_antipodal_of_alternating_coeff`
* `Papers.arxiv_1908_10354.exists_eq_antipodal_of_strict_alternating_coeff`
* `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_centrallySymmetric_even_zero_odd_nonneg`

## Source correspondence

* `arXiv:1908.10354v1` (Section 2.3):
  * Bullet 1 (`\widehat{f}_n \le 0`, strict min at `1`, `\widehat{f}_n < 0`):
    `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_dirac_of_sphereGegenbauerCoeff_nonpos`,
    `Papers.arxiv_1908_10354.exists_eq_dirac_of_strict_min_at_one`,
    `Papers.arxiv_1908_10354.exists_eq_dirac_of_sphereGegenbauerCoeff_neg`.
  * Bullet 2 (`(-1)^{n+1} \widehat{f}_n \ge 0` / `> 0`):
    `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_antipodal_of_alternating_coeff`,
    `Papers.arxiv_1908_10354.exists_eq_antipodal_of_strict_alternating_coeff`.
  * Bullet 3 (`\widehat{f}_{2n} = 0`, `\widehat{f}_{2n-1} \ge 0`):
    `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_centrallySymmetric_even_zero_odd_nonneg`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators MvPolynomial

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Private Helpers -/

section Helpers

private lemma inner_mem_Icc_of_mem_sphere {d : ℕ} (x y : Sph d) :
    ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp <| (abs_real_inner_le_norm _ _).trans_eq <| by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property, mul_one]

private lemma inner_self_of_mem_sphere {d : ℕ} (x : Sph d) :
    ⟪(x : Eucl d), (x : Eucl d)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]

private lemma eq_of_inner_eq_one {d : ℕ} {x y : Sph d}
    (h : ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ = 1) : x = y := by
  apply Subtype.ext
  have hsq : ‖(x : Eucl d) - (y : Eucl d)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.property,
      mem_sphere_zero_iff_norm.mp y.property, h]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma eq_neg_of_inner_eq_neg_one {d : ℕ} {x y : Sph d}
    (h : ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ = -1) : x = -y := by
  apply eq_of_inner_eq_one
  change ⟪(x : Eucl d), -(y : Eucl d)⟫_ℝ = 1
  rw [inner_neg_right, h, neg_neg]

private lemma sphere_ne_neg {d : ℕ} (z : Sph d) : z ≠ -z := by
  intro h
  have h1 : ⟪(z : Eucl d), (z : Eucl d)⟫_ℝ = 1 := inner_self_of_mem_sphere z
  have h2 : ⟪(z : Eucl d), -(z : Eucl d)⟫_ℝ = 1 := by
    have hz : ((z : Sph d) : Eucl d) = -((z : Sph d) : Eucl d) := congrArg Subtype.val h
    rw [← hz]; exact h1
  rw [inner_neg_right, h1] at h2
  linarith

private lemma sphereEnergy_ge_const_of_forall_ge {d : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {c : ℝ}
    (hge : ∀ t ∈ Icc (-1 : ℝ) 1, c ≤ f t) (μ : Measure (Sph d)) [IsProbabilityMeasure μ] :
    c ≤ sphereEnergy f μ := by
  have hint : Integrable (fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)
      (μ.prod μ) :=
    (continuous_sphereKernel hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [sphereEnergy_def, ← integral_prod _ hint]
  have hc : ∫ _ : Sph d × Sph d, c ∂(μ.prod μ) = c := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← hc]
  exact integral_mono (integrable_const c) hint fun p ↦
    hge _ (inner_mem_Icc_of_mem_sphere p.1 p.2)

private lemma eq_on_support_of_sphereEnergy_eq_min {d : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {c : ℝ}
    (hge : ∀ t ∈ Icc (-1 : ℝ) 1, c ≤ f t) {μ : Measure (Sph d)} [IsProbabilityMeasure μ]
    (heq : sphereEnergy f μ = c) {x y : Sph d} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ = c := by
  refine le_antisymm ?_ (hge _ (inner_mem_Icc_of_mem_sphere x y))
  by_contra hlt; push Not at hlt
  set δ : ℝ := (f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ - c) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
  let U : Set (Sph d × Sph d) := {p | c + δ < f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_sphereKernel hf)
  have hxyU : (x, y) ∈ U := by change c + δ < _; dsimp only [δ]; linarith
  obtain ⟨V, W, hV_open, hW_open, hxV, hyW, hVW_sub⟩ :=
    isOpen_prod_iff.mp hU_open x y hxyU
  have hμV : 0 < μ V := (Measure.mem_support_iff_forall x).mp hx V (hV_open.mem_nhds hxV)
  have hμW : 0 < μ W := (Measure.mem_support_iff_forall y).mp hy W (hW_open.mem_nhds hyW)
  have hprod_pos : 0 < (μ.prod μ).real (V ×ˢ W) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos (ENNReal.toReal_pos hμV.ne' (measure_ne_top μ V))
      (ENNReal.toReal_pos hμW.ne' (measure_ne_top μ W))
  let g : Sph d × Sph d → ℝ := fun p ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ - c
  have hg_int : Integrable g (μ.prod μ) :=
    ((continuous_sphereKernel hf).integrable_of_hasCompactSupport (.of_compactSpace _)).sub
      (integrable_const c)
  have hg_zero : ∫ p, g p ∂(μ.prod μ) = 0 := by
    dsimp only [g]
    rw [integral_sub
      ((continuous_sphereKernel hf).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const c),
      integral_prod _
        ((continuous_sphereKernel hf).integrable_of_hasCompactSupport (.of_compactSpace _)),
      ← sphereEnergy_def, heq, integral_const, probReal_univ, one_smul, sub_self]
  have hset_le : ∫ p in V ×ˢ W, g p ∂(μ.prod μ) ≤ ∫ p, g p ∂(μ.prod μ) :=
    setIntegral_le_integral hg_int (Eventually.of_forall fun p ↦
      sub_nonneg.mpr (hge _ (inner_mem_Icc_of_mem_sphere p.1 p.2)))
  have hδ_le : δ * (μ.prod μ).real (V ×ˢ W) ≤ ∫ p in V ×ˢ W, g p ∂(μ.prod μ) := by
    rw [← show ∫ _ in V ×ˢ W, δ ∂(μ.prod μ) = δ * (μ.prod μ).real (V ×ˢ W) by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hg_int.integrableOn
      (hV_open.measurableSet.prod hW_open.measurableSet) fun p hp ↦ ?_
    have hpU : c + δ < f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ := hVW_sub hp
    dsimp only [g]; linarith
  linarith [mul_pos hδ hprod_pos]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (F : Finset ι)
    (m : ι → Measure α) (s : Set α) : (∑ x ∈ F, m x) s = ∑ x ∈ F, m x s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma measure_eq_finsetSum_dirac_of_support_subset {d : ℕ} {μ : Measure (Sph d)}
    {F : Finset (Sph d)} (hsub : μ.support ⊆ (F : Set (Sph d))) :
    μ = ∑ x ∈ F, μ {x} • Measure.dirac x := by
  have hcompl : μ (F : Set (Sph d))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support
  ext s hs
  rw [finset_sum_measure_apply]
  have hsplit : μ s = μ (s ∩ (F : Set (Sph d))) := by
    have h1 := measure_inter_add_sdiff s F.measurableSet (μ := μ)
    have h2 : μ (s \ (F : Set (Sph d))) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl s (F : Set (Sph d))) hcompl
    rw [h2, add_zero] at h1
    exact h1.symm
  rw [hsplit]
  have hunion : s ∩ (F : Set (Sph d)) = ⋃ x ∈ F, s ∩ {x} := by
    ext y; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨hys, hyF⟩ ↦ ⟨y, hyF, hys, rfl⟩, fun ⟨_, hxF, hys, hxy⟩ ↦ ⟨hys, hxy ▸ hxF⟩⟩
  rw [hunion, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x hs]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, Pi.one_apply, mul_one,
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxs)]
    · rw [indicator_of_notMem hxs, mul_zero, Set.inter_singleton_eq_empty.mpr hxs, measure_empty]
  · intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hxy (hz1.2.symm.trans hz2.2)
  · intro x _; exact hs.inter (measurableSet_singleton x)

private lemma eq_dirac_of_support_subset_singleton {d : ℕ} {μ : Measure (Sph d)}
    [IsProbabilityMeasure μ] {z : Sph d} (hsub : μ.support ⊆ {z}) :
    μ = Measure.dirac z := by
  have h := measure_eq_finsetSum_dirac_of_support_subset (F := {z}) (by simpa using hsub)
  rw [Finset.sum_singleton] at h
  have hmass : μ {z} = 1 := by
    have hu := congrArg (fun m : Measure (Sph d) ↦ m univ) h
    simpa [smul_apply] using hu.symm
  simpa [hmass] using h

private lemma eq_two_point_of_support_subset_pair {d : ℕ} {μ : Measure (Sph d)}
    {z : Sph d} (hsub : μ.support ⊆ {z, -z}) :
    μ = μ {z} • Measure.dirac z + μ {-z} • Measure.dirac (-z) := by
  have h := measure_eq_finsetSum_dirac_of_support_subset (F := {z, -z}) (by simpa using hsub)
  rwa [Finset.sum_pair (sphere_ne_neg z)] at h

private lemma isProbabilityMeasure_antipodal {d : ℕ} (z : Sph d) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-z)) := by
  constructor
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (mem_univ _), mul_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma sphereEnergy_antipodal {d : ℕ} (f : ℝ → ℝ) (z : Sph d) :
    sphereEnergy f
        (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z +
          ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-z)) =
      (f 1 + f (-1)) / 2 := by
  let ν := ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-z)
  have hint_pair (g : Sph d → ℝ) :
      ∫ x, g x ∂ν = (1 / 2 : ℝ) * g z + (1 / 2 : ℝ) * g (-z) := by
    have h1 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-z)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  change sphereEnergy f ν = _
  rw [sphereEnergy_def]
  simp_rw [hint_pair]
  have h1 : ⟪(z : Eucl d), (z : Eucl d)⟫_ℝ = 1 := inner_self_of_mem_sphere z
  have h2 : ⟪(z : Eucl d), ((-z : Sph d) : Eucl d)⟫_ℝ = -1 := by
    change ⟪(z : Eucl d), -(z : Eucl d)⟫_ℝ = -1
    rw [inner_neg_right, h1]
  have h3 : ⟪((-z : Sph d) : Eucl d), (z : Eucl d)⟫_ℝ = -1 := by
    rw [real_inner_comm]; exact h2
  have h4 : ⟪((-z : Sph d) : Eucl d), ((-z : Sph d) : Eucl d)⟫_ℝ = 1 :=
    inner_self_of_mem_sphere (-z)
  rw [h1, h2, h3, h4]
  ring

private lemma sphereEnergy_add_fn {d : ℕ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    sphereEnergy (fun t ↦ f t + g t) μ = sphereEnergy f μ + sphereEnergy g μ := by
  have hif : Integrable (fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)
      (μ.prod μ) :=
    (continuous_sphereKernel hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hig : Integrable (fun p : Sph d × Sph d ↦ g ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)
      (μ.prod μ) :=
    (continuous_sphereKernel hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfg : Integrable
      (fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ +
        g ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) (μ.prod μ) := hif.add hig
  rw [sphereEnergy_def, sphereEnergy_def, sphereEnergy_def,
    ← integral_prod _ hfg, ← integral_prod _ hif, ← integral_prod _ hig,
    integral_add hif hig]

private lemma sphericalGegenbauerPoly_two_eval_lt_one {d : ℕ} (hd : 2 ≤ d)
    {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval t < 1 := by
  rw [Polynomial.sphericalGegenbauerPoly_two]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ht2_lt : t ^ 2 < 1 := by nlinarith
  rw [mul_inv_lt_iff₀ hd1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  nlinarith

private lemma summable_gegenbauerTerm_of_summable {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hsum : Summable fun n : ℕ ↦ |sphereGegenbauerCoeff d n f| *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Summable fun n : ℕ ↦ sphereGegenbauerCoeff d n f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
      (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t :=
  Summable.of_norm_bounded hsum fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (abs_sphericalGegenbauerPoly_eval_le_one hd n ht)

private lemma gegenbauerTerm_le_of_nonpos {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hnonpos : ∀ n : ℕ, 1 ≤ n → sphereGegenbauerCoeff d n f ≤ 0)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    sphereGegenbauerCoeff d n f *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
        (Polynomial.sphericalGegenbauerPoly ℝ d n).eval 1 ≤
      sphereGegenbauerCoeff d n f *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) : ℝ) *
        (Polynomial.sphericalGegenbauerPoly ℝ d n).eval t := by
  rw [Polynomial.eval_one_sphericalGegenbauerPoly (K := ℝ) hd n, mul_one]
  rcases n with _ | n
  · simp [Polynomial.sphericalGegenbauerPoly_zero]
  · have hcn : sphereGegenbauerCoeff d (n + 1) f *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ (n + 1)) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hnonpos (n + 1) (Nat.succ_pos n)) (Nat.cast_nonneg _)
    have hpt : (Polynomial.sphericalGegenbauerPoly ℝ d (n + 1)).eval t ≤ 1 :=
      (le_abs_self _).trans (abs_sphericalGegenbauerPoly_eval_le_one hd (n + 1) ht)
    nlinarith

private lemma le_of_sphereGegenbauerCoeff_nonpos {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnonpos : ∀ n : ℕ, 1 ≤ n → sphereGegenbauerCoeff d n f ≤ 0)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    f 1 ≤ f t := by
  have hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite :=
    (Set.finite_singleton 0).subset fun n hn ↦ by
      by_contra h0
      exact not_lt.mpr (hnonpos n (Nat.pos_of_ne_zero h0)) hn
  have hsum := summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos hd hf hfin
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [← tsum_gegenbauerExpansion_eq_of_finite_pos hd hf hfin h1,
    ← tsum_gegenbauerExpansion_eq_of_finite_pos hd hf hfin ht]
  exact (summable_gegenbauerTerm_of_summable hd hsum h1).tsum_le_tsum
    (gegenbauerTerm_le_of_nonpos hd hnonpos ht)
    (summable_gegenbauerTerm_of_summable hd hsum ht)

end Helpers

/-! ### 1. Nonpositive Coefficients and Dirac Minimizers -/

section DiracMinimizers

variable {d : ℕ}

/-- **Dirac minimizers from nonpositive Gegenbauer coefficients**: for `2 ≤ d`, if `f ∈ C[-1, 1]`
satisfies `sphereGegenbauerCoeff d n f ≤ 0` for all `n ≥ 1`, then every Dirac measure
`Measure.dirac z` minimizes `I_f`. -/
theorem isSphereEnergyMinimizer_dirac_of_sphereGegenbauerCoeff_nonpos (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnonpos : ∀ n : ℕ, 1 ≤ n → sphereGegenbauerCoeff d n f ≤ 0) (z : Sph d) :
    IsSphereEnergyMinimizer f (Measure.dirac z) := by
  refine isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun ν hν ↦ ?_⟩
  have : IsProbabilityMeasure ν := hν
  rw [sphereEnergy_dirac]
  exact sphereEnergy_ge_const_of_forall_ge hf
    (fun _ ht ↦ le_of_sphereGegenbauerCoeff_nonpos hd hf hnonpos ht) ν

/-- **Dirac uniqueness from a strict minimum at `t = 1`**: if `f ∈ C[-1, 1]` has a strict absolute
minimum at `t = 1` on `[-1, 1]`, then every minimizer `μ` of `I_f` is a Dirac measure. -/
theorem exists_eq_dirac_of_strict_min_at_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hstrict : ∀ t ∈ Ico (-1 : ℝ) 1, f 1 < f t) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer f μ) :
    ∃ z : Sph d, μ = Measure.dirac z := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  obtain ⟨z, hz⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hge (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : f 1 ≤ f t := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact le_rfl
    · exact (hstrict t ⟨ht.1, hlt⟩).le
  have heq : sphereEnergy f μ = f 1 := le_antisymm
    (((isSphereEnergyMinimizer_iff.mp hμ).2 (Measure.dirac z) inferInstance).trans_eq
      (sphereEnergy_dirac f z))
    (sphereEnergy_ge_const_of_forall_ge hf hge μ)
  refine ⟨z, eq_dirac_of_support_subset_singleton fun x hx ↦ ?_⟩
  have hfxz := eq_on_support_of_sphereEnergy_eq_min hf hge heq hx hz
  have hin := inner_mem_Icc_of_mem_sphere x z
  have hin1 : ⟪(x : Eucl d), (z : Eucl d)⟫_ℝ = 1 := by
    by_contra hne
    have hlt := hstrict _ ⟨hin.1, lt_of_le_of_ne hin.2 hne⟩
    linarith
  exact mem_singleton_iff.mpr (eq_of_inner_eq_one hin1)

/-- **Dirac uniqueness from strictly negative Gegenbauer coefficients**: for `2 ≤ d`, if
`f ∈ C[-1, 1]` satisfies `sphereGegenbauerCoeff d n f < 0` for all `n ≥ 1`, then every minimizer
`μ` of `I_f` is a Dirac measure. -/
theorem exists_eq_dirac_of_sphereGegenbauerCoeff_neg (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hneg : ∀ n : ℕ, 1 ≤ n → sphereGegenbauerCoeff d n f < 0) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer f μ) :
    ∃ z : Sph d, μ = Measure.dirac z := by
  refine exists_eq_dirac_of_strict_min_at_one hf (fun t ht ↦ ?_) hμ
  have hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n f}.Finite :=
    (Set.finite_singleton 0).subset fun n hn ↦ by
      by_contra h0
      exact not_lt.mpr (hneg n (Nat.pos_of_ne_zero h0)).le hn
  have hsum := summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos hd hf hfin
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have htIcc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  rw [← tsum_gegenbauerExpansion_eq_of_finite_pos hd hf hfin h1,
    ← tsum_gegenbauerExpansion_eq_of_finite_pos hd hf hfin htIcc]
  refine (summable_gegenbauerTerm_of_summable hd hsum h1).tsum_lt_tsum (i := 1)
    (gegenbauerTerm_le_of_nonpos hd (fun n hn ↦ (hneg n hn).le) htIcc) ?_
    (summable_gegenbauerTerm_of_summable hd hsum htIcc)
  rw [Polynomial.eval_one_sphericalGegenbauerPoly (K := ℝ) hd 1, mul_one,
    Polynomial.sphericalGegenbauerPoly_one, Polynomial.eval_X]
  have hdim1 : (0 : ℝ) < (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 1) : ℝ) := by
    have h := finrank_sphericalHarmonicLpSubmodule_pos hd 1
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule] at h
    exact_mod_cast h
  have hneg1 : sphereGegenbauerCoeff d 1 f *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 1) : ℝ) < 0 :=
    mul_neg_of_neg_of_pos (hneg 1 le_rfl) hdim1
  nlinarith [ht.2]

end DiracMinimizers

/-! ### 2. Alternating Signs and Centrally Symmetric Minimizers -/

section AntipodalAndSymmetricMinimizers

variable {d : ℕ}

/-- **Antipodal minimizers from alternating Gegenbauer coefficients**: for `2 ≤ d`, if
`f ∈ C[-1, 1]` satisfies `(-1)^(n+1) * sphereGegenbauerCoeff d n f ≥ 0` for all `n ≥ 1`, then for
any `z ∈ S^{d-1}`, the equal-weight antipodal measure `(1/2) (δ_z + δ_{-z})` minimizes `I_f`. -/
theorem isSphereEnergyMinimizer_antipodal_of_alternating_coeff (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (halt : ∀ n : ℕ, 1 ≤ n → 0 ≤ (-1 : ℝ) ^ (n + 1) * sphereGegenbauerCoeff d n f) (z : Sph d) :
    IsSphereEnergyMinimizer f
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-z)) := by
  let fe : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (f t + f (-t))
  let fo : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (f t - f (-t))
  have hf_neg : ContinuousOn (fun t ↦ f (-t)) (Icc (-1 : ℝ) 1) :=
    hf.comp continuousOn_neg fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfe : ContinuousOn fe (Icc (-1 : ℝ) 1) := continuousOn_const.mul (hf.add hf_neg)
  have hfo : ContinuousOn fo (Icc (-1 : ℝ) 1) := continuousOn_const.mul (hf.sub hf_neg)
  have hfe_coeff (n : ℕ) (hn : 1 ≤ n) : sphereGegenbauerCoeff d n fe ≤ 0 := by
    dsimp only [fe]
    rw [sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_add d n hf hf_neg,
      sphereGegenbauerCoeff_comp_neg]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (k + k + 1) = -1 := by rw [pow_succ, h1]; ring
      have hle := halt (k + k) hn; rw [h2] at hle; rw [h1]; linarith
    · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1]; linarith
  have hfo_coeff (n : ℕ) : 0 ≤ sphereGegenbauerCoeff d n fo := by
    dsimp only [fo]
    rw [sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_sub d n hf hf_neg,
      sphereGegenbauerCoeff_comp_neg]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [h1]; linarith
    · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, h1]; ring
      have hge := halt (2 * k + 1) (by omega); rw [h2] at hge; rw [h1]; linarith
  have hfo_pd : IsSpherePosDefOn (univ : Set (Sph d)) fo :=
    (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hfo).mpr hfo_coeff
  have hf_eq : f = fun t ↦ fe t + fo t := by ext t; dsimp only [fe, fo]; ring
  refine isSphereEnergyMinimizer_iff.mpr ⟨isProbabilityMeasure_antipodal z, fun ν hν ↦ ?_⟩
  have : IsProbabilityMeasure ν := hν
  rw [sphereEnergy_antipodal]
  have hfe_ge : (f 1 + f (-1)) / 2 ≤ sphereEnergy fe ν := by
    have h1 : (f 1 + f (-1)) / 2 = fe 1 := by dsimp only [fe]; ring
    rw [h1]
    exact sphereEnergy_ge_const_of_forall_ge hfe
      (fun _ ht ↦ le_of_sphereGegenbauerCoeff_nonpos hd hfe hfe_coeff ht) ν
  have hfo_ge : 0 ≤ sphereEnergy fo ν := by
    rw [← sphereSignedEnergy_toSignedMeasure hfo ν]
    exact (isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg hfo).mp hfo_pd ν.toSignedMeasure
  have hsplit : sphereEnergy f ν = sphereEnergy fe ν + sphereEnergy fo ν := by
    rw [hf_eq, sphereEnergy_add_fn hfe hfo ν]
  linarith

/-- **Antipodal uniqueness from strictly alternating Gegenbauer coefficients**: for `2 ≤ d`, if
`f ∈ C[-1, 1]` satisfies `0 < (-1)^(n+1) * sphereGegenbauerCoeff d n f` for all `n ≥ 1`, then every
minimizer `μ` of `I_f` is an equal-weight antipodal measure `(1/2) (δ_z + δ_{-z})`. -/
theorem exists_eq_antipodal_of_strict_alternating_coeff (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (halt : ∀ n : ℕ, 1 ≤ n → 0 < (-1 : ℝ) ^ (n + 1) * sphereGegenbauerCoeff d n f)
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) :
    ∃ z : Sph d,
      μ = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-z) := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  obtain ⟨z, hz⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  let fe : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (f t + f (-t))
  let fo : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (f t - f (-t))
  have hf_neg : ContinuousOn (fun t ↦ f (-t)) (Icc (-1 : ℝ) 1) :=
    hf.comp continuousOn_neg fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfe : ContinuousOn fe (Icc (-1 : ℝ) 1) := continuousOn_const.mul (hf.add hf_neg)
  have hfo : ContinuousOn fo (Icc (-1 : ℝ) 1) := continuousOn_const.mul (hf.sub hf_neg)
  have hfe_coeff (n : ℕ) (hn : 1 ≤ n) : sphereGegenbauerCoeff d n fe ≤ 0 := by
    dsimp only [fe]
    rw [sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_add d n hf hf_neg,
      sphereGegenbauerCoeff_comp_neg]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (k + k + 1) = -1 := by rw [pow_succ, h1]; ring
      have hlt := halt (k + k) hn; rw [h2] at hlt; rw [h1]; linarith
    · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1]; linarith
  have hfe_coeff2 : sphereGegenbauerCoeff d 2 fe < 0 := by
    dsimp only [fe]
    rw [sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_add d 2 hf hf_neg,
      sphereGegenbauerCoeff_comp_neg]
    have hlt := halt 2 (by decide)
    norm_num at hlt ⊢; linarith
  have hfo_coeff (n : ℕ) : 0 ≤ sphereGegenbauerCoeff d n fo := by
    dsimp only [fo]
    rw [sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_sub d n hf hf_neg,
      sphereGegenbauerCoeff_comp_neg]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [h1]; linarith
    · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, h1]; ring
      have hlt := halt (2 * k + 1) (by omega); rw [h2] at hlt; rw [h1]; linarith
  have hfo_coeff1 : 0 < sphereGegenbauerCoeff d 1 fo := by
    dsimp only [fo]
    rw [sphereGegenbauerCoeff_const_mul, sphereGegenbauerCoeff_sub d 1 hf hf_neg,
      sphereGegenbauerCoeff_comp_neg]
    have hlt := halt 1 le_rfl
    norm_num at hlt ⊢; linarith
  have hfo_pd : IsSpherePosDefOn (univ : Set (Sph d)) fo :=
    (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hfo).mpr hfo_coeff
  have hfo_ge : 0 ≤ sphereEnergy fo μ := by
    rw [← sphereSignedEnergy_toSignedMeasure hfo μ]
    exact (isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg hfo).mp hfo_pd μ.toSignedMeasure
  have hfe_ge_pt (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : fe 1 ≤ fe t :=
    le_of_sphereGegenbauerCoeff_nonpos hd hfe hfe_coeff ht
  have hfe_ge : fe 1 ≤ sphereEnergy fe μ := sphereEnergy_ge_const_of_forall_ge hfe hfe_ge_pt μ
  have hf_eq : f = fun t ↦ fe t + fo t := by ext t; dsimp only [fe, fo]; ring
  have hmin_le : sphereEnergy f μ ≤ fe 1 := by
    have h := (isSphereEnergyMinimizer_iff.mp hμ).2
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-z))
      (isProbabilityMeasure_antipodal z)
    rw [sphereEnergy_antipodal] at h
    have h1 : (f 1 + f (-1)) / 2 = fe 1 := by dsimp only [fe]; ring
    linarith
  have hsplit : sphereEnergy f μ = sphereEnergy fe μ + sphereEnergy fo μ := by
    rw [hf_eq, sphereEnergy_add_fn hfe hfo μ]
  have hfe_eq : sphereEnergy fe μ = fe 1 := by linarith
  have hfo_eq : sphereEnergy fo μ = 0 := by linarith
  have hfe_strict {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) : fe 1 < fe t := by
    have hfin : {n : ℕ | 0 < sphereGegenbauerCoeff d n fe}.Finite :=
      (Set.finite_singleton 0).subset fun n hn ↦ by
        by_contra h0; exact not_lt.mpr (hfe_coeff n (Nat.pos_of_ne_zero h0)) hn
    have hsum := summable_abs_sphereGegenbauerCoeff_mul_finrank_of_finite_pos hd hfe hfin
    have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have htIcc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht1.le, ht2.le⟩
    rw [← tsum_gegenbauerExpansion_eq_of_finite_pos hd hfe hfin h1,
      ← tsum_gegenbauerExpansion_eq_of_finite_pos hd hfe hfin htIcc]
    refine (summable_gegenbauerTerm_of_summable hd hsum h1).tsum_lt_tsum (i := 2)
      (gegenbauerTerm_le_of_nonpos hd hfe_coeff htIcc) ?_
      (summable_gegenbauerTerm_of_summable hd hsum htIcc)
    rw [Polynomial.eval_one_sphericalGegenbauerPoly (K := ℝ) hd 2, mul_one]
    have hdim2 : (0 : ℝ) <
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 2) : ℝ) := by
      have h := finrank_sphericalHarmonicLpSubmodule_pos hd 2
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule] at h
      exact_mod_cast h
    have hneg2 : sphereGegenbauerCoeff d 2 fe *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 2) : ℝ) < 0 :=
      mul_neg_of_neg_of_pos hfe_coeff2 hdim2
    nlinarith [sphericalGegenbauerPoly_two_eval_lt_one hd ht1 ht2]
  have hsub : μ.support ⊆ {z, -z} := fun x hx ↦ by
    have hfxz := eq_on_support_of_sphereEnergy_eq_min hfe hfe_ge_pt hfe_eq hx hz
    have hin := inner_mem_Icc_of_mem_sphere x z
    rcases eq_or_lt_of_le hin.1 with hm1 | hgt
    · exact Or.inr (eq_neg_of_inner_eq_neg_one hm1.symm)
    · rcases eq_or_lt_of_le hin.2 with hp1 | hlt
      · exact Or.inl (eq_of_inner_eq_one hp1)
      · linarith [hfe_strict hgt hlt]
  have hμ_pair := eq_two_point_of_support_subset_pair hsub
  set a : ℝ := μ.real {z}
  set b : ℝ := μ.real {-z}
  have hab : a + b = 1 := by
    have hu := congrArg (fun m : Measure (Sph d) ↦ m.real univ) hμ_pair
    simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one, measure_univ, ENNReal.toReal_one] at hu
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hu
    exact hu.symm
  have hfo_pair : sphereEnergy fo μ = (a - b) ^ 2 * fo 1 := by
    have hint_pair (g : Sph d → ℝ) : ∫ x, g x ∂μ = a * g z + b * g (-z) := by
      conv_lhs => rw [hμ_pair]
      have h1 : Integrable g (μ {z} • Measure.dirac z) :=
        (integrable_dirac (by simp)).smul_measure (measure_ne_top μ _)
      have h2 : Integrable g (μ {-z} • Measure.dirac (-z)) :=
        (integrable_dirac (by simp)).smul_measure (measure_ne_top μ _)
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [a, b, measureReal_def]
    rw [sphereEnergy_def]
    simp_rw [hint_pair]
    have h1 : ⟪(z : Eucl d), (z : Eucl d)⟫_ℝ = 1 := inner_self_of_mem_sphere z
    have h2 : ⟪(z : Eucl d), ((-z : Sph d) : Eucl d)⟫_ℝ = -1 := by
      change ⟪(z : Eucl d), -(z : Eucl d)⟫_ℝ = -1; rw [inner_neg_right, h1]
    have h3 : ⟪((-z : Sph d) : Eucl d), (z : Eucl d)⟫_ℝ = -1 := by rw [real_inner_comm]; exact h2
    have h4 : ⟪((-z : Sph d) : Eucl d), ((-z : Sph d) : Eucl d)⟫_ℝ = 1 :=
      inner_self_of_mem_sphere (-z)
    have hfo_neg : fo (-1) = -fo 1 := by dsimp only [fo]; rw [neg_neg]; ring
    rw [h1, h2, h3, h4, hfo_neg]; ring
  have hfo1_pos : 0 < fo 1 := by
    rw [← tsum_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn hd hfo hfo_pd]
    have hsum_fo := summable_sphereGegenbauerCoeff_mul_finrank_of_isSpherePosDefOn hd hfo hfo_pd
    have hle := hsum_fo.le_tsum 1 fun n _ ↦ mul_nonneg (hfo_coeff n) (Nat.cast_nonneg _)
    have hdim1 : (0 : ℝ) < (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 1) : ℝ) := by
      have h := finrank_sphericalHarmonicLpSubmodule_pos hd 1
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule] at h
      exact_mod_cast h
    exact lt_of_lt_of_le (mul_pos hfo_coeff1 hdim1) hle
  have hab_eq : a = b := by
    have hsq0 : (a - b) ^ 2 = 0 := (mul_eq_zero.mp (hfo_pair.symm.trans hfo_eq)).resolve_right
      hfo1_pos.ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  have ha_half : μ {z} = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {z})]
    change ENNReal.ofReal a = _; congr 1; linarith
  have hb_half : μ {-z} = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {-z})]
    change ENNReal.ofReal b = _; congr 1; linarith
  exact ⟨z, by rwa [ha_half, hb_half] at hμ_pair⟩

/-- **Centrally symmetric minimizers when even coefficients vanish and odd coefficients are
nonnegative**: for `2 ≤ d`, if `f ∈ C[-1, 1]` satisfies `sphereGegenbauerCoeff d (2 * n) f = 0`
and `0 ≤ sphereGegenbauerCoeff d (2 * n - 1) f` for all `n ≥ 1`, then every centrally symmetric
probability measure (`μ.map (fun x ↦ -x) = μ`) minimizes `I_f`. -/
theorem isSphereEnergyMinimizer_of_centrallySymmetric_even_zero_odd_nonneg (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (heven : ∀ n : ℕ, 1 ≤ n → sphereGegenbauerCoeff d (2 * n) f = 0)
    (hodd : ∀ n : ℕ, 1 ≤ n → 0 ≤ sphereGegenbauerCoeff d (2 * n - 1) f)
    {μ : Measure (Sph d)} [IsProbabilityMeasure μ]
    (hsym : μ.map (fun x : Sph d ↦ -x) = μ) :
    IsSphereEnergyMinimizer f μ := by
  let c₀ : ℝ := sphereGegenbauerCoeff d 0 f
  let g : ℝ → ℝ := fun t ↦ f t - c₀
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) := hf.sub continuousOn_const
  have hg_coeff (n : ℕ) : sphereGegenbauerCoeff d n g =
      if n = 0 then 0 else sphereGegenbauerCoeff d n f := by
    have h1 : g = fun t ↦ f t + (-c₀) := by ext t; dsimp only [g]; ring
    rw [h1, sphereGegenbauerCoeff_add_const hd n hf (-c₀)]
    split_ifs with h0
    · subst h0; dsimp only [c₀]; ring
    · exact add_zero _
  have hg_nn (n : ℕ) : 0 ≤ sphereGegenbauerCoeff d n g := by
    rw [hg_coeff n]
    split_ifs with h0
    · exact le_rfl
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : 1 ≤ k := by omega
        rw [← two_mul, heven k hk]
      · have hodd' := hodd (k + 1) (Nat.succ_pos k)
        rwa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hodd'
  have hg_pd : IsSpherePosDefOn (univ : Set (Sph d)) g :=
    (isSpherePosDefOn_univ_iff_forall_sphereGegenbauerCoeff_nonneg hd hg).mpr hg_nn
  have hg_neg_cont : ContinuousOn (fun t ↦ g (-t)) (Icc (-1 : ℝ) 1) :=
    hg.comp continuousOn_neg fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_odd {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : g (-t) = -g t := by
    have hzero (n : ℕ) : sphereGegenbauerCoeff d n (fun s ↦ g s + g (-s)) = 0 := by
      rw [sphereGegenbauerCoeff_add d n hg hg_neg_cont, sphereGegenbauerCoeff_comp_neg]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases k with _ | k
        · simp [hg_coeff 0]
        · have hne : (k + 1) + (k + 1) ≠ 0 := by omega
          rw [hg_coeff _, ite_eq_right_iff.mpr fun h ↦ absurd h hne, ← two_mul,
            heven (k + 1) (Nat.succ_pos k)]; ring
      · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [h1]; ring
    have hsum0 := eq_on_Icc_of_forall_sphereGegenbauerCoeff_eq hd
      (hg.add hg_neg_cont) continuousOn_const
      (fun n ↦ (hzero n).trans (sphereGegenbauerCoeff_zero_right d n).symm) ht
    simp only [Pi.add_apply] at hsum0
    linarith
  have hg_energy_zero : sphereEnergy g μ = 0 := by
    have hneg_energy : sphereEnergy g μ = -sphereEnergy g μ := by
      conv_lhs => rw [sphereEnergy_def]; arg 1; rw [← hsym]
      have hmeas : Measurable (fun x : Sph d ↦ -x) := continuous_neg.measurable
      have hcont : Continuous (fun x : Sph d ↦ ∫ y, g ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∂μ) := by
        simpa only [← spherePotential_def] using continuous_spherePotential hg μ
      rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, sphereEnergy_def,
        ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change g ⟪-(x : Eucl d), (y : Eucl d)⟫_ℝ = -g ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ
      rw [inner_neg_left, hg_odd (inner_mem_Icc_of_mem_sphere x y)]
    linarith
  refine isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun ν hν ↦ ?_⟩
  have : IsProbabilityMeasure ν := hν
  have hf_eq : f = fun t ↦ g t + c₀ := by ext t; dsimp only [g]; ring
  rw [hf_eq, sphereEnergy_add_const hg μ c₀, sphereEnergy_add_const hg ν c₀, hg_energy_zero]
  have hge : 0 ≤ sphereEnergy g ν := by
    rw [← sphereSignedEnergy_toSignedMeasure hg ν]
    exact (isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg hg).mp hg_pd ν.toSignedMeasure
  linarith

end AntipodalAndSymmetricMinimizers

end Papers.arxiv_1908_10354
